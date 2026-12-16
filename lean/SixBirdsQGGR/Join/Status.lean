import Mathlib
import Lean.Util.CollectAxioms
import SixBirdsQGGR.Substrate.CanonicalPackages
import SixBirdsQGGR.Operational.NominalStrictCertificate
import SixBirdsQGGR.Join.Foreclosure
import SixBirdsQGGR.Substrate.SiblingCensus.CausalCensus
import SixBirdsQGGR.Join.PackageSemantics
import SixBirdsQGGR.Process.InstrumentBranchObservability
import SixBirdsQGGR.Process.FinalBlockChannels
set_option autoImplicit false
open scoped ComplexOrder

/-!
L8 adaptation of the exact VII classifier, Source only until checked.
Original source SHA256: dfe274ef963ea38228bf10174b6b7ea3f884400b2f035f29788b42c9b008e3db.
Only the dependency import and enclosing namespace are changed. Every field,
priority branch and proof body is retained. This generic Boolean classifier
alone supplies no physical/semantic evidence and is not original L8 completion.
-/

/-!
# Declared-family join status calculus

The classifier is complete only for its declared finite Boolean interface.
Underlying axes may overlap even though the reported terminal status is a
single constructor.
-/

namespace SixBirdsQGGR.Packages.JoinClassification

inductive JoinStatus where
  | noEvidencedContact
  | evidencedContact
  | commonRefinement
  | lawfulComposite
  | strictJoin
  | obstructed
  | certifiedNoninteraction
  deriving Repr, DecidableEq, BEq, Inhabited

structure JoinAssessment where
  evidencedContact : Bool
  commonRefinement : Bool
  composite : Bool
  objecthood : Bool
  retention : Bool
  antiProduct : Bool
  sourceIndependent : Bool
  budgetPaid : Bool
  obstructionPresent : Bool
  noninteractionCertified : Bool
  deriving Repr, DecidableEq, BEq

namespace JoinAssessment

def StrictEligible (assessment : JoinAssessment) : Prop :=
  assessment.evidencedContact = true ∧
  assessment.composite = true ∧
  assessment.objecthood = true ∧
  assessment.retention = true ∧
  assessment.antiProduct = true ∧
  assessment.sourceIndependent = true ∧
  assessment.budgetPaid = true

instance instDecidableStrictEligible (assessment : JoinAssessment) : Decidable (StrictEligible assessment) := by
  unfold StrictEligible
  infer_instance

def strictEligibleB (assessment : JoinAssessment) : Bool :=
  assessment.evidencedContact && assessment.composite &&
  assessment.objecthood && assessment.retention && assessment.antiProduct &&
  assessment.sourceIndependent && assessment.budgetPaid

def classify (assessment : JoinAssessment) : JoinStatus :=
  if assessment.noninteractionCertified then .certifiedNoninteraction
  else if assessment.obstructionPresent then .obstructed
  else if strictEligibleB assessment then .strictJoin
  else if assessment.composite then .lawfulComposite
  else if assessment.commonRefinement then .commonRefinement
  else if assessment.evidencedContact then .evidencedContact
  else .noEvidencedContact

theorem strictEligibleB_eq_true_iff (assessment : JoinAssessment) :
    strictEligibleB assessment = true ↔ StrictEligible assessment := by
  simp [strictEligibleB, StrictEligible, and_assoc]

theorem strict_status_constructor {assessment : JoinAssessment}
    (hNoninteraction : assessment.noninteractionCertified = false)
    (hObstruction : assessment.obstructionPresent = false)
    (hStrict : StrictEligible assessment) :
    classify assessment = JoinStatus.strictJoin := by
  simp [classify, hNoninteraction, hObstruction,
    (strictEligibleB_eq_true_iff assessment).2 hStrict]

theorem noninteraction_status_constructor {assessment : JoinAssessment}
    (h : assessment.noninteractionCertified = true) :
    classify assessment = JoinStatus.certifiedNoninteraction := by
  simp [classify, h]

theorem obstruction_status_constructor {assessment : JoinAssessment}
    (hNoNI : assessment.noninteractionCertified = false)
    (hObs : assessment.obstructionPresent = true) :
    classify assessment = JoinStatus.obstructed := by
  simp [classify, hNoNI, hObs]

def overlappingAxesExample : JoinAssessment :=
  { evidencedContact := true
    commonRefinement := true
    composite := true
    objecthood := true
    retention := true
    antiProduct := false
    sourceIndependent := false
    budgetPaid := false
    obstructionPresent := false
    noninteractionCertified := false }

theorem contact_refinement_and_composite_axes_may_overlap :
    overlappingAxesExample.evidencedContact = true ∧
    overlappingAxesExample.commonRefinement = true ∧
    overlappingAxesExample.composite = true := by decide

theorem overlapping_axes_classify_as_lawful_composite :
    classify overlappingAxesExample = JoinStatus.lawfulComposite := by decide

theorem noContact_ne_contact :
    JoinStatus.noEvidencedContact ≠ JoinStatus.evidencedContact := by decide

theorem contact_ne_strictJoin :
    JoinStatus.evidencedContact ≠ JoinStatus.strictJoin := by decide

theorem commonRefinement_ne_strictJoin :
    JoinStatus.commonRefinement ≠ JoinStatus.strictJoin := by decide

theorem obstructed_ne_certifiedNoninteraction :
    JoinStatus.obstructed ≠ JoinStatus.certifiedNoninteraction := by decide

end JoinAssessment

end SixBirdsQGGR.Packages.JoinClassification


/-! Full priority conditions for the copied VII classifier. Source only.
These are Boolean-interface results; actual track fields still need their
independent semantic returns. -/
namespace SixBirdsQGGR.Packages.JoinClassification.JoinAssessment

def ReportCondition (a : JoinAssessment) : JoinStatus → Prop
  | .certifiedNoninteraction => a.noninteractionCertified = true
  | .obstructed =>
      a.noninteractionCertified = false ∧ a.obstructionPresent = true
  | .strictJoin =>
      a.noninteractionCertified = false ∧ a.obstructionPresent = false ∧
        StrictEligible a
  | .lawfulComposite =>
      a.noninteractionCertified = false ∧ a.obstructionPresent = false ∧
        ¬ StrictEligible a ∧ a.composite = true
  | .commonRefinement =>
      a.noninteractionCertified = false ∧ a.obstructionPresent = false ∧
        ¬ StrictEligible a ∧ a.composite = false ∧ a.commonRefinement = true
  | .evidencedContact =>
      a.noninteractionCertified = false ∧ a.obstructionPresent = false ∧
        ¬ StrictEligible a ∧ a.composite = false ∧
        a.commonRefinement = false ∧ a.evidencedContact = true
  | .noEvidencedContact =>
      a.noninteractionCertified = false ∧ a.obstructionPresent = false ∧
        ¬ StrictEligible a ∧ a.composite = false ∧
        a.commonRefinement = false ∧ a.evidencedContact = false

/-- Every reported branch includes every higher-priority guard. In particular,
common refinement alone never suppresses a lawful-composite report. -/
theorem classify_iff_reportCondition (a : JoinAssessment) (s : JoinStatus) :
    classify a = s ↔ ReportCondition a s := by
  have hs := strictEligibleB_eq_true_iff a
  cases s <;> unfold classify <;> split_ifs <;>
    simp_all [ReportCondition]

theorem common_refinement_requires_no_composite (a : JoinAssessment)
    (h : classify a = JoinStatus.commonRefinement) : a.composite = false :=
  ((classify_iff_reportCondition a .commonRefinement).mp h).2.2.2.1

theorem lawful_composite_requires_no_strict (a : JoinAssessment)
    (h : classify a = JoinStatus.lawfulComposite) : ¬ StrictEligible a :=
  ((classify_iff_reportCondition a .lawfulComposite).mp h).2.2.1

end SixBirdsQGGR.Packages.JoinClassification.JoinAssessment



/-!
Original L8 construction, not yet compiled.

Every finite adaptive non-recombining instrument tree, every public leaf,
every local Choi pair and every computational control-sector effect is retained.
The carrier is the original positive nominal native process family. No selected
constant probe, finite sampling restriction, or desired factorization field is
an input. The all-observation family below even allows arbitrary postprocessing
of its entire probability profile; its factorization therefore also covers
finite lawful postprocessing. This is a semantic class, not a claim that an
infinite profile can be measured in one finite experiment.

The existing full-recombination debit ledger is not reused as a cost proof for
these different protocols. The complete L8 field/status application remains due.
-/
noncomputable section
namespace SixBirdsQGGR.Packages.JoinClassification.TrackB
open SixBirdsQGGR Process Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal

abbrev Carrier := Operational.Experiments.Physical.Nominal.PositiveCarrier

def raw (n : Carrier) : CMatrix Wire Wire := (positiveRepresent n).val

abbrev refinement : Carrier → CMatrix Wire Wire :=
  Operational.Experiments.Physical.Nominal.Join.refinement

theorem raw_hermitian (n : Carrier) : (raw n).IsHermitian := by
  change (Operational.Experiments.Physical.matrix n.val.val).IsHermitian
  exact (Operational.Experiments.Physical.matrix_positive n.val.val).isHermitian

/-- Primitive protocol admission only: control-block diagonal Kraus operators
at every node of the finite adaptive tree. -/
structure Observation where
  tree : InstrumentTrees.Protocol
  nonRecombining : InstrumentBranchObservability.NonRecombining tree
  leaf : InstrumentTrees.Leaves tree
  left : Choi
  right : Choi
  sector : Qubit

def observe (o : Observation) (n : Carrier) : ℝ :=
  (bornFinal o.left o.right (sectorEffect o.sector)
    (InstrumentTrees.branch o.tree o.leaf (raw n))).re

theorem observe_fiber (o : Observation) (n m : Carrier)
    (h : refinement n = refinement m) : observe o n = observe o m := by
  have he : dephase (raw n) = dephase (raw m) := h
  have hf := InstrumentBranchObservability.restricted_tree_no_split
    (raw n) (raw m) (raw_hermitian n) (raw_hermitian m)
    he o.tree o.nonRecombining o.leaf
  have hb : bornFinal o.left o.right (sectorEffect o.sector)
      (InstrumentTrees.branch o.tree o.leaf (raw n)) =
      bornFinal o.left o.right (sectorEffect o.sector)
        (InstrumentTrees.branch o.tree o.leaf (raw m)) := by
    rw [← Recombination.sector_readout_dephase o.left o.right _ o.sector,
      ← Recombination.sector_readout_dephase o.left o.right
        (InstrumentTrees.branch o.tree o.leaf (raw m)) o.sector, hf]
  exact congrArg Complex.re hb

/-- The factor is on the actual reached image, with every original preparation.
It is obtained from the accepted physical instrument theorem. -/
theorem observe_factors (o : Observation) : FactorsOnImage refinement (observe o) :=
  (factorsOnImage_iff_fiberConstant _ _).mpr (observe_fiber o)

def allObservations (n : Carrier) : Observation → ℝ := fun o => observe o n

theorem all_observations_factors : FactorsOnImage refinement allObservations := by
  apply (factorsOnImage_iff_fiberConstant _ _).mpr
  intro n m h
  funext o
  exact observe_fiber o n m h

theorem postprocessing_factors {X : Type*} (post : (Observation → ℝ) → X) :
    FactorsOnImage refinement (fun n => post (allObservations n)) := by
  obtain ⟨g, hg⟩ := all_observations_factors
  exact ⟨fun y => post (g y), fun n => congrArg post (hg n)⟩

/-- This class contains all declared finite non-recombining readouts and their
postprocessings. It does not assert accessibility of every set observable. -/
def Accessible {X : Type*} (f : Carrier → X) : Prop :=
  ∃ post : (Observation → ℝ) → X, ∀ n, f n = post (allObservations n)

theorem observe_accessible (o : Observation) : Accessible (observe o) :=
  ⟨fun values => values o, fun _ => rfl⟩

theorem accessible_factors {X : Type*} {f : Carrier → X} (h : Accessible f) :
    FactorsOnImage refinement f := by
  obtain ⟨post, hp⟩ := h
  obtain ⟨g, hg⟩ := postprocessing_factors post
  exact ⟨g, fun n => (hp n).trans (hg n)⟩

/-- The exact common-refinement nonfactorization gate required by VII and
StrictPackageData is impossible for this entire observation class. -/
theorem no_accessible_antiProduct {X : Type*} {f : Carrier → X}
    (h : Accessible f) : ¬ ¬ FactorsOnImage refinement f :=
  fun hn => hn (accessible_factors h)

/-- A lawful recombination assay is a set observable on the SAME carrier but
lies outside the no-recombination observation class. Thus the accessibility
qualification is substantive. -/
theorem measured_witness_not_accessible :
    ¬ Accessible Operational.Experiments.Physical.Nominal.Join.witness := by
  intro h
  exact Operational.Experiments.Physical.Nominal.Join.witness_not_refinement
    (accessible_factors h)

end SixBirdsQGGR.Packages.JoinClassification.TrackB



/-!
Original V2.L8.STATUS, source-only semantic construction.
No classifier or priority proof is copied. The Boolean outputs below are
derived from actual semantic predicates, with proofs from the accepted sources.
No contact, noninteraction, original-family obstruction, or Track-A provenance
criterion is invented to complete a JoinAssessment.
-/
noncomputable section
namespace SixBirdsQGGR.Packages.L8SemanticConstruction

def semanticFlag (P : Prop) : Bool := by
  classical
  exact decide P

theorem semanticFlag_true_iff (P : Prop) : semanticFlag P = true ↔ P := by
  classical
  simp [semanticFlag]

theorem semanticFlag_false_iff (P : Prop) : semanticFlag P = false ↔ ¬ P := by
  classical
  simp [semanticFlag]

namespace TrackA
open Substrate

abbrev model := CanonicalPackages.package

def commonRefinementB (a : Fin 2122) : Bool :=
  semanticFlag (CommonRefinement (model a).qA (model a).qB (model a).L)
def compositeB (a : Fin 2122) : Bool := semanticFlag (model a).PackageJoin
def objecthoodB (a : Fin 2122) : Bool := semanticFlag (model a).Formed
def Retention (a : Fin 2122) : Prop :=
  ∀ p, ((model a).qA ((model a).ER p) = (model a).qA p ∧
    (model a).qB ((model a).ER p) = (model a).qB p) ∧
    ((model a).EA ((model a).ER p) = (model a).EA p ∧
    (model a).EB ((model a).ER p) = (model a).EB p)
def retentionB (a : Fin 2122) : Bool := semanticFlag (Retention a)

theorem retention (a : Fin 2122) : Retention a := fun p =>
  ⟨(model a).parent_retention (CanonicalPackages.package_join a) p,
    (model a).parent_reconstruction_retention (CanonicalPackages.package_join a) p⟩

/-- Both parent formedness and the designated whole-simplex composite family
are proved fixed. The family is nonempty, not just an empty-set fixedness test. -/
theorem actual_composite_formed (a : Fin 2122) :
    BornCalculus.simplexPoint 0 ∈ (model a).formedR ∧
      (model a).ER (BornCalculus.simplexPoint 0) = BornCalculus.simplexPoint 0 :=
  ⟨Set.mem_univ _, CanonicalPackages.package_ER a _⟩

theorem four_flags_paid (a : Fin 2122) :
    commonRefinementB a = true ∧ compositeB a = true ∧
      objecthoodB a = true ∧ retentionB a = true :=
  ⟨(semanticFlag_true_iff _).mpr (CanonicalPackages.package_common_refinement a),
    (semanticFlag_true_iff _).mpr (CanonicalPackages.package_join a),
    (semanticFlag_true_iff _).mpr (CanonicalPackages.package_formed a),
    (semanticFlag_true_iff _).mpr (retention a)⟩

/-- These equations expose the actual meaning of every exported Track-A flag. -/
theorem flag_semantics (a : Fin 2122) :
    (commonRefinementB a = true ↔ CommonRefinement (model a).qA (model a).qB (model a).L) ∧
    (compositeB a = true ↔ (model a).PackageJoin) ∧
    (objecthoodB a = true ↔ (model a).Formed) ∧
    (retentionB a = true ↔ Retention a) :=
  ⟨semanticFlag_true_iff _, semanticFlag_true_iff _,
    semanticFlag_true_iff _, semanticFlag_true_iff _⟩

end TrackA

namespace TrackB
open Operational.Experiments.Physical.Nominal
open Operational.Experiments.Physical.Nominal.Join

abbrev model := Funded.candidate

def commonRefinementB : Bool := semanticFlag
  (CommonRefinement model.package.qA model.package.qB model.namedRefinement)
def compositeB : Bool := semanticFlag model.package.PackageJoin
def objecthoodB : Bool := semanticFlag model.package.Formed
def Retention : Prop :=
  ∀ n, (model.package.qA (model.package.ER n) = model.package.qA n ∧
    model.package.qB (model.package.ER n) = model.package.qB n) ∧
    (model.package.EA (model.package.ER n) = model.package.EA n ∧
    model.package.EB (model.package.ER n) = model.package.EB n)
def retentionB : Bool := semanticFlag Retention
def antiProductB : Bool := semanticFlag model.AntiProduct
def sourceIndependentB : Bool := semanticFlag
  (model.sources.Independent model.package.qA model.package.qB)
def budgetPaidB : Bool := semanticFlag model.BudgetPaid

theorem retention : Retention := fun n =>
  ⟨model.package.parent_retention package_join n,
    model.package.parent_reconstruction_retention package_join n⟩

theorem seven_flags_paid :
    commonRefinementB = true ∧ compositeB = true ∧ objecthoodB = true ∧
    retentionB = true ∧ antiProductB = true ∧ sourceIndependentB = true ∧
    budgetPaidB = true :=
  ⟨(semanticFlag_true_iff _).mpr Funded.antiProduct.1,
    (semanticFlag_true_iff _).mpr package_join,
    (semanticFlag_true_iff _).mpr package_join.2.1,
    (semanticFlag_true_iff _).mpr retention,
    (semanticFlag_true_iff _).mpr Funded.antiProduct,
    (semanticFlag_true_iff _).mpr Sources.independent,
    (semanticFlag_true_iff _).mpr Funded.budget_paid⟩

/-- Anti-product tests every state in the original carrier. In particular,
neither the refinement nor the schedule fiber test is a sampled test. -/
theorem antiProduct_quantifiers :
    StrictObservable model.package.qA model.package.qB model.observable ∧
    (∃ n m, model.namedRefinement n = model.namedRefinement m ∧
      model.observable n ≠ model.observable m) ∧
    (∃ n m, model.schedule n = model.schedule m ∧
      model.observable n ≠ model.observable m) :=
  ⟨Funded.antiProduct.2.1,
    (not_factorsOnImage_iff_split _ _).mp Funded.antiProduct.2.2.1,
    (not_factorsOnImage_iff_split _ _).mp Funded.antiProduct.2.2.2⟩

/-- Actual Cartesian source noninterference, using the native preparation,
not source IDs or a behavioral nonfactorization flag. -/
theorem source_provenance :
    Function.Surjective
      (fun p : Sources.Target × Sources.Control × Unit => Sources.prepare p.1 p.2.1 p.2.2) ∧
    (∀ p q z, quantumParent (Sources.prepare p q z) = Sources.quantumReadout p) ∧
    (∀ p q z, geometryParent (Sources.prepare p q z) = Sources.geometryReadout q) :=
  ⟨Sources.prepare_surjective, Sources.quantum_prepare, Sources.geometry_prepare⟩

/-- These are the real selected assay's count, payment and capacity, including
its initial source call. They are not a ledger for arbitrary instrument trees. -/
theorem actual_payment (s : Operational.Experiments.Schedule) :
    model.cost s = 20481 ∧ model.paid s = 20481 ∧
      model.allowance s = 32768 ∧
      (∀ i : Fin Funded.invocations.length, Funded.debit i ∈ Funded.debited) ∧
      Function.Injective Funded.debit :=
  ⟨Funded.cost_return s, Funded.paid_return s, rfl,
    Funded.every_invocation_paid, Funded.debit_injective⟩

theorem flag_semantics :
    (commonRefinementB = true ↔ CommonRefinement model.package.qA model.package.qB model.namedRefinement) ∧
    (compositeB = true ↔ model.package.PackageJoin) ∧
    (objecthoodB = true ↔ model.package.Formed) ∧
    (retentionB = true ↔ Retention) ∧
    (antiProductB = true ↔ model.AntiProduct) ∧
    (sourceIndependentB = true ↔ model.sources.Independent model.package.qA model.package.qB) ∧
    (budgetPaidB = true ↔ model.BudgetPaid) :=
  ⟨semanticFlag_true_iff _, semanticFlag_true_iff _, semanticFlag_true_iff _,
    semanticFlag_true_iff _, semanticFlag_true_iff _, semanticFlag_true_iff _,
    semanticFlag_true_iff _⟩

/-- An exact payment-data erasure counterexample on the original native
carrier: package, observation, source plan, comparator and schedule coincide,
while payment and strict certification differ. -/
theorem unpaid_has_same_science :
    Funded.unpaid.package = model.package ∧
    Funded.unpaid.observable = model.observable ∧
    Funded.unpaid.sources = model.sources ∧
    Funded.unpaid.namedRefinement = model.namedRefinement ∧
    Funded.unpaid.schedule = model.schedule ∧
    Funded.unpaid.AntiProduct ∧ ¬ Funded.unpaid.BudgetPaid ∧
    model.Certificate ∧ ¬ Funded.unpaid.Certificate :=
  ⟨rfl, rfl, rfl, rfl, rfl, Funded.antiProduct,
    Funded.unpaid_not_paid, Funded.certificate, Funded.unpaid_not_certificate⟩

/-- The original typed noStrictJoin predicate can distinguish two actual
singleton paid/unpaid families despite identical underlying physics.
These exact scopes must persist; neither is the undeclared original L8 F_H. -/
def paymentFamily (funded : Bool) : RefinementFamily Bool where
  admitted := {b | b = funded}
  size _ := 0
  horizon := 0

def paymentModel (b : Bool) : Funded.Data := if b then model else Funded.unpaid

theorem payment_family_within (funded b : Bool) :
    (paymentFamily funded).Within b ↔ b = funded := by
  simp [RefinementFamily.Within, paymentFamily]

theorem paid_family_not_obstructed :
    ¬ (paymentFamily true).NoStrictJoin
      (fun b => (paymentModel b).package.PackageJoin)
      (fun b => (paymentModel b).Certificate) := by
  apply (paymentFamily true).strict_witness_refutes_obstruction true
  · exact (payment_family_within true true).mpr rfl
  · exact package_join
  · exact Funded.certificate

theorem unpaid_family_noStrict :
    (paymentFamily false).NoStrictJoin
      (fun b => (paymentModel b).package.PackageJoin)
      (fun b => (paymentModel b).Certificate) := by
  rintro ⟨b, hb, _, hc⟩
  have he := (payment_family_within false b).mp hb
  subst b
  exact Funded.unpaid_not_certificate hc

theorem unpaid_family_still_lawful :
    ¬ (paymentFamily false).NoLawfulRefinement
      (fun b => (paymentModel b).package.PackageJoin) := by
  apply (paymentFamily false).lawful_witness_refutes_obstruction false
  · exact (payment_family_within false false).mpr rfl
  · exact package_join

end TrackB
end SixBirdsQGGR.Packages.L8SemanticConstruction



/-!
Original L8, constructed Track-A obstructions; UNCOMPILED.
Concrete declaration: all 2122 original canonical re-preparation packages,
size one, horizon one; named comparator = original identity join.
All whole-Simplex32 real readouts are covered, hence any smaller accessible
alphabet is covered. This is a noStrict result, NOT noLawful or noninteraction.
The second provenance result refutes precisely the literal one-input plan.
It does not require or refute all possible Track-A provenance criteria.
-/
noncomputable section
namespace SixBirdsQGGR.Packages.L8TrackAObstructions
open Substrate

abbrev Preparation := InputFamily.Preparation

def family : RefinementFamily (Fin 2122) where
  admitted := Set.univ
  size _ := 1
  horizon := 1

theorem every_selector_within (a : Fin 2122) : family.Within a :=
  ⟨Set.mem_univ _, Nat.le_refl 1⟩

theorem family_nonempty : ∃ a, family.Within a := ⟨0, every_selector_within 0⟩

theorem complete_family_cover : family.Covers (List.finRange 2122) := by
  intro a
  constructor
  · intro _
    simp
  · intro _
    exact every_selector_within a

/-- This is the exact package anti-product predicate, before its source and
payment gates, using the actual original parents. It quantifies over the whole
carrier through FactorsOnImage and requires an actual strict split pair. -/
def AntiProduct {S Y X : Type*} (a : Fin 2122)
    (q : Preparation → Y) (s : Preparation → S) (f : Preparation → X) : Prop :=
  CommonRefinement (InputFamily.qQ a) (InputFamily.qG InputCode.retainedK a) q ∧
    StrictObservable (InputFamily.qQ a) (InputFamily.qG InputCode.retainedK a) f ∧
    ¬ FactorsOnImage q f ∧ ¬ FactorsOnImage s f

theorem every_readout_factors_identity {X : Type*} (a : Fin 2122)
    (f : Preparation → X) : FactorsOnImage (InputFamily.join a) f :=
  SiblingCensus.any_readout_factors_join a f

theorem every_readout_factors_causal {X : Type*} (a : Fin 2122)
    (f : Preparation → X) : FactorsOnImage (RetainedNotch.qC a) f :=
  SiblingCensus.any_readout_factors_causal a f

theorem identity_no_antiProduct {S X : Type*} (a : Fin 2122)
    (s : Preparation → S) (f : Preparation → X) :
    ¬ AntiProduct a (InputFamily.join a) s f := by
  intro h
  exact h.2.2.1 (every_readout_factors_identity a f)

theorem complete_causal_no_antiProduct {S X : Type*} (a : Fin 2122)
    (s : Preparation → S) (f : Preparation → X) :
    ¬ AntiProduct a (RetainedNotch.qC a) s f := by
  intro h
  exact h.2.2.1 (every_readout_factors_causal a f)

def identityAntiProductB {S X : Type*} (a : Fin 2122)
    (s : Preparation → S) (f : Preparation → X) : Bool := by
  classical
  exact decide (AntiProduct a (InputFamily.join a) s f)

theorem identity_antiProduct_flag_semantics {S X : Type*} (a : Fin 2122)
    (s : Preparation → S) (f : Preparation → X) :
    (identityAntiProductB a s f = true ↔ AntiProduct a (InputFamily.join a) s f) ∧
      identityAntiProductB a s f = false := by
  classical
  simp [identityAntiProductB, identity_no_antiProduct a s f]

/-- Concrete selected family and comparator; not an obstruction over an empty
family or an unreported power prefix. No schedule or readout can evade it. -/
theorem identity_family_anti_obstruction
    (schedule : Fin 2122 → Preparation → Unit)
    (observable : Fin 2122 → Preparation → ℝ) :
    family.AntiProductObstruction
      (fun a => AntiProduct a (InputFamily.join a) (schedule a) (observable a)) :=
  fun a _ => identity_no_antiProduct a (schedule a) (observable a)

theorem identity_family_noStrict
    (schedule : Fin 2122 → Preparation → Unit)
    (observable : Fin 2122 → Preparation → ℝ) :
    family.NoStrictJoin (fun a => (CanonicalPackages.package a).PackageJoin)
      (fun a => AntiProduct a (InputFamily.join a) (schedule a) (observable a)) :=
  family.anti_obstruction_implies_noStrict _ _ _ (fun _ h => h)
    (identity_family_anti_obstruction schedule observable)

theorem identity_family_lawful :
    ¬ family.NoLawfulRefinement (fun a => (CanonicalPackages.package a).PackageJoin) :=
  family.lawful_witness_refutes_obstruction 0 (every_selector_within 0)
    (CanonicalPackages.package_join 0)

/-- A fully concrete nonempty selected protocol: canonical schedule, the actual
Born diagonal entry after the selected canonical geometry preparation route.
Its anti-product flag is false against identity, by the full observable proof. -/
def schedule (_a : Fin 2122) (_p : Preparation) : Unit := ()
def observable (a : Fin 2122) (p : Preparation) : ℝ :=
  InputFamily.qQ a (ParentSections.geometryReset p) 0 0

theorem selected_noStrict_and_lawful :
    family.NoStrictJoin (fun a => (CanonicalPackages.package a).PackageJoin)
      (fun a => AntiProduct a (InputFamily.join a) (schedule a) (observable a)) ∧
    ¬ family.NoLawfulRefinement (fun a => (CanonicalPackages.package a).PackageJoin) :=
  ⟨identity_family_noStrict schedule observable, identity_family_lawful⟩

def selectedObstructionB : Bool := by
  classical
  exact decide (family.NoStrictJoin (fun a => (CanonicalPackages.package a).PackageJoin)
    (fun a => AntiProduct a (InputFamily.join a) (schedule a) (observable a)))

theorem selected_obstruction_flag_semantics :
    (selectedObstructionB = true ↔
      family.NoStrictJoin (fun a => (CanonicalPackages.package a).PackageJoin)
        (fun a => AntiProduct a (InputFamily.join a) (schedule a) (observable a))) ∧
      selectedObstructionB = true := by
  classical
  simp [selectedObstructionB, identity_family_noStrict schedule observable]

/-- The literal original access takes a single preparation p. This is a
candidate source plan, with a constant dummy geometry knob, not a claim that
Track A must satisfy this Cartesian criterion. -/
def directPlan (a : Fin 2122) (readGeometry : Unit → CanonicalPackages.GeometryValue) :
    SourcePlan Preparation BornCalculus.M2 CanonicalPackages.GeometryValue
      Preparation Unit Unit where
  prepare p _ _ := p
  readA := InputFamily.qQ a
  readB := readGeometry

theorem direct_plan_has_full_access (a : Fin 2122)
    (readGeometry : Unit → CanonicalPackages.GeometryValue) :
    Function.Surjective
      (fun p : Preparation × Unit × Unit => (directPlan a readGeometry).prepare p.1 p.2.1 p.2.2) :=
  fun p => ⟨(p, (), ()), rfl⟩

/-- Full original preparation access does not pay the source-independence
gate: the actual geometry parent is nonconstant on this same source. -/
theorem direct_plan_not_independent (a : Fin 2122)
    (readGeometry : Unit → CanonicalPackages.GeometryValue) :
    ¬ (directPlan a readGeometry).Independent
      (InputFamily.qQ a) (InputFamily.qG InputCode.retainedK a) := by
  intro h
  obtain ⟨p, q, _, hne⟩ := (SiblingCensus.all_retained_opposite_split_pairs a).1
  exact hne ((h.2.2 p () ()).trans (h.2.2 q () ()).symm)

end SixBirdsQGGR.Packages.L8TrackAObstructions



/-!
Original V2.L8.STATUS: actual contact/noninteraction application, UNCOMPILED.
Finite declared inventories are the original canonical one-step Q/G routes
on Track A and the original finite funded signed-score assay on Track B.
Positive crossing proofs precede all VII metadata and Boolean exports.
No observation budget is assigned to different protocols. No physical verdict,
empirical interaction, raw-kernel route, or unlimited-protocol claim is made.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Packages.L8ContactConstruction

/-! Exact VII data layouts and validity predicates, adapted to this namespace.
Identifier aliases in the source are Nat, hence inlined here. AuditDisposition
and the audit structures retain their original fields and constructors.
Only the required source projection is reproduced; no classifier is copied. -/
namespace VII

inductive AuditDisposition where
  | accepted | failed | revoked | refunded | withdrawn
  deriving Repr, DecidableEq, BEq

structure AuditEntry where
  auditId : Nat
  disposition : AuditDisposition
  subject : String
  message : String
  sourceLocation : String
  deriving Repr, DecidableEq, BEq

structure AuditRecord where
  entries : List AuditEntry
  deriving Repr, DecidableEq, BEq

structure ContactSurface where
  leftTheory : Nat
  rightTheory : Nat
  leftInterface : Nat
  rightInterface : Nat
  crossingRelation : String
  admissible : Bool
  deriving Repr, DecidableEq, BEq

def ContactSurface.WellFormed (s : ContactSurface) : Prop :=
  s.leftTheory ≠ s.rightTheory ∧ s.crossingRelation ≠ ""

structure ContactWitness where
  surface : ContactSurface
  eventId : Nat
  sourceId : Nat
  crossed : Bool
  payloadDescription : String
  audit : AuditRecord
  deriving Repr, DecidableEq, BEq

def ContactWitness.WellFormed (w : ContactWitness) : Prop :=
  w.surface.WellFormed ∧ w.surface.admissible = true ∧
    w.crossed = true ∧ w.payloadDescription ≠ "" ∧ w.audit.entries ≠ []

structure ContactCoverageCertificate where
  certificateId : Nat
  coveredChannels : List Nat
  exactCoverage : Bool
  familyClosed : Bool
  detectorPower : Bool
  budgetSufficient : Bool
  horizonComplete : Bool
  observedContact : Bool
  escapeRoutes : List String
  audit : AuditRecord
  deriving Repr, DecidableEq, BEq

def ContactCoverageCertificate.Certified (c : ContactCoverageCertificate) : Prop :=
  c.coveredChannels ≠ [] ∧ c.exactCoverage = true ∧ c.familyClosed = true ∧
    c.detectorPower = true ∧ c.budgetSufficient = true ∧ c.horizonComplete = true ∧
    c.observedContact = false ∧ c.escapeRoutes ≠ [] ∧ c.audit.entries ≠ []

theorem certified_has_no_observed_contact {c : ContactCoverageCertificate}
    (h : c.Certified) : c.observedContact = false := h.2.2.2.2.2.2.1

end VII

def flag (P : Prop) : Bool := by
  classical
  exact decide P

theorem flag_true_iff (P : Prop) : flag P = true ↔ P := by
  classical
  simp [flag]

theorem flag_false_iff (P : Prop) : flag P = false ↔ ¬ P := by
  classical
  simp [flag]

def contactAudit (sourceLocation : String) : VII.AuditRecord :=
  ⟨[⟨4066, .accepted, "Original L8 mathematical contact witness",
    "Crossing flag derived from the actual declared protocol theorem", sourceLocation⟩]⟩

namespace TrackA
open Substrate

abbrev Carrier := InputFamily.Preparation
abbrev Channel := Bool
def inventory : List Channel := [false, true]
def channelId : Channel → Nat | false => 1 | true => 2
def channelIds : List Nat := inventory.map channelId

theorem inventory_exact (c : Channel) : c ∈ inventory := by
  cases c <;> simp [inventory]

def Payload : Channel → Type
  | false => CanonicalPackages.GeometryValue
  | true => CanonicalPackages.QuantumValue

def readBefore (a : Fin 2122) : (c : Channel) → Carrier → Payload c
  | false, p => InputFamily.qG InputCode.retainedK a p
  | true, p => InputFamily.qQ a p

def readAfter (a : Fin 2122) : (c : Channel) → Carrier → Payload c
  | false, p => InputFamily.qG InputCode.retainedK a
      (runWord (CanonicalPackages.package a).action [false] p)
  | true, p => InputFamily.qQ a
      (runWord (CanonicalPackages.package a).action [true] p)

theorem actual_protocol_admission (a : Fin 2122) :
    (CanonicalPackages.package a).PackageJoin ∧
    (∀ p, readAfter a false p = InputFamily.qG InputCode.retainedK a
      (ParentSections.quantumReset a p)) ∧
    (∀ p, readAfter a true p = InputFamily.qQ a (ParentSections.geometryReset p)) :=
  ⟨CanonicalPackages.package_join a, fun _ => rfl, fun _ => rfl⟩

/-- Witnessed payload change across the actual quantum/geometry interfaces;
the preparation lies in the actual designated formed composite family. -/
def Crossed (a : Fin 2122) (c : Channel) : Prop :=
  ∃ p : Carrier, p ∈ (CanonicalPackages.package a).formedR ∧
    readAfter a c p ≠ readBefore a c p

theorem actual_crossing (a : Fin 2122) (c : Channel) : Crossed a c := by
  cases c
  · obtain ⟨p, hp⟩ := CanonicalPackages.quantum_reset_changes_geometry a
    exact ⟨p, Set.mem_univ _, hp⟩
  · obtain ⟨p, hp⟩ := CanonicalPackages.geometry_reset_changes_quantum a
    exact ⟨p, Set.mem_univ _, hp⟩

def Contact (a : Fin 2122) : Prop := ∃ c ∈ inventory, Crossed a c

theorem contact (a : Fin 2122) : Contact a :=
  ⟨false, inventory_exact false, actual_crossing a false⟩

def evidencedContactB (a : Fin 2122) : Bool := flag (Contact a)

theorem evidenced_contact_semantics (a : Fin 2122) :
    (evidencedContactB a = true ↔ Contact a) ∧ evidencedContactB a = true :=
  ⟨flag_true_iff _, (flag_true_iff _).mpr (contact a)⟩

def witness (a : Fin 2122) (c : Channel) : VII.ContactWitness where
  surface :=
    { leftTheory := 1, rightTheory := 2
      leftInterface := 1, rightInterface := 2
      crossingRelation := "Canonical parent reset changes the opposite parent payload"
      admissible := true }
  eventId := channelId c
  sourceId := a.val
  crossed := flag (Crossed a c)
  payloadDescription := "Actual formed Simplex32 preparation; original opposite-parent before/after readouts"
  audit := contactAudit "Substrate.CanonicalPackages.quantum_reset_changes_geometry / geometry_reset_changes_quantum"

theorem witness_semantics (a : Fin 2122) (c : Channel) :
    (witness a c).crossed = true ↔
      ∃ p : Carrier, p ∈ (CanonicalPackages.package a).formedR ∧
        readAfter a c p ≠ readBefore a c p := flag_true_iff _

theorem actual_vii_contact_witness (a : Fin 2122) (c : Channel) :
    (witness a c).WellFormed := by
  refine ⟨?_, rfl, (witness_semantics a c).mpr (actual_crossing a c), ?_, ?_⟩
  · simp only [VII.ContactSurface.WellFormed, witness]
    decide
  · simp only [witness]
    decide
  · simp [witness, contactAudit]

/-- Exact source NI semantics: a certified VII record must cover this concrete
inventory and report its mathematically earned observedContact value.
All source coverage/budget/horizon/escape/audit gates remain conjuncts of
Certified. None is filled with a default value, and no truth is claimed for it. -/
def CertifiedNoninteraction (a : Fin 2122) : Prop :=
  ∃ c : VII.ContactCoverageCertificate,
    c.coveredChannels = channelIds ∧
    c.observedContact = evidencedContactB a ∧ c.Certified

/-- A positive actual channel witness defeats EVERY inventory-matched truthful
VII NI certificate, regardless of its other six certificate gates. -/
theorem no_certified_noninteraction (a : Fin 2122) : ¬ CertifiedNoninteraction a := by
  rintro ⟨c, _, hc, hcert⟩
  have hn := VII.certified_has_no_observed_contact hcert
  rw [hc, (evidenced_contact_semantics a).2] at hn
  cases hn

def noninteractionCertifiedB (a : Fin 2122) : Bool := flag (CertifiedNoninteraction a)

theorem noninteraction_flag_semantics (a : Fin 2122) :
    (noninteractionCertifiedB a = true ↔ CertifiedNoninteraction a) ∧
    (noninteractionCertifiedB a = false ↔ ¬ CertifiedNoninteraction a) ∧
      noninteractionCertifiedB a = false :=
  ⟨flag_true_iff _, flag_false_iff _,
    (flag_false_iff _).mpr (no_certified_noninteraction a)⟩

/-- Concrete all-preparation null claim, refuted on each actual channel. This
also witnesses why any claimed exhaustive no-contact inventory is false. -/
theorem every_channel_null_false (a : Fin 2122) (c : Channel) :
    ¬ ∀ p ∈ (CanonicalPackages.package a).formedR,
      readAfter a c p = readBefore a c p := by
  intro hn
  obtain ⟨p, hp, hne⟩ := actual_crossing a c
  exact hne (hn p hp)

end TrackA

namespace TrackB
open Process
open Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal
open Operational.Experiments.Physical.Nominal.Join

abbrev Channel := Unit
def inventory : List Channel := [()]
def channelId (_ : Channel) : Nat := 1
def channelIds : List Nat := inventory.map channelId

theorem inventory_exact (c : Channel) : c ∈ inventory := by
  cases c
  simp [inventory]

/-- One channel is the complete original 4096-context, 20480-primitive assay;
this is not a singleton selected tomography probability. Comparisons below
are between alternative preparations, with the original per-run funding. -/
def protocol (_ : Channel) := CalibratedWitness.Assay.program
def payload (_ : Channel) (n : PositiveCarrier) : ℝ := Funded.candidate.observable n

theorem protocol_count (c : Channel) : (protocol c).length = 20480 :=
  CalibratedWitness.Assay.program_length

theorem payload_is_actual_assay (c : Channel) (n : PositiveCarrier) :
    payload c n = ∑ r : ProductFrame.Settings,
      CalibratedWitness.Assay.expectation n.val r := by
  rw [CalibratedWitness.Assay.total_expectation]
  exact Funded.observable_return n

/-- Shared-carrier contact with an ACTUAL measured payload: the two native
formed preparations agree at both parent interfaces but their original assay
payloads differ. No shared ambient type is sufficient for this predicate. -/
def Crossed (c : Channel) : Prop :=
  ∃ n m : PositiveCarrier,
    n ∈ Funded.candidate.package.formedR ∧ m ∈ Funded.candidate.package.formedR ∧
    quantumParent n = quantumParent m ∧ geometryParent n = geometryParent m ∧
    payload c n ≠ payload c m

theorem actual_payloads (c : Channel) :
    payload c coherent = -(1 / 16 : ℝ) ∧ payload c classical = 31 / 16 := by
  constructor
  · exact (Funded.observable_return coherent).trans coherent_witness
  · exact (Funded.observable_return classical).trans classical_witness

theorem actual_crossing (c : Channel) : Crossed c := by
  refine ⟨coherent, classical, Controls.coherent_formed, Controls.classical_formed,
    same_quantum, same_geometry, ?_⟩
  rw [(actual_payloads c).1, (actual_payloads c).2]
  norm_num

def Contact : Prop := ∃ c ∈ inventory, Crossed c
theorem contact : Contact := ⟨(), inventory_exact (), actual_crossing ()⟩
def evidencedContactB : Bool := flag Contact

theorem evidenced_contact_semantics :
    (evidencedContactB = true ↔ Contact) ∧ evidencedContactB = true :=
  ⟨flag_true_iff _, (flag_true_iff _).mpr contact⟩

def witness (c : Channel) : VII.ContactWitness where
  surface :=
    { leftTheory := 1, rightTheory := 2
      leftInterface := 1, rightInterface := 2
      crossingRelation := "Actual native formed sources; equal parent payloads; distinct funded joint assay payloads"
      admissible := true }
  eventId := channelId c
  sourceId := 64
  crossed := flag (Crossed c)
  payloadDescription := "Complete original signed-score assay expectation: -1/16 versus31/16"
  audit := contactAudit "Operational.NominalJoinReadouts.coherent_witness / classical_witness; WitnessAssay.total_expectation"

theorem witness_semantics (c : Channel) :
    (witness c).crossed = true ↔ Crossed c := flag_true_iff _

theorem actual_vii_contact_witness (c : Channel) : (witness c).WellFormed := by
  refine ⟨?_, rfl, (witness_semantics c).mpr (actual_crossing c), ?_, ?_⟩
  · simp only [VII.ContactSurface.WellFormed, witness]
    decide
  · simp only [witness]
    decide
  · simp [witness, contactAudit]

def CertifiedNoninteraction : Prop :=
  ∃ c : VII.ContactCoverageCertificate,
    c.coveredChannels = channelIds ∧
    c.observedContact = evidencedContactB ∧ c.Certified

theorem no_certified_noninteraction : ¬ CertifiedNoninteraction := by
  rintro ⟨c, _, hc, hcert⟩
  have hn := VII.certified_has_no_observed_contact hcert
  rw [hc, evidenced_contact_semantics.2] at hn
  cases hn

def noninteractionCertifiedB : Bool := flag CertifiedNoninteraction

theorem noninteraction_flag_semantics :
    (noninteractionCertifiedB = true ↔ CertifiedNoninteraction) ∧
    (noninteractionCertifiedB = false ↔ ¬ CertifiedNoninteraction) ∧
      noninteractionCertifiedB = false :=
  ⟨flag_true_iff _, flag_false_iff _,
    (flag_false_iff _).mpr no_certified_noninteraction⟩

/-- Original actual payment is carried through this contact bridge. The
alternative-source comparison does not charge a different protocol to it. -/
theorem actual_funding_retained :
    Funded.candidate.BudgetPaid ∧
      (∀ s : Operational.Experiments.Schedule, Funded.candidate.cost s = 20481 ∧
        Funded.candidate.paid s = 20481 ∧ Funded.candidate.allowance s = 32768) :=
  ⟨Funded.budget_paid, fun s => ⟨Funded.cost_return s, Funded.paid_return s, rfl⟩⟩

end TrackB
end SixBirdsQGGR.Packages.L8ContactConstruction



/-!
Original L8, source only. Staged import names above refer to immutable P4057
TrackAObstructions.lean and P4066 ContactProtocols.lean, respectively.
Declared unit: one invocation of a native exact-access preparation, canonical
reset, or original parent readout. This is model accounting under original
ideal exact-access premises, not a finite-precision hardware synthesis claim.
All resources below are per selector/alternative model, never one wallet
reused to claim a simultaneous run of every selector.
-/
noncomputable section
namespace SixBirdsQGGR.Packages.L8TrackAProvenancePayment
open Substrate

abbrev Carrier := InputFamily.Preparation
abbrev GeometryValue := CanonicalPackages.GeometryValue
abbrev QuantumValue := CanonicalPackages.QuantumValue

/-- Concrete adopted source criterion: Cartesian preparation coverage and
noninterference of the original SourcePlan interface. The literal access has
one preparation knob and a Unit geometry knob, whose declared output is the
actual geometry of the fixed original point0 reference. It is not independent. -/
def sources (a : Fin 2122) :
    SourcePlan Carrier QuantumValue GeometryValue Carrier Unit Unit :=
  L8TrackAObstructions.directPlan a
    (fun _ => InputFamily.qG InputCode.retainedK a (BornCalculus.simplexPoint 0))

theorem actual_source_full_access (a : Fin 2122) :
    Function.Surjective
      (fun p : Carrier × Unit × Unit => (sources a).prepare p.1 p.2.1 p.2.2) :=
  L8TrackAObstructions.direct_plan_has_full_access a _

theorem actual_source_not_independent (a : Fin 2122) :
    ¬ (sources a).Independent
      (InputFamily.qQ a) (InputFamily.qG InputCode.retainedK a) :=
  L8TrackAObstructions.direct_plan_not_independent a _

inductive Invocation where
  | prepare | quantumReset | geometryReset | quantumRead | geometryRead
  deriving Repr, DecidableEq

def program : Bool → List Invocation
  | false => [.prepare, .quantumReset, .geometryRead]
  | true => [.prepare, .geometryReset, .quantumRead]

abbrev Result := Sum QuantumValue GeometryValue

structure Machine where
  state : Carrier
  result : Option Result
  history : List Result

/-- Each native primitive has an independently specified action/readout.
Preparation uses precisely the original input p under exact preparation access. -/
def step (a : Fin 2122) (p : Carrier) : Invocation → Machine → Machine
  | .prepare, _ => ⟨p, none, []⟩
  | .quantumReset, m => { m with state := ParentSections.quantumReset a m.state }
  | .geometryReset, m => { m with state := ParentSections.geometryReset m.state }
  | .quantumRead, m =>
      { m with result := some (.inl (InputFamily.qQ a m.state))
               history := m.history ++ [.inl (InputFamily.qQ a m.state)] }
  | .geometryRead, m =>
      { m with result := some (.inr (InputFamily.qG InputCode.retainedK a m.state))
               history := m.history ++ [.inr (InputFamily.qG InputCode.retainedK a m.state)] }

def execute (a : Fin 2122) (p : Carrier) (c : Bool) : Machine :=
  (program c).foldl (fun m i => step a p i m) ⟨p, none, []⟩

/-- Before and after observations are BOTH executed and charged. -/
def contactProgram : Bool → List Invocation
  | false => [.prepare, .geometryRead, .quantumReset, .geometryRead]
  | true => [.prepare, .quantumRead, .geometryReset, .quantumRead]

def executeContact (a : Fin 2122) (p : Carrier) (c : Bool) : Machine :=
  (contactProgram c).foldl (fun m i => step a p i m) ⟨p, none, []⟩

theorem contact_trace_geometry (a : Fin 2122) (p : Carrier) :
    (executeContact a p false).history =
      [.inr (L8ContactConstruction.TrackA.readBefore a false p),
       .inr (L8ContactConstruction.TrackA.readAfter a false p)] := rfl

theorem contact_trace_quantum (a : Fin 2122) (p : Carrier) :
    (executeContact a p true).history =
      [.inl (L8ContactConstruction.TrackA.readBefore a true p),
       .inl (L8ContactConstruction.TrackA.readAfter a true p)] := rfl

theorem geometry_contact_program_return (a : Fin 2122) (p : Carrier) :
    (execute a p false).result =
      some (.inr (L8ContactConstruction.TrackA.readAfter a false p)) := rfl

theorem selected_program_return (a : Fin 2122) (p : Carrier) :
    (execute a p true).result =
      some (.inl (InputFamily.qQ a (ParentSections.geometryReset p))) := rfl

def selectedReadout (a : Fin 2122) (p : Carrier) : ℝ :=
  InputFamily.qQ a (execute a p true).state 0 0

theorem selected_readout_return (a : Fin 2122) (p : Carrier) :
    selectedReadout a p = L8TrackAObstructions.observable a p := rfl

def unitCost (_ : Invocation) : Nat := 1
def charge (word : List Invocation) : Nat := (word.map unitCost).sum
def allowance : Nat := 16

theorem program_length (c : Bool) : (program c).length = 3 := by
  cases c <;> rfl

theorem program_charge (c : Bool) : charge (program c) = 3 := by
  cases c <;> rfl

/-- Separate injective payment for the selected three-invocation assay. -/
def selectedDebit (i : Fin (program true).length) : Fin allowance :=
  ⟨i.val, lt_of_lt_of_le i.isLt (by decide)⟩

theorem selected_debit_injective : Function.Injective selectedDebit := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin allowance => k.val) h

def selectedDebited : Finset (Fin allowance) := Finset.univ.image selectedDebit

theorem selected_paid_count : selectedDebited.card = 3 := by
  rw [selectedDebited, Finset.card_image_of_injective _ selected_debit_injective,
    Finset.card_univ, Fintype.card_fin, program_length]

theorem every_selected_invocation_paid (i : Fin (program true).length) :
    selectedDebit i ∈ selectedDebited :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

/-- Complete contact inventory: eight invocations with two fresh preparations,
both before readouts and both after readouts. The selected assay is separate. -/
def inventoryProgram : List Invocation := contactProgram false ++ contactProgram true

def inventoryDebit (i : Fin inventoryProgram.length) : Fin allowance :=
  ⟨i.val + 3, by have hi := i.isLt; change i.val < 8 at hi; change i.val + 3 < 16; omega⟩

theorem inventory_debit_injective : Function.Injective inventoryDebit := by
  intro i j h
  apply Fin.ext
  have he := congrArg (fun k : Fin allowance => k.val) h
  change i.val + 3 = j.val + 3 at he
  omega

def inventoryDebited : Finset (Fin allowance) := Finset.univ.image inventoryDebit

theorem inventory_payment :
    charge inventoryProgram = 8 ∧ inventoryDebited.card = 8 ∧
      inventoryDebited.card ≤ allowance := by
  have hcard : inventoryDebited.card = 8 := by
    rw [inventoryDebited, Finset.card_image_of_injective _ inventory_debit_injective,
      Finset.card_univ, Fintype.card_fin]
    rfl
  exact ⟨rfl, hcard, by rw [hcard]; decide⟩

theorem every_inventory_invocation_paid (i : Fin inventoryProgram.length) :
    inventoryDebit i ∈ inventoryDebited :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem selected_contact_debits_disjoint : Disjoint selectedDebited inventoryDebited := by
  apply Finset.disjoint_left.mpr
  intro token hs hc
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
  have he : selectedDebit i = inventoryDebit j := hi.trans hj.symm
  have hv := congrArg (fun k : Fin allowance => k.val) he
  have hb := i.isLt
  change i.val < 3 at hb
  change i.val = j.val + 3 at hv
  omega

theorem joint_payment :
    (selectedDebited ∪ inventoryDebited).card = 11 ∧
      charge (program true) + charge inventoryProgram ≤
        (selectedDebited ∪ inventoryDebited).card ∧
      (selectedDebited ∪ inventoryDebited).card ≤ allowance := by
  have hcard : (selectedDebited ∪ inventoryDebited).card = 11 := by
    rw [Finset.card_union_of_disjoint selected_contact_debits_disjoint,
      selected_paid_count, inventory_payment.2.1]
  rw [hcard, program_charge, inventory_payment.1]
  exact ⟨rfl, Nat.le_refl 11, by decide⟩

/-- Explicit joint trace tags distinguish the selected assay from its two
contact comparisons, each with its own preparation input. -/
def taggedCaseProgram : List (Fin 3 × Invocation) :=
  (program true).map (fun i => (0, i)) ++
    (contactProgram false).map (fun i => (1, i)) ++
    (contactProgram true).map (fun i => (2, i))

theorem tagged_case_length : taggedCaseProgram.length = 11 := rfl

def caseHistory (a : Fin 2122) (inputs : Fin 3 → Carrier) : List Result :=
  (execute a (inputs 0) true).history ++
    (executeContact a (inputs 1) false).history ++
    (executeContact a (inputs 2) true).history

theorem case_history_return (a : Fin 2122) (inputs : Fin 3 → Carrier) :
    caseHistory a inputs =
      [.inl (InputFamily.qQ a (ParentSections.geometryReset (inputs 0))),
       .inr (L8ContactConstruction.TrackA.readBefore a false (inputs 1)),
       .inr (L8ContactConstruction.TrackA.readAfter a false (inputs 1)),
       .inl (L8ContactConstruction.TrackA.readBefore a true (inputs 2)),
       .inl (L8ContactConstruction.TrackA.readAfter a true (inputs 2))] := rfl

def caseInvocation (i : Fin 11) : Fin 3 × Invocation :=
  taggedCaseProgram[i.val]'(by rw [tagged_case_length]; exact i.isLt)

def corpusProgram : List (Fin 2122 × (Fin 3 × Invocation)) :=
  (List.finRange 2122).flatMap (fun a => taggedCaseProgram.map (fun i => (a, i)))

def corpusHistory (inputs : Fin 2122 → Fin 3 → Carrier) :
    List (Fin 2122 × List Result) :=
  (List.finRange 2122).map (fun a => (a, caseHistory a (inputs a)))

theorem corpus_length : corpusProgram.length = 23342 := by
  rw [corpusProgram, List.length_flatMap]
  simp only [List.length_map, tagged_case_length, List.map_const', List.sum_replicate,
    List.length_finRange]
  norm_num

def corpusCharge : Nat := (corpusProgram.map (fun _ => (1 : Nat))).sum
def corpusAllowance : Nat := 32768

theorem corpus_charge : corpusCharge = 23342 := by
  rw [corpusCharge, List.map_const', List.sum_replicate, corpus_length]
  rfl

/-- This is a NEW Track-A corpus account, disjoint in resource identity from
the Track-B apparatus account. Capacity equality does not identify the units. -/
def corpusDebit (a : Fin 2122) (i : Fin 11) : Fin corpusAllowance :=
  ⟨11 * a.val + i.val, by
    have ha := a.isLt
    have hi := i.isLt
    change 11 * a.val + i.val < 32768
    omega⟩

def instrumentedCorpusInvocation (a : Fin 2122) (i : Fin 11) :
    (Fin 2122 × (Fin 3 × Invocation)) × Fin corpusAllowance :=
  ((a, caseInvocation i), corpusDebit a i)

theorem instrumentation_preserves_primitive (a : Fin 2122) (i : Fin 11) :
    (instrumentedCorpusInvocation a i).1 = (a, caseInvocation i) ∧
      (instrumentedCorpusInvocation a i).2 = corpusDebit a i := ⟨rfl, rfl⟩

theorem corpus_debit_injective :
    Function.Injective (fun p : Fin 2122 × Fin 11 => corpusDebit p.1 p.2) := by
  intro p q h
  have he := congrArg (fun i : Fin corpusAllowance => i.val) h
  change 11 * p.1.val + p.2.val = 11 * q.1.val + q.2.val at he
  have hp := p.2.isLt
  have hq := q.2.isLt
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    omega

/-- The index type is finite independently of an expanded 23342-element enumeration. -/
local instance instCorpusIndexFintype : Fintype (Fin 2122 × Fin 11) := Fintype.ofFinite _

def corpusDebited : Finset (Fin corpusAllowance) :=
  Finset.univ.image (fun p : Fin 2122 × Fin 11 => corpusDebit p.1 p.2)

theorem corpus_paid_count : corpusDebited.card = 23342 := by
  rw [corpusDebited, Finset.card_image_of_injective _ corpus_debit_injective,
    Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_fin, Nat.card_fin]

theorem every_corpus_invocation_paid (a : Fin 2122) (i : Fin 11) :
    corpusDebit a i ∈ corpusDebited :=
  Finset.mem_image.mpr ⟨(a, i), Finset.mem_univ _, rfl⟩

theorem full_retained_corpus_payment :
    corpusCharge = 11 * 2122 ∧ corpusCharge = corpusDebited.card ∧
      corpusDebited.card ≤ corpusAllowance := by
  rw [corpus_charge, corpus_paid_count]
  exact ⟨rfl, rfl, by decide⟩

abbrev Data := StrictPackageData Carrier Carrier QuantumValue GeometryValue Bool Unit
  ℝ Carrier Carrier Unit Unit CanonicalPackages.QuantumClaim
  CanonicalPackages.GeometryClaim CanonicalPackages.JoinClaim Bool Bool (Sum Bool Bool) Bool

/-- Exact original selected candidate. Its word is [true], not an encoded
answer. The executed full Born readout costs one native invocation, and the
reported scalar is its (0,0) entry. Source and payment targets are not fields. -/
def candidate (a : Fin 2122) : Data where
  package := CanonicalPackages.package a
  namedRefinement := InputFamily.join a
  schedule := L8TrackAObstructions.schedule a
  program _ := [true]
  probe p := InputFamily.qQ a p 0 0
  sources := sources a
  preparationCost := 1
  readoutCost := 1
  unitCost _ := 1
  paid _ := selectedDebited.card
  allowance _ := allowance
  costUnit := "native exact-access preparation/reset/parent-readout invocations"

theorem candidate_observable (a : Fin 2122) (p : Carrier) :
    (candidate a).observable p = selectedReadout a p := rfl

theorem selected_cost_matched (a : Fin 2122) (s : Unit) :
    (candidate a).cost s = charge (program true) := rfl

theorem selected_budget_paid (a : Fin 2122) : (candidate a).BudgetPaid := by
  refine ⟨by
    change "native exact-access preparation/reset/parent-readout invocations" ≠ ""
    decide, ?_⟩
  intro p
  change 3 ≤ selectedDebited.card ∧ selectedDebited.card ≤ allowance
  rw [selected_paid_count]
  exact ⟨Nat.le_refl 3, by decide⟩

theorem candidate_source_false (a : Fin 2122) :
    ¬ (candidate a).sources.Independent (candidate a).package.qA (candidate a).package.qB :=
  actual_source_not_independent a

theorem candidate_antiProduct_false (a : Fin 2122) : ¬ (candidate a).AntiProduct := by
  intro h
  exact h.2.2.1
    (L8TrackAObstructions.every_readout_factors_identity a (candidate a).observable)

theorem no_strict_certificate (a : Fin 2122) : ¬ (candidate a).Certificate :=
  (candidate a).source_failure_not_certificate (candidate_source_false a)

/-- Same previously frozen all2122 family and horizon; full strict-package
obstruction is now returned with source/payment data, without changing scope. -/
theorem original_family_noStrict :
    L8TrackAObstructions.family.NoStrictJoin
      (fun a => (candidate a).package.PackageJoin) (fun a => (candidate a).Certificate) := by
  rintro ⟨a, _, _, hc⟩
  exact candidate_antiProduct_false a hc.2.1

theorem original_family_has_lawful :
    ¬ L8TrackAObstructions.family.NoLawfulRefinement
      (fun a => (candidate a).package.PackageJoin) :=
  L8TrackAObstructions.identity_family_lawful

end SixBirdsQGGR.Packages.L8TrackAProvenancePayment



/-!
All-field original L8 selected-family assembly, UNCOMPILED.
Imports denote the immutable P4057/P4066 APIs and this packet's producer.
P3964 classifier and priority proofs are consumed unchanged, never re-proved.
The complete census here is of the newly declared selected canonical family;
it is not the historical static/L6 census or a physical verdict.
-/
noncomputable section
namespace SixBirdsQGGR.Packages.L8Assessments
open JoinClassification

namespace TrackA

def Obstruction : Prop :=
  L8TrackAObstructions.family.NoLawfulRefinement
      (fun a => (L8TrackAProvenancePayment.candidate a).package.PackageJoin) ∨
    L8TrackAObstructions.family.NoStrictJoin
      (fun a => (L8TrackAProvenancePayment.candidate a).package.PackageJoin)
      (fun a => (L8TrackAProvenancePayment.candidate a).Certificate)

theorem obstruction : Obstruction := Or.inr L8TrackAProvenancePayment.original_family_noStrict

def assessment (a : Fin 2122) : JoinAssessment where
  evidencedContact := L8ContactConstruction.TrackA.evidencedContactB a
  commonRefinement := L8SemanticConstruction.TrackA.commonRefinementB a
  composite := L8SemanticConstruction.TrackA.compositeB a
  objecthood := L8SemanticConstruction.TrackA.objecthoodB a
  retention := L8SemanticConstruction.TrackA.retentionB a
  antiProduct := L8SemanticConstruction.semanticFlag (L8TrackAProvenancePayment.candidate a).AntiProduct
  sourceIndependent := L8SemanticConstruction.semanticFlag
    ((L8TrackAProvenancePayment.candidate a).sources.Independent
      (L8TrackAProvenancePayment.candidate a).package.qA (L8TrackAProvenancePayment.candidate a).package.qB)
  budgetPaid := L8SemanticConstruction.semanticFlag (L8TrackAProvenancePayment.candidate a).BudgetPaid
  obstructionPresent := L8SemanticConstruction.semanticFlag Obstruction
  noninteractionCertified := L8ContactConstruction.TrackA.noninteractionCertifiedB a

/-- All ten exported Boolean fields have exact actual-domain meanings.
False antiProduct/source/noninteraction values are proved negations, not
missing-data flags. The exact family, q/s and source-plan choices persist. -/
theorem every_field_semantics (a : Fin 2122) :
    ((assessment a).evidencedContact = true ↔ L8ContactConstruction.TrackA.Contact a) ∧
    ((assessment a).commonRefinement = true ↔
      CommonRefinement (L8TrackAProvenancePayment.candidate a).package.qA (L8TrackAProvenancePayment.candidate a).package.qB
        (L8TrackAProvenancePayment.candidate a).namedRefinement) ∧
    ((assessment a).composite = true ↔ (L8TrackAProvenancePayment.candidate a).package.PackageJoin) ∧
    ((assessment a).objecthood = true ↔ (L8TrackAProvenancePayment.candidate a).package.Formed) ∧
    ((assessment a).retention = true ↔ L8SemanticConstruction.TrackA.Retention a) ∧
    ((assessment a).antiProduct = true ↔ (L8TrackAProvenancePayment.candidate a).AntiProduct) ∧
    ((assessment a).sourceIndependent = true ↔
      (L8TrackAProvenancePayment.candidate a).sources.Independent
        (L8TrackAProvenancePayment.candidate a).package.qA (L8TrackAProvenancePayment.candidate a).package.qB) ∧
    ((assessment a).budgetPaid = true ↔ (L8TrackAProvenancePayment.candidate a).BudgetPaid) ∧
    ((assessment a).obstructionPresent = true ↔ Obstruction) ∧
    ((assessment a).noninteractionCertified = true ↔ L8ContactConstruction.TrackA.CertifiedNoninteraction a) :=
  ⟨(L8ContactConstruction.TrackA.evidenced_contact_semantics a).1,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    (L8ContactConstruction.TrackA.noninteraction_flag_semantics a).1⟩

theorem every_field_value (a : Fin 2122) :
    (assessment a).evidencedContact = true ∧ (assessment a).commonRefinement = true ∧
    (assessment a).composite = true ∧ (assessment a).objecthood = true ∧
    (assessment a).retention = true ∧ (assessment a).antiProduct = false ∧
    (assessment a).sourceIndependent = false ∧ (assessment a).budgetPaid = true ∧
    (assessment a).obstructionPresent = true ∧ (assessment a).noninteractionCertified = false :=
  ⟨(L8ContactConstruction.TrackA.evidenced_contact_semantics a).2,
    (L8SemanticConstruction.TrackA.four_flags_paid a).1,
    (L8SemanticConstruction.TrackA.four_flags_paid a).2.1,
    (L8SemanticConstruction.TrackA.four_flags_paid a).2.2.1,
    (L8SemanticConstruction.TrackA.four_flags_paid a).2.2.2,
    (L8SemanticConstruction.semanticFlag_false_iff _).mpr (L8TrackAProvenancePayment.candidate_antiProduct_false a),
    (L8SemanticConstruction.semanticFlag_false_iff _).mpr (L8TrackAProvenancePayment.candidate_source_false a),
    (L8SemanticConstruction.semanticFlag_true_iff _).mpr (L8TrackAProvenancePayment.selected_budget_paid a),
    (L8SemanticConstruction.semanticFlag_true_iff _).mpr obstruction,
    (L8ContactConstruction.TrackA.noninteraction_flag_semantics a).2.2⟩

theorem classifies (a : Fin 2122) :
    JoinAssessment.classify (assessment a) = JoinStatus.obstructed :=
  JoinAssessment.obstruction_status_constructor
    (L8ContactConstruction.TrackA.noninteraction_flag_semantics a).2.2
    ((L8SemanticConstruction.semanticFlag_true_iff _).mpr obstruction)

/-- Original priority application, including the higher NI guard. This is
an application of P3964's exact iff theorem, not another priority proof. -/
theorem priority_guards (a : Fin 2122) :
    JoinAssessment.ReportCondition (assessment a) .obstructed :=
  (JoinAssessment.classify_iff_reportCondition _ _).mp (classifies a)

end TrackA

namespace TrackB
open Operational.Experiments.Physical.Nominal.Join
abbrev family := L8SemanticConstruction.TrackB.paymentFamily true
abbrev models := L8SemanticConstruction.TrackB.paymentModel

def Obstruction : Prop :=
  family.NoLawfulRefinement (fun b => (models b).package.PackageJoin) ∨
    family.NoStrictJoin (fun b => (models b).package.PackageJoin) (fun b => (models b).Certificate)

theorem no_obstruction : ¬ Obstruction := by
  rintro (h | h)
  · exact (family.lawful_witness_refutes_obstruction true
      ((L8SemanticConstruction.TrackB.payment_family_within true true).mpr rfl) package_join) h
  · exact L8SemanticConstruction.TrackB.paid_family_not_obstructed h

def assessment : JoinAssessment where
  evidencedContact := L8ContactConstruction.TrackB.evidencedContactB
  commonRefinement := L8SemanticConstruction.TrackB.commonRefinementB
  composite := L8SemanticConstruction.TrackB.compositeB
  objecthood := L8SemanticConstruction.TrackB.objecthoodB
  retention := L8SemanticConstruction.TrackB.retentionB
  antiProduct := L8SemanticConstruction.TrackB.antiProductB
  sourceIndependent := L8SemanticConstruction.TrackB.sourceIndependentB
  budgetPaid := L8SemanticConstruction.TrackB.budgetPaidB
  obstructionPresent := L8SemanticConstruction.semanticFlag Obstruction
  noninteractionCertified := L8ContactConstruction.TrackB.noninteractionCertifiedB

theorem every_field_semantics :
    (assessment.evidencedContact = true ↔ L8ContactConstruction.TrackB.Contact) ∧
    (assessment.commonRefinement = true ↔ CommonRefinement
      Funded.candidate.package.qA Funded.candidate.package.qB Funded.candidate.namedRefinement) ∧
    (assessment.composite = true ↔ Funded.candidate.package.PackageJoin) ∧
    (assessment.objecthood = true ↔ Funded.candidate.package.Formed) ∧
    (assessment.retention = true ↔ L8SemanticConstruction.TrackB.Retention) ∧
    (assessment.antiProduct = true ↔ Funded.candidate.AntiProduct) ∧
    (assessment.sourceIndependent = true ↔ Funded.candidate.sources.Independent
      Funded.candidate.package.qA Funded.candidate.package.qB) ∧
    (assessment.budgetPaid = true ↔ Funded.candidate.BudgetPaid) ∧
    (assessment.obstructionPresent = true ↔ Obstruction) ∧
    (assessment.noninteractionCertified = true ↔ L8ContactConstruction.TrackB.CertifiedNoninteraction) :=
  ⟨L8ContactConstruction.TrackB.evidenced_contact_semantics.1,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8ContactConstruction.TrackB.noninteraction_flag_semantics.1⟩

theorem strict_eligible : JoinAssessment.StrictEligible assessment :=
  ⟨L8ContactConstruction.TrackB.evidenced_contact_semantics.2,
    L8SemanticConstruction.TrackB.seven_flags_paid.2.1,
    L8SemanticConstruction.TrackB.seven_flags_paid.2.2.1,
    L8SemanticConstruction.TrackB.seven_flags_paid.2.2.2.1,
    L8SemanticConstruction.TrackB.seven_flags_paid.2.2.2.2.1,
    L8SemanticConstruction.TrackB.seven_flags_paid.2.2.2.2.2.1,
    L8SemanticConstruction.TrackB.seven_flags_paid.2.2.2.2.2.2⟩

theorem classifies : JoinAssessment.classify assessment = JoinStatus.strictJoin :=
  JoinAssessment.strict_status_constructor
    L8ContactConstruction.TrackB.noninteraction_flag_semantics.2.2
    ((L8SemanticConstruction.semanticFlag_false_iff _).mpr no_obstruction) strict_eligible

theorem priority_guards : JoinAssessment.ReportCondition assessment .strictJoin :=
  (JoinAssessment.classify_iff_reportCondition _ _).mp classifies

end TrackB

/-- A theorem-backed full seven-status distribution over the declared finite
family of2122 selected Track-A package attempts; all simplex states remain
inside each attempt's semantic predicates. This is not a finite state sample. -/
def trackADistribution (s : JoinStatus) : Nat := by
  classical
  exact (Finset.univ.filter
    (fun a : Fin 2122 => JoinAssessment.classify (TrackA.assessment a) = s)).card

theorem track_a_distribution (s : JoinStatus) :
    trackADistribution s = if s = .obstructed then 2122 else 0 := by
  classical
  by_cases hs : s = .obstructed
  · subst s
    simp [trackADistribution, TrackA.classifies]
  · have hn : JoinStatus.obstructed ≠ s := Ne.symm hs
    simp [trackADistribution, TrackA.classifies, hs, hn]

/-- Track B is one original funded package attempt over the entire positive
nominal carrier, not one attempt per preparation or per tomography setting. -/
def trackBDistribution (s : JoinStatus) : Nat :=
  if JoinAssessment.classify TrackB.assessment = s then 1 else 0

theorem track_b_distribution (s : JoinStatus) :
    trackBDistribution s = if s = .strictJoin then 1 else 0 := by
  simp only [trackBDistribution, TrackB.classifies, eq_comm]

end SixBirdsQGGR.Packages.L8Assessments



/-!
Original V2.L8.STATUS WITHOUT recombination, UNCOMPILED.
NoRecombination is immutable P3964; SemanticCore is P4057; ContactProtocols is
P4066. The original ten-field classifier/priorities are consumed unchanged.

Frozen obstruction inventory: the original typed disjunction noLawful OR
noStrict, on the singleton restricted candidate below, size1/horizon1.
Accessible anti-product witnesses quantify over ALL P3964 legal finite
adaptive observation profiles/postprocessings. NoStrict is proved, retained
and active: truthful classification is obstructed under this inventory.
It must not be suppressed merely to obtain the illustrative lawfulComposite.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Packages.L8WithoutRecombination
open Process Operational.Experiments.Physical
open Operational.Experiments.Physical.Nominal
open Operational.Experiments.Physical.Nominal.Join

/-! Exact staged alias: no classifier definitions are copied. -/
abbrev Observation := JoinClassification.TrackB.Observation

/-- All original package routes are still admitted: computational dephasing
is an actual control-block-preserving Kraus channel, with the SAME native
package action square. No missing recombination assay invalidates the package. -/
theorem original_package_action_admitted (n : PositiveCarrier) :
    (positiveRepresent (package.action () n)).val =
      FinalOperations.apply FinalBlockChannels.computational.val.operator
        (JoinClassification.TrackB.raw n) := by
  exact (dephased_matrix n).trans
    (FinalBlockChannels.computational_update (JoinClassification.TrackB.raw n)).symm

def sectorObservation (c : Qubit) : Observation where
  tree := .stop
  nonRecombining := trivial
  leaf := ()
  left := identityChoi
  right := identityChoi
  sector := c

/-- Actual trusted identity-laboratory computational event, not a constant
probe or a global process trace. Empty words mean identity laboratory slots. -/
theorem sector_observation_native (c : Qubit) (n : PositiveCarrier) :
    JoinClassification.TrackB.observe (sectorObservation c) n = geometryParent n c := by
  have hb : bornFinal identityChoi identityChoi (sectorEffect c)
      (matrix n.val.val) = sectorWeight (matrix n.val.val) c := by
    rw [← source_matrix n.val]
    exact identity_labs_sector_readout _ (source n.val).normalized (source n.val).control c
  have hg := congrArg Complex.re (geometry_return n.val c)
  change (bornFinal identityChoi identityChoi (sectorEffect c)
    (InstrumentTrees.branch .stop () (matrix n.val.val))).re = geometryParent n c
  have he : InstrumentTrees.branch .stop () (matrix n.val.val) = matrix n.val.val :=
    InstrumentTrees.branch_stop _ _
  rw [he, hb]
  exact hg.symm

/-- Concrete original source witnesses are fixed before assessment. The
existing native weight split gives an actual differing computational detector
coordinate while its normalized quantum parent remains identical. -/
theorem source_contact_exists : ∃ n m : PositiveCarrier, ∃ c : Qubit,
    quantumParent n = quantumParent m ∧ geometryParent n c ≠ geometryParent m c := by
  obtain ⟨n, m, hq, hg⟩ := native_weight_split
  have hc : ∃ c : Qubit, geometryParent n c ≠ geometryParent m c := by
    classical
    by_contra hn
    push_neg at hn
    exact hg (funext hn)
  obtain ⟨c, hc⟩ := hc
  exact ⟨n, m, c, hq, hc⟩

def leftSource : PositiveCarrier := Classical.choose source_contact_exists
def rightSource : PositiveCarrier := Classical.choose (Classical.choose_spec source_contact_exists)
def selectedSector : Qubit := Classical.choose
  (Classical.choose_spec (Classical.choose_spec source_contact_exists))

theorem fixed_source_contact :
    quantumParent leftSource = quantumParent rightSource ∧
      geometryParent leftSource selectedSector ≠ geometryParent rightSource selectedSector :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec source_contact_exists))

def observation : Observation := sectorObservation selectedSector
def payload (n : PositiveCarrier) : ℝ := JoinClassification.TrackB.observe observation n

theorem payload_native (n : PositiveCarrier) : payload n = geometryParent n selectedSector :=
  sector_observation_native selectedSector n

theorem payload_native_protocol (n : PositiveCarrier) :
    payload n = Nominal.protocol n.val [] [] () () .discard 0 .sector selectedSector :=
  payload_native n

/-- Direct endpoint payload contact: the actual native quantum detector
transmits the geometry-parent payload, with an original source pair giving a
nonzero signal while the conditioned quantum parent is fixed. This uses a
legal no-recombination event, not the forbidden full signed-score assay. -/
def Contact : Prop :=
  leftSource ∈ package.formedR ∧ rightSource ∈ package.formedR ∧
    quantumParent leftSource = quantumParent rightSource ∧
    payload leftSource ≠ payload rightSource ∧
    (∀ n, payload n = geometryParent n selectedSector)

theorem contact : Contact := by
  refine ⟨?_, ?_, fixed_source_contact.1, ?_, payload_native⟩
  · change leftSource ∈ Sources.formed
    rw [Sources.formed_exact]
    trivial
  · change rightSource ∈ Sources.formed
    rw [Sources.formed_exact]
    trivial
  · rw [payload_native, payload_native]
    exact fixed_source_contact.2

def contactWitness : L8ContactConstruction.VII.ContactWitness where
  surface :=
    { leftTheory := 1, rightTheory := 2, leftInterface := 1, rightInterface := 2
      crossingRelation := "Native computational quantum event transmits the original geometry-parent payload"
      admissible := true }
  eventId := 1
  sourceId := 64
  crossed := L8SemanticConstruction.semanticFlag Contact
  payloadDescription := "Actual nonzero native detector signal at equal normalized quantum parent; all original source states retained"
  audit := L8ContactConstruction.contactAudit
    "NominalParentRetention.native_weight_split; NominalParentReadouts.geometry_return; SectorReadouts.identity_labs_sector_readout"

theorem contact_witness_semantics : contactWitness.crossed = true ↔ Contact :=
  L8SemanticConstruction.semanticFlag_true_iff _

theorem contact_witness_wellFormed : contactWitness.WellFormed := by
  refine ⟨?_, rfl, contact_witness_semantics.mpr contact, ?_, ?_⟩
  · constructor <;> decide
  · decide
  · simp [contactWitness, L8ContactConstruction.contactAudit]

def evidencedContactB : Bool := L8SemanticConstruction.semanticFlag Contact

/-- Exact original VII null-certificate interface, matched to the single
declared detector channel. A positive native signal refutes the required
observedContact=false gate irrespective of every other certificate field. -/
def CertifiedNoninteraction : Prop :=
  ∃ c : L8ContactConstruction.VII.ContactCoverageCertificate,
    c.coveredChannels = [1] ∧ c.observedContact = evidencedContactB ∧ c.Certified

theorem no_certified_noninteraction : ¬ CertifiedNoninteraction := by
  rintro ⟨c, _, hc, hcert⟩
  have hn := L8ContactConstruction.VII.certified_has_no_observed_contact hcert
  have hp : evidencedContactB = true :=
    (L8SemanticConstruction.semanticFlag_true_iff _).mpr contact
  rw [hc, hp] at hn
  cases hn

/-! Separate actual finite protocol ledger. One source call, two trusted
identity lab slots, one computational-sector effect and one public report.
Each of the two alternative-source contact runs gets a fresh preparation and
its own five invocations. Selected5+contact10=15, paid injectively in NEW16.
No old full-recombination debits/costs/payments are used. -/
inductive Invocation where
  | prepare | leftIdentity | rightIdentity | computationalSector | report
  deriving Repr, DecidableEq

def protocol : List Invocation :=
  [.prepare, .leftIdentity, .rightIdentity, .computationalSector, .report]
def inventoryProtocol : List Invocation := protocol ++ protocol ++ protocol

structure Machine where
  state : PositiveCarrier
  output : Option ℝ

def step (preparedSource : PositiveCarrier) : Invocation → Machine → Machine
  | .prepare, _ => ⟨preparedSource, none⟩
  | .leftIdentity, m => m
  | .rightIdentity, m => m
  | .computationalSector, m =>
      { m with output := some (Nominal.protocol m.state.val [] [] () ()
          .discard 0 .sector selectedSector) }
  | .report, m => m

def execute (n : PositiveCarrier) : Machine :=
  protocol.foldl (fun m i => step n i m) ⟨n, none⟩

theorem actual_execution_return (n : PositiveCarrier) :
    (execute n).output = some (payload n) :=
  congrArg some (payload_native_protocol n).symm

def inventoryOutputs (selectedSource : PositiveCarrier) : List (Option ℝ) :=
  [(execute selectedSource).output, (execute leftSource).output, (execute rightSource).output]

theorem inventory_output_return (n : PositiveCarrier) :
    inventoryOutputs n = [some (payload n), some (payload leftSource), some (payload rightSource)] := by
  simp only [inventoryOutputs, actual_execution_return]
def debit (i : Fin inventoryProtocol.length) : Fin 16 :=
  ⟨i.val, lt_of_lt_of_le i.isLt (by decide)⟩
theorem debit_injective : Function.Injective debit := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun k : Fin 16 => k.val) h
def paidTokens : Finset (Fin 16) := Finset.univ.image debit
theorem paid_count : paidTokens.card = 15 := by
  rw [paidTokens, Finset.card_image_of_injective _ debit_injective,
    Finset.card_univ, Fintype.card_fin]
  rfl
theorem every_invocation_paid (i : Fin inventoryProtocol.length) : debit i ∈ paidTokens :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

def candidate : Funded.Data where
  package := package
  namedRefinement := refinement
  schedule := schedule
  program _ := []
  probe := payload
  sources := Sources.plan
  preparationCost := 1
  readoutCost := 4
  unitCost _ := 1
  paid _ := paidTokens.card
  allowance _ := 16
  costUnit := "declared apparatus invocations"

theorem candidate_observable (n : PositiveCarrier) : candidate.observable n = payload n := rfl
theorem cost_matched (s : Operational.Experiments.Schedule) : candidate.cost s = protocol.length := rfl
theorem budget_paid : candidate.BudgetPaid := by
  refine ⟨by decide, ?_⟩
  intro n
  change 5 ≤ paidTokens.card ∧ paidTokens.card ≤ 16
  rw [paid_count]
  decide
theorem inventory_budget : inventoryProtocol.length = paidTokens.card ∧ paidTokens.card ≤ 16 := by
  rw [paid_count]
  exact ⟨rfl, by decide⟩

/-- VII semantic anti-product, using the named actual dephasing refinement
and canonical schedule. Quantifiers in each fiber test cover the full native
carrier. The existential observable is restricted to the all-adaptive lawful
P3964 observation/postprocessing class, not all arbitrary set observables. -/
def AccessibleAntiProduct : Prop :=
  ∃ f : PositiveCarrier → ℝ, JoinClassification.TrackB.Accessible f ∧
    CommonRefinement quantumParent geometryParent refinement ∧
    StrictObservable quantumParent geometryParent f ∧
    ¬ FactorsOnImage refinement f ∧ ¬ FactorsOnImage schedule f

theorem no_accessible_antiProduct : ¬ AccessibleAntiProduct := by
  rintro ⟨f, hf, _, _, hn, _⟩
  exact hn (JoinClassification.TrackB.accessible_factors hf)

/-- Exact relation to VII's unrestricted semantic existential. The original
full set-observable witness remains on this same carrier, but is outside the
restricted observation alphabet; it is NOT used against restricted noStrict. -/
theorem unrestricted_observable_control :
    (∃ f : PositiveCarrier → ℝ,
      CommonRefinement quantumParent geometryParent refinement ∧
      StrictObservable quantumParent geometryParent f ∧
      ¬ FactorsOnImage refinement f ∧ ¬ FactorsOnImage schedule f) ∧
    ¬ JoinClassification.TrackB.Accessible witness :=
  ⟨⟨witness, package_antiProduct⟩,
    JoinClassification.TrackB.measured_witness_not_accessible⟩

theorem selected_accessible : JoinClassification.TrackB.Accessible candidate.observable := by
  exact JoinClassification.TrackB.observe_accessible observation

theorem selected_antiProduct_false : ¬ candidate.AntiProduct := by
  intro h
  exact h.2.2.1 (JoinClassification.TrackB.accessible_factors selected_accessible)

/-- The selected package remains lawful, source-independent and paid. The
only strict-certificate failure used below is the proved inaccessible novelty. -/
theorem lawful_source_paid :
    candidate.package.PackageJoin ∧
      candidate.sources.Independent candidate.package.qA candidate.package.qB ∧
      candidate.BudgetPaid := ⟨package_join, Sources.independent, budget_paid⟩

def family : RefinementFamily Unit where
  admitted := Set.univ
  size _ := 1
  horizon := 1

theorem within : family.Within () := ⟨Set.mem_univ _, Nat.le_refl 1⟩
theorem noLawful_false : ¬ family.NoLawfulRefinement (fun _ => candidate.package.PackageJoin) :=
  family.lawful_witness_refutes_obstruction () within package_join
theorem noStrict_true :
    family.NoStrictJoin (fun _ => candidate.package.PackageJoin) (fun _ => candidate.Certificate) := by
  rintro ⟨_, _, _, hc⟩
  exact selected_antiProduct_false hc.2.1

def Obstruction : Prop :=
  family.NoLawfulRefinement (fun _ => candidate.package.PackageJoin) ∨
    family.NoStrictJoin (fun _ => candidate.package.PackageJoin) (fun _ => candidate.Certificate)
theorem obstruction : Obstruction := Or.inr noStrict_true

def assessment : JoinClassification.JoinAssessment where
  evidencedContact := evidencedContactB
  commonRefinement := L8SemanticConstruction.TrackB.commonRefinementB
  composite := L8SemanticConstruction.TrackB.compositeB
  objecthood := L8SemanticConstruction.TrackB.objecthoodB
  retention := L8SemanticConstruction.TrackB.retentionB
  antiProduct := L8SemanticConstruction.semanticFlag AccessibleAntiProduct
  sourceIndependent := L8SemanticConstruction.semanticFlag
    (candidate.sources.Independent candidate.package.qA candidate.package.qB)
  budgetPaid := L8SemanticConstruction.semanticFlag candidate.BudgetPaid
  obstructionPresent := L8SemanticConstruction.semanticFlag Obstruction
  noninteractionCertified := L8SemanticConstruction.semanticFlag CertifiedNoninteraction

theorem every_field_semantics :
    (assessment.evidencedContact = true ↔ Contact) ∧
    (assessment.commonRefinement = true ↔ CommonRefinement candidate.package.qA candidate.package.qB candidate.namedRefinement) ∧
    (assessment.composite = true ↔ candidate.package.PackageJoin) ∧
    (assessment.objecthood = true ↔ candidate.package.Formed) ∧
    (assessment.retention = true ↔ L8SemanticConstruction.TrackB.Retention) ∧
    (assessment.antiProduct = true ↔ AccessibleAntiProduct) ∧
    (assessment.sourceIndependent = true ↔ candidate.sources.Independent candidate.package.qA candidate.package.qB) ∧
    (assessment.budgetPaid = true ↔ candidate.BudgetPaid) ∧
    (assessment.obstructionPresent = true ↔ Obstruction) ∧
    (assessment.noninteractionCertified = true ↔ CertifiedNoninteraction) :=
  ⟨L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _,
    L8SemanticConstruction.semanticFlag_true_iff _, L8SemanticConstruction.semanticFlag_true_iff _⟩

theorem every_field_value :
    assessment.evidencedContact = true ∧ assessment.commonRefinement = true ∧
    assessment.composite = true ∧ assessment.objecthood = true ∧ assessment.retention = true ∧
    assessment.antiProduct = false ∧ assessment.sourceIndependent = true ∧
    assessment.budgetPaid = true ∧ assessment.obstructionPresent = true ∧
    assessment.noninteractionCertified = false :=
  ⟨(L8SemanticConstruction.semanticFlag_true_iff _).mpr contact,
    L8SemanticConstruction.TrackB.seven_flags_paid.1,
    L8SemanticConstruction.TrackB.seven_flags_paid.2.1,
    L8SemanticConstruction.TrackB.seven_flags_paid.2.2.1,
    L8SemanticConstruction.TrackB.seven_flags_paid.2.2.2.1,
    (L8SemanticConstruction.semanticFlag_false_iff _).mpr no_accessible_antiProduct,
    (L8SemanticConstruction.semanticFlag_true_iff _).mpr Sources.independent,
    (L8SemanticConstruction.semanticFlag_true_iff _).mpr budget_paid,
    (L8SemanticConstruction.semanticFlag_true_iff _).mpr obstruction,
    (L8SemanticConstruction.semanticFlag_false_iff _).mpr no_certified_noninteraction⟩

theorem strict_eligible_false : ¬ JoinClassification.JoinAssessment.StrictEligible assessment := by
  intro hs
  exact no_accessible_antiProduct
    ((L8SemanticConstruction.semanticFlag_true_iff _).mp hs.2.2.2.2.1)

theorem actual_status : JoinClassification.JoinAssessment.classify assessment =
    JoinClassification.JoinStatus.obstructed :=
  JoinClassification.JoinAssessment.obstruction_status_constructor
    ((L8SemanticConstruction.semanticFlag_false_iff _).mpr no_certified_noninteraction)
    ((L8SemanticConstruction.semanticFlag_true_iff _).mpr obstruction)

theorem priority_guards :
    JoinClassification.JoinAssessment.ReportCondition assessment .obstructed :=
  (JoinClassification.JoinAssessment.classify_iff_reportCondition _ _).mp actual_status

/-- Exact conflict with an unconditional lawfulComposite prediction under
this active obstruction inventory; the missing guard cannot be asserted. -/
theorem not_lawfulComposite : JoinClassification.JoinAssessment.classify assessment ≠
    JoinClassification.JoinStatus.lawfulComposite := by
  rw [actual_status]
  decide

theorem lawfulComposite_guard_is_false : ¬ assessment.obstructionPresent = false := by
  have ht : assessment.obstructionPresent = true :=
    (L8SemanticConstruction.semanticFlag_true_iff _).mpr obstruction
  rw [ht]
  decide

end SixBirdsQGGR.Packages.L8WithoutRecombination

