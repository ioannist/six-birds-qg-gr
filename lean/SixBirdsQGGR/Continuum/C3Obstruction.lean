import Lean.Util.CollectAxioms
import Mathlib

/-!
P6173 (Fable) PROPOSED SOURCE for ORIGINAL V2.C3.NEGATIVE.
SOURCE ONLY: UNCOMPILED, UNAUDITED, NO ACCEPTANCE. ROOT owns checking and placement
(intended owner `lean/SixBirdsQGGR/Continuum/C3Obstruction.lean`, the module the backlog names).

Row text: "Construct the scoped negative-certificate interface over a frozen admissible embedding
family, with coverage and original-payload obstruction soundness; deliver actual foreclosure only
with an accepted certificate, or refute that obstruction with a matching lawful positive witness."

The C1/C2 ghost-limit mechanism does not express C3 obstructions (an anomaly, a failed domain or
a nonseparating readout is not a loss of compactness). Two card-specific mechanisms are typed here,
one per separately delivered clause of the card:

* BRACKETS clause: a PERSISTENT ANOMALY. For each admitted representation one valid source
  (smearings, domain vector, comparison data) whose bracket/structure-function defect, measured in
  the declared comparison norm, is frequently bounded below. Sound against the clause "the defect
  tends to zero for all declared smearings and domain vectors".
* CONFINEMENT clause: POSITIVE OFF-FIXED MASS. A positive lower bound on the mass of the non-fixed
  set of the limiting state. Sound against almost-everywhere fixedness. This is the place where the
  Lean-proved SDTC converse (`ledger_records_iff`, six-birds SDTC `DC/ConcreteHilbert.lean`) plugs in
  once the measure, the involution and the odd readout exist.

The family supplies RAW readouts only (`anomaly`, `offFixed`, `domainJacobi`). Building a family whose
`anomaly` IS the declared norm of an actual bracket defect is V2.C3.BRACKETS and is not done here.
Acceptance, soundness and non-existence are propositions/theorems, never certificate fields.
-/

set_option autoImplicit false

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter
open scoped Topology

namespace SixBirdsQGGR.Continuum.C3Obstruction

/-- A frozen family of constraint representations with their raw comparison readouts.
`Source e` are the declared smearings / domain vectors / comparison data of representation `e`;
`anomaly e x n` is the declared comparison norm of the bracket and structure-function defect of
source `x` at stage `n`; `offFixed e` is the mass of the non-fixed set of the limiting state under
the declared involution; `domainJacobi e` is the common-invariant-dense-domain and Jacobi clause. -/
structure Family (ι : Type*) where
  admissible : Set ι
  Source : ι → Type*
  sourceValid : ∀ e, Source e → Prop
  anomaly : ∀ e, Source e → ℕ → ℝ
  offFixed : ι → ℝ
  domainJacobi : ι → Prop

variable {ι : Type*} (F : Family ι)

/-- Original BRACKETS payload at one representation: domain/Jacobi clause, and the defect of EVERY
valid declared source tends to zero along the stages. -/
def BracketPayload (e : ι) : Prop :=
  F.domainJacobi e ∧
    ∀ x : F.Source e, F.sourceValid e x → Tendsto (F.anomaly e x) atTop (𝓝 0)

/-- Original CONFINEMENT payload at one representation: almost-everywhere fixedness. -/
def ConfinementPayload (e : ι) : Prop := F.offFixed e = 0

/-- Certificate data over EVERY admitted representation. -/
structure PersistentAnomaly where
  source : ∀ e : {e : ι // e ∈ F.admissible}, F.Source e.val
  floor : {e : ι // e ∈ F.admissible} → ℝ

variable {F}

def AnomalyAccepted (c : PersistentAnomaly F) : Prop :=
  ∀ e : {e : ι // e ∈ F.admissible},
    0 < c.floor e ∧ F.sourceValid e.val (c.source e) ∧
      ∃ᶠ n in atTop, c.floor e ≤ F.anomaly e.val (c.source e) n

variable (F)

/-- SOUNDNESS (brackets). A sequence that tends to zero is eventually below any positive floor,
so it cannot be frequently above it. -/
theorem accepted_no_bracket_payload (c : PersistentAnomaly F) (hc : AnomalyAccepted c)
    (e : {e : ι // e ∈ F.admissible}) : ¬ BracketPayload F e.val := by
  rintro ⟨_, hvan⟩
  obtain ⟨hpos, hvalid, hfreq⟩ := hc e
  have hlt : ∀ᶠ n in atTop, F.anomaly e.val (c.source e) n < c.floor e :=
    (tendsto_order.1 (hvan (c.source e) hvalid)).2 (c.floor e) hpos
  obtain ⟨n, hge, hlt'⟩ := (hfreq.and_eventually hlt).exists
  exact (not_lt.mpr hge) hlt'

/-- Same-family positive refutation (brackets). -/
theorem bracket_witness_refutes_certificate (c : PersistentAnomaly F)
    (e : ι) (he : e ∈ F.admissible) (hpos : BracketPayload F e) : ¬ AnomalyAccepted c :=
  fun hc => accepted_no_bracket_payload F c hc ⟨e, he⟩ hpos

/-- Empty admission makes acceptance vacuous; it is not physical evidence. -/
theorem anomaly_accepted_empty_family (c : PersistentAnomaly F) (hempty : F.admissible = ∅) :
    AnomalyAccepted c := by
  intro e
  have he : e.val ∈ (∅ : Set ι) := hempty ▸ e.property
  exact False.elim he

/-- An admitted representation with no valid source is retained in the index; the certificate
cannot supply the required valid source there, so it is not accepted. -/
theorem empty_valid_source_refutes_acceptance (c : PersistentAnomaly F)
    (e : ι) (he : e ∈ F.admissible) (hempty : ∀ x : F.Source e, ¬ F.sourceValid e x) :
    ¬ AnomalyAccepted c :=
  fun hc => hempty (c.source ⟨e, he⟩) (hc ⟨e, he⟩).2.1

/-- A zero-defect (weak or trivial) representation with its domain clause is a lawful positive
member and refutes every certificate over a family that admits it. -/
theorem zero_anomaly_refutes_certificate (c : PersistentAnomaly F)
    (e : ι) (he : e ∈ F.admissible) (hdom : F.domainJacobi e)
    (hzero : ∀ x n, F.anomaly e x n = 0) : ¬ AnomalyAccepted c := by
  refine bracket_witness_refutes_certificate F c e he ⟨hdom, fun x _ => ?_⟩
  have hfun : F.anomaly e x = fun _ : ℕ => (0 : ℝ) := funext (hzero x)
  rw [hfun]
  exact tendsto_const_nhds

/-- Certificate data for the confinement clause. -/
structure OffFixedMass where
  bound : {e : ι // e ∈ F.admissible} → ℝ

variable {F}

def MassAccepted (c : OffFixedMass F) : Prop :=
  ∀ e : {e : ι // e ∈ F.admissible}, 0 < c.bound e ∧ c.bound e ≤ F.offFixed e.val

variable (F)

/-- SOUNDNESS (confinement). -/
theorem accepted_no_confinement_payload (c : OffFixedMass F) (hc : MassAccepted c)
    (e : {e : ι // e ∈ F.admissible}) : ¬ ConfinementPayload F e.val := by
  intro h
  have h0 : F.offFixed e.val = 0 := h
  have hpos : 0 < F.offFixed e.val := lt_of_lt_of_le (hc e).1 (hc e).2
  rw [h0] at hpos
  exact lt_irrefl 0 hpos

theorem confinement_witness_refutes_certificate (c : OffFixedMass F)
    (e : ι) (he : e ∈ F.admissible) (hpos : ConfinementPayload F e) : ¬ MassAccepted c :=
  fun hc => accepted_no_confinement_payload F c hc ⟨e, he⟩ hpos

/-- Bracket closure and confinement are separate deliverables: an obstruction to one clause is
recorded at that clause and says nothing about the other. -/
theorem clauses_independent :
    ∃ (G : Family Unit), BracketPayload G () ∧ ¬ ConfinementPayload G () := by
  refine ⟨⟨Set.univ, fun _ => PUnit, fun _ _ => True, fun _ _ _ => 0, fun _ => 1, fun _ => True⟩,
    ⟨trivial, fun _ _ => tendsto_const_nhds⟩, ?_⟩
  intro h
  have h1 : (1 : ℝ) = 0 := h
  norm_num at h1

/-! ### Controls -/

/-- Stagewise defects of a two-member family: `true` has a nonvanishing anomaly, `false` vanishes. -/
def twoAnomaly : Bool → ℕ → ℝ
  | true, _ => 1
  | false, n => 1 / ((n : ℝ) + 1)

def twoFamily : Family Bool where
  admissible := Set.univ
  Source _ := Unit
  sourceValid _ _ := True
  anomaly b _ := twoAnomaly b
  offFixed _ := 0
  domainJacobi _ := True

/-- CONTROL (nonvanishing anomaly). The failing member is refuted by its own persistent defect. -/
theorem twoFamily_true_not_payload : ¬ BracketPayload twoFamily true := by
  rintro ⟨_, h⟩
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := h () trivial
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at h01

/-- The other member of the SAME family is a lawful positive member. -/
theorem twoFamily_false_payload : BracketPayload twoFamily false := by
  refine ⟨trivial, fun _ _ => ?_⟩
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- CONTROL (single failed sequence / failed representation). One failing representation is
unresolved for the family, never a foreclosure: no certificate over the family is accepted. -/
theorem single_failed_member_does_not_foreclose (c : PersistentAnomaly twoFamily) :
    ¬ AnomalyAccepted c :=
  bracket_witness_refutes_certificate twoFamily c false (Set.mem_univ false)
    twoFamily_false_payload

/-- CONTROL (a certificate that really is accepted). Restricting admission to the failing member
gives an accepted certificate with floor 1/2, so acceptance is satisfiable and is not vacuous. -/
def failingFamily : Family Unit where
  admissible := Set.univ
  Source _ := Unit
  sourceValid _ _ := True
  anomaly _ _ := twoAnomaly true
  offFixed _ := 0
  domainJacobi _ := True

theorem failingFamily_certificate_accepted :
    AnomalyAccepted (F := failingFamily) ⟨fun _ => (), fun _ => 1 / 2⟩ := by
  intro e
  refine ⟨by norm_num, trivial, ?_⟩
  refine (Eventually.of_forall (fun n : ℕ => ?_)).frequently
  show (1 / 2 : ℝ) ≤ 1
  norm_num

theorem failingFamily_foreclosed : ¬ BracketPayload failingFamily () :=
  accepted_no_bracket_payload failingFamily _ failingFamily_certificate_accepted
    ⟨(), Set.mem_univ ()⟩

end SixBirdsQGGR.Continuum.C3Obstruction
end

/-!
P6178 append fragment for the P6173 C3Obstruction core. SOURCE ONLY, UNCOMPILED.
Append after the core's final `end`; no new import is required beyond Mathlib.
ROOT owns the sole compiler lane, canonical integration, and acceptance.
-/

set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory
open scoped Topology

namespace SixBirdsQGGR.Continuum.C3Obstruction.Original

/-- Endomorphisms of the algebraic common domain, before the comparison injection.
Their commutator is a genuine operator commutator, not an arbitrary scalar readout. -/
def commutator {D : Type*} [AddCommGroup D] [Module ℂ D]
    (A B : Module.End ℂ D) : Module.End ℂ D := A * B - B * A

theorem commutator_jacobi {D : Type*} [AddCommGroup D] [Module ℂ D]
    (A B C : Module.End ℂ D) :
    commutator A (commutator B C) + commutator B (commutator C A) +
      commutator C (commutator A B) = 0 := by
  simp only [commutator, mul_sub, sub_mul, mul_add, add_mul, mul_assoc]
  abel

/-- A fixed common domain identified with a dense linear subspace of the normed
ambient comparison carrier. Constraints and target actions are endomorphisms of
that SAME domain, hence their products and brackets are defined there. No
boundedness or continuous extension of these possibly unbounded operators is
postulated. The scale, pair family, structure functions and action are frozen.
`Structure` may itself be a space of field-dependent structure functions; it is
not required to be a Lie algebra of smearing parameters. -/
structure OperatorData (D H Smearing Structure : Type*)
    [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H] [NormedSpace ℂ H] where
  comparison : D →ₗ[ℂ] H
  comparison_injective : Function.Injective comparison
  comparison_dense : DenseRange comparison
  constraint : ℕ → Smearing → Module.End ℂ D
  scale : ℕ → ℂ
  allowedPairs : Set (Smearing × Smearing)
  structureFunction : ℕ → Smearing → Smearing → Structure
  structureAction : ℕ → Structure → Module.End ℂ D

variable {D H Smearing Structure X ι : Type*}
  [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H] [NormedSpace ℂ H]

def scaled (O : OperatorData D H Smearing Structure) (n : ℕ) (s : Smearing) :
    Module.End ℂ D := O.scale n • O.constraint n s

def target (O : OperatorData D H Smearing Structure) (n : ℕ) (s t : Smearing) :
    Module.End ℂ D := O.structureAction n (O.structureFunction n s t)

/-- The actual bracket-minus-target vector in the declared comparison carrier. -/
def defect (O : OperatorData D H Smearing Structure)
    (s t : Smearing) (v : D) (n : ℕ) : H :=
  O.comparison ((commutator (scaled O n s) (scaled O n t) - target O n s t) v)

/-- Source data retain both smearings and the actual common-domain vector. -/
structure Source (Smearing D : Type*) where
  left : Smearing
  right : Smearing
  vector : D

def sourceValid (O : OperatorData D H Smearing Structure) (x : Source Smearing D) : Prop :=
  (x.left, x.right) ∈ O.allowedPairs

def anomaly (O : OperatorData D H Smearing Structure) (x : Source Smearing D) (n : ℕ) : ℝ :=
  ‖defect O x.left x.right x.vector n‖

/-- Dense-domain and Jacobi clauses are actual propositions about the operators.
Common invariance is already enforced by every constraint and target action
being an endomorphism of D, with its injective comparison into H. -/
def DomainJacobi (O : OperatorData D H Smearing Structure) : Prop :=
  DenseRange O.comparison ∧ ∀ n s t u,
    commutator (scaled O n s) (commutator (scaled O n t) (scaled O n u)) +
      commutator (scaled O n t) (commutator (scaled O n u) (scaled O n s)) +
      commutator (scaled O n u) (commutator (scaled O n s) (scaled O n t)) = 0

theorem domainJacobi (O : OperatorData D H Smearing Structure) : DomainJacobi O :=
  ⟨O.comparison_dense, fun n s t u =>
    commutator_jacobi (scaled O n s) (scaled O n t) (scaled O n u)⟩

/-- The original represented norm-comparison payload: every declared smearing
pair and every vector of the common domain, along all stages. Extra physical
identification, estimate or regularity obligations of positive C3 remain open. -/
def RepresentedBrackets (O : OperatorData D H Smearing Structure) : Prop :=
  DomainJacobi O ∧ ∀ s t, (s, t) ∈ O.allowedPairs → ∀ v : D,
    Tendsto (defect O s t v) atTop (𝓝 0)

theorem representedBrackets_norm_return (O : OperatorData D H Smearing Structure)
    (h : RepresentedBrackets O) (x : Source Smearing D) (hx : sourceValid O x) :
    Tendsto (anomaly O x) atTop (𝓝 0) := by
  simpa only [anomaly, norm_zero] using (h.2 x.left x.right hx x.vector).norm

section
variable [MeasurableSpace X]

/-- The readout uses an actual measure and actual involution. Finiteness is
stated at the exact set needed by toReal, avoiding the false inference from
toReal infinity = 0. Every finite state measure satisfies this applicability
condition by `measure_ne_top`. No measurability of the fixed set is required
for ae_iff (outer-measure nullity suffices). -/
structure ConfinementData (X : Type*) [MeasurableSpace X] where
  measure : Measure X
  involution : X → X
  involutive : Function.Involutive involution
  offFixed_finite : measure {x | involution x ≠ x} ≠ ⊤

def offFixedSet (M : ConfinementData X) : Set X := {x | M.involution x ≠ x}

def offFixed (M : ConfinementData X) : ℝ := (M.measure (offFixedSet M)).toReal

def AEFix (M : ConfinementData X) : Prop := ∀ᵐ x ∂M.measure, M.involution x = x

/-- Constructor from the usual finite-measure state hypothesis. The construction
does not contain fixedness, zero mass or any obstruction-soundness premise. -/
def ofFiniteMeasure (μ : Measure X) [IsFiniteMeasure μ] (J : X → X)
    (hJ : Function.Involutive J) : ConfinementData X where
  measure := μ
  involution := J
  involutive := hJ
  offFixed_finite := measure_ne_top μ _

/-- Exact original-payload bridge. This conclusion is only almost everywhere. -/
theorem offFixed_eq_zero_iff_aeFix (M : ConfinementData X) : offFixed M = 0 ↔ AEFix M := by
  have hfinite : M.measure (offFixedSet M) ≠ ⊤ := M.offFixed_finite
  have hreal : offFixed M = 0 ↔ M.measure (offFixedSet M) = 0 := by
    rw [offFixed, ENNReal.toReal_eq_zero_iff]
    exact or_iff_left hfinite
  exact hreal.trans (show M.measure (offFixedSet M) = 0 ↔ AEFix M from by
    simpa only [offFixedSet, AEFix, ne_eq] using
      (MeasureTheory.ae_iff (μ := M.measure) (p := fun x => M.involution x = x)).symm)

end

section
variable [MeasurableSpace X]

/-- Admission is frozen independently of all certificates. Every admitted member
retains its complete declared source class, including zero/weak constraints. -/
structure FamilyData (ι D H Smearing Structure X : Type*)
    [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [MeasurableSpace X] where
  admissible : Set ι
  operators : ι → OperatorData D H Smearing Structure
  confinement : ι → ConfinementData X

variable (G : FamilyData ι D H Smearing Structure X)

/-- Adapter into the P6173 core. Both readouts are DEFINED from original data. -/
def toFamily : SixBirdsQGGR.Continuum.C3Obstruction.Family ι where
  admissible := G.admissible
  Source _ := Source Smearing D
  sourceValid e := sourceValid (G.operators e)
  anomaly e := anomaly (G.operators e)
  offFixed e := offFixed (G.confinement e)
  domainJacobi e := DomainJacobi (G.operators e)

theorem admission_exact : (toFamily G).admissible = G.admissible := rfl

/-- Every original source (both smearings and every domain vector) is retained;
no chosen sequence, anomaly sign or strength filter restricts the source class. -/
theorem source_coverage (e : ι) (s t : Smearing) (v : D) :
    (s, t) ∈ (G.operators e).allowedPairs ↔
      (toFamily G).sourceValid e (⟨s, t, v⟩ : Source Smearing D) := Iff.rfl

theorem bracket_payload_return (e : ι) (h : RepresentedBrackets (G.operators e)) :
    SixBirdsQGGR.Continuum.C3Obstruction.BracketPayload (toFamily G) e :=
  ⟨h.1, fun x hx => representedBrackets_norm_return (G.operators e) h x hx⟩

/-- The norm readout loses no vanishing-defect information in this declared
norm topology. This converse earns a faithful comparison, not just soundness. -/
theorem bracket_payload_iff (e : ι) :
    SixBirdsQGGR.Continuum.C3Obstruction.BracketPayload (toFamily G) e ↔
      RepresentedBrackets (G.operators e) := by
  constructor
  · intro h
    refine ⟨h.1, fun s t hst v => ?_⟩
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact h.2 (⟨s, t, v⟩ : Source Smearing D) hst
  · exact bracket_payload_return G e

theorem confinement_payload_iff (e : ι) :
    SixBirdsQGGR.Continuum.C3Obstruction.ConfinementPayload (toFamily G) e ↔
      AEFix (G.confinement e) := offFixed_eq_zero_iff_aeFix (G.confinement e)

/-- A persistent actual operator-defect norm excludes the original represented
vanishing-defect payload, at EVERY originally admitted embedding. -/
theorem accepted_no_original_brackets
    (c : SixBirdsQGGR.Continuum.C3Obstruction.PersistentAnomaly (toFamily G))
    (hc : SixBirdsQGGR.Continuum.C3Obstruction.AnomalyAccepted c)
    (e : {e : ι // e ∈ G.admissible}) : ¬ RepresentedBrackets (G.operators e.val) := by
  intro h
  exact SixBirdsQGGR.Continuum.C3Obstruction.accepted_no_bracket_payload
    (toFamily G) c hc e (bracket_payload_return G e.val h)

/-- A positive actual off-fixed mass excludes actual a.e. confinement. -/
theorem accepted_no_original_confinement
    (c : SixBirdsQGGR.Continuum.C3Obstruction.OffFixedMass (toFamily G))
    (hc : SixBirdsQGGR.Continuum.C3Obstruction.MassAccepted c)
    (e : {e : ι // e ∈ G.admissible}) : ¬ AEFix (G.confinement e.val) := by
  intro h
  exact SixBirdsQGGR.Continuum.C3Obstruction.accepted_no_confinement_payload
    (toFamily G) c hc e ((confinement_payload_iff G e.val).2 h)

theorem original_bracket_witness_refutes_certificate
    (c : SixBirdsQGGR.Continuum.C3Obstruction.PersistentAnomaly (toFamily G))
    (e : ι) (he : e ∈ G.admissible) (h : RepresentedBrackets (G.operators e)) :
    ¬ SixBirdsQGGR.Continuum.C3Obstruction.AnomalyAccepted c :=
  fun hc => accepted_no_original_brackets G c hc ⟨e, he⟩ h

theorem original_confinement_witness_refutes_certificate
    (c : SixBirdsQGGR.Continuum.C3Obstruction.OffFixedMass (toFamily G))
    (e : ι) (he : e ∈ G.admissible) (h : AEFix (G.confinement e)) :
    ¬ SixBirdsQGGR.Continuum.C3Obstruction.MassAccepted c :=
  fun hc => accepted_no_original_confinement G c hc ⟨e, he⟩ h

end
end SixBirdsQGGR.Continuum.C3Obstruction.Original
end
