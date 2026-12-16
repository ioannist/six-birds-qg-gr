import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.Semantics
import SixBirdsQGGR.Records.XIVAdapter
import SixBirdsQGGR.Mediation.NoisyRecords
import Mathlib.Tactic

/-! P6141, ORIGINAL V2.V.RECORDS, source-only delivery.
The executable part uses exact rational bounds. Confidence metadata does not
prove coverage. Theorems below state that observation-to-model boundary.
The ideal code protects computed rows, not arbitrary noisy measurement outcomes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
namespace SixBirdsQGGR.Verdict.Records
open ConcreteSemantics
open scoped BigOperators

structure Interval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def Interval.WellFormed (i : Interval) : Prop := i.lo ≤ i.hi
def Interval.Covers (i : Interval) (x : ℝ) : Prop := (i.lo : ℝ) ≤ x ∧ x ≤ i.hi
def optionWellFormed : Option Interval → Prop
  | none => True
  | some i => i.WellFormed
def optionCovers (i : Option Interval) (x : ℝ) : Prop :=
  match i with | none => True | some a => a.Covers x

instance intervalWellFormedDecidable (i : Interval) : Decidable i.WellFormed := inferInstanceAs (Decidable (i.lo ≤ i.hi))
instance optionWellFormedDecidable (i : Option Interval) : Decidable (optionWellFormed i) := by
  cases i <;> simp only [optionWellFormed] <;> infer_instance

/-- A closed non-detection bound includes equality; a detection bound is strict.
The interval between the two tests, including the positive boundary, is `?`. -/
def scalar (i : Option Interval) (threshold error : ℚ) : Tri :=
  match i with
  | none => .unknown
  | some a => if threshold + error < a.lo then .pos
      else if a.hi + error ≤ threshold then .neg else .unknown

theorem scalar_sound (i : Option Interval) (x : ℝ) (threshold error : ℚ)
    (h : optionCovers i x) :
    thresholdCompatible (scalar i threshold error) x threshold error := by
  cases i with
  | none => trivial
  | some a =>
    change (a.lo : ℝ) ≤ x ∧ x ≤ a.hi at h
    simp only [scalar]
    split_ifs with hp hn
    · change (threshold : ℝ) + error < x
      have hp' : (threshold : ℝ) + error < a.lo := by
        simpa only [Rat.cast_add] using (Rat.cast_lt (K := ℝ)).mpr hp
      linarith [h.1]
    · change x + (error : ℝ) ≤ threshold
      have hn' : (a.hi : ℝ) + error ≤ threshold := by
        simpa only [Rat.cast_add] using (Rat.cast_le (K := ℝ)).mpr hn
      linarith [h.2]
    · trivial

theorem scalar_tests_disjoint (i : Interval) (threshold error : ℚ)
    (hi : i.WellFormed) (he : 0 ≤ error) :
    ¬ (threshold + error < i.lo ∧ i.hi + error ≤ threshold) := by
  unfold Interval.WellFormed at hi
  intro h
  linarith [h.1, h.2]

structure Branch where
  mass : Interval
  absCHSH : Interval
  deriving DecidableEq, Repr

abbrev Temporal := Fin 2 → Branch
def temporalPositive (t : Temporal) : Prop :=
  ∃ z, (1/100 : ℚ) ≤ (t z).mass.lo ∧ (2+1/100 : ℚ) < (t z).absCHSH.lo
def temporalNegative (t : Temporal) : Prop :=
  (∃ z, (1/100 : ℚ) ≤ (t z).mass.lo) ∧
    ∀ z, (t z).mass.hi < (1/100 : ℚ) ∨ (t z).absCHSH.hi + (1/100 : ℚ) ≤ 2
instance temporalPositiveDecidable (t : Temporal) : Decidable (temporalPositive t) :=
  inferInstanceAs (Decidable (∃ z, (1/100 : ℚ) ≤ (t z).mass.lo ∧
    (2+1/100 : ℚ) < (t z).absCHSH.lo))
instance temporalNegativeDecidable (t : Temporal) : Decidable (temporalNegative t) :=
  inferInstanceAs (Decidable ((∃ z, (1/100 : ℚ) ≤ (t z).mass.lo) ∧
    ∀ z, (t z).mass.hi < (1/100 : ℚ) ∨ (t z).absCHSH.hi+(1/100 : ℚ) ≤ 2))

def temporal (ready : Bool) (t : Option Temporal) : Tri :=
  if ready then match t with
    | none => .unknown
    | some a => if temporalPositive a then .pos
        else if temporalNegative a then .neg else .unknown
  else .unknown

def temporalCovers (t : Option Temporal) (m : Model) : Prop :=
  match t with
  | none => True
  | some a => ∀ z, (a z).mass.Covers (bellMass m m.point z) ∧
      (a z).absCHSH.Covers |bellScore m m.point z|

theorem temporal_tests_disjoint (t : Temporal)
    (hw : ∀ z, (t z).mass.WellFormed ∧ (t z).absCHSH.WellFormed) :
    ¬ (temporalPositive t ∧ temporalNegative t) := by
  rintro ⟨⟨z, hm, hs⟩, _, hn⟩
  rcases hn z with hmass | hscore
  · have hwz := (hw z).1
    unfold Interval.WellFormed at hwz
    linarith
  · have hwz := (hw z).2
    unfold Interval.WellFormed at hwz
    linarith

theorem temporal_sound (ready : Bool) (t : Option Temporal) (m : Model)
    (h : temporalCovers t m) : temporalCompatible (temporal ready t) m := by
  cases ready with
  | false => trivial
  | true =>
    cases t with
    | none => trivial
    | some a =>
      change ∀ z, (a z).mass.Covers (bellMass m m.point z) ∧
        (a z).absCHSH.Covers |bellScore m m.point z| at h
      change temporalCompatible
        (if temporalPositive a then .pos else if temporalNegative a then .neg else .unknown) m
      split_ifs with hp hn
      · obtain ⟨z, hm, hs⟩ := hp
        refine ⟨z, ?_, ?_⟩
        · have hm' : (1/100 : ℝ) ≤ ((a z).mass.lo : ℝ) := by
            simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hm
          exact hm'.trans (h z).1.1
        · have hs' : (2+1/100 : ℝ) < ((a z).absCHSH.lo : ℝ) := by
            simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hs
          exact hs'.trans_le (h z).2.1
      · obtain ⟨⟨z, hm⟩, hall⟩ := hn
        refine ⟨⟨z, ?_⟩, ?_⟩
        · have hm' : (1/100 : ℝ) ≤ ((a z).mass.lo : ℝ) := by
            simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hm
          exact hm'.trans (h z).1.1
        · intro w hw
          rcases hall w with hsmall | hscore
          · have hb : ((a w).mass.hi : ℝ) < (1/100 : ℝ) := by
              simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hsmall
            have hw' : (1/100 : ℝ) ≤ bellMass m m.point w := hw
            exact False.elim ((not_lt_of_ge hw') ((h w).1.2.trans_lt hb))
          · have hb : ((a w).absCHSH.hi : ℝ)+(1/100 : ℝ) ≤ 2 := by
              simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hscore
            change |bellScore m m.point w|+(1/100 : ℝ) ≤ 2
            linarith [(h w).2.2]
      · trivial

inductive ErrorModel where
  | simultaneous | unionBound | unvalidated
  deriving DecidableEq, Repr

inductive RecordDomain where
  | actualSource | symbolicRow
  deriving DecidableEq, Repr

/-- Audit reports are observations, not proofs of the claimed physical facts.
Missing audit evidence remains unresolved. Direct interaction takes priority.
Sequential mediation additionally needs the maintained separable preparation. -/
structure MechanismEvidence where
  directEdge : Option Bool
  sequentialStages : Option Bool
  separablePreparation : Option Bool
  deriving DecidableEq, Repr

def mechanism (a : MechanismEvidence) : Mechanism :=
  match a.directEdge, a.sequentialStages, a.separablePreparation with
  | some true, _, _ => .direct
  | some false, some true, some true => .seqAGBG
  | _, _, _ => .unresolved

structure RawRecord where
  version : ℕ
  domain : RecordDomain
  sourceIdentifier : String
  protocolIdentifier : String
  failedProtocol : Bool
  confidenceFailure : ℚ
  errorModel : ErrorModel
  /- force, negativity, spectrum, mass0, |CHSH|0, mass1, |CHSH|1 -/
  fieldFailure : Fin 7 → ℚ
  force : Option Interval
  negativity : Option Interval
  branches : Option Temporal
  spectrum : Option Interval
  mechanismEvidence : MechanismEvidence
  comparator : Comparator
  /- Loophole fields: these reports control use of E2, not Cl or semantic labels. -/
  trustedInstruments : Bool
  freeChoices : Bool
  localizedEvents : Bool
  sameMediator : Bool

def ready (d : RawRecord) : Bool := d.errorModel != .unvalidated
def temporalReady (d : RawRecord) : Bool :=
  ready d && d.trustedInstruments && d.freeChoices && d.localizedEvents && d.sameMediator

def rowOf (d : RawRecord) : Row where
  med := scalar (if ready d then d.force else none) (1/40) (1/1000)
  mechanism := mechanism d.mechanismEvidence
  gie := scalar (if ready d then d.negativity else none) (1/100) (1/1000)
  order := temporal (temporalReady d) d.branches
  hybrid := scalar (if ready d then d.spectrum else none) (1/(10:ℚ)^46) (1/(10:ℚ)^48)
  comparator := d.comparator

inductive InvalidReason where
  | unsupportedVersion | failedProtocol | invalidConfidence | malformedInterval
  deriving DecidableEq, Repr
inductive Result where
  | invalid (reason : InvalidReason)
  | valid (row : Row)
  deriving DecidableEq, Repr

def intervalsWellFormed (d : RawRecord) : Prop :=
  optionWellFormed d.force ∧ optionWellFormed d.negativity ∧ optionWellFormed d.spectrum ∧
    match d.branches with
    | none => True
    | some a => ∀ z, (a z).mass.WellFormed ∧ (a z).absCHSH.WellFormed
instance intervalsWellFormedDecidable (d : RawRecord) : Decidable (intervalsWellFormed d) := by
  unfold intervalsWellFormed
  cases d.branches <;> infer_instance

def confidenceWellFormed (d : RawRecord) : Prop :=
  0 < d.confidenceFailure ∧ d.confidenceFailure < 1 ∧
    (d.errorModel = .unionBound →
      (∀ i, 0 ≤ d.fieldFailure i) ∧ (∑ i, d.fieldFailure i) ≤ d.confidenceFailure)
instance confidenceWellFormedDecidable (d : RawRecord) : Decidable (confidenceWellFormed d) := by
  unfold confidenceWellFormed
  infer_instance

def invalidReason (d : RawRecord) : Option InvalidReason :=
  if d.version != 1 then some .unsupportedVersion
  else if d.failedProtocol then some .failedProtocol
  else if ¬ confidenceWellFormed d then some .invalidConfidence
  else if ¬ intervalsWellFormed d then some .malformedInterval else none

def classify (d : RawRecord) : Result :=
  match invalidReason d with | some reason => .invalid reason | none => .valid (rowOf d)

/-- Public envelope retains provenance and the declared confidence model.
Its alpha is metadata, not a theorem about physical coverage. -/
structure Delivery where
  domain : RecordDomain
  sourceIdentifier : String
  protocolIdentifier : String
  confidenceFailure : ℚ
  errorModel : ErrorModel
  fieldFailure : Fin 7 → ℚ
  result : Result

def deliver (d : RawRecord) : Delivery :=
  ⟨d.domain,d.sourceIdentifier,d.protocolIdentifier,d.confidenceFailure,
    d.errorModel,d.fieldFailure,classify d⟩

theorem delivery_domain_preserved (d : RawRecord) : (deliver d).domain = d.domain := rfl
theorem delivery_result (d : RawRecord) : (deliver d).result = classify d := rfl

theorem classifier_total (d : RawRecord) :
    (∃ reason, classify d = .invalid reason) ∨ (∃ r, classify d = .valid r) := by
  unfold classify
  cases invalidReason d with
  | some reason => exact Or.inl ⟨reason, rfl⟩
  | none => exact Or.inr ⟨rowOf d, rfl⟩

theorem classifier_disjoint (d : RawRecord) (reason : InvalidReason) (r : Row) :
    ¬ (classify d = .invalid reason ∧ classify d = .valid r) := by
  rintro ⟨hi, hv⟩
  cases hi.symm.trans hv

theorem valid_row_unique (d : RawRecord) (a b : Row)
    (ha : classify d = .valid a) (hb : classify d = .valid b) : a = b := by
  exact Result.valid.inj (ha.symm.trans hb)

theorem valid_unclassified_retained (d : RawRecord) (h : invalidReason d = none)
    (hf : d.force = none) (hg : d.negativity = none) (ht : d.branches = none)
    (hs : d.spectrum = none) :
    classify d = .valid ⟨.unknown, mechanism d.mechanismEvidence,
      .unknown, .unknown, .unknown, d.comparator⟩ := by
  simp [classify, h, rowOf, hf, hg, ht, hs, scalar, temporal]

/-- Actual enclosure premises; neither confidence metadata nor decoder success
supplies these analytic/experimental inequalities. -/
def Encloses (d : RawRecord) (m : Model) : Prop :=
  optionCovers d.force (forceSignal m) ∧
  optionCovers d.negativity (entanglementSignal m) ∧ temporalCovers d.branches m ∧
  optionCovers d.spectrum (predictedPSD m.spectral HybridSpectralTest.testedFrequency)

theorem row_observation_return (d : RawRecord) (m : Model) (h : Encloses d m) :
    ObsCompatible m (rowOf d) := by
  have mask (a : Option Interval) (x : ℝ) (ha : optionCovers a x) :
      optionCovers (if ready d then a else none) x := by
    split <;> simp_all [optionCovers]
  refine ⟨?_,?_,temporal_sound _ _ _ h.2.2.1,?_⟩
  · convert scalar_sound _ _ (1/40) (1/1000) (mask _ _ h.1) using 1 <;> norm_num
  · convert scalar_sound _ _ (1/100) (1/1000) (mask _ _ h.2.1) using 1 <;> norm_num
  · change thresholdCompatible
      (scalar (if ready d then d.spectrum else none) (1/(10:ℚ)^46) (1/(10:ℚ)^48))
      (predictedPSD m.spectral 100) ((1/(10:ℝ)^23)^2)
      ((1/100:ℝ)*((1/(10:ℝ)^23)^2))
    convert scalar_sound _ _ (1/(10:ℚ)^46) (1/(10:ℚ)^48) (mask _ _ h.2.2.2) using 1 <;> norm_num

/-- Literal return at the observation boundary; source laws and certificate
existence remain the separately owned SEMANTICS/ROWS/ADEQUACY obligations. -/
theorem classified_observation_return (d : RawRecord) (m : Model) (r : Row)
    (hd : classify d = .valid r) (h : Encloses d m) : ObsCompatible m r := by
  have hr : rowOf d = r := by
    unfold classify at hd
    cases he : invalidReason d with
    | some reason => simp [he] at hd
    | none => exact Result.valid.inj (by simpa [he] using hd)
  rw [← hr]
  exact row_observation_return d m h

/-- Comparator names are copied protocol choices; no Cl or certificate is returned. -/
theorem comparator_preserved (d : RawRecord) : (rowOf d).comparator = d.comparator := rfl

/- Concrete boundary controls. Unknown is a lawful decoder result, whereas a
failed protocol is an invalid result. Negative equality is included; positive
equality is deliberately unresolved. These are not physical row witnesses. -/
theorem positive_boundary_unknown :
    scalar (some ⟨13/500,13/500⟩) (1/40) (1/1000) = .unknown := by norm_num [scalar]
theorem negative_boundary_included :
    scalar (some ⟨3/125,3/125⟩) (1/40) (1/1000) = .neg := by norm_num [scalar]
theorem ambiguous_branch_unknown :
    temporal true (some (fun z =>
      if z=0 then ⟨⟨1/2,1/2⟩,⟨0,0⟩⟩ else ⟨⟨0,1/50⟩,⟨3,3⟩⟩)) = .unknown := by norm_num [temporal,temporalPositive,temporalNegative,Fin.exists_fin_two,Fin.forall_fin_two]
theorem insensitive_branches_unknown :
    temporal true (some (fun _ => ⟨⟨0,1/1000⟩,⟨3,3⟩⟩)) = .unknown := by norm_num [temporal,temporalPositive,temporalNegative,Fin.exists_fin_two,Fin.forall_fin_two]
theorem direct_edge_not_sequential :
    mechanism ⟨some true,some true,some true⟩ = .direct := rfl

/-- Facts checked against actual operators/preparations, rather than inferred
from the raw audit's asserted booleans. Sequential-stage evidence cannot erase
an actual direct edge. -/
def MechanismCovers (a : MechanismEvidence) (m : Model) : Prop :=
  (match a.directEdge with
    | none => True
    | some true => ∃ e, m.core.direct = some e
    | some false => m.core.direct = none) ∧
  (a.separablePreparation = some true →
    Mediation.Classification.SeparableMatrix m.point.matter.matrix)

theorem mechanism_return (a : MechanismEvidence) (m : Model) (h : MechanismCovers a m) :
    FrozenCarrier.mechanismCompatible (mechanism a) m.core ∧
      (mechanism a = .seqAGBG → Mediation.Classification.SeparableMatrix m.point.matter.matrix) := by
  change (match mechanism a with
    | .seqAGBG => m.core.direct=none
    | .direct => ∃ e, m.core.direct=some e
    | .unresolved => True) ∧
      (mechanism a=.seqAGBG → Mediation.Classification.SeparableMatrix m.point.matter.matrix)
  rcases a with ⟨direct, stages, preparation⟩
  cases direct with
  | none => simp_all [mechanism, MechanismCovers]
  | some edge =>
    cases edge with
    | true => simp_all [mechanism, MechanismCovers]
    | false =>
      cases stages with
      | none => simp_all [mechanism, MechanismCovers]
      | some stage =>
        cases stage with
        | false => simp_all [mechanism, MechanismCovers]
        | true =>
          cases preparation with
          | none => simp_all [mechanism, MechanismCovers]
          | some separated =>
            cases separated <;>
              simp_all [mechanism, MechanismCovers]

/-! VERIFIED XIV adapter. Worlds are a declared finite family of RAW records.
Every occurrence serializes and classifies the raw report with the above code.
Groups name source failures, not independent random variables or new data.
Copies are ideal reference records. Repeated noisy experiments need the law below.
-/
open PublicObjectivity PublicObjectivity.General
section
variable {W : Type} [Finite W] [Nonempty W]

def rowTests (rawWorld : W → RawRecord) (M : ℕ) :
    LawfulTests W (Fin M) (fun _ => Unit) (Fin M) where
  finiteWorlds := inferInstance
  inhabitedWorlds := inferInstance
  finiteInterventions := fun _ => inferInstance
  kind t := ⟨t, ()⟩
  Report _ := RawRecord
  Value _ := Result
  raw _ w := rawWorld w
  measurand _ w := classify (rawWorld w)
  decode _ := classify
  calibrated _ _ := rfl
  record := { count := M, fieldType := fun _ => Result }
  field t := t
  fieldIdentification _ := rfl
  bridge _ := classify
  export_agrees _ _ := rfl

def rowPublic (rawWorld : W → RawRecord) (M : ℕ) : PublicTestSet (rowTests rawWorld M) :=
  ⟨Finset.univ⟩

theorem row_codeword_reading (rawWorld : W → RawRecord) (M : ℕ)
    {G : Type} [DecidableEq G] (group : Fin M → G) (w : W) (g : G)
    (t : {t : Fin M // t ∈ (rowPublic rawWorld M).tests ∧ group t = g}) :
    codeword (rowPublic rawWorld M) group w g t = classify (rawWorld w) := rfl

theorem row_group_separators (rawWorld : W → RawRecord) (M : ℕ)
    {G : Type} [DecidableEq G] (group : Fin M → G) (a b : W)
    (hab : classify (rawWorld a) ≠ classify (rawWorld b)) :
    GSep (rowPublic rawWorld M) group a b = Finset.univ.image group := by
  classical
  have ht : TSep (rowPublic rawWorld M) a b = (Finset.univ : Finset (Fin M)) := by
    simp [TSep, rowPublic, rowTests, hab]
  rw [GSep, ht]

/-- Literal separator condition, earned by counting the used groups. Empty M
cannot meet b+1≤used; repeated copies sharing one owner count only once. -/
theorem row_separator_condition (rawWorld : W → RawRecord) (M : ℕ)
    {G : Type} [DecidableEq G] (group : Fin M → G) (b : ℕ)
    (hb : b+1 ≤ (Finset.univ.image group).card) :
    ∀ a c, classify (rawWorld a) ≠ classify (rawWorld c) → ∀ lost : Finset G,
      (cardinalScope G b).allowed lost →
        ¬ GSep (rowPublic rawWorld M) group a c ⊆ lost := by
  intro a c hac lost hl hsub
  rw [row_group_separators rawWorld M group a c hac] at hsub
  have hcard := Finset.card_le_card hsub
  change lost.card ≤ b at hl
  omega

theorem row_robust_return (rawWorld : W → RawRecord) (M : ℕ)
    {G : Type} [DecidableEq G] (group : Fin M → G) (b : ℕ)
    (hb : b+1 ≤ (Finset.univ.image group).card) :
    RobustIdentifiable (rowPublic rawWorld M) group (fun w => classify (rawWorld w))
      (cardinalScope G b) :=
  (T1_1_robust_iff_surviving_separator _ _ _ _).mpr
    (row_separator_condition rawWorld M group b hb)

theorem row_erasure_decoder_return (rawWorld : W → RawRecord) (M : ℕ)
    {G : Type} [DecidableEq G] (group : Fin M → G) (b : ℕ)
    (hb : b+1 ≤ (Finset.univ.image group).card) :
    ErasureDecodable (rowPublic rawWorld M) group (fun w => classify (rawWorld w))
      (cardinalScope G b) :=
  (T2_2_erasure_decoder_iff_robust _ _ _ _).mpr
    (row_robust_return rawWorld M group b hb)

theorem row_distance_lower (rawWorld : W → RawRecord) (M : ℕ)
    {G : Type} [Fintype G] [DecidableEq G] (group : Fin M → G) :
    ((Finset.univ.image group).card : ℕ∞) ≤
      targetDistance (rowPublic rawWorld M) group (fun w => classify (rawWorld w)) := by
  apply (T1_2_le_targetDistance_iff _ _ _ _).mpr
  intro a b hab
  rw [T1_2_groupDistance_eq_GSep_card, row_group_separators rawWorld M group a b hab]

theorem row_corruption_decoder_return (rawWorld : W → RawRecord) (M : ℕ)
    {G : Type} [Fintype G] [DecidableEq G] (group : Fin M → G) (b : ℕ)
    (hb : 2*b+1 ≤ (Finset.univ.image group).card) :
    ∃ dec : ((g : G) → Transcript (rowPublic rawWorld M) group g) → Result,
      ∀ w report, Corruption b (codeword (rowPublic rawWorld M) group w) report →
        dec report = classify (rawWorld w) := by
  apply (T2_1_corruption_decoder_iff _ _ _ b).mpr
  exact (show (2*b+1 : ℕ∞) ≤ (Finset.univ.image group).card by exact_mod_cast hb).trans
    (row_distance_lower rawWorld M group)

end

/-! The separate noisy empirical decoder is for a declared binary pair of
distinct experiment rows, the literal T9.NOISE target alphabet. It decodes the
row, not a semantic label. Its error event is exactly the parent's vote error.
No arbitrary full-table confidence/coverage law follows from this theorem.
-/
def pairRow (a b : Row) (x : Bool) : Row := if x then b else a
def noisyRow {M : ℕ} (a b : Row) (votes : Fin M → Bool) : Row :=
  pairRow a b (SixBirdsQGGR.P650Binomial.majorityFalse votes)

theorem pairRow_injective (a b : Row) (hab : a ≠ b) : Function.Injective (pairRow a b) := by
  intro x y he
  cases x <;> cases y <;> simp_all [pairRow]

open MeasureTheory ProbabilityTheory
section
variable {Ω : Type} [MeasurableSpace Ω]

theorem noisy_row_error_bounds (a b : Row) (hab : a ≠ b) {M : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1/2)
    (μx : Bool → Measure Ω) (hprob : ∀ x, IsProbabilityMeasure (μx x))
    (V : Fin M → Ω → Bool) (hindep : ∀ x, iIndepFun V (μx x))
    (hmeas : ∀ i, Measurable (V i))
    (hcap : ∀ x i, (μx x).real {ω | V i ω ≠ x} ≤ δ) :
    ∀ x, (μx x) {ω | noisyRow a b (fun i => V i ω) ≠ pairRow a b x} ≤
        SixBirdsQGGR.P661NoiseComposition.binomialTail M x ⟨δ,hδ0⟩ ∧
      (μx x).real {ω | noisyRow a b (fun i => V i ω) ≠ pairRow a b x} ≤
        Real.exp (-2*(M:ℝ)*(1/2-δ)^2) := by
  have he (x : Bool) : {ω | noisyRow a b (fun i => V i ω) ≠ pairRow a b x} =
      SixBirdsQGGR.P661NoiseComposition.majorityError x V := by
    ext ω
    exact not_congr (pairRow_injective a b hab).eq_iff
  intro x
  rw [he]
  exact Mediation.NoisyRecords.perTarget_error_bounds hδ0 hδ μx hprob V hindep hmeas hcap x

end

/-! Full-table decoder. One-hot coordinates deliberately use the entire literal
row alphabet, including valid `?` rows. This finite construction trades resources
for a transparent return. Repetition independence is only WITHIN each coordinate
under each actual row law; correlation BETWEEN coordinates is allowed. -/
def rowBit (r s : Row) : Bool := decide (r = s)

theorem rowBit_injective : Function.Injective rowBit := by
  intro a b h
  have he := congrFun h a
  have hba : b = a := by simpa [rowBit] using he.symm
  exact hba.symm

def decodeOneHot (v : Row → Bool) : Option Row :=
  match allRows.find? v with
  | none => none
  | some r => if allRows.all (fun s => v s == rowBit r s) then some r else none

theorem decodeOneHot_codeword (r : Row) : decodeOneHot (rowBit r) = some r := by
  have hs : (allRows.find? (rowBit r)).isSome :=
    List.find?_isSome.mpr ⟨r, mem_allRows r, by simp [rowBit]⟩
  cases he : allRows.find? (rowBit r) with
  | none => simp [he] at hs
  | some s =>
    have hrs : r = s := by simpa [rowBit] using List.find?_some he
    subst s
    simp [decodeOneHot, he]

def noisyRows {M : ℕ} (V : Row → Fin M → Bool) : Option Row :=
  decodeOneHot (fun s => SixBirdsQGGR.P650Binomial.majorityFalse (V s))

/-- Actual binary votes computed from each raw report by THIS classifier.
Invalid reports contribute false at every one-hot coordinate; no selective
discarding or change to the preregistered M occurs. -/
def rawVote (s : Row) (d : RawRecord) : Bool := decide (classify d = .valid s)
def decodeNoisyRaw {M : ℕ} (raw : Fin M → RawRecord) : Option Row :=
  noisyRows (fun s i => rawVote s (raw i))

section
open scoped BigOperators
variable {Ω : Type} [MeasurableSpace Ω]

theorem full_row_error_subset {M : ℕ} (r : Row) (V : Row → Fin M → Ω → Bool) :
    {ω | noisyRows (fun s i => V s i ω) ≠ some r} ⊆
      ⋃ s ∈ allRows.toFinset, SixBirdsQGGR.P661NoiseComposition.majorityError (rowBit r s) (V s) := by
  intro ω hω
  by_contra hout
  have hbits : ∀ s, SixBirdsQGGR.P650Binomial.majorityFalse (fun i => V s i ω) = rowBit r s := by
    intro s
    by_contra hs
    apply hout
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr
      ⟨by simpa using mem_allRows s, hs⟩⟩
  apply hω
  change decodeOneHot (fun s => SixBirdsQGGR.P650Binomial.majorityFalse (fun i => V s i ω)) = some r
  rw [show (fun s => SixBirdsQGGR.P650Binomial.majorityFalse (fun i => V s i ω)) = rowBit r
    from funext hbits]
  exact decodeOneHot_codeword r

/-- SAME whole raw-row probability law for every bit and the actual full-row
decoder event. The finite union bound needs no independence between bits.
Per-target caps are supplied on actual mismatch events, never average Helstrom.
M=0 and all tie patterns are included in the accepted parent endpoint. -/
theorem full_noisy_row_return {M : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1/2)
    (μr : Row → Measure Ω) (hprob : ∀ r, IsProbabilityMeasure (μr r))
    (V : Row → Fin M → Ω → Bool)
    (hindep : ∀ r s, iIndepFun (V s) (μr r))
    (hmeas : ∀ s i, Measurable (V s i))
    (hcap : ∀ r s i, (μr r).real {ω | V s i ω ≠ rowBit r s} ≤ δ) :
    ∀ r,
      (μr r) {ω | noisyRows (fun s i => V s i ω) ≠ some r} ≤
        ∑ s ∈ allRows.toFinset,
          SixBirdsQGGR.P661NoiseComposition.binomialTail M (rowBit r s) ⟨δ,hδ0⟩ ∧
      ∀ s, (μr r).real
          (SixBirdsQGGR.P661NoiseComposition.majorityError (rowBit r s) (V s)) ≤
        Real.exp (-2*(M:ℝ)*(1/2-δ)^2) := by
  intro r
  letI : IsProbabilityMeasure (μr r) := hprob r
  have hbound (s : Row) :=
    SixBirdsQGGR.P716EmptyNoise.binomial_envelope_and_hoeffding_of_probability_caps
      (μr r) hδ0 hδ (rowBit r s) (V s) (hindep r s) (hmeas s) (hcap r s)
  constructor
  · calc
      (μr r) {ω | noisyRows (fun s i => V s i ω) ≠ some r} ≤
          (μr r) (⋃ s ∈ allRows.toFinset,
            SixBirdsQGGR.P661NoiseComposition.majorityError (rowBit r s) (V s)) :=
        measure_mono (full_row_error_subset r V)
      _ ≤ ∑ s ∈ allRows.toFinset,
          (μr r) (SixBirdsQGGR.P661NoiseComposition.majorityError (rowBit r s) (V s)) :=
        measure_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum (fun s _ => (hbound s).1)
  · exact fun s => (hbound s).2

/-- Empirical specialization: the decoder consumes raw records, not a desired
row or supplied label. All caps and independence concern actual computed votes
under the SAME full raw-record law for each target row. -/
theorem raw_noisy_classifier_return {M : ℕ} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1/2)
    (μr : Row → Measure Ω) (hprob : ∀ r, IsProbabilityMeasure (μr r))
    (raw : Fin M → Ω → RawRecord)
    (hindep : ∀ r s, iIndepFun (fun i ω => rawVote s (raw i ω)) (μr r))
    (hmeas : ∀ s i, Measurable (fun ω => rawVote s (raw i ω)))
    (hcap : ∀ r s i, (μr r).real {ω | rawVote s (raw i ω) ≠ rowBit r s} ≤ δ) :
    ∀ r,
      (μr r) {ω | decodeNoisyRaw (fun i => raw i ω) ≠ some r} ≤
        ∑ s ∈ allRows.toFinset,
          SixBirdsQGGR.P661NoiseComposition.binomialTail M (rowBit r s) ⟨δ,hδ0⟩ ∧
      ∀ s, (μr r).real {ω |
          SixBirdsQGGR.P650Binomial.majorityFalse (fun i => rawVote s (raw i ω)) ≠ rowBit r s} ≤
        Real.exp (-2*(M:ℝ)*(1/2-δ)^2) :=
  full_noisy_row_return hδ0 hδ μr hprob
    (fun s i ω => rawVote s (raw i ω)) hindep hmeas hcap

end

end SixBirdsQGGR.Verdict.Records

end

#print axioms SixBirdsQGGR.Verdict.Records.scalar_sound
#print axioms SixBirdsQGGR.Verdict.Records.scalar_tests_disjoint
#print axioms SixBirdsQGGR.Verdict.Records.temporal_tests_disjoint
#print axioms SixBirdsQGGR.Verdict.Records.temporal_sound
#print axioms SixBirdsQGGR.Verdict.Records.delivery_domain_preserved
#print axioms SixBirdsQGGR.Verdict.Records.delivery_result
#print axioms SixBirdsQGGR.Verdict.Records.classifier_total
#print axioms SixBirdsQGGR.Verdict.Records.classifier_disjoint
#print axioms SixBirdsQGGR.Verdict.Records.valid_row_unique
#print axioms SixBirdsQGGR.Verdict.Records.valid_unclassified_retained
#print axioms SixBirdsQGGR.Verdict.Records.row_observation_return
#print axioms SixBirdsQGGR.Verdict.Records.classified_observation_return
#print axioms SixBirdsQGGR.Verdict.Records.comparator_preserved
#print axioms SixBirdsQGGR.Verdict.Records.positive_boundary_unknown
#print axioms SixBirdsQGGR.Verdict.Records.negative_boundary_included
#print axioms SixBirdsQGGR.Verdict.Records.ambiguous_branch_unknown
#print axioms SixBirdsQGGR.Verdict.Records.insensitive_branches_unknown
#print axioms SixBirdsQGGR.Verdict.Records.direct_edge_not_sequential
#print axioms SixBirdsQGGR.Verdict.Records.mechanism_return
#print axioms SixBirdsQGGR.Verdict.Records.row_codeword_reading
#print axioms SixBirdsQGGR.Verdict.Records.row_group_separators
#print axioms SixBirdsQGGR.Verdict.Records.row_separator_condition
#print axioms SixBirdsQGGR.Verdict.Records.row_robust_return
#print axioms SixBirdsQGGR.Verdict.Records.row_erasure_decoder_return
#print axioms SixBirdsQGGR.Verdict.Records.row_distance_lower
#print axioms SixBirdsQGGR.Verdict.Records.row_corruption_decoder_return
#print axioms SixBirdsQGGR.Verdict.Records.pairRow_injective
#print axioms SixBirdsQGGR.Verdict.Records.noisy_row_error_bounds
#print axioms SixBirdsQGGR.Verdict.Records.rowBit_injective
#print axioms SixBirdsQGGR.Verdict.Records.decodeOneHot_codeword
#print axioms SixBirdsQGGR.Verdict.Records.full_row_error_subset
#print axioms SixBirdsQGGR.Verdict.Records.full_noisy_row_return
#print axioms SixBirdsQGGR.Verdict.Records.raw_noisy_classifier_return
