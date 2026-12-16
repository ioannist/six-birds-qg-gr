import SixBirdsQGGR.Completion.ExtInterventionRecords
import SixBirdsQGGR.Completion.ExtRobustReturn
import SixBirdsQGGR.Completion.ExtCrossedReturn
import SixBirdsQGGR.Completion.OrderPreparationRange
import SixBirdsQGGR.Verdict.Instances
import SixBirdsQGGR.Verdict.WeakPhaseRecordReturn

/-! Route R3 (`ROUTE-EXT-INTERVENTION-ADEQUACY`), Module 2:
Compatible family `Bplus r d`, monotone contraction under additional valid
observations, sound shadow exclusions via R1 `robust_parent_return`, sound JOIN
exclusions via preparation reachability (`CanDephase`) and cross-leakage,
sound foreclosure rejection, exact preservation of empty vs inhabited zero-label
families, and general measure-theoretic minimax & calibrated discriminator laws. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Integration.Stage4Argument
open SixBirdsQGGR.Completion

/-- Real coherence entry `Re((orderControl m.core p).matrix 0 1)` of a preparation `p`. -/
def controlCoherence (m : Model) (p : FrozenCarrier.Preparation m.core) : ℝ :=
  ((FrozenCarrier.orderControl m.core p).matrix 0 1).re

/-- Population entry `Re((orderControl m.core p).matrix c c)` of a preparation `p`. -/
def controlPop (m : Model) (p : FrozenCarrier.Preparation m.core) (c : Qubit) : ℝ :=
  ((FrozenCarrier.orderControl m.core p).matrix c c).re

/-- Non-circular model compatibility with an independently reconstructed control-coherence
reading. Explicitly ignores `c.command` (raw command names never exclude models) and
returns `True` on `c.status = .failed _` (failed attempts never prove physical impossibility). -/
def ControlReadingCompatible (c : ControlCoherenceReading) (m : Model) : Prop :=
  match c.status with
  | .failed _ => True
  | .succeeded =>
      ∃ p : Preparation m,
        Records.optionCovers c.reCoherence (controlCoherence m p.val) ∧
        Records.optionCovers c.pop0 (controlPop m p.val 0) ∧
        Records.optionCovers c.pop1 (controlPop m p.val 1)

/-- Non-circular model compatibility with independently acquired crossed-parent interval
enclosures on the 2x2 seed grid. -/
def CrossedReadingCompatible (x : CrossedParentEnclosure) (m : Model) : Prop :=
  ∃ j00 j01 j10 : State m,
    quantum m j00 = quantum m j01 ∧
    geometry m j00 = geometry m j10 ∧
    Records.optionCovers x.q00 ((quantum m j00).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re ∧
    Records.optionCovers x.q10 ((quantum m j10).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re ∧
    Records.optionCovers x.g00 ((geometry m j00).2.1 0).re ∧
    Records.optionCovers x.g01 ((geometry m j01).2.1 0).re

/-- Non-circular model compatibility with source on/off intervention readings. -/
def SourceToggleCompatible (s : SourceToggleReading) (m : Model) : Prop :=
  Records.optionCovers s.onForce (forceSignal m) ∧
  Records.optionCovers s.onBranch0CHSH |bellScore m m.point 0|

/-- Full non-circular compatibility of a model `m` with an `ExtendedRecord`. -/
def InterventionCompatible (d : ExtendedRecord) (m : Model) : Prop :=
  Records.Encloses d.forget m ∧
  (∀ c, d.controlChallenge = some c → ControlReadingCompatible c m) ∧
  (∀ c ∈ d.extraReadings, ControlReadingCompatible c m) ∧
  (∀ x, d.crossedParents = some x → CrossedReadingCompatible x m) ∧
  (∀ s, d.sourceToggle = some s → SourceToggleCompatible s m)

/-- Extended compatible family `B^+(r, d^+) = { m ∈ B(r) : InterventionCompatible d^+ m }`. -/
def Bplus (r : Row) (d : ExtendedRecord) : Set Model :=
  { m | m ∈ B r ∧ InterventionCompatible d m }

/-- Audited extended compatible family `B^+_aud(r, d^+)`. -/
def BplusAudited (r : Row) (d : ExtendedRecord) : Set Model :=
  { m | Earned.audited.Compatible r m ∧ InterventionCompatible d m }

/-- Semantic family-status predicates distinguishing empty, inhabited zero-label,
and unanimously supported label families. -/
def FamilyEmpty (S : Set Model) : Prop := S = ∅

def FamilyUnclassified (r : Row) (S : Set Model) : Prop :=
  S.Nonempty ∧ ∀ m ∈ S, ∀ ell : Label, ¬ certificate r ell m

def FamilySupportsLabel (r : Row) (S : Set Model) (ell : Label) : Prop :=
  S.Nonempty ∧ ∀ m ∈ S, certificate r ell m

theorem empty_not_unclassified (r : Row) (S : Set Model) :
    FamilyEmpty S → ¬ FamilyUnclassified r S := by
  rintro hE ⟨⟨m, hm⟩, _⟩
  rw [hE] at hm
  exact hm

theorem empty_not_supports (r : Row) (S : Set Model) (ell : Label) :
    FamilyEmpty S → ¬ FamilySupportsLabel r S ell := by
  rintro hE ⟨⟨m, hm⟩, _⟩
  rw [hE] at hm
  exact hm

theorem unclassified_not_supports (r : Row) (S : Set Model) (ell : Label) :
    FamilyUnclassified r S → ¬ FamilySupportsLabel r S ell := by
  rintro ⟨_, hU⟩ ⟨⟨m, hm⟩, hS⟩
  exact hU m hm ell (hS m hm)

/-- Property 1: `B^+(r, d^+) ⊆ B(r)`. -/
theorem Bplus_subset_B (r : Row) (d : ExtendedRecord) : Bplus r d ⊆ B r :=
  fun _ hm => hm.1

theorem BplusAudited_subset_Bplus (r : Row) (d : ExtendedRecord) :
    BplusAudited r d ⊆ Bplus r d :=
  fun m hm => ⟨((Earned.passes r m).mp hm.1).1, hm.2⟩

/-- Property 2: Adding any further valid observation can only contract `B^+`. -/
theorem Bplus_addReading_subset (r : Row) (d : ExtendedRecord) (c : ControlCoherenceReading) :
    Bplus r (d.addReading c) ⊆ Bplus r d := by
  intro m ⟨hB, hEnc, hCtrl, hExtra, hCross, hSrc⟩
  refine ⟨hB, hEnc, hCtrl, fun c' hc' => hExtra c' (List.mem_cons_of_mem c hc'), hCross, hSrc⟩

theorem Bplus_refine_subset (r : Row) (d : ExtendedRecord) (P : Model → Prop) :
    { m ∈ Bplus r d | P m } ⊆ Bplus r d :=
  fun _ hm => hm.1

/-- Changing only `c.command` never changes `ControlReadingCompatible`. -/
theorem controlReading_command_invariant (c : ControlCoherenceReading) (cmd : PreparationCommand)
    (m : Model) :
    ControlReadingCompatible { c with command := cmd } m ↔ ControlReadingCompatible c m := by
  unfold ControlReadingCompatible
  cases c.status <;> exact Iff.rfl

/-- A failed preparation attempt never excludes any model. -/
theorem controlReading_failed_compatible (c : ControlCoherenceReading) (reason : String)
    (hf : c.status = .failed reason) (m : Model) :
    ControlReadingCompatible c m := by
  unfold ControlReadingCompatible
  rw [hf]
  trivial

/-- Property 3a: Sound exclusion of `ShadowQPredicate` via R1 `robust_parent_return`
whenever crossed-parent `g00, g01` intervals are strictly disjoint. -/
theorem exclude_shadowQ_of_crossed (r : Row) (d : ExtendedRecord) (x : CrossedParentEnclosure)
    (i0 i1 : Records.Interval)
    (hx : d.crossedParents = some x)
    (hg0 : x.g00 = some i0) (hg1 : x.g01 = some i1)
    (hdisj : i0.hi < i1.lo ∨ i1.hi < i0.lo) :
    ∀ m ∈ Bplus r d, ¬ ShadowQPredicate m := by
  intro m hm
  obtain ⟨j00, j01, _, hqeq, _, _, _, hc0, hc1⟩ := hm.2.2.2.2.1 x hx
  rw [hg0] at hc0
  rw [hg1] at hc1
  have hgne : geometry m j00 ≠ geometry m j01 := by
    intro hgeq
    have hre : ((geometry m j00).2.1 0).re = ((geometry m j01).2.1 0).re :=
      congrArg (fun g => (g.2.1 0).re) hgeq
    rcases hdisj with hlt | hlt
    · have hlt' : (i0.hi : ℝ) < (i1.lo : ℝ) := by exact_mod_cast hlt
      linarith [hc0.2, hc1.1]
    · have hlt' : (i1.hi : ℝ) < (i0.lo : ℝ) := by exact_mod_cast hlt
      linarith [hc1.2, hc0.1]
  exact robust_parent_return.1 m ⟨j00, j01, hqeq, hgne⟩

/-- Property 3b: Sound exclusion of `ShadowGPredicate` via R1 `robust_parent_return`
whenever crossed-parent `q00, q10` intervals are strictly disjoint. -/
theorem exclude_shadowG_of_crossed (r : Row) (d : ExtendedRecord) (x : CrossedParentEnclosure)
    (i0 i1 : Records.Interval)
    (hx : d.crossedParents = some x)
    (hq0 : x.q00 = some i0) (hq1 : x.q10 = some i1)
    (hdisj : i0.hi < i1.lo ∨ i1.hi < i0.lo) :
    ∀ m ∈ Bplus r d, ¬ ShadowGPredicate m := by
  intro m hm
  obtain ⟨j00, _, j10, _, hgeq, hc0, hc1, _, _⟩ := hm.2.2.2.2.1 x hx
  rw [hq0] at hc0
  rw [hq1] at hc1
  have hqne : quantum m j00 ≠ quantum m j10 := by
    intro hqeq
    have hre : ((quantum m j00).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re =
        ((quantum m j10).2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re :=
      congrArg (fun q => (q.2.1 0 (0,0,0,0,0,0) (0,0,0,0,0,0)).re) hqeq
    rcases hdisj with hlt | hlt
    · have hlt' : (i0.hi : ℝ) < (i1.lo : ℝ) := by exact_mod_cast hlt
      linarith [hc0.2, hc1.1]
    · have hlt' : (i1.hi : ℝ) < (i0.lo : ℝ) := by exact_mod_cast hlt
      linarith [hc1.2, hc0.1]
  exact robust_parent_return.2.1 m ⟨j00, j10, hgeq, hqne⟩

/-- Property 4a: Sound exclusion of `JoinPredicate` from failed diagonal-preparation
reachability (`¬ CanDephase m`) for any admitted model `m ∈ B r`. -/
theorem exclude_join_of_not_canDephase (r : Row) (m : Model)
    (hm : m ∈ B r) (hnc : ¬ Assay.Capability.CanDephase m) :
    ¬ JoinPredicate m := by
  rintro ⟨_, _, d, hmatch, _⟩
  exact hnc (Assay.Capability.matching_diagonal m d.package hmatch hm.1.2.1)

/-- Property 4b: For any model `m` with `controlCoherence m m.point = 1/2`, every allowed
preparation of `Assay.Capability.fixed m` retains control coherence `1/2`. -/
theorem fixed_controlCoherence (m : Model) (hcoh : controlCoherence m m.point = 1/2)
    (p : Preparation (Assay.Capability.fixed m)) :
    controlCoherence (Assay.Capability.fixed m) p.val = 1/2 := by
  have he : p.val.mediator = m.point.mediator := p.property.2.2.1
  have ho : FrozenCarrier.orderControl (Assay.Capability.fixed m).core p.val =
      FrozenCarrier.orderControl m.core m.point := by
    change FrozenCarrier.orderControl m.core p.val = _
    unfold FrozenCarrier.orderControl
    cases m.core.order <;> simp only [he]
  unfold controlCoherence
  rw [ho]
  exact hcoh

/-- Property 4c: Any succeeded control reading with coherence upper bound `< 1/2`
soundly excludes `Assay.Capability.fixed m`. -/
theorem exclude_fixed_of_coherence_lt_half (m : Model)
    (hcoh : controlCoherence m m.point = 1/2)
    (c : ControlCoherenceReading) (i : Records.Interval)
    (hsuc : c.status = .succeeded) (hrc : c.reCoherence = some i) (hhi : i.hi < 1/2) :
    ¬ ControlReadingCompatible c (Assay.Capability.fixed m) := by
  unfold ControlReadingCompatible
  rw [hsuc]
  rintro ⟨p, hcov, _, _⟩
  rw [hrc] at hcov
  change i.Covers (controlCoherence (Assay.Capability.fixed m) p.val) at hcov
  rw [fixed_controlCoherence m hcoh p] at hcov
  exact interval_excludes_half_of_hi_lt i hhi hcov

/-- Property 5: Sound rejection of foreclosure via an actual non-direct witness or
the weak-phase within-family lawful witness. -/
theorem reject_foreclosure_of_non_direct (r : Row) (hne : r.mechanism ≠ .direct) :
    ¬ ForeclosurePredicate r :=
  robust_parent_return.2.2.2.2.2.2.2.2.2.1.2.2 r hne

theorem reject_refinement_foreclosure (κ : Comparator) :
    ¬ refinementFamily.NoLawfulRefinement
        (WeakPhaseRecordReturn.RecordLawful
          (OriginalNegativeMediationRecord.commonRecord κ)
          (OriginalNullWitness.row κ)) :=
  (robust_parent_return.2.2.2.2.2.2.2.2.2.1.1 κ).2.1

/-- Information-theoretic Law 1 (Baseline Minimax Floor): identical probability laws
force worst-case error `≥ 1/2` for every real functional and every measurable decision event. -/
theorem minimax_half_of_equal_laws_fn {Ω : Type} [MeasurableSpace Ω]
    (μ₀ μ₁ : Measure Ω) (heq : μ₀ = μ₁) :
    ∀ f : Measure Ω → ℝ, 1/2 ≤ max (1 - f μ₀) (f μ₁) := by
  intro f
  rw [← heq, le_max_iff]
  by_cases h : 1/2 ≤ f μ₀
  · exact Or.inr h
  · exact Or.inl (by linarith)

theorem minimax_half_of_equal_laws_event {Ω : Type} [MeasurableSpace Ω]
    (μ₀ μ₁ : Measure Ω) [IsProbabilityMeasure μ₀] (heq : μ₀ = μ₁)
    (A : Set Ω) (hA : MeasurableSet A) :
    (1/2 : ℝ) ≤ max (μ₀.real Aᶜ) (μ₁.real A) := by
  rw [← heq]
  have hsum : μ₀.real Aᶜ = 1 - μ₀.real A := by
    rw [Measure.real, Measure.real, prob_compl_eq_one_sub hA,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hsum, le_max_iff]
  by_cases h : (1/2 : ℝ) ≤ μ₀.real A
  · exact Or.inr h
  · exact Or.inl (by linarith)

/-- Information-theoretic Law 2 (Exact Discriminator under Disjoint Supports):
if calibrated extended laws `μ₀, μ₁` concentrate on disjoint measurable supports `S₀, S₁`,
the decision event `S₀` achieves exact zero error on both models. -/
theorem exact_discriminator_of_disjoint_supports {Ω : Type} [MeasurableSpace Ω]
    (μ₀ μ₁ : Measure Ω) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (S₀ S₁ : Set Ω) (hS₀ : MeasurableSet S₀) (hS₁ : MeasurableSet S₁)
    (hdisj : Disjoint S₀ S₁)
    (h0 : μ₀ S₀ = 1) (h1 : μ₁ S₁ = 1) :
    μ₀ S₀ᶜ = 0 ∧ μ₁ S₀ = 0 ∧ max (μ₀.real S₀ᶜ) (μ₁.real S₀) = 0 := by
  have he0 : μ₀ S₀ᶜ = 0 := by
    rw [prob_compl_eq_one_sub hS₀, h0, tsub_self]
  have hsub : S₀ ⊆ S₁ᶜ := hdisj.subset_compl_right
  have he1 : μ₁ S₀ = 0 := by
    have hle : μ₁ S₀ ≤ μ₁ S₁ᶜ := measure_mono hsub
    rw [prob_compl_eq_one_sub hS₁, h1, tsub_self] at hle
    exact le_antisymm hle (zero_le _)
  refine ⟨he0, he1, ?_⟩
  simp [Measure.real, he0, he1]

/-- Information-theoretic Law 3 (Calibrated `(1 - α)` Discriminator Bound):
if calibrated extended laws land in disjoint certified regions `S₀, S₁` each with
probability `≥ 1 - α`, then the decision event `S₀` has both Type-I and Type-II
error `≤ α` (strictly beating the baseline minimax floor `1/2` whenever `α < 1/2`). -/
theorem calibrated_discriminator_error_bound {Ω : Type} [MeasurableSpace Ω]
    (μ₀ μ₁ : Measure Ω) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (S₀ S₁ : Set Ω) (hS₀ : MeasurableSet S₀) (hS₁ : MeasurableSet S₁)
    (hdisj : Disjoint S₀ S₁)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : ENNReal.ofReal (1 - α) ≤ μ₀ S₀)
    (h1 : ENNReal.ofReal (1 - α) ≤ μ₁ S₁) :
    μ₀ S₀ᶜ ≤ ENNReal.ofReal α ∧
    μ₁ S₀ ≤ ENNReal.ofReal α ∧
    max (μ₀.real S₀ᶜ) (μ₁.real S₀) ≤ α := by
  have h1α : 0 ≤ 1 - α := by linarith
  have hsub_eq : (1 : ENNReal) - ENNReal.ofReal (1 - α) = ENNReal.ofReal α := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h1α]
    congr 1
    ring
  have he0 : μ₀ S₀ᶜ ≤ ENNReal.ofReal α := by
    rw [prob_compl_eq_one_sub hS₀, ← hsub_eq]
    exact tsub_le_tsub_left h0 1
  have he1_compl : μ₁ S₁ᶜ ≤ ENNReal.ofReal α := by
    rw [prob_compl_eq_one_sub hS₁, ← hsub_eq]
    exact tsub_le_tsub_left h1 1
  have he1 : μ₁ S₀ ≤ ENNReal.ofReal α :=
    (measure_mono hdisj.subset_compl_right).trans he1_compl
  refine ⟨he0, he1, max_le ?_ ?_⟩
  · have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he0
    rwa [ENNReal.toReal_ofReal hα0] at hreal
  · have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he1
    rwa [ENNReal.toReal_ofReal hα0] at hreal

end SixBirdsQGGR.Completion.Ext
