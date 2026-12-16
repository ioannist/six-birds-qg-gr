import SixBirdsQGGR.Completion.JointPanel

/-! All outcomes stay in the sample space. Width and audit hold even on
bad samples. Only signal enclosure carries a sampling loss. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

open Adequacy

theorem valid (r : Row) (m : Model) (ω : Data) :
    Records.classify ((protocol r m).raw ω) =
      .valid (Records.rowOf ((protocol r m).raw ω)) := by
  let d := (protocol r m).raw ω
  have hi : Records.intervalsWellFormed d :=
    ⟨(Potential.valid ω.1.1).1, (Tomography.rounded_valid _).1, (Pulse.valid ω.1.2).1,
      fun z => (Parity.report_bounds true ω.2.2 z).1⟩
  have hc : Records.confidenceWellFormed d := by
    change 0 < declaredAlpha ∧ declaredAlpha < 1 ∧
      (Records.ErrorModel.simultaneous = .unionBound → _)
    exact ⟨by norm_num [declaredAlpha], by norm_num [declaredAlpha], by intro e; cases e⟩
  have he : Records.invalidReason d = none := by
    have h₁ : d.version = 1 := rfl
    have h₂ : d.failedProtocol = false := rfl
    simp [Records.invalidReason,h₁,h₂,hc,hi]
  change Records.classify d = _
  rw [Records.classify,he]

theorem inspection (r : Row) (m : Model) (h : Eligible r m) (ω : Data) :
    Records.MechanismCovers ((protocol r m).raw ω).mechanismEvidence m ∧
    Records.mechanism ((protocol r m).raw ω).mechanismEvidence = r.mechanism := by
  have hs := h.inspection.1
  change Records.MechanismCovers
    (if (r.mechanism != .unresolved) then
      ⟨some m.core.direct.isSome, some (!m.core.direct.isSome), some true⟩ else
      ⟨none,none,none⟩) m ∧ Records.mechanism
    (if (r.mechanism != .unresolved) then
      ⟨some m.core.direct.isSome, some (!m.core.direct.isSome), some true⟩ else
      ⟨none,none,none⟩) = r.mechanism
  cases hm : r.mechanism with
  | unresolved => exact ⟨⟨trivial,by intro e; cases e⟩,rfl⟩
  | seqAGBG =>
    have he := h.sequential hm
    rw [he]
    exact ⟨⟨he, fun _ => hs⟩,rfl⟩
  | direct =>
    obtain ⟨d,hd,_⟩ := h.inspection.2 hm
    rw [hd]
    exact ⟨⟨⟨d,hd⟩,fun _ => hs⟩,rfl⟩

theorem metadata (r : Row) (m : Model) (h : Eligible r m) (ω : Data) (q : Row)
    (hq : Records.classify ((protocol r m).raw ω) = .valid q) :
    q.comparator = r.comparator ∧ q.mechanism = r.mechanism := by
  have e := Records.valid_row_unique _ _ _ hq (valid r m ω)
  rw [e]
  exact ⟨rfl,(inspection r m h ω).2⟩

theorem present (r : Row) (m : Model) (h : Eligible r m) (ω : Data) :
    TestsPresent r ((protocol r m).raw ω) uniformResolution := by
  refine ⟨rfl, fun _ => ⟨_,rfl,(Potential.valid ω.1.1).2⟩,
    fun _ => ⟨Tomography.interval ω.2.1,rfl,(Tomography.rounded_valid _).2.le⟩,
    fun _ => ⟨rfl,Parity.estimate true ω.2.2,rfl,?_⟩,
    fun _ => ⟨_,rfl,(Pulse.valid ω.1.2).2⟩,fun _ => (inspection r m h ω).2⟩
  intro z
  have h' := (Parity.report_bounds true ω.2.2 z).2
  exact ⟨h'.1,h'.2 rfl⟩

/-- All source laws are proved for any requested audit on this preparation.
A missing or an unexpected sign cannot relax the trust or shared-word test. -/
theorem maintained (r : Row) (m : Model) (h : Eligible r m) (ω : Data) (q : Row) :
    MaintainedAudit ((protocol r m).raw ω) q m := by
  have ha : TemporalAttachmentLaw m := by
    obtain ⟨n,e,ho,_⟩ := h.same
    rw [TemporalAttachmentLaw,ho]
    exact h.same
  exact ⟨(inspection r m h ω).1,h.admission,h.newton,h.generator,
    fun _ => ⟨h.zych,ha,h.inspection.1⟩, fun _ => ⟨h.spectrum,h.coupled⟩,
    fun _ _ => h.same⟩

theorem acquisition (r : Row) (m : Model) (h : Eligible r m) :
    ProtocolEvidence (protocol r m) ∧ AssayEvidence (protocol r m) r uniformResolution ∧
    ENNReal.ofReal (19/20) ≤ (protocol r m).law ((protocol r m).Acquired r uniformResolution) := by
  have hz := measured r m h
  have hf : MeasurableSet ((protocol r m).EnclosureFailure : Set Data) :=
    MeasurableSet.of_discrete
  have cal : (protocol r m).law (protocol r m).EnclosureFailure ≤
      ENNReal.ofReal (declaredAlpha : ℝ) :=
    hz.2.trans (ENNReal.ofReal_le_ofReal (by norm_num [declaredAlpha]))
  have hp : ProtocolEvidence (protocol r m) :=
    ⟨hz.1,show 0 < declaredAlpha ∧ declaredAlpha < 1 by norm_num [declaredAlpha],
      fun _ _ _ => rfl, fun _ _ _ => rfl, hf, cal,
      fun ω q _ _ => maintained r m h ω q⟩
  have he : (protocol r m).Acquired r uniformResolution =
      (protocol r m).EnclosureFailureᶜ := by
    ext ω
    constructor
    · exact fun hω hn => hn hω.2.2
    · exact fun hω => ⟨⟨_,valid r m ω⟩,present r m h ω,not_not.mp hω⟩
  have ht : ENNReal.ofReal (19/20) ≤
      (protocol r m).law ((protocol r m).Acquired r uniformResolution) := by
    haveI : IsProbabilityMeasure (law m) := hz.1
    rw [he]
    change ENNReal.ofReal (19/20) ≤ (law m) (protocol r m).EnclosureFailureᶜ
    rw [prob_compl_eq_one_sub hf]
    refine le_trans ?_ (tsub_le_tsub_left cal 1)
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub (1:ℝ) (by norm_num [declaredAlpha])]
    exact ENNReal.ofReal_le_ofReal (by norm_num [declaredAlpha])
  refine ⟨hp, ⟨⟨Set.mem_singleton _,rfl,h.admission⟩,?_,?_,
    fun ω _ => maintained r m h ω r⟩,ht⟩
  · rw [he]; exact hf.compl
  · exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) ht

end SixBirdsQGGR.Completion.Assay
