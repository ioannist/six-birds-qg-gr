import SixBirdsQGGR.Completion.CheckedJointPanel

/-! All outcomes stay in the sample space. Width and audit hold even on
bad samples. Only signal enclosure carries a sampling loss. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 110000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

open Adequacy

private theorem tomography_bounds (ω : Tomography.Outcome) :
    (Tomography.interval ω).WellFormed ∧
    (Tomography.interval ω).hi - (Tomography.interval ω).lo = (1/200 : ℚ) :=
  Tomography.rounded_valid (Tomography.estimate (fun i => Tomography.frequency (ω i)))

private theorem wellFormed (d : Records.RawRecord) (F G C : Records.Interval)
    (T : Records.Temporal) (hv : d.version = 1) (hf : d.failedProtocol = false)
    (ha : d.confidenceFailure = declaredAlpha) (hx : d.errorModel = .simultaneous)
    (ef : d.force = some F) (eg : d.negativity = some G)
    (ec : d.spectrum = some C) (et : d.branches = some T)
    (vf : F.WellFormed) (vg : G.WellFormed) (vc : C.WellFormed)
    (vt : ∀ z, (T z).mass.WellFormed ∧ (T z).absCHSH.WellFormed) :
    Records.classify d = .valid (Records.rowOf d) := by
  have hc : Records.confidenceWellFormed d := by
    norm_num [Records.confidenceWellFormed,ha,hx,declaredAlpha]
    intro e
    cases e
  have hi : Records.intervalsWellFormed d := by
    rw [Records.intervalsWellFormed,ef,eg,ec,et]
    exact ⟨vf,vg,vc,vt⟩
  simp [Records.classify,Records.invalidReason,hv,hf,hc,hi]

theorem valid (r : Row) (m : Model) (ω : Data) :
    Records.classify ((protocol r m).raw ω) =
      .valid (Records.rowOf ((protocol r m).raw ω)) :=
  wellFormed ((protocol r m).raw ω) (Potential.interval ω.1.1) (Tomography.interval ω.2.1)
    (Pulse.interval ω.1.2) (Parity.estimate true ω.2.2)
    rfl rfl rfl rfl rfl rfl rfl rfl
    (Potential.valid ω.1.1).1 (tomography_bounds ω.2.1).1 (Pulse.valid ω.1.2).1
    (fun z => (Parity.report_bounds true ω.2.2 z).1)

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

private theorem sameHeader (d : Records.RawRecord) (q r : Row)
    (hq : Records.classify d = .valid q)
    (hv : Records.classify d = .valid (Records.rowOf d))
    (hk : d.comparator = r.comparator)
    (hm : Records.mechanism d.mechanismEvidence = r.mechanism) :
    q.comparator = r.comparator ∧ q.mechanism = r.mechanism := by
  rw [Records.valid_row_unique d q (Records.rowOf d) hq hv]
  exact ⟨hk,hm⟩

theorem metadata (r : Row) (m : Model) (h : Eligible r m) (ω : Data) (q : Row)
    (hq : Records.classify ((protocol r m).raw ω) = .valid q) :
    q.comparator = r.comparator ∧ q.mechanism = r.mechanism :=
  sameHeader ((protocol r m).raw ω) q r hq (valid r m ω) rfl (inspection r m h ω).2

theorem present (r : Row) (m : Model) (h : Eligible r m) (ω : Data) :
    TestsPresent r ((protocol r m).raw ω) uniformResolution := by
  refine ⟨rfl, fun _ => ⟨Potential.interval ω.1.1,rfl,(Potential.valid ω.1.1).2⟩,
    fun _ => ⟨Tomography.interval ω.2.1,rfl,(tomography_bounds ω.2.1).2.le⟩,
    fun _ => ⟨rfl,Parity.estimate true ω.2.2,rfl,?_⟩,
    fun _ => ⟨Pulse.interval ω.1.2,rfl,(Pulse.valid ω.1.2).2⟩,fun _ => (inspection r m h ω).2⟩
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

private theorem accepted_mass (p : Protocol.{0}) (r : Row)
    (registered : p.RegisteredFor r)
    (audit : ∀ ω, MaintainedAudit (p.raw ω) r p.model)
    (ok : ∀ ω, Records.classify (p.raw ω) = .valid (Records.rowOf (p.raw ω)))
    (tests : ∀ ω, TestsPresent r (p.raw ω) uniformResolution)
    (hp : ProtocolEvidence p)
    (cal : p.law p.EnclosureFailure ≤ ENNReal.ofReal (declaredAlpha : ℝ)) :
    AssayEvidence p r uniformResolution ∧
    ENNReal.ofReal (19/20) ≤ p.law (p.Acquired r uniformResolution) := by
  letI : MeasurableSpace p.Outcome := p.measurable
  haveI : IsProbabilityMeasure p.law := hp.probability
  have he : p.Acquired r uniformResolution = p.EnclosureFailureᶜ := by
    apply Set.ext
    intro ω
    constructor
    · exact fun hω hn => hn hω.2.2
    · intro hω
      have enc : ¬¬Records.Encloses (p.raw ω) p.model := hω
      exact ⟨⟨Records.rowOf (p.raw ω),ok ω⟩,tests ω,not_not.mp enc⟩
  have ht : ENNReal.ofReal (19/20) ≤ p.law (p.Acquired r uniformResolution) := by
    rw [he,prob_compl_eq_one_sub hp.measurableFailure]
    refine le_trans ?_ (tsub_le_tsub_left cal 1)
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub (1:ℝ) (by norm_num [declaredAlpha])]
    exact ENNReal.ofReal_le_ofReal (by norm_num [declaredAlpha])
  refine ⟨⟨registered,?_,?_,fun ω _ => audit ω⟩,ht⟩
  · rw [he]; exact hp.measurableFailure.compl
  · exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) ht

theorem acquisition (r : Row) (m : Model) (h : Eligible r m) :
    ProtocolEvidence (protocol r m) ∧ AssayEvidence (protocol r m) r uniformResolution ∧
    ENNReal.ofReal (19/20) ≤ (protocol r m).law ((protocol r m).Acquired r uniformResolution) := by
  have hz := measured r m h
  have hf : @MeasurableSet Data (inferInstanceAs (MeasurableSpace Data))
      (protocol r m).EnclosureFailure := by
    apply MeasurableSet.of_discrete
  have cal : (protocol r m).law (protocol r m).EnclosureFailure ≤
      ENNReal.ofReal (declaredAlpha : ℝ) :=
    hz.2.trans (ENNReal.ofReal_le_ofReal (by norm_num [declaredAlpha]))
  have hp : ProtocolEvidence (protocol r m) :=
    ⟨hz.1,show 0 < declaredAlpha ∧ declaredAlpha < 1 by norm_num [declaredAlpha],
      fun _ _ _ => rfl, fun _ _ _ => rfl, hf, cal,
      fun ω q _ _ => maintained r m h ω q⟩
  exact ⟨hp, accepted_mass (protocol r m) r ⟨Set.mem_singleton r,rfl,h.admission⟩
    (fun ω => maintained r m h ω r) (valid r m) (present r m h) hp cal⟩

end SixBirdsQGGR.Completion.Assay
