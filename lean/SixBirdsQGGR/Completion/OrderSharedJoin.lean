import SixBirdsQGGR.Completion.OrderFixedPreparation

/-! Strengthen the construction in CheckedAssayRealizations by retaining
the join and coherence witnesses through intervention. Apply the clock
and interaction realization to this very same calibrated model. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay.Capability
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

open Process Mediation Packages Mediation.FixedMediatorWords RowWitnesses RowTransports
open Earned



private theorem off_diagonal : diagonalControl WitnessModel.control.matrix ≠
    WitnessModel.control.matrix := by
  intro h
  have hn := congrFun (congrFun h 0) 1
  change Matrix.diagonal (fun i => WitnessModel.control.matrix i i) 0 1 =
    WitnessModel.control.matrix 0 1 at hn
  rw [Matrix.diagonal_apply_ne _ (by decide),WitnessModel.control_entry] at hn
  norm_num at hn

private theorem five : Coherent OriginalTOPlusCore.model := by
  unfold Coherent
  change diagonalControl (FrozenCarrier.orderControl OriginalTOPlusCore.core _).matrix ≠
    (FrozenCarrier.orderControl OriginalTOPlusCore.core _).matrix
  rw [OriginalTOPlusCore.control_matrix]
  exact off_diagonal

private theorem two : Coherent PositivePackage.Frame.model := by
  unfold Coherent
  change diagonalControl (FrozenCarrier.orderControl PositiveBusBridge.core _).matrix ≠
    (FrozenCarrier.orderControl PositiveBusBridge.core _).matrix
  rw [PositiveBusBridge.control_matrix]
  exact off_diagonal

private structure Lab (m : Model) : Prop where
  zych : ZychPrimitiveLaw m.temporal
  xUniform : ∀ i, m.temporal.choiceX i = 1/2
  yUniform : ∀ i, m.temporal.choiceY i = 1/2
  same : SharedWordLaw m

/-- All four starting experiments have two implementations with the same
two observed signals. For positive GIE the entanglement starts at zero. -/
private def Start (g o : Tri) : Prop :=
  ∃ m : Model, m ∈ B ⟨.pos, .seqAGBG, g, o, .neg, .gpt⟩ ∧
    m.core.background = .quantum ∧ (∀ p, Agrees m.core (replaceBus m.core) p) ∧
    Lab m ∧ Signals g o m ∧ 1 ≤ m.core.word.length ∧ JoinPredicate m ∧ Coherent m

private theorem toPlus_neg_hybrid :
    OriginalTOPlusCore.model ∈ B ⟨.pos, .seqAGBG, .pos, .pos, .neg, .gpt⟩ := by
  have hm := OriginalTOPlusCore.actual_compatible
  obtain ⟨hadm, ⟨hstr, hnewt, hgen, htemp, _⟩, hf, hgie, hord, _⟩ := hm
  refine ⟨hadm, ⟨hstr, hnewt, hgen, htemp, ?_⟩, hf, hgie, hord, ?_⟩
  · intro _; exact ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩
  · change predictedPSD OriginalNullWitness.spectral 100 +
      (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
    rw [OriginalNullWitness.spectral_signal_zero]; norm_num


private theorem starts (g o : Tri) (hg : g ≠ .unknown) (ho : o ≠ .unknown) : Start g o := by
  have hp : Start .pos .pos :=
    ⟨OriginalTOPlusCore.model, toPlus_neg_hybrid, rfl, bus_five,
      ⟨OriginalTOPlusCore.actual_zych_law, fun _ => rfl, fun _ => rfl,
        OriginalTOPlusCore.actual_shared_temporal⟩, strong_pair, by decide,
      OriginalTOPlusCore.JoinReturn.actual_JoinPredicate, five⟩
  have hq : Start .pos .neg :=
    ⟨PositivePackage.Frame.model, PositivePackage.Core.actual_compatible, rfl, bus_two,
      ⟨OriginalNullWitness.actual_zych_law, fun _ => rfl, fun _ => rfl,
        PositivePackage.Physics.actual_shared_temporal⟩, gie_only, by decide,
      PositivePackage.Core.actual_JoinPredicate, two⟩
  have hr : Start .neg .pos :=
    ⟨NegPosJoin.model, NegPosJoin.actual_compatible, rfl, bus_five,
      ⟨OriginalTOPlusCore.actual_zych_law, fun _ => rfl, fun _ => rfl,
        OriginalTOPlusCore.actual_shared_temporal⟩, Timing.order_only, by decide,
      NegPosJoin.actual_join, five⟩
  have hs : Start .neg .neg :=
    ⟨OriginalFourthRowSet.joinModel, OriginalFourthRowSet.actual_join_compatible .gpt,
      rfl, bus_two, ⟨OriginalNullWitness.actual_zych_law, fun _ => rfl, fun _ => rfl,
        PositivePackage.Physics.actual_shared_temporal⟩, quiet, by decide,
      OriginalFourthRowSet.actual_join, two⟩
  cases g <;> cases o <;> first | assumption | contradiction

private def Observed (r : Row) (g o : Tri) : Prop :=
  ∃ (a : Mechanism) (m : Model), MechLe a r.mechanism ∧
    m ∈ B ⟨.pos, a, g, o, .neg, .gpt⟩ ∧ tests r m ∧
    (r.mechanism = .seqAGBG → m.core.direct = none) ∧ Lab m ∧ Signals g o m ∧
    JoinPredicate m ∧ Coherent m

private theorem realize (r : Row) (g o : Tri) (h : Start g o) : Observed r g o := by
  obtain ⟨m, hm, hq, ha, hl, hs, hlen, hj, hco⟩ := h
  have hsep := hm.2.1.1.2 rfl
  by_cases hd : r.mechanism = .direct
  · let c := replaceBus m.core
    refine ⟨.direct, intervene m c, Or.inl hd.symm,
      intervene_compatible _ m c hm (fun p _ => ha p) hq,
      ⟨hsep, fun _ => ⟨phase, rfl, phase_entangles⟩⟩,
      (fun hseq => by rw [hd] at hseq; cases hseq),
      ⟨hl.zych, hl.xUniform, hl.yUniform, hl.same⟩, ⟨?_, ?_⟩,
      intervene_join m c ha hlen hj,hco⟩
    · have hnat : (FrozenCarrier.nativeOutput (directCore m.core c) (toDirectPrep c m.point)).matrix =
          (FrozenCarrier.nativeOutput m.core m.point).matrix := congrArg Prod.fst (ha m.point)
      have hmarg : (native (intervene m c)).matrix = (native m).matrix :=
        congrArg partialTraceRight hnat
      change negativity (Classification.partialTranspose (native (intervene m c)).matrix) = _
      rw [hmarg]
      exact hs.gie
    · exact hs.timing
  · refine ⟨.seqAGBG, m, ?_, hm, ⟨hsep, fun h' => (hd h').elim⟩, fun _ => hm.2.1.1.1, hl, hs,hj,hco⟩
    cases e : r.mechanism <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (hd e).elim

private def spectrumFor (c : Tri) : SpectralSource :=
  if c = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral

open OriginalNoiseAlternative.Noise in
private theorem shaped (c : Tri) : Pulse.Shape (spectrumFor c) := by
  unfold spectrumFor
  split_ifs
  · refine ⟨fun _ v => seed v, ?_, ?_, ?_⟩
    · change Measurable (fun x : ℝ × ℝ => 2 * x.2 - 1)
      fun_prop
    · intro u _ v hv
      unfold seed
      exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · intro u v t
      simp only [spectral, one_mul]
  · refine ⟨fun _ _ => 0, measurable_const, ?_, ?_⟩
    · intro _ _ _ _
      norm_num
    · intro u v t
      simp [OriginalNullWitness.spectral]

private theorem separated (r : Row) (g o : Tri) (hg : TriLe g r.gie) (ho : TriLe o r.order)
    (m : Model) (hs : Signals g o m) :
    Separated r (resetForce m (if r.med = .neg then 100 else 1) (spectrumFor r.hybrid)) := by
  have eq {a b k : Tri} (hab : TriLe a b) (hbk : b = k) (hn : k ≠ .unknown) : a = k := by
    rcases hab with he|he
    · exact he.trans hbk
    · exact (hn (hbk.symm.trans he)).elim
  have ht := hs.timing
  constructor
  · intro h
    rw [resetForce_forceSignal]
    simp [h]
  · intro h
    rw [resetForce_forceSignal,if_pos h]
  · intro h
    change entanglementSignal m = _
    rw [hs.gie,if_pos (eq hg h (by decide))]
  · intro h
    change entanglementSignal m = _
    simp [hs.gie,eq hg h (by decide)]
  · intro h
    rw [if_pos (eq ho h (by decide))] at ht
    exact ht
  · intro h
    rw [if_neg (show o ≠ .pos by rw [eq ho h (by decide)]; decide)] at ht
    exact ht
  · intro h
    change predictedPSD (spectrumFor r.hybrid) HybridSpectralTest.testedFrequency = _
    rw [h]
    change predictedPSD OriginalNoiseAlternative.Noise.spectral _ = _
    rw [OriginalNoiseAlternative.Noise.tested_signal]
    norm_num
  · intro h
    change predictedPSD (spectrumFor r.hybrid) HybridSpectralTest.testedFrequency = _
    rw [h]
    exact OriginalNullWitness.spectral_signal_zero _

theorem sourced_join (r : Row) :
    ∃ m : Model, Eligible r m ∧ audited.Compatible r m ∧ Separated r m ∧
      Gravity.Sourced m ∧ Coherent m ∧ JoinPredicate m := by
  have obs (t : Tri) : ∃ s : Tri, s ≠ .unknown ∧ TriLe s t := by
    cases t with
    | unknown => exact ⟨.neg, by decide, Or.inr rfl⟩
    | pos => exact ⟨.pos, by decide, Or.inl rfl⟩
    | neg => exact ⟨.neg, by decide, Or.inl rfl⟩
  obtain ⟨g, ng, hg⟩ := obs r.gie
  obtain ⟨o, no', ho⟩ := obs r.order
  obtain ⟨a, m, ha, hm, hi, he, hl, hs, hj, hco⟩ := realize r g o (starts g o ng no')
  let u : ℝ := if r.med = .neg then 100 else 1
  let w := resetForce m u (spectrumFor r.hybrid)
  have hw : w ∈ B r := by
    have hrf := resetForce_compatible _ _ hm r.med r.hybrid r.comparator
    exact compat_of_mono (r := ⟨r.med, a, g, o, r.hybrid, r.comparator⟩)
      (Or.inl rfl) ha hg ho (Or.inl rfl) hrf
  have hc : SpectralLaw w.spectral ∧ HybridCouplingLaw w := by
    change SpectralLaw (spectrumFor r.hybrid) ∧
      HybridCouplingLaw (resetForce m u (spectrumFor r.hybrid))
    unfold spectrumFor
    split_ifs
    · exact ⟨OriginalNoiseAlternative.Noise.actual_spectral_law, rfl, rfl, trivial⟩
    · exact ⟨OriginalNullWitness.actual_spectral_law, rfl, rfl, trivial⟩
  have hf : forceSignal w ≤ 1 := by
    rw [show w = resetForce m u (spectrumFor r.hybrid) from rfl, resetForce_forceSignal]
    unfold u
    split_ifs <;> norm_num
  have hu : Gravity.UnitSource w.force := ⟨hw.2.1.2.1,rfl,rfl,rfl⟩
  obtain ⟨sourced,hb,transp,_⟩ := Gravity.source_return r w hw hu hl.zych hl.same
  have hj' := (transp .join).mpr (resetForce_join m u (spectrumFor r.hybrid) hj)
  refine ⟨Gravity.retime w, ⟨hb.1, hi, he, hb.2.1.2.1, hb.2.1.2.2.1,
    sourced.legal, hl.xUniform, hl.yUniform, hl.same, hc.1, hc.2, hf,
    shaped r.hybrid, hs.gap⟩, (passes r (Gravity.retime w)).mpr ⟨hb, hi⟩,
    ?_,sourced,hco,hj'⟩
  obtain ⟨fp,fn,gp,gn,tp,tn,cp,cn⟩ := separated r g o hg ho m hs
  exact ⟨fp,fn,gp,gn,tp,tn,cp,cn⟩

#print axioms sourced_join

end SixBirdsQGGR.Completion.Assay.Capability
