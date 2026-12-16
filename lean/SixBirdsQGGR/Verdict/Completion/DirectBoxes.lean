import SixBirdsQGGR.Verdict.Completion.DirectCalibration
import SixBirdsQGGR.Verdict.Instances

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 650000
set_option maxRecDepth 2000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.Completion.RealDirect
open Process Mediation Packages ConcreteSemantics FixedMediatorWords RowWitnesses

open RowTransports

/-! Four joint sign pairs. The unmeasured cases follow by the
original monotonicity theorem. Every witness has separable input
and a product probe entangled by the installed direct gate.
The two base changes of spectrum and the row transport reuse
the proofs from Instances.lean, section 2. -/

def VerifiedDirect (m : Model) : Prop :=
  ∃ D, m.core.direct = some D ∧ EntanglesProduct D

def BaseBox (g t : Tri) (P : Model → Prop) : Prop :=
  ∃ m : Model, m ∈ B ⟨.pos, .direct, g, t, .neg, .gpt⟩ ∧
    Classification.SeparableMatrix m.point.matter.matrix ∧ VerifiedDirect m ∧ P m

theorem install_box {g t : Tri} {P : Model → Prop} (m : Model)
    (hm : m ∈ B ⟨.pos, .seqAGBG, g, t, .neg, .gpt⟩)
    (hq : m.core.background = .quantum)
    (D : FrozenCarrier.DirectPrimitive) (w : Bool) (hc : EntanglesProduct D)
    (ht : Transfer D w m) (hp : P (install D w m)) : BaseBox g t P :=
  ⟨install D w m, install_compatible D w _ m hm ht hq, hm.2.1.1.2 rfl,
    ⟨D, rfl, hc⟩, hp⟩

theorem join_box {g t : Tri} (m : Model)
    (hm : m ∈ B ⟨.pos, .seqAGBG, g, t, .neg, .gpt⟩)
    (hq : m.core.background = .quantum)
    (ht : FullTransfer cz true m) (hl : 0 < m.core.word.length) (hj : JoinPredicate m) :
    BaseBox g t JoinPredicate :=
  install_box m hm hq cz true cz_calibration (fun p _ => ht p) (install_join cz m ht hl hj)

private theorem toPlus_neg_hybrid :
    OriginalTOPlusCore.model ∈ B ⟨.pos, .seqAGBG, .pos, .pos, .neg, .gpt⟩ := by
  have hm := OriginalTOPlusCore.actual_compatible
  obtain ⟨hadm, ⟨hstr, hnewt, hgen, htemp, _⟩, hf, hgie, hord, _⟩ := hm
  refine ⟨hadm, ⟨hstr, hnewt, hgen, htemp, ?_⟩, hf, hgie, hord, ?_⟩
  · intro _; exact ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩
  · change predictedPSD OriginalNullWitness.spectral 100 +
      (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
    rw [OriginalNullWitness.spectral_signal_zero]; norm_num

private theorem sharedShadowQ_neg_hybrid :
    SharedShadowQNative.model ∈ B ⟨.pos, .seqAGBG, .pos, .pos, .neg, .gpt⟩ := by
  have hm := SharedShadowQHeadline.actual_compatible .gpt
  obtain ⟨hadm, ⟨hstr, hnewt, hgen, htemp, _⟩, hf, hgie, hord, _⟩ := hm
  refine ⟨hadm, ⟨hstr, hnewt, hgen, htemp, ?_⟩, hf, hgie, hord, ?_⟩
  · intro _; exact ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩
  · change predictedPSD OriginalNullWitness.spectral 100 +
      (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
    rw [OriginalNullWitness.spectral_signal_zero]; norm_num

private theorem transport_base {gie0 order0 : Tri} {mech0 : Mechanism}
    {m : Model} (hm : m ∈ B ⟨.pos, mech0, gie0, order0, .neg, .gpt⟩)
    (r : Row) (hmech : MechLe mech0 r.mechanism)
    (hgie : TriLe gie0 r.gie) (horder : TriLe order0 r.order) :
    let u : ℝ := if r.med = .neg then 100 else 1
    let spec : SpectralSource :=
      if r.hybrid = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral
    resetForce m u spec ∈ B r := by
  dsimp only
  have hrf := resetForce_compatible ⟨.pos, mech0, gie0, order0, .neg, .gpt⟩ m hm r.med r.hybrid r.comparator
  exact compat_of_mono (r := ⟨r.med, mech0, gie0, order0, r.hybrid, r.comparator⟩) (r' := r)
    (Or.inl rfl) hmech hgie horder (Or.inl rfl) hrf

private theorem tri_ne_pos_le {a : Tri} (h : a ≠ .pos) : TriLe .neg a := by
  cases a with
  | pos => exact (h rfl).elim
  | neg => exact Or.inl rfl
  | unknown => exact Or.inr rfl


def InDirectRows (r : Row) (P : Model → Prop) : Prop :=
  ∃ m ∈ B r, Classification.SeparableMatrix m.point.matter.matrix ∧ VerifiedDirect m ∧ P m

theorem all_signs {P : Model → Prop}
    (lift : ∀ (m : Model) (u : ℝ) (s : SpectralSource), P m → P (resetForce m u s))
    (pp : BaseBox .pos .pos P) (pn : BaseBox .pos .neg P)
    (np : BaseBox .neg .pos P) (nn : BaseBox .neg .neg P)
    (r : Row) (h : r.mechanism = .direct) :
    InDirectRows r P := by
  obtain ⟨g, t, hg, ht, m, hm, hs, hd, hp⟩ :
      ∃ g t, TriLe g r.gie ∧ TriLe t r.order ∧ BaseBox g t P := by
    by_cases h1 : r.gie = .pos
    · by_cases h2 : r.order = .pos
      · exact ⟨_, _, Or.inl h1.symm, Or.inl h2.symm, pp⟩
      · exact ⟨_, _, Or.inl h1.symm, tri_ne_pos_le h2, pn⟩
    · by_cases h2 : r.order = .pos
      · exact ⟨_, _, tri_ne_pos_le h1, Or.inl h2.symm, np⟩
      · exact ⟨_, _, tri_ne_pos_le h1, tri_ne_pos_le h2, nn⟩
  let u : ℝ := if r.med = .neg then 100 else 1
  let s := if r.hybrid = .pos then OriginalNoiseAlternative.Noise.spectral
    else OriginalNullWitness.spectral
  exact ⟨resetForce m u s, transport_base hm r (Or.inl h.symm) hg ht, hs, hd, lift m u s hp⟩

theorem joins (r : Row) (h : r.mechanism = .direct) :
    InDirectRows r JoinPredicate := by
  refine all_signs resetForce_join ?_ ?_ ?_ ?_ r h
  · exact join_box OriginalTOPlusCore.model toPlus_neg_hybrid rfl (time_transfer _ rfl)
      (by decide) OriginalTOPlusCore.JoinReturn.actual_JoinPredicate
  · exact join_box PositivePackage.Frame.model PositivePackage.Core.actual_compatible rfl
      (bus_transfer _ rfl) (by decide) PositivePackage.Core.actual_JoinPredicate
  · exact join_box NegPosJoin.model NegPosJoin.actual_compatible rfl
      (time_transfer _ rfl) (by decide) NegPosJoin.actual_join
  · exact join_box OriginalFourthRowSet.joinModel (OriginalFourthRowSet.actual_join_compatible .gpt)
      rfl (bus_transfer _ rfl) (by decide) OriginalFourthRowSet.actual_join

theorem quantum_shadows (r : Row) (h : r.mechanism = .direct) :
    InDirectRows r ShadowQPredicate := by
  refine all_signs resetForce_shadowQ ?_ ?_ ?_ ?_ r h
  · have ht := q_transfer SharedShadowQNative.model rfl rfl
    exact install_box _ sharedShadowQ_neg_hybrid rfl cz false cz_calibration ht
      (install_shadowQ _ _ _ ht SharedShadowQCertificate.actual_shadowQ)
  · have ht : Transfer cz true OriginalShadowQ.model := fun p _ =>
      bus_transfer OriginalShadowQ.model rfl p
    exact install_box _ OriginalShadowQ.actual_compatible rfl cz true cz_calibration ht
      (install_shadowQ _ _ _ ht OriginalShadowQ.actual_shadowQ)
  · have ht := q_transfer NegPosShadowQ.model rfl rfl
    exact install_box _ NegPosShadowQ.actual_compatible rfl cz false cz_calibration ht
      (install_shadowQ _ _ _ ht NegPosShadowQ.actual_shadowQ)
  · have ht : Transfer cz true NegNegQuantumShadowQ.model := fun p _ =>
      bus_transfer NegNegQuantumShadowQ.model rfl p
    exact install_box _ NegNegQuantumShadowQ.actual_compatible rfl cz true cz_calibration ht
      (install_shadowQ _ _ _ ht NegNegQuantumShadowQ.actual_shadowQ)

theorem geometry_shadows (r : Row) (h : r.mechanism = .direct) :
    InDirectRows r ShadowGPredicate := by
  refine all_signs resetForce_shadowG ?_ ?_ ?_ ?_ r h
  · exact ⟨BlockDiagShadowG.model (some cz), BlockDiagShadowG.compatible_cz,
      Classification.productInput_separable, ⟨cz, rfl, cz_calibration⟩, BlockDiagShadowG.actual_shadowG _⟩
  · have ht : Transfer cz true OriginalShadowGControl.model := fun p _ =>
      bus_transfer OriginalShadowGControl.model rfl p
    exact install_box _ OriginalShadowGControl.actual_compatible rfl cz true cz_calibration ht
      (install_shadowG _ _ _ ht OriginalShadowGControl.actual_shadowG)
  · exact install_box _ BlockDiagShadowG.compatible_none rfl cx false cx_calibration g_transfer
      (install_shadowG _ _ _ g_transfer (BlockDiagShadowG.actual_shadowG none))
  · have ht : Transfer cz true OriginalFourthRowSet.shadowModel := fun p _ =>
      bus_transfer OriginalFourthRowSet.shadowModel rfl p
    exact install_box _ (OriginalFourthRowSet.actual_shadow_compatible .gpt) rfl cz true cz_calibration ht
      (install_shadowG _ _ _ ht OriginalFourthRowSet.actual_shadowG)

end SixBirdsQGGR.Verdict.Completion.RealDirect
end
