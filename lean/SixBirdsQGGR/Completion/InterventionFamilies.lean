import SixBirdsQGGR.Completion.InterventionTransport
import SixBirdsQGGR.Verdict.Instances

/-!
For each semantic predicate it suffices to realize four fully observed
pairs of signs. Compatibility is monotone under loss of observations.
The original force and spectral transport preserves the positive and
negative margins and the predicates. Those proofs for the two sources
and the sign order are reused from Instances §2 and RowTransports.
-/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Earned
open Verdict Process Mediation Packages Verdict.ConcreteSemantics Mediation.FixedMediatorWords

open RowWitnesses RowTransports

def replaceBus (T : FrozenCarrier.Theory) : Intervention T := ⟨phase, []⟩
def prepend (T : FrozenCarrier.Theory) (d : FrozenCarrier.DirectPrimitive) : Intervention T :=
  ⟨d, T.word⟩

/-- Exact substitution on every preparation. Order control uses the
same source. The direct gate implements the entire AB part of the bus. -/
theorem bus_agrees (T : FrozenCarrier.Theory) (hn : T.direct = none)
    (hu : ProcessEmbedding.circuit T.alphabet T.word =
      phase.operation ⊗ₖ (1 : CMatrix (Fin T.mediatorSize) (Fin T.mediatorSize)))
    (p : FrozenCarrier.Preparation T) : Agrees T (replaceBus T) p := by
  apply Prod.ext
  · change (1 : CMatrix (Classification.Path × Fin T.mediatorSize)
            (Classification.Path × Fin T.mediatorSize)) *
          ((phase.operation * p.matter.matrix * phase.operationᴴ) ⊗ₖ p.mediator.matrix) *
          (1 : CMatrix (Classification.Path × Fin T.mediatorSize)
            (Classification.Path × Fin T.mediatorSize))ᴴ =
        ProcessEmbedding.circuit T.alphabet T.word * (FrozenCarrier.directInput T p).matrix *
          (ProcessEmbedding.circuit T.alphabet T.word)ᴴ
    rw [hu, FrozenCarrier.directInput, hn]
    simp only [FrozenCarrier.initial, Density.tensor, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  · rfl

theorem bus_two : ∀ p, Agrees PositiveBusBridge.core (replaceBus PositiveBusBridge.core) p :=
  bus_agrees _ rfl PositiveBusBridge.actual_bus_operator

theorem bus_five : ∀ p, Agrees OriginalTOPlusCore.core (replaceBus OriginalTOPlusCore.core) p :=
  bus_agrees _ rfl OriginalTOPlusCore.native_operator

/-- A fixed matter input restricts neither the mediator nor continuations. -/
theorem preserves_fixed (m : Model) (d : FrozenCarrier.DirectPrimitive)
    (R : Density Classification.Path) (hn : m.core.direct = none)
    (hp : m.domain.matter = some R) (hd : d.operation * R.matrix * d.operationᴴ = R.matrix) :
    Preserves m (prepend m.core d) := by
  intro p h
  rw [hp] at h
  have he : p.matter = R := h
  apply Prod.ext
  · let U := ProcessEmbedding.circuit m.core.alphabet m.core.word
    change U * ((d.operation * p.matter.matrix * d.operationᴴ) ⊗ₖ p.mediator.matrix) * Uᴴ =
        U * (FrozenCarrier.directInput m.core p).matrix * Uᴴ
    rw [FrozenCarrier.directInput, hn]
    simp only [FrozenCarrier.initial, Density.tensor, he, hd]
  · rfl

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

/-- Transport a base `(pos, mech, gie0, order0, neg, gpt)` witness to any target
row `r` whose `(gie, order)` is compatible with `(gie0, order0)` and whose
`mechanism` is compatible with `mech`. -/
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


private def Box (P : Model → Prop) (g o : Tri) : Prop :=
  ∃ m : Model, m ∈ B ⟨.pos, .direct, g, o, .neg, .gpt⟩ ∧
    Classification.SeparableMatrix m.point.matter.matrix ∧
    (∃ d, m.core.direct = some d ∧ entangles d) ∧ P m

private theorem box_of_replacement {P : Model → Prop} {g o : Tri}
    (m : Model) (c : Intervention m.core)
    (hm : m ∈ B ⟨.pos, .seqAGBG, g, o, .neg, .gpt⟩)
    (hq : m.core.background = .quantum) (ha : Preserves m c)
    (hd : entangles c.gate) (hp : P (intervene m c)) : Box P g o :=
  ⟨intervene m c, intervene_compatible _ m c hm ha hq,
    hm.2.1.1.2 rfl, ⟨c.gate, rfl, hd⟩, hp⟩

private theorem join_box {g o : Tri} (m : Model)
    (hm : m ∈ B ⟨.pos, .seqAGBG, g, o, .neg, .gpt⟩)
    (hq : m.core.background = .quantum)
    (ha : ∀ p, Agrees m.core (replaceBus m.core) p)
    (hlen : 1 ≤ m.core.word.length) (hj : JoinPredicate m) :
    Box JoinPredicate g o :=
  box_of_replacement m (replaceBus m.core) hm hq (fun p _ => ha p) phase_entangles
    (intervene_join m _ ha hlen hj)

private theorem q_box {g o : Tri} (m : Model) (c : Intervention m.core)
    (hm : m ∈ B ⟨.pos, .seqAGBG, g, o, .neg, .gpt⟩)
    (hq : m.core.background = .quantum)
    (ha : Preserves m c) (hd : entangles c.gate) (hs : ShadowQPredicate m) :
    Box ShadowQPredicate g o :=
  box_of_replacement m c hm hq ha hd (intervene_shadowQ m c ha hs)

private theorem g_box {g o : Tri} (m : Model) (c : Intervention m.core)
    (hm : m ∈ B ⟨.pos, .seqAGBG, g, o, .neg, .gpt⟩)
    (hq : m.core.background = .quantum)
    (ha : Preserves m c) (hd : entangles c.gate) (hs : ShadowGPredicate m) :
    Box ShadowGPredicate g o :=
  box_of_replacement m c hm hq ha hd (intervene_shadowG m c ha hs)

private theorem cover (P : Model → Prop)
    (stable : ∀ m u s, P m → P (resetForce m u s))
    (pp : Box P .pos .pos) (pn : Box P .pos .neg)
    (np : Box P .neg .pos) (nn : Box P .neg .neg)
    (r : Row) (h : r.mechanism = .direct) :
    ∃ m, audited.Compatible r m ∧ P m := by
  have go {g o : Tri} (hb : Box P g o) (eg : TriLe g r.gie) (eo : TriLe o r.order) :
      ∃ m, audited.Compatible r m ∧ P m := by
    obtain ⟨m, hm, hs, hd, hp⟩ := hb
    let u : ℝ := if r.med = .neg then 100 else 1
    let s : SpectralSource :=
      if r.hybrid = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral
    exact ⟨resetForce m u s, (passes _ _).mpr
      ⟨transport_base hm r (Or.inl h.symm) eg eo, hs, fun _ => hd⟩, stable m u s hp⟩
  by_cases hg : r.gie = .pos
  · by_cases ho : r.order = .pos
    · exact go pp (Or.inl hg.symm) (Or.inl ho.symm)
    · exact go pn (Or.inl hg.symm) (tri_ne_pos_le ho)
  · by_cases ho : r.order = .pos
    · exact go np (tri_ne_pos_le hg) (Or.inl ho.symm)
    · exact go nn (tri_ne_pos_le hg) (tri_ne_pos_le ho)

theorem direct_join (r : Row) (h : r.mechanism = .direct) : audited.Supported r .join :=
  cover JoinPredicate resetForce_join
    (join_box OriginalTOPlusCore.model toPlus_neg_hybrid rfl bus_five (by decide)
      OriginalTOPlusCore.JoinReturn.actual_JoinPredicate)
    (join_box PositivePackage.Frame.model PositivePackage.Core.actual_compatible rfl
      bus_two (by decide) PositivePackage.Core.actual_JoinPredicate)
    (join_box NegPosJoin.model NegPosJoin.actual_compatible rfl bus_five (by decide)
      NegPosJoin.actual_join)
    (join_box OriginalFourthRowSet.joinModel (OriginalFourthRowSet.actual_join_compatible .gpt)
      rfl bus_two (by decide) OriginalFourthRowSet.actual_join) r h

theorem direct_shadowQ (r : Row) (h : r.mechanism = .direct) : audited.Supported r .shadowQ :=
  cover ShadowQPredicate resetForce_shadowQ
    (q_box SharedShadowQNative.model (prepend _ phase) sharedShadowQ_neg_hybrid rfl
      (preserves_fixed _ phase basis00 rfl rfl cz_fixes_basis00) phase_entangles
      SharedShadowQCertificate.actual_shadowQ)
    (q_box OriginalShadowQ.model (replaceBus _) OriginalShadowQ.actual_compatible rfl
      (fun p _ => bus_two p) phase_entangles OriginalShadowQ.actual_shadowQ)
    (q_box NegPosShadowQ.model (prepend _ phase) NegPosShadowQ.actual_compatible rfl
      (preserves_fixed _ phase basis00 rfl rfl cz_fixes_basis00) phase_entangles
      NegPosShadowQ.actual_shadowQ)
    (q_box NegNegQuantumShadowQ.model (replaceBus _) NegNegQuantumShadowQ.actual_compatible rfl
      (fun p _ => bus_two p) phase_entangles NegNegQuantumShadowQ.actual_shadowQ) r h

theorem direct_shadowG (r : Row) (h : r.mechanism = .direct) : audited.Supported r .shadowG :=
  cover ShadowGPredicate resetForce_shadowG
    ⟨BlockDiagShadowG.model (some phase), BlockDiagShadowG.compatible_cz,
      Classification.productInput_separable, ⟨phase, rfl, phase_entangles⟩,
      BlockDiagShadowG.actual_shadowG _⟩
    (g_box OriginalShadowGControl.model (replaceBus _) OriginalShadowGControl.actual_compatible rfl
      (fun p _ => bus_two p) phase_entangles OriginalShadowGControl.actual_shadowG)
    (g_box (BlockDiagShadowG.model none) (prepend _ flip) BlockDiagShadowG.compatible_none rfl
      (preserves_fixed _ flip Classification.productInput rfl rfl flip_fixes_plus) flip_entangles
      (BlockDiagShadowG.actual_shadowG _))
    (g_box OriginalFourthRowSet.shadowModel (replaceBus _)
      (OriginalFourthRowSet.actual_shadow_compatible .gpt) rfl
      (fun p _ => bus_two p) phase_entangles OriginalFourthRowSet.actual_shadowG) r h


end SixBirdsQGGR.Completion.Earned
