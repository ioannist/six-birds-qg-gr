import SixBirdsQGGR.Verdict.OriginalTOPlusCore
import SixBirdsQGGR.Verdict.OriginalCQPositiveRowSet
import SixBirdsQGGR.Verdict.OriginalFifthRowSet
import SixBirdsQGGR.Verdict.OriginalPositiveRowReturn
import SixBirdsQGGR.Verdict.OriginalCoverage
import SixBirdsQGGR.Verdict.SharedShadowQHeadline
import SixBirdsQGGR.Verdict.SharedShadowQGenerators

/-! Universal row/model transport laws and the missing `(GIE-, TO+)` and
direct-edge `(GIE+, TO+)` witnesses on the unchanged frozen ConcreteSemantics
universe. Together with the accepted target-family witnesses, this decides
1,170 of the 1,215 rows unconditionally and reduces all remaining 45 rows
(`seqAGBG`, `GIE+`, `TO+`) to the single open `.shadowG` membership at
`OriginalDisjointControl.row .gpt`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1200
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.DirectAndOrderWitnesses
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

/-! ### 1. Universal row refinement, comparator invariance, and direct foreclosure -/

def TriRefines (a b : Tri) : Prop := b = .unknown ∨ a = b
def MechRefines (a b : Mechanism) : Prop := b = .unresolved ∨ a = b

def RowRefines (r₁ r₂ : Row) : Prop :=
  TriRefines r₁.med r₂.med ∧
  MechRefines r₁.mechanism r₂.mechanism ∧
  TriRefines r₁.gie r₂.gie ∧
  TriRefines r₁.order r₂.order ∧
  TriRefines r₁.hybrid r₂.hybrid

theorem thresholdCompatible_of_refines {a b : Tri} {x t e : ℝ}
    (hr : TriRefines a b) (h : thresholdCompatible a x t e) :
    thresholdCompatible b x t e := by
  rcases hr with rfl | rfl
  · trivial
  · exact h

theorem temporalCompatible_of_refines {a b : Tri} {m : Model}
    (hr : TriRefines a b) (h : temporalCompatible a m) :
    temporalCompatible b m := by
  rcases hr with rfl | rfl
  · trivial
  · exact h

theorem mechanismCompatible_of_refines {a b : Mechanism} {T : FrozenCarrier.Theory}
    (hr : MechRefines a b) (h : FrozenCarrier.mechanismCompatible a T) :
    FrozenCarrier.mechanismCompatible b T := by
  rcases hr with rfl | rfl
  · trivial
  · exact h

theorem B_subset_of_refines {r₁ r₂ : Row} (hr : RowRefines r₁ r₂) {m : Model}
    (hm : m ∈ B r₁) : m ∈ B r₂ := by
  obtain ⟨hadmit, ⟨⟨hmech, hsep⟩, hnewton, hgen, htemp, hhyb⟩, hmed, hgie, hord, hcq⟩ := hm
  refine ⟨hadmit, ⟨⟨mechanismCompatible_of_refines hr.2.1 hmech, ?_⟩,
    hnewton, hgen, ?_, ?_⟩,
    thresholdCompatible_of_refines hr.1 hmed,
    thresholdCompatible_of_refines hr.2.2.1 hgie,
    temporalCompatible_of_refines hr.2.2.2.1 hord,
    thresholdCompatible_of_refines hr.2.2.2.2 hcq⟩
  · intro hseq
    rcases hr.2.1 with hunr | heq
    · rw [hseq] at hunr; cases hunr
    · exact hsep (heq.trans hseq)
  · intro hk
    rcases hr.2.2.2.1 with hunk | heq
    · exact (hk hunk).elim
    · exact htemp (by rwa [heq])
  · intro hk
    rcases hr.2.2.2.2 with hunk | heq
    · exact (hk hunk).elim
    · exact hhyb (by rwa [heq])

theorem row_comparator_B_eq {r₁ r₂ : Row}
    (hmed : r₁.med = r₂.med) (hmech : r₁.mechanism = r₂.mechanism)
    (hgie : r₁.gie = r₂.gie) (hord : r₁.order = r₂.order)
    (hhyb : r₁.hybrid = r₂.hybrid) : B r₁ = B r₂ := by
  ext m
  exact ⟨B_subset_of_refines ⟨Or.inr hmed, Or.inr hmech, Or.inr hgie, Or.inr hord, Or.inr hhyb⟩,
    B_subset_of_refines ⟨Or.inr hmed.symm, Or.inr hmech.symm, Or.inr hgie.symm,
      Or.inr hord.symm, Or.inr hhyb.symm⟩⟩

theorem not_foreclosure_of_refines {r₁ r₂ : Row} (hr : RowRefines r₁ r₂)
    (h : ¬ ForeclosurePredicate r₁) : ¬ ForeclosurePredicate r₂ := by
  intro hf₂
  apply h
  have hall : ∀ c, refinementFamily.Within c → ¬ LawfulCompatible r₁ c := fun c hc hlaw =>
    hf₂.2 c hc ⟨B_subset_of_refines hr hlaw.1, hlaw.2⟩
  exact ⟨fun ⟨c, hc, hlaw⟩ => hall c hc hlaw, hall⟩

/-- Every row asserting a direct matter edge forecloses the mediated refinement family. -/
theorem direct_foreclosure (r : Row) (hd : r.mechanism = .direct) : ForeclosurePredicate r := by
  have hall : ∀ c, refinementFamily.Within c → ¬ LawfulCompatible r c := by
    intro c hc hlaw
    have hnone : c.core.direct = none := hc.1.1
    have hsome : ∃ d, c.core.direct = some d := by
      have hs := hlaw.1.2.1.1.1
      simpa only [FrozenCarrier.mechanismCompatible, hd] using hs
    rcases hsome with ⟨d, hd'⟩
    rw [hnone] at hd'
    cases hd'
  exact ⟨fun ⟨c, hc, hlaw⟩ => hall c hc hlaw, hall⟩

/-! ### 2. General force calibration, noise attachment, and identity direct-edge transport -/

set_option smartUnfolding false in
theorem calibrated_compatible {r : Row} {m : Model}
    (hm : m ∈ B r) (hforce : forceSignal m = 1) :
    OriginalFifthRowSet.calibrated m ∈ B {r with med := .neg} := by
  have hthresh : forceSignal (OriginalFifthRowSet.calibrated m) + (1/1000 : ℝ) ≤ 1/40 := by
    rw [OriginalFifthRowSet.calibration_signal, hforce]
    norm_num
  obtain ⟨hadmit, ⟨hstruct, hnewton, hgen, htemp, hhyb⟩, _, hgie, hord, hcq⟩ := hm
  refine ⟨hadmit, ⟨hstruct, ?_, hgen, htemp, hhyb⟩, hthresh, hgie, hord, hcq⟩
  obtain ⟨hc, hmA, hmB, hsep, hunit, hpot⟩ := hnewton
  exact ⟨hc, hmA, hmB, hsep, mul_pos (by norm_num) hunit, hpot⟩

set_option smartUnfolding false in
theorem calibrated_join {m : Model} (h : JoinPredicate m) :
    JoinPredicate (OriginalFifthRowSet.calibrated m) := by
  obtain ⟨shared, assay, d, matching, refinement, schedule, program, probe, sources,
    preparationCost, readoutCost, paid, unit, debit, rq, rg, prep, cert⟩ := h
  cases assay with
  | mk entries =>
    exact ⟨shared, ⟨entries⟩, d, matching, refinement, schedule, program, probe, sources,
      preparationCost, readoutCost, paid, unit, debit, rq, rg, prep, cert⟩

set_option smartUnfolding false in
theorem calibrated_shadowQ {m : Model} (h : ShadowQPredicate m) :
    ShadowQPredicate (OriginalFifthRowSet.calibrated m) := h

set_option smartUnfolding false in
theorem calibrated_shadowG {m : Model} (h : ShadowGPredicate m) :
    ShadowGPredicate (OriginalFifthRowSet.calibrated m) := h

set_option smartUnfolding false in
theorem calibrated_within {m : Model} (h : refinementFamily.Within m) :
    refinementFamily.Within (OriginalFifthRowSet.calibrated m) := h

set_option smartUnfolding false in
theorem calibrated_baseLawful {m : Model} (h : ∃ d, BaseLawful m d) :
    ∃ d, BaseLawful (OriginalFifthRowSet.calibrated m) d := h

theorem attachNoise_compatible {r : Row} {m : Model}
    (hm : m ∈ B r) (hmass : m.force.massA = 1) (hsep : m.force.separation = 1) :
    OriginalCQPositiveRowSet.attachNoise m ∈ B {r with hybrid := .pos} := by
  obtain ⟨hadmit, ⟨hstruct, hnewton, hgen, htemp, _⟩, hmed, hgie, hord, _⟩ := hm
  refine ⟨hadmit, ⟨hstruct, hnewton, hgen, htemp, ?_⟩,
    hmed, hgie, hord, OriginalNoiseAlternative.Noise.actual_CQ_positive⟩
  intro _
  exact ⟨OriginalNoiseAlternative.Noise.actual_spectral_law, hmass.symm, hsep.symm, trivial⟩

theorem attachNoise_within {m : Model} (h : refinementFamily.Within m) :
    refinementFamily.Within (OriginalCQPositiveRowSet.attachNoise m) := h

def identityDirect : FrozenCarrier.DirectPrimitive :=
  ⟨1, by simp [IsEncoding]⟩

def mapQuery {T₁ T₂ : FrozenCarrier.Theory} (h : T₁.mediatorSize = T₂.mediatorSize) :
    Query T₁ → Query T₂
  | .native E => .native (by rw [← h]; exact E)
  | .order E => .order E

def addIdentityCore (T : FrozenCarrier.Theory) : FrozenCarrier.Theory :=
  {T with direct := some identityDirect}

def addIdentityPrep {T : FrozenCarrier.Theory} (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.Preparation (addIdentityCore T) :=
  ⟨p.matter, p.mediator, p.target, p.target_normalized⟩

def removeIdentityPrep {T : FrozenCarrier.Theory} (p : FrozenCarrier.Preparation (addIdentityCore T)) :
    FrozenCarrier.Preparation T :=
  ⟨p.matter, p.mediator, p.target, p.target_normalized⟩

def addIdentityQuery {T : FrozenCarrier.Theory} : Query T → Query (addIdentityCore T)
  | .native E => .native E
  | .order E => .order E

def addIdentityDirect (m : Model) : Model where
  core := addIdentityCore m.core
  point := addIdentityPrep m.point
  domain := ⟨m.domain.matter, m.domain.target, m.domain.mediator, m.domain.positiveOrder⟩
  referenceMediator := m.referenceMediator
  temporal := m.temporal
  temporalWord := m.temporalWord
  force := m.force
  spectral := m.spectral
  access := m.access
  pathSectorCount := m.pathSectorCount
  pathSector := m.pathSector
  generator := m.generator
  gravityCode := m.gravityCode
  duration := m.duration
  contextCount := m.contextCount
  contexts := m.contexts
  menu := m.menu.map addIdentityQuery
  capacity := 2 * m.capacity

private theorem encode_one (ρ : Density Classification.Path) :
    ρ.encode (1 : CMatrix Classification.Path Classification.Path) identityDirect.unitary = ρ := by
  apply Subtype.ext
  change (1 : CMatrix Classification.Path Classification.Path) * ρ.matrix * 1ᴴ = ρ.matrix
  simp

private theorem addIdentity_directInput (T : FrozenCarrier.Theory) (hnone : T.direct = none)
    (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.directInput (addIdentityCore T) (addIdentityPrep p) =
      FrozenCarrier.directInput T p := by
  unfold FrozenCarrier.directInput
  rw [hnone]
  change (p.matter.encode 1 identityDirect.unitary).tensor p.mediator = p.matter.tensor p.mediator
  rw [encode_one]

private theorem addIdentity_nativeOutput (T : FrozenCarrier.Theory) (hnone : T.direct = none)
    (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.nativeOutput (addIdentityCore T) (addIdentityPrep p) =
      FrozenCarrier.nativeOutput T p := by
  unfold FrozenCarrier.nativeOutput
  rw [addIdentity_directInput T hnone p]
  rfl

private theorem addIdentity_orderControl (T : FrozenCarrier.Theory)
    (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.orderControl (addIdentityCore T) (addIdentityPrep p) =
      FrozenCarrier.orderControl T p := by
  unfold FrozenCarrier.orderControl
  cases T.order <;> rfl

private theorem addIdentity_jointReadout (T : FrozenCarrier.Theory) (hnone : T.direct = none)
    (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.jointReadout (addIdentityCore T) (addIdentityPrep p) =
      FrozenCarrier.jointReadout T p := by
  unfold FrozenCarrier.jointReadout FrozenCarrier.orderProcess
  rw [addIdentity_nativeOutput T hnone p, addIdentity_orderControl T p]

private theorem addIdentity_allowed_iff (m : Model) (p : FrozenCarrier.Preparation m.core) :
    allowed (addIdentityDirect m) (addIdentityPrep p) ↔ allowed m p := by
  unfold allowed allowedMediator
  have hord : FrozenCarrier.orderControl (addIdentityCore m.core)
      {(addIdentityDirect m).point with mediator := p.mediator} =
      FrozenCarrier.orderControl m.core {m.point with mediator := p.mediator} :=
    addIdentity_orderControl m.core {m.point with mediator := p.mediator}
  rw [hord]
  rfl

private def addIdentityPrepEquiv (m : Model) :
    Preparation (addIdentityDirect m) ≃ Preparation m where
  toFun p := ⟨removeIdentityPrep p.val, (addIdentity_allowed_iff m (removeIdentityPrep p.val)).mp p.property⟩
  invFun p := ⟨addIdentityPrep p.val, (addIdentity_allowed_iff m p.val).mpr p.property⟩
  left_inv p := by rcases p with ⟨⟨_, _, _, _⟩, _⟩; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _, _⟩, _⟩; rfl

private def addIdentityStateEquiv (m : Model) (hnone : m.core.direct = none) :
    State (addIdentityDirect m) ≃ State m where
  toFun j := ⟨j.val, by
    obtain ⟨p, hp⟩ := j.property
    refine ⟨addIdentityPrepEquiv m p, ?_⟩
    exact (addIdentity_jointReadout m.core hnone (removeIdentityPrep p.val)).symm.trans hp⟩
  invFun j := ⟨j.val, by
    obtain ⟨p, hp⟩ := j.property
    refine ⟨(addIdentityPrepEquiv m).symm p, ?_⟩
    exact (addIdentity_jointReadout m.core hnone p.val).trans hp⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private theorem addIdentity_state_val (m : Model) (hnone : m.core.direct = none)
    (j : State (addIdentityDirect m)) : (addIdentityStateEquiv m hnone j).val = j.val := rfl

private theorem addIdentity_quantum (m : Model) (hnone : m.core.direct = none)
    (j : State (addIdentityDirect m)) :
    quantum (addIdentityDirect m) j = quantum m (addIdentityStateEquiv m hnone j) := rfl

private theorem addIdentity_geometry (m : Model) (hnone : m.core.direct = none)
    (j : State (addIdentityDirect m)) :
    geometry (addIdentityDirect m) j = geometry m (addIdentityStateEquiv m hnone j) := by
  unfold geometry geometryObject
  cases m.core.background <;> rfl

private theorem addIdentity_dephase (m : Model) (X : Object m) :
    dephaseObject (addIdentityDirect m) X = dephaseObject m X := by
  unfold dephaseObject nativeOrderPinch mediatorOrderLabel
  cases m.core.order <;> rfl

private theorem addIdentity_future (m : Model) (hnone : m.core.direct = none)
    (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount))
    (j : State (addIdentityDirect m)) :
    (futureQuantum (addIdentityDirect m) u v j, futureGeometry (addIdentityDirect m) u v j) =
      (futureQuantum m u v (addIdentityStateEquiv m hnone j),
        futureGeometry m u v (addIdentityStateEquiv m hnone j)) := by
  refine Prod.ext rfl ?_
  unfold futureGeometry
  cases m.core.background <;> rfl

private theorem addIdentity_menu_len (m : Model) :
    (addIdentityDirect m).menu.length = m.menu.length := List.length_map _

private def addIdentityMenuIdx (m : Model) (i : Fin m.menu.length) :
    Fin (addIdentityDirect m).menu.length :=
  ⟨i.val, by rw [addIdentity_menu_len]; exact i.isLt⟩

private theorem addIdentity_menu_get (m : Model) (i : Fin m.menu.length) :
    (addIdentityDirect m).menu.get (addIdentityMenuIdx m i) = addIdentityQuery (m.menu.get i) := by
  simp only [addIdentityDirect, List.get_eq_getElem, List.getElem_map]
  rfl

private theorem addIdentity_query_val (m : Model) (hnone : m.core.direct = none)
    (q : Query m.core) (j : State (addIdentityDirect m)) :
    queryValue (addIdentityDirect m) (addIdentityQuery q) j =
      queryValue m q (addIdentityStateEquiv m hnone j) := by
  cases q <;> rfl

private theorem addIdentity_query_cost_le (m : Model) (q : Query m.core) :
    queryCost (addIdentityDirect m) (addIdentityQuery q) ≤ 2 * queryCost m q := by
  cases q <;> simp [addIdentityQuery, queryCost, addIdentityDirect, addIdentityCore] <;> omega

private theorem addIdentity_formedA (m : Model) (hnone : m.core.direct = none)
    (j : State (addIdentityDirect m)) :
    j ∈ formedA (addIdentityDirect m) ↔ addIdentityStateEquiv m hnone j ∈ formedA m := by
  constructor
  · rintro ⟨p, hm, hp⟩
    refine ⟨addIdentityPrepEquiv m p, hm, Subtype.ext ?_⟩
    exact (addIdentity_jointReadout m.core hnone (removeIdentityPrep p.val)).symm.trans
      (congrArg Subtype.val hp)
  · rintro ⟨p, hm, hp⟩
    refine ⟨(addIdentityPrepEquiv m).symm p, hm, Subtype.ext ?_⟩
    exact (addIdentity_jointReadout m.core hnone p.val).trans (congrArg Subtype.val hp)

private theorem addIdentity_formedB (m : Model) (hnone : m.core.direct = none)
    (j : State (addIdentityDirect m)) :
    j ∈ formedB (addIdentityDirect m) ↔ addIdentityStateEquiv m hnone j ∈ formedB m := by
  constructor
  · rintro ⟨p, hm, ht, hd, hp⟩
    refine ⟨addIdentityPrepEquiv m p, hm, ht, hd, Subtype.ext ?_⟩
    exact (addIdentity_jointReadout m.core hnone (removeIdentityPrep p.val)).symm.trans
      (congrArg Subtype.val hp)
  · rintro ⟨p, hm, ht, hd, hp⟩
    refine ⟨(addIdentityPrepEquiv m).symm p, hm, ht, hd, Subtype.ext ?_⟩
    exact (addIdentity_jointReadout m.core hnone p.val).trans (congrArg Subtype.val hp)

theorem addIdentityDirect_compatible {r : Row} {m : Model}
    (hm : m ∈ B r) (hnone : m.core.direct = none)
    (hbg : m.core.background = .quantum ∨ m.core.background = .qft) :
    addIdentityDirect m ∈ B {r with mechanism := .direct} := by
  obtain ⟨⟨_, hallow, hop, hmenu⟩, ⟨_, hnewton, hgen, htemp, hhyb⟩, hmed, hgie, hord, hcq⟩ := hm
  refine ⟨⟨?_, (addIdentity_allowed_iff m m.point).mpr hallow, hop, ?_⟩,
    ⟨⟨⟨identityDirect, rfl⟩, fun h => by cases h⟩, hnewton, hgen, ?_, hhyb⟩,
    hmed, ?_, ?_, hcq⟩
  · rcases hbg with hq | hq <;> simp [FrozenCarrier.retainedModelClass, addIdentityDirect,
      addIdentityCore, hq]
  · intro q hq
    obtain ⟨oldq, ho, rfl⟩ := List.mem_map.mp hq
    have hl := hmenu oldq ho
    cases oldq <;> exact hl
  · intro hk
    obtain ⟨hzych, hatt, hsep⟩ := htemp hk
    refine ⟨hzych, ?_, hsep⟩
    unfold TemporalAttachmentLaw at hatt ⊢
    cases ho : m.core.order with
    | disjoint _ => trivial
    | shared rest e =>
      simp only [ho] at hatt
      obtain ⟨rest', e', heq, hcirc⟩ := hatt
      exact ⟨rest', e', by simpa [addIdentityDirect, addIdentityCore] using heq, hcirc⟩
  · change thresholdCompatible r.gie
      (negativity (Classification.partialTranspose
        (FrozenCarrier.nativeOutput (addIdentityCore m.core) (addIdentityPrep m.point)).marginalRight.matrix))
      (1/100) (1/1000)
    rw [addIdentity_nativeOutput m.core hnone m.point]
    exact hgie
  · have htd : temporalDensity (addIdentityDirect m) (addIdentityDirect m).point =
        temporalDensity m m.point := by
      unfold temporalDensity
      rw [addIdentity_orderControl m.core m.point]
      rfl
    have hts (z : Qubit) : temporalSelected (addIdentityDirect m) (addIdentityDirect m).point z =
        temporalSelected m m.point z := by
      unfold temporalSelected; rw [htd]
    have hbm (z : Qubit) : bellMass (addIdentityDirect m) (addIdentityDirect m).point z =
        bellMass m m.point z := congrArg TemporalTest.mass (hts z)
    have hbs (z : Qubit) : bellScore (addIdentityDirect m) (addIdentityDirect m).point z =
        bellScore m m.point z := congrArg TemporalTest.conditionalCHSH (hts z)
    cases ho : r.order with
    | unknown => trivial
    | pos =>
      rw [ho] at hord
      obtain ⟨z, hz1, hz2⟩ := hord
      exact ⟨z, by rwa [hbm], by rwa [hbs]⟩
    | neg =>
      rw [ho] at hord
      obtain ⟨⟨z, hz⟩, hall⟩ := hord
      exact ⟨⟨z, by rwa [hbm]⟩, fun z' hz' => by rw [hbs]; exact hall z' (by rwa [← hbm])⟩

private def pullRange {J₁ J₂ A : Type*} (e : J₁ ≃ J₂) (f₁ : J₁ → A) (f₂ : J₂ → A)
    (heq : ∀ j, f₁ j = f₂ (e j)) (a : Set.range f₁) : Set.range f₂ :=
  ⟨a.val, by
    obtain ⟨j, hj⟩ := a.property
    exact ⟨e j, (heq j).symm.trans hj⟩⟩

private def pullPackage (m : Model) (hnone : m.core.direct = none)
    (d : Package m) (hm : Matching m d) : Package (addIdentityDirect m) :=
  let n := addIdentityDirect m
  let e := addIdentityStateEquiv m hnone
  have hqA : d.qA = quantum m := by simp only [PackageData.qA, hm.1, hm.2.2.1, Function.comp_id]
  have hqB : d.qB = geometry m := by simp only [PackageData.qB, hm.2.1, hm.2.2.2.1, Function.comp_id]
  let liftQ : Set.range (quantum n) → State n := fun a =>
    e.symm (d.liftA (pullRange e (quantum n) d.qA (fun j => by rw [hqA]; rfl) a))
  let liftG : Set.range (geometry n) → State n := fun a =>
    e.symm (d.liftB (pullRange e (geometry n) d.qB (fun j => by rw [hqB]; exact addIdentity_geometry m hnone j) a))
  let liftR : Set.range (represented n) → State n := fun r =>
    e.symm (d.liftR (pullRange e (represented n) d.L (fun j => by rw [hm.2.2.2.2.1]; rfl) r))
  { laws := {
      qU := represented n
      interpretA := id
      observeA := quantum n
      interpretB := id
      observeB := geometry n
      πA := quantumObject n
      πB := geometryObject n
      routeUA := dephaseObject n
      routeUB := dephaseObject n
      routeA := id
      routeB := id
      claimA := Sum.inl
      claimB := Sum.inr
      statusA := quantumAnswer
      statusB := geometryAnswer n
      statusU := claimAnswer n
      translateA := fun f => f ∘ quantum n
      translateB := fun f => f ∘ geometry n
      parentFormed := (∀ j ∈ formedA n, liftQ ⟨quantum n j, j, rfl⟩ = j) ∧
        (∀ j ∈ formedB n, liftG ⟨geometry n j, j, rfl⟩ = j)
      rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim n) ∧
        Function.Injective (Sum.inr : GeometryQuestion n → Claim n) ∧
        (∀ a b, (Sum.inl a : Claim n) ≠ Sum.inr b)
      residualPasses := fun _ : Unit => ∀ j,
        quantumObject n (dephaseObject n j.val) = quantum n j ∧
        geometryObject n (dephaseObject n j.val) = geometry n j }
    liftA := liftQ
    liftB := liftG
    liftR := liftR
    formedA := formedA n
    formedB := formedB n
    formedR := Set.univ
    action := fun u j => e.symm (d.action u (e j))
    routeWordA := [()]
    routeWordB := [()]
    regimeDescription := d.regimeDescription
    auditEntries := d.auditEntries }

private theorem pullPackage_action (m : Model) (hnone : m.core.direct = none)
    (d : Package m) (hm : Matching m d) (j : State (addIdentityDirect m)) :
    represented (addIdentityDirect m) ((pullPackage m hnone d hm).action () j) =
      dephaseObject (addIdentityDirect m) (represented (addIdentityDirect m) j) := by
  have hact := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (addIdentityStateEquiv m hnone j)
  rw [hm.2.2.2.2.1] at hact
  change (addIdentityStateEquiv m hnone ((addIdentityStateEquiv m hnone).symm
    (d.action () (addIdentityStateEquiv m hnone j)))).val = _
  rw [Equiv.apply_symm_apply, addIdentity_dephase]
  exact hact

private theorem pullPackage_matching (m : Model) (hnone : m.core.direct = none)
    (d : Package m) (hm : Matching m d) :
    Matching (addIdentityDirect m) (pullPackage m hnone d hm) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,pullPackage_action m hnone d hm⟩

private theorem pullPackage_sections (m : Model) (hnone : m.core.direct = none)
    (d : Package m) (hm : Matching m d) (hs : d.Sections) :
    (pullPackage m hnone d hm).Sections := by
  have hqA : d.qA = quantum m := by simp only [PackageData.qA, hm.1, hm.2.2.1, Function.comp_id]
  have hqB : d.qB = geometry m := by simp only [PackageData.qB, hm.2.1, hm.2.2.2.1, Function.comp_id]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have h1 := hs.1 (pullRange (addIdentityStateEquiv m hnone) (quantum (addIdentityDirect m)) d.qA
      (fun j => by rw [hqA]; rfl) a)
    rw [hqA] at h1
    change quantum (addIdentityDirect m) ((addIdentityStateEquiv m hnone).symm _) = a.val
    rw [addIdentity_quantum, Equiv.apply_symm_apply]
    exact h1
  · intro a
    have h1 := hs.2.1 (pullRange (addIdentityStateEquiv m hnone) (geometry (addIdentityDirect m)) d.qB
      (fun j => by rw [hqB]; exact addIdentity_geometry m hnone j) a)
    rw [hqB] at h1
    change geometry (addIdentityDirect m) ((addIdentityStateEquiv m hnone).symm _) = a.val
    rw [addIdentity_geometry, Equiv.apply_symm_apply]
    exact h1
  · intro r
    have h1 := hs.2.2 (pullRange (addIdentityStateEquiv m hnone) (represented (addIdentityDirect m)) d.L
      (fun j => by rw [hm.2.2.2.2.1]; rfl) r)
    rw [hm.2.2.2.2.1] at h1
    change ((addIdentityStateEquiv m hnone).symm _).val = r.val
    exact h1

private theorem pullPackage_formed (m : Model) (hnone : m.core.direct = none)
    (d : Package m) (hm : Matching m d) (hf : d.Formed) :
    (pullPackage m hnone d hm).Formed := by
  have hqA : d.qA = quantum m := by simp only [PackageData.qA, hm.1, hm.2.2.1, Function.comp_id]
  have hqB : d.qB = geometry m := by simp only [PackageData.qB, hm.2.1, hm.2.2.2.1, Function.comp_id]
  have hfA : d.formedA = formedA m := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfB : d.formedB = formedB m := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfR : d.formedR = Set.univ := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have hmem : addIdentityStateEquiv m hnone j ∈ d.formedA := by
      rw [hfA]; exact (addIdentity_formedA m hnone j).mp hj
    apply (addIdentityStateEquiv m hnone).injective
    change addIdentityStateEquiv m hnone ((addIdentityStateEquiv m hnone).symm _) = _
    rw [Equiv.apply_symm_apply]
    have heq : pullRange (addIdentityStateEquiv m hnone) (quantum (addIdentityDirect m)) d.qA
        (fun k => by rw [hqA]; rfl) ⟨quantum (addIdentityDirect m) j, j, rfl⟩ =
        ⟨d.qA (addIdentityStateEquiv m hnone j), addIdentityStateEquiv m hnone j, rfl⟩ :=
      Subtype.ext (by rw [hqA]; rfl)
    rw [heq]
    exact hf.1 _ hmem
  · intro j hj
    have hmem : addIdentityStateEquiv m hnone j ∈ d.formedB := by
      rw [hfB]; exact (addIdentity_formedB m hnone j).mp hj
    apply (addIdentityStateEquiv m hnone).injective
    change addIdentityStateEquiv m hnone ((addIdentityStateEquiv m hnone).symm _) = _
    rw [Equiv.apply_symm_apply]
    have heq : pullRange (addIdentityStateEquiv m hnone) (geometry (addIdentityDirect m)) d.qB
        (fun k => by rw [hqB]; exact addIdentity_geometry m hnone k) ⟨geometry (addIdentityDirect m) j, j, rfl⟩ =
        ⟨d.qB (addIdentityStateEquiv m hnone j), addIdentityStateEquiv m hnone j, rfl⟩ :=
      Subtype.ext (by rw [hqB]; exact addIdentity_geometry m hnone j)
    rw [heq]
    exact hf.2.1 _ hmem
  · intro j _
    have hmem : addIdentityStateEquiv m hnone j ∈ d.formedR := by rw [hfR]; trivial
    apply (addIdentityStateEquiv m hnone).injective
    change addIdentityStateEquiv m hnone ((addIdentityStateEquiv m hnone).symm _) = _
    rw [Equiv.apply_symm_apply]
    have heq : pullRange (addIdentityStateEquiv m hnone) (represented (addIdentityDirect m)) d.L
        (fun k => by rw [hm.2.2.2.2.1]; rfl) ⟨represented (addIdentityDirect m) j, j, rfl⟩ =
        ⟨d.L (addIdentityStateEquiv m hnone j), addIdentityStateEquiv m hnone j, rfl⟩ :=
      Subtype.ext (by rw [hm.2.2.2.2.1]; rfl)
    rw [heq]
    exact hf.2.2 _ hmem

private theorem pullPackage_lawful (m : Model) (hnone : m.core.direct = none)
    (d : Package m) (hd : BaseLawful m d) :
    BaseLawful (addIdentityDirect m) (pullPackage m hnone d hd.1) := by
  have hform := pullPackage_formed m hnone d hd.1 hd.2.2.1
  have hact := pullPackage_action m hnone d hd.1
  refine ⟨pullPackage_matching m hnone d hd.1,
    pullPackage_sections m hnone d hd.1 hd.2.1, hform,
    ⟨⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨⟨hform.1, hform.2.1⟩,
        ⟨quantumObject_dephaseObject _, geometryObject_dephaseObject _⟩,
        ⟨fun _ => rfl, fun _ => rfl⟩,
        ⟨Sum.inl_injective, Sum.inr_injective, by intro a b h; cases h⟩,
        fun _ j => comparison_parent_return _ j⟩⟩,
    ⟨fun j => (hact j).symm, fun j => (hact j).symm⟩, hd.2.2.2.2.2.1, ?_⟩
  intro j
  rw [hform.2.2 j trivial]
  exact ⟨rfl, rfl⟩

private theorem addIdentity_recog (m : Model) (hnone : m.core.direct = none) :
    (RecognizesQuantum m → RecognizesQuantum (addIdentityDirect m)) ∧
    (RecognizesGeometry m → RecognizesGeometry (addIdentityDirect m)) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun t => f (fun i => t (addIdentityMenuIdx m i)), fun j => ?_⟩
    have htab : (fun i => queryValue (addIdentityDirect m)
        ((addIdentityDirect m).menu.get (addIdentityMenuIdx m i)) j) =
        (fun i => queryValue m (m.menu.get i) (addIdentityStateEquiv m hnone j)) := by
      funext i
      rw [addIdentity_menu_get, addIdentity_query_val]
    rw [htab, addIdentity_quantum]
    exact hf (addIdentityStateEquiv m hnone j)
  · rintro ⟨f, hf⟩
    refine ⟨fun t => f (fun i => t (addIdentityMenuIdx m i)), fun j => ?_⟩
    have htab : (fun i => queryValue (addIdentityDirect m)
        ((addIdentityDirect m).menu.get (addIdentityMenuIdx m i)) j) =
        (fun i => queryValue m (m.menu.get i) (addIdentityStateEquiv m hnone j)) := by
      funext i
      rw [addIdentity_menu_get, addIdentity_query_val]
    rw [htab, addIdentity_geometry]
    exact hf (addIdentityStateEquiv m hnone j)

private theorem addIdentity_prepReturn (m : Model) (hnone : m.core.direct = none) :
    PreparationReturn (addIdentityDirect m) := by
  intro j
  obtain ⟨p, hp⟩ := j.property
  exact ⟨p, Subtype.ext hp⟩

theorem addIdentityDirect_shadowQ {m : Model} (hnone : m.core.direct = none)
    (h : ShadowQPredicate m) : ShadowQPredicate (addIdentityDirect m) := by
  obtain ⟨⟨fac, hfac⟩, ⟨d, hd⟩, hdyn, rq, rg, _⟩ := h
  let e := addIdentityStateEquiv m hnone
  refine ⟨⟨fun q => fac (pullRange e (quantum (addIdentityDirect m)) (quantum m) (fun _ => rfl) q),
      fun j => by rw [addIdentity_geometry]; exact hfac (e j)⟩,
    ⟨pullPackage m hnone d hd.1, pullPackage_lawful m hnone d hd⟩, ?_,
    (addIdentity_recog m hnone).1 rq, (addIdentity_recog m hnone).2 rg,
    addIdentity_prepReturn m hnone⟩
  intro u v
  obtain ⟨f, hf⟩ := hdyn u v
  refine ⟨fun q => f (pullRange e (quantum (addIdentityDirect m)) (quantum m) (fun _ => rfl) q),
    fun j => ?_⟩
  rw [addIdentity_future m hnone u v j]
  exact hf (e j)

theorem addIdentityDirect_shadowG {m : Model} (hnone : m.core.direct = none)
    (h : ShadowGPredicate m) : ShadowGPredicate (addIdentityDirect m) := by
  obtain ⟨⟨fac, hfac⟩, ⟨d, hd⟩, hdyn, rq, rg, _⟩ := h
  let e := addIdentityStateEquiv m hnone
  refine ⟨⟨fun g => fac (pullRange e (geometry (addIdentityDirect m)) (geometry m)
        (addIdentity_geometry m hnone) g),
      fun j => by rw [addIdentity_quantum]; exact hfac (e j)⟩,
    ⟨pullPackage m hnone d hd.1, pullPackage_lawful m hnone d hd⟩, ?_,
    (addIdentity_recog m hnone).1 rq, (addIdentity_recog m hnone).2 rg,
    addIdentity_prepReturn m hnone⟩
  intro u v
  obtain ⟨f, hf⟩ := hdyn u v
  refine ⟨fun g => f (pullRange e (geometry (addIdentityDirect m)) (geometry m)
      (addIdentity_geometry m hnone) g), fun j => ?_⟩
  rw [addIdentity_future m hnone u v j]
  exact hf (e j)

theorem addIdentityDirect_join {m : Model} (hnone : m.core.direct = none)
    (h : JoinPredicate m) : JoinPredicate (addIdentityDirect m) := by
  obtain ⟨⟨rest, eqv, hord, hcirc⟩, a, sd, hmatch, href, hsched, hprog, hprobe, hsrc,
    hprepC, hreadC, hpaid, hunit, ⟨hdeb, _⟩, rq, rg, _, hcert⟩ := h
  let n := addIdentityDirect m
  let e := addIdentityStateEquiv m hnone
  let a' : Assay n := ⟨a.entries.map (fun p => (addIdentityMenuIdx m p.1, p.2))⟩
  have hcost_le : assayCost n a' ≤ 2 * assayCost m a := by
    unfold assayCost
    have hsum : (a'.entries.map (fun p => queryCost n (n.menu.get p.1))).sum ≤
        2 * (a.entries.map (fun p => queryCost m (m.menu.get p.1))).sum := by
      simp only [a', List.map_map, Function.comp_def, addIdentity_menu_get]
      induction a.entries with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := addIdentity_query_cost_le m (m.menu.get hd.1)
        omega
    omega
  have hcap_le : assayCost n a' ≤ n.capacity := by
    have hold : assayCost m a ≤ m.capacity := by
      have hcard := Fintype.card_le_of_embedding hdeb
      simpa using hcard
    change assayCost n a' ≤ 2 * m.capacity
    omega
  have hassay_eq (j : State n) : assayValue n a' j = assayValue m a (e j) := by
    unfold assayValue
    simp only [a', List.map_map, Function.comp_def, addIdentity_menu_get]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [addIdentity_query_val]
  let pkg' := pullPackage m hnone sd.package hmatch
  have hqA : sd.package.qA = quantum m := by
    simp only [PackageData.qA, hmatch.1, hmatch.2.2.1, Function.comp_id]
  have hqB : sd.package.qB = geometry m := by
    simp only [PackageData.qB, hmatch.2.1, hmatch.2.2.2.1, Function.comp_id]
  let sd' : StrictData n := {
    package := pkg'
    namedRefinement := comparison n
    schedule := schedule n
    program := fun _ => []
    probe := assayValue n a'
    sources := sourcePlan n
    preparationCost := 1
    readoutCost := assayCost n a' - 1
    paid := fun _ => assayCost n a'
    allowance := fun _ => n.capacity
    costUnit := "adopted apparatus invocations"
    budgetCheck := fun _ => by simp only [assayCost]; omega }
  refine ⟨⟨rest, eqv, hord, hcirc⟩, a', sd', pullPackage_matching m hnone sd.package hmatch,
    rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, rfl,
    ⟨Fin.castLEEmb hcap_le, trivial⟩,
    (addIdentity_recog m hnone).1 rq, (addIdentity_recog m hnone).2 rg,
    addIdentity_prepReturn m hnone, ?_⟩
  have hsec := pullPackage_sections m hnone sd.package hmatch hcert.1.1
  have hform := pullPackage_formed m hnone sd.package hmatch hcert.1.2.1
  have hact := pullPackage_action m hnone sd.package hmatch
  have hexact : pkg'.laws.Exact :=
    ⟨⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨⟨hform.1, hform.2.1⟩,
        ⟨quantumObject_dephaseObject n, geometryObject_dephaseObject n⟩,
        ⟨fun _ => rfl, fun _ => rfl⟩,
        ⟨Sum.inl_injective, Sum.inr_injective, by intro x y h; cases h⟩,
        fun _ j => comparison_parent_return n j⟩⟩
  have hsib : Siblings pkg'.qA pkg'.qB := by
    have hold := hcert.1.2.2.2.2.1
    rw [hqA, hqB, siblings_iff_opposite_splits] at hold
    obtain ⟨⟨j, k, hq, hg⟩, ⟨l, r', hg', hq'⟩⟩ := hold
    rw [siblings_iff_opposite_splits]
    refine ⟨⟨e.symm j, e.symm k, ?_, ?_⟩, ⟨e.symm l, e.symm r', ?_, ?_⟩⟩
    · change quantum n (e.symm j) = quantum n (e.symm k)
      rw [addIdentity_quantum, addIdentity_quantum, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hq
    · intro h
      apply hg
      change geometry n (e.symm j) = geometry n (e.symm k) at h
      rw [addIdentity_geometry, addIdentity_geometry, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h
    · change geometry n (e.symm l) = geometry n (e.symm r')
      rw [addIdentity_geometry, addIdentity_geometry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hg'
    · intro h
      apply hq'
      change quantum n (e.symm l) = quantum n (e.symm r') at h
      rw [addIdentity_quantum, addIdentity_quantum, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h
  have hpkgJoin : pkg'.PackageJoin :=
    ⟨hsec, hform, hexact, ⟨fun j => (hact j).symm, fun j => (hact j).symm⟩, hsib,
      ⟨hsec.1, hsec.2.1⟩, ⟨hform.1, hform.2.1⟩, hcert.1.2.2.2.2.2.2.2.1,
      pkg'.laws.commonRefinement_of_squares hexact.1⟩
  have hstrict : StrictObservable pkg'.qA pkg'.qB (assayValue n a') := by
    have hold := hcert.2.1.2.1
    rw [strict_iff_pair_split, hqA, hqB, hprobe] at hold
    obtain ⟨j, k, hp, hd⟩ := hold
    rw [strict_iff_pair_split]
    refine ⟨e.symm j, e.symm k, ?_, ?_⟩
    · change (quantum n (e.symm j), geometry n (e.symm j)) =
        (quantum n (e.symm k), geometry n (e.symm k))
      rw [addIdentity_quantum, addIdentity_quantum, addIdentity_geometry, addIdentity_geometry,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hp
    · rw [hassay_eq, hassay_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hd
  have hsrcInd : (sourcePlan n).Independent pkg'.qA pkg'.qB := by
    have hold := hcert.2.2.1
    rw [hsrc, hqA, hqB] at hold
    refine ⟨?_, ?_, ?_⟩
    · intro j
      obtain ⟨⟨qa, gb, u⟩, hprep⟩ := hold.1 (e j)
      let gb' : GeometrySeed n := ⟨gb.val, by
        have h' := (addIdentity_allowed_iff m {m.point with mediator := gb.val}).mpr
          ⟨by simp [selected], by simp [selected], gb.property⟩
        exact h'.2.2⟩
      refine ⟨(qa, gb', u), ?_⟩
      apply e.injective
      change e (actualState n (seedPreparation n qa gb')) = e j
      rw [← hprep]
      apply Subtype.ext
      exact addIdentity_jointReadout m.core hnone (seedPreparation m qa gb).val
    · intro qa gb u
      change quantum n (actualState n (seedPreparation n qa gb)) = (sourcePlan n).readA qa
      let gb0 : GeometrySeed m := ⟨gb.val, by
        have h' := (addIdentity_allowed_iff m {m.point with mediator := gb.val}).mp
          ⟨by simp [selected], by simp [selected], gb.property⟩
        exact h'.2.2⟩
      have hread : (sourcePlan n).readA qa = (sourcePlan m).readA qa := by
        unfold sourcePlan FrozenCarrier.quantumParent FrozenCarrier.orderProcess
        simp only []
        rw [addIdentity_nativeOutput m.core hnone ⟨qa.1.val, m.referenceMediator, qa.2.val.val, qa.2.val.property⟩,
          addIdentity_orderControl m.core ⟨qa.1.val, m.referenceMediator, qa.2.val.val, qa.2.val.property⟩]
      rw [hread, ← hold.2.1 qa gb0 u]
      apply Prod.ext
      · change partialTraceRight (FrozenCarrier.nativeOutput (addIdentityCore m.core) _).matrix = _
        rw [addIdentity_nativeOutput m.core hnone (seedPreparation m qa gb0).val]
      · apply Prod.ext
        · change conditionalComb (FrozenCarrier.orderProcess (addIdentityCore m.core) _) = _
          unfold FrozenCarrier.orderProcess
          rw [addIdentity_orderControl m.core (seedPreparation m qa gb0).val]
        · rfl
    · intro qa gb u
      change geometry n (actualState n (seedPreparation n qa gb)) = (sourcePlan n).readB gb
      let gb0 : GeometrySeed m := ⟨gb.val, by
        have h' := (addIdentity_allowed_iff m {m.point with mediator := gb.val}).mp
          ⟨by simp [selected], by simp [selected], gb.property⟩
        exact h'.2.2⟩
      have hread : (sourcePlan n).readB gb = (sourcePlan m).readB gb0 := by
        unfold sourcePlan FrozenCarrier.geometryParent FrozenCarrier.gravityParent
          FrozenCarrier.mediatorOutput FrozenCarrier.orderProcess
        simp only []
        have hnat := addIdentity_nativeOutput m.core hnone
          {FrozenCarrier.referencePreparation m.core with mediator := gb0.val}
        have hord := addIdentity_orderControl m.core
          {FrozenCarrier.referencePreparation m.core with mediator := gb0.val}
        apply Prod.ext
        · cases m.core.background <;> simp only [addIdentityDirect, addIdentityCore]
          all_goals first | rfl | (congr 1; funext i; rw [hnat])
        · apply Prod.ext
          · rw [hord]
          · rfl
      rw [hread, ← hold.2.2 qa gb0 u]
      rw [addIdentity_geometry]
      have hst : e (actualState n (seedPreparation n qa gb)) =
          actualState m (seedPreparation m qa gb0) := by
        apply Subtype.ext
        exact addIdentity_jointReadout m.core hnone (seedPreparation m qa gb0).val
      rw [hst]
  refine ⟨hpkgJoin, ⟨?_, hstrict, ?_, ?_⟩, hsrcInd, ?_⟩
  · exact ⟨pair (quantumObject n) (geometryObject n),
      fun j => Prod.ext (comparison_parent_return n j).1 (comparison_parent_return n j).2⟩
  · intro _
    exact hcap_le
  · simp [sd']
  · exact ⟨fun _ => rfl, hcert.2.2.2.2.1, hcert.2.2.2.2.2⟩

/-! ### 3. Upgrade `OriginalTOPlusCore` and `SharedShadowQNative` to `hybrid = .neg`,
and construct the repointed `(GIE-, TO+)` `.join` witness -/

private theorem null_spectral_obs :
    thresholdCompatible .neg
      (predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency)
      HybridSpectralTest.psdThreshold
      (HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold) := by
  change predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency +
    HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold ≤
    HybridSpectralTest.psdThreshold
  rw [OriginalNullWitness.spectral_signal_zero]
  change (0 : ℝ) + (1/100 : ℝ) * (1 / (10 : ℝ)^23)^2 ≤ (1 / (10 : ℝ)^23)^2
  norm_num

theorem toPlusCore_hybrid_neg_compatible :
    OriginalTOPlusCore.model ∈ B ⟨.pos, .seqAGBG, .pos, .pos, .neg, .gpt⟩ := by
  obtain ⟨hadmit, ⟨hstruct, hnewton, hgen, htemp, _⟩, hmed, hgie, hord, _⟩ :=
    OriginalTOPlusCore.actual_compatible
  exact ⟨hadmit, ⟨hstruct, hnewton, hgen, htemp,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩,
    hmed, hgie, hord, null_spectral_obs⟩

theorem sharedShadowQ_hybrid_neg_compatible :
    SharedShadowQNative.model ∈ B ⟨.pos, .seqAGBG, .pos, .pos, .neg, .gpt⟩ := by
  obtain ⟨hadmit, ⟨hstruct, hnewton, hgen, htemp, _⟩, hmed, hgie, hord, _⟩ :=
    SharedShadowQHeadline.actual_compatible .gpt
  exact ⟨hadmit, ⟨hstruct, hnewton, hgen, htemp,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩,
    hmed, hgie, hord, null_spectral_obs⟩

namespace TOPlusGieNeg

private def rho : Density Classification.Path := Density.basis ((0, 0) : Classification.Path)

def point : FrozenCarrier.Preparation OriginalTOPlusCore.core :=
  {OriginalTOPlusCore.model.point with matter := rho}

def model : Model := {OriginalTOPlusCore.model with point := point}

private theorem rho_separable : Classification.SeparableMatrix rho.matrix := by
  refine ⟨1, fun _ => 1, fun _ => Density.basis 0, fun _ => Density.basis 0,
    fun _ => zero_le_one, by simp, ?_⟩
  simpa [rho] using ConcreteTier3Records.basis_tensor (0 : Process.Qubit) (0 : Process.Qubit)

private theorem cz_fixes_rho :
    PositiveBusBridge.cz * rho.matrix * PositiveBusBridge.czᴴ = rho.matrix := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [PositiveBusBridge.cz, RetainedQubitFamilies.phaseSign, rho, Density.basis_matrix,
      Matrix.diagonal_apply, Matrix.single_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem negativity_zero : entanglementSignal model = 0 := by
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput OriginalTOPlusCore.core point).marginalRight.matrix) = 0
  have hnat := congrArg partialTraceRight (OriginalTOPlusCore.native_matrix point)
  change (FrozenCarrier.nativeOutput OriginalTOPlusCore.core point).marginalRight.matrix =
    (FrozenCarrier.nativeOutput PositiveBusBridge.core
      (OriginalTOPlusCore.toOldPreparation point)).marginalRight.matrix at hnat
  rw [hnat, PositiveBusBridge.native_matter]
  change negativity (Classification.partialTranspose
    (PositiveBusBridge.cz * rho.matrix * PositiveBusBridge.czᴴ)) = 0
  rw [cz_fixes_rho]
  have hpos := Classification.separable_partialTranspose_positive _ rho_separable
  rw [negativity_eq_sum_negative _ hpos.isHermitian rho.trace_one]
  exact Finset.sum_eq_zero fun i _ => max_eq_left (neg_nonpos.mpr (hpos.eigenvalues_nonneg i))

private def branchVec (c : Process.Qubit) (x : Classification.Path) : ℂ :=
  ((1 + Complex.I) / 2) * (if c = 1 ∧ x.1 = 1 then -1 else 1) *
    ((1 + Complex.I) / 2) * (if c = 1 ∧ x.2 = 1 then -1 else 1)

private theorem local_col0 (c i : Process.Qubit) :
    OriginalTOPlusCore.localBranch c i 0 =
      ((1 + Complex.I) / 2) * (if c = 1 ∧ i = 1 then -1 else 1) := by
  fin_cases c <;> fin_cases i <;>
    norm_num [OriginalTOPlusCore.localBranch, OriginalTOPlusCore.a, OriginalTOPlusCore.b,
      Classification.pauliX, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im]

private theorem temporal_col0 (c : Process.Qubit) (x : Classification.Path) :
    OriginalTOPlusCore.temporalOperation (c, x) (c, (0, 0)) = branchVec c x := by
  simp only [OriginalTOPlusCore.temporalOperation, ControlledSchur.controlled, ite_true,
    Matrix.kroneckerMap_apply, local_col0, branchVec]
  ring

private def selected0 : CMatrix Classification.Path Classification.Path :=
  fun x y => if x.1 = x.2 ∧ y.1 = y.2 then (1/4 : ℂ) else 0

private theorem temporal_selected_zero :
    temporalSelected model model.point 0 = selected0 := by
  unfold temporalSelected temporalDensity
  change partialTraceRight
      ((((TemporalTest.orderProjector 0 ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)) *
        (OriginalTOPlusCore.temporalOperation *
          ((FrozenCarrier.orderControl OriginalTOPlusCore.core point).matrix ⊗ₖ rho.matrix) *
          OriginalTOPlusCore.temporalOperationᴴ) *
        (TemporalTest.orderProjector 0 ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Process.Qubit Classification.Path).symm
        (Equiv.prodComm Process.Qubit Classification.Path).symm) = selected0
  rw [OriginalTOPlusCore.control_matrix]
  have hdens :
      (OriginalTOPlusCore.temporalOperation *
        (WitnessModel.control.matrix ⊗ₖ rho.matrix) *
        OriginalTOPlusCore.temporalOperationᴴ) =
      fun p q => (1/2 : ℂ) * branchVec p.1 p.2 * star (branchVec q.1 q.2) := by
    ext ⟨c, x⟩ ⟨d, y⟩
    have hmul : ∀ p : Process.Qubit × Classification.Path,
        (OriginalTOPlusCore.temporalOperation * (WitnessModel.control.matrix ⊗ₖ rho.matrix)) p (d, (0, 0)) =
          (1/2 : ℂ) * branchVec p.1 p.2 := by
      intro ⟨c', x'⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single c']
      · simp only [OriginalTOPlusCore.temporalOperation, ControlledSchur.controlled, ite_true,
          Matrix.kroneckerMap_apply, rho, Density.basis_matrix, Matrix.single_apply]
        rw [Finset.sum_eq_single ((0, 0) : Classification.Path)]
        · simp only [WitnessModel.control_entry, ite_true, mul_one, ← Matrix.kroneckerMap_apply]
          have htc := temporal_col0 c' x'
          simp only [OriginalTOPlusCore.temporalOperation, ControlledSchur.controlled, ite_true] at htc
          rw [htc]; ring
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro c'' _ hc''
        exact Finset.sum_eq_zero fun b _ => by
          simp [OriginalTOPlusCore.temporalOperation, ControlledSchur.controlled, hc''.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single ((0, 0) : Classification.Path)]
      · rw [hmul (c, x)]
        simp only [Matrix.conjTranspose_apply, temporal_col0]
      · intro b _ hb
        have hz : (OriginalTOPlusCore.temporalOperation *
            (WitnessModel.control.matrix ⊗ₖ rho.matrix)) (c, x) (d, b) = 0 := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro c'' _
          apply Finset.sum_eq_zero; intro b'' _
          simp [Matrix.kroneckerMap_apply, rho, Density.basis_matrix, Matrix.single_apply, hb]
        rw [hz, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro d'' _ hd''
      exact Finset.sum_eq_zero fun b _ => by
        simp [Matrix.conjTranspose_apply, OriginalTOPlusCore.temporalOperation,
          ControlledSchur.controlled, hd''.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hdens]
  ext ⟨i, j⟩ ⟨l, n⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases n <;>
    norm_num [selected0, branchVec, TemporalTest.orderProjector, Classification.plusDensity,
      partialTraceRight, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodComm_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.ext_iff, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im]

private theorem actual_bell_mass_zero : bellMass model model.point 0 = 1/2 := by
  change (Matrix.trace (temporalSelected model model.point 0)).re = 1/2
  rw [temporal_selected_zero]
  norm_num [selected0, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem actual_bell_score_zero : bellScore model model.point 0 = -2 * Real.sqrt 2 := by
  have heq : temporalSelected model model.point 0 =
      temporalSelected OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0 := by
    rw [temporal_selected_zero, OriginalTOPlusCore.temporal_selected]
    ext ⟨i, j⟩ ⟨l, n⟩
    simp [selected0, OriginalTOPlusCore.selected]
  change TemporalTest.conditionalCHSH (temporalSelected model model.point 0) = _
  rw [heq]
  exact OriginalTOPlusCore.actual_bell_score 0

private theorem actual_temporal_positive : temporalCompatible .pos model := by
  refine ⟨0, ?_, ?_⟩
  · rw [actual_bell_mass_zero]; norm_num [TemporalTest.branchSensitivity]
  · rw [actual_bell_score_zero]
    change 2 + (1/100 : ℝ) < |-2 * Real.sqrt 2|
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hp := Real.sqrt_nonneg (2 : ℝ)
    rw [abs_of_nonpos (by nlinarith : -2 * Real.sqrt 2 ≤ 0)]
    norm_num
    nlinarith

theorem actual_compatible : model ∈ B ⟨.pos, .seqAGBG, .neg, .pos, .neg, .gpt⟩ := by
  refine ⟨⟨trivial, ?_, OriginalTOPlusCore.actual_admitted.2.2.1, OriginalTOPlusCore.actual_admitted.2.2.2⟩,
    ⟨⟨rfl, fun _ => rho_separable⟩, PositivePackage.Physics.actual_newton,
      OriginalTOPlusCore.actual_generator_law,
      fun _ => ⟨OriginalTOPlusCore.actual_zych_law, OriginalTOPlusCore.actual_shared_temporal,
        rho_separable⟩,
      fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩,
    ?_, ?_, actual_temporal_positive, null_spectral_obs⟩
  · refine ⟨trivial, trivial, trivial, trivial, ?_⟩
    intro _ c
    change 0 < ((FrozenCarrier.orderControl OriginalTOPlusCore.core point).matrix c c).re
    rw [OriginalTOPlusCore.control_matrix]
    change 0 < (WitnessModel.control.matrix c c).re
    rw [WitnessModel.control_entry]
    norm_num
  · change (1/40 : ℝ) + 1/1000 < forceSignal OriginalTOPlusCore.model
    rw [OriginalTOPlusCore.force_signal]; norm_num
  · change entanglementSignal model + (1/1000 : ℝ) ≤ 1/100
    rw [negativity_zero]; norm_num

theorem actual_within : refinementFamily.Within model :=
  OriginalTOPlusCore.actual_within_original_family

theorem actual_join : JoinPredicate model := by
  obtain ⟨shared, assay, d, matching, refinement, schedule, program, probe, sources,
    preparationCost, readoutCost, paid, unit, debit, rq, rg, prep, cert⟩ :=
    OriginalTOPlusCore.JoinReturn.actual_JoinPredicate
  cases assay with
  | mk entries =>
    have hq (q : Query OriginalTOPlusCore.core) (j : State model) :
        queryValue model q j = queryValue OriginalTOPlusCore.model q j := by cases q <;> rfl
    have hc (q : Query OriginalTOPlusCore.core) :
        queryCost model q = queryCost OriginalTOPlusCore.model q := by cases q <;> rfl
    have hcost : assayCost model ⟨entries⟩ = assayCost OriginalTOPlusCore.model ⟨entries⟩ := by
      unfold assayCost
      congr 1; congr 1
      exact List.map_congr_left fun entry _ => hc (model.menu.get entry.1)
    have hassay : assayValue model ⟨entries⟩ = assayValue OriginalTOPlusCore.model ⟨entries⟩ := by
      funext j; unfold assayValue
      congr 1
      exact List.map_congr_left fun entry _ => congrArg (fun v => entry.2 * v) (hq (model.menu.get entry.1) j)
    have hans : geometryAnswer model = geometryAnswer OriginalTOPlusCore.model := by
      funext q v
      rcases q with ((i | e) | (c | (t | t))) <;> obtain ⟨g, w⟩ := v <;> cases g <;> rfl
    have hclaim : claimAnswer model = claimAnswer OriginalTOPlusCore.model := by
      funext q j; cases q with
      | inl _ => rfl
      | inr q => unfold claimAnswer; rw [hans]
    have htab (j : State model) :
        (fun i => queryValue model (model.menu.get i) j) =
          (fun i => queryValue OriginalTOPlusCore.model (OriginalTOPlusCore.model.menu.get i) j) :=
      funext fun i => hq (model.menu.get i) j
    refine ⟨shared, ⟨entries⟩, d, ?_, refinement, schedule, program, ?_, sources,
      preparationCost, ?_, ?_, unit, ?_, ?_, ?_, prep, cert⟩
    · simpa only [Matching, hans, hclaim] using matching
    · rw [hassay]; exact probe
    · rw [hcost]; exact readoutCost
    · intro j; rw [hcost]; exact paid j
    · rw [hcost]; exact debit
    · obtain ⟨dec, hdec⟩ := rq; exact ⟨dec, fun j => (congrArg dec (htab j)).trans (hdec j)⟩
    · obtain ⟨dec, hdec⟩ := rg; exact ⟨dec, fun j => (congrArg dec (htab j)).trans (hdec j)⟩

theorem actual_base_lawful : ∃ d, BaseLawful model d := by
  obtain ⟨_, _, d, hm, _, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩ := actual_join
  refine ⟨d.package, hm, hc.1.1, hc.1.2.1, hc.1.2.2.1, hc.1.2.2.2.1, hc.1.2.2.2.2.2.2.2.1, ?_⟩
  intro j
  have hER : d.package.ER j = j := hc.1.2.1.2.2 j (by rw [hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; trivial)
  rw [hER]
  exact ⟨rfl, rfl⟩

theorem actual_not_foreclosure :
    ¬ ForeclosurePredicate ⟨.pos, .seqAGBG, .neg, .pos, .neg, .gpt⟩ := by
  intro hf
  exact hf.2 model actual_within ⟨actual_compatible, actual_base_lawful⟩

end TOPlusGieNeg

/-! ### 4. Two-letter block-diagonal-in-M temporal model (`DiagonalTemporalShadow`)
Supplies BOTH `.shadowQ` and `.shadowG` on `(seqAGBG, GIE-, TO+)`, AND `.shadowG`
on `(direct, GIE+, TO+)` and `(unresolved, GIE+, TO+)`. -/

namespace DiagonalTemporalShadow

abbrev M := Process.Qubit
abbrev Pair := Process.Qubit × M
abbrev Native := Classification.Path × M

def branchOp : CMatrix Pair Pair :=
  OriginalTOPlusCore.p6189_blocks SharedShadowQNative.timeBranch

private theorem timeBranch_unitary (c : Process.Qubit) : IsEncoding (SharedShadowQNative.timeBranch c) := by
  fin_cases c
  · change Classification.pauliZᴴ * Classification.pauliZ = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Classification.pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Fin.sum_univ_two]
  · exact OriginalTOPlusCore.a_unitary

private theorem timeBranch_hermitian (c : Process.Qubit) : (SharedShadowQNative.timeBranch c)ᴴ =
    SharedShadowQNative.timeBranch c := by
  fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [SharedShadowQNative.timeBranch, Classification.pauliZ, Classification.pauliX,
        Matrix.conjTranspose_apply])

private theorem branchOp_unitary : IsEncoding branchOp :=
  OriginalTOPlusCore.reindex_unitary _
    (ControlledSchur.controlled_isometry _ timeBranch_unitary) _

private theorem branchOp_hermitian : branchOpᴴ = branchOp := by
  unfold branchOp OriginalTOPlusCore.p6189_blocks
  rw [Matrix.conjTranspose_submatrix, ControlledSchur.controlled_adjoint]
  rw [show (fun c => (SharedShadowQNative.timeBranch c)ᴴ) = SharedShadowQNative.timeBranch from
    funext timeBranch_hermitian]

def alphabet : ProcessEmbedding.NativeAlphabet (Fin 2) M where
  lab i := if i = 0 then .a else .b
  operation _ := branchOp
  unitary _ := branchOp_unitary

def core (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2)) :
    FrozenCarrier.Theory :=
  ⟨2, by decide, 2, alphabet, wordList, directGate, .shared 1 PositiveBusBridge.layout, .quantum⟩

private theorem circuit_blocks (u : List (Fin 2)) :
    ∃ U : M → CMatrix Classification.Path Classification.Path,
      (∀ c, IsEncoding (U c)) ∧
      ProcessEmbedding.circuit alphabet u = OriginalTOPlusCore.p6189_blocks U := by
  induction u with
  | nil =>
    refine ⟨fun _ => 1, fun _ => by simp [IsEncoding], ?_⟩
    ext ⟨x, c⟩ ⟨y, d⟩
    by_cases h : c = d <;> simp [ProcessEmbedding.circuit, OriginalTOPlusCore.p6189_blocks,
      ControlledSchur.controlled, Matrix.submatrix_apply, Matrix.one_apply, h, Prod.ext_iff]
  | cons a rest ih =>
    obtain ⟨U, hU, hcirc⟩ := ih
    change ∃ V, (∀ c, IsEncoding (V c)) ∧
      ProcessEmbedding.circuit alphabet rest * ProcessEmbedding.globalOperation alphabet a =
        OriginalTOPlusCore.p6189_blocks V
    rw [hcirc]
    fin_cases a
    · refine ⟨fun c => U c * (SharedShadowQNative.timeBranch c ⊗ₖ 1),
        fun c => encoding_mul _ _ (hU c)
          (OriginalTOPlusCore.tensor_unitary _ _ (timeBranch_unitary c) (by simp [IsEncoding])), ?_⟩
      have h0 : ProcessEmbedding.globalOperation alphabet (0 : Fin 2) =
          OriginalTOPlusCore.p6189_blocks (fun c => SharedShadowQNative.timeBranch c ⊗ₖ 1) :=
        OriginalTOPlusCore.p6189_embedA_blocks SharedShadowQNative.timeBranch
      rw [h0, OriginalTOPlusCore.p6189_blocks_mul]
    · refine ⟨fun c => U c * (1 ⊗ₖ SharedShadowQNative.timeBranch c),
        fun c => encoding_mul _ _ (hU c)
          (OriginalTOPlusCore.tensor_unitary _ _ (by simp [IsEncoding]) (timeBranch_unitary c)), ?_⟩
      have h1 : ProcessEmbedding.globalOperation alphabet (1 : Fin 2) =
          OriginalTOPlusCore.p6189_blocks (fun c => 1 ⊗ₖ SharedShadowQNative.timeBranch c) :=
        OriginalTOPlusCore.p6189_embedB_blocks SharedShadowQNative.timeBranch
      rw [h1, OriginalTOPlusCore.p6189_blocks_mul]

private theorem temporal_circuit :
    ProcessEmbedding.circuit alphabet [0, 1] =
      SharedShadowQNative.temporalMatrix.submatrix
        (Equiv.prodComm Classification.Path M) (Equiv.prodComm Classification.Path M) := by
  change (1 * ProcessEmbedding.globalOperation alphabet 1) *
    ProcessEmbedding.globalOperation alphabet 0 = _
  rw [Matrix.one_mul]
  exact OriginalTOPlusCore.p6189_local_tensor SharedShadowQNative.timeBranch SharedShadowQNative.timeBranch

private theorem blocks_conjugate_entry (U : M → CMatrix Classification.Path Classification.Path)
    (R : CMatrix Classification.Path Classification.Path) (S : CMatrix M M)
    (x y : Classification.Path) (c d : M) :
    (OriginalTOPlusCore.p6189_blocks U * (R ⊗ₖ S) * (OriginalTOPlusCore.p6189_blocks U)ᴴ) (x, c) (y, d) =
      S c d * (U c * R * (U d)ᴴ) x y := by
  have h1 (a : Classification.Path) (i : M) :
      (OriginalTOPlusCore.p6189_blocks U * (R ⊗ₖ S)) (x, c) (a, i) = S c i * (U c * R) x a := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · simp only [OriginalTOPlusCore.p6189_blocks, ControlledSchur.controlled, Matrix.submatrix_apply,
        Equiv.prodComm_apply, ite_true, Matrix.kroneckerMap_apply]
      rw [← Finset.sum_mul]
      ring
    · intro k _ hk
      exact Finset.sum_eq_zero fun b _ => by
        simp [OriginalTOPlusCore.p6189_blocks, ControlledSchur.controlled, hk.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · simp only [h1, Matrix.conjTranspose_apply, OriginalTOPlusCore.p6189_blocks,
      ControlledSchur.controlled, Matrix.submatrix_apply, Equiv.prodComm_apply, ite_true]
    rw [← Finset.mul_sum]
    rfl
  · intro k _ hk
    exact Finset.sum_eq_zero fun b _ => by
      simp [Matrix.conjTranspose_apply, OriginalTOPlusCore.p6189_blocks,
        ControlledSchur.controlled, hk.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem blocks_partialTraceRight (U : M → CMatrix Classification.Path Classification.Path)
    (R : CMatrix Classification.Path Classification.Path) (S : CMatrix M M) :
    partialTraceRight (OriginalTOPlusCore.p6189_blocks U * (R ⊗ₖ S) *
        (OriginalTOPlusCore.p6189_blocks U)ᴴ) =
      ∑ c : M, S c c • (U c * R * (U c)ᴴ) := by
  ext x y
  simp [partialTraceRight, blocks_conjugate_entry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private theorem blocks_mediator_diag (U : M → CMatrix Classification.Path Classification.Path)
    (hU : ∀ c, IsEncoding (U c))
    (R : CMatrix Classification.Path Classification.Path) (hR : Matrix.trace R = 1)
    (S : CMatrix M M) (c : M) :
    partialTraceRight ((OriginalTOPlusCore.p6189_blocks U * (R ⊗ₖ S) *
        (OriginalTOPlusCore.p6189_blocks U)ᴴ).submatrix
      (Equiv.prodComm Classification.Path M).symm (Equiv.prodComm Classification.Path M).symm) c c =
      S c c := by
  simp only [partialTraceRight, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    blocks_conjugate_entry, ← Finset.mul_sum]
  change S c c * Matrix.trace (U c * R * (U c)ᴴ) = S c c
  rw [Matrix.trace_mul_cycle, show (U c)ᴴ * U c = 1 from hU c, Matrix.one_mul, hR, mul_one]

private theorem blocks_pinch (U : M → CMatrix Classification.Path Classification.Path)
    (R : CMatrix Classification.Path Classification.Path) (S : CMatrix M M) :
    pinching (fun p : Native => (PositiveBusBridge.layout p.2).1)
      (OriginalTOPlusCore.p6189_blocks U * (R ⊗ₖ S) * (OriginalTOPlusCore.p6189_blocks U)ᴴ) =
      OriginalTOPlusCore.p6189_blocks U * (R ⊗ₖ diagonalControl S) *
        (OriginalTOPlusCore.p6189_blocks U)ᴴ := by
  ext ⟨x, c⟩ ⟨y, d⟩
  change (if c = d then _ else 0) = _
  rw [blocks_conjugate_entry, blocks_conjugate_entry]
  by_cases h : c = d
  · subst d; simp [diagonalControl]
  · simp [diagonalControl, h]

private theorem projection_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : P * P = P) (n : ℕ) : P ^ (n + 1) = P := by
  induction n with
  | zero => exact pow_one P
  | succ n ih => rw [pow_succ, ih, hP]

open scoped Matrix.Norms.Operator in
private theorem exp_branchOp :
    NormedSpace.exp ((-Complex.I * (1 * Real.pi : ℝ)) • ((1/2 : ℂ) • (1 - branchOp))) = branchOp := by
  let P : CMatrix Pair Pair := (1/2 : ℂ) • (1 - branchOp)
  have hsq : branchOp * branchOp = 1 := by
    have h : branchOpᴴ * branchOp = 1 := branchOp_unitary
    simpa only [branchOp_hermitian] using h
  have hP : P * P = P := by
    dsimp only [P]
    rw [smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hsq]
    module
  have hexp (z : ℂ) : NormedSpace.exp (z • P) = 1 + (NormedSpace.exp z - 1) • P := by
    let f : ℕ → ℂ := fun n => (Nat.factorial n : ℂ)⁻¹ • z ^ n
    let g : ℕ → CMatrix Pair Pair := fun n => (Nat.factorial n : ℂ)⁻¹ • (z • P) ^ n
    have hsf : Summable f := NormedSpace.expSeries_summable' z
    have hsg : Summable g := NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • P)
    have hg (n : ℕ) : g (n + 1) = f (n + 1) • P := by
      unfold f g; rw [smul_pow, projection_power P hP, smul_smul]; rfl
    have splitG := hsg.sum_add_tsum_nat_add 1
    have splitF := hsf.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at splitG splitF
    have st : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).2 hsf
    have splitTail : (∑' n, f (n + 1)) = (∑' n, f n) - 1 :=
      eq_sub_of_add_eq (by simpa only [add_comm, show f 0 = 1 by simp [f]] using splitF)
    simp only [NormedSpace.exp_eq_tsum ℂ]
    change (∑' n, g n) = 1 + ((∑' n, f n) - 1) • P
    rw [← splitG, show g 0 = 1 by simp [g]]
    simp_rw [hg]
    rw [st.tsum_smul_const P, splitTail]
  rw [show (-Complex.I * ((1 * Real.pi : ℝ) : ℂ)) = -Complex.I * (Real.pi : ℂ) by push_cast; ring]
  rw [hexp]
  rw [show NormedSpace.exp (-Complex.I * (Real.pi : ℂ)) = -1 by
    rw [← Complex.exp_eq_exp_ℂ, show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num]
  dsimp only [P]
  module

def popEffect0 : CMatrix Native Native :=
  (1 : CMatrix Classification.Path Classification.Path) ⊗ₖ Matrix.single (0 : M) 0 (1 : ℂ)

private theorem popEffect0_legal : popEffect0.PosSemidef ∧ (1 - popEffect0).PosSemidef := by
  have hdiag (d : Native → ℝ) (hd : ∀ x, 0 ≤ d x) :
      (Matrix.diagonal fun x => (d x : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro x
    exact Complex.zero_le_real.mpr (hd x)
  have h1 : popEffect0 = Matrix.diagonal (fun x : Native => ((if x.2 = 0 then (1 : ℝ) else 0) : ℂ)) := by
    ext ⟨a, c⟩ ⟨b, d⟩
    by_cases h : (a, c) = (b, d)
    · cases h; fin_cases c <;> simp [popEffect0, Matrix.kroneckerMap_apply, Matrix.single_apply]
    · by_cases hab : a = b
      · subst b
        have hcd : c ≠ d := fun h' => h (by subst h'; rfl)
        simp [popEffect0, Matrix.kroneckerMap_apply, Matrix.single_apply, h, hcd]
      · simp [popEffect0, Matrix.kroneckerMap_apply, Matrix.single_apply, h, hab]
  have h2 : 1 - popEffect0 = Matrix.diagonal (fun x : Native => ((if x.2 = 0 then (0 : ℝ) else 1) : ℂ)) := by
    rw [h1]
    ext ⟨a, c⟩ ⟨b, d⟩
    by_cases h : (a, c) = (b, d)
    · cases h; fin_cases c <;> simp [Matrix.sub_apply, Matrix.one_apply]
    · simp [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply_ne _ h, h]
  exact ⟨h1 ▸ hdiag _ (fun x => by split_ifs <;> norm_num),
    h2 ▸ hdiag _ (fun x => by split_ifs <;> norm_num)⟩

def buildModel (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2)) : Model where
  core := core directGate wordList
  point := ⟨matter0, WitnessModel.control, Parents.basisTarget 0, Parents.basisTarget_normalized 0⟩
  domain := ⟨some matter0, some ⟨Parents.basisTarget 0, Parents.basisTarget_normalized 0⟩, none, true⟩
  referenceMediator := PositiveBusBridge.halfMediator
  temporal := SharedShadowQNative.temporal
  temporalWord := [0, 1]
  force := PositivePackage.Physics.force
  spectral := OriginalNullWitness.spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator _ := (1/2 : ℂ) • (1 - branchOp)
  gravityCode _ := true
  duration _ := Real.pi
  contextCount := 0
  contexts := Fin.elim0
  menu := [.native popEffect0]
  capacity := 64

private theorem control_eq (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2))
    (p : FrozenCarrier.Preparation (core directGate wordList)) :
    (FrozenCarrier.orderControl (core directGate wordList) p).matrix = p.mediator.matrix := by
  ext c d
  change (∑ k : Fin 1, p.mediator.matrix c d) = p.mediator.matrix c d
  simp

private def diagDensity (ρ : Density M) : Density M := ρ.pinch id

private theorem diagDensity_matrix (ρ : Density M) :
    (diagDensity ρ).matrix = diagonalControl ρ.matrix := by
  ext c d
  by_cases h : c = d
  · subst d; simp [diagDensity, Density.pinch, pinching, diagonalControl]
  · simp [diagDensity, Density.pinch, pinching, diagonalControl, h]

private theorem allowed_diag (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2))
    (p : Preparation (buildModel matter0 directGate wordList)) :
    allowed (buildModel matter0 directGate wordList) {p.val with mediator := diagDensity p.val.mediator} := by
  refine ⟨p.property.1, p.property.2.1, trivial, trivial, ?_⟩
  intro hpos c
  have h0 := p.property.2.2.2.2 hpos c
  change 0 < ((FrozenCarrier.orderControl (core directGate wordList)
    {(buildModel matter0 directGate wordList).point with mediator := diagDensity p.val.mediator}).matrix c c).re
  rw [control_eq, diagDensity_matrix]
  change 0 < ((FrozenCarrier.orderControl (core directGate wordList)
    {(buildModel matter0 directGate wordList).point with mediator := p.val.mediator}).matrix c c).re at h0
  rw [control_eq] at h0
  simpa [diagonalControl] using h0

private theorem buildModel_direct_matter (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2))
    (p : Preparation (buildModel matter0 directGate wordList)) :
    ∃ R : Density Classification.Path,
      R = (match directGate with | none => matter0 | some d => matter0.encode d.operation d.unitary) ∧
      FrozenCarrier.directInput (core directGate wordList) p.val = R.tensor p.val.mediator := by
  have hm : p.val.matter = matter0 := p.property.1
  refine ⟨match directGate with | none => matter0 | some d => matter0.encode d.operation d.unitary, rfl, ?_⟩
  unfold FrozenCarrier.directInput FrozenCarrier.initial
  cases directGate <;> simp [core, hm]

private theorem buildModel_geometry_diag (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2))
    (p : Preparation (buildModel matter0 directGate wordList)) :
    geometry (buildModel matter0 directGate wordList) (actualState _ p) =
      (.inl (fun c => (p.val.mediator.matrix c c).re),
        (fun c => p.val.mediator.matrix c c),
        PositivePackage.Physics.force.potential, deltaN OriginalNullWitness.spectral) := by
  obtain ⟨U, hU, hcirc⟩ := circuit_blocks wordList
  obtain ⟨R, _, hdir⟩ := buildModel_direct_matter matter0 directGate wordList p
  apply Prod.ext
  · change Sum.inl (fun c => (partialTraceRight ((FrozenCarrier.nativeOutput _ p.val).matrix.submatrix
      (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm) c c).re) = _
    congr 1; funext c
    unfold FrozenCarrier.nativeOutput ProcessEmbedding.nativeState Density.encode
    rw [hdir, show ProcessEmbedding.circuit (core directGate wordList).alphabet wordList =
      OriginalTOPlusCore.p6189_blocks U from hcirc]
    change (partialTraceRight ((OriginalTOPlusCore.p6189_blocks U * (R.matrix ⊗ₖ p.val.mediator.matrix) *
      (OriginalTOPlusCore.p6189_blocks U)ᴴ).submatrix _ _) c c).re = _
    rw [blocks_mediator_diag U hU R.matrix R.trace_one p.val.mediator.matrix c]
  · apply Prod.ext
    · funext c
      change sectorWeight (switch p.val.target (FrozenCarrier.orderControl _ p.val).matrix) c = _
      rw [sectorWeight_switch _ p.val.target_normalized, control_eq]
    · rfl

private theorem buildModel_future_from_diag (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2))
    (u : List (Fin 2)) (p q : Preparation (buildModel matter0 directGate wordList))
    (hdiag : ∀ c, p.val.mediator.matrix c c = q.val.mediator.matrix c c) :
    (futureQuantum (buildModel matter0 directGate wordList) u [] (actualState _ p),
      futureGeometry (buildModel matter0 directGate wordList) u [] (actualState _ p)) =
    (futureQuantum (buildModel matter0 directGate wordList) u [] (actualState _ q),
      futureGeometry (buildModel matter0 directGate wordList) u [] (actualState _ q)) := by
  obtain ⟨Uw, hUw, hcw⟩ := circuit_blocks wordList
  obtain ⟨Uu, hUu, hcu⟩ := circuit_blocks u
  obtain ⟨R, _, hdirp⟩ := buildModel_direct_matter matter0 directGate wordList p
  obtain ⟨Rq, hRq, hdirq⟩ := buildModel_direct_matter matter0 directGate wordList q
  have hReq : Rq = R := hRq.trans (by
    obtain ⟨_, h1, _⟩ := buildModel_direct_matter matter0 directGate wordList p
    rfl)
  -- Actually both equal the same fixed R:
  let R0 : Density Classification.Path :=
    match directGate with | none => matter0 | some d => matter0.encode d.operation d.unitary
  have hp0 : FrozenCarrier.directInput (core directGate wordList) p.val = R0.tensor p.val.mediator := by
    obtain ⟨R', hR', hd'⟩ := buildModel_direct_matter matter0 directGate wordList p; rwa [hR'] at hd'
  have hq0 : FrozenCarrier.directInput (core directGate wordList) q.val = R0.tensor q.val.mediator := by
    obtain ⟨R', hR', hd'⟩ := buildModel_direct_matter matter0 directGate wordList q; rwa [hR'] at hd'
  have hcomp (r : Preparation (buildModel matter0 directGate wordList))
      (hr0 : FrozenCarrier.directInput (core directGate wordList) r.val = R0.tensor r.val.mediator) :
      (futureObject (buildModel matter0 directGate wordList) u [] (actualState _ r)).1 =
        OriginalTOPlusCore.p6189_blocks (fun c => Uu c * Uw c) *
          (R0.matrix ⊗ₖ r.val.mediator.matrix) *
          (OriginalTOPlusCore.p6189_blocks (fun c => Uu c * Uw c))ᴴ := by
    change ProcessEmbedding.circuit alphabet u *
      (ProcessEmbedding.circuit alphabet wordList *
        (FrozenCarrier.directInput (core directGate wordList) r.val).matrix *
        (ProcessEmbedding.circuit alphabet wordList)ᴴ) *
      (ProcessEmbedding.circuit alphabet u)ᴴ = _
    rw [hr0, hcu, hcw, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (OriginalTOPlusCore.p6189_blocks Uw)ᴴ, ← Matrix.conjTranspose_mul,
      OriginalTOPlusCore.p6189_blocks_mul]
    simp only [Matrix.mul_assoc]
  have hpt : p.val.target = q.val.target := by
    have hp' := congrArg Subtype.val p.property.2.1
    have hq' := congrArg Subtype.val q.property.2.1
    exact hp'.trans hq'.symm
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · change partialTraceRight (futureObject _ u [] (actualState _ p)).1 =
      partialTraceRight (futureObject _ u [] (actualState _ q)).1
    rw [hcomp p hp0, hcomp q hq0, blocks_partialTraceRight, blocks_partialTraceRight]
    exact Finset.sum_congr rfl fun c _ => by rw [hdiag c]
  · funext c
    change conditionalComb (switch p.val.target (FrozenCarrier.orderControl _ p.val).matrix) c =
      conditionalComb (switch q.val.target (FrozenCarrier.orderControl _ q.val).matrix) c
    rw [conditionalComb_switch _ p.val.target_normalized,
      conditionalComb_switch _ q.val.target_normalized, control_eq, control_eq, hpt, hdiag c]
  · change Sum.inl (fun c => (partialTraceRight ((futureObject _ u [] (actualState _ p)).1.submatrix _ _) c c).re) =
      Sum.inl (fun c => (partialTraceRight ((futureObject _ u [] (actualState _ q)).1.submatrix _ _) c c).re)
    congr 1; funext c
    rw [hcomp p hp0, hcomp q hq0,
      blocks_mediator_diag _ (fun c => encoding_mul _ _ (hUu c) (hUw c)) R0.matrix R0.trace_one,
      blocks_mediator_diag _ (fun c => encoding_mul _ _ (hUu c) (hUw c)) R0.matrix R0.trace_one,
      hdiag c]
  · funext c
    change sectorWeight (switch p.val.target (FrozenCarrier.orderControl _ p.val).matrix) c =
      sectorWeight (switch q.val.target (FrozenCarrier.orderControl _ q.val).matrix) c
    rw [sectorWeight_switch _ p.val.target_normalized,
      sectorWeight_switch _ q.val.target_normalized, control_eq, control_eq, hdiag c]

private theorem buildModel_dephase_eq (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2))
    (p : Preparation (buildModel matter0 directGate wordList)) :
    dephaseObject (buildModel matter0 directGate wordList) (actualState _ p).val =
      (actualState (buildModel matter0 directGate wordList)
        ⟨{p.val with mediator := diagDensity p.val.mediator},
          allowed_diag matter0 directGate wordList p⟩).val := by
  obtain ⟨Uw, _, hcw⟩ := circuit_blocks wordList
  let R0 : Density Classification.Path :=
    match directGate with | none => matter0 | some d => matter0.encode d.operation d.unitary
  have hp0 : FrozenCarrier.directInput (core directGate wordList) p.val = R0.tensor p.val.mediator := by
    obtain ⟨R', hR', hd'⟩ := buildModel_direct_matter matter0 directGate wordList p; rwa [hR'] at hd'
  have hpd0 : FrozenCarrier.directInput (core directGate wordList)
      {p.val with mediator := diagDensity p.val.mediator} = R0.tensor (diagDensity p.val.mediator) := by
    unfold FrozenCarrier.directInput FrozenCarrier.initial
    have hm : p.val.matter = matter0 := p.property.1
    cases directGate <;> simp [core, hm, R0]
  apply Prod.ext
  · change pinching (fun x : Native => (PositiveBusBridge.layout x.2).1)
      (ProcessEmbedding.circuit alphabet wordList *
        (FrozenCarrier.directInput (core directGate wordList) p.val).matrix *
        (ProcessEmbedding.circuit alphabet wordList)ᴴ) =
      ProcessEmbedding.circuit alphabet wordList *
        (FrozenCarrier.directInput (core directGate wordList)
          {p.val with mediator := diagDensity p.val.mediator}).matrix *
        (ProcessEmbedding.circuit alphabet wordList)ᴴ
    rw [hp0, hpd0, hcw]
    change pinching _ (OriginalTOPlusCore.p6189_blocks Uw * (R0.matrix ⊗ₖ p.val.mediator.matrix) *
      (OriginalTOPlusCore.p6189_blocks Uw)ᴴ) =
      OriginalTOPlusCore.p6189_blocks Uw * (R0.matrix ⊗ₖ (diagDensity p.val.mediator).matrix) *
      (OriginalTOPlusCore.p6189_blocks Uw)ᴴ
    rw [blocks_pinch, diagDensity_matrix]
  · change dephase (switch p.val.target (FrozenCarrier.orderControl _ p.val).matrix) =
      switch p.val.target (FrozenCarrier.orderControl _ {p.val with mediator := diagDensity p.val.mediator}).matrix
    rw [dephase_switch, control_eq, control_eq, diagDensity_matrix]

private theorem buildModel_shadowG_and_lawful (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2)) :
    ShadowGPredicate (buildModel matter0 directGate wordList) := by
  let m := buildModel matter0 directGate wordList
  have hdiag_of_geom (p q : Preparation m)
      (hg : geometry m (actualState m p) = geometry m (actualState m q)) (c : M) :
      p.val.mediator.matrix c c = q.val.mediator.matrix c c := by
    rw [buildModel_geometry_diag, buildModel_geometry_diag] at hg
    exact congrFun (congrArg (fun g : GValue m => g.2.1) hg) c
  have hdiag_eq_state (p q : Preparation m)
      (hp : ∀ i k, i ≠ k → p.val.mediator.matrix i k = 0)
      (hq : ∀ i k, i ≠ k → q.val.mediator.matrix i k = 0)
      (hdiag : ∀ c, p.val.mediator.matrix c c = q.val.mediator.matrix c c) :
      actualState m p = actualState m q := by
    have hmed : p.val.mediator = q.val.mediator := by
      apply Subtype.ext; ext i k
      by_cases h : i = k
      · subst k; exact hdiag i
      · rw [hp i k h, hq i k h]
    have hmat : p.val.matter = q.val.matter := p.property.1.trans q.property.1.symm
    have htar : p.val.target = q.val.target :=
      (congrArg Subtype.val p.property.2.1).trans (congrArg Subtype.val q.property.2.1).symm
    have hprep : p.val = q.val := by
      rcases p with ⟨⟨_, _, _, _⟩, _⟩; rcases q with ⟨⟨_, _, _, _⟩, _⟩
      dsimp at hmed hmat htar; subst hmed hmat htar; rfl
    exact Subtype.ext (congrArg (FrozenCarrier.jointReadout m.core) hprep)
  have hdep (j : State m) : ∃ k : State m, k.val = dephaseObject m j.val := by
    obtain ⟨p, hp⟩ := j.property
    have hj : j = actualState m p := Subtype.ext hp.symm
    rw [hj]
    exact ⟨actualState m ⟨{p.val with mediator := diagDensity p.val.mediator},
      allowed_diag matter0 directGate wordList p⟩, (buildModel_dephase_eq _ _ _ p).symm⟩
  let act : Unit → State m → State m := fun _ j => Classical.choose (hdep j)
  have hact_val (j : State m) : (act () j).val = dephaseObject m j.val :=
    Classical.choose_spec (hdep j)
  let liftB : Set.range (geometry m) → State m := fun g => act () (Classical.choose g.property)
  have hliftB_sec (g : Set.range (geometry m)) : geometry m (liftB g) = g.val := by
    have h1 := (comparison_parent_return m (Classical.choose g.property)).2
    have h2 : geometry m (liftB g) = geometryObject m (dephaseObject m (Classical.choose g.property).val) :=
      congrArg (geometryObject m) (hact_val _)
    rw [h2, h1, Classical.choose_spec g.property]
  have hliftB_formed (j : State m) (hj : j ∈ formedB m) : liftB ⟨geometry m j, j, rfl⟩ = j := by
    obtain ⟨p, _, _, hpdiag, hjp⟩ := hj
    have hj_eq : j = actualState m p := Subtype.ext hjp.symm
    let j0 := Classical.choose (show geometry m j ∈ Set.range (geometry m) from ⟨j, rfl⟩)
    have hj0g : geometry m j0 = geometry m j :=
      Classical.choose_spec (show geometry m j ∈ Set.range (geometry m) from ⟨j, rfl⟩)
    obtain ⟨q, hq⟩ := j0.property
    have hj0_eq : j0 = actualState m q := Subtype.ext hq.symm
    have hdiag : ∀ c, (diagDensity q.val.mediator).matrix c c = p.val.mediator.matrix c c := by
      intro c
      rw [diagDensity_matrix]
      simpa [diagonalControl] using hdiag_of_geom q p (by rw [← hj0_eq, ← hj_eq]; exact hj0g) c
    apply Subtype.ext
    change (act () j0).val = j.val
    rw [hact_val, hj0_eq, buildModel_dephase_eq, hj_eq]
    exact congrArg Subtype.val (hdiag_eq_state _ p
      (fun i k h => by rw [diagDensity_matrix]; simp [diagonalControl, h]) hpdiag hdiag)
  let refPrep : Preparation m := ⟨{m.point with mediator := PositiveBusBridge.halfMediator},
    ⟨rfl, rfl, trivial, trivial, fun _ c => by
      change 0 < ((FrozenCarrier.orderControl _ _).matrix c c).re
      rw [control_eq, OriginalShadowGControl.half_diagonal c]; norm_num⟩⟩
  let liftA : Set.range (quantum m) → State m := fun a =>
    if h : ∃ j ∈ formedA m, quantum m j = a.val then Classical.choose h else Classical.choose a.property
  have hliftA_sec (a : Set.range (quantum m)) : quantum m (liftA a) = a.val := by
    dsimp only [liftA]
    split_ifs with h
    · exact (Classical.choose_spec h).2
    · exact Classical.choose_spec a.property
  have hliftA_formed (j : State m) (hj : j ∈ formedA m) : liftA ⟨quantum m j, j, rfl⟩ = j := by
    have hex : ∃ k ∈ formedA m, quantum m k = quantum m j := ⟨j, hj, rfl⟩
    dsimp only [liftA]
    rw [dif_pos hex]
    obtain ⟨p, hpm, hjp⟩ := hj
    obtain ⟨q, hqm, hkq⟩ := (Classical.choose_spec hex).1
    have hpq : q.val = p.val := by
      have hm : q.val.matter = p.val.matter := q.property.1.trans p.property.1.symm
      have ht : q.val.target = p.val.target :=
        (congrArg Subtype.val q.property.2.1).trans (congrArg Subtype.val p.property.2.1).symm
      have hg : q.val.mediator = p.val.mediator := hqm.trans hpm.symm
      rcases q with ⟨⟨_, _, _, _⟩, _⟩; rcases p with ⟨⟨_, _, _, _⟩, _⟩
      dsimp at hm ht hg; subst hm ht hg; rfl
    exact Subtype.ext (hkq.symm.trans ((congrArg (FrozenCarrier.jointReadout m.core) hpq).trans hjp))
  let liftR : Set.range (represented m) → State m := fun r => Classical.choose r.property
  let pkg : Package m := {
    laws := {
      qU := represented m, interpretA := id, observeA := quantum m,
      interpretB := id, observeB := geometry m, πA := quantumObject m, πB := geometryObject m,
      routeUA := dephaseObject m, routeUB := dephaseObject m, routeA := id, routeB := id,
      claimA := Sum.inl, claimB := Sum.inr, statusA := quantumAnswer, statusB := geometryAnswer m,
      statusU := claimAnswer m, translateA := fun f => f ∘ quantum m,
      translateB := fun f => f ∘ geometry m,
      parentFormed := (∀ j ∈ formedA m, liftA ⟨quantum m j, j, rfl⟩ = j) ∧
        (∀ j ∈ formedB m, liftB ⟨geometry m j, j, rfl⟩ = j),
      rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim m) ∧
        Function.Injective (Sum.inr : GeometryQuestion m → Claim m) ∧
        (∀ a b, (Sum.inl a : Claim m) ≠ Sum.inr b),
      residualPasses := fun _ : Unit => ∀ j,
        quantumObject m (dephaseObject m j.val) = quantum m j ∧
        geometryObject m (dephaseObject m j.val) = geometry m j }
    liftA := liftA, liftB := liftB, liftR := liftR,
    formedA := formedA m, formedB := formedB m, formedR := Set.univ,
    action := act, routeWordA := [()], routeWordB := [()],
    regimeDescription := "Block-diagonal shared-order temporal model", auditEntries := [7100] }
  have hlaw : BaseLawful m pkg := by
    have hER (j : State m) : pkg.ER j = j := Subtype.ext (Classical.choose_spec
      (show represented m j ∈ Set.range (represented m) from ⟨j, rfl⟩))
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hact_val⟩,
      ⟨hliftA_sec, hliftB_sec, fun r => Classical.choose_spec r.property⟩,
      ⟨hliftA_formed, hliftB_formed, fun j _ => hER j⟩,
      ⟨⟨fun _ => rfl, fun _ => rfl⟩,
        ⟨⟨hliftA_formed, hliftB_formed⟩,
          ⟨quantumObject_dephaseObject m, geometryObject_dephaseObject m⟩,
          ⟨fun _ => rfl, fun _ => rfl⟩,
          ⟨Sum.inl_injective, Sum.inr_injective, by intro a b h; cases h⟩,
          fun _ j => comparison_parent_return m j⟩⟩,
      ⟨fun j => (hact_val j).symm, fun j => (hact_val j).symm⟩,
      by change ("Block-diagonal shared-order temporal model" : String) ≠ "" ∧ ([7100] : List ℕ) ≠ []; decide,
      fun j => by rw [hER]; exact ⟨rfl, rfl⟩⟩
  have hdyn : DynamicsThroughG m := by
    intro u v
    have hv : v = [] := by
      cases v with
      | nil => rfl
      | cons x _ => exact Fin.elim0 x
    subst hv
    refine ⟨fun g => (futureQuantum m u [] (Classical.choose g.property),
      futureGeometry m u [] (Classical.choose g.property)), fun j => ?_⟩
    let j0 := Classical.choose (show geometry m j ∈ Set.range (geometry m) from ⟨j, rfl⟩)
    have hj0g : geometry m j0 = geometry m j :=
      Classical.choose_spec (show geometry m j ∈ Set.range (geometry m) from ⟨j, rfl⟩)
    obtain ⟨p, hp⟩ := j0.property
    obtain ⟨q, hq⟩ := j.property
    have hpe : j0 = actualState m p := Subtype.ext hp.symm
    have hqe : j = actualState m q := Subtype.ext hq.symm
    rw [hpe, hqe] at hj0g ⊢
    exact buildModel_future_from_diag matter0 directGate wordList u p q (hdiag_of_geom p q hj0g)
  have hfac : FactorsOnImage (geometry m) (quantum m) := by
    obtain ⟨f, hf⟩ := hdyn [] []
    refine ⟨fun g => (f g).1, fun j => ?_⟩
    have h1 := congrArg Prod.fst (hf j)
    simpa only [futureQuantum, futureObject, ProcessEmbedding.circuit, Matrix.one_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, List.map_nil, Continuation.run_nil,
      quantum, quantumObject] using h1.symm
  have hq0_read (j : State m) :
      queryValue m (m.menu.get ⟨0, by decide⟩) j = ((geometry m j).2.1 0).re := by
    obtain ⟨p, hp⟩ := j.property
    have hj : j = actualState m p := Subtype.ext hp.symm
    rw [hj, buildModel_geometry_diag]
    obtain ⟨Uw, hUw, hcw⟩ := circuit_blocks wordList
    let R0 : Density Classification.Path :=
      match directGate with | none => matter0 | some d => matter0.encode d.operation d.unitary
    have hp0 : FrozenCarrier.directInput (core directGate wordList) p.val = R0.tensor p.val.mediator := by
      obtain ⟨R', hR', hd'⟩ := buildModel_direct_matter matter0 directGate wordList p; rwa [hR'] at hd'
    change (Matrix.trace (popEffect0 * (FrozenCarrier.nativeOutput (core directGate wordList) p.val).matrix)).re =
      (p.val.mediator.matrix 0 0).re
    unfold FrozenCarrier.nativeOutput ProcessEmbedding.nativeState Density.encode
    rw [hp0, show ProcessEmbedding.circuit (core directGate wordList).alphabet wordList =
      OriginalTOPlusCore.p6189_blocks Uw from hcw]
    have htr : Matrix.trace (popEffect0 * (OriginalTOPlusCore.p6189_blocks Uw *
        (R0.matrix ⊗ₖ p.val.mediator.matrix) * (OriginalTOPlusCore.p6189_blocks Uw)ᴴ)) =
        p.val.mediator.matrix 0 0 := by
      have hdiag := blocks_mediator_diag Uw hUw R0.matrix R0.trace_one p.val.mediator.matrix 0
      rw [← hdiag]
      simp only [Matrix.trace, Matrix.mul_apply, partialTraceRight, Matrix.submatrix_apply,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (0 : M)]
      · apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single (0 : M)]
          · simp [popEffect0, Matrix.kroneckerMap_apply, Matrix.single_apply]
          · intro c _ hc; simp [popEffect0, Matrix.kroneckerMap_apply, Matrix.single_apply, hc.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro y _ hy
          exact Finset.sum_eq_zero fun c _ => by
            simp [popEffect0, Matrix.kroneckerMap_apply, Matrix.single_apply, hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro d _ hd
        exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
          Finset.sum_eq_zero fun c _ => by
            simp [popEffect0, Matrix.kroneckerMap_apply, Matrix.single_apply, hd]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [htr]
  have hrecG : RecognizesGeometry m := by
    let decodeG : (Fin m.menu.length → ℝ) → GValue m := fun t =>
      let p0 := t ⟨0, by decide⟩
      (.inl (fun c => if c = 0 then p0 else 1 - p0),
        (fun c => if c = 0 then (p0 : ℂ) else ((1 - p0 : ℝ) : ℂ)),
        PositivePackage.Physics.force.potential, deltaN OriginalNullWitness.spectral)
    refine ⟨decodeG, fun j => ?_⟩
    obtain ⟨p, hp⟩ := j.property
    have hj : j = actualState m p := Subtype.ext hp.symm
    rw [hj, hq0_read (actualState m p), buildModel_geometry_diag]
    have hre (c : M) : p.val.mediator.matrix c c = ((p.val.mediator.matrix c c).re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp (p.val.mediator.positive.diag_nonneg (i := c))).2.symm
    have hsum : (p.val.mediator.matrix 0 0).re + (p.val.mediator.matrix 1 1).re = 1 := by
      have hr := congrArg Complex.re p.val.mediator.trace_one
      simpa only [Matrix.trace, Fin.sum_univ_two, Complex.add_re, Complex.one_re] using hr
    have h1 : (p.val.mediator.matrix 1 1).re = 1 - (p.val.mediator.matrix 0 0).re := by linarith
    refine Prod.ext (congrArg Sum.inl (funext fun c => by fin_cases c <;> simp [h1]))
      (Prod.ext (funext fun c => by fin_cases c <;> simp [hre, h1]) rfl)
  have hrecQ : RecognizesQuantum m := by
    obtain ⟨decG, hdecG⟩ := hrecG
    obtain ⟨fac, hfac⟩ := hfac
    refine ⟨fun t => if h : decG t ∈ Set.range (geometry m) then fac ⟨decG t, h⟩ else quantum m (actualState m refPrep),
      fun j => ?_⟩
    have hmem : decG (fun i => queryValue m (m.menu.get i) j) ∈ Set.range (geometry m) :=
      ⟨j, (hdecG j).symm⟩
    rw [dif_pos hmem]
    have hsub : (⟨decG (fun i => queryValue m (m.menu.get i) j), hmem⟩ : Set.range (geometry m)) =
        ⟨geometry m j, j, rfl⟩ := Subtype.ext (hdecG j)
    rw [hsub]
    exact (hfac j).symm
  exact ⟨hfac, ⟨pkg, hlaw⟩, hdyn, hrecQ, hrecG, fun j => let ⟨p, hp⟩ := j.property; ⟨p, Subtype.ext hp⟩⟩

private theorem buildModel_genLaw (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2)) :
    GeneratorLaw (buildModel matter0 directGate wordList) := by
  intro c
  refine ⟨?_, Real.pi_pos.le, ?_, fun h => by cases h⟩
  · change ((1/2 : ℂ) • (1 - branchOp))ᴴ = (1/2 : ℂ) • (1 - branchOp)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, branchOp_hermitian]
    norm_num
  · intro _
    exact exp_branchOp.symm

private theorem buildModel_sharedWord (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2)) :
    SharedWordLaw (buildModel matter0 directGate wordList) := by
  refine ⟨1, PositiveBusBridge.layout, rfl, ?_⟩
  change ProcessEmbedding.circuit alphabet [0, 1] = _
  rw [temporal_circuit]
  ext ⟨x, c⟩ ⟨y, d⟩
  change SharedShadowQNative.temporalMatrix (c, x) (d, y) =
    SharedShadowQNative.temporalMatrix (c, x) (d, y) * (1 : ℂ)
  exact (mul_one _).symm

private theorem buildModel_admitted (r : Row) (matter0 : Density Classification.Path)
    (directGate : Option FrozenCarrier.DirectPrimitive) (wordList : List (Fin 2)) :
    admitted r (buildModel matter0 directGate wordList) := by
  refine ⟨trivial, ⟨rfl, rfl, trivial, trivial, fun _ c => ?_⟩,
    fun _ _ _ _ _ => StarSubalgebra.mem_top, fun q hq => ?_⟩
  · change 0 < ((FrozenCarrier.orderControl _ _).matrix c c).re
    rw [control_eq]
    change 0 < (WitnessModel.control.matrix c c).re
    rw [WitnessModel.control_entry]
    norm_num
  · simp only [buildModel, List.mem_singleton] at hq
    subst hq
    exact popEffect0_legal

/-! #### Variant A: `seqAGBG`, `GIE-`, `TO+` — BOTH `.shadowQ` AND `.shadowG`! -/

def seqGieNegTOPosModel : Model :=
  buildModel (Density.basis ((0, 0) : Classification.Path)) none [0, 1]

private theorem seqA_ab_marginal (p : Preparation seqGieNegTOPosModel) :
    (quantum seqGieNegTOPosModel (actualState _ p)).1 =
      p.val.mediator.matrix 0 0 • (Density.basis ((0, 0) : Classification.Path)).matrix +
      p.val.mediator.matrix 1 1 • (Density.basis ((1, 1) : Classification.Path)).matrix := by
  have hm : p.val.matter = Density.basis ((0, 0) : Classification.Path) := p.property.1
  change partialTraceRight (ProcessEmbedding.circuit alphabet [0, 1] *
    (p.val.matter.matrix ⊗ₖ p.val.mediator.matrix) *
    (ProcessEmbedding.circuit alphabet [0, 1])ᴴ) = _
  have hc : ProcessEmbedding.circuit alphabet [0, 1] =
      OriginalTOPlusCore.p6189_blocks (fun c => SharedShadowQNative.timeBranch c ⊗ₖ SharedShadowQNative.timeBranch c) :=
    temporal_circuit
  rw [hm, hc, blocks_partialTraceRight, Fin.sum_univ_two]
  congr 1
  · congr 1
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [SharedShadowQNative.timeBranch, Classification.pauliZ, Density.basis_matrix,
        Matrix.single_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · congr 1
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [SharedShadowQNative.timeBranch, Classification.pauliX, Density.basis_matrix,
        Matrix.single_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem seqA_shadowG : ShadowGPredicate seqGieNegTOPosModel :=
  buildModel_shadowG_and_lawful _ none [0, 1]

theorem seqA_shadowQ : ShadowQPredicate seqGieNegTOPosModel := by
  obtain ⟨_, hlaw, hdynG, rq, rg, prep⟩ := seqA_shadowG
  have hdiag_from_q (p q : Preparation seqGieNegTOPosModel)
      (hq : quantum seqGieNegTOPosModel (actualState _ p) = quantum seqGieNegTOPosModel (actualState _ q))
      (c : M) : p.val.mediator.matrix c c = q.val.mediator.matrix c c := by
    have h1 := congrArg Prod.fst hq
    rw [seqA_ab_marginal p, seqA_ab_marginal q] at h1
    fin_cases c
    · have h00 := congrArg (fun X : CMatrix Classification.Path Classification.Path => X (0, 0) (0, 0)) h1
      simpa [Density.basis_matrix, Matrix.single_apply] using h00
    · have h11 := congrArg (fun X : CMatrix Classification.Path Classification.Path => X (1, 1) (1, 1)) h1
      simpa [Density.basis_matrix, Matrix.single_apply] using h11
  have hgeom_eq (j k : State seqGieNegTOPosModel)
      (hq : quantum seqGieNegTOPosModel j = quantum seqGieNegTOPosModel k) :
      geometry seqGieNegTOPosModel j = geometry seqGieNegTOPosModel k := by
    obtain ⟨p, hp⟩ := j.property
    obtain ⟨q, hq'⟩ := k.property
    have hj : j = actualState _ p := Subtype.ext hp.symm
    have hk : k = actualState _ q := Subtype.ext hq'.symm
    rw [hj, hk] at hq ⊢
    rw [buildModel_geometry_diag, buildModel_geometry_diag]
    have hd := hdiag_from_q p q hq
    exact Prod.ext (congrArg Sum.inl (funext fun c => congrArg Complex.re (hd c)))
      (Prod.ext (funext hd) rfl)
  refine ⟨?_, hlaw, ?_, rq, rg, prep⟩
  · rw [factorsOnImage_iff_fiberConstant]
    exact hgeom_eq
  · intro u v
    obtain ⟨fG, hfG⟩ := hdynG u v
    refine ⟨fun q => fG ⟨geometry seqGieNegTOPosModel (Classical.choose q.property),
      Classical.choose q.property, rfl⟩, fun j => ?_⟩
    have hge := hgeom_eq (Classical.choose (show quantum seqGieNegTOPosModel j ∈
      Set.range (quantum seqGieNegTOPosModel) from ⟨j, rfl⟩)) j
      (Classical.choose_spec (show quantum seqGieNegTOPosModel j ∈
        Set.range (quantum seqGieNegTOPosModel) from ⟨j, rfl⟩))
    have hsub : (⟨geometry seqGieNegTOPosModel (Classical.choose _), _, rfl⟩ :
        Set.range (geometry seqGieNegTOPosModel)) = ⟨geometry seqGieNegTOPosModel j, j, rfl⟩ :=
      Subtype.ext hge
    rw [hsub]
    exact hfG j

theorem seqA_compatible :
    seqGieNegTOPosModel ∈ B ⟨.pos, .seqAGBG, .neg, .pos, .neg, .gpt⟩ := by
  have hsep : Classification.SeparableMatrix (Density.basis ((0, 0) : Classification.Path)).matrix := by
    refine ⟨1, fun _ => 1, fun _ => Density.basis 0, fun _ => Density.basis 0,
      fun _ => zero_le_one, by simp, ?_⟩
    simpa using ConcreteTier3Records.basis_tensor (0 : Process.Qubit) (0 : Process.Qubit)
  have hneg : entanglementSignal seqGieNegTOPosModel = 0 := by
    let p0 : Preparation seqGieNegTOPosModel := ⟨seqGieNegTOPosModel.point,
      (buildModel_admitted _ _ none [0, 1]).2.1⟩
    have hmarg : (FrozenCarrier.nativeOutput seqGieNegTOPosModel.core seqGieNegTOPosModel.point).marginalRight.matrix =
        (1/2 : ℂ) • (Density.basis ((0, 0) : Classification.Path)).matrix +
        (1/2 : ℂ) • (Density.basis ((1, 1) : Classification.Path)).matrix := by
      have h := seqA_ab_marginal p0
      change (FrozenCarrier.nativeOutput seqGieNegTOPosModel.core seqGieNegTOPosModel.point).marginalRight.matrix = _ at h
      simpa [p0, seqGieNegTOPosModel, buildModel, WitnessModel.control_entry] using h
    have hout_sep : Classification.SeparableMatrix
        ((1/2 : ℂ) • (Density.basis ((0, 0) : Classification.Path)).matrix +
         (1/2 : ℂ) • (Density.basis ((1, 1) : Classification.Path)).matrix) := by
      refine ⟨2, fun _ => 1/2, fun i => Density.basis i, fun i => Density.basis i,
        fun _ => by norm_num, by norm_num [Fin.sum_univ_two], ?_⟩
      rw [Fin.sum_univ_two]
      rw [ConcreteTier3Records.basis_tensor 0 0, ConcreteTier3Records.basis_tensor 1 1]
      ext x y; norm_num [Complex.real_smul]
    change negativity (Classification.partialTranspose _) = 0
    rw [hmarg]
    have hpos := Classification.separable_partialTranspose_positive _ hout_sep
    have htr : Matrix.trace (Classification.partialTranspose
        ((1/2 : ℂ) • (Density.basis ((0, 0) : Classification.Path)).matrix +
         (1/2 : ℂ) • (Density.basis ((1, 1) : Classification.Path)).matrix)) = 1 := by
      rw [← hmarg]; exact (FrozenCarrier.nativeOutput _ _).marginalRight.trace_one
    rw [negativity_eq_sum_negative _ hpos.isHermitian htr]
    exact Finset.sum_eq_zero fun i _ => max_eq_left (neg_nonpos.mpr (hpos.eigenvalues_nonneg i))
  have hsel0 : temporalSelected seqGieNegTOPosModel seqGieNegTOPosModel.point 0 =
      OriginalTOPlusCore.selected 0 := by
    unfold temporalSelected temporalDensity
    rw [control_eq]
    ext ⟨i, j⟩ ⟨l, n⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases n <;>
      norm_num [OriginalTOPlusCore.selected, seqGieNegTOPosModel, buildModel,
        SharedShadowQNative.temporal, SharedShadowQNative.temporalMatrix,
        SharedShadowQNative.timeBranch, ControlledSchur.controlled,
        Classification.pauliZ, Classification.pauliX, WitnessModel.control_entry,
        Density.basis_matrix, Matrix.single_apply, TemporalTest.orderProjector,
        Classification.plusDensity, partialTraceRight, Matrix.submatrix_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Equiv.prodComm_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  have hto : temporalCompatible .pos seqGieNegTOPosModel := by
    refine ⟨0, ?_, ?_⟩
    · change TemporalTest.branchSensitivity ≤ TemporalTest.mass (temporalSelected _ _ 0)
      rw [hsel0, ← OriginalTOPlusCore.temporal_selected 0]
      change (1/100 : ℝ) ≤ bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0
      rw [OriginalTOPlusCore.actual_bell_mass]; norm_num
    · change 2 + TemporalTest.scoreError < |TemporalTest.conditionalCHSH (temporalSelected _ _ 0)|
      rw [hsel0, ← OriginalTOPlusCore.temporal_selected 0]
      change 2 + (1/100 : ℝ) < |bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0|
      rw [OriginalTOPlusCore.actual_bell_score]
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hp := Real.sqrt_nonneg (2 : ℝ)
      rw [abs_of_nonpos (by nlinarith : -2 * Real.sqrt 2 ≤ 0)]
      norm_num; nlinarith
  refine ⟨buildModel_admitted _ _ none [0, 1],
    ⟨⟨rfl, fun _ => hsep⟩, PositivePackage.Physics.actual_newton, buildModel_genLaw _ none [0, 1],
      fun _ => ⟨SharedShadowQNative.actual_zych_law, buildModel_sharedWord _ none [0, 1], hsep⟩,
      fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩,
    ?_, ?_, hto, null_spectral_obs⟩
  · change (1/40 : ℝ) + 1/1000 < forceSignal PositivePackage.Physics.model
    rw [PositivePackage.Physics.actual_force_signal]; norm_num
  · change entanglementSignal seqGieNegTOPosModel + (1/1000 : ℝ) ≤ 1/100
    rw [hneg]; norm_num

/-! #### Variant B: `direct`, `GIE+`, `TO+` — `.shadowG`! -/

def czDirect : FrozenCarrier.DirectPrimitive :=
  ⟨PositiveBusBridge.cz, PositiveBusBridge.cz_isometry⟩

def directGiePosTOPosModel : Model :=
  buildModel Classification.productInput (some czDirect) []

theorem directB_shadowG : ShadowGPredicate directGiePosTOPosModel :=
  buildModel_shadowG_and_lawful _ (some czDirect) []

theorem directB_compatible :
    directGiePosTOPosModel ∈ B ⟨.pos, .direct, .pos, .pos, .neg, .gpt⟩ := by
  have hneg : entanglementSignal directGiePosTOPosModel = 1/2 := by
    change negativity (Classification.partialTranspose
      (FrozenCarrier.nativeOutput directGiePosTOPosModel.core directGiePosTOPosModel.point).marginalRight.matrix) = 1/2
    have hmarg : (FrozenCarrier.nativeOutput directGiePosTOPosModel.core directGiePosTOPosModel.point).marginalRight.matrix =
        PositiveBusBridge.cz * Classification.productInput.matrix * PositiveBusBridge.czᴴ := by
      unfold FrozenCarrier.nativeOutput ProcessEmbedding.nativeState FrozenCarrier.directInput Density.encode
      simp only [directGiePosTOPosModel, buildModel, core, czDirect, ProcessEmbedding.circuit,
        Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
      ext x y
      change (∑ c : M, (PositiveBusBridge.cz * Classification.productInput.matrix * PositiveBusBridge.czᴴ) x y *
        WitnessModel.control.matrix c c) = _
      rw [← Finset.mul_sum, show (∑ c : M, WitnessModel.control.matrix c c) = 1 from
        WitnessModel.control.trace_one, mul_one]
    rw [hmarg]
    have h := PositivePackage.Physics.actual_negativity
    change negativity (Classification.partialTranspose
      (FrozenCarrier.nativeOutput PositiveBusBridge.core PositivePackage.Physics.model.point).marginalRight.matrix) = 1/2 at h
    rw [PositiveBusBridge.native_matter] at h
    exact h
  have hsel0 : temporalSelected directGiePosTOPosModel directGiePosTOPosModel.point 0 =
      OriginalTOPlusCore.selected 0 := by
    unfold temporalSelected temporalDensity
    rw [control_eq]
    ext ⟨i, j⟩ ⟨l, n⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases n <;>
      norm_num [OriginalTOPlusCore.selected, directGiePosTOPosModel, buildModel,
        SharedShadowQNative.temporal, SharedShadowQNative.temporalMatrix,
        SharedShadowQNative.timeBranch, ControlledSchur.controlled,
        Classification.pauliZ, Classification.pauliX, WitnessModel.control_entry,
        Classification.productInput_matrix, TemporalTest.orderProjector,
        Classification.plusDensity, partialTraceRight, Matrix.submatrix_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Equiv.prodComm_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  have hto : temporalCompatible .pos directGiePosTOPosModel := by
    refine ⟨0, ?_, ?_⟩
    · change TemporalTest.branchSensitivity ≤ TemporalTest.mass (temporalSelected _ _ 0)
      rw [hsel0, ← OriginalTOPlusCore.temporal_selected 0]
      change (1/100 : ℝ) ≤ bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0
      rw [OriginalTOPlusCore.actual_bell_mass]; norm_num
    · change 2 + TemporalTest.scoreError < |TemporalTest.conditionalCHSH (temporalSelected _ _ 0)|
      rw [hsel0, ← OriginalTOPlusCore.temporal_selected 0]
      change 2 + (1/100 : ℝ) < |bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0|
      rw [OriginalTOPlusCore.actual_bell_score]
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hp := Real.sqrt_nonneg (2 : ℝ)
      rw [abs_of_nonpos (by nlinarith : -2 * Real.sqrt 2 ≤ 0)]
      norm_num; nlinarith
  refine ⟨buildModel_admitted _ _ (some czDirect) [],
    ⟨⟨⟨czDirect, rfl⟩, fun h => by cases h⟩, PositivePackage.Physics.actual_newton,
      buildModel_genLaw _ (some czDirect) [],
      fun _ => ⟨SharedShadowQNative.actual_zych_law, buildModel_sharedWord _ (some czDirect) [],
        Classification.productInput_separable⟩,
      fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩,
    ?_, ?_, hto, null_spectral_obs⟩
  · change (1/40 : ℝ) + 1/1000 < forceSignal PositivePackage.Physics.model
    rw [PositivePackage.Physics.actual_force_signal]; norm_num
  · change (1/100 : ℝ) + 1/1000 < entanglementSignal directGiePosTOPosModel
    rw [hneg]; norm_num

end DiagonalTemporalShadow

end SixBirdsQGGR.Verdict.DirectAndOrderWitnesses
end
