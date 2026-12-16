import SixBirdsQGGR.Verdict.Positive.Settlement
import SixBirdsQGGR.Verdict.OriginalShadowGControl

/- Read-only test of observation versus classification in the frozen semantics.
   This is independent of every proof obligation in the live project. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 600000
open scoped Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.BackgroundTest
open Mediation ConcreteSemantics

def changeCore (m : Model) (q : Bool) : FrozenCarrier.Theory :=
  {m.core with background := if q then .qft else .quantum}

def copyQuery (m : Model) (q : Bool) : Query m.core → Query (changeCore m q)
  | .native E => .native E
  | .order E => .order E

def change (m : Model) (q : Bool) : Model where
  core := changeCore m q
  point := ⟨m.point.matter,m.point.mediator,m.point.target,m.point.target_normalized⟩
  domain := ⟨m.domain.matter,m.domain.target,m.domain.mediator,m.domain.positiveOrder⟩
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
  menu := m.menu.map (copyQuery m q)
  capacity := m.capacity


theorem native (m : Model) (q : Bool) :
    FrozenCarrier.nativeOutput (change m q).core (change m q).point =
      FrozenCarrier.nativeOutput m.core m.point := by
  simp only [FrozenCarrier.nativeOutput,FrozenCarrier.directInput,change,changeCore]
  split <;> rfl

theorem order (m : Model) (q : Bool) :
    FrozenCarrier.orderControl (change m q).core (change m q).point =
      FrozenCarrier.orderControl m.core m.point := by
  simp only [FrozenCarrier.orderControl,change,changeCore]
  split <;> rfl

theorem signal (m : Model) (q : Bool) :
    entanglementSignal (change m q) = entanglementSignal m := by
  unfold entanglementSignal
  rw [native]

theorem selected_matrix (m : Model) (q : Bool) (z : Process.Qubit) :
    temporalSelected (change m q) (change m q).point z =
      temporalSelected m m.point z := by
  unfold temporalSelected temporalDensity
  rw [order]; rfl

theorem valid (m : Model) (q : Bool) (h : allowed m m.point) :
    allowed (change m q) (change m q).point := by
  refine ⟨h.1,h.2.1,h.2.2.1,by cases q <;> trivial,?_⟩
  intro p c
  change 0 < ((FrozenCarrier.orderControl (change m q).core (change m q).point).matrix c c).re
  rw [order]
  exact h.2.2.2.2 p c

theorem source (r : Row) (m : Model) (q : Bool) (hs : SourceHypotheses r m) :
    SourceHypotheses r (change m q) := by
  refine ⟨⟨?_,hs.1.2⟩,hs.2.1,hs.2.2.1,?_,hs.2.2.2.2⟩
  · have H := hs.1.1
    unfold FrozenCarrier.mechanismCompatible at H ⊢
    cases t : r.mechanism <;> rw [t] at H <;> exact H
  · intro t
    obtain ⟨hz,hw,hsep⟩ := hs.2.2.2.1 t
    refine ⟨hz,?_,hsep⟩
    unfold TemporalAttachmentLaw at hw ⊢
    simp only [change,changeCore]
    split <;> rename_i hh
    · rw [hh] at hw
      obtain ⟨k,e,he,hword⟩ := hw
      exact ⟨k,e,he,hword⟩
    · trivial

theorem obs (m : Model) (q : Bool) (r : Row) (ho : ObsCompatible m r) :
    ObsCompatible (change m q) r := by
  refine ⟨ho.1,?_,?_,ho.2.2.2⟩
  · rw [signal]
    exact ho.2.1
  · have h := ho.2.2.1
    unfold temporalCompatible bellScore bellMass at h ⊢
    simp only [selected_matrix]
    exact h

theorem carries (r : Row) (m : Model) (h : m ∈ B r) (q : Bool) : change m q ∈ B r := by
  obtain ⟨⟨_,ha,hc,hm⟩,hs,ho⟩ := (compatible_return r m).mp h
  refine (compatible_return r _).mpr ⟨⟨?_,valid m q ha,hc,?_⟩,source r m q hs,obs m q r ho⟩
  · cases q <;> trivial
  · intro p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    have H := hm e he
    cases e <;> exact H

theorem keeps_signals (m : Model) (q : Bool) :
    let n := change m q
    (FrozenCarrier.nativeOutput n.core n.point).matrix =
      (FrozenCarrier.nativeOutput m.core m.point).matrix ∧
    FrozenCarrier.orderProcess n.core n.point = FrozenCarrier.orderProcess m.core m.point ∧
    forceSignal n = forceSignal m ∧ entanglementSignal n = entanglementSignal m ∧
    n.spectral = m.spectral ∧ n.force = m.force ∧ n.temporal = m.temporal ∧
    (∀ z, temporalSelected n n.point z = temporalSelected m m.point z) ∧
    (classicality .qft n ↔ q = true) ∧ (classicality .gpt n ↔ classicality .gpt m) := by
  refine ⟨congrArg Density.matrix (native m q),?_,rfl,signal m q,rfl,rfl,rfl,selected_matrix m q,?_,Iff.rfl⟩
  · unfold FrozenCarrier.orderProcess
    rw [order]; rfl
  cases q <;> simp [classicality,change,changeCore]

/-- Every row admits the two backgrounds, without changing the registered
    statistics. This does not assert equality of the geometry parents. -/
theorem both (r : Row) :
    ∃ m ∈ B r, change m true ∈ B r ∧ change m false ∈ B r ∧
      classicality .qft (change m true) ∧ ¬ classicality .qft (change m false) := by
  obtain ⟨m,h⟩ := Instances.every_row_inhabited r
  exact ⟨m,h,carries r m h true,carries r m h false,rfl,fun h => by cases h⟩

/-- On the selected positive bus, all signals including the two known
    negative ones are retained. The whole mediator still fails the GPT test. -/
theorem bus :
    let r := {OriginalShadowGControl.row with comparator := Comparator.qft}
    let n := change OriginalShadowGControl.model true
    n ∈ B r ∧ rowClassicality r n ∧ ¬ classicality .gpt n ∧
    n.core.direct = none ∧ Classification.SeparableMatrix n.point.matter.matrix ∧
    entanglementSignal n = 1/2 := by
  refine ⟨?_,rfl,OriginalShadowGControl.not_gpt_classical,rfl,
    Classification.productInput_separable,(signal _ _).trans OriginalShadowGControl.actual_negativity⟩
  exact carries _ _ ⟨OriginalShadowGControl.actual_admitted,OriginalShadowGControl.actual_source_hypotheses .qft,
    OriginalShadowGControl.actual_observations⟩ true

#print axioms carries
#print axioms keeps_signals
#print axioms both
#print axioms bus
end SixBirdsQGGR.Verdict.BackgroundTest

