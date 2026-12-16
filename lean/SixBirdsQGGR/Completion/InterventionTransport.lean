import SixBirdsQGGR.Completion.InteractionTest
import SixBirdsQGGR.Verdict.RowTransports

/-!
A change of the AB primitive and native word preserves the two parent
certificates if it agrees on the selected preparation family. For JOIN
we prove the stronger transport using all preparations, including the
two reference experiments in the independent source plan. The native
and order continuations still use exactly the same alphabet.

The equivalence, package and strictness proofs adapt RowTransports
§§2–3. The original identity gate is never used. The observation
hypothesis is discharged by specific operator identities in
InterventionFamilies. The new schedule can be shorter, so it requires
its own nonfactorization proof and an inequality on each query cost.
-/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Earned
open Verdict Process Mediation Packages Verdict.ConcreteSemantics Mediation.FixedMediatorWords

private theorem rf_matchedQ (m : Model) (d : Package m) (hm : Matching m d) :
    d.qA = quantum m := by
  simp only [PackageData.qA, hm.1, hm.2.2.1, Function.comp_id]

private theorem rf_matchedG (m : Model) (d : Package m) (hm : Matching m d) :
    d.qB = geometry m := by
  simp only [PackageData.qB, hm.2.1, hm.2.2.2.1, Function.comp_id]

private theorem rf_matched_action (m : Model) (d : Package m) (hm : Matching m d) (j : State m) :
    represented m (d.action () j) = dephaseObject m (represented m j) := by
  obtain ⟨_, _, _, _, hL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha⟩ := hm
  simpa only [PackageData.L, hL] using ha j

structure Intervention (T : FrozenCarrier.Theory) where
  gate : FrozenCarrier.DirectPrimitive
  word : List (Fin T.primitiveCount)

def directCore (T : FrozenCarrier.Theory) (c : Intervention T) : FrozenCarrier.Theory :=
  {T with direct := some c.gate, word := c.word}

def toDirectPrep {T : FrozenCarrier.Theory} (c : Intervention T) (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.Preparation (directCore T c) :=
  ⟨p.matter, p.mediator, p.target, p.target_normalized⟩

def fromDirectPrep {T : FrozenCarrier.Theory} (c : Intervention T) (p : FrozenCarrier.Preparation (directCore T c)) :
    FrozenCarrier.Preparation T :=
  ⟨p.matter, p.mediator, p.target, p.target_normalized⟩

def toDirectQuery {T : FrozenCarrier.Theory} (c : Intervention T) : Query T → Query (directCore T c)
  | .native E => .native E
  | .order E => .order E

def intervene (m : Model) (c : Intervention m.core) : Model where
  core := directCore m.core c
  point := toDirectPrep c m.point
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
  menu := m.menu.map (toDirectQuery c)
  capacity := m.capacity

abbrev Agrees (T : FrozenCarrier.Theory) (c : Intervention T)
    (p : FrozenCarrier.Preparation T) : Prop :=
  FrozenCarrier.jointReadout (directCore T c) (toDirectPrep c p) = FrozenCarrier.jointReadout T p

def Preserves (m : Model) (c : Intervention m.core) : Prop :=
  ∀ p : FrozenCarrier.Preparation m.core, selected m.domain.matter p.matter → Agrees m.core c p

theorem direct_allowed_iff (m : Model) (c : Intervention m.core) (p : FrozenCarrier.Preparation m.core) :
    allowed (intervene m c) (toDirectPrep c p) ↔ allowed m p := Iff.rfl

def directPrepEquiv (m : Model) (c : Intervention m.core) : Preparation (intervene m c) ≃ Preparation m where
  toFun p := ⟨fromDirectPrep c p.val, p.property⟩
  invFun p := ⟨toDirectPrep c p.val, p.property⟩
  left_inv p := by rcases p with ⟨⟨_, _, _, _⟩, _⟩; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _, _⟩, _⟩; rfl

def directStateEquiv (m : Model) (c : Intervention m.core) (hd : Preserves m c) :
    State (intervene m c) ≃ State m where
  toFun j := ⟨j.val, by
    obtain ⟨p, hp⟩ := j.property
    refine ⟨directPrepEquiv m c p, ?_⟩
    have h1 := hd (fromDirectPrep c p.val) p.property.1
    exact h1.symm.trans hp⟩
  invFun j := ⟨j.val, by
    obtain ⟨p, hp⟩ := j.property
    refine ⟨(directPrepEquiv m c).symm p, ?_⟩
    exact (hd p.val p.property.1).trans hp⟩
  left_inv j := Subtype.ext rfl
  right_inv j := Subtype.ext rfl

private theorem direct_menu_length (m : Model) (c : Intervention m.core) : (intervene m c).menu.length = m.menu.length :=
  List.length_map (toDirectQuery c)

private def directMenuIdx (m : Model) (c : Intervention m.core) (i : Fin m.menu.length) :
    Fin (intervene m c).menu.length :=
  ⟨i.val, by rw [direct_menu_length]; exact i.isLt⟩

private theorem direct_menu_get (m : Model) (c : Intervention m.core) (i : Fin m.menu.length) :
    (intervene m c).menu.get (directMenuIdx m c i) = (toDirectQuery c) (m.menu.get i) := by
  change (m.menu.map (toDirectQuery c)).get (directMenuIdx m c i) = (toDirectQuery c) (m.menu.get i)
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

private theorem direct_query_val (m : Model) (c : Intervention m.core) (hd : Preserves m c)
    (q : Query m.core) (j : State (intervene m c)) :
    queryValue (intervene m c) ((toDirectQuery c) q) j = queryValue m q (directStateEquiv m c hd j) := by
  cases q <;> rfl

theorem intervene_compatible (r : Row) (m : Model) (c : Intervention m.core) (hm : m ∈ B r)
    (hd : Preserves m c) (hq : m.core.background = .quantum) :
    intervene m c ∈ B {r with mechanism := .direct} := by
  obtain ⟨⟨_, hallow, hop, hmenu⟩, ⟨_, hnewt, hgen, htemp, hhyb⟩, hforce, hgie, hord, hcq⟩ := hm
  refine ⟨⟨?_, hallow, hop, ?_⟩, ⟨⟨⟨c.gate, rfl⟩, fun h => by cases h⟩, hnewt, hgen, htemp, hhyb⟩,
    hforce, ?_, hord, hcq⟩
  · change FrozenCarrier.retainedModelClass ⟨directCore m.core c, toDirectPrep c m.point⟩
    simp only [FrozenCarrier.retainedModelClass, directCore, hq]
  · intro q hqmem
    change q ∈ m.menu.map (toDirectQuery c) at hqmem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hqmem
    have hl := hmenu old hold
    cases old <;> exact hl
  · have hnat : (FrozenCarrier.nativeOutput (directCore m.core c) (toDirectPrep c m.point)).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).matrix :=
      congrArg Prod.fst (hd m.point hallow.1)
    have hmarg : (FrozenCarrier.nativeOutput (directCore m.core c) (toDirectPrep c m.point)).marginalRight.matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix :=
      congrArg partialTraceRight hnat
    change thresholdCompatible r.gie
      (negativity (Classification.partialTranspose
        (FrozenCarrier.nativeOutput (directCore m.core c) (toDirectPrep c m.point)).marginalRight.matrix))
      (1/100) (1/1000)
    rw [hmarg]
    exact hgie

private def directPackage (m : Model) (c : Intervention m.core) (hd : Preserves m c) (d : Package m)
    (hm : Matching m d) : Package (intervene m c) :=
  let n := intervene m c
  let e := directStateEquiv m c hd
  have hq : ∀ j, quantum n j = quantum m (e j) := fun _ => rfl
  have hg : ∀ j, geometry n j = geometry m (e j) := fun _ => rfl
  let liftQ : Set.range (quantum n) → State n := fun a =>
    e.symm (d.liftA ⟨a.val, by
      obtain ⟨j, hj⟩ := a.property
      exact ⟨e j, (congrFun (rf_matchedQ m d hm) (e j)).trans ((hq j).symm.trans hj)⟩⟩)
  let liftG : Set.range (geometry n) → State n := fun a =>
    e.symm (d.liftB ⟨a.val, by
      obtain ⟨j, hj⟩ := a.property
      exact ⟨e j, (congrFun (rf_matchedG m d hm) (e j)).trans ((hg j).symm.trans hj)⟩⟩)
  {
    laws := {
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
    liftR := fun r => Classical.choose r.property
    formedA := formedA n
    formedB := formedB n
    formedR := Set.univ
    action := fun u j => e.symm (d.action u (e j))
    routeWordA := [()]
    routeWordB := [()]
    regimeDescription := d.regimeDescription
    auditEntries := d.auditEntries }

private theorem direct_formedA_iff (m : Model) (c : Intervention m.core) (hd : Preserves m c)
    (j : State (intervene m c)) :
    j ∈ formedA (intervene m c) ↔ directStateEquiv m c hd j ∈ formedA m := by
  constructor
  · rintro ⟨p, href, hp⟩
    refine ⟨directPrepEquiv m c p, href, Subtype.ext ?_⟩
    exact (hd (fromDirectPrep c p.val) p.property.1).symm.trans (congrArg Subtype.val hp)
  · rintro ⟨p, href, hp⟩
    refine ⟨(directPrepEquiv m c).symm p, href, Subtype.ext ?_⟩
    exact (hd p.val p.property.1).trans (congrArg Subtype.val hp)

private theorem direct_formedB_iff (m : Model) (c : Intervention m.core) (hd : Preserves m c)
    (j : State (intervene m c)) :
    j ∈ formedB (intervene m c) ↔ directStateEquiv m c hd j ∈ formedB m := by
  constructor
  · rintro ⟨p, hmat, htar, hdiag, hp⟩
    refine ⟨directPrepEquiv m c p, hmat, htar, hdiag, Subtype.ext ?_⟩
    exact (hd (fromDirectPrep c p.val) p.property.1).symm.trans (congrArg Subtype.val hp)
  · rintro ⟨p, hmat, htar, hdiag, hp⟩
    refine ⟨(directPrepEquiv m c).symm p, hmat, htar, hdiag, Subtype.ext ?_⟩
    exact (hd p.val p.property.1).trans (congrArg Subtype.val hp)

private theorem direct_baseLawful (m : Model) (c : Intervention m.core) (hd : Preserves m c) (d : Package m)
    (h : BaseLawful m d) : BaseLawful (intervene m c) (directPackage m c hd d h.1) := by
  have hact (j : State (intervene m c)) :
      represented (intervene m c) ((directPackage m c hd d h.1).action () j) =
        dephaseObject (intervene m c) (represented (intervene m c) j) :=
    rf_matched_action m d h.1 (directStateEquiv m c hd j)
  have hER (j : State (intervene m c)) : (directPackage m c hd d h.1).ER j = j :=
    Subtype.ext (Classical.choose_spec
      (show represented (intervene m c) j ∈ Set.range (represented (intervene m c)) from ⟨j, rfl⟩))
  have hsec : (directPackage m c hd d h.1).Sections := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      have hs := h.2.1.1 ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨directStateEquiv m c hd j, (congrFun (rf_matchedQ m d h.1) _).trans hj⟩⟩
      exact (congrFun (rf_matchedQ m d h.1) _).symm.trans hs
    · intro a
      have hs := h.2.1.2.1 ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨directStateEquiv m c hd j, (congrFun (rf_matchedG m d h.1) _).trans hj⟩⟩
      exact (congrFun (rf_matchedG m d h.1) _).symm.trans hs
    · intro r; exact Classical.choose_spec r.property
  have hform : (directPackage m c hd d h.1).Formed := by
    have hfab : d.formedA = formedA m ∧ d.formedB = formedB m := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fa, fb, _⟩ := h.1
      exact ⟨fa, fb⟩
    refine ⟨?_, ?_, fun j _ => hER j⟩
    · intro j hj
      have hj' : directStateEquiv m c hd j ∈ d.formedA := by
        rw [hfab.1]; exact (direct_formedA_iff m c hd j).mp hj
      have hl := h.2.2.1.1 (directStateEquiv m c hd j) hj'
      have hmem : quantum (intervene m c) j ∈ Set.range d.qA :=
        ⟨directStateEquiv m c hd j, congrFun (rf_matchedQ m d h.1) (directStateEquiv m c hd j)⟩
      have heq : (⟨quantum (intervene m c) j, hmem⟩ : Set.range d.qA) =
          ⟨d.qA (directStateEquiv m c hd j), directStateEquiv m c hd j, rfl⟩ :=
        Subtype.ext (congrFun (rf_matchedQ m d h.1) (directStateEquiv m c hd j)).symm
      change (directStateEquiv m c hd).symm (d.liftA ⟨quantum (intervene m c) j, hmem⟩) = j
      rw [heq]
      change (directStateEquiv m c hd).symm (d.EA (directStateEquiv m c hd j)) = j
      rw [hl, Equiv.symm_apply_apply]
    · intro j hj
      have hj' : directStateEquiv m c hd j ∈ d.formedB := by
        rw [hfab.2]; exact (direct_formedB_iff m c hd j).mp hj
      have hl := h.2.2.1.2.1 (directStateEquiv m c hd j) hj'
      have hmem : geometry (intervene m c) j ∈ Set.range d.qB :=
        ⟨directStateEquiv m c hd j, congrFun (rf_matchedG m d h.1) (directStateEquiv m c hd j)⟩
      have heq : (⟨geometry (intervene m c) j, hmem⟩ : Set.range d.qB) =
          ⟨d.qB (directStateEquiv m c hd j), directStateEquiv m c hd j, rfl⟩ :=
        Subtype.ext (congrFun (rf_matchedG m d h.1) (directStateEquiv m c hd j)).symm
      change (directStateEquiv m c hd).symm (d.liftB ⟨geometry (intervene m c) j, hmem⟩) = j
      rw [heq]
      change (directStateEquiv m c hd).symm (d.EB (directStateEquiv m c hd j)) = j
      rw [hl, Equiv.symm_apply_apply]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun j => hact j⟩,
    hsec, hform,
    ⟨⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨⟨hform.1, hform.2.1⟩,
        ⟨quantumObject_dephaseObject _, geometryObject_dephaseObject _⟩,
        ⟨fun _ => rfl, fun _ => rfl⟩,
        ⟨Sum.inl_injective, Sum.inr_injective, by intro a b h; cases h⟩,
        fun _ j => comparison_parent_return _ j⟩⟩,
    ⟨fun j => (hact j).symm, fun j => (hact j).symm⟩,
    h.2.2.2.2.2.1, fun j => by rw [hER]; exact ⟨rfl, rfl⟩⟩

private theorem direct_recognized (m : Model) (c : Intervention m.core) (hd : Preserves m c) :
    (RecognizesQuantum m → RecognizesQuantum (intervene m c)) ∧
    (RecognizesGeometry m → RecognizesGeometry (intervene m c)) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun t => f (fun i => t (directMenuIdx m c i)), fun j => ?_⟩
    have ht : (fun i => queryValue (intervene m c) ((intervene m c).menu.get (directMenuIdx m c i)) j) =
        fun i => queryValue m (m.menu.get i) (directStateEquiv m c hd j) := by
      funext i
      rw [direct_menu_get, direct_query_val m c hd]
    dsimp only
    rw [ht]
    exact hf (directStateEquiv m c hd j)
  · rintro ⟨f, hf⟩
    refine ⟨fun t => f (fun i => t (directMenuIdx m c i)), fun j => ?_⟩
    have ht : (fun i => queryValue (intervene m c) ((intervene m c).menu.get (directMenuIdx m c i)) j) =
        fun i => queryValue m (m.menu.get i) (directStateEquiv m c hd j) := by
      funext i
      rw [direct_menu_get, direct_query_val m c hd]
    dsimp only
    rw [ht]
    exact hf (directStateEquiv m c hd j)

theorem intervene_shadowQ (m : Model) (c : Intervention m.core) (hd : Preserves m c) (h : ShadowQPredicate m) :
    ShadowQPredicate (intervene m c) := by
  obtain ⟨⟨factor, hfactor⟩, ⟨d, hdlaw⟩, hdyn, rq, rg, _⟩ := h
  let e := directStateEquiv m c hd
  let back : Set.range (quantum (intervene m c)) → Set.range (quantum m) :=
    fun a => ⟨a.val, by obtain ⟨j, hj⟩ := a.property; exact ⟨e j, hj⟩⟩
  refine ⟨⟨fun q => factor (back q), fun j => hfactor (e j)⟩,
    ⟨directPackage m c hd d hdlaw.1, direct_baseLawful m c hd d hdlaw⟩,
    fun u v => ?_, (direct_recognized m c hd).1 rq, (direct_recognized m c hd).2 rg,
    fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩⟩
  obtain ⟨f, hf⟩ := hdyn u v
  exact ⟨fun q => f (back q), fun j => hf (e j)⟩

theorem intervene_shadowG (m : Model) (c : Intervention m.core) (hd : Preserves m c) (h : ShadowGPredicate m) :
    ShadowGPredicate (intervene m c) := by
  obtain ⟨⟨factor, hfactor⟩, ⟨d, hdlaw⟩, hdyn, rq, rg, _⟩ := h
  let e := directStateEquiv m c hd
  let back : Set.range (geometry (intervene m c)) → Set.range (geometry m) :=
    fun a => ⟨a.val, by obtain ⟨j, hj⟩ := a.property; exact ⟨e j, hj⟩⟩
  refine ⟨⟨fun g => factor (back g), fun j => hfactor (e j)⟩,
    ⟨directPackage m c hd d hdlaw.1, direct_baseLawful m c hd d hdlaw⟩,
    fun u v => ?_, (direct_recognized m c hd).1 rq, (direct_recognized m c hd).2 rg,
    fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩⟩
  obtain ⟨f, hf⟩ := hdyn u v
  exact ⟨fun g => f (back g), fun j => hf (e j)⟩

/-- Entire JOIN return for any cost-nonincreasing direct replacement with
the same readout on all preparations. No order-only restriction on assays. -/
theorem intervene_join (m : Model) (c : Intervention m.core)
    (hall : ∀ p, Agrees m.core c p)
    (hlen : c.word.length + 1 ≤ m.core.word.length) (h : JoinPredicate m) :
    JoinPredicate (intervene m c) := by
  obtain ⟨shared, assay, d, matching, refinement, _, program, probe, sources, preparationCost,
    _, paid, unit, debit, rq, rg, _, cert⟩ := h
  have hd : Preserves m c := fun p _ => hall p
  let n := intervene m c
  let e := directStateEquiv m c hd
  let assay' : Assay n := ⟨assay.entries.map (fun p => (directMenuIdx m c p.1, p.2))⟩
  have hassayVal (j : State n) : assayValue n assay' j = assayValue m assay (e j) := by
    delta assayValue
    apply congrArg List.sum
    simp only [assay', List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro p _
    rw [direct_menu_get, direct_query_val m c hd]
  have hquery (q : Query m.core) :
      queryCost n (toDirectQuery c q) ≤ queryCost m q := by
    cases q with
    | order _ => exact le_rfl
    | native _ =>
      change 2 + c.word.length + 1 ≤ 2 + m.core.word.length + _
      omega
  have hassayCost : assayCost n assay' ≤ assayCost m assay := by
    delta assayCost
    apply Nat.add_le_add_left
    simp only [assay', List.map_map, Function.comp_def]
    generalize assay.entries = es
    induction es with
    | nil => exact le_rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [direct_menu_get]
      exact Nat.add_le_add (hquery _) ih
  have hformedR : d.package.formedR = Set.univ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fr, _⟩ := matching
    exact fr
  have hlaw := direct_baseLawful m c hd d.package ⟨matching, cert.1.1, cert.1.2.1, cert.1.2.2.1,
    cert.1.2.2.2.1, cert.1.2.2.2.2.2.2.2.1, fun j => by
      have hER := cert.1.2.1.2.2 j (by rw [hformedR]; trivial)
      rw [hER]; exact ⟨rfl, rfl⟩⟩
  let pkg' := directPackage m c hd d.package matching
  have hpj : pkg'.PackageJoin := by
    have siblings := cert.1.2.2.2.2.1
    rw [rf_matchedQ m d.package matching, rf_matchedG m d.package matching,
      siblings_iff_opposite_splits] at siblings
    obtain ⟨⟨j, k, hq, hg⟩, ⟨l, r, hg', hq'⟩⟩ := siblings
    refine ⟨hlaw.2.1, hlaw.2.2.1, hlaw.2.2.2.1, hlaw.2.2.2.2.1, ?_,
      ⟨hlaw.2.1.1, hlaw.2.1.2.1⟩, ⟨hlaw.2.2.1.1, hlaw.2.2.1.2.1⟩,
      cert.1.2.2.2.2.2.2.2.1, pkg'.laws.commonRefinement_of_squares hlaw.2.2.2.1.1⟩
    apply (siblings_iff_opposite_splits _ _).mpr
    exact ⟨⟨e.symm j, e.symm k, hq, hg⟩, ⟨e.symm l, e.symm r, hg', hq'⟩⟩
  let d' : StrictData n := {
    package := pkg'
    namedRefinement := comparison n
    schedule := ConcreteSemantics.schedule n
    program := fun _ => []
    probe := assayValue n assay'
    sources := sourcePlan n
    preparationCost := d.preparationCost
    readoutCost := assayCost n assay' - 1
    unitCost := d.unitCost
    paid := fun _ => assayCost n assay'
    allowance := fun _ => n.capacity
    costUnit := d.costUnit }
  have hobs (j : State n) : d'.observable j = d.observable (e j) := by
    change assayValue n assay' j = d.probe (runWord d.package.action (d.program (d.schedule (e j))) (e j))
    rw [program, runWord, probe, hassayVal]
  have hcert' : d'.Certificate := by
    refine ⟨hpj, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact ⟨pair (quantumObject n) (geometryObject n),
        fun j => Prod.ext (comparison_parent_return n j).1 (comparison_parent_return n j).2⟩
    · have old := cert.2.1.2.1
      rw [strict_iff_pair_split, rf_matchedQ m d.package matching, rf_matchedG m d.package matching] at old
      obtain ⟨j, k, eq, distinct⟩ := old
      apply (strict_iff_pair_split _ _ _).mpr
      refine ⟨e.symm j, e.symm k, eq, ?_⟩
      intro hEq
      apply distinct
      have h1 := hobs (e.symm j)
      have h2 := hobs (e.symm k)
      rw [Equiv.apply_symm_apply] at h1 h2
      exact h1.symm.trans (hEq.trans h2)
    · rintro ⟨f, hf⟩
      apply cert.2.1.2.2.1
      refine ⟨fun a => f ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨e.symm j, (congrFun refinement j).symm.trans hj⟩⟩, fun j => ?_⟩
      have h1 := hf (e.symm j)
      have h2 := hobs (e.symm j)
      rw [Equiv.apply_symm_apply] at h2
      exact h2.symm.trans (h1.trans (congrArg f (Subtype.ext (congrFun refinement j).symm)))
    · rintro ⟨f, hf⟩
      have old := cert.2.1.2.1
      rw [strict_iff_pair_split] at old
      obtain ⟨j, k, _, distinct⟩ := old
      have same : d'.observable (e.symm j) = d'.observable (e.symm k) := by
        rw [hf (e.symm j), hf (e.symm k)]
        exact congrArg f (Subtype.ext rfl)
      rw [hobs, hobs, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at same
      exact distinct same
    · have old := cert.2.2.1
      rw [sources, rf_matchedQ m d.package matching, rf_matchedG m d.package matching] at old
      have hprepEq (a0 : QuantumSeed n) (b0 : GeometrySeed n) (u0 : Unit) :
          e ((sourcePlan n).prepare a0 b0 u0) = (sourcePlan m).prepare a0 b0 u0 := by
        apply Subtype.ext
        exact hall ⟨a0.1.val, b0.val, a0.2.val.val, a0.2.val.property⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        obtain ⟨⟨a0, b0, u0⟩, hprep⟩ := old.1 (e j)
        refine ⟨(a0, b0, u0), Subtype.ext ?_⟩
        exact (hall ⟨a0.1.val, b0.val, a0.2.val.val, a0.2.val.property⟩).trans
          (congrArg Subtype.val hprep)
      · intro a0 b0 u0
        have h1 := old.2.1 a0 b0 u0
        have hread : (sourcePlan n).readA a0 = (sourcePlan m).readA a0 := by
          apply Prod.ext
          · exact congrArg partialTraceRight
              (congrArg Prod.fst (hall
                ⟨a0.1.val, m.referenceMediator, a0.2.val.val, a0.2.val.property⟩))
          · rfl
        rw [hread]
        exact (congrArg (quantum m) (hprepEq a0 b0 u0)).trans h1
      · intro a0 b0 u0
        have h1 := old.2.2 a0 b0 u0
        have hread : (sourcePlan n).readB b0 = (sourcePlan m).readB b0 := by
          apply Prod.ext
          · let pref : FrozenCarrier.Preparation m.core :=
              {FrozenCarrier.referencePreparation m.core with mediator := b0.val}
            have hnat : (FrozenCarrier.nativeOutput (directCore m.core c) (toDirectPrep c pref)).matrix =
                (FrozenCarrier.nativeOutput m.core pref).matrix :=
              congrArg Prod.fst (hall pref)
            cases hb : m.core.background with
            | qft => simp only [sourcePlan, FrozenCarrier.geometryParent, FrozenCarrier.gravityParent, n, intervene, directCore, hb]
            | _ =>
              simp only [sourcePlan, FrozenCarrier.geometryParent, FrozenCarrier.gravityParent, n, intervene, directCore, hb]
              apply congrArg Sum.inl; funext i
              change (partialTraceRight ((FrozenCarrier.nativeOutput (directCore m.core c) (toDirectPrep c pref)).matrix.submatrix _ _) i i).re =
                (partialTraceRight ((FrozenCarrier.nativeOutput m.core pref).matrix.submatrix _ _) i i).re
              rw [hnat]
          · rfl
        rw [hread]
        exact (congrArg (geometry m) (hprepEq a0 b0 u0)).trans h1
    · obtain ⟨hunit, hbud⟩ := cert.2.2.2
      refine ⟨hunit, fun j => ?_⟩
      have cap := (hbud (e j)).2
      rw [(paid _).1, (paid _).2] at cap
      refine ⟨?_, hassayCost.trans cap⟩
      change d.preparationCost + (([] : List Unit).map d.unitCost).sum +
          (assayCost n assay' - 1) ≤ assayCost n assay'
      simp only [preparationCost, List.map_nil, List.sum_nil, assayCost]
      omega
  exact ⟨shared, assay', d', hlaw.1, rfl, rfl, fun _ => rfl, rfl, rfl,
    preparationCost, rfl, fun _ => ⟨rfl, rfl⟩, unit,
    by obtain ⟨ι, _⟩ := debit; exact ⟨(Fin.castLEEmb hassayCost).trans ι, trivial⟩,
    (direct_recognized m c hd).1 rq, (direct_recognized m c hd).2 rg,
    fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩, hcert'⟩


end SixBirdsQGGR.Completion.Earned
