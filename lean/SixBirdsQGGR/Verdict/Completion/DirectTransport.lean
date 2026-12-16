import SixBirdsQGGR.Verdict.RowTransports

/-! Transport a parent certificate to an actual two-body interaction.
Adapted from RowTransports, section 3. Replace the identity argument
by a proved equality of circuit outputs. Shadows need equality on the
allowed domain. The JOIN transport checks the two reference experiments
as well. The native schedule can change. Order costs stay fixed. -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 400000
set_option maxRecDepth 1200
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.Completion.RealDirect
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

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

def directCore (D : FrozenCarrier.DirectPrimitive) (drop : Bool) (T : FrozenCarrier.Theory) : FrozenCarrier.Theory :=
  {T with direct := some D, word := if drop then [] else T.word}

def toDirectPrep (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    {T : FrozenCarrier.Theory} (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.Preparation (directCore D drop T) :=
  ⟨p.matter, p.mediator, p.target, p.target_normalized⟩

def fromDirectPrep (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    {T : FrozenCarrier.Theory} (p : FrozenCarrier.Preparation (directCore D drop T)) :
    FrozenCarrier.Preparation T :=
  ⟨p.matter, p.mediator, p.target, p.target_normalized⟩

def toDirectQuery (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    {T : FrozenCarrier.Theory} : Query T → Query (directCore D drop T)
  | .native E => .native E
  | .order E => .order E

def install (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) : Model where
  core := directCore D drop m.core
  point := toDirectPrep D drop m.point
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
  menu := m.menu.map (toDirectQuery D drop)
  capacity := m.capacity


def Transfer (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) : Prop :=
  ∀ p : FrozenCarrier.Preparation m.core, allowed m p →
    (FrozenCarrier.nativeOutput (directCore D drop m.core) (toDirectPrep D drop p)).matrix =
      (FrozenCarrier.nativeOutput m.core p).matrix

def FullTransfer (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) : Prop :=
  ∀ p : FrozenCarrier.Preparation m.core,
    (FrozenCarrier.nativeOutput (directCore D drop m.core) (toDirectPrep D drop p)).matrix =
      (FrozenCarrier.nativeOutput m.core p).matrix

theorem direct_jointReadout (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m)
    (p : FrozenCarrier.Preparation m.core) (hp : allowed m p) :
    FrozenCarrier.jointReadout (directCore D drop m.core) (toDirectPrep D drop p) =
      FrozenCarrier.jointReadout m.core p :=
  Prod.ext (hd p hp) rfl

theorem full_jointReadout (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : FullTransfer D drop m)
    (p : FrozenCarrier.Preparation m.core) :
    FrozenCarrier.jointReadout (directCore D drop m.core) (toDirectPrep D drop p) =
      FrozenCarrier.jointReadout m.core p :=
  Prod.ext (hd p) rfl

theorem direct_allowed_iff (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (p : FrozenCarrier.Preparation m.core) :
    allowed (install D drop m) (toDirectPrep D drop p) ↔ allowed m p := Iff.rfl

def directPrepEquiv (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) : Preparation (install D drop m) ≃ Preparation m where
  toFun p := ⟨fromDirectPrep D drop p.val, p.property⟩
  invFun p := ⟨toDirectPrep D drop p.val, p.property⟩
  left_inv p := by rcases p with ⟨⟨_, _, _, _⟩, _⟩; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _, _⟩, _⟩; rfl

def directStateEquiv (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m) :
    State (install D drop m) ≃ State m where
  toFun j := ⟨j.val, by
    obtain ⟨p, hp⟩ := j.property
    refine ⟨directPrepEquiv D drop m p, ?_⟩
    have h1 := direct_jointReadout D drop m hd (fromDirectPrep D drop p.val) p.property
    exact h1.symm.trans hp⟩
  invFun j := ⟨j.val, by
    obtain ⟨p, hp⟩ := j.property
    refine ⟨(directPrepEquiv D drop m).symm p, ?_⟩
    exact (direct_jointReadout D drop m hd p.val p.property).trans hp⟩
  left_inv j := Subtype.ext rfl
  right_inv j := Subtype.ext rfl

private theorem direct_menu_length (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) : (install D drop m).menu.length = m.menu.length :=
  List.length_map (toDirectQuery D drop)

private def directMenuIdx (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (i : Fin m.menu.length) :
    Fin (install D drop m).menu.length :=
  ⟨i.val, by rw [direct_menu_length]; exact i.isLt⟩

private theorem direct_menu_get (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (i : Fin m.menu.length) :
    (install D drop m).menu.get (directMenuIdx D drop m i) = toDirectQuery D drop (m.menu.get i) := by
  change (m.menu.map (toDirectQuery D drop)).get (directMenuIdx D drop m i) = toDirectQuery D drop (m.menu.get i)
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

private theorem direct_query_val (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m)
    (q : Query m.core) (j : State (install D drop m)) :
    queryValue (install D drop m) (toDirectQuery D drop q) j = queryValue m q (directStateEquiv D drop m hd j) := by
  cases q <;> rfl

theorem install_compatible (D : FrozenCarrier.DirectPrimitive) (drop : Bool) (r : Row) (m : Model) (hm : m ∈ B r)
    (hd : Transfer D drop m) (hq : m.core.background = .quantum) :
    install D drop m ∈ B {r with mechanism := .direct} := by
  obtain ⟨⟨_, hallow, hop, hmenu⟩, ⟨_, hnewt, hgen, htemp, hhyb⟩, hforce, hgie, hord, hcq⟩ := hm
  refine ⟨⟨?_, hallow, hop, ?_⟩, ⟨⟨⟨D, rfl⟩, fun h => by cases h⟩, hnewt, hgen, htemp, hhyb⟩,
    hforce, ?_, hord, hcq⟩
  · change FrozenCarrier.retainedModelClass ⟨directCore D drop m.core, toDirectPrep D drop m.point⟩
    simp only [FrozenCarrier.retainedModelClass, directCore, hq]
  · intro q hqmem
    change q ∈ m.menu.map (toDirectQuery D drop) at hqmem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hqmem
    have hl := hmenu old hold
    cases old <;> exact hl
  · have hnat : (FrozenCarrier.nativeOutput (directCore D drop m.core) (toDirectPrep D drop m.point)).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).matrix :=
      congrArg Prod.fst (direct_jointReadout D drop m hd m.point hallow)
    have hmarg : (FrozenCarrier.nativeOutput (directCore D drop m.core) (toDirectPrep D drop m.point)).marginalRight.matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix :=
      congrArg partialTraceRight hnat
    change thresholdCompatible r.gie
      (negativity (Classification.partialTranspose
        (FrozenCarrier.nativeOutput (directCore D drop m.core) (toDirectPrep D drop m.point)).marginalRight.matrix))
      (1/100) (1/1000)
    rw [hmarg]
    exact hgie

private def directPackage (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m) (d : Package m)
    (hm : Matching m d) : Package (install D drop m) :=
  let n := install D drop m
  let e := directStateEquiv D drop m hd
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

private theorem direct_formedA_iff (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m)
    (j : State (install D drop m)) :
    j ∈ formedA (install D drop m) ↔ directStateEquiv D drop m hd j ∈ formedA m := by
  constructor
  · rintro ⟨p, href, hp⟩
    refine ⟨directPrepEquiv D drop m p, href, Subtype.ext ?_⟩
    exact (direct_jointReadout D drop m hd (fromDirectPrep D drop p.val) p.property).symm.trans (congrArg Subtype.val hp)
  · rintro ⟨p, href, hp⟩
    refine ⟨(directPrepEquiv D drop m).symm p, href, Subtype.ext ?_⟩
    exact (direct_jointReadout D drop m hd p.val p.property).trans (congrArg Subtype.val hp)

private theorem direct_formedB_iff (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m)
    (j : State (install D drop m)) :
    j ∈ formedB (install D drop m) ↔ directStateEquiv D drop m hd j ∈ formedB m := by
  constructor
  · rintro ⟨p, hmat, htar, hdiag, hp⟩
    refine ⟨directPrepEquiv D drop m p, hmat, htar, hdiag, Subtype.ext ?_⟩
    exact (direct_jointReadout D drop m hd (fromDirectPrep D drop p.val) p.property).symm.trans (congrArg Subtype.val hp)
  · rintro ⟨p, hmat, htar, hdiag, hp⟩
    refine ⟨(directPrepEquiv D drop m).symm p, hmat, htar, hdiag, Subtype.ext ?_⟩
    exact (direct_jointReadout D drop m hd p.val p.property).trans (congrArg Subtype.val hp)

private theorem direct_baseLawful (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m) (d : Package m)
    (h : BaseLawful m d) : BaseLawful (install D drop m) (directPackage D drop m hd d h.1) := by
  have hact (j : State (install D drop m)) :
      represented (install D drop m) ((directPackage D drop m hd d h.1).action () j) =
        dephaseObject (install D drop m) (represented (install D drop m) j) :=
    rf_matched_action m d h.1 (directStateEquiv D drop m hd j)
  have hER (j : State (install D drop m)) : (directPackage D drop m hd d h.1).ER j = j :=
    Subtype.ext (Classical.choose_spec
      (show represented (install D drop m) j ∈ Set.range (represented (install D drop m)) from ⟨j, rfl⟩))
  have hsec : (directPackage D drop m hd d h.1).Sections := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      have hs := h.2.1.1 ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨directStateEquiv D drop m hd j, (congrFun (rf_matchedQ m d h.1) _).trans hj⟩⟩
      exact (congrFun (rf_matchedQ m d h.1) _).symm.trans hs
    · intro a
      have hs := h.2.1.2.1 ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨directStateEquiv D drop m hd j, (congrFun (rf_matchedG m d h.1) _).trans hj⟩⟩
      exact (congrFun (rf_matchedG m d h.1) _).symm.trans hs
    · intro r; exact Classical.choose_spec r.property
  have hform : (directPackage D drop m hd d h.1).Formed := by
    have hfab : d.formedA = formedA m ∧ d.formedB = formedB m := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fa, fb, _⟩ := h.1
      exact ⟨fa, fb⟩
    refine ⟨?_, ?_, fun j _ => hER j⟩
    · intro j hj
      have hj' : directStateEquiv D drop m hd j ∈ d.formedA := by
        rw [hfab.1]; exact (direct_formedA_iff D drop m hd j).mp hj
      have hl := h.2.2.1.1 (directStateEquiv D drop m hd j) hj'
      have hmem : quantum (install D drop m) j ∈ Set.range d.qA :=
        ⟨directStateEquiv D drop m hd j, congrFun (rf_matchedQ m d h.1) (directStateEquiv D drop m hd j)⟩
      have heq : (⟨quantum (install D drop m) j, hmem⟩ : Set.range d.qA) =
          ⟨d.qA (directStateEquiv D drop m hd j), directStateEquiv D drop m hd j, rfl⟩ :=
        Subtype.ext (congrFun (rf_matchedQ m d h.1) (directStateEquiv D drop m hd j)).symm
      change (directStateEquiv D drop m hd).symm (d.liftA ⟨quantum (install D drop m) j, hmem⟩) = j
      rw [heq]
      change (directStateEquiv D drop m hd).symm (d.EA (directStateEquiv D drop m hd j)) = j
      rw [hl, Equiv.symm_apply_apply]
    · intro j hj
      have hj' : directStateEquiv D drop m hd j ∈ d.formedB := by
        rw [hfab.2]; exact (direct_formedB_iff D drop m hd j).mp hj
      have hl := h.2.2.1.2.1 (directStateEquiv D drop m hd j) hj'
      have hmem : geometry (install D drop m) j ∈ Set.range d.qB :=
        ⟨directStateEquiv D drop m hd j, congrFun (rf_matchedG m d h.1) (directStateEquiv D drop m hd j)⟩
      have heq : (⟨geometry (install D drop m) j, hmem⟩ : Set.range d.qB) =
          ⟨d.qB (directStateEquiv D drop m hd j), directStateEquiv D drop m hd j, rfl⟩ :=
        Subtype.ext (congrFun (rf_matchedG m d h.1) (directStateEquiv D drop m hd j)).symm
      change (directStateEquiv D drop m hd).symm (d.liftB ⟨geometry (install D drop m) j, hmem⟩) = j
      rw [heq]
      change (directStateEquiv D drop m hd).symm (d.EB (directStateEquiv D drop m hd j)) = j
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

private theorem direct_recognized (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m) :
    (RecognizesQuantum m → RecognizesQuantum (install D drop m)) ∧
    (RecognizesGeometry m → RecognizesGeometry (install D drop m)) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun t => f (fun i => t (directMenuIdx D drop m i)), fun j => ?_⟩
    have ht : (fun i => queryValue (install D drop m) ((install D drop m).menu.get (directMenuIdx D drop m i)) j) =
        fun i => queryValue m (m.menu.get i) (directStateEquiv D drop m hd j) := by
      funext i
      rw [direct_menu_get, direct_query_val]
    dsimp only
    rw [ht]
    exact hf (directStateEquiv D drop m hd j)
  · rintro ⟨f, hf⟩
    refine ⟨fun t => f (fun i => t (directMenuIdx D drop m i)), fun j => ?_⟩
    have ht : (fun i => queryValue (install D drop m) ((install D drop m).menu.get (directMenuIdx D drop m i)) j) =
        fun i => queryValue m (m.menu.get i) (directStateEquiv D drop m hd j) := by
      funext i
      rw [direct_menu_get, direct_query_val]
    dsimp only
    rw [ht]
    exact hf (directStateEquiv D drop m hd j)

theorem install_shadowQ (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m) (h : ShadowQPredicate m) :
    ShadowQPredicate (install D drop m) := by
  obtain ⟨⟨factor, hfactor⟩, ⟨d, hdlaw⟩, hdyn, rq, rg, _⟩ := h
  let e := directStateEquiv D drop m hd
  let back : Set.range (quantum (install D drop m)) → Set.range (quantum m) :=
    fun a => ⟨a.val, by obtain ⟨j, hj⟩ := a.property; exact ⟨e j, hj⟩⟩
  refine ⟨⟨fun q => factor (back q), fun j => hfactor (e j)⟩,
    ⟨directPackage D drop m hd d hdlaw.1, direct_baseLawful D drop m hd d hdlaw⟩,
    fun u v => ?_, (direct_recognized D drop m hd).1 rq, (direct_recognized D drop m hd).2 rg,
    fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩⟩
  obtain ⟨f, hf⟩ := hdyn u v
  exact ⟨fun q => f (back q), fun j => hf (e j)⟩

theorem install_shadowG (D : FrozenCarrier.DirectPrimitive) (drop : Bool)
    (m : Model) (hd : Transfer D drop m) (h : ShadowGPredicate m) :
    ShadowGPredicate (install D drop m) := by
  obtain ⟨⟨factor, hfactor⟩, ⟨d, hdlaw⟩, hdyn, rq, rg, _⟩ := h
  let e := directStateEquiv D drop m hd
  let back : Set.range (geometry (install D drop m)) → Set.range (geometry m) :=
    fun a => ⟨a.val, by obtain ⟨j, hj⟩ := a.property; exact ⟨e j, hj⟩⟩
  refine ⟨⟨fun g => factor (back g), fun j => hfactor (e j)⟩,
    ⟨directPackage D drop m hd d hdlaw.1, direct_baseLawful D drop m hd d hdlaw⟩,
    fun u v => ?_, (direct_recognized D drop m hd).1 rq, (direct_recognized D drop m hd).2 rg,
    fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩⟩
  obtain ⟨f, hf⟩ := hdyn u v
  exact ⟨fun g => f (back g), fun j => hf (e j)⟩

/-- Replacing a nonempty native word by a single direct interaction
preserves the JOIN proof, including arbitrary mixed assays. -/
theorem install_join (D : FrozenCarrier.DirectPrimitive) (m : Model)
    (hAll : FullTransfer D true m) (hlen : 0 < m.core.word.length) (hj : JoinPredicate m) :
    JoinPredicate (install D true m) := by
  obtain ⟨shared, assay, d, matching, refinement, _, program, probe, sources, preparationCost,
    _, _, unit, ⟨debit, _⟩, rq, rg, _, cert⟩ := hj
  let drop := true
  have hd : Transfer D drop m := fun p _ => hAll p
  let n := install D drop m
  let e := directStateEquiv D drop m hd
  let assay' : Assay n := ⟨assay.entries.map (fun p => (directMenuIdx D drop m p.1, p.2))⟩
  have hassayVal (j : State n) : assayValue n assay' j = assayValue m assay (e j) := by
    delta assayValue
    apply congrArg List.sum
    simp only [assay', List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro p _
    rw [direct_menu_get, direct_query_val]
  have hassayCost : assayCost n assay' ≤ assayCost m assay := by
    delta assayCost
    simp only [assay', List.map_map, Function.comp_def]
    apply Nat.add_le_add_left
    apply List.sum_le_sum
    intro entry _
    rw [direct_menu_get]
    cases m.menu.get entry.1 with
    | order E => exact le_rfl
    | native E =>
      change 2 + 0 + 1 ≤ 2 + m.core.word.length + (if m.core.direct.isSome then 1 else 0)
      omega
  have hformedR : d.package.formedR = Set.univ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fr, _⟩ := matching
    exact fr
  have hlaw := direct_baseLawful D drop m hd d.package ⟨matching, cert.1.1, cert.1.2.1, cert.1.2.2.1,
    cert.1.2.2.2.1, cert.1.2.2.2.2.2.2.2.1, fun j => by
      have hER := cert.1.2.1.2.2 j (by rw [hformedR]; trivial)
      rw [hER]; exact ⟨rfl, rfl⟩⟩
  let pkg' := directPackage D drop m hd d.package matching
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
      apply distinct
      have hj := hobs (e.symm j)
      have hk := hobs (e.symm k)
      rw [Equiv.apply_symm_apply] at hj hk
      exact hj.symm.trans ((hf (e.symm j)).trans ((hf (e.symm k)).symm.trans hk))
    · have old := cert.2.2.1
      rw [sources, rf_matchedQ m d.package matching, rf_matchedG m d.package matching] at old
      have hprepEq (a0 : QuantumSeed n) (b0 : GeometrySeed n) (u0 : Unit) :
          e ((sourcePlan n).prepare a0 b0 u0) = (sourcePlan m).prepare a0 b0 u0 := by
        apply Subtype.ext
        exact full_jointReadout D drop m hAll ⟨a0.1.val, b0.val, a0.2.val.val, a0.2.val.property⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        obtain ⟨⟨a0, b0, u0⟩, hprep⟩ := old.1 (e j)
        refine ⟨(a0, b0, u0), Subtype.ext ?_⟩
        exact (full_jointReadout D drop m hAll ⟨a0.1.val, b0.val, a0.2.val.val, a0.2.val.property⟩).trans
          (congrArg Subtype.val hprep)
      · intro a0 b0 u0
        have h1 := old.2.1 a0 b0 u0
        have hread : (sourcePlan n).readA a0 = (sourcePlan m).readA a0 := by
          apply Prod.ext
          · exact congrArg partialTraceRight
              (congrArg Prod.fst (full_jointReadout D drop m hAll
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
            have hnat : (FrozenCarrier.nativeOutput (directCore D drop m.core) (toDirectPrep D drop pref)).matrix =
                (FrozenCarrier.nativeOutput m.core pref).matrix :=
              congrArg Prod.fst (full_jointReadout D drop m hAll pref)
            cases hb : m.core.background with
            | qft => simp only [sourcePlan, FrozenCarrier.geometryParent, FrozenCarrier.gravityParent, n, install, directCore, hb]
            | _ =>
              simp only [sourcePlan, FrozenCarrier.geometryParent, FrozenCarrier.gravityParent, n, install, directCore, hb]
              apply congrArg Sum.inl; funext i
              change (partialTraceRight ((FrozenCarrier.nativeOutput (directCore D drop m.core) (toDirectPrep D drop pref)).matrix.submatrix _ _) i i).re =
                (partialTraceRight ((FrozenCarrier.nativeOutput m.core pref).matrix.submatrix _ _) i i).re
              rw [hnat]
          · rfl
        rw [hread]
        exact (congrArg (geometry m) (hprepEq a0 b0 u0)).trans h1
    · refine ⟨cert.2.2.2.1, fun _ => ⟨?_, ?_⟩⟩
      · change d.preparationCost + 0 + (assayCost n assay' - 1) ≤ assayCost n assay'
        rw [preparationCost]
        unfold assayCost
        omega
      · change assayCost n assay' ≤ m.capacity
        exact hassayCost.trans (by simpa using Fintype.card_le_of_injective debit debit.injective)
  exact ⟨shared, assay', d', hlaw.1, rfl, rfl, fun _ => rfl, rfl, rfl,
    preparationCost, rfl, fun _ => ⟨rfl, rfl⟩, unit,
    ⟨(Fin.castLEEmb hassayCost).trans debit, trivial⟩,
    (direct_recognized D drop m hd).1 rq, (direct_recognized D drop m hd).2 rg,
    fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩, hcert'⟩

end SixBirdsQGGR.Verdict.Completion.RealDirect
end
