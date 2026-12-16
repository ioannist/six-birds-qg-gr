import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.OriginalCQPositiveRowSet
import SixBirdsQGGR.Verdict.OriginalFifthRowSet
import SixBirdsQGGR.Verdict.OriginalPositiveRowReturn
import SixBirdsQGGR.Verdict.SharedShadowQHeadline
import SixBirdsQGGR.Verdict.OriginalCoverage

/-! Universal row/model transports and the remaining base-box witnesses for
V2.V.ROWS in the unchanged frozen ConcreteSemantics universe.

1. `resetForce` transports any compatible model across all 9 `(med, hybrid)`
   coordinates and all 5 comparators while preserving `JoinPredicate`,
   `ShadowQPredicate`, `ShadowGPredicate`, `BaseLawful`, and
   `refinementFamily.Within`.
2. `attachDirectId` attaches an identity direct gate to any `.quantum` model,
   transporting `JoinPredicate`, `ShadowQPredicate`, and `ShadowGPredicate`
   into all `r.mechanism = .direct` rows.
3. `direct_foreclosure` proves `ForeclosurePredicate r` for every row with
   `r.mechanism = .direct` (405 of the 1,215 rows).
4. Explicit witnesses close the `(gie = .neg, order = .pos)` base box
   (`.join`, `.shadowQ`, `.shadowG`) and the `.direct`/`.unresolved`
   `(gie = .pos, order = .pos)` `.shadowG` witness, plus a `.quantum`
   `(gie = .neg, order = .neg)` `.shadowQ` witness for `.direct`.
5. `headline_shadowG_transport` reduces `.shadowG` membership on all 45 rows
   with `r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos` to the
   single row `OriginalDisjointControl.row .gpt`. -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 400000
set_option maxRecDepth 1200
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.RowTransports
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

/-! ### Section 1: Monotonicity and direct-mechanism foreclosure -/

def TriLe (a b : Tri) : Prop := a = b ∨ b = .unknown
def MechLe (a b : Mechanism) : Prop := a = b ∨ b = .unresolved

theorem thresholdCompatible_mono {a b : Tri} (h : TriLe a b) {x t e : ℝ}
    (hx : thresholdCompatible a x t e) : thresholdCompatible b x t e := by
  rcases h with rfl | rfl
  · exact hx
  · trivial

theorem temporalCompatible_mono {a b : Tri} (h : TriLe a b) {m : Model}
    (hx : temporalCompatible a m) : temporalCompatible b m := by
  rcases h with rfl | rfl
  · exact hx
  · trivial

theorem compat_of_mono {r r' : Row} {m : Model}
    (hmed : TriLe r.med r'.med)
    (hmech : MechLe r.mechanism r'.mechanism)
    (hgie : TriLe r.gie r'.gie)
    (horder : TriLe r.order r'.order)
    (hhybrid : TriLe r.hybrid r'.hybrid)
    (hm : m ∈ B r) : m ∈ B r' := by
  obtain ⟨hadm, ⟨⟨hmk, hsep⟩, hnewt, hgen, htemp, hhyb⟩, hobs⟩ := hm
  refine ⟨hadm, ⟨⟨?_, ?_⟩, hnewt, hgen, ?_, ?_⟩,
    thresholdCompatible_mono hmed hobs.1,
    thresholdCompatible_mono hgie hobs.2.1,
    temporalCompatible_mono horder hobs.2.2.1,
    thresholdCompatible_mono hhybrid hobs.2.2.2⟩
  · rcases hmech with hEq | hUn
    · rw [← hEq]; exact hmk
    · rw [hUn]; trivial
  · intro hseq
    rcases hmech with hEq | hUn
    · exact hsep (hEq.trans hseq)
    · rw [hUn] at hseq; cases hseq
  · intro htk
    rcases horder with hEq | hUn
    · exact htemp (by unfold temporalKnown at htk ⊢; rw [hEq]; exact htk)
    · exact (htk hUn).elim
  · intro hhk
    rcases hhybrid with hEq | hUn
    · exact hhyb (by unfold hybridKnown at hhk ⊢; rw [hEq]; exact hhk)
    · exact (hhk hUn).elim

/-- Every row with `r.mechanism = .direct` satisfies `ForeclosurePredicate r`
because every member of `refinementFamily` requires `m.core.direct = none`. -/
theorem direct_foreclosure (r : Row) (hd : r.mechanism = .direct) :
    ForeclosurePredicate r := by
  have h : ∀ c, refinementFamily.Within c → ¬ LawfulCompatible r c := by
    intro c hc hlaw
    have hnone : c.core.direct = none := hc.1.1
    have hsome : ∃ d, c.core.direct = some d := by
      have hs := hlaw.1.2.1.1.1
      simpa only [FrozenCarrier.mechanismCompatible, hd] using hs
    rcases hsome with ⟨d, hd'⟩
    rw [hnone] at hd'
    cases hd'
  exact ⟨fun ⟨c, hc, hlaw⟩ => h c hc hlaw, h⟩

/-! ### Section 2: General `(force, spectral)` reset transport -/

def resetForce (m : Model) (u : ℝ) (spec : SpectralSource) : Model :=
  {m with
    force := {PositivePackage.Physics.force with forceUnit := u}
    duration := fun c => m.force.coupling * m.duration c
    spectral := spec}

private def setQ (m : Model) (q : QValue) : QValue :=
  (q.1, q.2.1, deltaD m.spectral)

private def setG (m : Model) (g : GValue m) : GValue m :=
  (g.1, g.2.1, m.force.potential, deltaN m.spectral)

private def reachedBack {J A C : Type} (old : J → A) (new : J → C) (reset : C → A)
    (h : ∀ j, reset (new j) = old j) (a : Set.range new) : Set.range old :=
  ⟨reset a.val, by
    obtain ⟨j, hj⟩ := a.property
    exact ⟨j, (h j).symm.trans (congrArg reset hj)⟩⟩

theorem resetForce_same_parent_fibres (m : Model) (u : ℝ) (spec : SpectralSource)
    (j k : State m) :
    (quantum (resetForce m u spec) j = quantum (resetForce m u spec) k ↔
      quantum m j = quantum m k) ∧
    (geometry (resetForce m u spec) j = geometry (resetForce m u spec) k ↔
      geometry m j = geometry m k) :=
  ⟨⟨congrArg (setQ m), congrArg (setQ (resetForce m u spec))⟩,
    ⟨congrArg (setG m), congrArg (setG (resetForce m u spec))⟩⟩

private theorem rf_matchedQ (m : Model) (d : Package m) (hm : Matching m d) :
    d.qA = quantum m := by
  simp only [PackageData.qA, hm.1, hm.2.2.1, Function.comp_id]

private theorem rf_matchedG (m : Model) (d : Package m) (hm : Matching m d) :
    d.qB = geometry m := by
  simp only [PackageData.qB, hm.2.1, hm.2.2.2.1, Function.comp_id]

private def rf_oldQ (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (hm : Matching m d) :
    Set.range (quantum (resetForce m u spec)) → Set.range d.qA :=
  reachedBack d.qA (quantum (resetForce m u spec)) (setQ m)
    (fun j => (congrFun (rf_matchedQ m d hm) j).symm)

private def rf_oldG (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (hm : Matching m d) :
    Set.range (geometry (resetForce m u spec)) → Set.range d.qB :=
  reachedBack d.qB (geometry (resetForce m u spec)) (setG m)
    (fun j => (congrFun (rf_matchedG m d hm) j).symm)

private def rf_package (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (hm : Matching m d) : Package (resetForce m u spec) :=
  let n := resetForce m u spec
  let liftQ := fun a => d.liftA (rf_oldQ m u spec d hm a)
  let liftG := fun a => d.liftB (rf_oldG m u spec d hm a)
  {d with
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
    routeWordA := [()]
    routeWordB := [()] }

private theorem rf_matched_action (m : Model) (d : Package m) (hm : Matching m d) (j : State m) :
    represented m (d.action () j) = dephaseObject m (represented m j) := by
  obtain ⟨_, _, _, _, hL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha⟩ := hm
  simpa only [PackageData.L, hL] using ha j

private theorem rf_matching (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (hm : Matching m d) : Matching (resetForce m u spec) (rf_package m u spec d hm) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rf_matched_action m d hm⟩

private theorem rf_sections (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (hm : Matching m d) (hs : d.Sections) : (rf_package m u spec d hm).Sections := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have old := hs.1 (rf_oldQ m u spec d hm a)
    rw [rf_matchedQ m d hm] at old
    obtain ⟨j, hj⟩ := a.property
    change quantum (resetForce m u spec) (d.liftA (rf_oldQ m u spec d hm a)) = a.val
    change quantum m (d.liftA (rf_oldQ m u spec d hm a)) = setQ m a.val at old
    rw [← hj] at old ⊢
    exact congrArg (setQ (resetForce m u spec)) old
  · intro a
    have old := hs.2.1 (rf_oldG m u spec d hm a)
    rw [rf_matchedG m d hm] at old
    obtain ⟨j, hj⟩ := a.property
    change geometry (resetForce m u spec) (d.liftB (rf_oldG m u spec d hm a)) = a.val
    change geometry m (d.liftB (rf_oldG m u spec d hm a)) = setG m a.val at old
    rw [← hj] at old ⊢
    exact congrArg (setG (resetForce m u spec)) old
  · intro r
    exact Classical.choose_spec r.property

private theorem rf_ER (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (hm : Matching m d) (j : State m) : (rf_package m u spec d hm).ER j = j :=
  Subtype.ext (Classical.choose_spec
    (show represented m j ∈ Set.range (represented m) from ⟨j, rfl⟩))

private theorem rf_formed (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (hm : Matching m d) (hf : d.Formed) : (rf_package m u spec d hm).Formed := by
  have formed : d.formedA = formedA m ∧ d.formedB = formedB m := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fa, fb, _⟩ := hm
    exact ⟨fa, fb⟩
  refine ⟨?_, ?_, fun j _ => rf_ER m u spec d hm j⟩
  · intro j hj
    change j ∈ formedA m at hj
    rw [← formed.1] at hj
    have lift : rf_oldQ m u spec d hm ⟨quantum (resetForce m u spec) j, j, rfl⟩ = ⟨d.qA j, j, rfl⟩ :=
      Subtype.ext (congrFun (rf_matchedQ m d hm) j).symm
    change d.liftA (rf_oldQ m u spec d hm ⟨quantum (resetForce m u spec) j, j, rfl⟩) = j
    rw [lift]
    exact hf.1 j hj
  · intro j hj
    change j ∈ formedB m at hj
    rw [← formed.2] at hj
    have lift : rf_oldG m u spec d hm ⟨geometry (resetForce m u spec) j, j, rfl⟩ = ⟨d.qB j, j, rfl⟩ :=
      Subtype.ext (congrFun (rf_matchedG m d hm) j).symm
    change d.liftB (rf_oldG m u spec d hm ⟨geometry (resetForce m u spec) j, j, rfl⟩) = j
    rw [lift]
    exact hf.2.1 j hj

private theorem rf_exact (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (hm : Matching m d) (hf : d.Formed) : (rf_package m u spec d hm).laws.Exact := by
  have formed := rf_formed m u spec d hm hf
  exact ⟨⟨fun _ => rfl, fun _ => rfl⟩,
    ⟨⟨formed.1, formed.2.1⟩,
      ⟨quantumObject_dephaseObject (resetForce m u spec),
        geometryObject_dephaseObject (resetForce m u spec)⟩,
      ⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨Sum.inl_injective, Sum.inr_injective, by intro a b h; cases h⟩,
      fun _ j => comparison_parent_return (resetForce m u spec) j⟩⟩

theorem resetForce_baseLawful (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (h : BaseLawful m d) : BaseLawful (resetForce m u spec) (rf_package m u spec d h.1) := by
  refine ⟨rf_matching m u spec d h.1, rf_sections m u spec d h.1 h.2.1,
    rf_formed m u spec d h.1 h.2.2.1, rf_exact m u spec d h.1 h.2.2.1,
    ⟨fun j => (rf_matched_action m d h.1 j).symm, fun j => (rf_matched_action m d h.1 j).symm⟩,
    h.2.2.2.2.2.1, ?_⟩
  intro j
  rw [rf_ER]
  exact ⟨rfl, rfl⟩

private def rf_resetFuture (m : Model) (v : QValue × GValue m) : QValue × GValue m :=
  (setQ m v.1, setG m v.2)

private theorem rf_recognized (m : Model) (u : ℝ) (spec : SpectralSource) :
    (RecognizesQuantum m → RecognizesQuantum (resetForce m u spec)) ∧
    (RecognizesGeometry m → RecognizesGeometry (resetForce m u spec)) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨setQ (resetForce m u spec) ∘ f, fun j => congrArg (setQ (resetForce m u spec)) (hf j)⟩
  · rintro ⟨f, hf⟩
    exact ⟨setG (resetForce m u spec) ∘ f, fun j => congrArg (setG (resetForce m u spec)) (hf j)⟩

theorem resetForce_shadowQ (m : Model) (u : ℝ) (spec : SpectralSource) (h : ShadowQPredicate m) :
    ShadowQPredicate (resetForce m u spec) := by
  obtain ⟨⟨factor, hfactor⟩, ⟨d, hd⟩, dynamics, rq, rg, prep⟩ := h
  let back := reachedBack (quantum m) (quantum (resetForce m u spec)) (setQ m) (fun _ => rfl)
  refine ⟨⟨fun q => setG (resetForce m u spec) (factor (back q)), ?_⟩,
    ⟨rf_package m u spec d hd.1, resetForce_baseLawful m u spec d hd⟩, ?_,
    (rf_recognized m u spec).1 rq, (rf_recognized m u spec).2 rg, prep⟩
  · intro j; exact congrArg (setG (resetForce m u spec)) (hfactor j)
  · intro w v
    obtain ⟨f, hf⟩ := dynamics w v
    exact ⟨fun q => rf_resetFuture (resetForce m u spec) (f (back q)),
      fun j => congrArg (rf_resetFuture (resetForce m u spec)) (hf j)⟩

theorem resetForce_shadowG (m : Model) (u : ℝ) (spec : SpectralSource) (h : ShadowGPredicate m) :
    ShadowGPredicate (resetForce m u spec) := by
  obtain ⟨⟨factor, hfactor⟩, ⟨d, hd⟩, dynamics, rq, rg, prep⟩ := h
  let back := reachedBack (geometry m) (geometry (resetForce m u spec)) (setG m) (fun _ => rfl)
  refine ⟨⟨fun g => setQ (resetForce m u spec) (factor (back g)), ?_⟩,
    ⟨rf_package m u spec d hd.1, resetForce_baseLawful m u spec d hd⟩, ?_,
    (rf_recognized m u spec).1 rq, (rf_recognized m u spec).2 rg, prep⟩
  · intro j; exact congrArg (setQ (resetForce m u spec)) (hfactor j)
  · intro w v
    obtain ⟨f, hf⟩ := dynamics w v
    exact ⟨fun g => rf_resetFuture (resetForce m u spec) (f (back g)),
      fun j => congrArg (rf_resetFuture (resetForce m u spec)) (hf j)⟩

private theorem rf_packageJoin (m : Model) (u : ℝ) (spec : SpectralSource) (d : Package m)
    (hm : Matching m d) (h : d.PackageJoin) : (rf_package m u spec d hm).PackageJoin := by
  have sections := rf_sections m u spec d hm h.1
  have formed := rf_formed m u spec d hm h.2.1
  have exactLaws := rf_exact m u spec d hm h.2.1
  have siblings := h.2.2.2.2.1
  rw [rf_matchedQ m d hm, rf_matchedG m d hm, siblings_iff_opposite_splits] at siblings
  obtain ⟨⟨j, k, hq, hg⟩, ⟨l, r, hg', hq'⟩⟩ := siblings
  refine ⟨sections, formed, exactLaws,
    ⟨fun j => (rf_matched_action m d hm j).symm, fun j => (rf_matched_action m d hm j).symm⟩, ?_,
    ⟨sections.1, sections.2.1⟩, ⟨formed.1, formed.2.1⟩, h.2.2.2.2.2.2.2.1,
    (rf_package m u spec d hm).laws.commonRefinement_of_squares exactLaws.1⟩
  apply (siblings_iff_opposite_splits _ _).mpr
  exact ⟨⟨j, k, (resetForce_same_parent_fibres m u spec j k).1.mpr hq,
      fun e => hg ((resetForce_same_parent_fibres m u spec j k).2.mp e)⟩,
    ⟨l, r, (resetForce_same_parent_fibres m u spec l r).2.mpr hg',
      fun e => hq' ((resetForce_same_parent_fibres m u spec l r).1.mp e)⟩⟩

theorem resetForce_join (m : Model) (u : ℝ) (spec : SpectralSource) (h : JoinPredicate m) :
    JoinPredicate (resetForce m u spec) := by
  obtain ⟨shared, assay, d, matching, refinement, schedule, program, probe, sources,
    preparationCost, readoutCost, paid, unit, debit, rq, rg, prep, cert⟩ := h
  cases assay with
  | mk entries =>
    let next : StrictData (resetForce m u spec) := {
      package := rf_package m u spec d.package matching
      namedRefinement := d.namedRefinement
      schedule := d.schedule
      program := d.program
      probe := d.probe
      sources := sourcePlan (resetForce m u spec)
      preparationCost := d.preparationCost
      readoutCost := d.readoutCost
      unitCost := d.unitCost
      paid := d.paid
      allowance := d.allowance
      costUnit := d.costUnit }
    have hcert : next.Certificate := by
      refine ⟨rf_packageJoin m u spec d.package matching cert.1,
        ⟨?_, ?_, cert.2.1.2.2.1, cert.2.1.2.2.2⟩, ?_, cert.2.2.2⟩
      · change CommonRefinement (quantum (resetForce m u spec)) (geometry (resetForce m u spec)) d.namedRefinement
        rw [refinement]
        exact ⟨pair (quantumObject (resetForce m u spec)) (geometryObject (resetForce m u spec)),
          fun j => Prod.ext (comparison_parent_return (resetForce m u spec) j).1
            (comparison_parent_return (resetForce m u spec) j).2⟩
      · have old := cert.2.1.2.1
        rw [strict_iff_pair_split, rf_matchedQ m d.package matching, rf_matchedG m d.package matching] at old
        obtain ⟨j, k, eq, distinct⟩ := old
        apply (strict_iff_pair_split _ _ _).mpr
        exact ⟨j, k, Prod.ext
          ((resetForce_same_parent_fibres m u spec j k).1.mpr (congrArg Prod.fst eq))
          ((resetForce_same_parent_fibres m u spec j k).2.mpr (congrArg Prod.snd eq)), distinct⟩
      · have old := cert.2.2.1
        rw [sources, rf_matchedQ m d.package matching, rf_matchedG m d.package matching] at old
        exact ⟨old.1,
          fun a b w => congrArg (setQ (resetForce m u spec)) (old.2.1 a b w),
          fun a b w => congrArg (setG (resetForce m u spec)) (old.2.2 a b w)⟩
    exact ⟨shared, ⟨entries⟩, next, rf_matching m u spec d.package matching,
      refinement, schedule, program, probe, rfl, preparationCost, readoutCost, paid, unit, debit,
      (rf_recognized m u spec).1 rq, (rf_recognized m u spec).2 rg, prep, hcert⟩

theorem resetForce_within (m : Model) (u : ℝ) (spec : SpectralSource)
    (h : refinementFamily.Within m) : refinementFamily.Within (resetForce m u spec) := h

theorem resetForce_generatorLaw (m : Model) (u : ℝ) (spec : SpectralSource)
    (hN : NewtonSourceLaw m.force) (hG : GeneratorLaw m) :
    GeneratorLaw (resetForce m u spec) := by
  intro c
  obtain ⟨hherm, hdur, hgrav, hloc⟩ := hG c
  refine ⟨hherm, mul_nonneg hN.1 hdur, ?_, hloc⟩
  intro hg
  have h1 := hgrav hg
  change m.core.alphabet.operation c =
    NormedSpace.exp ((-Complex.I * ((PositivePackage.Physics.force.coupling : ℂ) *
      ((m.force.coupling * m.duration c : ℝ) : ℂ))) • m.generator c)
  rw [h1]
  congr 2
  have hc1 : PositivePackage.Physics.force.coupling = 1 := rfl
  rw [hc1]
  push_cast
  ring

theorem resetForce_forceSignal (m : Model) (u : ℝ) (spec : SpectralSource) :
    forceSignal (resetForce m u spec) = 1 / u := by
  have h1 : forceSignal PositivePackage.Physics.model = 1 := PositivePackage.Physics.actual_force_signal
  change |deriv PositivePackage.Physics.force.potential PositivePackage.Physics.force.separation| / u = 1 / u
  change |deriv PositivePackage.Physics.force.potential PositivePackage.Physics.force.separation| / 1 = 1 at h1
  rw [div_one] at h1
  rw [h1]

theorem resetForce_newton (u : ℝ) (hu : 0 < u) :
    NewtonSourceLaw {PositivePackage.Physics.force with forceUnit := u} := by
  obtain ⟨hc, ha, hb, hs, _, hp⟩ := PositivePackage.Physics.actual_newton
  exact ⟨hc, ha, hb, hs, hu, hp⟩

/-- Transport ANY compatible model to any desired `(med, hybrid, comparator)`
while keeping `(mechanism, gie, order)` unchanged. -/
theorem resetForce_compatible (r : Row) (m : Model) (hm : m ∈ B r)
    (med' hybrid' : Tri) (comp' : Comparator) :
    let u : ℝ := if med' = .neg then 100 else 1
    let spec : SpectralSource :=
      if hybrid' = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral
    resetForce m u spec ∈ B {r with med := med', hybrid := hybrid', comparator := comp'} := by
  dsimp only
  let u : ℝ := if med' = .neg then 100 else 1
  let spec : SpectralSource :=
    if hybrid' = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral
  have hu : 0 < u := by
    change 0 < (if med' = .neg then (100 : ℝ) else 1)
    split_ifs <;> norm_num
  obtain ⟨hadm, ⟨hstruct, hnewt, hgen, htemp, _⟩, _, hgie, hord, _⟩ := hm
  refine ⟨hadm, ⟨hstruct, resetForce_newton u hu,
    resetForce_generatorLaw m u spec hnewt hgen, htemp, ?_⟩, ?_, hgie, hord, ?_⟩
  · intro _
    cases hybrid' with
    | pos => exact ⟨OriginalNoiseAlternative.Noise.actual_spectral_law, rfl, rfl, trivial⟩
    | neg => exact ⟨OriginalNullWitness.actual_spectral_law, rfl, rfl, trivial⟩
    | unknown => exact ⟨OriginalNullWitness.actual_spectral_law, rfl, rfl, trivial⟩
  · have hfs := resetForce_forceSignal m u spec
    cases med' with
    | pos =>
      change (1/40 : ℝ) + 1/1000 < forceSignal (resetForce m u spec)
      rw [hfs]; simp [u]; norm_num
    | neg =>
      change forceSignal (resetForce m u spec) + (1/1000 : ℝ) ≤ 1/40
      rw [hfs]; simp [u]; norm_num
    | unknown => trivial
  · cases hybrid' with
    | pos =>
      simpa only [spec, ite_true] using OriginalNoiseAlternative.Noise.actual_CQ_positive
    | neg =>
      change predictedPSD spec HybridSpectralTest.testedFrequency +
        HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold ≤
          HybridSpectralTest.psdThreshold
      simp only [spec, show (Tri.neg : Tri) ≠ .pos by decide, ite_false,
        OriginalNullWitness.spectral_signal_zero]
      change (0 : ℝ) + (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
      norm_num
    | unknown => trivial

/-! ### Section 3: Identity direct-edge attachment for `.quantum` models -/

def idDirect : FrozenCarrier.DirectPrimitive := ⟨1, by simp [IsEncoding]⟩

def directCore (T : FrozenCarrier.Theory) : FrozenCarrier.Theory :=
  {T with direct := some idDirect}

def toDirectPrep {T : FrozenCarrier.Theory} (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.Preparation (directCore T) :=
  ⟨p.matter, p.mediator, p.target, p.target_normalized⟩

def fromDirectPrep {T : FrozenCarrier.Theory} (p : FrozenCarrier.Preparation (directCore T)) :
    FrozenCarrier.Preparation T :=
  ⟨p.matter, p.mediator, p.target, p.target_normalized⟩

def toDirectQuery {T : FrozenCarrier.Theory} : Query T → Query (directCore T)
  | .native E => .native E
  | .order E => .order E

def attachDirectId (m : Model) : Model where
  core := directCore m.core
  point := toDirectPrep m.point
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
  menu := m.menu.map toDirectQuery
  capacity := m.capacity

theorem direct_directInput (T : FrozenCarrier.Theory) (hd : T.direct = none)
    (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.directInput (directCore T) (toDirectPrep p) = FrozenCarrier.directInput T p := by
  simp only [FrozenCarrier.directInput, directCore, hd, idDirect, FrozenCarrier.initial]
  congr 1
  cases hp : p.matter with
  | mk mat pos tr =>
    simp only [toDirectPrep, hp, Density.encode, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

theorem direct_jointReadout (T : FrozenCarrier.Theory) (hd : T.direct = none)
    (p : FrozenCarrier.Preparation T) :
    FrozenCarrier.jointReadout (directCore T) (toDirectPrep p) = FrozenCarrier.jointReadout T p := by
  apply Prod.ext
  · change (ProcessEmbedding.nativeState T.alphabet T.word
        (FrozenCarrier.directInput (directCore T) (toDirectPrep p))).matrix =
      (ProcessEmbedding.nativeState T.alphabet T.word (FrozenCarrier.directInput T p)).matrix
    rw [direct_directInput T hd p]
  · rfl

theorem direct_allowed_iff (m : Model) (p : FrozenCarrier.Preparation m.core) :
    allowed (attachDirectId m) (toDirectPrep p) ↔ allowed m p := Iff.rfl

def directPrepEquiv (m : Model) : Preparation (attachDirectId m) ≃ Preparation m where
  toFun p := ⟨fromDirectPrep p.val, p.property⟩
  invFun p := ⟨toDirectPrep p.val, p.property⟩
  left_inv p := by rcases p with ⟨⟨_, _, _, _⟩, _⟩; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _, _⟩, _⟩; rfl

def directStateEquiv (m : Model) (hd : m.core.direct = none) :
    State (attachDirectId m) ≃ State m where
  toFun j := ⟨j.val, by
    obtain ⟨p, hp⟩ := j.property
    refine ⟨directPrepEquiv m p, ?_⟩
    have h1 := direct_jointReadout m.core hd (fromDirectPrep p.val)
    exact h1.symm.trans hp⟩
  invFun j := ⟨j.val, by
    obtain ⟨p, hp⟩ := j.property
    refine ⟨(directPrepEquiv m).symm p, ?_⟩
    exact (direct_jointReadout m.core hd p.val).trans hp⟩
  left_inv j := Subtype.ext rfl
  right_inv j := Subtype.ext rfl

private theorem direct_menu_length (m : Model) : (attachDirectId m).menu.length = m.menu.length :=
  List.length_map toDirectQuery

private def directMenuIdx (m : Model) (i : Fin m.menu.length) :
    Fin (attachDirectId m).menu.length :=
  ⟨i.val, by rw [direct_menu_length]; exact i.isLt⟩

private theorem direct_menu_get (m : Model) (i : Fin m.menu.length) :
    (attachDirectId m).menu.get (directMenuIdx m i) = toDirectQuery (m.menu.get i) := by
  change (m.menu.map toDirectQuery).get (directMenuIdx m i) = toDirectQuery (m.menu.get i)
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl

private theorem direct_query_val (m : Model) (hd : m.core.direct = none)
    (q : Query m.core) (j : State (attachDirectId m)) :
    queryValue (attachDirectId m) (toDirectQuery q) j = queryValue m q (directStateEquiv m hd j) := by
  cases q <;> rfl

theorem attachDirectId_compatible (r : Row) (m : Model) (hm : m ∈ B r)
    (hd : m.core.direct = none) (hq : m.core.background = .quantum) :
    attachDirectId m ∈ B {r with mechanism := .direct} := by
  obtain ⟨⟨_, hallow, hop, hmenu⟩, ⟨_, hnewt, hgen, htemp, hhyb⟩, hforce, hgie, hord, hcq⟩ := hm
  refine ⟨⟨?_, hallow, hop, ?_⟩, ⟨⟨⟨idDirect, rfl⟩, fun h => by cases h⟩, hnewt, hgen, htemp, hhyb⟩,
    hforce, ?_, hord, hcq⟩
  · change FrozenCarrier.retainedModelClass ⟨directCore m.core, toDirectPrep m.point⟩
    simp only [FrozenCarrier.retainedModelClass, directCore, hq]
  · intro q hqmem
    change q ∈ m.menu.map toDirectQuery at hqmem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hqmem
    have hl := hmenu old hold
    cases old <;> exact hl
  · have hnat : (FrozenCarrier.nativeOutput (directCore m.core) (toDirectPrep m.point)).matrix =
        (FrozenCarrier.nativeOutput m.core m.point).matrix :=
      congrArg Prod.fst (direct_jointReadout m.core hd m.point)
    have hmarg : (FrozenCarrier.nativeOutput (directCore m.core) (toDirectPrep m.point)).marginalRight.matrix =
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix :=
      congrArg partialTraceRight hnat
    change thresholdCompatible r.gie
      (negativity (Classification.partialTranspose
        (FrozenCarrier.nativeOutput (directCore m.core) (toDirectPrep m.point)).marginalRight.matrix))
      (1/100) (1/1000)
    rw [hmarg]
    exact hgie

private def directPackage (m : Model) (hd : m.core.direct = none) (d : Package m)
    (hm : Matching m d) : Package (attachDirectId m) :=
  let n := attachDirectId m
  let e := directStateEquiv m hd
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

private theorem direct_formedA_iff (m : Model) (hd : m.core.direct = none)
    (j : State (attachDirectId m)) :
    j ∈ formedA (attachDirectId m) ↔ directStateEquiv m hd j ∈ formedA m := by
  constructor
  · rintro ⟨p, href, hp⟩
    refine ⟨directPrepEquiv m p, href, Subtype.ext ?_⟩
    exact (direct_jointReadout m.core hd (fromDirectPrep p.val)).symm.trans (congrArg Subtype.val hp)
  · rintro ⟨p, href, hp⟩
    refine ⟨(directPrepEquiv m).symm p, href, Subtype.ext ?_⟩
    exact (direct_jointReadout m.core hd p.val).trans (congrArg Subtype.val hp)

private theorem direct_formedB_iff (m : Model) (hd : m.core.direct = none)
    (j : State (attachDirectId m)) :
    j ∈ formedB (attachDirectId m) ↔ directStateEquiv m hd j ∈ formedB m := by
  constructor
  · rintro ⟨p, hmat, htar, hdiag, hp⟩
    refine ⟨directPrepEquiv m p, hmat, htar, hdiag, Subtype.ext ?_⟩
    exact (direct_jointReadout m.core hd (fromDirectPrep p.val)).symm.trans (congrArg Subtype.val hp)
  · rintro ⟨p, hmat, htar, hdiag, hp⟩
    refine ⟨(directPrepEquiv m).symm p, hmat, htar, hdiag, Subtype.ext ?_⟩
    exact (direct_jointReadout m.core hd p.val).trans (congrArg Subtype.val hp)

private theorem direct_baseLawful (m : Model) (hd : m.core.direct = none) (d : Package m)
    (h : BaseLawful m d) : BaseLawful (attachDirectId m) (directPackage m hd d h.1) := by
  have hact (j : State (attachDirectId m)) :
      represented (attachDirectId m) ((directPackage m hd d h.1).action () j) =
        dephaseObject (attachDirectId m) (represented (attachDirectId m) j) :=
    rf_matched_action m d h.1 (directStateEquiv m hd j)
  have hER (j : State (attachDirectId m)) : (directPackage m hd d h.1).ER j = j :=
    Subtype.ext (Classical.choose_spec
      (show represented (attachDirectId m) j ∈ Set.range (represented (attachDirectId m)) from ⟨j, rfl⟩))
  have hsec : (directPackage m hd d h.1).Sections := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      have hs := h.2.1.1 ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨directStateEquiv m hd j, (congrFun (rf_matchedQ m d h.1) _).trans hj⟩⟩
      exact (congrFun (rf_matchedQ m d h.1) _).symm.trans hs
    · intro a
      have hs := h.2.1.2.1 ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨directStateEquiv m hd j, (congrFun (rf_matchedG m d h.1) _).trans hj⟩⟩
      exact (congrFun (rf_matchedG m d h.1) _).symm.trans hs
    · intro r; exact Classical.choose_spec r.property
  have hform : (directPackage m hd d h.1).Formed := by
    have hfab : d.formedA = formedA m ∧ d.formedB = formedB m := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fa, fb, _⟩ := h.1
      exact ⟨fa, fb⟩
    refine ⟨?_, ?_, fun j _ => hER j⟩
    · intro j hj
      have hj' : directStateEquiv m hd j ∈ d.formedA := by
        rw [hfab.1]; exact (direct_formedA_iff m hd j).mp hj
      have hl := h.2.2.1.1 (directStateEquiv m hd j) hj'
      have hmem : quantum (attachDirectId m) j ∈ Set.range d.qA :=
        ⟨directStateEquiv m hd j, congrFun (rf_matchedQ m d h.1) (directStateEquiv m hd j)⟩
      have heq : (⟨quantum (attachDirectId m) j, hmem⟩ : Set.range d.qA) =
          ⟨d.qA (directStateEquiv m hd j), directStateEquiv m hd j, rfl⟩ :=
        Subtype.ext (congrFun (rf_matchedQ m d h.1) (directStateEquiv m hd j)).symm
      change (directStateEquiv m hd).symm (d.liftA ⟨quantum (attachDirectId m) j, hmem⟩) = j
      rw [heq]
      change (directStateEquiv m hd).symm (d.EA (directStateEquiv m hd j)) = j
      rw [hl, Equiv.symm_apply_apply]
    · intro j hj
      have hj' : directStateEquiv m hd j ∈ d.formedB := by
        rw [hfab.2]; exact (direct_formedB_iff m hd j).mp hj
      have hl := h.2.2.1.2.1 (directStateEquiv m hd j) hj'
      have hmem : geometry (attachDirectId m) j ∈ Set.range d.qB :=
        ⟨directStateEquiv m hd j, congrFun (rf_matchedG m d h.1) (directStateEquiv m hd j)⟩
      have heq : (⟨geometry (attachDirectId m) j, hmem⟩ : Set.range d.qB) =
          ⟨d.qB (directStateEquiv m hd j), directStateEquiv m hd j, rfl⟩ :=
        Subtype.ext (congrFun (rf_matchedG m d h.1) (directStateEquiv m hd j)).symm
      change (directStateEquiv m hd).symm (d.liftB ⟨geometry (attachDirectId m) j, hmem⟩) = j
      rw [heq]
      change (directStateEquiv m hd).symm (d.EB (directStateEquiv m hd j)) = j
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

private theorem direct_recognized (m : Model) (hd : m.core.direct = none) :
    (RecognizesQuantum m → RecognizesQuantum (attachDirectId m)) ∧
    (RecognizesGeometry m → RecognizesGeometry (attachDirectId m)) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun t => f (fun i => t (directMenuIdx m i)), fun j => ?_⟩
    have ht : (fun i => queryValue (attachDirectId m) ((attachDirectId m).menu.get (directMenuIdx m i)) j) =
        fun i => queryValue m (m.menu.get i) (directStateEquiv m hd j) := by
      funext i
      rw [direct_menu_get, direct_query_val]
    dsimp only
    rw [ht]
    exact hf (directStateEquiv m hd j)
  · rintro ⟨f, hf⟩
    refine ⟨fun t => f (fun i => t (directMenuIdx m i)), fun j => ?_⟩
    have ht : (fun i => queryValue (attachDirectId m) ((attachDirectId m).menu.get (directMenuIdx m i)) j) =
        fun i => queryValue m (m.menu.get i) (directStateEquiv m hd j) := by
      funext i
      rw [direct_menu_get, direct_query_val]
    dsimp only
    rw [ht]
    exact hf (directStateEquiv m hd j)

theorem attachDirectId_shadowQ (m : Model) (hd : m.core.direct = none) (h : ShadowQPredicate m) :
    ShadowQPredicate (attachDirectId m) := by
  obtain ⟨⟨factor, hfactor⟩, ⟨d, hdlaw⟩, hdyn, rq, rg, _⟩ := h
  let e := directStateEquiv m hd
  let back : Set.range (quantum (attachDirectId m)) → Set.range (quantum m) :=
    fun a => ⟨a.val, by obtain ⟨j, hj⟩ := a.property; exact ⟨e j, hj⟩⟩
  refine ⟨⟨fun q => factor (back q), fun j => hfactor (e j)⟩,
    ⟨directPackage m hd d hdlaw.1, direct_baseLawful m hd d hdlaw⟩,
    fun u v => ?_, (direct_recognized m hd).1 rq, (direct_recognized m hd).2 rg,
    fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩⟩
  obtain ⟨f, hf⟩ := hdyn u v
  exact ⟨fun q => f (back q), fun j => hf (e j)⟩

theorem attachDirectId_shadowG (m : Model) (hd : m.core.direct = none) (h : ShadowGPredicate m) :
    ShadowGPredicate (attachDirectId m) := by
  obtain ⟨⟨factor, hfactor⟩, ⟨d, hdlaw⟩, hdyn, rq, rg, _⟩ := h
  let e := directStateEquiv m hd
  let back : Set.range (geometry (attachDirectId m)) → Set.range (geometry m) :=
    fun a => ⟨a.val, by obtain ⟨j, hj⟩ := a.property; exact ⟨e j, hj⟩⟩
  refine ⟨⟨fun g => factor (back g), fun j => hfactor (e j)⟩,
    ⟨directPackage m hd d hdlaw.1, direct_baseLawful m hd d hdlaw⟩,
    fun u v => ?_, (direct_recognized m hd).1 rq, (direct_recognized m hd).2 rg,
    fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩⟩
  obtain ⟨f, hf⟩ := hdyn u v
  exact ⟨fun g => f (back g), fun j => hf (e j)⟩

/-- Directly transport a concrete JOIN witness whose assay is known to use only
`.order` queries (covers `PositivePackage`, `OriginalFourthRowSet.joinModel`,
`OriginalTOPlusCore.model`, and `negPosJoinModel`). -/
theorem attachDirectId_join_concrete (m : Model) (hd : m.core.direct = none)
    (shared : SharedWordLaw m) (assay : Assay m) (d : StrictData m)
    (matching : Matching m d.package) (refinement : d.namedRefinement = comparison m)
    (schedule : d.schedule = ConcreteSemantics.schedule m) (program : ∀ s, d.program s = [])
    (probe : d.probe = assayValue m assay) (sources : d.sources = sourcePlan m)
    (preparationCost : d.preparationCost = 1) (readoutCost : d.readoutCost = assayCost m assay - 1)
    (paid : ∀ s, d.paid s = assayCost m assay ∧ d.allowance s = m.capacity)
    (unit : d.costUnit = "adopted apparatus invocations")
    (debit : ∃ _ : Fin (assayCost m assay) ↪ Fin m.capacity, True)
    (rq : RecognizesQuantum m) (rg : RecognizesGeometry m)
    (cert : d.Certificate)
    (horder : ∀ entry ∈ assay.entries, ∃ E, m.menu.get entry.1 = .order E) :
    JoinPredicate (attachDirectId m) := by
  let n := attachDirectId m
  let e := directStateEquiv m hd
  let assay' : Assay n := ⟨assay.entries.map (fun p => (directMenuIdx m p.1, p.2))⟩
  have hassayVal (j : State n) : assayValue n assay' j = assayValue m assay (e j) := by
    delta assayValue
    apply congrArg List.sum
    simp only [assay', List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro p _
    rw [direct_menu_get, direct_query_val]
  have hassayCost : assayCost n assay' = assayCost m assay := by
    delta assayCost
    apply congrArg (fun x => 1 + x)
    apply congrArg List.sum
    simp only [assay', List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro entry hentry
    obtain ⟨E, hE⟩ := horder entry hentry
    rw [direct_menu_get, hE]
    rfl
  have hformedR : d.package.formedR = Set.univ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fr, _⟩ := matching
    exact fr
  have hlaw := direct_baseLawful m hd d.package ⟨matching, cert.1.1, cert.1.2.1, cert.1.2.2.1,
    cert.1.2.2.2.1, cert.1.2.2.2.2.2.2.2.1, fun j => by
      have hER := cert.1.2.1.2.2 j (by rw [hformedR]; trivial)
      rw [hER]; exact ⟨rfl, rfl⟩⟩
  let pkg' := directPackage m hd d.package matching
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
      apply cert.2.1.2.2.2
      refine ⟨fun a => f ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨e.symm j, (congrFun schedule j).symm.trans hj⟩⟩, fun j => ?_⟩
      have h1 := hf (e.symm j)
      have h2 := hobs (e.symm j)
      rw [Equiv.apply_symm_apply] at h2
      exact h2.symm.trans (h1.trans (congrArg f (Subtype.ext (congrFun schedule j).symm)))
    · have old := cert.2.2.1
      rw [sources, rf_matchedQ m d.package matching, rf_matchedG m d.package matching] at old
      have hprepEq (a0 : QuantumSeed n) (b0 : GeometrySeed n) (u0 : Unit) :
          e ((sourcePlan n).prepare a0 b0 u0) = (sourcePlan m).prepare a0 b0 u0 := by
        apply Subtype.ext
        exact direct_jointReadout m.core hd ⟨a0.1.val, b0.val, a0.2.val.val, a0.2.val.property⟩
      refine ⟨?_, ?_, ?_⟩
      · intro j
        obtain ⟨⟨a0, b0, u0⟩, hprep⟩ := old.1 (e j)
        refine ⟨(a0, b0, u0), Subtype.ext ?_⟩
        exact (direct_jointReadout m.core hd ⟨a0.1.val, b0.val, a0.2.val.val, a0.2.val.property⟩).trans
          (congrArg Subtype.val hprep)
      · intro a0 b0 u0
        have h1 := old.2.1 a0 b0 u0
        have hread : (sourcePlan n).readA a0 = (sourcePlan m).readA a0 := by
          apply Prod.ext
          · exact congrArg partialTraceRight
              (congrArg Prod.fst (direct_jointReadout m.core hd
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
            have hnat : (FrozenCarrier.nativeOutput (directCore m.core) (toDirectPrep pref)).matrix =
                (FrozenCarrier.nativeOutput m.core pref).matrix :=
              congrArg Prod.fst (direct_jointReadout m.core hd pref)
            cases hb : m.core.background with
            | qft => simp only [sourcePlan, FrozenCarrier.geometryParent, FrozenCarrier.gravityParent, n, attachDirectId, directCore, hb]
            | _ =>
              simp only [sourcePlan, FrozenCarrier.geometryParent, FrozenCarrier.gravityParent, n, attachDirectId, directCore, hb]
              apply congrArg Sum.inl; funext i
              change (partialTraceRight ((FrozenCarrier.nativeOutput (directCore m.core) (toDirectPrep pref)).matrix.submatrix _ _) i i).re =
                (partialTraceRight ((FrozenCarrier.nativeOutput m.core pref).matrix.submatrix _ _) i i).re
              rw [hnat]
          · rfl
        rw [hread]
        exact (congrArg (geometry m) (hprepEq a0 b0 u0)).trans h1
    · obtain ⟨hunit, hbud⟩ := cert.2.2.2
      refine ⟨hunit, fun j => ?_⟩
      have hj := hbud (e j)
      have hcostEq : d'.cost (d'.schedule j) = d.cost (d.schedule (e j)) := by
        simp only [StrictPackageData.cost, d', program, List.map_nil, List.sum_nil,
          readoutCost, hassayCost]
      have hpaidEq : d'.paid (d'.schedule j) = d.paid (d.schedule (e j)) := by
        rw [(paid (d.schedule (e j))).1]; exact hassayCost
      have hallEq : d'.allowance (d'.schedule j) = d.allowance (d.schedule (e j)) := by
        rw [(paid (d.schedule (e j))).2]; rfl
      rw [hcostEq, hpaidEq, hallEq]
      exact hj
  exact ⟨shared, assay', d', hlaw.1, rfl, rfl, fun _ => rfl, rfl, rfl,
    preparationCost, rfl, fun _ => ⟨rfl, rfl⟩, unit,
    by rw [hassayCost]; exact debit,
    (direct_recognized m hd).1 rq, (direct_recognized m hd).2 rg,
    fun j => by obtain ⟨p, hp⟩ := j.property; exact ⟨p, Subtype.ext hp⟩, hcert'⟩

end SixBirdsQGGR.Verdict.RowTransports
end
