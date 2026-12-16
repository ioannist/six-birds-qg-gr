import SixBirdsQGGR.Verdict.OriginalFourthRowSet
import SixBirdsQGGR.Verdict.OriginalNoiseCoverage

/-! Uniform transport under the checked other-noise source, with the exact
supported labels of the original CQ-positive sequential row as its return. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 350000
set_option maxRecDepth 1000

namespace SixBirdsQGGR.Verdict.OriginalCQPositiveRowSet
open ConcreteSemantics Packages

def attachNoise (m : Model) : Model :=
  {m with spectral := OriginalNoiseAlternative.Noise.spectral}

private def setQ (m : Model) (q : QValue) : QValue :=
  (q.1, q.2.1, deltaD m.spectral)

private def setG (m : Model) (g : GValue m) : GValue m :=
  (g.1, g.2.1, g.2.2.1, deltaN m.spectral)

theorem same_parent_fibres (m : Model) (j k : State m) :
    (quantum (attachNoise m) j = quantum (attachNoise m) k ↔ quantum m j = quantum m k) ∧
    (geometry (attachNoise m) j = geometry (attachNoise m) k ↔ geometry m j = geometry m k) :=
  ⟨⟨congrArg (setQ m), congrArg (setQ (attachNoise m))⟩,
    ⟨congrArg (setG m), congrArg (setG (attachNoise m))⟩⟩

private def reachedBack {J A C : Type} (old : J → A) (new : J → C) (reset : C → A)
    (h : ∀ j, reset (new j) = old j) (a : Set.range new) : Set.range old :=
  ⟨reset a.val, by
    obtain ⟨j, hj⟩ := a.property
    exact ⟨j, (h j).symm.trans (congrArg reset hj)⟩⟩

private theorem matchedQ (m : Model) (d : Package m) (hm : Matching m d) :
    d.qA = quantum m := by
  simp only [PackageData.qA, hm.1, hm.2.2.1, Function.comp_id]

private theorem matchedG (m : Model) (d : Package m) (hm : Matching m d) :
    d.qB = geometry m := by
  simp only [PackageData.qB, hm.2.1, hm.2.2.2.1, Function.comp_id]

private def oldQ (m : Model) (d : Package m) (hm : Matching m d) :
    Set.range (quantum (attachNoise m)) → Set.range d.qA :=
  reachedBack d.qA (quantum (attachNoise m)) (setQ m) (fun j => (congrFun (matchedQ m d hm) j).symm)

private def oldG (m : Model) (d : Package m) (hm : Matching m d) :
    Set.range (geometry (attachNoise m)) → Set.range d.qB :=
  reachedBack d.qB (geometry (attachNoise m)) (setG m) (fun j => (congrFun (matchedG m d hm) j).symm)

private def transportedPackage (m : Model) (d : Package m) (hm : Matching m d) :
    Package (attachNoise m) :=
  let n := attachNoise m
  let liftQ := fun a => d.liftA (oldQ m d hm a)
  let liftG := fun a => d.liftB (oldG m d hm a)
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
      parentFormed := (∀ j ∈ formedA n, liftQ ⟨quantum n j,j,rfl⟩ = j) ∧
        (∀ j ∈ formedB n, liftG ⟨geometry n j,j,rfl⟩ = j)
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

private theorem matched_action (m : Model) (d : Package m) (hm : Matching m d) (j : State m) :
    represented m (d.action () j) = dephaseObject m (represented m j) := by
  obtain ⟨_, _, _, _, hL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha⟩ := hm
  simpa only [PackageData.L, hL] using ha j

private theorem package_matching (m : Model) (d : Package m) (hm : Matching m d) :
    Matching (attachNoise m) (transportedPackage m d hm) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,matched_action m d hm⟩

private theorem package_sections (m : Model) (d : Package m) (hm : Matching m d)
    (hs : d.Sections) : (transportedPackage m d hm).Sections := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have old := hs.1 (oldQ m d hm a)
    rw [matchedQ m d hm] at old
    obtain ⟨j, hj⟩ := a.property
    change quantum (attachNoise m) (d.liftA (oldQ m d hm a)) = a.val
    change quantum m (d.liftA (oldQ m d hm a)) = setQ m a.val at old
    rw [← hj] at old ⊢
    exact congrArg (setQ (attachNoise m)) old
  · intro a
    have old := hs.2.1 (oldG m d hm a)
    rw [matchedG m d hm] at old
    obtain ⟨j, hj⟩ := a.property
    change geometry (attachNoise m) (d.liftB (oldG m d hm a)) = a.val
    change geometry m (d.liftB (oldG m d hm a)) = setG m a.val at old
    rw [← hj] at old ⊢
    exact congrArg (setG (attachNoise m)) old
  · intro r
    exact Classical.choose_spec r.property

private theorem package_ER (m : Model) (d : Package m) (hm : Matching m d) (j : State m) :
    (transportedPackage m d hm).ER j = j :=
  Subtype.ext (Classical.choose_spec
    (show represented m j ∈ Set.range (represented m) from ⟨j,rfl⟩))

private theorem package_formed (m : Model) (d : Package m) (hm : Matching m d)
    (hf : d.Formed) : (transportedPackage m d hm).Formed := by
  have formed :
      d.formedA = formedA m ∧ d.formedB = formedB m := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fa, fb, _⟩ := hm
    exact ⟨fa, fb⟩
  refine ⟨?_, ?_, fun j _ => package_ER m d hm j⟩
  · intro j hj
    change j ∈ formedA m at hj
    rw [← formed.1] at hj
    have lift :
        oldQ m d hm ⟨quantum (attachNoise m) j,j,rfl⟩ = ⟨d.qA j,j,rfl⟩ :=
      Subtype.ext (congrFun (matchedQ m d hm) j).symm
    change d.liftA (oldQ m d hm ⟨quantum (attachNoise m) j,j,rfl⟩) = j
    rw [lift]
    exact hf.1 j hj
  · intro j hj
    change j ∈ formedB m at hj
    rw [← formed.2] at hj
    have lift :
        oldG m d hm ⟨geometry (attachNoise m) j,j,rfl⟩ = ⟨d.qB j,j,rfl⟩ :=
      Subtype.ext (congrFun (matchedG m d hm) j).symm
    change d.liftB (oldG m d hm ⟨geometry (attachNoise m) j,j,rfl⟩) = j
    rw [lift]
    exact hf.2.1 j hj

private theorem package_exact (m : Model) (d : Package m) (hm : Matching m d)
    (hf : d.Formed) : (transportedPackage m d hm).laws.Exact := by
  have formed := package_formed m d hm hf
  exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨⟨formed.1,formed.2.1⟩,
      ⟨quantumObject_dephaseObject (attachNoise m),geometryObject_dephaseObject (attachNoise m)⟩,
      ⟨fun _ => rfl,fun _ => rfl⟩,
      ⟨Sum.inl_injective,Sum.inr_injective,by intro a b h; cases h⟩,
      fun _ j => comparison_parent_return (attachNoise m) j⟩⟩

private theorem package_routes (m : Model) (d : Package m) (hm : Matching m d) :
    (transportedPackage m d hm).ProtocolRoutes :=
  ⟨fun j => (matched_action m d hm j).symm, fun j => (matched_action m d hm j).symm⟩

private theorem transport_lawful (m : Model) (d : Package m) (h : BaseLawful m d) :
    BaseLawful (attachNoise m) (transportedPackage m d h.1) := by
  refine ⟨package_matching m d h.1, package_sections m d h.1 h.2.1,
    package_formed m d h.1 h.2.2.1, package_exact m d h.1 h.2.2.1,
    package_routes m d h.1, h.2.2.2.2.2.1, ?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

private theorem recognized (m : Model) :
    (RecognizesQuantum m → RecognizesQuantum (attachNoise m)) ∧
    (RecognizesGeometry m → RecognizesGeometry (attachNoise m)) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨setQ (attachNoise m) ∘ f, fun j => congrArg (setQ (attachNoise m)) (hf j)⟩
  · rintro ⟨f, hf⟩
    exact ⟨setG (attachNoise m) ∘ f, fun j => congrArg (setG (attachNoise m)) (hf j)⟩

private def resetFuture (m : Model) (v : QValue × GValue m) : QValue × GValue m :=
  (setQ m v.1, setG m v.2)

theorem shadowQ_preserved (m : Model) (h : ShadowQPredicate m) :
    ShadowQPredicate (attachNoise m) := by
  obtain ⟨⟨factor, hfactor⟩,⟨d, hd⟩,dynamics,rq,rg,prep⟩ := h
  let back := reachedBack (quantum m) (quantum (attachNoise m)) (setQ m) (fun _ => rfl)
  refine ⟨⟨fun q => setG (attachNoise m) (factor (back q)), ?_⟩,
    ⟨transportedPackage m d hd.1, transport_lawful m d hd⟩, ?_,
    (recognized m).1 rq, (recognized m).2 rg, prep⟩
  · intro j
    exact congrArg (setG (attachNoise m)) (hfactor j)
  · intro u v
    obtain ⟨f, hf⟩ := dynamics u v
    exact ⟨fun q => resetFuture (attachNoise m) (f (back q)),
      fun j => congrArg (resetFuture (attachNoise m)) (hf j)⟩

theorem shadowG_preserved (m : Model) (h : ShadowGPredicate m) :
    ShadowGPredicate (attachNoise m) := by
  obtain ⟨⟨factor, hfactor⟩,⟨d, hd⟩,dynamics,rq,rg,prep⟩ := h
  let back := reachedBack (geometry m) (geometry (attachNoise m)) (setG m) (fun _ => rfl)
  refine ⟨⟨fun g => setQ (attachNoise m) (factor (back g)), ?_⟩,
    ⟨transportedPackage m d hd.1, transport_lawful m d hd⟩, ?_,
    (recognized m).1 rq, (recognized m).2 rg, prep⟩
  · intro j
    exact congrArg (setQ (attachNoise m)) (hfactor j)
  · intro u v
    obtain ⟨f, hf⟩ := dynamics u v
    exact ⟨fun g => resetFuture (attachNoise m) (f (back g)),
      fun j => congrArg (resetFuture (attachNoise m)) (hf j)⟩

private theorem transported_join (m : Model) (d : Package m) (hm : Matching m d)
    (h : d.PackageJoin) : (transportedPackage m d hm).PackageJoin := by
  have sections := package_sections m d hm h.1
  have formed := package_formed m d hm h.2.1
  have exactLaws := package_exact m d hm h.2.1
  have siblings := h.2.2.2.2.1
  rw [matchedQ m d hm, matchedG m d hm, siblings_iff_opposite_splits] at siblings
  obtain ⟨⟨j, k, hq, hg⟩, ⟨l, r, hg', hq'⟩⟩ := siblings
  refine ⟨sections, formed, exactLaws, package_routes m d hm, ?_,
    ⟨sections.1,sections.2.1⟩, ⟨formed.1,formed.2.1⟩, h.2.2.2.2.2.2.2.1,
    (transportedPackage m d hm).laws.commonRefinement_of_squares exactLaws.1⟩
  apply (siblings_iff_opposite_splits _ _).mpr
  exact ⟨⟨j,k,(same_parent_fibres m j k).1.mpr hq,
      fun e => hg ((same_parent_fibres m j k).2.mp e)⟩,
    ⟨l,r,(same_parent_fibres m l r).2.mpr hg',
      fun e => hq' ((same_parent_fibres m l r).1.mp e)⟩⟩

private theorem strict_certificate (m : Model) (d : StrictData m) (hm : Matching m d.package)
    (hr : d.namedRefinement = comparison m) (hs : d.sources = sourcePlan m)
    (h : d.Certificate) :
    ({d with package := transportedPackage m d.package hm, sources := sourcePlan (attachNoise m)}
      : StrictData (attachNoise m)).Certificate := by
  let next : StrictData (attachNoise m) :=
    {d with package := transportedPackage m d.package hm, sources := sourcePlan (attachNoise m)}
  change next.Certificate
  refine ⟨transported_join m d.package hm h.1, ⟨?_, ?_, h.2.1.2.2.1, h.2.1.2.2.2⟩, ?_, h.2.2.2⟩
  · change CommonRefinement (quantum (attachNoise m)) (geometry (attachNoise m)) d.namedRefinement
    rw [hr]
    exact ⟨pair (quantumObject (attachNoise m)) (geometryObject (attachNoise m)),
      fun j => Prod.ext ((comparison_parent_return (attachNoise m) j).1)
        ((comparison_parent_return (attachNoise m) j).2)⟩
  · have old := h.2.1.2.1
    rw [strict_iff_pair_split, matchedQ m d.package hm, matchedG m d.package hm] at old
    obtain ⟨j,k,eq,distinct⟩ := old
    apply (strict_iff_pair_split _ _ _).mpr
    exact ⟨j,k,Prod.ext ((same_parent_fibres m j k).1.mpr (congrArg Prod.fst eq))
      ((same_parent_fibres m j k).2.mpr (congrArg Prod.snd eq)),distinct⟩
  · have old := h.2.2.1
    rw [hs, matchedQ m d.package hm, matchedG m d.package hm] at old
    exact ⟨old.1, fun a b u => congrArg (setQ (attachNoise m)) (old.2.1 a b u),
      fun a b u => congrArg (setG (attachNoise m)) (old.2.2 a b u)⟩

/-- Preserve the whole strict certificate, not just its finite scalar assay. -/
theorem join_preserved (m : Model) (h : JoinPredicate m) : JoinPredicate (attachNoise m) := by
  obtain ⟨shared,assay,d,matching,refinement,schedule,program,probe,sources,
    preparationCost,readoutCost,paid,unit,debit,rq,rg,prep,cert⟩ := h
  cases assay with
  | mk entries =>
    exact ⟨shared,⟨entries⟩,
      {d with package := transportedPackage m d.package matching, sources := sourcePlan (attachNoise m)},
      package_matching m d.package matching,refinement,schedule,program,probe,rfl,
      preparationCost,readoutCost,paid,unit,debit,(recognized m).1 rq,(recognized m).2 rg,prep,
      strict_certificate m d matching refinement sources cert⟩

private theorem cq_row_compatible (kappa : Comparator) (m : Model)
    (h : m ∈ B (OriginalClassicalMediator.row kappa))
    (mass : m.force.massA = 1) (separation : m.force.separation = 1) :
    attachNoise m ∈ B (OriginalNoiseAlternative.row kappa) := by
  obtain ⟨admission,⟨structural,newton,generator,temporal,_⟩,force,gie,order,_⟩ := h
  refine ⟨admission,⟨structural,newton,generator,temporal,?_⟩,
    force,gie,order,OriginalNoiseAlternative.Noise.actual_CQ_positive⟩
  intro _
  exact ⟨OriginalNoiseAlternative.Noise.actual_spectral_law, mass.symm,separation.symm,trivial⟩

private theorem supported_join (kappa : Comparator) :
    Label.join ∈ V (OriginalNoiseAlternative.row kappa) :=
  ⟨attachNoise OriginalFourthRowSet.joinModel,
    cq_row_compatible kappa _ (OriginalFourthRowSet.actual_join_compatible kappa) rfl rfl,
    join_preserved _ OriginalFourthRowSet.actual_join⟩

private theorem supported_shadowQ (kappa : Comparator) :
    Label.shadowQ ∈ V (OriginalNoiseAlternative.row kappa) :=
  ⟨OriginalNoiseAlternative.model, OriginalNoiseAlternative.actual_compatible kappa,
    shadowQ_preserved _ OriginalClassicalMediator.actual_ShadowQ⟩

private theorem supported_shadowG (kappa : Comparator) :
    Label.shadowG ∈ V (OriginalNoiseAlternative.row kappa) :=
  ⟨attachNoise OriginalFourthRowSet.shadowModel,
    cq_row_compatible kappa _ (OriginalFourthRowSet.actual_shadow_compatible kappa) rfl rfl,
    shadowG_preserved _ OriginalFourthRowSet.actual_shadowG⟩

theorem actual_supported_exact (kappa : Comparator) :
    V (OriginalNoiseAlternative.row kappa) = {Label.join,Label.shadowQ,Label.shadowG} := by
  ext label
  cases label with
  | join => simpa using supported_join kappa
  | shadowQ => simpa using supported_shadowQ kappa
  | shadowG => simpa using supported_shadowG kappa
  | foreclosure =>
    simp
    rintro ⟨_, _, cert⟩
    exact OriginalNoiseCoverage.actual_not_foreclosure kappa cert

/-- The exact supported set coexists with the actual model failing every
certificate. The shadow witness is restricted to its fixed-preparation regime. -/
theorem original_CQ_positive_row (kappa : Comparator) :
    V (OriginalNoiseAlternative.row kappa) = {Label.join,Label.shadowQ,Label.shadowG} ∧
    ¬ semantics.Covered (OriginalNoiseAlternative.row kappa) ∧
    semantics.report (OriginalNoiseAlternative.row kappa) = .undetermined .unclassifiedModel :=
  ⟨actual_supported_exact kappa, OriginalNoiseCoverage.actual_not_covered kappa,
    OriginalNoiseCoverage.actual_report_unclassified kappa⟩

#print axioms same_parent_fibres
#print axioms shadowQ_preserved
#print axioms shadowG_preserved
#print axioms join_preserved
#print axioms actual_supported_exact
#print axioms original_CQ_positive_row

end SixBirdsQGGR.Verdict.OriginalCQPositiveRowSet
end
