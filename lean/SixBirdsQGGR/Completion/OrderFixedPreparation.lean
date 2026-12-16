import SixBirdsQGGR.Completion.OrderPreparationRange

/-! The tested state and all measurement settings are held fixed. The
restriction concerns which *other* preparations the source can supply. -/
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



structure Pair (r : Row) (m : Model) : Prop where
  first : Eligible r m
  second : Eligible r (fixed m)
  tested : audited.Compatible r m
  alsoTested : audited.Compatible r (fixed m)
  separated : Separated r m
  sourced : Gravity.Sourced m
  alsoSourced : Gravity.Sourced (fixed m)
  coherent : Coherent m
  extra : CanDephase m
  lack : ¬ CanDephase (fixed m)
  raw : (protocol r m).raw = (protocol r (fixed m)).raw
  acquired : (protocol r m).Acquired r Adequacy.uniformResolution =
    (protocol r (fixed m)).Acquired r Adequacy.uniformResolution

theorem make_pair (r : Row) (m : Model) (he : Eligible r m)
    (ht : audited.Compatible r m) (hs : Separated r m) (hg : Gravity.Sourced m)
    (hc : Coherent m) (hj : JoinPredicate m) : Pair r m := by
  obtain ⟨hb,_⟩ := (passes r m).mp ht
  have hb' : fixed m ∈ B r := ⟨fixed_admitted r m hb.1,hb.2⟩
  have hi : Eligible r (fixed m) :=
    ⟨hb'.1,he.inspection,he.sequential,he.newton,he.generator,he.zych,he.xUniform,
      he.yUniform,he.same,he.spectrum,he.coupled,he.range,he.response,he.gap⟩
  refine ⟨he,hi,ht,(passes r (fixed m)).mpr ⟨hb',hi.inspection⟩,hs,hg,?_,
    hc,?_,fixed_obstruction m hc,rfl,rfl⟩
  · exact ⟨hg.hs,hg.potential,hg.pairEnergies,hg.raw,hg.implementedWords,hg.same,
      hg.legal,hg.timed,hg.flight,hg.positive,hg.exposureTime,hg.paths,hg.hits,hg.delay,
      hg.ablated,hg.off,hg.on,hg.distinctClocks,hg.commonClocks,hg.physicalRecord,hg.first,hg.echo⟩
  · obtain ⟨_,_,d,hd,_⟩ := hj
    exact matching_diagonal m d.package hd he.admission.2.1

/-- The expected binary errors under opposite true labels sum to one.
The statement allows every real-valued function of the full law. -/
theorem law_bound (m : Model) :
    law m = law (fixed m) ∧
    (∀ f : Measure Data → ℝ, 1/2 ≤ max (1 - f (law m)) (f (law (fixed m)))) ∧
    (∃ f : Measure Data → ℝ, max (1 - f (law m)) (f (law (fixed m))) = 1/2) := by
  have he : law m = law (fixed m) := rfl
  refine ⟨he,?_,fun _ => 1/2,?_⟩
  · intro f
    rw [← he,le_max_iff]
    by_cases h : 1/2 ≤ f (law m)
    · exact Or.inr h
    · exact Or.inl (by linarith)
  · norm_num

#print axioms make_pair
#print axioms law_bound

end SixBirdsQGGR.Completion.Assay.Capability
