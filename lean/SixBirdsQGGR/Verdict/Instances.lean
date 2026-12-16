import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.RowWitnesses
import SixBirdsQGGR.Integration.Stage4Argument
import SixBirdsQGGR.Integration.Stage4HeadlineRows
import SixBirdsQGGR.Verdict.OriginalWeakPhase

/-! Original V2.V.ROWS Lean assembly (`lean/SixBirdsQGGR/Verdict/Instances.lean`).

Provides the direct Lean consumer `rows : (r : Row) → Stage4Argument.RowEvidence r`
for `Stage4Argument.argument_delivery` across the frozen 1,215-row table:
- Every one of the 1,215 rows is inhabited (`Inhabitation.inhabited`).
- All 405 `r.mechanism = .direct` rows satisfy `ForeclosurePredicate r`,
  are covered (`ModelCoverage.covered`), and have exact support
  `V r = {.join, .shadowQ, .shadowG, .foreclosure}`.
- All 810 `r.mechanism ≠ .direct` rows fail `ForeclosurePredicate r` and have
  explicit `ModelCoverage.residual` witnesses via `OriginalCoverage.expanded_erasure_unclassified`.
- 1,170 / 1,215 rows (all 405 direct, all 405 unresolved, and all 360
  non-headline `seqAGBG` rows, including §6.2 Target Families 2–5 completely)
  receive completely unconditional `RowEvidence r`.
- All 45 headline rows (`r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos`,
  including §6.2 Target Family 1) have `inhabitation`, `modelCoverage`, `.join`,
  `.shadowQ`, and `.foreclosure` unconditionally proved, and their `.shadowG`
  field reduces bidirectionally to the single input
  `Membership (OriginalDisjointControl.row .gpt) .shadowG`.
- Structural corollary: no row in the frozen 1,215-row table has a conclusive
  report (`∀ r ell, semantics.report r ≠ .conclusive ell`). -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 500000
set_option maxRecDepth 1400
open scoped Classical

namespace SixBirdsQGGR.Verdict.Instances
open ConcreteSemantics Packages RowTransports RowWitnesses
open Integration.Stage4Argument

/-! ### Section 1: Direct-edge `JOIN` witnesses for the 4 `(gie, order)` base boxes -/

private theorem positivePackage_order_only :
    ∀ entry ∈ PositivePackage.Frame.assay.entries,
      ∃ E, PositivePackage.Frame.model.menu.get entry.1 = .order E := by
  intro entry hentry
  simp only [PositivePackage.Frame.assay, List.mem_map] at hentry
  obtain ⟨s, _, rfl⟩ := hentry
  refine ⟨Process.ProductFrame.primal s, ?_⟩
  rw [PositivePackage.Frame.slot_query]
  rfl

private theorem toPlus_order_only :
    ∀ entry ∈ OriginalTOPlusCore.assay.entries,
      ∃ E, OriginalTOPlusCore.model.menu.get entry.1 = .order E := by
  intro entry hentry
  simp only [OriginalTOPlusCore.assay, List.mem_map] at hentry
  obtain ⟨p, hp, rfl⟩ := hentry
  obtain ⟨E, hE⟩ := positivePackage_order_only p hp
  refine ⟨E, ?_⟩
  rw [OriginalTOPlusCore.menu_get, hE]
  rfl

private theorem positivePackage_direct_join :
    JoinPredicate (attachDirectId PositivePackage.Frame.model) :=
  attachDirectId_join_concrete PositivePackage.Frame.model rfl
    PositivePackage.Physics.actual_shared_temporal PositivePackage.Frame.assay
    PositivePackage.Core.strictData PositivePackage.Core.package_matching rfl rfl (fun _ => rfl)
    rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl ⟨PositivePackage.Core.debit, trivial⟩
    PositivePackage.Frame.actual_quantum_recognition PositivePackage.Frame.actual_geometry_recognition
    PositivePackage.Core.actual_strict_certificate positivePackage_order_only

private theorem toPlus_direct_join :
    JoinPredicate (attachDirectId OriginalTOPlusCore.model) :=
  attachDirectId_join_concrete OriginalTOPlusCore.model rfl
    OriginalTOPlusCore.actual_shared_temporal OriginalTOPlusCore.assay
    OriginalTOPlusCore.JoinReturn.strictData OriginalTOPlusCore.JoinReturn.package_matching
    rfl rfl (fun _ => rfl) rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl
    ⟨OriginalTOPlusCore.JoinReturn.debit, trivial⟩
    OriginalTOPlusCore.actual_quantum_recognition OriginalTOPlusCore.actual_geometry_recognition
    OriginalTOPlusCore.JoinReturn.actual_strict_certificate toPlus_order_only

/-- Repointing `m.point` preserves `JoinPredicate` whenever `m.core.order` is
shared (so `allowed` and `State` are unchanged). -/
private theorem repoint_join (m : Model) (p : FrozenCarrier.Preparation m.core)
    {rest : ℕ} (e : Fin m.core.mediatorSize ≃ Process.Qubit × Fin rest)
    (hshared : m.core.order = .shared rest e)
    (h : JoinPredicate m) : JoinPredicate {m with point := p} := by
  have hgen : ∀ (p0 p1 : FrozenCarrier.Preparation m.core),
      (∀ q, allowed {m with point := p1} q ↔ allowed {m with point := p0} q) →
      JoinPredicate {m with point := p0} → JoinPredicate {m with point := p1} := by
    intro p0 p1 hall h0
    let m0 : Model := {m with point := p0}
    let m1 : Model := {m with point := p1}
    let eqS : State m1 ≃ State m0 :=
      { toFun := fun j => ⟨j.val, by obtain ⟨q, hq⟩ := j.property; exact ⟨⟨q.val, (hall q.val).mp q.property⟩, hq⟩⟩
        invFun := fun j => ⟨j.val, by obtain ⟨q, hq⟩ := j.property; exact ⟨⟨q.val, (hall q.val).mpr q.property⟩, hq⟩⟩
        left_inv := fun j => Subtype.ext rfl
        right_inv := fun j => Subtype.ext rfl }
    obtain ⟨sh0, as0, d0, mat0, ref0, sch0, prg0, prb0, src0, pc0, rc0, pd0, un0, db0, rq0, rg0, _, ct0⟩ := h0
    have hmQ : d0.package.qA = quantum m0 := by
      dsimp only [PackageData.qA]; rw [mat0.1, mat0.2.2.1]; rfl
    have hmG : d0.package.qB = geometry m0 := by
      dsimp only [PackageData.qB]; rw [mat0.2.1, mat0.2.2.2.1]; rfl
    have hact0 (j : State m0) : represented m0 (d0.package.action () j) = dephaseObject m0 (represented m0 j) := by
      obtain ⟨_, _, _, _, hL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha⟩ := mat0
      simpa only [PackageData.L, hL] using ha j
    let liftQ : Set.range (quantum m1) → State m1 := fun a =>
      eqS.symm (d0.package.liftA ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨eqS j, (congrFun hmQ (eqS j)).trans hj⟩⟩)
    let liftG : Set.range (geometry m1) → State m1 := fun a =>
      eqS.symm (d0.package.liftB ⟨a.val, by
        obtain ⟨j, hj⟩ := a.property
        exact ⟨eqS j, (congrFun hmG (eqS j)).trans hj⟩⟩)
    let pkg1 : Package m1 := {
      laws := {
        qU := represented m1, interpretA := id, observeA := quantum m1,
        interpretB := id, observeB := geometry m1, πA := quantumObject m1, πB := geometryObject m1,
        routeUA := dephaseObject m1, routeUB := dephaseObject m1, routeA := id, routeB := id,
        claimA := Sum.inl, claimB := Sum.inr, statusA := quantumAnswer, statusB := geometryAnswer m1,
        statusU := claimAnswer m1, translateA := fun f => f ∘ quantum m1,
        translateB := fun f => f ∘ geometry m1,
        parentFormed := (∀ j ∈ formedA m1, liftQ ⟨quantum m1 j, j, rfl⟩ = j) ∧
          (∀ j ∈ formedB m1, liftG ⟨geometry m1 j, j, rfl⟩ = j),
        rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim m1) ∧
          Function.Injective (Sum.inr : GeometryQuestion m1 → Claim m1) ∧
          (∀ a b, (Sum.inl a : Claim m1) ≠ Sum.inr b),
        residualPasses := fun _ : Unit => ∀ j,
          quantumObject m1 (dephaseObject m1 j.val) = quantum m1 j ∧
          geometryObject m1 (dephaseObject m1 j.val) = geometry m1 j }
      liftA := liftQ, liftB := liftG, liftR := fun r => Classical.choose r.property,
      formedA := formedA m1, formedB := formedB m1, formedR := Set.univ,
      action := fun u j => eqS.symm (d0.package.action u (eqS j)),
      routeWordA := [()], routeWordB := [()],
      regimeDescription := d0.package.regimeDescription, auditEntries := d0.package.auditEntries }
    have hER1 (j : State m1) : pkg1.ER j = j :=
      Subtype.ext (Classical.choose_spec (show represented m1 j ∈ Set.range (represented m1) from ⟨j, rfl⟩))
    have hsec1 : pkg1.Sections := by
      refine ⟨?_, ?_, fun r => Classical.choose_spec r.property⟩
      · intro a
        have hs := ct0.1.1.1 ⟨a.val, by obtain ⟨j, hj⟩ := a.property; exact ⟨eqS j, (congrFun hmQ _).trans hj⟩⟩
        exact (congrFun hmQ _).symm.trans hs
      · intro a
        have hs := ct0.1.1.2.1 ⟨a.val, by obtain ⟨j, hj⟩ := a.property; exact ⟨eqS j, (congrFun hmG _).trans hj⟩⟩
        exact (congrFun hmG _).symm.trans hs
    have hform1 : pkg1.Formed := by
      have hfab : d0.package.formedA = formedA m0 ∧ d0.package.formedB = formedB m0 := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fa, fb, _⟩ := mat0
        exact ⟨fa, fb⟩
      refine ⟨?_, ?_, fun j _ => hER1 j⟩
      · intro j hj
        obtain ⟨q, href, hq⟩ := hj
        have hj0 : eqS j ∈ d0.package.formedA := by
          rw [hfab.1]; exact ⟨⟨q.val, (hall q.val).mp q.property⟩, href, Subtype.ext (congrArg Subtype.val hq)⟩
        have hl := ct0.1.2.1.1 (eqS j) hj0
        have hmem : quantum m1 j ∈ Set.range d0.package.qA :=
          ⟨eqS j, congrFun hmQ (eqS j)⟩
        have heq : (⟨quantum m1 j, hmem⟩ : Set.range d0.package.qA) =
            ⟨d0.package.qA (eqS j), eqS j, rfl⟩ := Subtype.ext (congrFun hmQ (eqS j)).symm
        change eqS.symm (d0.package.liftA ⟨quantum m1 j, hmem⟩) = j
        rw [heq]; change eqS.symm (d0.package.EA (eqS j)) = j; rw [hl, Equiv.symm_apply_apply]
      · intro j hj
        obtain ⟨q, hmat, htar, hdiag, hq⟩ := hj
        have hj0 : eqS j ∈ d0.package.formedB := by
          rw [hfab.2]; exact ⟨⟨q.val, (hall q.val).mp q.property⟩, hmat, htar, hdiag, Subtype.ext (congrArg Subtype.val hq)⟩
        have hl := ct0.1.2.1.2.1 (eqS j) hj0
        have hmem : geometry m1 j ∈ Set.range d0.package.qB :=
          ⟨eqS j, congrFun hmG (eqS j)⟩
        have heq : (⟨geometry m1 j, hmem⟩ : Set.range d0.package.qB) =
            ⟨d0.package.qB (eqS j), eqS j, rfl⟩ := Subtype.ext (congrFun hmG (eqS j)).symm
        change eqS.symm (d0.package.liftB ⟨geometry m1 j, hmem⟩) = j
        rw [heq]; change eqS.symm (d0.package.EB (eqS j)) = j; rw [hl, Equiv.symm_apply_apply]
    have hex1 : pkg1.laws.Exact :=
      ⟨⟨fun _ => rfl, fun _ => rfl⟩,
        ⟨⟨hform1.1, hform1.2.1⟩,
          ⟨quantumObject_dephaseObject m1, geometryObject_dephaseObject m1⟩,
          ⟨fun _ => rfl, fun _ => rfl⟩,
          ⟨Sum.inl_injective, Sum.inr_injective, by intro a b h; cases h⟩,
          fun _ j => comparison_parent_return m1 j⟩⟩
    have hpj1 : pkg1.PackageJoin := by
      have sib := ct0.1.2.2.2.2.1
      rw [hmQ, hmG, siblings_iff_opposite_splits] at sib
      obtain ⟨⟨j, k, hq, hg⟩, ⟨l, r, hg', hq'⟩⟩ := sib
      refine ⟨hsec1, hform1, hex1,
        ⟨fun j => (hact0 (eqS j)).symm, fun j => (hact0 (eqS j)).symm⟩, ?_,
        ⟨hsec1.1, hsec1.2.1⟩, ⟨hform1.1, hform1.2.1⟩, ct0.1.2.2.2.2.2.2.2.1,
        pkg1.laws.commonRefinement_of_squares hex1.1⟩
      apply (siblings_iff_opposite_splits _ _).mpr
      exact ⟨⟨eqS.symm j, eqS.symm k, hq, hg⟩, ⟨eqS.symm l, eqS.symm r, hg', hq'⟩⟩
    cases as0 with
    | mk entries =>
      let as1 : Assay m1 := ⟨entries⟩
      have hqv (q : Query m.core) (j : State m1) : queryValue m1 q j = queryValue m0 q (eqS j) := by
        cases q <;> rfl
      have hqc (q : Query m.core) : queryCost m1 q = queryCost m0 q := by cases q <;> rfl
      have hcost : assayCost m1 as1 = assayCost m0 ⟨entries⟩ := by
        unfold assayCost; apply congrArg (fun x => 1 + x); apply congrArg List.sum
        apply List.map_congr_left; intro e _; exact hqc (m1.menu.get e.1)
      have hval (j : State m1) : assayValue m1 as1 j = assayValue m0 ⟨entries⟩ (eqS j) := by
        unfold assayValue; apply congrArg List.sum; apply List.map_congr_left
        intro e _; exact congrArg (fun v => e.2 * v) (hqv (m1.menu.get e.1) j)
      let d1 : StrictData m1 := {
        package := pkg1, namedRefinement := comparison m1, schedule := ConcreteSemantics.schedule m1,
        program := fun _ => [], probe := assayValue m1 as1, sources := sourcePlan m1,
        preparationCost := d0.preparationCost, readoutCost := assayCost m1 as1 - 1,
        unitCost := d0.unitCost,
        paid := fun _ => assayCost m1 as1, allowance := fun _ => m1.capacity,
        costUnit := d0.costUnit }
      have hobs1 (j : State m1) : d1.observable j = d0.observable (eqS j) := by
        change assayValue m1 as1 j = d0.probe (runWord d0.package.action (d0.program (d0.schedule (eqS j))) (eqS j))
        rw [prg0, runWord, prb0, hval]
      have hcert1 : d1.Certificate := by
        refine ⟨hpj1, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · exact ⟨pair (quantumObject m1) (geometryObject m1),
            fun j => Prod.ext (comparison_parent_return m1 j).1 (comparison_parent_return m1 j).2⟩
        · have old := ct0.2.1.2.1
          rw [strict_iff_pair_split, hmQ, hmG] at old
          obtain ⟨j, k, eq, dist⟩ := old
          apply (strict_iff_pair_split _ _ _).mpr
          refine ⟨eqS.symm j, eqS.symm k, eq, fun hEq => dist ?_⟩
          have h1 := hobs1 (eqS.symm j)
          have h2 := hobs1 (eqS.symm k)
          rw [Equiv.apply_symm_apply] at h1 h2
          exact h1.symm.trans (hEq.trans h2)
        · rintro ⟨f, hf⟩
          apply ct0.2.1.2.2.1
          refine ⟨fun a => f ⟨a.val, by
            obtain ⟨j, hj⟩ := a.property
            exact ⟨eqS.symm j, (congrFun ref0 j).symm.trans hj⟩⟩, fun j => ?_⟩
          have h1 := hf (eqS.symm j)
          have h2 := hobs1 (eqS.symm j)
          rw [Equiv.apply_symm_apply] at h2
          exact h2.symm.trans (h1.trans (congrArg f (Subtype.ext (congrFun ref0 j).symm)))
        · rintro ⟨f, hf⟩
          apply ct0.2.1.2.2.2
          refine ⟨fun a => f ⟨a.val, by
            obtain ⟨j, hj⟩ := a.property
            exact ⟨eqS.symm j, (congrFun sch0 j).symm.trans hj⟩⟩, fun j => ?_⟩
          have h1 := hf (eqS.symm j)
          have h2 := hobs1 (eqS.symm j)
          rw [Equiv.apply_symm_apply] at h2
          exact h2.symm.trans (h1.trans (congrArg f (Subtype.ext (congrFun sch0 j).symm)))
        · have old := ct0.2.2.1
          rw [src0, hmQ, hmG] at old
          have hgam : ∀ rho, allowedMediator m1 rho ↔ allowedMediator m0 rho := by
            intro rho; simp only [allowedMediator, FrozenCarrier.orderControl, m0, m1, hshared]; exact Iff.rfl
          refine ⟨?_, ?_, ?_⟩
          · intro j
            obtain ⟨⟨a0, b0, u0⟩, hpr⟩ := old.1 (eqS j)
            exact ⟨(a0, ⟨b0.val, (hgam b0.val).mpr b0.property⟩, u0), Subtype.ext (congrArg Subtype.val hpr)⟩
          · intro a0 b0 u0
            exact old.2.1 a0 ⟨b0.val, (hgam b0.val).mp b0.property⟩ u0
          · intro a0 b0 u0
            exact old.2.2 a0 ⟨b0.val, (hgam b0.val).mp b0.property⟩ u0
        · obtain ⟨hunit, hbud⟩ := ct0.2.2.2
          refine ⟨hunit, fun j => ?_⟩
          have hj := hbud (eqS j)
          have hcostEq : d1.cost (d1.schedule j) = d0.cost (d0.schedule (eqS j)) := by
            simp only [StrictPackageData.cost, d1, prg0, List.map_nil, List.sum_nil, rc0, hcost]; rfl
          have hpaidEq : d1.paid (d1.schedule j) = d0.paid (d0.schedule (eqS j)) := by
            rw [(pd0 (d0.schedule (eqS j))).1]; exact hcost
          have hallEq : d1.allowance (d1.schedule j) = d0.allowance (d0.schedule (eqS j)) := by
            rw [(pd0 (d0.schedule (eqS j))).2]
          rw [hcostEq, hpaidEq, hallEq]
          exact hj
      exact ⟨sh0, as1, d1,
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
          rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun j => hact0 (eqS j)⟩,
        rfl, rfl, fun _ => rfl, rfl, rfl, pc0, rfl, fun _ => ⟨rfl, rfl⟩, un0,
        by rw [hcost]; exact db0,
        by obtain ⟨dec, hdec⟩ := rq0; exact ⟨dec, fun j => by
          have ht : (fun i => queryValue m1 (m1.menu.get i) j) = fun i => queryValue m0 (m0.menu.get i) (eqS j) :=
            funext fun i => hqv (m1.menu.get i) j
          rw [ht]; exact hdec (eqS j)⟩,
        by obtain ⟨dec, hdec⟩ := rg0; exact ⟨dec, fun j => by
          have ht : (fun i => queryValue m1 (m1.menu.get i) j) = fun i => queryValue m0 (m0.menu.get i) (eqS j) :=
            funext fun i => hqv (m1.menu.get i) j
          rw [ht]; exact hdec (eqS j)⟩,
        fun j => by obtain ⟨q, hq⟩ := j.property; exact ⟨q, Subtype.ext hq⟩, hcert1⟩
  have hall : ∀ q, allowed {m with point := p} q ↔ allowed m q := by
    intro q; simp only [allowed, allowedMediator, FrozenCarrier.orderControl, hshared]; exact Iff.rfl
  exact hgen m.point p hall h

private theorem fourthRow_direct_join :
    JoinPredicate (attachDirectId OriginalFourthRowSet.joinModel) :=
  repoint_join (attachDirectId PositivePackage.Frame.model)
    (toDirectPrep OriginalFourthRowSet.joinModel.point)
    PositiveBusBridge.layout rfl positivePackage_direct_join

private theorem negPosJoin_direct_join :
    JoinPredicate (attachDirectId NegPosJoin.model) :=
  repoint_join (attachDirectId OriginalTOPlusCore.model)
    (toDirectPrep NegPosJoin.model.point)
    PositiveBusBridge.layout rfl toPlus_direct_join

/-! ### Section 2: Base-box compatibility helpers across all 4 `(gie, order)` cases -/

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

private theorem mech_ne_direct_le {a : Mechanism} (h : a ≠ .direct) : MechLe .seqAGBG a := by
  cases a with
  | seqAGBG => exact Or.inl rfl
  | direct => exact (h rfl).elim
  | unresolved => exact Or.inr rfl

/-! ### Section 3: Universal `.join`, `.shadowQ`, `.foreclosure`, `Inhabitation`, `ModelCoverage` -/

/-- Every one of the 1,215 rows supports `.join`, with an explicit compatible
witness in `B r`. -/
def joinWitness (r : Row) : { m : Model // m ∈ B r ∧ JoinPredicate m } :=
  let u : ℝ := if r.med = .neg then 100 else 1
  let spec : SpectralSource :=
    if r.hybrid = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral
  if hdir : r.mechanism = .direct then
    if hgie : r.gie = .pos then
      if hord : r.order = .pos then
        ⟨resetForce (attachDirectId OriginalTOPlusCore.model) u spec,
          transport_base (attachDirectId_compatible _ _ toPlus_neg_hybrid rfl rfl) r
            (Or.inl hdir.symm) (Or.inl hgie.symm) (Or.inl hord.symm),
          resetForce_join _ u spec toPlus_direct_join⟩
      else
        ⟨resetForce (attachDirectId PositivePackage.Frame.model) u spec,
          transport_base (attachDirectId_compatible _ _ PositivePackage.Core.actual_compatible rfl rfl) r
            (Or.inl hdir.symm) (Or.inl hgie.symm) (tri_ne_pos_le hord),
          resetForce_join _ u spec positivePackage_direct_join⟩
    else
      if hord : r.order = .pos then
        ⟨resetForce (attachDirectId NegPosJoin.model) u spec,
          transport_base (attachDirectId_compatible _ _ NegPosJoin.actual_compatible rfl rfl) r
            (Or.inl hdir.symm) (tri_ne_pos_le hgie) (Or.inl hord.symm),
          resetForce_join _ u spec negPosJoin_direct_join⟩
      else
        ⟨resetForce (attachDirectId OriginalFourthRowSet.joinModel) u spec,
          transport_base (attachDirectId_compatible _ _ (OriginalFourthRowSet.actual_join_compatible .gpt) rfl rfl) r
            (Or.inl hdir.symm) (tri_ne_pos_le hgie) (tri_ne_pos_le hord),
          resetForce_join _ u spec fourthRow_direct_join⟩
  else
    if hgie : r.gie = .pos then
      if hord : r.order = .pos then
        ⟨resetForce OriginalTOPlusCore.model u spec,
          transport_base toPlus_neg_hybrid r
            (mech_ne_direct_le hdir) (Or.inl hgie.symm) (Or.inl hord.symm),
          resetForce_join _ u spec OriginalTOPlusCore.JoinReturn.actual_JoinPredicate⟩
      else
        ⟨resetForce PositivePackage.Frame.model u spec,
          transport_base PositivePackage.Core.actual_compatible r
            (mech_ne_direct_le hdir) (Or.inl hgie.symm) (tri_ne_pos_le hord),
          resetForce_join _ u spec PositivePackage.Core.actual_JoinPredicate⟩
    else
      if hord : r.order = .pos then
        ⟨resetForce NegPosJoin.model u spec,
          transport_base NegPosJoin.actual_compatible r
            (mech_ne_direct_le hdir) (tri_ne_pos_le hgie) (Or.inl hord.symm),
          resetForce_join _ u spec NegPosJoin.actual_join⟩
      else
        ⟨resetForce OriginalFourthRowSet.joinModel u spec,
          transport_base (OriginalFourthRowSet.actual_join_compatible .gpt) r
            (mech_ne_direct_le hdir) (tri_ne_pos_le hgie) (tri_ne_pos_le hord),
          resetForce_join _ u spec OriginalFourthRowSet.actual_join⟩

/-- Every one of the 1,215 rows supports `.shadowQ`, with an explicit compatible
witness in `B r`. -/
def shadowQWitness (r : Row) : { m : Model // m ∈ B r ∧ ShadowQPredicate m } :=
  let u : ℝ := if r.med = .neg then 100 else 1
  let spec : SpectralSource :=
    if r.hybrid = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral
  if hdir : r.mechanism = .direct then
    if hgie : r.gie = .pos then
      if hord : r.order = .pos then
        ⟨resetForce (attachDirectId SharedShadowQNative.model) u spec,
          transport_base (attachDirectId_compatible _ _ sharedShadowQ_neg_hybrid rfl rfl) r
            (Or.inl hdir.symm) (Or.inl hgie.symm) (Or.inl hord.symm),
          resetForce_shadowQ _ u spec (attachDirectId_shadowQ _ rfl SharedShadowQCertificate.actual_shadowQ)⟩
      else
        ⟨resetForce (attachDirectId OriginalShadowQ.model) u spec,
          transport_base (attachDirectId_compatible _ _ OriginalShadowQ.actual_compatible rfl rfl) r
            (Or.inl hdir.symm) (Or.inl hgie.symm) (tri_ne_pos_le hord),
          resetForce_shadowQ _ u spec (attachDirectId_shadowQ _ rfl OriginalShadowQ.actual_shadowQ)⟩
    else
      if hord : r.order = .pos then
        ⟨resetForce (attachDirectId NegPosShadowQ.model) u spec,
          transport_base (attachDirectId_compatible _ _ NegPosShadowQ.actual_compatible rfl rfl) r
            (Or.inl hdir.symm) (tri_ne_pos_le hgie) (Or.inl hord.symm),
          resetForce_shadowQ _ u spec (attachDirectId_shadowQ _ rfl NegPosShadowQ.actual_shadowQ)⟩
      else
        ⟨resetForce (attachDirectId NegNegQuantumShadowQ.model) u spec,
          transport_base (attachDirectId_compatible _ _ NegNegQuantumShadowQ.actual_compatible rfl rfl) r
            (Or.inl hdir.symm) (tri_ne_pos_le hgie) (tri_ne_pos_le hord),
          resetForce_shadowQ _ u spec (attachDirectId_shadowQ _ rfl NegNegQuantumShadowQ.actual_shadowQ)⟩
  else
    if hgie : r.gie = .pos then
      if hord : r.order = .pos then
        ⟨resetForce SharedShadowQNative.model u spec,
          transport_base sharedShadowQ_neg_hybrid r
            (mech_ne_direct_le hdir) (Or.inl hgie.symm) (Or.inl hord.symm),
          resetForce_shadowQ _ u spec SharedShadowQCertificate.actual_shadowQ⟩
      else
        ⟨resetForce OriginalShadowQ.model u spec,
          transport_base OriginalShadowQ.actual_compatible r
            (mech_ne_direct_le hdir) (Or.inl hgie.symm) (tri_ne_pos_le hord),
          resetForce_shadowQ _ u spec OriginalShadowQ.actual_shadowQ⟩
    else
      if hord : r.order = .pos then
        ⟨resetForce NegPosShadowQ.model u spec,
          transport_base NegPosShadowQ.actual_compatible r
            (mech_ne_direct_le hdir) (tri_ne_pos_le hgie) (Or.inl hord.symm),
          resetForce_shadowQ _ u spec NegPosShadowQ.actual_shadowQ⟩
      else
        ⟨resetForce NegNegQuantumShadowQ.model u spec,
          transport_base NegNegQuantumShadowQ.actual_compatible r
            (mech_ne_direct_le hdir) (tri_ne_pos_le hgie) (tri_ne_pos_le hord),
          resetForce_shadowQ _ u spec NegNegQuantumShadowQ.actual_shadowQ⟩

/-- Every non-direct row has a `LawfulCompatible` witness inside `refinementFamily`,
refuting `ForeclosurePredicate r`. -/
theorem not_foreclosure_of_ne_direct (r : Row) (hdir : r.mechanism ≠ .direct) :
    ¬ ForeclosurePredicate r := by
  let u : ℝ := if r.med = .neg then 100 else 1
  let spec : SpectralSource :=
    if r.hybrid = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral
  intro hf
  by_cases hgie : r.gie = .pos
  · by_cases hord : r.order = .pos
    · have hm : resetForce OriginalTOPlusCore.model u spec ∈ B r :=
        transport_base toPlus_neg_hybrid r (mech_ne_direct_le hdir) (Or.inl hgie.symm) (Or.inl hord.symm)
      have hlaw : LawfulCompatible r (resetForce OriginalTOPlusCore.model u spec) :=
        ⟨hm, _, resetForce_baseLawful _ u spec _ OriginalTOPlusCore.JoinReturn.actual_BaseLawful⟩
      exact refinementFamily.lawful_witness_refutes_obstruction _
        (resetForce_within _ u spec OriginalTOPlusCore.actual_within_original_family) hlaw hf.1
    · have hm : resetForce PositivePackage.Frame.model u spec ∈ B r :=
        transport_base PositivePackage.Core.actual_compatible r (mech_ne_direct_le hdir)
          (Or.inl hgie.symm) (tri_ne_pos_le hord)
      have hlaw : LawfulCompatible r (resetForce PositivePackage.Frame.model u spec) :=
        ⟨hm, _, resetForce_baseLawful _ u spec _ PositivePackage.Core.actual_BaseLawful⟩
      exact refinementFamily.lawful_witness_refutes_obstruction _
        (resetForce_within _ u spec PositivePackage.Core.actual_within_original_family) hlaw hf.1
  · by_cases hord : r.order = .pos
    · have hm : resetForce NegPosJoin.model u spec ∈ B r :=
        transport_base NegPosJoin.actual_compatible r (mech_ne_direct_le hdir)
          (tri_ne_pos_le hgie) (Or.inl hord.symm)
      obtain ⟨d, hd⟩ := NegPosJoin.actual_baseLawful
      have hlaw : LawfulCompatible r (resetForce NegPosJoin.model u spec) :=
        ⟨hm, _, resetForce_baseLawful _ u spec d hd⟩
      exact refinementFamily.lawful_witness_refutes_obstruction _
        (resetForce_within _ u spec NegPosJoin.actual_within) hlaw hf.1
    · have hm : resetForce OriginalFourthRowSet.joinModel u spec ∈ B r :=
        transport_base (OriginalFourthRowSet.actual_join_compatible .gpt) r (mech_ne_direct_le hdir)
          (tri_ne_pos_le hgie) (tri_ne_pos_le hord)
      obtain ⟨_, _, d, hmat, _, _, _, _, _, _, _, _, _, _, _, _, _, hcert⟩ := OriginalFourthRowSet.actual_join
      have hfr : d.package.formedR = Set.univ := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fr, _⟩ := hmat
        exact fr
      have hbl : BaseLawful OriginalFourthRowSet.joinModel d.package :=
        ⟨hmat, hcert.1.1, hcert.1.2.1, hcert.1.2.2.1, hcert.1.2.2.2.1, hcert.1.2.2.2.2.2.2.2.1,
          fun j => by have hER := hcert.1.2.1.2.2 j (by rw [hfr]; trivial); rw [hER]; exact ⟨rfl, rfl⟩⟩
      have hlaw : LawfulCompatible r (resetForce OriginalFourthRowSet.joinModel u spec) :=
        ⟨hm, _, resetForce_baseLawful _ u spec d.package hbl⟩
      exact refinementFamily.lawful_witness_refutes_obstruction _
        (resetForce_within OriginalFourthRowSet.joinModel u spec
          PositivePackage.Core.actual_within_original_family) hlaw hf.1

/-- Exact `.shadowG` witness for all 1,170 rows outside the 45-row
`(seqAGBG, GIE+, TO+)` headline slice. -/
def shadowGWitnessNonHeadline (r : Row)
    (h : ¬ (r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos)) :
    { m : Model // m ∈ B r ∧ ShadowGPredicate m } :=
  let u : ℝ := if r.med = .neg then 100 else 1
  let spec : SpectralSource :=
    if r.hybrid = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral
  if hgie : r.gie = .pos then
    if hord : r.order = .pos then
      have hnd : MechLe .direct r.mechanism := by
        cases hm : r.mechanism with
        | seqAGBG => exact (h ⟨hm, hgie, hord⟩).elim
        | direct => exact Or.inl rfl
        | unresolved => exact Or.inr rfl
      ⟨resetForce (BlockDiagShadowG.model (some BlockDiagShadowG.czDirect)) u spec,
        transport_base BlockDiagShadowG.compatible_cz r hnd (Or.inl hgie.symm) (Or.inl hord.symm),
        resetForce_shadowG _ u spec (BlockDiagShadowG.actual_shadowG _)⟩
    else
      if hdir : r.mechanism = .direct then
        ⟨resetForce (attachDirectId OriginalShadowGControl.model) u spec,
          transport_base (attachDirectId_compatible _ _ OriginalShadowGControl.actual_compatible rfl rfl) r
            (Or.inl hdir.symm) (Or.inl hgie.symm) (tri_ne_pos_le hord),
          resetForce_shadowG _ u spec (attachDirectId_shadowG _ rfl OriginalShadowGControl.actual_shadowG)⟩
      else
        ⟨resetForce OriginalShadowGControl.model u spec,
          transport_base OriginalShadowGControl.actual_compatible r
            (mech_ne_direct_le hdir) (Or.inl hgie.symm) (tri_ne_pos_le hord),
          resetForce_shadowG _ u spec OriginalShadowGControl.actual_shadowG⟩
  else
    if hord : r.order = .pos then
      if hdir : r.mechanism = .direct then
        ⟨resetForce (attachDirectId (BlockDiagShadowG.model none)) u spec,
          transport_base (attachDirectId_compatible _ _ BlockDiagShadowG.compatible_none rfl rfl) r
            (Or.inl hdir.symm) (tri_ne_pos_le hgie) (Or.inl hord.symm),
          resetForce_shadowG _ u spec (attachDirectId_shadowG _ rfl (BlockDiagShadowG.actual_shadowG none))⟩
      else
        ⟨resetForce (BlockDiagShadowG.model none) u spec,
          transport_base BlockDiagShadowG.compatible_none r
            (mech_ne_direct_le hdir) (tri_ne_pos_le hgie) (Or.inl hord.symm),
          resetForce_shadowG _ u spec (BlockDiagShadowG.actual_shadowG none)⟩
    else
      if hdir : r.mechanism = .direct then
        ⟨resetForce (attachDirectId OriginalFourthRowSet.shadowModel) u spec,
          transport_base (attachDirectId_compatible _ _ (OriginalFourthRowSet.actual_shadow_compatible .gpt) rfl rfl) r
            (Or.inl hdir.symm) (tri_ne_pos_le hgie) (tri_ne_pos_le hord),
          resetForce_shadowG _ u spec (attachDirectId_shadowG _ rfl OriginalFourthRowSet.actual_shadowG)⟩
      else
        ⟨resetForce OriginalFourthRowSet.shadowModel u spec,
          transport_base (OriginalFourthRowSet.actual_shadow_compatible .gpt) r
            (mech_ne_direct_le hdir) (tri_ne_pos_le hgie) (tri_ne_pos_le hord),
          resetForce_shadowG _ u spec OriginalFourthRowSet.actual_shadowG⟩

/-- Transport the single headline `.shadowG` decision across all 45 rows with
`r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos`. -/
def headlineShadowGMembership
    (headlineShadowG : Membership (OriginalDisjointControl.row .gpt) .shadowG)
    (r : Row) (h : r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos) :
    Membership r .shadowG :=
  match headlineShadowG with
  | .supported m hm hsg =>
    let u : ℝ := if r.med = .neg then 100 else 1
    let spec : SpectralSource :=
      if r.hybrid = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral
    have hm' := resetForce_compatible (OriginalDisjointControl.row .gpt) m hm r.med r.hybrid r.comparator
    have hrow : {OriginalDisjointControl.row .gpt with
        med := r.med, hybrid := r.hybrid, comparator := r.comparator} = r := by
      cases r; simp only [OriginalDisjointControl.row] at *; rcases h with ⟨rfl, rfl, rfl⟩; rfl
    .supported (resetForce m u spec) (hrow ▸ hm') (resetForce_shadowG m u spec hsg)
  | .excluded hex =>
    .excluded fun m hm hsg => by
      have hm' := resetForce_compatible r m hm .pos .unknown .gpt
      have hrow : {r with med := .pos, hybrid := .unknown, comparator := .gpt} =
          OriginalDisjointControl.row .gpt := by
        cases r; simp only [OriginalDisjointControl.row] at *; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      exact hex (resetForce m 1 OriginalNullWitness.spectral) (hrow ▸ hm')
        (resetForce_shadowG m 1 OriginalNullWitness.spectral hsg)

/-! ### Section 4: Complete `RowEvidence` constructors (1,170 unconditional; all 1,215 conditional on 1 bit) -/

def inhabitationEvidence (r : Row) : Inhabitation r :=
  .inhabited (joinWitness r).1 (joinWitness r).2.1

def modelCoverageEvidence (r : Row) : ModelCoverage r :=
  if hdir : r.mechanism = .direct then
    .covered fun _ _ => ⟨.foreclosure, direct_foreclosure r hdir⟩
  else
    let w := joinWitness r
    let hres := OriginalCoverage.expanded_erasure_unclassified r w.1 w.2.1
      (not_foreclosure_of_ne_direct r hdir)
    .residual _ hres.1 hres.2

def foreclosureMembership (r : Row) : Membership r .foreclosure :=
  if hdir : r.mechanism = .direct then
    .supported (joinWitness r).1 (joinWitness r).2.1 (direct_foreclosure r hdir)
  else
    .excluded fun _ _ hf => not_foreclosure_of_ne_direct r hdir hf

/-- Unconditional `RowEvidence r` for all 1,170 rows outside `(seqAGBG, GIE+, TO+)`. -/
def rowEvidenceUnconditional (r : Row)
    (h : ¬ (r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos)) : RowEvidence r where
  inhabitation := inhabitationEvidence r
  modelCoverage := modelCoverageEvidence r
  membership
    | .join => .supported (joinWitness r).1 (joinWitness r).2.1 (joinWitness r).2.2
    | .shadowQ => .supported (shadowQWitness r).1 (shadowQWitness r).2.1 (shadowQWitness r).2.2
    | .shadowG =>
      let w := shadowGWitnessNonHeadline r h
      .supported w.1 w.2.1 w.2.2
    | .foreclosure => foreclosureMembership r

/-- Complete 1,215-row `RowEvidence` consumer directly usable by
`Stage4Argument.argument_delivery`, parameterized solely by the single open
headline `.shadowG` decision on `OriginalDisjointControl.row .gpt`. -/
def allRowsEvidence
    (headlineShadowG : Membership (OriginalDisjointControl.row .gpt) .shadowG)
    (r : Row) : RowEvidence r :=
  if h : r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos then
    { inhabitation := inhabitationEvidence r
      modelCoverage := modelCoverageEvidence r
      membership := fun ell => match ell with
        | .join => .supported (joinWitness r).1 (joinWitness r).2.1 (joinWitness r).2.2
        | .shadowQ => .supported (shadowQWitness r).1 (shadowQWitness r).2.1 (shadowQWitness r).2.2
        | .shadowG => headlineShadowGMembership headlineShadowG r h
        | .foreclosure => foreclosureMembership r }
  else
    rowEvidenceUnconditional r h

/-! ### Section 5: Complete 1,215-row semantic census & structural corollaries -/

def isHeadlineShadowGRow (r : Row) : Bool :=
  r.mechanism == .seqAGBG && r.gie == .pos && r.order == .pos

private theorem sum_flatMap_eq {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem sum_ite_const (k : ℕ) (l : List Bool) :
    (l.map fun b => if b then k else 0).sum = k * (l.filter id).length := by
  induction l with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih, Nat.mul_succ, Nat.add_comm]

private theorem filter_length_factor (p : Mechanism → Tri → Tri → Bool) :
    (allRows.filter (fun r => p r.mechanism r.gie r.order)).length =
      45 * ((allMechanism.flatMap fun a => allTri.flatMap fun e1 => allTri.map fun e2 =>
        p a e1 e2).filter id).length := by
  have hcomp (e0 : Tri) (a : Mechanism) (e1 e2 e3 : Tri) :
      ((allComparator.map fun κ =>
        ({ med := e0, mechanism := a, gie := e1, order := e2, hybrid := e3, comparator := κ } : Row)).filter
        (fun r => p r.mechanism r.gie r.order)).length = if p a e1 e2 then 5 else 0 := by
    cases hp : p a e1 e2 <;> simp [allComparator, hp]
  have hhyb (e0 : Tri) (a : Mechanism) (e1 e2 : Tri) :
      ((allTri.flatMap fun e3 => allComparator.map fun κ =>
        ({ med := e0, mechanism := a, gie := e1, order := e2, hybrid := e3, comparator := κ } : Row)).filter
        (fun r => p r.mechanism r.gie r.order)).length = if p a e1 e2 then 15 else 0 := by
    rw [List.filter_flatMap, List.length_flatMap]
    simp only [hcomp]
    cases p a e1 e2 <;> simp [allTri]
  have h2 (e0 : Tri) :
      ((allMechanism.flatMap fun a => allTri.flatMap fun e1 => allTri.flatMap fun e2 =>
        allTri.flatMap fun e3 => allComparator.map fun κ =>
          ({ med := e0, mechanism := a, gie := e1, order := e2, hybrid := e3, comparator := κ } : Row)).filter
        (fun r => p r.mechanism r.gie r.order)).length =
      15 * ((allMechanism.flatMap fun a => allTri.flatMap fun e1 => allTri.map fun e2 =>
        p a e1 e2).filter id).length := by
    rw [← sum_ite_const 15]
    simp only [List.map_flatMap, sum_flatMap_eq]
    rw [List.filter_flatMap, List.length_flatMap]
    congr 1; apply List.map_congr_left; intro a _
    rw [List.filter_flatMap, List.length_flatMap]
    congr 1; apply List.map_congr_left; intro e1 _
    rw [List.filter_flatMap, List.length_flatMap, List.map_map]
    congr 1; apply List.map_congr_left; intro e2 _
    exact hhyb e0 a e1 e2
  rw [allRows, List.filter_flatMap, List.length_flatMap]
  rw [show (List.map (fun e0 => (List.filter (fun r => p r.mechanism r.gie r.order)
      (allMechanism.flatMap fun a => allTri.flatMap fun e1 => allTri.flatMap fun e2 =>
        allTri.flatMap fun e3 => allComparator.map fun κ =>
          ({ med := e0, mechanism := a, gie := e1, order := e2, hybrid := e3, comparator := κ } : Row))).length) allTri) =
      List.map (fun _ => 15 * ((allMechanism.flatMap fun a => allTri.flatMap fun e1 => allTri.map fun e2 =>
        p a e1 e2).filter id).length) allTri from List.map_congr_left fun e0 _ => h2 e0]
  simp only [allTri, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem census_counts :
    allRows.length = 1215 ∧
    (allRows.filter (fun r => r.mechanism == .direct)).length = 405 ∧
    (allRows.filter (fun r => r.mechanism != .direct)).length = 810 ∧
    (allRows.filter (fun r => !isHeadlineShadowGRow r)).length = 1170 ∧
    (allRows.filter isHeadlineShadowGRow).length = 45 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := filter_length_factor (fun _ _ _ => true)
    have hall : allRows.filter (fun _ => true) = allRows := by simp
    rw [hall] at h; rw [h]; decide
  · rw [filter_length_factor (fun a _ _ => a == .direct)]; decide
  · rw [filter_length_factor (fun a _ _ => a != .direct)]; decide
  · unfold isHeadlineShadowGRow
    rw [filter_length_factor (fun a e1 e2 => !(a == .seqAGBG && e1 == .pos && e2 == .pos))]; decide
  · unfold isHeadlineShadowGRow
    rw [filter_length_factor (fun a e1 e2 => a == .seqAGBG && e1 == .pos && e2 == .pos)]; decide

theorem every_row_inhabited (r : Row) : semantics.RowNonempty r :=
  ⟨(joinWitness r).1, (joinWitness r).2.1⟩

theorem foreclosure_iff_direct (r : Row) : ForeclosurePredicate r ↔ r.mechanism = .direct := by
  constructor
  · intro hf
    by_contra hne
    exact not_foreclosure_of_ne_direct r hne hf
  · exact direct_foreclosure r

theorem covered_iff_direct (r : Row) : semantics.Covered r ↔ r.mechanism = .direct := by
  rw [OriginalCoverage.covered_iff, foreclosure_iff_direct]
  constructor
  · rintro (he | hd)
    · obtain ⟨m, hm⟩ := every_row_inhabited r
      change m ∈ B r at hm
      rw [he] at hm
      exact (Set.notMem_empty m hm).elim
    · exact hd
  · exact Or.inr

/-- Exact supported label set on all 1,170 unconditional rows. -/
theorem nonHeadline_supported_exact (r : Row)
    (h : ¬ (r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos)) :
    V r = if r.mechanism = .direct then
      {Label.join, Label.shadowQ, Label.shadowG, Label.foreclosure}
    else
      {Label.join, Label.shadowQ, Label.shadowG} := by
  have he := (rowEvidenceUnconditional r h).labels_exact.symm
  rw [he]
  ext ell
  split_ifs with hdir
  · cases ell <;> simp [RowEvidence.labels, rowEvidenceUnconditional, foreclosureMembership, hdir]
  · cases ell <;> simp [RowEvidence.labels, rowEvidenceUnconditional, foreclosureMembership, hdir]

/-- Structural no-conclusive theorem for the entire frozen 1,215-row table:
non-direct rows fail `Covered`, while direct rows support both `.join` and
`.foreclosure`, failing `UniqueLabel`. -/
theorem no_row_conclusive (r : Row) (ell : Label) :
    semantics.report r ≠ .conclusive ell := by
  intro hrep
  obtain ⟨rfl, hf⟩ := OriginalCoverage.conclusive_requires_foreclosure r ell hrep
  obtain ⟨_, _, _, huniq, _, _⟩ := (semantics.report_eq_iff r _).mp hrep
  have hjoin : Label.join ∈ V r := ⟨(joinWitness r).1, (joinWitness r).2.1, (joinWitness r).2.2⟩
  have heq : Label.join = Label.foreclosure := (huniq .join).mp hjoin
  cases heq

/-! ### Section 6: Target Families 1–5 and all 5 discriminating controls -/

/-- Target Families 2, 3, 4, 5 are 100% unconditionally covered by `rowEvidenceUnconditional`. -/
theorem target_families_2_to_5_unconditional (family : TargetFamily) (r : Row)
    (hf : family ≠ .sharedPositive) (hr : family.Contains r) :
    ¬ (r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos) := by
  intro ⟨_, hgie, hord⟩
  cases family with
  | sharedPositive => exact hf rfl
  | undetectedOrder =>
    have ho : r.order = .neg := hr.2.2.2.1
    rw [hord] at ho; cases ho
  | positiveHybrid =>
    have hg : r.gie = .neg := hr.2.1
    rw [hgie] at hg; cases hg
  | lawfulWeak =>
    have hg : r.gie = .neg := hr.2.1
    rw [hgie] at hg; cases hg
  | upperBound =>
    have hg : r.gie = .neg := hr.2.1
    rw [hgie] at hg; cases hg

/-- Bundled delivery of the 1,215-row census, Target Families 2–5 unconditional
coverage, Target Family 1 reduction, and all 5 §6.2 discriminating controls. -/
theorem verdict_instances_delivery :
    (∀ r : Row, semantics.RowNonempty r) ∧
    (∀ r : Row, ForeclosurePredicate r ↔ r.mechanism = .direct) ∧
    (∀ r : Row, semantics.Covered r ↔ r.mechanism = .direct) ∧
    (∀ r : Row, ∀ ell : Label, semantics.report r ≠ .conclusive ell) ∧
    (∀ r : Row, ¬ (r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos) →
      V r = if r.mechanism = .direct then
        {Label.join, Label.shadowQ, Label.shadowG, Label.foreclosure}
      else {Label.join, Label.shadowQ, Label.shadowG}) ∧
    (∀ r : Row, r.mechanism = .seqAGBG → r.gie = .pos → r.order = .pos →
      Label.join ∈ V r ∧ Label.shadowQ ∈ V r ∧ Label.foreclosure ∉ V r ∧
      (Label.shadowG ∈ V r ↔ Label.shadowG ∈ V (OriginalDisjointControl.row .gpt))) ∧
    -- Control 1: Disjoint-system witness
    (OriginalDisjointControl.model ∈ B (OriginalDisjointControl.row .gpt) ∧
      ¬ SharedWordLaw OriginalDisjointControl.model) ∧
    -- Control 2: Undetected order (Target Family 2)
    (V PositivePackage.Physics.row = {Label.join, Label.shadowQ, Label.shadowG} ∧
      semantics.report PositivePackage.Physics.row = .undetermined .unclassifiedModel) ∧
    -- Control 3: Hybrid noise (Target Family 3)
    (V (OriginalNoiseAlternative.row .gpt) = {Label.join, Label.shadowQ, Label.shadowG} ∧
      semantics.report (OriginalNoiseAlternative.row .gpt) = .undetermined .unclassifiedModel) ∧
    -- Control 4: All-negative lawful mediator (Target Family 5)
    (V (OriginalNullWitness.row .gpt) = {Label.join, Label.shadowQ, Label.shadowG} ∧
      semantics.report (OriginalNullWitness.row .gpt) = .undetermined .noContact) ∧
    -- Control 5: Weak controlled phase
    (LawfulCompatible (OriginalNullWitness.row .gpt) OriginalWeakPhase.model) := by
  refine ⟨every_row_inhabited, foreclosure_iff_direct, covered_iff_direct, no_row_conclusive,
    nonHeadline_supported_exact, ?_,
    ⟨OriginalDisjointControl.actual_compatible .gpt, OriginalDisjointControl.no_frozen_same_system_adapter⟩,
    ⟨OriginalPositiveRowReturn.actual_supported_exact, OriginalPositiveRowReturn.actual_report_unclassified⟩,
    ⟨OriginalCQPositiveRowSet.actual_supported_exact .gpt, OriginalNoiseCoverage.actual_report_unclassified .gpt⟩,
    ⟨OriginalFifthRowSet.actual_supported_exact .gpt, OriginalNullWitness.original_report_noContact .gpt⟩,
    OriginalWeakPhase.actual_lawful_compatible .gpt⟩
  intro r hmech hgie hord
  refine ⟨⟨(joinWitness r).1, (joinWitness r).2.1, (joinWitness r).2.2⟩,
    ⟨(shadowQWitness r).1, (shadowQWitness r).2.1, (shadowQWitness r).2.2⟩, ?_,
    headline_shadowG_iff r hmech hgie hord⟩
  rintro ⟨_, _, hf⟩
  exact not_foreclosure_of_ne_direct r (by rw [hmech]; decide) hf

end SixBirdsQGGR.Verdict.Instances
end

#print axioms SixBirdsQGGR.Verdict.Instances.joinWitness
#print axioms SixBirdsQGGR.Verdict.Instances.shadowQWitness
#print axioms SixBirdsQGGR.Verdict.Instances.shadowGWitnessNonHeadline
#print axioms SixBirdsQGGR.Verdict.Instances.rowEvidenceUnconditional
#print axioms SixBirdsQGGR.Verdict.Instances.allRowsEvidence
#print axioms SixBirdsQGGR.Verdict.Instances.census_counts
#print axioms SixBirdsQGGR.Verdict.Instances.every_row_inhabited
#print axioms SixBirdsQGGR.Verdict.Instances.foreclosure_iff_direct
#print axioms SixBirdsQGGR.Verdict.Instances.covered_iff_direct
#print axioms SixBirdsQGGR.Verdict.Instances.nonHeadline_supported_exact
#print axioms SixBirdsQGGR.Verdict.Instances.no_row_conclusive
#print axioms SixBirdsQGGR.Verdict.Instances.verdict_instances_delivery
