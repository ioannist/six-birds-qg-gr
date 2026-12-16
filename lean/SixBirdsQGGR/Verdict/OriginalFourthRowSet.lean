import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.ConcreteTier3Records
import SixBirdsQGGR.Verdict.OriginalClassicalMediator
import SixBirdsQGGR.Verdict.OriginalShadowGControl

/-! The full supported set of the original fourth seqAGBG row. The JOIN
experiment changes only the AB observation point in the full certified family.
The geometry shadow uses a separate, fixed raw preparation on the same bus. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.OriginalFourthRowSet
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

private abbrev core := PositiveBusBridge.core
private def rho : Density Classification.Path := Density.basis ((0, 0) : Classification.Path)
private def repoint (p : FrozenCarrier.Preparation core) (dom : Domain core) : Model :=
  {PositivePackage.Frame.model with point := p, domain := dom}

private def joinPoint : FrozenCarrier.Preparation core :=
  {PositivePackage.Frame.model.point with matter := rho}

/-- The certified JOIN family with a product input at its observation point. -/
def joinModel : Model := repoint joinPoint PositivePackage.Frame.model.domain

private def shadowPoint : FrozenCarrier.Preparation core :=
  ⟨rho, PositiveBusBridge.halfMediator, Parents.basisTarget 0, Parents.basisTarget_normalized 0⟩

private def shadowDomain : Domain core :=
  ⟨some rho, some ⟨shadowPoint.target, shadowPoint.target_normalized⟩,
    some shadowPoint.mediator, true⟩

/-- The same bus with all three raw preparation choices fixed independently. -/
def shadowModel : Model := repoint shadowPoint shadowDomain

private theorem rho_separable : Classification.SeparableMatrix rho.matrix := by
  refine ⟨1, fun _ => 1, fun _ => Density.basis 0, fun _ => Density.basis 0, ?_, ?_, ?_⟩
  · intro i
    exact zero_le_one
  · simp
  · simpa [rho] using ConcreteTier3Records.basis_tensor (0 : Process.Qubit) (0 : Process.Qubit)

private theorem cz_fixes_rho :
    PositiveBusBridge.cz * rho.matrix * PositiveBusBridge.czᴴ = rho.matrix := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [PositiveBusBridge.cz, RetainedQubitFamilies.phaseSign, rho, Density.basis_matrix,
      Matrix.diagonal_apply, Matrix.single_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem negativity_zero : negativity (Classification.partialTranspose rho.matrix) = 0 := by
  have positive := Classification.separable_partialTranspose_positive _ rho_separable
  have trace : Matrix.trace (Classification.partialTranspose rho.matrix) = 1 := rho.trace_one
  rw [negativity_eq_sum_negative _ positive.isHermitian trace]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_left (neg_nonpos.mpr (positive.eigenvalues_nonneg i))

private theorem selected_tensor (m : Model) (p : FrozenCarrier.Preparation m.core)
    (S : CMatrix Process.Qubit Process.Qubit) (R : CMatrix Classification.Path Classification.Path)
    (density : (temporalDensity m p).matrix = S ⊗ₖ R) (z : Process.Qubit) :
    temporalSelected m p z =
      Matrix.trace (TemporalTest.orderProjector z * S * (TemporalTest.orderProjector z)ᴴ) • R := by
  change partialTraceRight
    ((((TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)) *
      (temporalDensity m p).matrix *
      (TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Process.Qubit Classification.Path).symm
        (Equiv.prodComm Process.Qubit Classification.Path).symm) = _
  rw [density, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  change (∑ c : Process.Qubit, (TemporalTest.orderProjector z * S *
    (TemporalTest.orderProjector z)ᴴ) c c * R i j) = _
  exact (Finset.sum_mul _ _ _).symm

private theorem point_density (p : FrozenCarrier.Preparation core) (dom : Domain core) :
    (temporalDensity (repoint p dom) p).matrix = p.mediator.matrix ⊗ₖ p.matter.matrix := by
  change (1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path)) *
    ((FrozenCarrier.orderControl core p).matrix ⊗ₖ p.matter.matrix) * 1ᴴ = _
  rw [PositiveBusBridge.control_matrix]
  simp

private theorem join_selected (z : Process.Qubit) :
    temporalSelected joinModel joinModel.point z = if z = 0 then rho.matrix else 0 := by
  have old := PositivePackage.Physics.temporal_selected z
  rw [selected_tensor _ _ _ _ PositivePackage.Physics.temporal_density z] at old
  have scalar := congrArg Matrix.trace old
  rw [Matrix.trace_smul, Classification.productInput.trace_one, smul_eq_mul, mul_one] at scalar
  have density : (temporalDensity joinModel joinModel.point).matrix =
      WitnessModel.control.matrix ⊗ₖ rho.matrix :=
    point_density joinPoint PositivePackage.Frame.model.domain
  rw [selected_tensor joinModel joinModel.point _ _ density z]
  by_cases hz : z = 0
  · simp [hz, Classification.productInput.trace_one] at scalar
    simp [hz, scalar]
  · simp [hz] at scalar
    simp [hz, scalar]

private theorem shadow_selected (z : Process.Qubit) :
    temporalSelected shadowModel shadowModel.point z = (1/2 : ℂ) • rho.matrix := by
  have old := OriginalShadowGControl.temporal_selected z
  rw [selected_tensor _ _ _ _ OriginalShadowGControl.temporal_density z] at old
  have scalar := congrArg Matrix.trace old
  rw [Matrix.trace_smul, Matrix.trace_smul, Classification.productInput.trace_one,
    smul_eq_mul, mul_one, Complex.real_smul, mul_one] at scalar
  have density : (temporalDensity shadowModel shadowModel.point).matrix =
      PositiveBusBridge.halfMediator.matrix ⊗ₖ rho.matrix :=
    point_density shadowPoint shadowDomain
  rw [selected_tensor shadowModel shadowModel.point _ _ density z]
  norm_num at scalar
  rw [scalar]

private theorem rho_score :
    (Matrix.trace (TemporalTest.chshOperator * rho.matrix)).re = -Real.sqrt 2 := by
  rw [show rho.matrix = Matrix.single ((0,0) : Classification.Path) (0,0) (1 : ℂ)
    from Density.basis_matrix _, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
  have root_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have square : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  norm_num [TemporalTest.chshOperator, TemporalTest.c10, TemporalTest.c11, TemporalTest.c20,
    TemporalTest.c21, TemporalTest.y, TemporalTest.z, Classification.pauliZ, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, ← Complex.ofReal_inv]
  field_simp
  nlinarith [square]

private theorem sqrt_margin : Real.sqrt 2 + (1/100 : ℝ) ≤ 2 := by
  have square : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg (2 : ℝ)]

private theorem join_temporal : temporalCompatible .neg joinModel := by
  have mass (z : Process.Qubit) : bellMass joinModel joinModel.point z = if z = 0 then 1 else 0 := by
    change (Matrix.trace (temporalSelected joinModel joinModel.point z)).re = _
    rw [join_selected]
    split_ifs <;> simp [rho.trace_one]
  refine ⟨⟨0, by rw [mass]; norm_num [TemporalTest.branchSensitivity]⟩, ?_⟩
  intro z observed
  change (1/100 : ℝ) ≤ bellMass joinModel joinModel.point z at observed
  have hz : z = 0 := by
    by_contra h
    rw [mass, if_neg h] at observed
    norm_num at observed
  change |(Matrix.trace (TemporalTest.chshOperator *
      temporalSelected joinModel joinModel.point z)).re /
      (Matrix.trace (temporalSelected joinModel joinModel.point z)).re| + (1/100 : ℝ) ≤ 2
  rw [join_selected, if_pos hz, rho.trace_one, Complex.one_re, div_one, rho_score, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_margin

private theorem shadow_temporal : temporalCompatible .neg shadowModel := by
  have mass (z : Process.Qubit) : bellMass shadowModel shadowModel.point z = 1/2 := by
    change (Matrix.trace (temporalSelected shadowModel shadowModel.point z)).re = _
    rw [shadow_selected, Matrix.trace_smul, rho.trace_one]
    norm_num [smul_eq_mul, Complex.div_re]
  refine ⟨⟨0, by rw [mass]; norm_num [TemporalTest.branchSensitivity]⟩, ?_⟩
  intro z _
  change |(Matrix.trace (TemporalTest.chshOperator *
      temporalSelected shadowModel shadowModel.point z)).re /
      (Matrix.trace (temporalSelected shadowModel shadowModel.point z)).re| + (1/100 : ℝ) ≤ 2
  rw [shadow_selected, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, rho.trace_one]
  have scalar (w : ℂ) : ((1/2 : ℂ) • w).re = (1/2 : ℝ) * w.re := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_one, ← Complex.ofReal_div]
    simp [smul_eq_mul, Complex.mul_re]
  rw [scalar, scalar, rho_score, Complex.one_re, mul_one]
  have cancel : (1/2 : ℝ) * -Real.sqrt 2 / (1/2) = -Real.sqrt 2 := by ring
  rw [cancel, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_margin

private theorem compatible (p : FrozenCarrier.Preparation core) (dom : Domain core)
    (matter : p.matter = rho) (allowedPoint : allowed (repoint p dom) p)
    (temporal : temporalCompatible .neg (repoint p dom)) (comparator : Comparator) :
    repoint p dom ∈ B (OriginalClassicalMediator.row comparator) := by
  have separable : Classification.SeparableMatrix p.matter.matrix := by
    rw [matter]
    exact rho_separable
  refine ⟨⟨trivial, allowedPoint, PositivePackage.Core.actual_admitted.2.2.1, ?_⟩, ?_, ?_⟩
  · intro q hq
    have legal := PositivePackage.Core.actual_admitted.2.2.2 q hq
    cases q <;> exact legal
  · exact ⟨⟨rfl, fun _ => separable⟩, PositivePackage.Physics.actual_newton,
      PositivePackage.Physics.actual_generator_law, fun _ =>
        ⟨OriginalNullWitness.actual_zych_law, PositivePackage.Physics.actual_shared_temporal,
          separable⟩,
      fun _ => ⟨OriginalNullWitness.actual_spectral_law, PositivePackage.Physics.actual_hybrid_coupling⟩⟩
  · refine ⟨?_, ?_, temporal, ?_⟩
    · change (1/40 : ℝ) + 1/1000 < forceSignal PositivePackage.Physics.model
      rw [PositivePackage.Physics.actual_force_signal]
      norm_num
    · change negativity (Classification.partialTranspose
          (FrozenCarrier.nativeOutput core p).marginalRight.matrix) + (1/1000 : ℝ) ≤ 1/100
      rw [PositiveBusBridge.native_matter, matter, cz_fixes_rho, negativity_zero]
      norm_num
    · change predictedPSD OriginalNullWitness.spectral 100 +
        (1/100 : ℝ) * (1/(10 : ℝ)^23)^2 ≤ (1/(10 : ℝ)^23)^2
      rw [OriginalNullWitness.spectral_signal_zero]
      norm_num

theorem actual_join_compatible (comparator : Comparator) :
    joinModel ∈ B (OriginalClassicalMediator.row comparator) := by
  apply compatible joinPoint _ rfl ?_ join_temporal comparator
  apply (PositiveBusBridge.allowed_iff _).mpr
  intro c
  change 0 < (WitnessModel.control.matrix c c).re
  rw [WitnessModel.control_entry]
  norm_num

/-- Only the indexed assay constructor is rebuilt. Its entries and the entire
strict certificate still quantify over the accepted full preparation family. -/
theorem actual_join : JoinPredicate joinModel := by
  obtain ⟨shared, assay, d, matching, refinement, schedule, program, probe, sources, preparationCost,
    readoutCost, paid, unit, debit, recognizeQ, recognizeG, preparation, certificate⟩ :=
      PositivePackage.Core.actual_JoinPredicate
  cases assay with
  | mk entries =>
    have query_same (q : Query core) (j : State joinModel) :
        queryValue joinModel q j = queryValue PositivePackage.Frame.model q j := by
      cases q <;> rfl
    have query_cost_same (q : Query core) :
        queryCost joinModel q = queryCost PositivePackage.Frame.model q := by
      cases q <;> rfl
    have cost_same : assayCost joinModel ⟨entries⟩ =
        assayCost PositivePackage.Frame.model ⟨entries⟩ := by
      unfold assayCost
      apply congrArg (fun cost : ℕ => 1 + cost)
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry _
      exact query_cost_same (joinModel.menu.get entry.1)
    have assay_same : assayValue joinModel ⟨entries⟩ =
        assayValue PositivePackage.Frame.model ⟨entries⟩ := by
      funext j
      unfold assayValue
      apply congrArg List.sum
      apply List.map_congr_left
      intro entry _
      exact congrArg (fun value => entry.2 * value) (query_same (joinModel.menu.get entry.1) j)
    have answer_same : geometryAnswer joinModel =
        geometryAnswer PositivePackage.Frame.model := by
      funext q v
      rcases q with ((i | e) | (c | (t | t))) <;> obtain ⟨g, w⟩ := v <;> cases g <;> rfl
    have claim_same : claimAnswer joinModel = claimAnswer PositivePackage.Frame.model := by
      funext q j
      cases q with
      | inl q => rfl
      | inr q =>
        unfold claimAnswer
        rw [answer_same] <;> rfl
    have table_same (j : State joinModel) :
        (fun i => queryValue joinModel (joinModel.menu.get i) j) =
          (fun i => queryValue PositivePackage.Frame.model (PositivePackage.Frame.model.menu.get i) j) :=
      funext fun i => query_same (joinModel.menu.get i) j
    refine ⟨shared, ⟨entries⟩, d, ?_, refinement, schedule, program, ?_, sources,
      preparationCost, ?_, ?_, unit, ?_, ?_, ?_, preparation, certificate⟩
    · simpa only [Matching, answer_same, claim_same] using matching
    · rw [assay_same]
      exact probe
    · rw [cost_same]
      exact readoutCost
    · intro j
      rw [cost_same]
      exact paid j
    · rw [cost_same]
      exact debit
    · obtain ⟨decode, returns⟩ := recognizeQ
      refine ⟨decode, ?_⟩
      intro j
      exact (congrArg decode (table_same j)).trans (returns j)
    · obtain ⟨decode, returns⟩ := recognizeG
      refine ⟨decode, ?_⟩
      intro j
      exact (congrArg decode (table_same j)).trans (returns j)

private theorem shadow_allowed (p : FrozenCarrier.Preparation core) :
    allowed shadowModel p ↔ p = shadowPoint := by
  constructor
  · intro h
    have hm : p.matter = shadowPoint.matter := h.1
    have ht : p.target = shadowPoint.target := congrArg Subtype.val h.2.1
    have hg : p.mediator = shadowPoint.mediator := h.2.2.1
    cases p with
    | mk matter mediator target hn =>
      change matter = shadowPoint.matter at hm
      change target = shadowPoint.target at ht
      change mediator = shadowPoint.mediator at hg
      subst matter
      subst target
      subst mediator
      rfl
  · rintro rfl
    refine ⟨rfl, rfl, rfl, trivial, ?_⟩
    intro _ c
    change 0 < ((FrozenCarrier.orderControl core shadowPoint).matrix c c).re
    rw [PositiveBusBridge.control_matrix]
    change 0 < (OriginalShadowGControl.half.matrix c c).re
    rw [OriginalShadowGControl.half_diagonal c]
    norm_num

theorem actual_shadow_compatible (comparator : Comparator) :
    shadowModel ∈ B (OriginalClassicalMediator.row comparator) :=
  compatible shadowPoint _ rfl ((shadow_allowed _).mpr rfl) shadow_temporal comparator

private def shadowPreparation : Preparation shadowModel := ⟨shadowPoint, (shadow_allowed _).mpr rfl⟩
private def shadowState : State shadowModel := actualState shadowModel shadowPreparation

private theorem unique_shadow (j : State shadowModel) : j = shadowState := by
  obtain ⟨p, hp⟩ := j.property
  apply Subtype.ext
  rw [← hp]
  change FrozenCarrier.jointReadout core p.val = _
  rw [(shadow_allowed p.val).mp p.property]
  rfl

private theorem shadow_fixed (j : State shadowModel) : dephaseObject shadowModel j.val = j.val := by
  rw [unique_shadow j]
  apply Prod.ext
  · change nativeOrderPinch PositiveBusBridge.model (FrozenCarrier.nativeOutput core shadowPoint).matrix =
      (FrozenCarrier.nativeOutput core shadowPoint).matrix
    rw [PositiveBusBridge.pinched_native, PositiveBusBridge.native_matrix]
    change (_ ⊗ₖ diagonalControl PositiveBusBridge.halfMediator.matrix) = _
    rw [OriginalShadowGControl.half_diagonal_control]
    rfl
  · change dephase (switch shadowPoint.target
      (FrozenCarrier.orderControl core shadowPoint).matrix) =
        switch shadowPoint.target (FrozenCarrier.orderControl core shadowPoint).matrix
    simp only [PositiveBusBridge.control_matrix, dephase_switch]
    change switch shadowPoint.target (diagonalControl OriginalShadowGControl.half.matrix) =
      switch shadowPoint.target OriginalShadowGControl.half.matrix
    rw [OriginalShadowGControl.half_diagonal_control]

private def singletonPackage (m : Model) (j0 : State m) : Package m where
  laws := {
    qU := represented m
    interpretA := id
    observeA := quantum m
    interpretB := id
    observeB := geometry m
    πA := quantumObject m
    πB := geometryObject m
    routeUA := dephaseObject m
    routeUB := dephaseObject m
    routeA := id
    routeB := id
    claimA := Sum.inl
    claimB := Sum.inr
    statusA := quantumAnswer
    statusB := geometryAnswer m
    statusU := claimAnswer m
    translateA := fun f => f ∘ quantum m
    translateB := fun f => f ∘ geometry m
    parentFormed := (∀ j ∈ formedA m, j0 = j) ∧ (∀ j ∈ formedB m, j0 = j)
    rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim m) ∧
      Function.Injective (Sum.inr : GeometryQuestion m → Claim m) ∧
      (∀ a b, (Sum.inl a : Claim m) ≠ Sum.inr b)
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject m (dephaseObject m j.val) = quantum m j ∧
      geometryObject m (dephaseObject m j.val) = geometry m j }
  liftA := fun _ => j0
  liftB := fun _ => j0
  liftR := fun _ => j0
  formedA := formedA m
  formedB := formedB m
  formedR := Set.univ
  action _ := id
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Original bus on a fixed physical preparation"
  auditEntries := [6784]

private theorem singleton_law (m : Model) (j0 : State m) (unique : ∀ j, j = j0)
    (fixed : ∀ j : State m, dephaseObject m j.val = j.val) :
    BaseLawful m (singletonPackage m j0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro j
    exact (fixed j).symm
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨v, j, hj⟩
      exact (congrArg (quantum m) (unique j)).symm.trans hj
    · rintro ⟨v, j, hj⟩
      exact (congrArg (geometry m) (unique j)).symm.trans hj
    · rintro ⟨v, j, hj⟩
      exact (congrArg (represented m) (unique j)).symm.trans hj
  · exact ⟨fun j _ => (unique j).symm, fun j _ => (unique j).symm,
      fun j _ => (unique j).symm⟩
  · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩,
      ⟨⟨fun j _ => (unique j).symm, fun j _ => (unique j).symm⟩,
        ⟨quantumObject_dephaseObject m, geometryObject_dephaseObject m⟩,
        ⟨fun _ => rfl, fun _ => rfl⟩,
        ⟨Sum.inl_injective, Sum.inr_injective, by intro a b h; cases h⟩,
        fun _ j => comparison_parent_return m j⟩⟩
  · exact ⟨fun j => fixed j, fun j => fixed j⟩
  · change ("Original bus on a fixed physical preparation" : String) ≠ "" ∧
      ([6784] : List ℕ) ≠ []
    decide
  · intro j
    exact ⟨congrArg (quantum m) (unique j).symm, congrArg (geometry m) (unique j).symm⟩

/-- Actual contextual geometry descent, including every continuation word. -/
theorem actual_shadowG : ShadowGPredicate shadowModel := by
  refine ⟨⟨fun _ => quantum shadowModel shadowState, ?_⟩,
    ⟨singletonPackage shadowModel shadowState, singleton_law _ _ unique_shadow shadow_fixed⟩,
    ?_, ⟨fun _ => quantum shadowModel shadowState, ?_⟩,
    ⟨fun _ => geometry shadowModel shadowState, ?_⟩, ?_⟩
  · intro j
    exact congrArg (quantum shadowModel) (unique_shadow j)
  · intro u v
    refine ⟨fun _ => (futureQuantum shadowModel u v shadowState,
      futureGeometry shadowModel u v shadowState), ?_⟩
    intro j
    exact congrArg (fun k => (futureQuantum shadowModel u v k, futureGeometry shadowModel u v k))
      (unique_shadow j).symm
  · intro j
    exact congrArg (quantum shadowModel) (unique_shadow j).symm
  · intro j
    exact congrArg (geometry shadowModel) (unique_shadow j).symm
  · intro j
    exact ⟨shadowPreparation, (unique_shadow j).symm⟩

theorem actual_supported_exact (comparator : Comparator) :
    V (OriginalClassicalMediator.row comparator) = {Label.join, Label.shadowQ, Label.shadowG} := by
  apply Set.ext
  intro label
  constructor
  · intro supported
    cases label with
    | join => simp
    | shadowQ => simp
    | shadowG => simp
    | foreclosure =>
      obtain ⟨m, _, cert⟩ :=
        (existential_return (OriginalClassicalMediator.row comparator) Label.foreclosure).mp supported
      exact False.elim (OriginalClassicalMediator.no_foreclosure_certificate comparator m cert)
  · intro member
    cases label with
    | join => exact ⟨joinModel, actual_join_compatible comparator, actual_join⟩
    | shadowQ => exact OriginalClassicalMediator.original_shadowQ_member comparator
    | shadowG => exact ⟨shadowModel, actual_shadow_compatible comparator, actual_shadowG⟩
    | foreclosure => simp at member

end SixBirdsQGGR.Verdict.OriginalFourthRowSet
end

#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowSet.actual_join_compatible
#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowSet.actual_join
#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowSet.actual_shadow_compatible
#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowSet.actual_shadowG
#print axioms SixBirdsQGGR.Verdict.OriginalFourthRowSet.actual_supported_exact
