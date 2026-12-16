import Lean.Util.CollectAxioms
import SixBirdsQGGR.Adequacy.LinearRepair
import SixBirdsQGGR.Foundation.Traceless
import SixBirdsQGGR.Process.ContinuationHS
import SixBirdsQGGR.Process.FinalInstrumentControls
import SixBirdsQGGR.Operational.NominalJoinReadouts

/-! SOURCE ONLY. Actual valid-process DIFFERENCE SPAN, inherited real HS energy,
native parent-pair fibers, and the same signed witness's minimum linear repair.
No equality with all physically realizable boundary tangents is asserted. -/
noncomputable section
open scoped BigOperators InnerProductSpace ComplexOrder

namespace SixBirdsQGGR.Process.TangentEnergy
open SixBirdsNeedles.XiCore

abbrev H := HS.HermitianSpace Wire

def validPoint (W : CMatrix Wire Wire) (hW : ProjectorValid W) : H :=
  ContinuationHS.rawState W hW.1.isHermitian

theorem validPoint_matrix (W : CMatrix Wire Wire) (hW : ProjectorValid W) :
    HS.toMatrix (validPoint W hW) = W := rfl

def validDifferences : Set H :=
  {x | ∃ (W V : CMatrix Wire Wire) (hW : ProjectorValid W) (hV : ProjectorValid V),
    x = validPoint W hW - validPoint V hV}

def validProcessDifferenceSpan : Submodule ℝ H := Submodule.span ℝ validDifferences
abbrev Space := ↥validProcessDifferenceSpan

/-! Cache the literal inherited structures; no new norm or energy is chosen.
These four local constants are additional future kernel audit roots. -/
local instance spaceNormedAddCommGroup : NormedAddCommGroup Space :=
  Submodule.normedAddCommGroup validProcessDifferenceSpan
local instance spaceInnerProductSpace : InnerProductSpace ℝ Space :=
  Submodule.innerProductSpace validProcessDifferenceSpan
local instance spaceFiniteDimensional : FiniteDimensional ℝ Space :=
  FiniteDimensional.of_injective validProcessDifferenceSpan.subtype Subtype.val_injective
local instance spaceCompleteSpace : CompleteSpace Space :=
  FiniteDimensional.complete ℝ Space

def inclusion : Space →ₗᵢ[ℝ] H := validProcessDifferenceSpan.subtypeₗᵢ
def inclusionL : Space →L[ℝ] H := inclusion.toContinuousLinearMap
def matrix (x : Space) : CMatrix Wire Wire := HS.toMatrix x.val

theorem matrix_injective : Function.Injective matrix := by
  intro x y h
  exact Subtype.ext (HS.toMatrix_injective h)

theorem difference_mem (W V : CMatrix Wire Wire) (hW : ProjectorValid W)
    (hV : ProjectorValid V) : validPoint W hW - validPoint V hV ∈ validProcessDifferenceSpan :=
  Submodule.subset_span ⟨W,V,hW,hV,rfl⟩

def difference (W V : CMatrix Wire Wire) (hW : ProjectorValid W) (hV : ProjectorValid V) : Space :=
  ⟨validPoint W hW - validPoint V hV, difference_mem W V hW hV⟩

theorem difference_matrix (W V : CMatrix Wire Wire) (hW : ProjectorValid W)
    (hV : ProjectorValid V) : matrix (difference W V hW hV) = W - V := rfl

theorem realTrace_zero (x : Space) : HS.realTrace Wire x.val = 0 := by
  have hi : ∀ y : H, y ∈ validProcessDifferenceSpan → HS.realTrace Wire y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        rcases hz with ⟨W,V,hW,hV,rfl⟩
        change HS.realTrace Wire (validPoint W hW - validPoint V hV) = 0
        rw [map_sub]
        change (Matrix.trace W).re - (Matrix.trace V).re = 0
        rw [hW.2.1,hV.2.1,sub_self]
    | zero => exact map_zero _
    | add y z hy hz iy iz => simp only [map_add,iy,iz,add_zero]
    | smul a y hy iy => simp only [map_smul,iy,smul_zero]
  exact hi x.val x.property

theorem trace_zero (x : Space) : Matrix.trace (matrix x) = 0 :=
  (HS.realTrace_eq_zero_iff x.val).mp (realTrace_zero x)

def tracelessInclusion : Space →ₗᵢ[ℝ] HS.TracelessSpace Wire where
  toFun x := ⟨x.val,realTrace_zero x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem inner_trace (x y : Space) :
    inner ℝ x y = (Matrix.trace (matrix x * matrix y)).re :=
  HS.inner_eq_trace x.val y.val

theorem complex_smul_real (a : ℝ) (W : CMatrix Wire Wire) :
    (a : ℂ) • W = a • W := by
  ext i j
  simp [Complex.real_smul]

theorem discard_linear (a b : ℂ) (W V : CMatrix Wire Wire) :
    discardFinal (a • W + b • V) = a • discardFinal W + b • discardFinal V := by
  ext i j
  simp [discardFinal, Finset.sum_add_distrib] <;> ring

theorem fullConstraints_linear (a b : ℂ) (W V : CMatrix Wire Wire)
    (hW : FullConstraints W) (hV : FullConstraints V) : FullConstraints (a • W + b • V) := by
  rw [fullConstraints_iff,discard_linear]
  exact labConstraints_linear a b _ _ ((fullConstraints_iff W).mp hW) ((fullConstraints_iff V).mp hV)

theorem full_constraints (x : Space) : FullConstraints (matrix x) := by
  have hi : ∀ y : H, y ∈ validProcessDifferenceSpan → FullConstraints (HS.toMatrix y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        rcases hz with ⟨W,V,hW,hV,rfl⟩
        change FullConstraints (W - V)
        simpa only [one_smul,neg_one_smul,sub_eq_add_neg] using
          fullConstraints_linear 1 (-1) W V hW.2.2 hV.2.2
    | zero =>
        change FullConstraints 0
        simpa only [zero_smul,add_zero] using fullConstraints_linear 0 0
          WitnessModel.coherent WitnessModel.coherent
          (switch_full_constraints WitnessModel.target WitnessModel.control.matrix)
          (switch_full_constraints WitnessModel.target WitnessModel.control.matrix)
    | add y z hy hz iy iz =>
        change FullConstraints (HS.toMatrix y + HS.toMatrix z)
        simpa only [one_smul] using fullConstraints_linear 1 1 _ _ iy iz
    | smul a y hy iy =>
        change FullConstraints (a • HS.toMatrix y)
        simpa only [zero_smul,add_zero,complex_smul_real] using
          fullConstraints_linear (a : ℂ) 0 _ _ iy iy
  exact hi x.val x.property

theorem validityProjection_fixed (x : Space) : validityProjection (matrix x) = matrix x :=
  fullConstraints_projection_fixed _ (full_constraints x)

def energy : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space
def cost (x : Space) : ℝ := inner ℝ x (energy x)

theorem energy_adjoint : energy.adjoint = energy := by simp [energy]
theorem cost_norm (x : Space) : cost x = ‖x‖ ^ 2 := by
  simp only [cost,energy,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq]
theorem cost_nonnegative (x : Space) : 0 ≤ cost x := by rw [cost_norm]; positivity
theorem energy_kernel : energy.ker = ⊥ := by
  ext x
  change (x = 0) ↔ x ∈ (⊥ : Submodule ℝ Space)
  simp

theorem null_legal {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : Space →ₗ[ℝ] F) (x : Space) (hx : x ∈ energy.ker) : T x = 0 := by
  change energy x = 0 at hx
  change x = 0 at hx
  rw [hx,map_zero]

theorem energy_pinv : pinv energy = energy := by
  symm
  apply pinv_unique
  · simp [energy]
  · simp [energy]
  · simp [energy]
  · simp [energy]

theorem dephase_valid (W : CMatrix Wire Wire) (hW : ProjectorValid W) : ProjectorValid (dephase W) := by
  rw [← FinalOperations.computational_total]
  exact FinalOperations.computationalInstrument.total_projector_valid W hW

theorem pinch_stable (x : Space) : HS.pinch ContinuationHS.controlLabel x.val ∈ validProcessDifferenceSpan := by
  have hi : ∀ y : H, y ∈ validProcessDifferenceSpan →
      HS.pinch ContinuationHS.controlLabel y ∈ validProcessDifferenceSpan := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        rcases hz with ⟨W,V,hW,hV,rfl⟩
        apply Submodule.subset_span
        refine ⟨dephase W,dephase V,dephase_valid W hW,dephase_valid V hV,?_⟩
        apply HS.toMatrix_injective
        change dephase (W - V) = dephase W - dephase V
        ext i j
        change (if i.2.2.2.2.2 = j.2.2.2.2.2 then W i j - V i j else 0) =
          (if i.2.2.2.2.2 = j.2.2.2.2.2 then W i j else 0) -
            (if i.2.2.2.2.2 = j.2.2.2.2.2 then V i j else 0)
        by_cases hc : i.2.2.2.2.2 = j.2.2.2.2.2
        · simp only [if_pos hc]
        · simp only [if_neg hc,sub_self]
    | zero => simpa only [map_zero] using validProcessDifferenceSpan.zero_mem
    | add y z hy hz iy iz => simpa only [map_add] using validProcessDifferenceSpan.add_mem iy iz
    | smul a y hy iy => simpa only [map_smul] using validProcessDifferenceSpan.smul_mem a iy
  exact hi x.val x.property

def L : Space →L[ℝ] H := HS.pinchContinuous ContinuationHS.controlLabel ∘L inclusionL

theorem L_matrix (x : Space) : HS.toMatrix (L x) = dephase (matrix x) := rfl

def witnessVector : H := HS.hermitianEquiv Wire
  ⟨WitnessModel.witness,MeasurementReturn.witness_hermitian⟩

def target : Space →L[ℝ] ℝ := innerSL ℝ witnessVector ∘L inclusionL

theorem target_return (x : Space) : target x = (WitnessModel.readout (matrix x)).re := by
  rw [target,ContinuousLinearMap.comp_apply,innerSL_apply_apply]
  exact HS.inner_eq_trace witnessVector (inclusionL x)

def scalarCoordinates : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (((MinimumRepair.coordinates 1).symm.toLinearMap).comp
    (LinearMap.pi (fun _ : Fin 1 => (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))).toContinuousLinearMap

def D : Space →L[ℝ] EuclideanSpace ℝ (Fin 1) := scalarCoordinates ∘L target

set_option maxRecDepth 16384 in
theorem D_apply (x : Space) (i : Fin 1) : D x i = target x := rfl

theorem coherentValid : ProjectorValid WitnessModel.coherent :=
  switch_projector_valid WitnessModel.target WitnessModel.target_normalized WitnessModel.control
theorem classicalValid : ProjectorValid WitnessModel.classical :=
  dephase_valid WitnessModel.coherent coherentValid

def hiddenDirection : Space := difference WitnessModel.classical WitnessModel.coherent classicalValid coherentValid

theorem hidden_matrix : matrix hiddenDirection = WitnessModel.classical - WitnessModel.coherent := rfl

theorem hidden_native_zero : L hiddenDirection = 0 := by
  apply HS.toMatrix_injective
  rw [L_matrix,hidden_matrix]
  change dephase (WitnessModel.classical - WitnessModel.coherent) = 0
  ext i j
  have he := congrArg (fun W : CMatrix Wire Wire => W i j) WitnessModel.equal_dephasing
  by_cases h : i.2.2.2.2.2 = j.2.2.2.2.2
  · simpa [dephase,h] using sub_eq_zero.mpr he.symm
  · simp [dephase,h]

theorem hidden_target_two : target hiddenDirection = 2 := by
  rw [target_return,hidden_matrix]
  change (Matrix.trace (WitnessModel.witness * (WitnessModel.classical - WitnessModel.coherent))).re = 2
  rw [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  change (WitnessModel.readout WitnessModel.classical).re -
    (WitnessModel.readout WitnessModel.coherent).re = 2
  rw [WitnessModel.classical_value,WitnessModel.coherent_value]
  norm_num

theorem hidden_nonzero : hiddenDirection ≠ 0 := by
  intro h
  have he := hidden_target_two
  rw [h,map_zero] at he
  norm_num at he

/-- A lawful continuous convex-control path for the named strict direction.
No assertion that every vector of the difference span is a boundary tangent. -/
def processPath (t : ℝ) : CMatrix Wire Wire :=
  t • WitnessModel.classical + (1-t) • WitnessModel.coherent

theorem processPath_return (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    switch WitnessModel.target (Density.mix t ht0 ht1
      (diagonalDensity WitnessModel.control) WitnessModel.control).matrix = processPath t := by
  change switch WitnessModel.target (t • diagonalControl WitnessModel.control.matrix +
    (1-t) • WitnessModel.control.matrix) =
    t • dephase (switch WitnessModel.target WitnessModel.control.matrix) +
      (1-t) • switch WitnessModel.target WitnessModel.control.matrix
  rw [dephase_switch]
  simp only [switch,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem processPath_valid (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ProjectorValid (processPath t) := by
  rw [← processPath_return t ht0 ht1]
  exact switch_projector_valid WitnessModel.target WitnessModel.target_normalized _

theorem processPath_continuous : Continuous processPath := by
  change Continuous (fun t : ℝ => t • WitnessModel.classical + (1-t) • WitnessModel.coherent)
  exact (continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul continuous_const)

theorem processPath_chord : processPath 1 - processPath 0 = matrix hiddenDirection := by
  simp [processPath,hidden_matrix]

theorem actual_residual_nonzero : xi D L ≠ 0 := by
  intro hz
  have hk := ((exact_adequacy D L).1.trans
    ((exact_adequacy D L).2.1.trans (exact_adequacy D L).2.2)).mp hz
  have hd : D hiddenDirection = 0 := hk hidden_native_zero
  have he := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) hd
  norm_num [D_apply,hidden_target_two] at he

theorem hidden_rank_one : MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap = 1 := by
  letI : AddCommGroup L.ker := Submodule.addCommGroup L.ker
  letI : Module ℝ L.ker := Submodule.module L.ker
  letI : FiniteDimensional ℝ
      (LinearMap.range (MinimumRepair.hiddenMap L.toLinearMap D.toLinearMap)) :=
    FiniteDimensional.of_injective
      (LinearMap.range (MinimumRepair.hiddenMap L.toLinearMap D.toLinearMap)).subtype
      Subtype.val_injective
  have hle : MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap ≤ 1 := by
    unfold MinimumRepair.hiddenRank
    simpa using (LinearMap.range (MinimumRepair.hiddenMap L.toLinearMap D.toLinearMap)).finrank_le
  have hn : MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap ≠ 0 := by
    intro hz
    have hb : LinearMap.range (MinimumRepair.hiddenMap L.toLinearMap D.toLinearMap) = ⊥ :=
      Submodule.finrank_eq_zero.mp hz
    have hm : D hiddenDirection ∈ LinearMap.range (MinimumRepair.hiddenMap L.toLinearMap D.toLinearMap) :=
      ⟨⟨hiddenDirection,hidden_native_zero⟩,rfl⟩
    rw [hb] at hm
    change D hiddenDirection = 0 at hm
    have he := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) hm
    norm_num [D_apply,hidden_target_two] at he
  omega

theorem minimum_repair_attained :
    ∃ idx : Fin 1 ↪ Fin 1,
      LinearIndependent ℝ (MinimumRepair.coordinateRows (MinimumRepair.residualCoordinates L D) ∘ idx) ∧
      xi D (joint L (MinimumRepair.addedMeasurement L D idx)) = 0 := by
  have h := MinimumRepair.exists_minimum_repair L D
  rw [hidden_rank_one] at h
  exact h

theorem minimum_schur_repair_attained :
    ∃ idx : Fin 1 ↪ Fin 1,
      xi D L - conditionalCross D (MinimumRepair.addedMeasurement L D idx) L ∘L
        pinv (xi (MinimumRepair.addedMeasurement L D idx) L) ∘L
          (conditionalCross D (MinimumRepair.addedMeasurement L D idx) L).adjoint = 0 := by
  obtain ⟨idx,hi,hz⟩ := minimum_repair_attained
  refine ⟨idx,?_⟩
  rw [← chain_rule,hz]

theorem every_exact_repair_at_least_one {m : ℕ}
    (M : Space →L[ℝ] EuclideanSpace ℝ (Fin m)) (hz : xi D (joint L M) = 0) : 1 ≤ m := by
  simpa only [hidden_rank_one] using MinimumRepair.any_exact_repair_lower_bound L D M hz

theorem zero_target_control : xi (0 : Space →L[ℝ] EuclideanSpace ℝ (Fin 1)) L = 0 := by
  rw [projection_identity,residualMap,ContinuousLinearMap.zero_comp,
    gram,ContinuousLinearMap.zero_comp]

theorem duplicate_native_control {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (B : H →L[ℝ] F) : xi D (joint L (B ∘L L)) = xi D L :=
  same_family_saturation D L B

theorem identity_refinement_control : xi D (ContinuousLinearMap.id ℝ Space) = 0 := by
  apply ((exact_adequacy D (ContinuousLinearMap.id ℝ Space)).1.trans
    ((exact_adequacy D (ContinuousLinearMap.id ℝ Space)).2.1.trans
      (exact_adequacy D (ContinuousLinearMap.id ℝ Space)).2.2)).mpr
  intro x hx
  change x = 0 at hx
  simpa [hx]

theorem parent_reconstruction (W : Parents.Nominal) :
    dephase W.val = ∑ c : Qubit, Parents.qG W c • Parents.qQ W c := by
  let d := Parents.sourceData W
  have hw : W.val = switch d.target d.control.matrix := Parents.sourceData_matrix W
  have hQ (c : Qubit) := conditionalComb_switch_nonzero d.target d.normalized d.control.matrix c (d.nonzero c)
  rw [hw,dephase_branch_decomposition]
  change _ = ∑ c : Qubit, sectorWeight W.val c • conditionalComb W.val c
  simp_rw [hw,sectorWeight_switch d.target d.normalized,hQ]
  simp [Fin.sum_univ_two,branch,branchAB,branchBA]

open Operational.Experiments.Physical.Nominal

theorem native_parent_pair_iff (n m : PositiveCarrier) :
    (quantumParent n = quantumParent m ∧ geometryParent n = geometryParent m) ↔
      Join.refinement n = Join.refinement m := by
  constructor
  · rintro ⟨hq,hg⟩
    have hQ := (quantum_parent_eq_iff n m).mp hq
    have hG := (geometry_parent_eq_iff n m).mp hg
    unfold Join.refinement
    rw [parent_reconstruction,parent_reconstruction,hQ,hG]
  · intro h
    constructor
    · rw [← Join.quantum_refinement n,← Join.quantum_refinement m,h]
    · rw [← Join.geometry_refinement n,← Join.geometry_refinement m,h]

def nativeVector (n : PositiveCarrier) : Space := difference (positiveRepresent n).val
  WitnessModel.classical (Parents.nominal_projector_valid (positiveRepresent n)) classicalValid

theorem native_matrix (n : PositiveCarrier) :
    matrix (nativeVector n) = (positiveRepresent n).val - WitnessModel.classical := rfl

theorem native_L_return (n : PositiveCarrier) : HS.toMatrix (L (nativeVector n)) =
    Join.refinement n - dephase WitnessModel.classical := by
  rw [L_matrix,native_matrix]
  ext i j
  by_cases h : i.2.2.2.2.2 = j.2.2.2.2.2 <;> simp [dephase,Join.refinement,h]

theorem original_q_fibers (n m : PositiveCarrier) :
    (quantumParent n = quantumParent m ∧ geometryParent n = geometryParent m) ↔
      L (nativeVector n) = L (nativeVector m) := by
  rw [native_parent_pair_iff]
  constructor
  · intro h
    apply HS.toMatrix_injective
    rw [native_L_return,native_L_return,h]
  · intro h
    have he := congrArg HS.toMatrix h
    rw [native_L_return,native_L_return] at he
    have he' := congrArg (fun W : CMatrix Wire Wire => W + dephase WitnessModel.classical) he
    simpa only [sub_add_cancel] using he'

theorem original_q_schedule_fibers (n m : PositiveCarrier) :
    ((quantumParent n,geometryParent n,Join.schedule n) =
      (quantumParent m,geometryParent m,Join.schedule m)) ↔
        L (nativeVector n) = L (nativeVector m) := by
  simpa only [Prod.mk.injEq,Join.canonical_schedule,true_and,and_true] using original_q_fibers n m

theorem native_target_return (n : PositiveCarrier) :
    target (nativeVector n) = Join.witness n - (WitnessModel.readout WitnessModel.classical).re := by
  rw [target_return,native_matrix,Join.witness_return]
  simp [WitnessModel.readout,Matrix.mul_sub,Matrix.trace_sub]

theorem original_predictor_error_one
    (f : (QuantumTable × (Qubit → ℝ)) → ℝ) :
    1 ≤ max |Join.witness Join.coherent - f (quantumParent Join.coherent,geometryParent Join.coherent)|
      |Join.witness Join.classical - f (quantumParent Join.classical,geometryParent Join.classical)| := by
  have hq : (quantumParent Join.coherent,geometryParent Join.coherent) =
      (quantumParent Join.classical,geometryParent Join.classical) :=
    Prod.ext Join.same_quantum Join.same_geometry
  let z := f (quantumParent Join.coherent,geometryParent Join.coherent)
  rw [← hq]
  change 1 ≤ max |Join.witness Join.coherent-z| |Join.witness Join.classical-z|
  have ht : |Join.witness Join.classical - Join.witness Join.coherent| ≤
      |Join.witness Join.classical - z| + |Join.witness Join.coherent - z| := by
    calc
      _ = |(Join.witness Join.classical-z) + (z-Join.witness Join.coherent)| := by congr 1; ring
      _ ≤ |Join.witness Join.classical-z| + |z-Join.witness Join.coherent| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm z (Join.witness Join.coherent)]
  rw [Join.witness_gap] at ht
  norm_num at ht
  have hc := le_max_left
    |Join.witness Join.coherent-z| |Join.witness Join.classical-z|
  have hd := le_max_right
    |Join.witness Join.coherent-z| |Join.witness Join.classical-z|
  linarith

theorem original_saturation (ε : ℝ) (hε : ε < 1) :
    ∀ f : (QuantumTable × (Qubit → ℝ)) → ℝ,
      ¬ ∀ n : PositiveCarrier, |Join.witness n-f (quantumParent n,geometryParent n)| ≤ ε := by
  intro f hf
  have hm := max_le (hf Join.coherent) (hf Join.classical)
  have hb := original_predictor_error_one f
  linarith

theorem native_exact_repair_return {m : ℕ}
    (M : Space →L[ℝ] EuclideanSpace ℝ (Fin m)) (hz : xi D (joint L M) = 0)
    (n : PositiveCarrier) :
    (WitnessModel.readout WitnessModel.classical).re +
      (decoder D (joint L M) (joint L M (nativeVector n))) 0 = Join.witness n := by
  have he := congrArg (fun T : Space →L[ℝ] EuclideanSpace ℝ (Fin 1) => T (nativeVector n))
    ((exact_adequacy D (joint L M)).1.mp hz)
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) he
  simp only [ContinuousLinearMap.comp_apply,D_apply] at hc
  have ht := native_target_return n
  linarith

end SixBirdsQGGR.Process.TangentEnergy

#print axioms SixBirdsQGGR.Process.TangentEnergy.full_constraints
#print axioms SixBirdsQGGR.Process.TangentEnergy.validityProjection_fixed
#print axioms SixBirdsQGGR.Process.TangentEnergy.inner_trace
#print axioms SixBirdsQGGR.Process.TangentEnergy.null_legal
#print axioms SixBirdsQGGR.Process.TangentEnergy.energy_pinv
#print axioms SixBirdsQGGR.Process.TangentEnergy.pinch_stable
#print axioms SixBirdsQGGR.Process.TangentEnergy.actual_residual_nonzero
#print axioms SixBirdsQGGR.Process.TangentEnergy.processPath_valid
#print axioms SixBirdsQGGR.Process.TangentEnergy.hidden_rank_one
#print axioms SixBirdsQGGR.Process.TangentEnergy.minimum_repair_attained
#print axioms SixBirdsQGGR.Process.TangentEnergy.minimum_schur_repair_attained
#print axioms SixBirdsQGGR.Process.TangentEnergy.original_q_schedule_fibers
#print axioms SixBirdsQGGR.Process.TangentEnergy.original_saturation
#print axioms SixBirdsQGGR.Process.TangentEnergy.native_exact_repair_return
#print axioms SixBirdsQGGR.Process.TangentEnergy.spaceNormedAddCommGroup
#print axioms SixBirdsQGGR.Process.TangentEnergy.spaceInnerProductSpace
#print axioms SixBirdsQGGR.Process.TangentEnergy.spaceFiniteDimensional
#print axioms SixBirdsQGGR.Process.TangentEnergy.spaceCompleteSpace

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.TangentEnergy do throwError "P871 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.TangentEnergy.H, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.validPoint, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.validPoint_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.validDifferences, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.validProcessDifferenceSpan, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.Space, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.spaceNormedAddCommGroup, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.spaceInnerProductSpace, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.spaceFiniteDimensional, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.spaceCompleteSpace, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.inclusion, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.inclusionL, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.matrix, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.matrix_injective, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.difference_mem, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.difference, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.difference_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.realTrace_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.trace_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.tracelessInclusion, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.inner_trace, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.complex_smul_real, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.discard_linear, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.fullConstraints_linear, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.full_constraints, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.validityProjection_fixed, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.energy, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.cost, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.energy_adjoint, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.cost_norm, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.cost_nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.energy_kernel, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.null_legal, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.energy_pinv, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.dephase_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.pinch_stable, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.L, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.L_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.witnessVector, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.target, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.target_return, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.scalarCoordinates, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.D, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.D_apply, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.coherentValid, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.classicalValid, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.hiddenDirection, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.hidden_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.hidden_native_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.hidden_target_two, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.hidden_nonzero, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.processPath, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.processPath_return, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.processPath_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.processPath_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.processPath_chord, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.actual_residual_nonzero, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.hidden_rank_one, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.minimum_repair_attained, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.minimum_schur_repair_attained, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.every_exact_repair_at_least_one, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.zero_target_control, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.duplicate_native_control, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.identity_refinement_control, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.parent_reconstruction, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.native_parent_pair_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.nativeVector, "DEFINITION"),
    (`SixBirdsQGGR.Process.TangentEnergy.native_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.native_L_return, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.original_q_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.original_q_schedule_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.native_target_return, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.original_predictor_error_one, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.original_saturation, "THEOREM"),
    (`SixBirdsQGGR.Process.TangentEnergy.native_exact_repair_return, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P871 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P871 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P871 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P871 unsafe/partial {n}"
    logInfo m!"P871_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P871 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P871 unexpected axiom {n}"
  logInfo m!"P871_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P871_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P871_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

