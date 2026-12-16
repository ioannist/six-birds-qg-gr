import SixBirdsQGGR.Completion.CheckedSignResolution

/-! Two independent choices of preparation and laboratory operations.
Calibration uses the actual selected branches, including the empty
branch. The private matrix computations below are adapted from
Verdict/RowWitnesses (NegPosJoin) and Verdict/Adequacy (joinModel). -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

open Process Mediation Packages Mediation.FixedMediatorWords RowWitnesses

structure Signals (g o : Tri) (m : Model) : Prop where
  gie : entanglementSignal m = if g = .pos then 1/2 else 0
  timing : if o = .pos then StrongOrder m else WeakOrder m

theorem Signals.gap {m : Model} {g o : Tri} (h : Signals g o m) : Parity.Gap m := by
  have t := h.timing
  have e := Parity.mass_total m
  intro z
  split_ifs at t
  · have hm := t.1
    right
    fin_cases z <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  · have hm := t.1
    fin_cases z
    · right
      change 1/100 ≤ bellMass m m.point 0
      linarith
    · left
      change bellMass m m.point 1 = 0
      linarith

theorem strong_pair : Signals .pos .pos OriginalTOPlusCore.model := by
  refine ⟨OriginalTOPlusCore.entanglement_signal, ?_⟩
  change StrongOrder OriginalTOPlusCore.model
  exact ⟨OriginalTOPlusCore.actual_bell_mass 0, OriginalTOPlusCore.actual_bell_score 0⟩

theorem gie_only : Signals .pos .neg PositivePackage.Frame.model := by
  refine ⟨PositivePackage.Physics.actual_negativity, ?_⟩
  change WeakOrder PositivePackage.Physics.model
  refine ⟨PositivePackage.Physics.actual_bell_mass 0, fun z => ?_⟩
  rw [PositivePackage.Physics.actual_bell_score]
  norm_num

namespace Timing
open RowWitnesses.NegPosJoin

private def ketIn : Process.Qubit × Classification.Path → ℂ :=
  fun q => if q.2 = (0, 0) then 1 else 0

private def ketOut : Process.Qubit × Classification.Path → ℂ :=
  fun q => if q.1 = 0 then Complex.I / 2 else if q.2.1 = q.2.2 then Complex.I / 2 else -(Complex.I / 2)

private theorem local_col0 (c i : Process.Qubit) :
    OriginalTOPlusCore.localBranch c i 0 =
      if c = 1 ∧ i = 0 then -(1 + Complex.I) / 2 else (1 + Complex.I) / 2 := by
  fin_cases c <;> fin_cases i <;>
    norm_num [OriginalTOPlusCore.localBranch, OriginalTOPlusCore.a, OriginalTOPlusCore.b,
      Classification.pauliX, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem temporal_mul_ketIn :
    OriginalTOPlusCore.temporalOperation *ᵥ ketIn = ketOut := by
  funext ⟨c, ⟨a, b⟩⟩
  change (∑ q : Process.Qubit × Classification.Path,
    OriginalTOPlusCore.temporalOperation (c, (a, b)) q * ketIn q) = ketOut (c, (a, b))
  have hsum : (∑ q : Process.Qubit × Classification.Path,
      OriginalTOPlusCore.temporalOperation (c, (a, b)) q * ketIn q) =
      OriginalTOPlusCore.localBranch c a 0 * OriginalTOPlusCore.localBranch c b 0 := by
    rw [Fintype.sum_prod_type]
    simp [OriginalTOPlusCore.temporalOperation, ControlledSchur.controlled, ketIn,
      Matrix.kroneckerMap_apply]
  rw [hsum, local_col0, local_col0]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    norm_num [ketOut, Complex.ext_iff, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem input_rank_one :
    (FrozenCarrier.orderControl OriginalTOPlusCore.core model.point).matrix ⊗ₖ basis00.matrix =
      (1/2 : ℂ) • Matrix.vecMulVec ketIn (star ketIn) := by
  rw [OriginalTOPlusCore.control_matrix]
  ext ⟨c, x⟩ ⟨d, y⟩
  change WitnessModel.control.matrix c d * basis00.matrix x y = _
  rw [WitnessModel.control_entry]
  simp only [basis00, Density.basis_matrix, Matrix.single_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, ketIn]
  by_cases hx : x = (0, 0) <;> by_cases hy : y = (0, 0) <;> simp [hx, hy, eq_comm]

private theorem temporal_density_eq :
    (temporalDensity model model.point).matrix =
      (1/2 : ℂ) • Matrix.vecMulVec ketOut (star ketOut) := by
  change OriginalTOPlusCore.temporalOperation *
      ((FrozenCarrier.orderControl OriginalTOPlusCore.core model.point).matrix ⊗ₖ basis00.matrix) *
      OriginalTOPlusCore.temporalOperationᴴ = _
  rw [input_rank_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star, temporal_mul_ketIn]

private theorem temporal_selected_zero :
    temporalSelected model model.point 0 = OriginalTOPlusCore.selected 0 := by
  unfold temporalSelected
  rw [temporal_density_eq]
  delta TemporalTest.orderProjector
  ext ⟨i, j⟩ ⟨l, n⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases n <;>
    norm_num [map_ofNat, map_div₀, Complex.div_re, Complex.div_im, OriginalTOPlusCore.selected,
      ketOut, Classification.plusDensity, partialTraceRight, Matrix.submatrix_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Equiv.prodComm_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem order_only : Signals .neg .pos model := by
  have he : entanglementSignal model = 0 := by
    change negativity (Classification.partialTranspose
      (FrozenCarrier.nativeOutput OriginalTOPlusCore.core model.point).marginalRight.matrix) = 0
    have hnat := congrArg partialTraceRight (OriginalTOPlusCore.native_matrix model.point)
    change (FrozenCarrier.nativeOutput OriginalTOPlusCore.core model.point).marginalRight.matrix =
      (FrozenCarrier.nativeOutput PositiveBusBridge.core
        (OriginalTOPlusCore.toOldPreparation model.point)).marginalRight.matrix at hnat
    rw [hnat, PositiveBusBridge.native_matter]
    change negativity (Classification.partialTranspose
        (PositiveBusBridge.cz * basis00.matrix * PositiveBusBridge.czᴴ)) = 0
    rw [cz_fixes_basis00, basis00_negativity_zero]
  have hmass : bellMass model model.point 0 = bellMass OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0 := by
    change TemporalTest.mass (temporalSelected model model.point 0) =
      TemporalTest.mass (temporalSelected OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0)
    rw [temporal_selected_zero, OriginalTOPlusCore.temporal_selected]
  have hscore : bellScore model model.point 0 = bellScore OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0 := by
    change TemporalTest.conditionalCHSH (temporalSelected model model.point 0) =
      TemporalTest.conditionalCHSH (temporalSelected OriginalTOPlusCore.model OriginalTOPlusCore.model.point 0)
    rw [temporal_selected_zero, OriginalTOPlusCore.temporal_selected]
  refine ⟨he, ?_⟩
  change StrongOrder model
  exact ⟨hmass.trans (OriginalTOPlusCore.actual_bell_mass 0),
    hscore.trans (OriginalTOPlusCore.actual_bell_score 0)⟩

end Timing

private theorem selected_tensor_helper (m : Model) (p : FrozenCarrier.Preparation m.core)
    (S : CMatrix Process.Qubit Process.Qubit) (R : CMatrix Mediation.Classification.Path Mediation.Classification.Path)
    (density : (temporalDensity m p).matrix = S ⊗ₖ R) (z : Process.Qubit) :
    temporalSelected m p z =
      Matrix.trace (TemporalTest.orderProjector z * S * (TemporalTest.orderProjector z)ᴴ) • R := by
  change partialTraceRight
    ((((TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Mediation.Classification.Path Mediation.Classification.Path)) *
      (temporalDensity m p).matrix *
      (TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Mediation.Classification.Path Mediation.Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Process.Qubit Mediation.Classification.Path).symm
        (Equiv.prodComm Process.Qubit Mediation.Classification.Path).symm) = _
  rw [density, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  ext i j
  change (∑ c : Process.Qubit, (TemporalTest.orderProjector z * S *
    (TemporalTest.orderProjector z)ᴴ) c c * R i j) = _
  exact (Finset.sum_mul _ _ _).symm

private theorem joinModel_bell_values (z : Fin 2) :
    bellMass OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point z =
      (if z = 0 then 1 else 0) ∧
    |bellScore OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point z| =
      (if z = 0 then Real.sqrt 2 else 0) := by
  let rho0 : Density Mediation.Classification.Path :=
    Density.basis ((0, 0) : Mediation.Classification.Path)
  have hsel : ∀ w : Process.Qubit,
      temporalSelected OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point w =
        if w = 0 then rho0.matrix else 0 := by
    intro w
    have old := PositivePackage.Physics.temporal_selected w
    rw [selected_tensor_helper _ _ _ _ PositivePackage.Physics.temporal_density w] at old
    have scalar := congrArg Matrix.trace old
    rw [Matrix.trace_smul, Mediation.Classification.productInput.trace_one, smul_eq_mul, mul_one] at scalar
    have hdens :
        (temporalDensity OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point).matrix =
          Process.WitnessModel.control.matrix ⊗ₖ rho0.matrix := by
      change (1 : CMatrix (Process.Qubit × Mediation.Classification.Path)
          (Process.Qubit × Mediation.Classification.Path)) *
        ((FrozenCarrier.orderControl PositiveBusBridge.core
          OriginalFourthRowSet.joinModel.point).matrix ⊗ₖ rho0.matrix) * 1ᴴ = _
      rw [PositiveBusBridge.control_matrix]
      simp
      rfl
    rw [selected_tensor_helper OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point _ _ hdens w]
    by_cases hw : w = 0
    · simp [hw, Mediation.Classification.productInput.trace_one] at scalar
      simp [hw, scalar]
    · simp [hw] at scalar
      simp [hw, scalar]
  have hmass : ∀ w : Process.Qubit,
      bellMass OriginalFourthRowSet.joinModel OriginalFourthRowSet.joinModel.point w =
        if w = 0 then 1 else 0 := by
    intro w
    change (Matrix.trace (temporalSelected OriginalFourthRowSet.joinModel
      OriginalFourthRowSet.joinModel.point w)).re = _
    rw [hsel w]
    split_ifs
    · simp [rho0.trace_one]
    · simp
  have hscore0 :
      (Matrix.trace (TemporalTest.chshOperator * rho0.matrix)).re =
          -Real.sqrt 2 := by
    rw [show rho0.matrix = Matrix.single ((0, 0) : Mediation.Classification.Path) (0, 0) (1 : ℂ)
      from Density.basis_matrix _, Matrix.trace_mul_single, MulOpposite.op_one, one_smul]
    have square : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    norm_num [TemporalTest.chshOperator, TemporalTest.c10, TemporalTest.c11, TemporalTest.c20,
      TemporalTest.c21, TemporalTest.y, TemporalTest.z, Mediation.Classification.pauliZ,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      smul_eq_mul, ← Complex.ofReal_inv]
    field_simp
    nlinarith [square]
  refine ⟨hmass z, ?_⟩
  fin_cases z
  · change |(Matrix.trace (TemporalTest.chshOperator *
        temporalSelected OriginalFourthRowSet.joinModel
          OriginalFourthRowSet.joinModel.point 0)).re /
        (Matrix.trace (temporalSelected OriginalFourthRowSet.joinModel
          OriginalFourthRowSet.joinModel.point 0)).re| = _
    rw [hsel 0, if_pos rfl, rho0.trace_one, Complex.one_re, div_one, hscore0, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    simp
  · change |(Matrix.trace (TemporalTest.chshOperator *
        temporalSelected OriginalFourthRowSet.joinModel
          OriginalFourthRowSet.joinModel.point 1)).re /
        (Matrix.trace (temporalSelected OriginalFourthRowSet.joinModel
          OriginalFourthRowSet.joinModel.point 1)).re| = _
    rw [hsel 1]
    simp

theorem quiet : Signals .neg .neg OriginalFourthRowSet.joinModel := by
  have he : entanglementSignal OriginalFourthRowSet.joinModel = 0 := by
    change negativity (Classification.partialTranspose
      (FrozenCarrier.nativeOutput PositiveBusBridge.core
        OriginalFourthRowSet.joinModel.point).marginalRight.matrix) = 0
    rw [PositiveBusBridge.native_matter]
    change negativity (Classification.partialTranspose
      (PositiveBusBridge.cz * basis00.matrix * PositiveBusBridge.czᴴ)) = 0
    rw [cz_fixes_basis00, basis00_negativity_zero]
  refine ⟨he, ?_⟩
  change WeakOrder OriginalFourthRowSet.joinModel
  refine ⟨(joinModel_bell_values 0).1, fun z => ?_⟩
  rw [(joinModel_bell_values z).2]
  split_ifs
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · norm_num


end SixBirdsQGGR.Completion.Assay
