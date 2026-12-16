import SixBirdsQGGR.Continuum.ActualNativeVolumeFirstDerivative
import SixBirdsQGGR.Continuum.NativeCommonFourierEnvelope
import SixBirdsQGGR.Continuum.C2D3CompletedFieldReturn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
P6542, SOURCE ONLY / UNCOMPILED. Original V2.C3.BRACKETS.
Actual original Physical registers, complete Schmidt frames and literal Source/site
naturality. No compiler run has been made by this author. ROOT qualifies exports.
The norm on Op is the genuine Hilbert-space operator norm, not a matrix-entry norm.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate TensorProduct Classical Matrix ContDiff Matrix.Norms.Elementwise Kronecker

namespace SixBirdsQGGR.Continuum.ActualOriginalSourceFrames
open C2D3CompletedFieldReturn C2D3DistributedField
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open NativeCutoffFourierPerturbation ActualNativeVolumeFirstDerivative

abbrev Q := D3CountingMatter.Q
abbrev Pair := Q × Q
abbrev Parameter := D3CountingMatter.Parameter
abbrev Op := InternalHilbert →L[ℂ] InternalHilbert

private abbrev opNormedGroup : NormedAddCommGroup Op := inferInstance
attribute [local instance] opNormedGroup
private abbrev opComplexSpace : NormedSpace ℂ Op := inferInstance
attribute [local instance] opComplexSpace
private abbrev opRealSpace : NormedSpace ℝ Op := inferInstance
attribute [local instance] opRealSpace

/-- Actual register regrouping. Both Unit-labelled original Physical factors remain. -/
def registers : Internal ≃ Pair × Pair where
  toFun b := ((b.1.2.1,b.2.2.1),(b.1.2.2,b.2.2.2))
  invFun b := (⟨(),b.1.1,b.2.1⟩,⟨(),b.1.2,b.2.2⟩)
  left_inv b := by
    rcases b with ⟨⟨⟨⟩,i,e⟩,⟨⟨⟩,j,f⟩⟩
    rfl
  right_inv b := by rcases b with ⟨⟨i,j⟩,⟨e,f⟩⟩; rfl

/-- Positive-square-root rotation: the 00/11 block is [[r,-s],[s,r]].
    The 01 and 10 basis vectors are fixed, rather than removed. -/
def pairFrame (x : ℝ) : Matrix Pair Pair ℂ := fun i j =>
  if i=(0,0) then
    if j=(0,0) then (Real.sqrt x : ℂ)
    else if j=(1,1) then -(Real.sqrt (1-x) : ℂ) else 0
  else if i=(1,1) then
    if j=(0,0) then (Real.sqrt (1-x) : ℂ)
    else if j=(1,1) then (Real.sqrt x : ℂ) else 0
  else if i=j then 1 else 0

/-- Absolute frame, on the literal original Internal alphabet. -/
def absoluteMatrix (z : Parameter) : Matrix Internal Internal ℂ := fun i j =>
  pairFrame z.2 (registers i).1 (registers j).1 *
    pairFrame z.1 (registers i).2 (registers j).2

/-- The finite-dimensional conversion is linear and therefore continuous.
    It is used only for the fixed original 16-dimensional Internal space. -/
def operatorOfMatrix : Matrix Internal Internal ℂ →L[ℂ] Op :=
  ((LinearMap.toContinuousLinearMap :
      (InternalHilbert →ₗ[ℂ] InternalHilbert) ≃ₗ[ℂ] Op).toLinearMap.comp
    (Matrix.toEuclideanLin : Matrix Internal Internal ℂ ≃ₗ[ℂ]
      (InternalHilbert →ₗ[ℂ] InternalHilbert)).toLinearMap).toContinuousLinearMap

@[simp] theorem operatorOfMatrix_apply (A : Matrix Internal Internal ℂ)
    (v : InternalHilbert) (i : Internal) :
    operatorOfMatrix A v i = ∑ j, A i j * v j := rfl

@[simp] theorem operatorOfMatrix_one : operatorOfMatrix 1 = ContinuousLinearMap.id ℂ _ := by
  ext v i
  simp (config := {congrConsts := false}) [operatorOfMatrix_apply, Matrix.one_apply]

@[simp] theorem operatorOfMatrix_mul (A B : Matrix Internal Internal ℂ) :
    operatorOfMatrix (A*B) = (operatorOfMatrix A).comp (operatorOfMatrix B) := by
  ext v i
  simp (config := {congrConsts := false}) only [operatorOfMatrix_apply, ContinuousLinearMap.comp_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

@[simp] theorem operatorOfMatrix_star (A : Matrix Internal Internal ℂ) :
    operatorOfMatrix Aᴴ = (operatorOfMatrix A).adjoint := by
  change (Matrix.toEuclideanLin Aᴴ).toContinuousLinearMap =
    (Matrix.toEuclideanLin A).toContinuousLinearMap.adjoint
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]

/-- Direct finite algebra; chart hypotheses remove the original safe fallback. -/
theorem pairFrame_unitary (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    (pairFrame x)ᴴ * pairFrame x = 1 ∧
      pairFrame x * (pairFrame x)ᴴ = 1 := by
  have hr : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.1
  have hs : Real.sqrt (1-x) * Real.sqrt (1-x) = 1-x :=
    Real.mul_self_sqrt (sub_nonneg.mpr hx.2)
  constructor <;> ext i j <;> rcases i with ⟨i,i'⟩ <;> rcases j with ⟨j,j'⟩ <;>
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
    simp (config := {congrConsts := false}) [Matrix.mul_apply, Matrix.conjTranspose_apply, pairFrame,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, hr, hs] <;> ring

theorem absoluteMatrix_unitary (z : Parameter) (hz : D3CountingMatter.chart z) :
    (absoluteMatrix z)ᴴ * absoluteMatrix z = 1 ∧
      absoluteMatrix z * (absoluteMatrix z)ᴴ = 1 := by
  have hp := pairFrame_unitary z.1 ⟨hz.1.le,hz.2.1.le⟩
  have hq := pairFrame_unitary z.2 ⟨hz.2.2.1.le,hz.2.2.2.le⟩
  let A : Matrix (Pair × Pair) (Pair × Pair) ℂ := pairFrame z.2 ⊗ₖ pairFrame z.1
  have he : absoluteMatrix z = A.submatrix registers registers := rfl
  have hA : Aᴴ*A=1 ∧ A*Aᴴ=1 := by
    dsimp [A]
    constructor
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        hq.1,hp.1,Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        hq.2,hp.2,Matrix.one_kronecker_one]
  constructor
  · rw [he,Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ registers registers registers,hA.1]
    exact Matrix.submatrix_one_equiv registers
  · rw [he,Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ registers registers registers,hA.2]
    exact Matrix.submatrix_one_equiv registers

/-- Pair frame on the old reference Schmidt vector, not a decoded diagonal. -/
theorem pairFrame_schmidt (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (i : Pair) :
    pairFrame x i (0,0) = D3CountingMatter.schmidt x i := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [pairFrame, D3CountingMatter.schmidt, D3CountingMatter.bond,
      D3CountingMatter.weight, D3CountingMatter.safe_eq hx, Matrix.diagonal_apply]

theorem absoluteMatrix_source_column (z : Parameter) (hz : D3CountingMatter.chart z)
    (i : Internal) : absoluteMatrix z i (registers.symm ((0,0),(0,0))) = sourceAmplitude z i := by
  simp (config := {congrConsts := false}) only [absoluteMatrix, registers.apply_symm_apply]
  rw [pairFrame_schmidt z.2 ⟨hz.2.2.1.le,hz.2.2.2.le⟩,
    pairFrame_schmidt z.1 ⟨hz.1.le,hz.2.1.le⟩]
  rfl

/-- Current point and OWN base point. No continuum base is inserted in the
    sampled source frame. This is exactly R(alpha(current)-alpha(base)). -/
def sourceMatrix (z base : Parameter) : Matrix Internal Internal ℂ :=
  absoluteMatrix z * (absoluteMatrix base)ᴴ

def sourceFrame (z base : Parameter) : Op := operatorOfMatrix (sourceMatrix z base)

@[simp] theorem sourceMatrix_at_base (z : Parameter) (hz : D3CountingMatter.chart z) :
    sourceMatrix z z = 1 := (absoluteMatrix_unitary z hz).2

@[simp] theorem sourceFrame_at_base (z : Parameter) (hz : D3CountingMatter.chart z) :
    sourceFrame z z = ContinuousLinearMap.id ℂ _ := by
  rw [sourceFrame, sourceMatrix_at_base z hz, operatorOfMatrix_one]

theorem sourceMatrix_unitary (z base : Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base) :
    (sourceMatrix z base)ᴴ * sourceMatrix z base = 1 ∧
      sourceMatrix z base * (sourceMatrix z base)ᴴ = 1 := by
  have hz' := absoluteMatrix_unitary z hz
  have hb' := absoluteMatrix_unitary base hb
  constructor <;> simp (config := {congrConsts := false}) only [sourceMatrix, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc (absoluteMatrix z)ᴴ, hz'.1,
      Matrix.one_mul, hb'.2]
  · rw [← Matrix.mul_assoc (absoluteMatrix base)ᴴ, hb'.1,
      Matrix.one_mul, hz'.2]

theorem sourceFrame_unitary (z base : Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base) :
    (sourceFrame z base).adjoint.comp (sourceFrame z base) = ContinuousLinearMap.id ℂ _ ∧
      (sourceFrame z base).comp (sourceFrame z base).adjoint = ContinuousLinearMap.id ℂ _ := by
  simpa (config := {congrConsts := false}) only [sourceFrame, ← operatorOfMatrix_star, ← operatorOfMatrix_mul,
    operatorOfMatrix_one] using
    And.intro (congrArg operatorOfMatrix (sourceMatrix_unitary z base hz hb).1)
      (congrArg operatorOfMatrix (sourceMatrix_unitary z base hz hb).2)

theorem sourceFrame_sourceKet (z base : Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base) :
    sourceFrame z base (sourceKet base) = sourceKet z := by
  let e : Internal := registers.symm ((0,0),(0,0))
  have hs (p : Parameter) (hp : D3CountingMatter.chart p) :
      sourceKet p = operatorOfMatrix (absoluteMatrix p) (EuclideanSpace.single e 1) := by
    ext i
    simp (config := {congrConsts := false}) only [operatorOfMatrix_apply, EuclideanSpace.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      sourceKet, PiLp.toLp_apply]
    exact (absoluteMatrix_source_column p hp i).symm
  rw [hs base hb, hs z hz]
  rw [sourceFrame, sourceMatrix, operatorOfMatrix_mul]
  change ((operatorOfMatrix (absoluteMatrix z)).comp
    ((operatorOfMatrix (absoluteMatrix base)ᴴ).comp
      (operatorOfMatrix (absoluteMatrix base)))) _ = _
  rw [← operatorOfMatrix_mul, (absoluteMatrix_unitary base hb).1,
    operatorOfMatrix_one, ContinuousLinearMap.comp_id]

/-- Full density/coherence identity on actual original source entries. -/
theorem sourceFrame_fullState (z base : Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base) (i j : Internal) :
    (sourceFrame z base (sourceKet base)) i *
      star ((sourceFrame z base (sourceKet base)) j) =
        (D3CountingMatter.fullState z.1 z.2).matrix i j := by
  rw [sourceFrame_sourceKet z base hz hb, fullState_entry]
  rfl

/-- Isometry needed by the ACTUAL completed fourfold tensor lift. -/
def sourceIsometry (z base : Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base) :
    InternalHilbert →ₗᵢ[ℂ] InternalHilbert where
  __ := (sourceFrame z base).toLinearMap
  norm_map' v := by
    change ‖sourceFrame z base v‖ = ‖v‖
    have hu := (sourceFrame_unitary z base hz hb).1
    have hn := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left (sourceFrame z base) v
    rw [hu] at hn
    have hs : ‖sourceFrame z base v‖^2 = ‖v‖^2 :=
      hn.trans (inner_self_eq_norm_sq (𝕜:=ℂ) v)
    nlinarith [norm_nonneg (sourceFrame z base v), norm_nonneg v]

/-- Native lift acts identically on EVERY spatial/Aux factor. -/
def nativeFrame (M : ℝ) (hM : 0 < M) (z base : Parameter)
    (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base) :
    K M hM →ₗᵢ[ℂ] K M hM :=
  C2CompletedHilbertTensor.completedMap (sourceIsometry z base hz hb)
    (LinearIsometry.id) (LinearIsometry.id) (LinearIsometry.id)

/-- Exact internal action on ALL actual Source positions, including zero cells. -/
def sourceLift {E : Type*} [Fintype E] (A : Op) :
    EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical)) →ₗ[ℂ]
      EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical)) where
  toFun v := WithLp.toLp 2 (fun s => ∑ i : Internal, A (EuclideanSpace.single i 1) s.1 * v (i,s.2))
  map_add' v w := by ext s; simp (config := {congrConsts := false}) [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by ext s; simp (config := {congrConsts := false}) [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]

/-- Position slices do not sum operator norms. Their squared Hilbert norms
    add exactly, yielding a bound independent of the number of Sample labels. -/
def sourceSlice {E : Type*} [Fintype E]
    (v : EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical)))
    (p : C2D3DistributedField.Position (E:=E)) : InternalHilbert := WithLp.toLp 2 (fun i => v (i,p))

theorem sourceSlice_action {E : Type*} [Fintype E] (A : Op)
    (v : EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical))) (p : C2D3DistributedField.Position (E:=E)) :
    sourceSlice (sourceLift A v) p = A (sourceSlice v p) := by
  have hs : sourceSlice v p = ∑ i, sourceSlice v p i • EuclideanSpace.single i (1:ℂ) := by
    ext j
    simp (config := {congrConsts := false}) [EuclideanSpace.single_apply, Pi.single_apply]
  rw [hs, map_sum]
  ext j
  simp (config := {congrConsts := false}) [sourceSlice, sourceLift, map_smul, mul_comm]

theorem sourceSlice_norm_sq {E : Type*} [Fintype E]
    (v : EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical))) :
    ‖v‖^2 = ∑ p : C2D3DistributedField.Position (E:=E), ‖sourceSlice v p‖^2 := by
  simp (config := {congrConsts := false}) only [EuclideanSpace.norm_sq_eq, sourceSlice, PiLp.toLp_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem sourceLift_norm_le {E : Type*} [Fintype E] (A : Op)
    (v : EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical))) :
    ‖sourceLift A v‖ ≤ ‖A‖*‖v‖ := by
  have hsq : ‖sourceLift A v‖^2 ≤ (‖A‖*‖v‖)^2 := by
    rw [sourceSlice_norm_sq, mul_pow, sourceSlice_norm_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [sourceSlice_action]
    have hb := A.le_opNorm (sourceSlice v p)
    nlinarith [norm_nonneg (A (sourceSlice v p)), norm_nonneg A, norm_nonneg (sourceSlice v p)]
  nlinarith [norm_nonneg (sourceLift A v), mul_nonneg (norm_nonneg A) (norm_nonneg v)]

def sourceLiftCLM {E : Type*} [Fintype E] (A : Op) :
    EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical)) →L[ℂ]
      EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical)) :=
  (sourceLift (E:=E) A).mkContinuous ‖A‖ (sourceLift_norm_le (E:=E) A)

theorem sourceLiftCLM_norm_le {E : Type*} [Fintype E] (A : Op) :
    ‖sourceLiftCLM (E:=E) A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (sourceLift_norm_le A)

/-- Bounded linear lifting of the actual internal matrix, norm at most1.
    Hence parameter differentiation commutes with lifting, without a basis trace. -/
def sourceLiftOperator {E : Type*} [Fintype E] : Op →L[ℂ]
    (EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical)) →L[ℂ]
      EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical))) :=
  ({ toFun := sourceLiftCLM
     map_add' := by intro A B; ext v s; simp (config := {congrConsts := false}) [sourceLiftCLM, sourceLift, add_mul, Finset.sum_add_distrib]
     map_smul' := by intro r A; ext v s; simp (config := {congrConsts := false}) [sourceLiftCLM, sourceLift, Finset.mul_sum, mul_assoc] } :
    Op →ₗ[ℂ] (EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical)) →L[ℂ]
      EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical)))).mkContinuous 1 (by
        intro A
        simpa (config := {congrConsts := false}) only [one_mul] using sourceLiftCLM_norm_le (E:=E) A)

@[simp] theorem sourceLiftOperator_id {E : Type*} [Fintype E] :
    sourceLiftOperator (E:=E) (ContinuousLinearMap.id ℂ InternalHilbert) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical))) := by
  ext v s
  simp (config := {congrConsts := false}) [sourceLiftOperator, sourceLiftCLM, sourceLift, EuclideanSpace.single_apply]

theorem sourceLiftOperator_error_le {E : Type*} [Fintype E] (A : Op) :
    ‖sourceLiftOperator (E:=E) A-ContinuousLinearMap.id ℂ _‖ ≤
      ‖A-ContinuousLinearMap.id ℂ InternalHilbert‖ := by
  rw [← sourceLiftOperator_id, ← map_sub]
  exact sourceLiftCLM_norm_le _

/-- Bridge from the bounded Source action to the EXACT finite matrix used
    by siteEncoder. The position Kronecker delta keeps every old label. -/
theorem sourceLift_matrix_apply {E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix Internal Internal ℂ)
    (v : EuclideanSpace ℂ (C2D3DistributedField.Source (E:=E) (P:=Physical)))
    (s : C2D3DistributedField.Source (E:=E) (P:=Physical)) :
    sourceLift (operatorOfMatrix A) v s =
      ∑ t : C2D3DistributedField.Source (E:=E) (P:=Physical),
        (A s.1 t.1 * if s.2=t.2 then 1 else 0) * v t := by
  simp (config := {congrConsts := false}) [sourceLift, operatorOfMatrix_apply, EuclideanSpace.single_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, Finset.sum_ite_eq', eq_comm]

/-- Site action is the literal encoder compression, with zero on code complement. -/
def siteLift {E : Type*} [Fintype E] [DecidableEq E] (A : Matrix Internal Internal ℂ) :
    Matrix (Config (E:=E) (P:=Physical)) (Config (E:=E) (P:=Physical)) ℂ :=
  let B : Matrix (C2D3DistributedField.Source (E:=E) (P:=Physical))
      (C2D3DistributedField.Source (E:=E) (P:=Physical)) ℂ :=
    fun s t => A s.1 t.1 * if s.2=t.2 then 1 else 0
  ((siteEncoder (E:=E) (P:=Physical) * B :
      Matrix (Config (E:=E) (P:=Physical))
        (C2D3DistributedField.Source (E:=E) (P:=Physical)) ℂ) *
    (siteEncoder (E:=E) (P:=Physical))ᴴ)

/-- Exact Source/site naturality uses the OLD placement isometry. -/
theorem siteLift_naturality {E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix Internal Internal ℂ) :
    let B : Matrix (C2D3DistributedField.Source (E:=E) (P:=Physical))
        (C2D3DistributedField.Source (E:=E) (P:=Physical)) ℂ :=
      fun s t => A s.1 t.1 * if s.2=t.2 then 1 else 0
    ((siteLift (E:=E) A * siteEncoder (E:=E) (P:=Physical)) :
      Matrix (Config (E:=E) (P:=Physical))
        (C2D3DistributedField.Source (E:=E) (P:=Physical)) ℂ) =
      (siteEncoder (E:=E) (P:=Physical) * B :
        Matrix (Config (E:=E) (P:=Physical))
          (C2D3DistributedField.Source (E:=E) (P:=Physical)) ℂ) := by
  dsimp only
  delta siteLift
  rw [Matrix.mul_assoc,Matrix.mul_assoc,
    siteEncoder_isometry (E:=E) (P:=Physical),Matrix.mul_one]

/-- Original fieldIsometry naturality is proved on the actual code basis then
    synthesized. Positions are never changed, selected or reweighted here. -/
theorem fieldIsometry_naturality (M : ℝ) (hM : 0 < M) (n : ℕ)
    (z base : Parameter) (hz : D3CountingMatter.chart z) (hb : D3CountingMatter.chart base)
    (v : EuclideanSpace ℂ (FiniteSource M hM n)) :
    nativeFrame M hM z base hz hb (fieldIsometry M hM n v) =
      fieldIsometry M hM n (sourceLift (sourceFrame z base) v) := by
  let J := C2NativeLocalizedQuantum.stageIsometry M hM n
  let S := sourceFrame z base
  have hcolumn (s : FiniteSource M hM n) :
      nativeFrame M hM z base hz hb (fieldIsometry M hM n (EuclideanSpace.single s 1)) =
        fieldIsometry M hM n (sourceLift S (EuclideanSpace.single s 1)) := by
    have hi : fieldIsometry M hM n (EuclideanSpace.single s 1) = commonCodeBasis M hM n s := by
      change (∑ r, (EuclideanSpace.single s (1:ℂ)) r • commonCodeBasis M hM n r) = _
      simp (config := {congrConsts := false}) [EuclideanSpace.single_apply,Pi.single_apply]
    have hv : sourceLift S (EuclideanSpace.single s 1) =
        WithLp.toLp 2 (fun r : FiniteSource M hM n =>
          (S (EuclideanSpace.single s.1 1)) r.1 *
            (EuclideanSpace.single s.2.1 (1:ℂ)) r.2.1 *
            (EuclideanSpace.single s.2.2.1 (1:ℂ)) r.2.2.1 *
            (EuclideanSpace.single s.2.2.2 (1:ℂ)) r.2.2.2) := by
      ext r
      have heq (a : Internal) (p : C2D3DistributedField.Position (E:=Sample M hM n)) :
          ((a,p) : FiniteSource M hM n)=s ↔ a=s.1 ∧ p=s.2 := by
        constructor
        · intro h
          exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
        · rintro ⟨h,h'⟩
          exact Prod.ext h h'
      by_cases hp : r.2=s.2
      · rcases r with ⟨ri,rp⟩
        dsimp at hp
        subst rp
        simp (config := {congrConsts := false}) [sourceLift,EuclideanSpace.single_apply,
          Pi.single_apply,Prod.mk.injEq,heq]
      · have hcoords : ¬ (r.2.1=s.2.1 ∧ r.2.2.1=s.2.2.1 ∧ r.2.2.2=s.2.2.2) := by
          intro he
          exact hp (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))
        simp (config := {congrConsts := false}) [sourceLift,EuclideanSpace.single_apply,
          Pi.single_apply,Prod.mk.injEq,heq,hp,← ite_and,hcoords,and_comm,and_left_comm,and_assoc]
    have hmap : nativeFrame M hM z base hz hb (commonCodeBasis M hM n s) =
        C2CompletedHilbertTensor.pure (S (EuclideanSpace.single s.1 1))
          (J (EuclideanSpace.single s.2.1 1))
          (J (EuclideanSpace.single s.2.2.1 1))
          (J (EuclideanSpace.single s.2.2.2 1)) :=
      C2CompletedHilbertTensor.completedMap_pure (sourceIsometry z base hz hb)
        (LinearIsometry.id : C2D3CompletedFieldReturn.H M hM →ₗᵢ[ℂ] C2D3CompletedFieldReturn.H M hM)
        (LinearIsometry.id : C2D3CompletedFieldReturn.H M hM →ₗᵢ[ℂ] C2D3CompletedFieldReturn.H M hM)
        (LinearIsometry.id : C2D3CompletedFieldReturn.H M hM →ₗᵢ[ℂ] C2D3CompletedFieldReturn.H M hM)
        (EuclideanSpace.single s.1 1) (J (EuclideanSpace.single s.2.1 1))
        (J (EuclideanSpace.single s.2.2.1 1)) (J (EuclideanSpace.single s.2.2.2 1))
    have hret : fieldIsometry M hM n (sourceLift S (EuclideanSpace.single s 1)) =
        C2CompletedHilbertTensor.pure (S (EuclideanSpace.single s.1 1))
          (J (EuclideanSpace.single s.2.1 1))
          (J (EuclideanSpace.single s.2.2.1 1))
          (J (EuclideanSpace.single s.2.2.2 1)) :=
      (congrArg (fieldIsometry M hM n) hv).trans
        (C2CompletedHilbertTensor.code_product J (S (EuclideanSpace.single s.1 1))
          (EuclideanSpace.single s.2.1 1) (EuclideanSpace.single s.2.2.1 1)
          (EuclideanSpace.single s.2.2.2 1))
    exact ((congrArg (nativeFrame M hM z base hz hb) hi).trans hmap).trans hret.symm
  let L := (nativeFrame M hM z base hz hb).toLinearMap.comp (fieldIsometry M hM n).toLinearMap
  let R := (fieldIsometry M hM n).toLinearMap.comp (sourceLift S)
  have he : L = R := by
    apply (EuclideanSpace.basisFun (FiniteSource M hM n) ℂ).toBasis.ext
    intro s
    simpa (config := {congrConsts := false}) only [L,R,LinearMap.comp_apply,
      OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply] using hcolumn s
  exact congrArg (fun A : EuclideanSpace ℂ (FiniteSource M hM n) →ₗ[ℂ] K M hM => A v) he

abbrev FramePoint := Parameter × Parameter

def frameDomain : Set FramePoint := {x | D3CountingMatter.chart x.1 ∧ D3CountingMatter.chart x.2}

def frameFunction (x : FramePoint) : Op := sourceFrame x.1 x.2

def relativeFunction (xy : FramePoint × FramePoint) : Op :=
  (frameFunction xy.1).adjoint.comp (frameFunction xy.2)

/-- A fixed-dimensional chart box. Its dimension never depends on sampler or Fourier cutoff. -/
def sourceBox (d : ℝ) : Set Parameter := Icc (d,d) (1-d,1-d)
def frameBox (d : ℝ) : Set FramePoint := sourceBox d ×ˢ sourceBox d

theorem sourceBox_chart {d : ℝ} (hd : 0 < d) {z : Parameter} (hz : z ∈ sourceBox d) :
    D3CountingMatter.chart z := by
  rcases hz with ⟨⟨hp,hq⟩,⟨hp',hq'⟩⟩
  exact ⟨lt_of_lt_of_le hd hp, by linarith, lt_of_lt_of_le hd hq, by linarith⟩

theorem frameDomain_open : IsOpen frameDomain := by
  exact ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))).prod
    ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))))

/-- Conjugation is real linear. Its norm is1, on the actual operator space. -/
def adjointRealLinear : Op →ₗ[ℝ] Op where
  toFun A := A.adjoint
  map_add' A B := (ContinuousLinearMap.adjoint : Op ≃ₗᵢ⋆[ℂ] Op).map_add A B
  map_smul' r A := by
    change (ContinuousLinearMap.adjoint : Op ≃ₗᵢ⋆[ℂ] Op) ((r : ℂ) • A) = r • A.adjoint
    rw [map_smulₛₗ]
    simp (config := {congrConsts := false})

def adjointReal : Op →L[ℝ] Op := adjointRealLinear.mkContinuous 1 (by
  intro A
  simpa (config := {congrConsts := false}) only [adjointRealLinear, one_mul] using
    ((ContinuousLinearMap.adjoint : Op ≃ₗᵢ⋆[ℂ] Op).norm_map A).le)

/-- Actual square-root entries are smooth precisely on the original chart. -/
theorem pairFrame_entry_smooth (i j : Pair) :
    ContDiffOn ℝ ∞ (fun x => pairFrame x i j) (Ioo (0:ℝ) 1) := by
  have hr : ContDiffOn ℝ ∞ (fun x : ℝ => Real.sqrt x) (Ioo (0:ℝ) 1) :=
    contDiffOn_id.sqrt (fun x hx => ne_of_gt hx.1)
  have hs : ContDiffOn ℝ ∞ (fun x : ℝ => Real.sqrt (1-x)) (Ioo (0:ℝ) 1) :=
    (contDiffOn_const.sub contDiffOn_id).sqrt (fun x hx => ne_of_gt (sub_pos.mpr hx.2))
  have hrc : ContDiffOn ℝ ∞ (fun x : ℝ => (Real.sqrt x : ℂ)) (Ioo (0:ℝ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hr
  have hsc : ContDiffOn ℝ ∞ (fun x : ℝ => (Real.sqrt (1-x) : ℂ)) (Ioo (0:ℝ) 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  unfold pairFrame
  split_ifs <;> first | exact hrc | exact hsc.neg | exact hsc | exact contDiffOn_const

theorem absoluteMatrix_smooth : ContDiffOn ℝ ∞ absoluteMatrix {z | D3CountingMatter.chart z} := by
  apply contDiffOn_pi.2
  intro i
  apply contDiffOn_pi.2
  intro j
  exact ((pairFrame_entry_smooth (registers i).1 (registers j).1).comp contDiffOn_snd
    (fun z hz => ⟨hz.2.2.1,hz.2.2.2⟩)).mul
    ((pairFrame_entry_smooth (registers i).2 (registers j).2).comp contDiffOn_fst
      (fun z hz => ⟨hz.1,hz.2.1⟩))

/-- The smoothness is in actual Hilbert operator norm: the matrix-to-operator
    conversion is a bounded linear map on the fixed original Internal alphabet. -/
theorem frameFunction_smooth : ContDiffOn ℝ ∞ frameFunction frameDomain := by
  have ha : ContDiffOn ℝ ∞ (fun x : FramePoint => absoluteMatrix x.1) frameDomain :=
    absoluteMatrix_smooth.comp contDiffOn_fst (fun x (hx : x ∈ frameDomain) => hx.1)
  have hb : ContDiffOn ℝ ∞ (fun x : FramePoint => absoluteMatrix x.2) frameDomain :=
    absoluteMatrix_smooth.comp contDiffOn_snd (fun x (hx : x ∈ frameDomain) => hx.2)
  have h1 := (operatorOfMatrix.restrictScalars ℝ).contDiff.comp_contDiffOn ha
  have h2 := (operatorOfMatrix.restrictScalars ℝ).contDiff.comp_contDiffOn hb
  have hh := h1.mul (adjointReal.contDiff.comp_contDiffOn h2)
  have he : frameFunction = (fun x : FramePoint =>
      (operatorOfMatrix (absoluteMatrix x.1)).comp (operatorOfMatrix (absoluteMatrix x.2)).adjoint) := by
    funext x
    rw [frameFunction,sourceFrame,sourceMatrix,operatorOfMatrix_mul,operatorOfMatrix_star]
  rw [he]
  exact hh

/-- Adjoint is bounded real linear; composition is multiplication in Op. -/
theorem relativeFunction_smooth :
    ContDiffOn ℝ ∞ relativeFunction (frameDomain ×ˢ frameDomain) := by
  have ha : ContDiffOn ℝ ∞ (fun xy : FramePoint × FramePoint => frameFunction xy.1)
      (frameDomain ×ˢ frameDomain) :=
    frameFunction_smooth.comp contDiffOn_fst
      (fun xy (h : xy ∈ frameDomain ×ˢ frameDomain) => h.1)
  have hb : ContDiffOn ℝ ∞ (fun xy : FramePoint × FramePoint => frameFunction xy.2)
      (frameDomain ×ˢ frameDomain) :=
    frameFunction_smooth.comp contDiffOn_snd
      (fun xy (h : xy ∈ frameDomain ×ˢ frameDomain) => h.2)
  have h1 := adjointReal.contDiff.comp_contDiffOn ha
  simpa (config := {congrConsts := false}) only [relativeFunction,adjointReal,adjointRealLinear,
    LinearMap.mkContinuous_apply,ContinuousLinearMap.mul_def] using h1.mul hb

@[simp] theorem relativeFunction_diagonal (x : FramePoint) (hx : x ∈ frameDomain) :
    relativeFunction (x,x) = ContinuousLinearMap.id ℂ _ :=
  (sourceFrame_unitary x.1 x.2 hx.1 hx.2).1

/- The independent law is proved with an arbitrary map G. Its inputs are
ordinary smoothness and a separately earned constant diagonal, not a frame
derivative or the desired stability estimate. Concrete matrix entries stay
opaque during this calculus proof. Both private proofs are uncredited. -/
private theorem diagonalDerivative_zero
    {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : A × A → V) (U : Set A) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ U)) (c : V)
    (hdiag : ∀ x ∈ U, G (x,x)=c) (x u : A) (hx : x ∈ U) :
    fderiv ℝ G (x,x) (u,u)=0 := by
  have hf : DifferentiableAt ℝ G (x,x) :=
    (hG.contDiffAt ((hU.prod hU).mem_nhds
      (show (x,x) ∈ U ×ˢ U from ⟨hx,hx⟩))).differentiableAt (by simp (config := {congrConsts := false}))
  let D : A →L[ℝ] A × A := (ContinuousLinearMap.id ℝ A).prod (ContinuousLinearMap.id ℝ A)
  have hd : HasFDerivAt (fun y : A => (y,y)) D x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_id x)
  have hc : HasFDerivAt (fun y : A => G (y,y)) ((fderiv ℝ G (x,x)).comp D) x :=
    hf.hasFDerivAt.comp (f := fun y : A => (y,y)) x hd
  have he : (fun y : A => G (y,y)) =ᶠ[𝓝 x] (fun _ => c) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hdiag y hy
  have hconst : HasFDerivAt (fun y : A => G (y,y)) (0 : A →L[ℝ] V) x :=
    (hasFDerivAt_const (𝕜:=ℝ) c x).congr_of_eventuallyEq he
  have hz : (fderiv ℝ G (x,x)).comp D=0 := hc.unique hconst
  have hv := congrArg (fun L : A →L[ℝ] V => L u) hz
  change fderiv ℝ G (x,x) (u,u)=0 at hv
  exact hv

private theorem compactDiagonal_C1
    {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : A × A → V) (U K : Set A) (hU : IsOpen U)
    (hK : IsCompact K) (hconvK : Convex ℝ K) (hKU : K ⊆ U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ U)) (c : V)
    (hdiag : ∀ x ∈ U, G (x,x)=c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ u v : A,
      ‖G (x,y)-c‖ ≤ C*‖y-x‖ ∧
      ‖fderiv ℝ G (x,y) (u,v)‖ ≤ C*(‖v-u‖+‖y-x‖*‖u‖) := by
  let Q := K ×ˢ K
  have hQ : IsCompact Q := hK.prod hK
  have hQU : Q ⊆ U ×ˢ U := fun xy hxy => ⟨hKU hxy.1,hKU hxy.2⟩
  have hUU := hU.prod hU
  have hD := hG.fderiv_of_isOpen hUU (m:=∞) (by simp (config := {congrConsts := false}))
  have hDD := hD.fderiv_of_isOpen hUU (m:=∞) (by simp (config := {congrConsts := false}))
  obtain ⟨B,hB⟩ := hQ.exists_bound_of_continuousOn
    (f := fderiv ℝ G) (hD.continuousOn.mono hQU)
  obtain ⟨B',hB'⟩ := hQ.exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ G)) (hDD.continuousOn.mono hQU)
  let C := max 1 (max B B')
  have hC : 1 ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left B B').trans (le_max_right _ _)
  have hB'C : B' ≤ C := (le_max_right B B').trans (le_max_right _ _)
  have hconv : Convex ℝ Q := hconvK.prod hconvK
  have hdiff (q) (hq : q ∈ Q) : DifferentiableAt ℝ G q :=
    (hG.contDiffAt (hUU.mem_nhds (hQU hq))).differentiableAt (by simp (config := {congrConsts := false}))
  have hdiffD (q) (hq : q ∈ Q) : DifferentiableAt ℝ (fderiv ℝ G) q :=
    (hD.contDiffAt (hUU.mem_nhds (hQU hq))).differentiableAt (by simp (config := {congrConsts := false}))
  refine ⟨C,hC,?_⟩
  intro x hx y hy u v
  have hxx : (x,x) ∈ Q := ⟨hx,hx⟩
  have hxy : (x,y) ∈ Q := ⟨hx,hy⟩
  have hxU : x ∈ U := hKU hx
  have hv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun q hq => (hB q hq).trans hBC) hxx hxy
  have hdv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiffD
    (fun q hq => (hB' q hq).trans hB'C) hxx hxy
  simp (config := {congrConsts := false}) only [Prod.sub_def,sub_self,Prod.norm_def,
    norm_zero,max_eq_right (norm_nonneg (y-x))] at hv hdv
  refine ⟨by simpa (config := {congrConsts := false}) only [hdiag x hxU] using hv,?_⟩
  have he : (u,v)=(u,u)+(0,v-u) := by ext <;> simp (config := {congrConsts := false})
  rw [he,map_add]
  have hz := diagonalDerivative_zero G U hU hG c hdiag x u hxU
  have he' : fderiv ℝ G (x,y) (u,u)=
      (fderiv ℝ G (x,y)-fderiv ℝ G (x,x)) (u,u) := by
    simp (config := {congrConsts := false}) [hz]
  rw [he']
  calc
    _ ≤ ‖(fderiv ℝ G (x,y)-fderiv ℝ G (x,x)) (u,u)‖+
        ‖fderiv ℝ G (x,y) (0,v-u)‖ := norm_add_le _ _
    _ ≤ (C*‖y-x‖)*‖u‖+C*‖v-u‖ := by
      apply add_le_add
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (by
          simpa (config := {congrConsts := false}) [Prod.norm_def] using
            mul_le_mul_of_nonneg_right hdv (norm_nonneg u))
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (by
          simpa (config := {congrConsts := false}) [Prod.norm_def] using
            mul_le_mul_of_nonneg_right ((hB (x,y) hxy).trans hBC) (norm_nonneg ((0:A),v-u)))
    _ = C*(‖v-u‖+‖y-x‖*‖u‖) := by ring

/-- The actual unitary diagonal supplies the independent calculus law. -/
theorem relativeFunction_diagonal_derivative (x u : FramePoint) (hx : x ∈ frameDomain) :
    fderiv ℝ relativeFunction (x,x) (u,u) = 0 := by
  exact diagonalDerivative_zero relativeFunction frameDomain frameDomain_open
    relativeFunction_smooth (ContinuousLinearMap.id ℂ InternalHilbert)
    relativeFunction_diagonal x u hx

/-- One fixed8D compact C2 law in actual Hilbert operator norm. -/
theorem relative_frame_C1_bound (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ frameBox d, ∀ y ∈ frameBox d,
      ∀ u v : FramePoint,
        ‖relativeFunction (x,y) - ContinuousLinearMap.id ℂ _‖ ≤ C * ‖y-x‖ ∧
        ‖fderiv ℝ relativeFunction (x,y) (u,v)‖ ≤
          C * (‖v-u‖ + ‖y-x‖ * ‖u‖) := by
  have hK : IsCompact (frameBox d) := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ (frameBox d) :=
    (convex_Icc (𝕜:=ℝ) (d,d) (1-d,1-d)).prod
      (convex_Icc (𝕜:=ℝ) (d,d) (1-d,1-d))
  have hKU : frameBox d ⊆ frameDomain := by
    intro x hx
    exact ⟨sourceBox_chart hd hx.1,sourceBox_chart hd hx.2⟩
  exact compactDiagonal_C1 relativeFunction frameDomain (frameBox d) frameDomain_open
    hK hconv hKU relativeFunction_smooth (ContinuousLinearMap.id ℂ InternalHilbert)
    relativeFunction_diagonal

end SixBirdsQGGR.Continuum.ActualOriginalSourceFrames
end


/-!
P6542 SOURCE ONLY / UNCOMPILED. This file consumes the actual P6541 first
volume jets. One positive coefficient radius is selected BEFORE every finite
Fourier alphabet and every bounded native-C1 direction family. Sampled bases
are their own literal finiteRecoveredParameter. No e^2 rate is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators NNReal Classical ENNReal
namespace SixBirdsQGGR.Continuum.ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open C2D3CompletedFieldReturn C2D3DistributedField C2NativeDistributedRegionModes
open NativeCutoffFourierPerturbation ActualNativeVolumeFirstDerivative ActualNativeFirstJetDerivatives
open ActualOriginalSourceFrames

section ActualMasses
variable {J : Type*} [Fintype J] {T0 ell : ℝ}

/-- Both actual original native event volumes, including the original /2. -/
def mass (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) (a : J → ℝ) : Parameter :=
  (transportedVolume M hM pole c m (1/2) (by norm_num)
      (C2D3MovingNativeRegions.eventRegion M hM z hz 0) a,
   transportedVolume M hM pole c m (1/2) (by norm_num)
      (C2D3MovingNativeRegions.eventRegion M hM z hz 1) a / 2)

def massDerivative (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) (a : J → ℝ) :
    (J → ℝ) →L[ℝ] Parameter :=
  (volumeDerivative M hM pole c m
      (C2D3MovingNativeRegions.eventRegion M hM z hz 0) a).prod
    ((1/2 : ℝ) • volumeDerivative M hM pole c m
      (C2D3MovingNativeRegions.eventRegion M hM z hz 1) a)

def sampledMass (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (a : J → ℝ) : Parameter :=
  sampledSourceParameter M hM pole c m (1/2) (by norm_num) z hz n a

def sampledMassDerivative (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) (a : J → ℝ) :
    (J → ℝ) →L[ℝ] Parameter :=
  (sampledDerivative M hM pole c m n
      (C2D3MovingNativeRegions.eventRegion M hM z hz 0) a).prod
    ((1/2 : ℝ) • sampledDerivative M hM pole c m n
      (C2D3MovingNativeRegions.eventRegion M hM z hz 1) a)

theorem mass_hasFDerivAt (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2)) :
    HasFDerivAt (mass M hM pole c m z hz) (massDerivative M hM pole c m z hz a) a := by
  have h0 := C2D3MovingNativeRegions.eventRegion_compact M hM z hz (0 : Fin 2)
  have h1 := C2D3MovingNativeRegions.eventRegion_compact M hM z hz (1 : Fin 2)
  delta mass massDerivative
  simpa (config := {congrConsts := false}) only [div_eq_mul_inv,one_mul,invOf_eq_inv,
    ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm] using
    (actual_volume_hasFDerivAt M hM pole c m (1/2) (by norm_num) _ h0.measurableSet
      h0.measure_lt_top.ne a ha).prodMk
      ((actual_volume_hasFDerivAt M hM pole c m (1/2) (by norm_num) _ h1.measurableSet
        h1.measure_lt_top.ne a ha).mul_const ((2:ℝ)⁻¹))

theorem sampledMass_hasFDerivAt (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2)) :
    HasFDerivAt (sampledMass M hM pole c m z hz n)
      (sampledMassDerivative M hM pole c m z hz n a) a := by
  delta sampledMass sampledSourceParameter sampledMassDerivative
  simpa (config := {congrConsts := false}) only [one_mul,div_eq_mul_inv, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm] using
    (actual_sampledVolume_hasFDerivAt M hM pole c m (1/2) (by norm_num) n (C2D3MovingNativeRegions.eventRegion M hM z hz 0) a ha).prodMk
      ((actual_sampledVolume_hasFDerivAt M hM pole c m (1/2) (by norm_num) n (C2D3MovingNativeRegions.eventRegion M hM z hz 1) a ha).mul_const ((2:ℝ)⁻¹))

@[simp] theorem sampledMass_zero (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    sampledMass M hM pole c m z hz n (0 : J → ℝ) = finiteRecoveredParameter M hM z hz n :=
  actual_finiteRecoveredParameter_at_zero M hM pole c m (1/2) (by norm_num)
    (by norm_num) z hz n

@[simp] theorem mass_zero (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) :
    mass M hM pole c m z hz (0 : J → ℝ) = z := by
  have hi (i : Fin 2) : transportedVolume M hM pole c m (1/2) (by norm_num)
      (C2D3MovingNativeRegions.eventRegion M hM z hz i) (0 : J → ℝ) =
        D3CountingMatter.atomMass z i := by
    rw [transportedVolume_zero M hM pole c m (1/2) (by norm_num) (by norm_num) _
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i).measurableSet
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i).measure_lt_top.ne]
    exact actualRegion_real_mass M hM z hz i
  change (transportedVolume M hM pole c m (1/2) (by norm_num)
      (C2D3MovingNativeRegions.eventRegion M hM z hz 0) 0,
    transportedVolume M hM pole c m (1/2) (by norm_num)
      (C2D3MovingNativeRegions.eventRegion M hM z hz 1) 0 / 2) = z
  rw [hi 0,hi 1]
  change (z.1,2*z.2/2)=z
  apply Prod.ext <;> dsimp <;> ring

/-- Homogeneous actual coefficient budget. -/
theorem lipschitzBudget_smul_real (c : Cutoff T0 ell) (m : J → Mode) (t : ℝ) (a : J → ℝ) :
    (lipschitzBudget c m (t • a) : ℝ) = |t| * (lipschitzBudget c m a : ℝ) := by
  simp (config := {congrConsts := false}) only [lipschitzBudget, NNReal.coe_sum, NNReal.coe_mul, coe_nnnorm,
    Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum, mul_assoc]

/-- Star-shapedness is earned from primitive coefficient data. -/
theorem segment_admissible (c : Cutoff T0 ell) (m : J → Mode)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : t • a ∈ coefficientDomain c m (1/2) := by
  change (lipschitzBudget c m (t • a) : ℝ) < (1/2:ℝ)
  rw [lipschitzBudget_smul_real, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (lipschitzBudget c m a).coe_nonneg ht.2).trans_lt ha

end ActualMasses

/-- Fixed support + the ACTUAL global Lipschitz constant controls both native
    displacement value and derivative. The chosen anchor lies outside UV<1. -/
theorem common_native_jet_budget {T0 ell : ℝ} (c : Cutoff T0 ell) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {J : Type*} [Fintype J] (m : J → Mode) (a : J → ℝ) x,
      ‖fourierJet c m x a‖ ≤ D * (lipschitzBudget c m a : ℝ) := by
  let y : StereoCoordinates := (angles 2 2, angles 0 0)
  have hyD : y ∉ coordinateDomain := by
    change ¬ ((2:ℝ)*2 < 1)
    norm_num
  have hy : y ∉ tsupport c.chi := fun h => hyD (c.support_domain h)
  obtain ⟨R,hR⟩ := c.compact.exists_bound_of_continuousOn
    (f := fun x : StereoCoordinates => dist x y) (continuous_id.dist continuous_const).continuousOn
  let D : ℝ := max 1 (max R 0)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D,hD,?_⟩
  intro J _ m a x
  rw [fourierJet_actual]
  by_cases hx : x ∈ tsupport c.chi
  · have hv0 := displacement_zero_off_support c m a y hy
    have hd : dist x y ≤ D := by
      have := hR x hx
      simpa (config := {congrConsts := false}) only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using
        this.trans ((le_max_left R 0).trans (le_max_right 1 (max R 0)))
    have hv : ‖displacement c m a x‖ ≤ D * (lipschitzBudget c m a : ℝ) := by
      have hb := (displacement_lipschitz c m a).dist_le_mul x y
      rw [hv0, dist_zero_right] at hb
      exact hb.trans (by nlinarith [(lipschitzBudget c m a).coe_nonneg])
    have hj : ‖fderiv ℝ (displacement c m a) x‖ ≤ D * (lipschitzBudget c m a : ℝ) :=
      (norm_fderiv_le_of_lipschitz ℝ (displacement_lipschitz c m a)).trans
        (le_mul_of_one_le_left (lipschitzBudget c m a).coe_nonneg hD)
    exact max_le hv hj
  · rw [displacement_zero_off_support c m a x hx,
      displacement_fderiv_zero_off_support c m a x hx]
    simpa (config := {congrConsts := false}) using mul_nonneg (by linarith : 0 ≤ D) (lipschitzBudget c m a).coe_nonneg

/-- Actual first mass derivative bound BEFORE every finite Fourier alphabet.
    Finite volume of each original event region is earned by its compactness. -/
theorem common_mass_direction_bound {T0 ell : ℝ} (M : ℝ) (hM : 0 < M)
    (pole : Sphere) (c : Cutoff T0 ell) (z : Parameter) (hz : D3CountingMatter.chart z) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {J : Type*} [Fintype J] (m : J → Mode) a,
      a ∈ coefficientDomain c m (1/2) → ∀ h (H : ℝ), 0 ≤ H →
      (∀ x ∈ coordinateDomain, ‖fourierJet c m x h‖ ≤ H) →
      ‖massDerivative M hM pole c m z hz a h‖ ≤ B*H := by
  obtain ⟨C,hC,hbound⟩ := actual_first_derivative_uniform_bound M hM c (1/2) (by norm_num)
  let B := 2*C+1
  have hB : 1 ≤ B := by dsimp [B]; linarith
  refine ⟨B,hB,?_⟩
  intro J _ m a ha h H hH hjet
  have hmassAll (i : Fin 2) :
      (nativeMeasure M hM).real (C2D3MovingNativeRegions.eventRegion M hM z hz i) ≤ 2 := by
    change (nativeMeasure M hM).real (actualRegion M hM z hz i) ≤ 2
    rw [actualRegion_real_mass]
    fin_cases i <;> simp (config := {congrConsts := false}) [D3CountingMatter.atomMass] <;>
      linarith only [hz.2.1,hz.2.2.2]
  have hi (i : Fin 2) : ‖volumeDerivative M hM pole c m
      (C2D3MovingNativeRegions.eventRegion M hM z hz i) a h‖ ≤ 2*C*H := by
    let S := C2D3MovingNativeRegions.eventRegion M hM z hz i
    have hS := C2D3MovingNativeRegions.eventRegion_compact M hM z hz i
    have hSfin : nativeMeasure M hM S < (⊤ : ℝ≥0∞) := hS.measure_lt_top
    rw [volumeDerivative, ContinuousLinearMap.integral_apply
      (nativeDerivative_integrableOn M hM pole c m (1/2) (by norm_num) a ha S hSfin.ne)]
    have hb := norm_setIntegral_le_of_norm_le_const_ae hSfin
      (ae_of_all _ (fun x => (hbound m a ha pole x h).trans
        (mul_le_mul_of_nonneg_left (hjet _ (NativeChartJacobianLift.nativeChart pole x).property) hC)))
    calc
      _ ≤ C*H*(nativeMeasure M hM).real S := hb
      _ ≤ C*H*2 := mul_le_mul_of_nonneg_left (hmassAll i) (mul_nonneg hC hH)
      _ = 2*C*H := by ring
  change max ‖volumeDerivative M hM pole c m _ a h‖
    ‖((1/2 : ℝ) • volumeDerivative M hM pole c m _ a) h‖ ≤ B*H
  apply max_le
  · exact (hi 0).trans
      (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith only [hC]) hH)
  · rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have hh : |volumeDerivative M hM pole c m
        (C2D3MovingNativeRegions.eventRegion M hM z hz 1) a h| ≤ 2*C*H := by
      simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using hi 1
    calc
      _ ≤ (1/2:ℝ)*(2*C*H) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = C*H := by ring
      _ ≤ B*H := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith only [hC]) hH

/-- MVT on the straight coefficient path t*a. This pays the original chart
    applicability; no primitive source-chart condition is added to the family. -/
theorem actual_mass_displacement_bound {T0 ell : ℝ} (M : ℝ) (hM : 0 < M)
    (pole : Sphere) (c : Cutoff T0 ell) (z : Parameter) (hz : D3CountingMatter.chart z) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {J : Type*} [Fintype J] (m : J → Mode) a,
      a ∈ coefficientDomain c m (1/2) →
        ‖mass M hM pole c m z hz a-z‖ ≤ A*(lipschitzBudget c m a : ℝ) := by
  obtain ⟨D,hD,hjet⟩ := common_native_jet_budget c
  obtain ⟨B,hB,hbound⟩ := common_mass_direction_bound M hM pole c z hz
  refine ⟨B*D,by nlinarith,?_⟩
  intro J _ m a ha
  let f : ℝ → Parameter := fun t => mass M hM pole c m z hz (t • a)
  let f' : ℝ → Parameter := fun t => massDerivative M hM pole c m z hz (t • a) a
  have hder (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (f' t) t := by
    simpa (config := {congrConsts := false}) only [f,f',Function.comp_def,id_eq,one_smul] using
      (mass_hasFDerivAt M hM pole c m z hz (t • a)
        (segment_admissible c m a ha t ht)).comp_hasDerivAt t ((hasDerivAt_id t).smul_const a)
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖f' t‖ ≤ B*D*(lipschitzBudget c m a : ℝ) := by
    simpa (config := {congrConsts := false}) only [mul_assoc] using hbound m (t • a)
      (segment_admissible c m a ha t ⟨ht.1,ht.2.le⟩) a
      (D*(lipschitzBudget c m a : ℝ))
      (mul_nonneg (by linarith) (lipschitzBudget c m a).coe_nonneg)
      (fun x _ => hjet m a x)
  have hv := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hder t ht).hasDerivWithinAt) hb
  simpa (config := {congrConsts := false}) only [f, one_smul, zero_smul, mass_zero] using hv

/-- Reference chart margin is CONSTRUCTED from the original chart point. -/
theorem reference_margin (z : Parameter) (hz : D3CountingMatter.chart z) :
    ∃ d : ℝ, 0 < d ∧ z ∈ sourceBox (4*d) := by
  let d := min (min z.1 (1-z.1)) (min z.2 (1-z.2)) / 4
  have hd : 0 < d := by
    exact div_pos (lt_min (lt_min hz.1 (sub_pos.mpr hz.2.1))
      (lt_min hz.2.2.1 (sub_pos.mpr hz.2.2.2))) (by norm_num)
  have h1 : 4*d ≤ z.1 := by dsimp [d]; linarith [min_le_left z.1 (1-z.1), min_le_left (min z.1 (1-z.1)) (min z.2 (1-z.2))]
  have h2 : 4*d ≤ 1-z.1 := by dsimp [d]; linarith [min_le_right z.1 (1-z.1), min_le_left (min z.1 (1-z.1)) (min z.2 (1-z.2))]
  have h3 : 4*d ≤ z.2 := by dsimp [d]; linarith [min_le_left z.2 (1-z.2), min_le_right (min z.1 (1-z.1)) (min z.2 (1-z.2))]
  have h4 : 4*d ≤ 1-z.2 := by dsimp [d]; linarith [min_le_right z.2 (1-z.2), min_le_right (min z.1 (1-z.1)) (min z.2 (1-z.2))]
  exact ⟨d,hd,⟨⟨h1,h3⟩,⟨by linarith,by linarith⟩⟩⟩

theorem sourceBox_perturb {d : ℝ} (hd : 0 ≤ d) {z w : Parameter}
    (hz : z ∈ sourceBox (2*d)) (hw : ‖w-z‖ ≤ d) : w ∈ sourceBox d := by
  have h0 : |w.1-z.1| ≤ d := (le_max_left _ _).trans hw
  have h1 : |w.2-z.2| ≤ d := (le_max_right _ _).trans hw
  rcases abs_le.mp h0 with ⟨h0,h0'⟩
  rcases abs_le.mp h1 with ⟨h1,h1'⟩
  exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

/-- ONE positive epsilon for EVERY finite alphabet, hence for every prefix of
    the accepted common envelope. No coordinate radius is shrunk at later r. -/
theorem common_continuum_source_margin {T0 ell : ℝ} (M : ℝ) (hM : 0 < M)
    (pole : Sphere) (c : Cutoff T0 ell) (z : Parameter) (hz : D3CountingMatter.chart z) :
    ∃ d epsilon : ℝ, 0 < d ∧ 0 < epsilon ∧ epsilon ≤ 1/8 ∧
      z ∈ sourceBox (2*d) ∧
      ∀ {J : Type*} [Fintype J] (m : J → Mode) a,
        (lipschitzBudget c m a : ℝ) ≤ 2*epsilon →
          a ∈ coefficientDomain c m (1/2) ∧ mass M hM pole c m z hz a ∈ sourceBox (2*d) := by
  obtain ⟨d,hd,hz4⟩ := reference_margin z hz
  obtain ⟨A,hA,hbound⟩ := actual_mass_displacement_bound M hM pole c z hz
  let epsilon := min (1/8 : ℝ) (d/(2*A+1))
  have he : 0 < epsilon := lt_min (by norm_num) (div_pos hd (by linarith))
  have he8 : epsilon ≤ 1/8 := min_le_left _ _
  have heA : A*(2*epsilon) ≤ d := by
    have := min_le_right (1/8:ℝ) (d/(2*A+1))
    have hden : 0 < 2*A+1 := by linarith
    have h' := (le_div_iff₀ hden).mp this
    nlinarith
  have hz2 : z ∈ sourceBox (2*d) := by
    exact ⟨⟨by linarith [hz4.1.1],by linarith [hz4.1.2]⟩,
      ⟨by linarith [hz4.2.1],by linarith [hz4.2.2]⟩⟩
  refine ⟨d,epsilon,hd,he,he8,hz2,?_⟩
  intro J _ m a ha
  have ha' : a ∈ coefficientDomain c m (1/2) := by
    change (lipschitzBudget c m a : ℝ) < (1/2:ℝ)
    linarith
  have hdist := (hbound m a ha').trans
    ((mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ A)).trans heA)
  have h0 : |(mass M hM pole c m z hz a).1-z.1| ≤ d := (le_max_left _ _).trans hdist
  have h1 : |(mass M hM pole c m z hz a).2-z.2| ≤ d := (le_max_right _ _).trans hdist
  rcases abs_le.mp h0 with ⟨h0,h0'⟩
  rcases abs_le.mp h1 with ⟨h1,h1'⟩
  refine ⟨ha',⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩ <;> linarith [hz4.1.1,hz4.1.2,hz4.2.1,hz4.2.2]

section FrameReturn
variable {J : Type*} [Fintype J] {T0 ell : ℝ}

def actualFrame (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) (a : J → ℝ) : Op :=
  sourceFrame (mass M hM pole c m z hz a) (mass M hM pole c m z hz 0)

def actualSampledFrame (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) (a : J → ℝ) : Op :=
  sourceFrame (sampledMass M hM pole c m z hz n a) (sampledMass M hM pole c m z hz n 0)

/-- Literal relative source frame S(a)^* S_n(a), with its actual parameter derivative. -/
def actualRelativeFrame (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell)
    (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) (a : J → ℝ) : Op :=
  (actualFrame M hM pole c m z hz a).adjoint.comp
    (actualSampledFrame M hM pole c m z hz n a)

/-- Chain rule for the actual parameter map; base coordinates have derivative0. -/
theorem actualRelativeFrame_hasFDerivAt (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2))
    (hcur : D3CountingMatter.chart (mass M hM pole c m z hz a))
    (hbase : D3CountingMatter.chart (mass M hM pole c m z hz 0))
    (hncur : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hnbase : D3CountingMatter.chart (sampledMass M hM pole c m z hz n 0)) :
    HasFDerivAt (actualRelativeFrame M hM pole c m z hz n)
      ((fderiv ℝ relativeFunction
        ((mass M hM pole c m z hz a,mass M hM pole c m z hz 0),
         (sampledMass M hM pole c m z hz n a,sampledMass M hM pole c m z hz n 0))).comp
        (((massDerivative M hM pole c m z hz a).prod 0).prod
          ((sampledMassDerivative M hM pole c m z hz n a).prod 0))) a := by
  have hU : ((mass M hM pole c m z hz a,mass M hM pole c m z hz 0),
      (sampledMass M hM pole c m z hz n a,sampledMass M hM pole c m z hz n 0)) ∈
      frameDomain ×ˢ frameDomain := ⟨⟨hcur,hbase⟩,⟨hncur,hnbase⟩⟩
  have hf : DifferentiableAt ℝ relativeFunction
      ((mass M hM pole c m z hz a,mass M hM pole c m z hz 0),
       (sampledMass M hM pole c m z hz n a,sampledMass M hM pole c m z hz n 0)) :=
    (relativeFunction_smooth.contDiffAt
      ((frameDomain_open.prod frameDomain_open).mem_nhds hU)).differentiableAt
        (by simp (config := {congrConsts := false}))
  have hp : HasFDerivAt (fun b =>
      ((mass M hM pole c m z hz b,mass M hM pole c m z hz 0),
       (sampledMass M hM pole c m z hz n b,sampledMass M hM pole c m z hz n 0)))
      (((massDerivative M hM pole c m z hz a).prod 0).prod
        ((sampledMassDerivative M hM pole c m z hz n a).prod 0)) a :=
    ((mass_hasFDerivAt M hM pole c m z hz a ha).prodMk (hasFDerivAt_const _ a)).prodMk
      ((sampledMass_hasFDerivAt M hM pole c m z hz n a ha).prodMk (hasFDerivAt_const _ a))
  exact hf.hasFDerivAt.comp a hp

theorem actualSampledFrame_sourceKet (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (a : J → ℝ)
    (hcur : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hb : D3CountingMatter.chart (finiteRecoveredParameter M hM z hz n)) :
    actualSampledFrame M hM pole c m z hz n a
      (sourceKet (finiteRecoveredParameter M hM z hz n)) =
        sourceKet (sampledMass M hM pole c m z hz n a) := by
  unfold actualSampledFrame
  rw [sampledMass_zero]
  exact sourceFrame_sourceKet _ _ hcur hb

/-- Actual fullState entries, retaining every off-diagonal source coherence. -/
theorem actualSampledFrame_fullState (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (c : Cutoff T0 ell) (m : J → Mode) (z : Parameter) (hz : D3CountingMatter.chart z)
    (n : ℕ) (a : J → ℝ)
    (hcur : D3CountingMatter.chart (sampledMass M hM pole c m z hz n a))
    (hb : D3CountingMatter.chart (finiteRecoveredParameter M hM z hz n)) (i j : Internal) :
    (actualSampledFrame M hM pole c m z hz n a
      (sourceKet (finiteRecoveredParameter M hM z hz n))) i *
      star ((actualSampledFrame M hM pole c m z hz n a
        (sourceKet (finiteRecoveredParameter M hM z hz n))) j) =
    (D3CountingMatter.fullState (sampledMass M hM pole c m z hz n a).1
      (sampledMass M hM pole c m z hz n a).2).matrix i j := by
  rw [actualSampledFrame_sourceKet M hM pole c m z hz n a hcur hb, fullState_entry]
  rfl

end FrameReturn

/-- Vector-valued versions of the P6541 scalar bounds. The /2 never enlarges
    the second coordinate error. The tail remains before ALL p and labels. -/
theorem actual_mass_first_jets_uniform {T0 ell : ℝ} (M : ℝ) (hM : 0 < M)
    (pole : Sphere) (c : Cutoff T0 ell) (H : ℝ) (hH : 0 ≤ H)
    (z : Parameter) (hz : D3CountingMatter.chart z) :
    ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ p : DirectionalParameter c (1/2) H,
      ‖sampledMass M hM pole c p.modes z hz n p.coefficient -
        mass M hM pole c p.modes z hz p.coefficient‖ < e ∧
      ‖sampledMassDerivative M hM pole c p.modes z hz n p.coefficient p.direction -
        massDerivative M hM pole c p.modes z hz p.coefficient p.direction‖ < e := by
  intro e he
  filter_upwards [actual_event_volume_first_jets_uniform M hM pole c (1/2)
    (by norm_num) H hH z hz e he] with n hn
  intro p
  have h0 := hn p 0
  have h1 := hn p 1
  have h0d := (actual_sampledVolume_hasFDerivAt M hM pole c p.modes (1/2) (by norm_num)
    n (C2D3MovingNativeRegions.eventRegion M hM z hz 0) p.coefficient p.admissible).fderiv
  have h1d := (actual_sampledVolume_hasFDerivAt M hM pole c p.modes (1/2) (by norm_num)
    n (C2D3MovingNativeRegions.eventRegion M hM z hz 1) p.coefficient p.admissible).fderiv
  have h0c := (actual_volume_hasFDerivAt M hM pole c p.modes (1/2) (by norm_num)
    (C2D3MovingNativeRegions.eventRegion M hM z hz 0)
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 0).measurableSet
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 0).measure_lt_top.ne
    p.coefficient p.admissible).fderiv
  have h1c := (actual_volume_hasFDerivAt M hM pole c p.modes (1/2) (by norm_num)
    (C2D3MovingNativeRegions.eventRegion M hM z hz 1)
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measurableSet
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measure_lt_top.ne
    p.coefficient p.admissible).fderiv

  constructor
  · change max |sampledVolume _ _ _ _ _ _ _ _ _ _ - transportedVolume _ _ _ _ _ _ _ _ _|
      |sampledVolume _ _ _ _ _ _ _ _ _ _ / 2 - transportedVolume _ _ _ _ _ _ _ _ _ / 2| < e
    apply max_lt h0.1
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans_lt h1.1

  · rw [h0d,h0c] at h0
    rw [h1d,h1c] at h1
    suffices hdiv : max |sampledDerivative M hM pole c p.modes n
        (C2D3MovingNativeRegions.eventRegion M hM z hz 0) p.coefficient p.direction -
      volumeDerivative M hM pole c p.modes
        (C2D3MovingNativeRegions.eventRegion M hM z hz 0) p.coefficient p.direction|
      |sampledDerivative M hM pole c p.modes n
        (C2D3MovingNativeRegions.eventRegion M hM z hz 1) p.coefficient p.direction * (1/2) -
      volumeDerivative M hM pole c p.modes
        (C2D3MovingNativeRegions.eventRegion M hM z hz 1) p.coefficient p.direction * (1/2)| < e by
      simpa (config := {congrConsts := false}) only [sampledMassDerivative,massDerivative,
        ContinuousLinearMap.prod_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
        Prod.norm_def,Prod.sub_def,Real.norm_eq_abs,mul_comm] using hdiv
    apply max_lt h0.2
    rw [← sub_mul, abs_mul]
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (by norm_num : (1/2:ℝ) ≤ 1)).trans_lt h1.2

/-- ONE finite-stage tail for the actual relative source frame AND its actual
    Frechet derivative. No target convergence or target derivative is a field.
    Original labels, own finite bases and all finite Fourier alphabets survive.
    This is a C1-norm estimate in the native jet budget; no e^2 rate is needed. -/
theorem actual_source_frames_uniform_C1 {T0 ell : ℝ} (M : ℝ) (hM : 0 < M)
    (pole : Sphere) (c : Cutoff T0 ell) (z : Parameter) (hz : D3CountingMatter.chart z) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ 1/8 ∧ ∀ H : ℝ, 0 ≤ H →
      ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop, ∀ p : DirectionalParameter c (1/2) H,
        (lipschitzBudget c p.modes p.coefficient : ℝ) ≤ 2*epsilon →
        D3CountingMatter.chart (mass M hM pole c p.modes z hz p.coefficient) ∧
        D3CountingMatter.chart (sampledMass M hM pole c p.modes z hz n p.coefficient) ∧
        D3CountingMatter.chart (finiteRecoveredParameter M hM z hz n) ∧
        ‖actualRelativeFrame M hM pole c p.modes z hz n p.coefficient -
            ContinuousLinearMap.id ℂ _‖ +
          ‖fderiv ℝ (actualRelativeFrame M hM pole c p.modes z hz n)
              p.coefficient p.direction‖ < eta := by
  obtain ⟨d,epsilon,hd,he,he8,hzbox,hmargin⟩ :=
    common_continuum_source_margin M hM pole c z hz
  obtain ⟨C,hC,hframe⟩ := relative_frame_C1_bound d hd
  obtain ⟨B,hB,hbound⟩ := common_mass_direction_bound M hM pole c z hz
  refine ⟨epsilon,he,he8,?_⟩
  intro H hH eta heta
  have hBH : 0 ≤ B*H := mul_nonneg (by linarith) hH
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hden : 0 < C*(2+B*H)+1 := by positivity
  let e := min (d/2) (eta/(C*(2+B*H)+1))
  have he' : 0 < e := lt_min (by positivity) (div_pos heta hden)
  have hed : e ≤ d := (min_le_left _ _).trans (by linarith)
  have heeta : C*(e+e*(1+B*H)) < eta := by
    have hh := min_le_right (d/2) (eta/(C*(2+B*H)+1))
    have hh' := (le_div_iff₀ hden).mp hh
    nlinarith
  filter_upwards [actual_mass_first_jets_uniform M hM pole c H hH z hz e he'] with n hn
  intro p hp
  let p0 : DirectionalParameter c (1/2) H :=
    ⟨p.dim,p.modes,0,zero_coefficient_admissible c p.modes (1/2) (by norm_num),0,
      by intro x hx; simp (config := {congrConsts := false}); exact hH⟩
  have hcur := (hmargin p.modes p.coefficient hp).2
  have hzero : mass M hM pole c p.modes z hz 0 ∈ sourceBox (2*d) := by
    simpa (config := {congrConsts := false}) only [mass_zero] using hzbox
  have hnp := hn p
  have hn0 := (hn p0).1
  have hnc : sampledMass M hM pole c p.modes z hz n p.coefficient ∈ sourceBox d :=
    sourceBox_perturb hd.le hcur (hnp.1.le.trans hed)
  have hnb : sampledMass M hM pole c p.modes z hz n 0 ∈ sourceBox d :=
    sourceBox_perturb hd.le hzero (hn0.le.trans hed)
  have hcx : mass M hM pole c p.modes z hz p.coefficient ∈ sourceBox d := by
    exact ⟨⟨by linarith [hcur.1.1],by linarith [hcur.1.2]⟩,
      ⟨by linarith [hcur.2.1],by linarith [hcur.2.2]⟩⟩
  have hbx : mass M hM pole c p.modes z hz 0 ∈ sourceBox d := by
    exact ⟨⟨by linarith [hzero.1.1],by linarith [hzero.1.2]⟩,
      ⟨by linarith [hzero.2.1],by linarith [hzero.2.2]⟩⟩
  let x : FramePoint := (mass M hM pole c p.modes z hz p.coefficient,
    mass M hM pole c p.modes z hz 0)
  let y : FramePoint := (sampledMass M hM pole c p.modes z hz n p.coefficient,
    sampledMass M hM pole c p.modes z hz n 0)
  let u : FramePoint := (massDerivative M hM pole c p.modes z hz p.coefficient p.direction,0)
  let v : FramePoint := (sampledMassDerivative M hM pole c p.modes z hz n p.coefficient p.direction,0)
  have hxy : ‖y-x‖ ≤ e := by exact max_le hnp.1.le hn0.le
  have hvu : ‖v-u‖ ≤ e := by simpa (config := {congrConsts := false}) [v,u,Prod.norm_def] using hnp.2.le
  have hu : ‖u‖ ≤ B*H := by
    simpa (config := {congrConsts := false}) [u,Prod.norm_def] using hbound p.modes p.coefficient p.admissible
      p.direction H hH p.direction_bound
  have hs := hframe x ⟨hcx,hbx⟩ y ⟨hnc,hnb⟩ u v
  have hdiff := actualRelativeFrame_hasFDerivAt M hM pole c p.modes z hz n p.coefficient
    p.admissible (sourceBox_chart hd hcx) (sourceBox_chart hd hbx)
    (sourceBox_chart hd hnc) (sourceBox_chart hd hnb)
  refine ⟨sourceBox_chart hd hcx,sourceBox_chart hd hnc,?_,?_⟩
  · simpa (config := {congrConsts := false}) only [sampledMass_zero] using sourceBox_chart hd hnb
  · rw [hdiff.fderiv]
    change ‖relativeFunction (x,y)-ContinuousLinearMap.id ℂ InternalHilbert‖ +
      ‖fderiv ℝ relativeFunction (x,y) (u,v)‖ < eta
    calc
      _ ≤ C*‖y-x‖ + C*(‖v-u‖+‖y-x‖*‖u‖) := add_le_add hs.1 hs.2
      _ ≤ C*(e+e*(1+B*H)) := by
        nlinarith [mul_nonneg (norm_nonneg (y-x)) (norm_nonneg u),
          mul_le_mul hxy hu (norm_nonneg u) he'.le]
      _ < eta := heeta

/-- Literal finite Source relative matrix, with all old Sample positions. -/
def actualFiniteSourceRelative {J : Type*} [Fintype J] {T0 ell : ℝ}
    (M : ℝ) (hM : 0 < M) (pole : Sphere) (c : Cutoff T0 ell) (m : J → Mode)
    (z : Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) (a : J → ℝ) :
    EuclideanSpace ℂ (FiniteSource M hM n) →L[ℂ] EuclideanSpace ℂ (FiniteSource M hM n) :=
  sourceLiftOperator (actualRelativeFrame M hM pole c m z hz n a)

/-- The same UNIFORM C1 budget on the actual finite Source operator. There is
    no factor card(Sample), card(Source), or Fourier dimension. Site naturality
    is the exact siteLift_naturality identity in the companion source. -/
theorem actual_finite_source_uniform_C1 {T0 ell : ℝ} (M : ℝ) (hM : 0 < M)
    (pole : Sphere) (c : Cutoff T0 ell) (z : Parameter) (hz : D3CountingMatter.chart z) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ 1/8 ∧ ∀ H : ℝ, 0 ≤ H →
      ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop, ∀ p : DirectionalParameter c (1/2) H,
        (lipschitzBudget c p.modes p.coefficient : ℝ) ≤ 2*epsilon →
        ‖actualFiniteSourceRelative M hM pole c p.modes z hz n p.coefficient-
          ContinuousLinearMap.id ℂ _‖ +
        ‖fderiv ℝ (actualFiniteSourceRelative M hM pole c p.modes z hz n)
          p.coefficient p.direction‖ < eta := by
  obtain ⟨epsilon,he,he8,hreturn⟩ := actual_source_frames_uniform_C1 M hM pole c z hz
  refine ⟨epsilon,he,he8,?_⟩
  intro H hH eta heta
  filter_upwards [hreturn H hH eta heta] with n hn
  intro p hp
  obtain ⟨hc,hnc,hnb,herr⟩ := hn p hp
  have hbase : D3CountingMatter.chart (mass M hM pole c p.modes z hz 0) := by
    simpa (config := {congrConsts := false}) only [mass_zero] using hz
  have hnb' : D3CountingMatter.chart (sampledMass M hM pole c p.modes z hz n 0) := by
    simpa (config := {congrConsts := false}) only [sampledMass_zero] using hnb
  have hd := actualRelativeFrame_hasFDerivAt M hM pole c p.modes z hz n p.coefficient
    p.admissible hc hbase hnc hnb'
  have hdlift := ((sourceLiftOperator (E:=Sample M hM n)).restrictScalars ℝ).hasFDerivAt.comp
    p.coefficient hd.differentiableAt.hasFDerivAt
  change HasFDerivAt (actualFiniteSourceRelative M hM pole c p.modes z hz n) _
    p.coefficient at hdlift
  have hfirst := sourceLiftOperator_error_le (E:=Sample M hM n)
    (actualRelativeFrame M hM pole c p.modes z hz n p.coefficient)
  have hsecond : ‖fderiv ℝ (actualFiniteSourceRelative M hM pole c p.modes z hz n)
      p.coefficient p.direction‖ ≤
      ‖fderiv ℝ (actualRelativeFrame M hM pole c p.modes z hz n) p.coefficient p.direction‖ := by
    have he := congrArg (fun L : (Fin p.dim → ℝ) →L[ℝ]
        (EuclideanSpace ℂ (FiniteSource M hM n) →L[ℂ] EuclideanSpace ℂ (FiniteSource M hM n)) =>
          L p.direction) hdlift.fderiv
    change fderiv ℝ (actualFiniteSourceRelative M hM pole c p.modes z hz n)
      p.coefficient p.direction = sourceLiftCLM (E:=Sample M hM n)
        (fderiv ℝ (actualRelativeFrame M hM pole c p.modes z hz n)
          p.coefficient p.direction) at he
    exact (congrArg norm he).le.trans (sourceLiftCLM_norm_le (E:=Sample M hM n) _)
  exact (add_le_add hfirst hsecond).trans_lt herr

/-- The single epsilon above can be inserted directly in P6539's unchanged
    infinite envelope: every prefix satisfies the original native budget. -/
theorem common_envelope_source_applicability {T0 ell : ℝ} (M : ℝ) (hM : 0 < M)
    (pole : Sphere) (c : Cutoff T0 ell) (z : Parameter) (hz : D3CountingMatter.chart z) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ epsilon ≤ 1/8 ∧
      ∀ modes : ℕ → Mode, ∀ n : ℕ, ∀ a : Fin n → ℝ,
        (∀ j, |a j| ≤ NativeCommonFourierEnvelope.delta c modes epsilon j.val) →
        D3CountingMatter.chart (mass M hM pole c (fun j : Fin n => modes j.val) z hz a) := by
  obtain ⟨d,epsilon,hd,he,he8,hzbox,hmargin⟩ := common_continuum_source_margin M hM pole c z hz
  refine ⟨epsilon,he,he8,?_⟩
  intro modes n a ha
  exact sourceBox_chart (by linarith : 0 < 2*d)
    (hmargin _ a (NativeCommonFourierEnvelope.actual_prefix_budget c modes he n a ha)).2

end SixBirdsQGGR.Continuum.ActualOriginalSourceFrames.ActualNativeSourceFrameReturn
end
