import SixBirdsQGGR.Continuum.KerrNativeCellQuantum
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
P5682. Original V2.C2.JOINT / V2.C2.CONSUMPTION. WRITTEN / UNCOMPILED.
The imported KerrNativeCellQuantum is the accepted canonical P5680 owner.
This new instrument remains unaccepted until root compilation and qualification.

The actual completed fourfold Hilbert tensor receives native multiplication
in each of its three spatial factors. Reflection gives the bounded extension
using the already proved completed-isometry universal map. Native reject is
the complement of all-three-in-stage bulk, not the finite source-code
complement. Exact finite-ancilla CP acts on PiLp 2 (Anc → K).
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory
open scoped Classical BigOperators InnerProductSpace TensorProduct ComplexConjugate
open scoped Matrix ComplexOrder

namespace SixBirdsQGGR.Continuum.C2KerrNativeTripleInstrument
open C2KerrCornerAttachment C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum

/-! The following are genuine Hilbert-space operator constructions. Their
projection hypotheses are proved for the native multipliers below. -/
section Reflection
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def reflection (T : F →L[ℂ] F) : F →L[ℂ] F := 1 - (2 : ℂ) • T

theorem reflection_square (T : F →L[ℂ] F) (hT : T.comp T = T) :
    (reflection T).comp (reflection T) = 1 := by
  ext x
  have hx := congrArg (fun S : F →L[ℂ] F => S x) hT
  change T (T x) = T x at hx
  simp (config := {congrConsts := false}) only [reflection, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply, map_sub, map_smul, hx,
    ContinuousLinearMap.comp_apply]
  module

theorem reflection_adjoint (T : F →L[ℂ] F) (hT : T.adjoint = T) :
    (reflection T).adjoint = reflection T := by
  simp (config := {congrConsts := false}) [reflection, ContinuousLinearMap.one_def, map_sub, map_smulₛₗ, hT, map_ofNat]

def reflectionIsometry (T : F →L[ℂ] F) (hsa : T.adjoint = T)
    (hid : T.comp T = T) : F →ₗᵢ[ℂ] F where
  __ := (reflection T).toLinearMap
  norm_map' := (reflection T).norm_map_iff_adjoint_comp_self.mpr (by
    rw [reflection_adjoint T hsa, reflection_square T hid])

end Reflection

variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

abbrev Field := K P Mat
abbrev Outcome (n : ℕ) := Option (Position P n)
abbrev Operator := Field P Mat →L[ℂ] Field P Mat

/-! Pure tensors span densely. The proof uses the actual three algebraic
tensor inductions and then the actual completion induction. -/
theorem pure_ext {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (S T : Field P Mat →L[ℂ] Z)
    (h : ∀ a u v w, S (C2CompletedHilbertTensor.pure a u v w) =
      T (C2CompletedHilbertTensor.pure a u v w)) : S = T := by
  apply ContinuousLinearMap.ext
  intro x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq S.continuous T.continuous) ?_
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp only [UniformSpace.Completion.coe_zero, map_zero]
  | tmul ab u =>
    induction ab using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero, map_zero]
    | tmul av v =>
      induction av using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero, map_zero]
      | tmul a w => exact h a w v u
      | add av bv ha hb =>
        simpa only [TensorProduct.add_tmul, UniformSpace.Completion.coe_add, map_add]
          using congrArg₂ (· + ·) ha hb
    | add ab bb ha hb =>
      simpa only [TensorProduct.add_tmul, UniformSpace.Completion.coe_add, map_add]
        using congrArg₂ (· + ·) ha hb
  | add y z hy hz =>
    simpa only [UniformSpace.Completion.coe_add, map_add] using congrArg₂ (· + ·) hy hz

theorem pure_sum_first {I : Type*} [Fintype I]
    (a : EuclideanSpace ℂ (Material Mat)) (u : I → H P) (v w : H P) :
    C2CompletedHilbertTensor.pure a (∑ i, u i) v w =
      ∑ i, C2CompletedHilbertTensor.pure a (u i) v w := by
  simp (config := {congrConsts := false}) [C2CompletedHilbertTensor.pure, TensorProduct.tmul_sum,
    TensorProduct.sum_tmul, map_sum]

theorem pure_sum_middle {I : Type*} [Fintype I]
    (a : EuclideanSpace ℂ (Material Mat)) (u : H P) (v : I → H P) (w : H P) :
    C2CompletedHilbertTensor.pure a u (∑ i, v i) w =
      ∑ i, C2CompletedHilbertTensor.pure a u (v i) w := by
  simp (config := {congrConsts := false}) [C2CompletedHilbertTensor.pure, TensorProduct.tmul_sum,
    TensorProduct.sum_tmul, map_sum]

theorem pure_sum_last {I : Type*} [Fintype I]
    (a : EuclideanSpace ℂ (Material Mat)) (u v : H P) (w : I → H P) :
    C2CompletedHilbertTensor.pure a u v (∑ i, w i) =
      ∑ i, C2CompletedHilbertTensor.pure a u v (w i) := by
  simp (config := {congrConsts := false}) [C2CompletedHilbertTensor.pure, TensorProduct.tmul_sum, map_sum]

/-! An arbitrary native orthogonal projector can be placed in any spatial
factor by averaging the identity with its completed reflection. No norm
estimate for a nonexistent general bounded tensor-map API is assumed. -/
def factorReflection (k : Fin 3) (T : H P →L[ℂ] H P)
    (hsa : T.adjoint = T) (hid : T.comp T = T) : Field P Mat →ₗᵢ[ℂ] Field P Mat :=
  if k = 0 then C2CompletedHilbertTensor.completedMap (.id)
    (reflectionIsometry T hsa hid) (.id) (.id)
  else if k = 1 then C2CompletedHilbertTensor.completedMap (.id)
    (.id) (reflectionIsometry T hsa hid) (.id)
  else C2CompletedHilbertTensor.completedMap (.id)
    (.id) (.id) (reflectionIsometry T hsa hid)

def factorCut (k : Fin 3) (T : H P →L[ℂ] H P)
    (hsa : T.adjoint = T) (hid : T.comp T = T) : Operator P Mat :=
  (1 / 2 : ℂ) • (1 - (factorReflection P Mat k T hsa hid).toContinuousLinearMap)

theorem factorCut_pure (k : Fin 3) (T : H P →L[ℂ] H P)
    (hsa : T.adjoint = T) (hid : T.comp T = T)
    (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    factorCut P Mat k T hsa hid (C2CompletedHilbertTensor.pure a u v w) =
      if k = 0 then C2CompletedHilbertTensor.pure a (T u) v w
      else if k = 1 then C2CompletedHilbertTensor.pure a u (T v) w
      else C2CompletedHilbertTensor.pure a u v (T w) := by
  fin_cases k
  · change (1 / 2 : ℂ) • (C2CompletedHilbertTensor.pure a u v w -
      C2CompletedHilbertTensor.completedMap
      (LinearIsometry.id : EuclideanSpace ℂ (Material Mat) →ₗᵢ[ℂ] EuclideanSpace ℂ (Material Mat)) (reflectionIsometry T hsa hid) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (C2CompletedHilbertTensor.pure a u v w)) = _
    rw [C2CompletedHilbertTensor.completedMap_pure]
    change (1 / 2 : ℂ) • (C2CompletedHilbertTensor.pure a u v w -
      C2CompletedHilbertTensor.pure a (u - (2 : ℂ) • T u) v w) =
      C2CompletedHilbertTensor.pure a (T u) v w
    simp only [C2CompletedHilbertTensor.pure, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      map_sub, map_smul]
    module
  · change (1 / 2 : ℂ) • (C2CompletedHilbertTensor.pure a u v w -
      C2CompletedHilbertTensor.completedMap
      (LinearIsometry.id : EuclideanSpace ℂ (Material Mat) →ₗᵢ[ℂ] EuclideanSpace ℂ (Material Mat)) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (reflectionIsometry T hsa hid) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (C2CompletedHilbertTensor.pure a u v w)) = _
    rw [C2CompletedHilbertTensor.completedMap_pure]
    change (1 / 2 : ℂ) • (C2CompletedHilbertTensor.pure a u v w -
      C2CompletedHilbertTensor.pure a u (v - (2 : ℂ) • T v) w) =
      C2CompletedHilbertTensor.pure a u (T v) w
    simp only [C2CompletedHilbertTensor.pure, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      map_sub, map_smul]
    module
  · change (1 / 2 : ℂ) • (C2CompletedHilbertTensor.pure a u v w -
      C2CompletedHilbertTensor.completedMap
      (LinearIsometry.id : EuclideanSpace ℂ (Material Mat) →ₗᵢ[ℂ] EuclideanSpace ℂ (Material Mat)) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (reflectionIsometry T hsa hid) (C2CompletedHilbertTensor.pure a u v w)) = _
    rw [C2CompletedHilbertTensor.completedMap_pure]
    change (1 / 2 : ℂ) • (C2CompletedHilbertTensor.pure a u v w -
      C2CompletedHilbertTensor.pure a u v (w - (2 : ℂ) • T w)) =
      C2CompletedHilbertTensor.pure a u v (T w)
    simp only [C2CompletedHilbertTensor.pure, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      map_sub, map_smul]
    module

theorem factorReflection_square (k : Fin 3) (T : H P →L[ℂ] H P)
    (hsa : T.adjoint = T) (hid : T.comp T = T) :
    (factorReflection P Mat k T hsa hid).toContinuousLinearMap.comp
      (factorReflection P Mat k T hsa hid).toContinuousLinearMap = 1 := by
  apply pure_ext P Mat
  intro a u v w
  have hr (x : H P) : reflection T (reflection T x) = x :=
    congrArg (fun S : H P →L[ℂ] H P => S x) (reflection_square T hid)
  fin_cases k
  · change C2CompletedHilbertTensor.completedMap
      (LinearIsometry.id : EuclideanSpace ℂ (Material Mat) →ₗᵢ[ℂ] EuclideanSpace ℂ (Material Mat)) (reflectionIsometry T hsa hid) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (C2CompletedHilbertTensor.completedMap
      (LinearIsometry.id : EuclideanSpace ℂ (Material Mat) →ₗᵢ[ℂ] EuclideanSpace ℂ (Material Mat)) (reflectionIsometry T hsa hid) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (C2CompletedHilbertTensor.pure a u v w)) = _
    rw [C2CompletedHilbertTensor.completedMap_pure, C2CompletedHilbertTensor.completedMap_pure]
    change C2CompletedHilbertTensor.pure a (reflection T (reflection T u)) v w = _
    rw [hr]
    rfl
  · change C2CompletedHilbertTensor.completedMap
      (LinearIsometry.id : EuclideanSpace ℂ (Material Mat) →ₗᵢ[ℂ] EuclideanSpace ℂ (Material Mat)) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (reflectionIsometry T hsa hid) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (C2CompletedHilbertTensor.completedMap
      (LinearIsometry.id : EuclideanSpace ℂ (Material Mat) →ₗᵢ[ℂ] EuclideanSpace ℂ (Material Mat)) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (reflectionIsometry T hsa hid) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (C2CompletedHilbertTensor.pure a u v w)) = _
    rw [C2CompletedHilbertTensor.completedMap_pure, C2CompletedHilbertTensor.completedMap_pure]
    change C2CompletedHilbertTensor.pure a u (reflection T (reflection T v)) w = _
    rw [hr]
    rfl
  · change C2CompletedHilbertTensor.completedMap
      (LinearIsometry.id : EuclideanSpace ℂ (Material Mat) →ₗᵢ[ℂ] EuclideanSpace ℂ (Material Mat)) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (reflectionIsometry T hsa hid) (C2CompletedHilbertTensor.completedMap
      (LinearIsometry.id : EuclideanSpace ℂ (Material Mat) →ₗᵢ[ℂ] EuclideanSpace ℂ (Material Mat)) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (LinearIsometry.id : H P →ₗᵢ[ℂ] H P) (reflectionIsometry T hsa hid) (C2CompletedHilbertTensor.pure a u v w)) = _
    rw [C2CompletedHilbertTensor.completedMap_pure, C2CompletedHilbertTensor.completedMap_pure]
    change C2CompletedHilbertTensor.pure a u v (reflection T (reflection T w)) = _
    rw [hr]
    rfl

theorem factorReflection_adjoint (k : Fin 3) (T : H P →L[ℂ] H P)
    (hsa : T.adjoint = T) (hid : T.comp T = T) :
    (factorReflection P Mat k T hsa hid).toContinuousLinearMap.adjoint =
      (factorReflection P Mat k T hsa hid).toContinuousLinearMap := by
  let R := (factorReflection P Mat k T hsa hid).toContinuousLinearMap
  have hi : R.adjoint.comp R = 1 :=
    R.norm_map_iff_adjoint_comp_self.mp (factorReflection P Mat k T hsa hid).norm_map
  have hs : R.comp R = 1 := factorReflection_square P Mat k T hsa hid
  calc
    R.adjoint = R.adjoint.comp (R.comp R) := by rw [hs]; simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    _ = (R.adjoint.comp R).comp R := by rw [ContinuousLinearMap.comp_assoc]
    _ = R := by rw [hi]; simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

theorem factorCut_adjoint (k : Fin 3) (T : H P →L[ℂ] H P)
    (hsa : T.adjoint = T) (hid : T.comp T = T) :
    (factorCut P Mat k T hsa hid).adjoint = factorCut P Mat k T hsa hid := by
  simp only [factorCut, map_smulₛₗ, map_sub, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id, factorReflection_adjoint]
  simp only [map_inv₀, map_ofNat, one_div]

theorem factorCut_square (k : Fin 3) (T : H P →L[ℂ] H P)
    (hsa : T.adjoint = T) (hid : T.comp T = T) :
    (factorCut P Mat k T hsa hid).comp (factorCut P Mat k T hsa hid) =
      factorCut P Mat k T hsa hid := by
  apply pure_ext P Mat
  intro a u v w
  have ht (x : H P) : T (T x) = T x :=
    congrArg (fun S : H P →L[ℂ] H P => S x) hid
  fin_cases k <;> simp (config := {congrConsts := false}) [factorCut_pure, ht]

/-! Actual native multipliers and their commutative intersection calculus. -/
def spatialCut (n : ℕ) (k : Fin 3) (i : Sample P n) : Operator P Mat :=
  factorCut P Mat k
    (nativeCut P (nativeCell P n i) (nativeCell_measurable P n i))
    (nativeCut_adjoint P _ _) (nativeCut_self P _ _)

theorem nativeCut_comp (s t : Set (Attached P))
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (nativeCut P s hs).comp (nativeCut P t ht) = nativeCut P (s ∩ t) (hs.inter ht) := by
  ext u
  change bulkEmbedding P (bulkCut P s hs (bulkCut P t ht (WithLp.ofLp u).1)) = _
  rw [bulkCut_inter]
  rfl

theorem nativeCell_orthogonal (n : ℕ) (i j : Sample P n) (hij : i ≠ j) :
    (nativeCut P (nativeCell P n i) (nativeCell_measurable P n i)).comp
      (nativeCut P (nativeCell P n j) (nativeCell_measurable P n j)) = 0 := by
  rw [nativeCut_comp]
  apply ContinuousLinearMap.ext
  intro u
  change bulkEmbedding P (bulkCut P (nativeCell P n i ∩ nativeCell P n j)
    ((nativeCell_measurable P n i).inter (nativeCell_measurable P n j)) (WithLp.ofLp u).1) = 0
  have h0 : bulkCut P (nativeCell P n i ∩ nativeCell P n j)
      ((nativeCell_measurable P n i).inter (nativeCell_measurable P n j)) (WithLp.ofLp u).1 = 0 := by
    apply Lp.ext
    filter_upwards [bulkCut_ae P (nativeCell P n i ∩ nativeCell P n j)
      ((nativeCell_measurable P n i).inter (nativeCell_measurable P n j)) (WithLp.ofLp u).1,
      Lp.coeFn_zero ℂ 2 (nativeVolume P)] with x hx hz
    have hn : x ∉ nativeCell P n i ∩ nativeCell P n j := by
      rw [Set.disjoint_iff_inter_eq_empty.mp (nativeCell_disjoint P n hij)]
      exact Set.notMem_empty x
    rw [hx, Set.indicator_of_notMem hn]
    exact hz.symm
  rw [h0, map_zero]

theorem spatialCut_pure (n : ℕ) (k : Fin 3) (i : Sample P n)
    (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    spatialCut P Mat n k i (C2CompletedHilbertTensor.pure a u v w) =
      if k = 0 then C2CompletedHilbertTensor.pure a
        (nativeOutcome P n (some i) u) v w
      else if k = 1 then C2CompletedHilbertTensor.pure a u
        (nativeOutcome P n (some i) v) w
      else C2CompletedHilbertTensor.pure a u v (nativeOutcome P n (some i) w) :=
  factorCut_pure P Mat k _ _ _ a u v w

theorem spatialCut_adjoint (n : ℕ) (k : Fin 3) (i : Sample P n) :
    (spatialCut P Mat n k i).adjoint = spatialCut P Mat n k i :=
  factorCut_adjoint P Mat k _ _ _

theorem spatialCut_square (n : ℕ) (k : Fin 3) (i : Sample P n) :
    (spatialCut P Mat n k i).comp (spatialCut P Mat n k i) = spatialCut P Mat n k i :=
  factorCut_square P Mat k _ _ _

theorem spatialCut_commute (n : ℕ) (k l : Fin 3) (i j : Sample P n) (hkl : k ≠ l) :
    (spatialCut P Mat n k i).comp (spatialCut P Mat n l j) =
      (spatialCut P Mat n l j).comp (spatialCut P Mat n k i) := by
  apply pure_ext P Mat
  intro a u v w
  fin_cases k <;> fin_cases l <;> simp_all (config := {congrConsts := false}) [spatialCut_pure]

theorem spatialCut_orthogonal (n : ℕ) (k : Fin 3) (i j : Sample P n) (hij : i ≠ j) :
    (spatialCut P Mat n k i).comp (spatialCut P Mat n k j) = 0 := by
  apply pure_ext P Mat
  intro a u v w
  have hz (x : H P) : nativeOutcome P n (some i) (nativeOutcome P n (some j) x) = 0 :=
    congrArg (fun S : H P →L[ℂ] H P => S x) (nativeCell_orthogonal P n i j hij)
  fin_cases k <;>
    simp (config := {congrConsts := false}) [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply, spatialCut_pure, hz] <;>
    simp only [C2CompletedHilbertTensor.pure, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero]

def tripleCut (n : ℕ) (r : Position P n) : Operator P Mat :=
  (spatialCut P Mat n 0 r.1).comp
    ((spatialCut P Mat n 1 r.2.1).comp (spatialCut P Mat n 2 r.2.2))

theorem tripleCut_pure (n : ℕ) (r : Position P n)
    (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    tripleCut P Mat n r (C2CompletedHilbertTensor.pure a u v w) =
      C2CompletedHilbertTensor.pure a (nativeOutcome P n (some r.1) u)
        (nativeOutcome P n (some r.2.1) v) (nativeOutcome P n (some r.2.2) w) := by
  simp (config := {congrConsts := false}) [tripleCut, spatialCut_pure]

theorem tripleCut_adjoint (n : ℕ) (r : Position P n) :
    (tripleCut P Mat n r).adjoint = tripleCut P Mat n r := by
  simp (config := {congrConsts := false}) only [tripleCut, ContinuousLinearMap.adjoint_comp, spatialCut_adjoint]
  apply pure_ext P Mat
  intro a u v w
  simp (config := {congrConsts := false}) [spatialCut_pure]

theorem tripleCut_product (n : ℕ) (r s : Position P n) :
    (tripleCut P Mat n r).comp (tripleCut P Mat n s) =
      if r = s then tripleCut P Mat n r else 0 := by
  apply pure_ext P Mat
  intro a u v w
  have hm (i j : Sample P n) (x : H P) :
      nativeOutcome P n (some i) (nativeOutcome P n (some j) x) =
        if i = j then nativeOutcome P n (some i) x else 0 := by
    by_cases hij : i = j
    · subst j
      simpa (config := {congrConsts := false}) [nativeOutcome] using congrArg (fun S : H P →L[ℂ] H P => S x)
        (nativeCut_self P (nativeCell P n i) (nativeCell_measurable P n i))
    · simpa (config := {congrConsts := false}) [hij] using congrArg (fun S : H P →L[ℂ] H P => S x)
        (nativeCell_orthogonal P n i j hij)
  rcases r with ⟨i,j,k⟩
  rcases s with ⟨i',j',k'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hk : k = k' <;>
    simp (config := {congrConsts := false}) [ContinuousLinearMap.comp_apply,
      tripleCut_pure, hm, hi, hj, hk] <;>
    simp only [C2CompletedHilbertTensor.pure, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero]

def inStage (n : ℕ) : Operator P Mat := ∑ r : Position P n, tripleCut P Mat n r
def nativeTripleReject (n : ℕ) : Operator P Mat := 1 - inStage P Mat n
def nativeK (n : ℕ) (o : Outcome P n) : Operator P Mat :=
  o.elim (nativeTripleReject P Mat n) (tripleCut P Mat n)

theorem inStage_adjoint (n : ℕ) : (inStage P Mat n).adjoint = inStage P Mat n := by
  simp (config := {congrConsts := false}) [inStage, map_sum, tripleCut_adjoint]

theorem inStage_triple (n : ℕ) (r : Position P n) :
    (inStage P Mat n).comp (tripleCut P Mat n r) = tripleCut P Mat n r := by
  simp (config := {congrConsts := false}) [inStage, ContinuousLinearMap.finset_sum_comp, tripleCut_product]

theorem triple_inStage (n : ℕ) (r : Position P n) :
    (tripleCut P Mat n r).comp (inStage P Mat n) = tripleCut P Mat n r := by
  simp (config := {congrConsts := false}) [inStage, ContinuousLinearMap.comp_finset_sum, tripleCut_product]

theorem inStage_square (n : ℕ) : (inStage P Mat n).comp (inStage P Mat n) = inStage P Mat n := by
  simp (config := {congrConsts := false}) only [inStage, ContinuousLinearMap.comp_finset_sum]
  exact Finset.sum_congr rfl (fun r _ => inStage_triple P Mat n r)

theorem nativeK_adjoint (n : ℕ) (o : Outcome P n) :
    (nativeK P Mat n o).adjoint = nativeK P Mat n o := by
  cases o with
  | none => simp (config := {congrConsts := false}) [nativeK, nativeTripleReject, ContinuousLinearMap.one_def, map_sub, inStage_adjoint]
  | some r => exact tripleCut_adjoint P Mat n r

theorem nativeK_product (n : ℕ) (o p : Outcome P n) :
    (nativeK P Mat n o).comp (nativeK P Mat n p) =
      if o = p then nativeK P Mat n o else 0 := by
  cases o <;> cases p <;>
    simp (config := {congrConsts := false}) only [nativeK, Option.elim_none, Option.elim_some]
  · simp (config := {congrConsts := false}) only [nativeTripleReject, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, inStage_square]
    simp (config := {congrConsts := false}) <;> abel
  · simp (config := {congrConsts := false}) [nativeTripleReject, ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, inStage_triple]
  · simp (config := {congrConsts := false}) [nativeTripleReject, ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, triple_inStage]
  · simpa (config := {congrConsts := false}) using tripleCut_product P Mat n _ _

theorem nativeK_sum (n : ℕ) : (∑ o : Outcome P n, nativeK P Mat n o) = 1 := by
  rw [Fintype.sum_option]
  change (1 - inStage P Mat n) + inStage P Mat n = 1
  abel

/-- Full-K orthogonal outcome completeness, including genuine native reject. -/
theorem nativeK_complete (n : ℕ) :
    (∑ o : Outcome P n, (nativeK P Mat n o).adjoint.comp (nativeK P Mat n o)) = 1 := by
  simp (config := {congrConsts := false}) only [nativeK_adjoint, nativeK_product, if_pos rfl]
  exact nativeK_sum P Mat n

theorem nativeK_positive (n : ℕ) (o : Outcome P n) : (nativeK P Mat n o).IsPositive := by
  have hp := (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := Field P Mat)).conj_adjoint
    (nativeK P Mat n o)
  simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp, nativeK_adjoint] at hp
  simpa only [nativeK_product, if_pos rfl] using hp

theorem zero_weight_outcome_zero (n : ℕ) (r : Position P n)
    (hz : weight P n r.1 = 0 ∨ weight P n r.2.1 = 0 ∨ weight P n r.2.2 = 0) :
    nativeK P Mat n (some r) = 0 := by
  apply pure_ext P Mat
  intro a u v w
  change tripleCut P Mat n r (C2CompletedHilbertTensor.pure a u v w) = 0
  rw [tripleCut_pure]
  rcases hz with h | h | h
  · have hc : nativeOutcome P n (some r.1) = 0 :=
      nativeCellCut_zero_weight P n r.1 h
    rw [hc]
    simp only [ContinuousLinearMap.zero_apply, C2CompletedHilbertTensor.pure,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
  · have hc : nativeOutcome P n (some r.2.1) = 0 :=
      nativeCellCut_zero_weight P n r.2.1 h
    rw [hc]
    simp only [ContinuousLinearMap.zero_apply, C2CompletedHilbertTensor.pure,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]
  · have hc : nativeOutcome P n (some r.2.2) = 0 :=
      nativeCellCut_zero_weight P n r.2.2 h
    rw [hc]
    simp only [ContinuousLinearMap.zero_apply, C2CompletedHilbertTensor.pure,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero]

/-! The reject has its native spatial meaning on arbitrary pure tensors,
including arbitrary within-cell fluctuations and every auxiliary axis. -/
theorem inStage_pure (n : ℕ) (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    inStage P Mat n (C2CompletedHilbertTensor.pure a u v w) =
      C2CompletedHilbertTensor.pure a
        (nativeCut P (targetStage P n) (targetStage_measurable P n) u)
        (nativeCut P (targetStage P n) (targetStage_measurable P n) v)
        (nativeCut P (targetStage P n) (targetStage_measurable P n) w) := by
  have hsum (x : H P) :
      nativeCut P (targetStage P n) (targetStage_measurable P n) x =
        ∑ i : Sample P n, nativeOutcome P n (some i) x := by
    have hs := congrArg (fun S : H P →L[ℂ] H P => S x) (nativeCellCut_sum P n)
    dsimp only at hs
    rw [ContinuousLinearMap.sum_apply] at hs
    exact hs.symm
  rw [hsum u, hsum v, hsum w]
  simp only [inStage, ContinuousLinearMap.sum_apply, tripleCut_pure,
    Fintype.sum_prod_type]
  simp only [pure_sum_first, pure_sum_middle, pure_sum_last]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]

theorem nativeReject_pure (n : ℕ) (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    nativeK P Mat n none (C2CompletedHilbertTensor.pure a u v w) =
      C2CompletedHilbertTensor.pure a u v w - C2CompletedHilbertTensor.pure a
        (nativeCut P (targetStage P n) (targetStage_measurable P n) u)
        (nativeCut P (targetStage P n) (targetStage_measurable P n) v)
        (nativeCut P (targetStage P n) (targetStage_measurable P n) w) := by
  change C2CompletedHilbertTensor.pure a u v w -
    inStage P Mat n (C2CompletedHilbertTensor.pure a u v w) = _
  rw [inStage_pure]

theorem nativeReject_aux_left (n : ℕ) (a : EuclideanSpace ℂ (Material Mat))
    (b : Aux P) (v w : H P) :
    nativeK P Mat n none (C2CompletedHilbertTensor.pure a (WithLp.toLp 2 (0,b)) v w) =
      C2CompletedHilbertTensor.pure a (WithLp.toLp 2 (0,b)) v w := by
  have hz (x y : H P) : C2CompletedHilbertTensor.pure a (0 : H P) x y = 0 := by
    simp only [C2CompletedHilbertTensor.pure, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero]
  rw [nativeReject_pure, nativeCut_auxiliary, hz, sub_zero]

theorem nativeReject_aux_middle (n : ℕ) (a : EuclideanSpace ℂ (Material Mat))
    (b : Aux P) (u w : H P) :
    nativeK P Mat n none (C2CompletedHilbertTensor.pure a u (WithLp.toLp 2 (0,b)) w) =
      C2CompletedHilbertTensor.pure a u (WithLp.toLp 2 (0,b)) w := by
  have hz (x y : H P) : C2CompletedHilbertTensor.pure a x (0 : H P) y = 0 := by
    simp only [C2CompletedHilbertTensor.pure, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero]
  rw [nativeReject_pure, nativeCut_auxiliary, hz, sub_zero]

theorem nativeReject_aux_right (n : ℕ) (a : EuclideanSpace ℂ (Material Mat))
    (b : Aux P) (u v : H P) :
    nativeK P Mat n none (C2CompletedHilbertTensor.pure a u v (WithLp.toLp 2 (0,b))) =
      C2CompletedHilbertTensor.pure a u v (WithLp.toLp 2 (0,b)) := by
  have hz (x y : H P) : C2CompletedHilbertTensor.pure a x y (0 : H P) = 0 := by
    simp only [C2CompletedHilbertTensor.pure, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, map_zero]
  rw [nativeReject_pure, nativeCut_auxiliary, hz, sub_zero]

def update (n : ℕ) (o : Outcome P n) (X : Operator P Mat) : Operator P Mat :=
  (nativeK P Mat n o).comp (X.comp (nativeK P Mat n o).adjoint)

theorem update_positive (n : ℕ) (o : Outcome P n) (X : Operator P Mat) (hX : X.IsPositive) :
    (update P Mat n o X).IsPositive := hX.conj_adjoint (nativeK P Mat n o)

/-! Finite-ancillary complete positivity at the exact completed-K scope.
Anc⊗K is represented by its canonical Hilbert finite direct sum, with actual
PiLp inner product, arbitrary bounded input operators, and literal component
action I_Anc⊗Q. No finite source or Config restriction occurs here. -/
section Ancilla
variable {Anc : Type*} [Fintype Anc]
abbrev Amplified := PiLp 2 (fun _ : Anc => Field P Mat)

def amplify (Q : Operator P Mat) : Amplified P Mat (Anc := Anc) →L[ℂ] Amplified P Mat (Anc := Anc) :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Anc => Field P Mat)
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi (fun i : Anc => Q.comp (ContinuousLinearMap.proj i))).comp
      e.toContinuousLinearMap)

@[simp] theorem amplify_apply (Q : Operator P Mat) (v : Amplified P Mat (Anc := Anc)) (i : Anc) :
    amplify P Mat Q v i = Q (v i) := rfl

theorem amplify_adjoint (Q : Operator P Mat) :
    (amplify P Mat (Anc := Anc) Q).adjoint = amplify P Mat Q.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  simp (config := {congrConsts := false}) only [PiLp.inner_apply, amplify_apply]
  exact Finset.sum_congr rfl (fun i _ => ContinuousLinearMap.adjoint_inner_left Q (y i) (x i))

def amplifiedUpdate (n : ℕ) (o : Outcome P n)
    (X : Amplified P Mat (Anc := Anc) →L[ℂ] Amplified P Mat (Anc := Anc)) :=
  (amplify P Mat (nativeK P Mat n o)).comp
    (X.comp (amplify P Mat (nativeK P Mat n o)).adjoint)

theorem completely_positive (n : ℕ) (o : Outcome P n)
    (X : Amplified P Mat (Anc := Anc) →L[ℂ] Amplified P Mat (Anc := Anc))
    (hX : X.IsPositive) : (amplifiedUpdate P Mat n o X).IsPositive :=
  hX.conj_adjoint (amplify P Mat (nativeK P Mat n o))

theorem amplifiedUpdate_apply (n : ℕ) (o : Outcome P n)
    (X : Amplified P Mat (Anc := Anc) →L[ℂ] Amplified P Mat (Anc := Anc))
    (v : Amplified P Mat (Anc := Anc)) (i : Anc) :
    amplifiedUpdate P Mat n o X v i = nativeK P Mat n o
      (X (WithLp.toLp 2 (fun j : Anc => (nativeK P Mat n o).adjoint (v j))) i) := by
  simp (config := {congrConsts := false}) only [amplifiedUpdate, ContinuousLinearMap.comp_apply, amplify_adjoint, amplify_apply]
  rfl

theorem amplified_complete (n : ℕ) :
    (∑ o : Outcome P n, (amplify P Mat (Anc := Anc) (nativeK P Mat n o)).adjoint.comp
      (amplify P Mat (nativeK P Mat n o))) = 1 := by
  ext v i
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Anc => Field P Mat) i)
    ((∑ o : Outcome P n, (amplify P Mat (nativeK P Mat n o)).adjoint.comp
      (amplify P Mat (nativeK P Mat n o))) v) = v i
  rw [ContinuousLinearMap.sum_apply, map_sum]
  simp (config := {congrConsts := false}) only [PiLp.proj_apply, amplify_adjoint,
    ContinuousLinearMap.comp_apply, amplify_apply, nativeK_adjoint]
  have h := congrArg (fun Q : Operator P Mat => Q (v i)) (nativeK_complete P Mat n)
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    nativeK_adjoint, ContinuousLinearMap.one_apply] using h

end Ancilla

/-! Same original source classifier, preserving every zero-weight label.
Equality below is encoded-subspace equality; nativeK itself acts on all K. -/
def sourceK (n : ℕ) (o : Outcome P n) :=
  C2D3FiniteNativeProtocol.projector (bulkSourceLabel P Mat n) o

theorem nativeK_column (n : ℕ) (o : Outcome P n) (r : Source P Mat n) :
    nativeK P Mat n o (fieldColumn P Mat n r) =
      if bulkSourceLabel P Mat n r = o then fieldColumn P Mat n r else 0 := by
  have mask {A B C D : Type}
      [NormedAddCommGroup A] [InnerProductSpace ℂ A]
      [NormedAddCommGroup B] [InnerProductSpace ℂ B]
      [NormedAddCommGroup C] [InnerProductSpace ℂ C]
      [NormedAddCommGroup D] [InnerProductSpace ℂ D]
      (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
      (a : A) (u : B) (v : C) (w : D) :
      C2CompletedHilbertTensor.pure a (if p then u else 0)
        (if q then v else 0) (if r then w else 0) =
      if p ∧ q ∧ r then C2CompletedHilbertTensor.pure a u v w else 0 := by
    by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
      simp only [hp, hq, hr, if_true, if_false, and_self, and_false, false_and] <;>
      simp only [C2CompletedHilbertTensor.pure, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, map_zero]
  have hs (s : Position P n) : tripleCut P Mat n s (fieldColumn P Mat n r) =
      if bulkSourceLabel P Mat n r = some s then fieldColumn P Mat n r else 0 := by
    have hc : ((s.1 = r.2.1 ∧ 0 < (weight P n r.2.1).toReal) ∧
        (s.2.1 = r.2.2.1 ∧ 0 < (weight P n r.2.2.1).toReal) ∧
        (s.2.2 = r.2.2.2 ∧ 0 < (weight P n r.2.2.2).toReal)) ↔
        bulkSourceLabel P Mat n r = some s := by
      by_cases hp : 0 < (weight P n r.2.1).toReal ∧
          0 < (weight P n r.2.2.1).toReal ∧ 0 < (weight P n r.2.2.2).toReal
      · simp (config := {congrConsts := false}) [bulkSourceLabel, hp,
          hp.1, hp.2.1, hp.2.2, Prod.ext_iff, eq_comm]
      · simp only [bulkSourceLabel, if_neg hp, reduceCtorEq, iff_false]
        rintro ⟨⟨_,hi⟩,⟨_,hj⟩,⟨_,hk⟩⟩
        exact hp ⟨hi,hj,hk⟩
    rw [fieldColumn_actual, tripleCut_pure]
    change C2CompletedHilbertTensor.pure (EuclideanSpace.single r.1 1)
      (nativeCut P (nativeCell P n s.1) (nativeCell_measurable P n s.1) (basis P n r.2.1))
      (nativeCut P (nativeCell P n s.2.1) (nativeCell_measurable P n s.2.1) (basis P n r.2.2.1))
      (nativeCut P (nativeCell P n s.2.2) (nativeCell_measurable P n s.2.2) (basis P n r.2.2.2)) = _
    rw [nativeCellCut_basis, nativeCellCut_basis, nativeCellCut_basis, mask]
    simp only [hc]
  cases o with
  | some s => exact hs s
  | none =>
    simp only [nativeK, Option.elim_none, nativeTripleReject,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      inStage, ContinuousLinearMap.sum_apply, hs]
    cases h : bulkSourceLabel P Mat n r <;> simp (config := {congrConsts := false}) [h]

theorem letter_intertwines (n : ℕ) (o : Outcome P n) :
    (nativeK P Mat n o).comp (fieldIsometry P Mat n).toContinuousLinearMap =
      (fieldIsometry P Mat n).toContinuousLinearMap.comp
        (FiniteOperator.matrixOperator (sourceK P Mat n o)) := by
  apply ContinuousLinearMap.ext
  intro v
  change nativeK P Mat n o (∑ r : Source P Mat n, v r • fieldColumn P Mat n r) = _
  rw [map_sum]
  simp_rw (config := {congrConsts := false}) [map_smul, nativeK_column]
  change _ = ∑ r : Source P Mat n,
    (FiniteOperator.matrixOperator (sourceK P Mat n o) v) r • fieldColumn P Mat n r
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : bulkSourceLabel P Mat n r = o <;>
    simp (config := {congrConsts := false}) [FiniteOperator.matrixOperator, sourceK, C2D3FiniteNativeProtocol.projector,
      Matrix.toEuclideanLin_apply, Matrix.mulVec_diagonal, h]

theorem zero_weight_column_reject (n : ℕ) (r : Source P Mat n)
    (hz : weight P n r.2.1 = 0 ∨ weight P n r.2.2.1 = 0 ∨ weight P n r.2.2.2 = 0) :
    nativeK P Mat n none (fieldColumn P Mat n r) = fieldColumn P Mat n r := by
  rw [nativeK_column, bulkSourceLabel_zero_reject P Mat n r hz, if_pos rfl]

theorem native_update_return (n : ℕ) (o : Outcome P n)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    update P Mat n o (FiniteOperator.lift (fieldIsometry P Mat n) X) =
      FiniteOperator.lift (fieldIsometry P Mat n)
        (C2D3FiniteNativeProtocol.update (bulkSourceLabel P Mat n) o X) := by
  have transport {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] (J : E →L[ℂ] F) (Q : F →L[ℂ] F)
      (M X : E →L[ℂ] E) (h : Q.comp J = J.comp M) :
      Q.comp (((J.comp X).comp J.adjoint).comp Q.adjoint) =
        (J.comp ((M.comp X).comp M.adjoint)).comp J.adjoint := by
    have ha := congrArg ContinuousLinearMap.adjoint h
    simp only [ContinuousLinearMap.adjoint_comp] at ha
    calc
      _ = ((Q.comp J).comp X).comp (J.adjoint.comp Q.adjoint) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = ((J.comp M).comp X).comp (M.adjoint.comp J.adjoint) := by rw [h, ha]
      _ = _ := by simp only [ContinuousLinearMap.comp_assoc]
  have finite_transport {I : Type} [Fintype I] [DecidableEq I]
      {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (Q : F →L[ℂ] F) (M X : CMatrix I I)
      (h : Q.comp J.toContinuousLinearMap =
        J.toContinuousLinearMap.comp (FiniteOperator.matrixOperator M)) :
      Q.comp ((FiniteOperator.lift J X).comp Q.adjoint) =
        FiniteOperator.lift J (M * X * M.conjTranspose) := by
    unfold FiniteOperator.lift
    rw [FiniteOperator.matrixOperator_mul, FiniteOperator.matrixOperator_mul,
      ← FiniteOperator.matrixOperator_adjoint]
    exact transport J.toContinuousLinearMap Q (FiniteOperator.matrixOperator M)
      (FiniteOperator.matrixOperator X) h
  exact finite_transport (fieldIsometry P Mat n) (nativeK P Mat n o)
    (sourceK P Mat n o) X (letter_intertwines P Mat n o)

/-- The comparator remains the original full Config native classifier with
its entire off-placement reject. This is not a definition of nativeK. -/
theorem config_update_return (n : ℕ) (o : Outcome P n)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    C2D3FiniteNativeProtocol.update (bulkConfigLabel P Mat n) o
      ((C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) * X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)))) =
      (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) *
        C2D3FiniteNativeProtocol.update (bulkSourceLabel P Mat n) o X *
          (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) := by
  have hi := bulk_finite_intertwines P Mat n o
  have ha := congrArg Matrix.conjTranspose hi
  simp (config := {congrConsts := false}) only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at ha
  unfold C2D3FiniteNativeProtocol.update
  calc
    _ = (C2D3FiniteNativeProtocol.projector (bulkConfigLabel P Mat n) o *
        (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) * X *
        ((Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) *
          (C2D3FiniteNativeProtocol.projector (bulkConfigLabel P Mat n) o).conjTranspose) := by
      simp (config := {congrConsts := false}) only [Matrix.mul_assoc]
    _ = _ := by rw [hi, ha]; simp (config := {congrConsts := false}) only [Matrix.mul_assoc]

/-- All PSD trace-one matrices, including arbitrary full-label coherences;
there is no positive-label or pure-state restriction. -/
theorem mixed_density_return (n : ℕ) (o : Outcome P n) (ρ : Density (Source P Mat n)) :
    update P Mat n o (fieldDensity P Mat n ρ) =
      FiniteOperator.lift (fieldIsometry P Mat n)
        (C2D3FiniteNativeProtocol.update (bulkSourceLabel P Mat n) o ρ.matrix) :=
  native_update_return P Mat n o ρ.matrix

/-! Finite-rank Born pairing. This is a real bounded operator density on K;
the trace is evaluated using its explicitly specified finite support. No
general continuum density/trace-class theorem is asserted. -/
def supportedReadout (n : ℕ) (A R : Operator P Mat) : ℂ :=
  ∑ r : Source P Mat n, inner ℂ (fieldColumn P Mat n r) (A (R (fieldColumn P Mat n r)))

theorem supportedReadout_lift (n : ℕ) (A : Operator P Mat)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    supportedReadout P Mat n A (FiniteOperator.lift (fieldIsometry P Mat n) X) =
      FiniteOperator.readout (fieldIsometry P Mat n) A X := by
  have hc (r : Source P Mat n) :
      (fieldIsometry P Mat n) (EuclideanSpace.single r 1) = fieldColumn P Mat n r := by
    change (∑ t : Source P Mat n, (EuclideanSpace.single r (1 : ℂ)) t •
      fieldColumn P Mat n t) = _
    simp (config := {congrConsts := false}) [EuclideanSpace.single_apply]
  have he (r : Source P Mat n) :
      FiniteOperator.matrixOperator X (EuclideanSpace.single r 1) =
        ∑ s : Source P Mat n, X s r • EuclideanSpace.single s 1 := by
    ext s
    simp (config := {congrConsts := false}) [FiniteOperator.matrixOperator, Matrix.toEuclideanLin_apply,
      Matrix.mulVec, EuclideanSpace.single_apply, Pi.single_apply]
  simp (config := {congrConsts := false}) only [supportedReadout, ← hc, FiniteOperator.lift_intertwines, he,
    map_sum, map_smul, inner_sum, inner_smul_right, FiniteOperator.readout]
  rw [Finset.sum_comm]

theorem one_step_readout_return (n : ℕ) (o : Outcome P n) (A : Operator P Mat)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    supportedReadout P Mat n A
      (update P Mat n o (FiniteOperator.lift (fieldIsometry P Mat n) X)) =
      FiniteOperator.readout (fieldIsometry P Mat n) A
        (C2D3FiniteNativeProtocol.update (bulkSourceLabel P Mat n) o X) := by
  rw [native_update_return, supportedReadout_lift]

theorem supported_probability_lift (n : ℕ)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    supportedReadout P Mat n 1 (FiniteOperator.lift (fieldIsometry P Mat n) X) = Matrix.trace X := by
  rw [supportedReadout_lift]
  simp (config := {congrConsts := false}) [FiniteOperator.readout, (fieldIsometry P Mat n).inner_map_map,
    EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply, Matrix.trace, Matrix.diag_apply]

theorem one_step_probability_return (n : ℕ) (o : Outcome P n)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    supportedReadout P Mat n 1
      (update P Mat n o (FiniteOperator.lift (fieldIsometry P Mat n) X)) =
        Matrix.trace (C2D3FiniteNativeProtocol.update (bulkSourceLabel P Mat n) o X) := by
  rw [native_update_return, supported_probability_lift]

theorem one_step_probability_nonnegative (n : ℕ) (o : Outcome P n)
    (ρ : Density (Source P Mat n)) :
    0 ≤ (supportedReadout P Mat n 1 (update P Mat n o (fieldDensity P Mat n ρ))).re := by
  rw [mixed_density_return, supported_probability_lift]
  exact C2D3FiniteNativeProtocol.update_probability_nonnegative _ o ρ

theorem one_step_probability_total (n : ℕ) (ρ : Density (Source P Mat n)) :
    (∑ o : Outcome P n,
      (supportedReadout P Mat n 1 (update P Mat n o (fieldDensity P Mat n ρ))).re) = 1 := by
  simp_rw (config := {congrConsts := false}) [mixed_density_return, supported_probability_lift]
  exact C2D3FiniteNativeProtocol.update_probability_total _ ρ

/-! Exact finite programs. The sole repeated instrument letter is the above
stage-n native triple readout; stop retains the density. Outcome alphabet is
Option (Sample × (Sample × Sample)), including every reject/zero history.
No fresh recursive equation definition is used: chronological words use
List.foldl; adaptive semantics use the existing ReadTree primitive recursor.
-/
def wordUpdate (n : ℕ) (w : List (Outcome P n)) (R : Operator P Mat) : Operator P Mat :=
  w.foldl (fun S o => update P Mat n o S) R

def sourceWordUpdate (n : ℕ) (w : List (Outcome P n))
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :=
  w.foldl (fun Y o => C2D3FiniteNativeProtocol.update (bulkSourceLabel P Mat n) o Y) X

theorem all_words_return (n : ℕ) (w : List (Outcome P n))
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    wordUpdate P Mat n w (FiniteOperator.lift (fieldIsometry P Mat n) X) =
      FiniteOperator.lift (fieldIsometry P Mat n) (sourceWordUpdate P Mat n w X) := by
  induction w generalizing X with
  | nil => rfl
  | cons o w ih =>
    simp (config := {congrConsts := false}) only [wordUpdate, sourceWordUpdate, List.foldl_cons, native_update_return] at ⊢ ih
    exact ih _

def leafUpdate (n : ℕ) (T : C2D3FiniteNativeProtocol.ReadTree (Outcome P n))
    (l : C2D3FiniteNativeProtocol.ReadLeaves T) (R : Operator P Mat) : Operator P Mat :=
  C2D3FiniteNativeProtocol.ReadTree.rec
    (motive := fun T => C2D3FiniteNativeProtocol.ReadLeaves T → Operator P Mat → Operator P Mat)
    (fun _ S => S) (fun _ ih leaf S => ih leaf.1 leaf.2 (update P Mat n leaf.1 S)) T l R

theorem all_adaptive_leaves_return (n : ℕ)
    (T : C2D3FiniteNativeProtocol.ReadTree (Outcome P n))
    (l : C2D3FiniteNativeProtocol.ReadLeaves T)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    leafUpdate P Mat n T l (FiniteOperator.lift (fieldIsometry P Mat n) X) =
      FiniteOperator.lift (fieldIsometry P Mat n)
        (C2D3FiniteNativeProtocol.leafUpdate (bulkSourceLabel P Mat n) T l X) := by
  induction T generalizing X with
  | stop => rfl
  | step next ih =>
    rcases l with ⟨o,l⟩
    change leafUpdate P Mat n (next o) l
      (update P Mat n o (FiniteOperator.lift (fieldIsometry P Mat n) X)) = _
    rw [native_update_return]
    exact ih o l _

theorem all_adaptive_readouts_return (n : ℕ)
    (T : C2D3FiniteNativeProtocol.ReadTree (Outcome P n))
    (l : C2D3FiniteNativeProtocol.ReadLeaves T) (A : Operator P Mat)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    supportedReadout P Mat n A
      (leafUpdate P Mat n T l (FiniteOperator.lift (fieldIsometry P Mat n) X)) =
      FiniteOperator.readout (fieldIsometry P Mat n) A
        (C2D3FiniteNativeProtocol.leafUpdate (bulkSourceLabel P Mat n) T l X) := by
  rw [all_adaptive_leaves_return, supportedReadout_lift]

theorem all_adaptive_probabilities_return (n : ℕ)
    (T : C2D3FiniteNativeProtocol.ReadTree (Outcome P n))
    (l : C2D3FiniteNativeProtocol.ReadLeaves T)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    supportedReadout P Mat n 1
      (leafUpdate P Mat n T l (FiniteOperator.lift (fieldIsometry P Mat n) X)) =
      Matrix.trace (C2D3FiniteNativeProtocol.leafUpdate (bulkSourceLabel P Mat n) T l X) := by
  rw [all_adaptive_leaves_return, supported_probability_lift]

theorem config_adaptive_leaves_return (n : ℕ)
    (T : C2D3FiniteNativeProtocol.ReadTree (Outcome P n))
    (l : C2D3FiniteNativeProtocol.ReadLeaves T)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    C2D3FiniteNativeProtocol.leafUpdate (bulkConfigLabel P Mat n) T l
      ((C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) * X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)))) =
      (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) *
        C2D3FiniteNativeProtocol.leafUpdate (bulkSourceLabel P Mat n) T l X *
          (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))) := by
  induction T generalizing X with
  | stop => rfl
  | step next ih =>
    rcases l with ⟨o,l⟩
    simp (config := {congrConsts := false}) only [C2D3FiniteNativeProtocol.leafUpdate, config_update_return]
    exact ih o l _

theorem native_config_leaf_probabilities (n : ℕ)
    (T : C2D3FiniteNativeProtocol.ReadTree (Outcome P n))
    (l : C2D3FiniteNativeProtocol.ReadLeaves T)
    (X : CMatrix (Source P Mat n) (Source P Mat n)) :
    supportedReadout P Mat n 1
      (leafUpdate P Mat n T l (FiniteOperator.lift (fieldIsometry P Mat n) X)) =
      Matrix.trace (C2D3FiniteNativeProtocol.leafUpdate (bulkConfigLabel P Mat n) T l
        ((C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat)) * X * (Matrix.conjTranspose (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))))) := by
  rw [all_adaptive_probabilities_return, config_adaptive_leaves_return]
  exact (encoding_trace (C2D3DistributedField.siteEncoder (E := Sample P n) (P := Mat))
    C2D3DistributedField.siteEncoder_isometry _).symm

theorem adaptive_probability_total (n : ℕ)
    (T : C2D3FiniteNativeProtocol.ReadTree (Outcome P n))
    (ρ : Density (Source P Mat n)) :
    (∑ l : C2D3FiniteNativeProtocol.ReadLeaves T,
      supportedReadout P Mat n 1 (leafUpdate P Mat n T l (fieldDensity P Mat n ρ))) = 1 := by
  change (∑ l : C2D3FiniteNativeProtocol.ReadLeaves T,
    supportedReadout P Mat n 1 (leafUpdate P Mat n T l
      (FiniteOperator.lift (fieldIsometry P Mat n) ρ.matrix))) = 1
  simp_rw (config := {congrConsts := false}) [all_adaptive_probabilities_return]
  rw [C2D3FiniteNativeProtocol.all_tree_total_trace, ρ.trace_one]

end SixBirdsQGGR.Continuum.C2KerrNativeTripleInstrument
end
