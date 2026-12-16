import SixBirdsQGGR.Continuum.KruskalTwoEndAnalyticDescent
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! P5539 SOURCE ONLY, original V2.C2.FAMILY. Scalar/atlas owners are proposed
until parent qualification. The SAME actual two-end quotient/topology/atlas/
scalar is retained. Independently defined local forms/cones earn all nine
actual overlap differential returns BEFORE global choice-defined fields.
Cross-end compatibility uses earned native diagrams, not a log Jacobian.
No compiler/axiom check, global causal, boundary-model or T23 claim. -/

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalTwoEndMetricDescent
open C2GlobalSphere C2KruskalConformalEnd C2KruskalTwoEndOverlap
open C2KruskalGluedConformalEnd (Cross actual_local_metric_match)
open C2KruskalTwoEndQuotient
open C2KruskalTwoEndDefiningFunction (conformalFactor factor_right factor_left)
open C2KruskalTwoEndAnalyticDescent

variable (M : ℝ) (hM : 0 < M)

private abbrev toE2 : (Fin 2 → ℝ) →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap

private def swapRadial : E2 →L[ℝ] E2 :=
  toE2.comp (ContinuousLinearMap.pi (fun i => ![angleProj 1, angleProj 0] i))

private theorem swapRadial_apply (z : E2) : swapRadial z = angles (z 1) (z 0) := by
  ext i
  fin_cases i <;> simp (config := {congrConsts := false}) [swapRadial, toE2, angleProj, angles]

private theorem swap_hasFDerivAt (z : E2) :
    HasFDerivAt (fun w : E2 => angles (w 1) (w 0)) swapRadial z := by
  have he : (fun w : E2 => angles (w 1) (w 0)) = swapRadial := by
    funext w
    exact (swapRadial_apply w).symm
  rw [he]
  exact swapRadial.hasFDerivAt

def swapTangent (x : Space) (X : Native x) : Native (swapProduct x) :=
  (angles (X.1 1) (X.1 0), X.2)

/-- Literal TRUE native swap differential, all genuine angular tangents. -/
theorem actual_swap_differential (x : Space) (X : Native x) :
    mfderiv I I swapProduct x X = swapTangent x X := by
  have hf := swap_hasFDerivAt x.1
  change mfderiv I I (Prod.map (fun w : E2 => angles (w 1) (w 0)) id) x X = _
  rw [mfderiv_prodMap hf.differentiableAt.mdifferentiableAt mdifferentiableAt_id,
    mfderiv_eq_fderiv, hf.fderiv, mfderiv_id]
  change (swapRadial X.1, X.2) = _
  rw [swapRadial_apply]
  rfl

private theorem swap_mDifferentiableAt (x : Space) : MDifferentiableAt I I swapProduct x :=
  (swap_hasFDerivAt x.1).differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id

private theorem swap_inside (x : Space) (hx : x ∈ productDomain) : swapProduct x ∈ productDomain := by
  change x.1 1 * x.1 0 < (1 : ℝ)
  simpa (config := {congrConsts := false}) only [mul_comm] using hx

private theorem swap_radius (x : Space) :
    productRadius M hM (swapProduct x) = productRadius M hM x := by
  change C2Kruskal.radius M hM (x.1 1 * x.1 0) = C2Kruskal.radius M hM (x.1 0 * x.1 1)
  rw [mul_comm]

private theorem swap_C (x : Space) : productC M hM (swapProduct x) = productC M hM x := by
  unfold productC
  rw [swap_radius M hM x]

private theorem swap_fiber (x : Space) (X : Native x) :
    actualProductTangentEquiv (swapProduct x) (swapTangent x X) =
      (angles ((actualProductTangentEquiv x X).1 1) ((actualProductTangentEquiv x X).1 0),
        (actualProductTangentEquiv x X).2) := rfl

/-- Independently defined local conformal forms on the exact three-piece atlas. -/
def localMetric : Piece → (x : Space) → Native x → Native x → ℝ
  | .native, x, X, Y => ((productRadius M hM x)⁻¹)^2 * productPairing M hM x
      (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)
  | .right, x, X, Y => C2KruskalConformalEnd.metric M x
      (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)
  | .left, x, X, Y => C2KruskalConformalEnd.metric M x
      (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)

def localFuture : Piece → (x : Space) → Native x → Prop
  | .native, x, X => ProductFuture M hM x (actualProductTangentEquiv x X)
  | .right, x, X => C2KruskalConformalEnd.Future M x (actualProductTangentEquiv x X)
  | .left, x, X => C2KruskalConformalEnd.Future M x (actualProductTangentEquiv x X)

/-- Swap preserves the actual native conformal metric and frame-defined Future
cone. Cone symmetry is proved through the accepted full angular-energy criterion. -/
theorem actual_native_swap_return (x : Space) (hx : x ∈ productDomain) :
    (∀ X Y : Native x, localMetric M hM .native (swapProduct x)
      (mfderiv I I swapProduct x X) (mfderiv I I swapProduct x Y) = localMetric M hM .native x X Y) ∧
    (∀ X : Native x, localFuture M hM .native (swapProduct x)
      (mfderiv I I swapProduct x X) ↔ localFuture M hM .native x X) := by
  constructor
  · intro X Y
    rw [actual_swap_differential, actual_swap_differential]
    dsimp only [localMetric]
    rw [swap_radius M hM x, swap_fiber, swap_fiber]
    unfold productPairing
    rw [swap_radius M hM x, swap_C M hM x]
    simp (config := {congrConsts := false}) only [angles, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, swapProduct]
    ring
  · intro X
    rw [actual_swap_differential]
    dsimp only [localFuture]
    rw [productFuture_iff_null_coordinates M hM (swapProduct x) (swap_inside x hx),
      productFuture_iff_null_coordinates M hM x hx, swap_fiber, swap_radius M hM x, swap_C M hM x]
    simp (config := {congrConsts := false}) only [angles, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, swapProduct]
    constructor <;> rintro ⟨ha, hb, he⟩ <;> refine ⟨hb, ha, ?_⟩ <;> nlinarith only [he]

/-- Physical native metric/Future symmetry as well, through the SAME actual differential.
This explicit unscaled return is a support wrapper of the proved conformal return. -/
theorem actual_native_swap_physical_return (x : Space) (hx : x ∈ productDomain) :
    (∀ X Y : Native x, productPairing M hM (swapProduct x)
      (actualProductTangentEquiv (swapProduct x) (mfderiv I I swapProduct x X))
      (actualProductTangentEquiv (swapProduct x) (mfderiv I I swapProduct x Y)) =
        productPairing M hM x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)) ∧
    (∀ X : Native x, ProductFuture M hM (swapProduct x)
      (actualProductTangentEquiv (swapProduct x) (mfderiv I I swapProduct x X)) ↔
        ProductFuture M hM x (actualProductTangentEquiv x X)) := by
  constructor
  · intro X Y
    have h := (actual_native_swap_return M hM x hx).1 X Y
    dsimp only [localMetric] at h
    rw [swap_radius M hM x] at h
    exact mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos
      (inv_pos.mpr (productRadius_positive M hM hx)))) h
  · exact (actual_native_swap_return M hM x hx).2

def nativeMap : Piece → Space → Space
  | .native => id
  | .right => toNative M
  | .left => toLeftNative M

private theorem nativeMap_mDifferentiableAt (a : Piece) (x : Space) (hx : x ∈ positiveDomain) :
    MDifferentiableAt I I (nativeMap M a) x := by
  cases a
  · exact mdifferentiableAt_id
  · exact (native_overlap_analytic M x hx).mdifferentiableAt (by simp)
  · exact (swap_mDifferentiableAt (toNative M x)).comp x
      ((native_overlap_analytic M x hx).mdifferentiableAt (by simp))

private theorem right_native_map_return (x : Space) (hx : x ∈ positiveDomain) :
    (∀ X Y : Native x, localMetric M hM .native (toNative M x)
      (mfderiv I I (toNative M) x X) (mfderiv I I (toNative M) x Y) = localMetric M hM .right x X Y) ∧
    (∀ X : Native x, localFuture M hM .native (toNative M x)
      (mfderiv I I (toNative M) x X) ↔ localFuture M hM .right x X) := by
  constructor
  · intro X Y
    dsimp only [localMetric]
    rw [actual_native_differential M hM x hx, actual_native_differential M hM x hx]
    exact (actual_local_metric_match M hM x hx (actualProductTangentEquiv x X)
      (actualProductTangentEquiv x Y)).symm
  · intro X
    dsimp only [localFuture]
    rw [actual_native_differential M hM x hx]
    exact (native_future_return M hM x hx (actualProductTangentEquiv x X)).symm

private theorem nativeMap_return (a : Piece) (ha : a ≠ .native) (x : Space) (hx : x ∈ positiveDomain) :
    (∀ X Y : Native x, localMetric M hM .native (nativeMap M a x)
      (mfderiv I I (nativeMap M a) x X) (mfderiv I I (nativeMap M a) x Y) = localMetric M hM a x X Y) ∧
    (∀ X : Native x, localFuture M hM .native (nativeMap M a x)
      (mfderiv I I (nativeMap M a) x X) ↔ localFuture M hM a x X) := by
  cases a
  · exact False.elim (ha rfl)
  · exact right_native_map_return M hM x hx
  · have hn : toNative M x ∈ productDomain := (nativePoint M hM x hx).property
    have hs := actual_native_swap_return M hM (toNative M x) hn
    have hr := right_native_map_return M hM x hx
    have hd := (native_overlap_analytic M x hx).mdifferentiableAt (by simp)
    constructor
    · intro X Y
      change localMetric M hM .native (swapProduct (toNative M x))
        (mfderiv I I (swapProduct ∘ toNative M) x X)
        (mfderiv I I (swapProduct ∘ toNative M) x Y) = _
      rw [mfderiv_comp_apply x (swap_mDifferentiableAt _) hd,
        mfderiv_comp_apply x (swap_mDifferentiableAt _) hd]
      exact (hs.1 _ _).trans (hr.1 X Y)
    · intro X
      change localFuture M hM .native (swapProduct (toNative M x))
        (mfderiv I I (swapProduct ∘ toNative M) x X) ↔ _
      rw [mfderiv_comp_apply x (swap_mDifferentiableAt _) hd]
      exact (hs.2 _).trans (hr.2 X)

private theorem chosen_mem (z : Glued M hM) : z ∈ (parameter M hM (chosenPiece M hM z)).target :=
  Classical.choose_spec (parameter_cover M hM z)

private theorem change_data (a b : Piece) (x : Space) (hx : x ∈ (changeMap M hM a b).source) :
    x ∈ domainSet a ∧ changeMap M hM a b x ∈ domainSet b ∧
      parameter M hM b (changeMap M hM a b x) = parameter M hM a x := by
  exact ⟨(parameter_source M hM a) ▸ hx.1,
    (parameter_source M hM b) ▸ ((parameter M hM b).map_target hx.2),
    (parameter M hM b).right_inv hx.2⟩

private theorem reverse_source (a b : Piece) (x : Space) (hx : x ∈ (changeMap M hM a b).source) :
    changeMap M hM a b x ∈ (changeMap M hM b a).source := by
  refine ⟨(parameter M hM b).map_target hx.2, ?_⟩
  change parameter M hM b ((parameter M hM b).symm (parameter M hM a x)) ∈ (parameter M hM a).target
  have he : parameter M hM b ((parameter M hM b).symm (parameter M hM a x)) =
      parameter M hM a x := (parameter M hM b).right_inv hx.2
  rw [he]
  exact (parameter M hM a).map_source hx.1

private theorem change_mDifferentiable (a b : Piece) : (changeMap M hM a b).MDifferentiable I I := by
  constructor
  · intro x hx
    exact ((actual_overlap_analytic M hM a b x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro x hx
    exact ((actual_overlap_analytic M hM b a x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt

private theorem end_native_expression (a : Piece) (ha : a ≠ .native) (x : Space)
    (hx : x ∈ (changeMap M hM a .native).source) :
    x ∈ positiveDomain ∧ changeMap M hM a .native x = nativeMap M a x := by
  cases a
  · exact False.elim (ha rfl)
  · have hd := change_data M hM .right .native x hx
    let y := changeMap M hM .right .native x
    have hc : Cross M (⟨y, hd.2.1⟩ : FullTarget) x := by
      apply (native_right_eq_iff M hM _ _).mp
      exact (parameter_apply M hM .native ⟨y, hd.2.1⟩).symm.trans
        (hd.2.2.trans (parameter_apply M hM .right ⟨x, hd.1⟩))
    exact ⟨hc.1, hc.2.symm⟩
  · have hd := change_data M hM .left .native x hx
    let y := changeMap M hM .left .native x
    have hc : CrossLeft M (⟨y, hd.2.1⟩ : FullTarget) x := by
      apply (native_left_eq_iff M hM _ _).mp
      exact (parameter_apply M hM .native ⟨y, hd.2.1⟩).symm.trans
        (hd.2.2.trans (parameter_apply M hM .left ⟨x, hd.1⟩))
    rcases (crossLeft_iff_native_point M hM _ x).mp hc with ⟨hp, he⟩
    exact ⟨hp, (congrArg Subtype.val he).symm⟩

private theorem end_native_compatibility (a : Piece) (ha : a ≠ .native) (x : Space)
    (hx : x ∈ (changeMap M hM a .native).source) :
    (∀ X Y : Native x, localMetric M hM .native (changeMap M hM a .native x)
      (mfderiv I I (changeMap M hM a .native) x X)
      (mfderiv I I (changeMap M hM a .native) x Y) = localMetric M hM a x X Y) ∧
    (∀ X : Native x, localFuture M hM .native (changeMap M hM a .native x)
      (mfderiv I I (changeMap M hM a .native) x X) ↔ localFuture M hM a x X) := by
  have he : changeMap M hM a .native =ᶠ[𝓝 x] nativeMap M a := by
    filter_upwards [(changeMap M hM a .native).open_source.mem_nhds hx] with y hy
    exact (end_native_expression M hM a ha y hy).2
  rw [he.eq_of_nhds, he.mfderiv_eq]
  exact nativeMap_return M hM a ha x (end_native_expression M hM a ha x hx).1

private theorem cross_native_data (a b : Piece) (ha : a ≠ .native) (hb : b ≠ .native) (hab : a ≠ b)
    (x : Space) (hx : x ∈ (changeMap M hM a b).source) :
    x ∈ positiveDomain ∧ changeMap M hM a b x ∈ positiveDomain ∧
      nativeMap M a x = nativeMap M b (changeMap M hM a b x) := by
  cases a <;> cases b
  · exact False.elim (ha rfl)
  · exact False.elim (ha rfl)
  · exact False.elim (ha rfl)
  · exact False.elim (hb rfl)
  · exact False.elim (hab rfl)
  · have hd := change_data M hM .right .left x hx
    let y := changeMap M hM .right .left x
    have hc : CrossRL M hM x y := by
      apply (right_left_eq_iff M hM x y).mp
      exact (parameter_apply M hM .right ⟨x, hd.1⟩).symm.trans
        (hd.2.2.symm.trans (parameter_apply M hM .left ⟨y, hd.2.1⟩))
    exact (crossRL_iff_native_coordinates M hM x y).mp hc
  · exact False.elim (hb rfl)
  · have hd := change_data M hM .left .right x hx
    let y := changeMap M hM .left .right x
    have hc : CrossRL M hM y x := by
      apply (left_right_eq_iff M hM x y).mp
      exact (parameter_apply M hM .left ⟨x, hd.1⟩).symm.trans
        (hd.2.2.symm.trans (parameter_apply M hM .right ⟨y, hd.2.1⟩))
    have hi := (crossRL_iff_native_coordinates M hM y x).mp hc
    exact ⟨hi.2.1, hi.1, hi.2.2.symm⟩
  · exact False.elim (hab rfl)

private theorem cross_compatibility (a b : Piece) (ha : a ≠ .native) (hb : b ≠ .native) (hab : a ≠ b)
    (x : Space) (hx : x ∈ (changeMap M hM a b).source) :
    (∀ X Y : Native x, localMetric M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) (mfderiv I I (changeMap M hM a b) x Y) =
        localMetric M hM a x X Y) ∧
    (∀ X : Native x, localFuture M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) ↔ localFuture M hM a x X) := by
  have hd := cross_native_data M hM a b ha hb hab x hx
  have he : nativeMap M b ∘ changeMap M hM a b =ᶠ[𝓝 x] nativeMap M a := by
    filter_upwards [(changeMap M hM a b).open_source.mem_nhds hx] with y hy
    exact (cross_native_data M hM a b ha hb hab y hy).2.2.symm
  have hdif (X : Native x) : mfderiv I I (nativeMap M b) (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) = mfderiv I I (nativeMap M a) x X := by
    rw [← mfderiv_comp_apply x (nativeMap_mDifferentiableAt M b _ hd.2.1)
      ((actual_overlap_analytic M hM a b x hx).mdifferentiableAt (by simp)), he.mfderiv_eq] <;> rfl
  have hra := nativeMap_return M hM a ha x hd.1
  have hrb := nativeMap_return M hM b hb (changeMap M hM a b x) hd.2.1
  constructor
  · intro X Y
    have h := hrb.1 (mfderiv I I (changeMap M hM a b) x X)
      (mfderiv I I (changeMap M hM a b) x Y)
    rw [hdif X, hdif Y, ← hd.2.2] at h
    exact h.symm.trans (hra.1 X Y)
  · intro X
    have h := hrb.2 (mfderiv I I (changeMap M hM a b) x X)
    rw [hdif X, ← hd.2.2] at h
    exact h.symm.trans (hra.2 X)

private theorem compatible_reverse (a b : Piece) (x : Space) (hx : x ∈ (changeMap M hM a b).source)
    (hg : ∀ X Y : Native (changeMap M hM a b x), localMetric M hM a
      (changeMap M hM b a (changeMap M hM a b x))
      (mfderiv I I (changeMap M hM b a) (changeMap M hM a b x) X)
      (mfderiv I I (changeMap M hM b a) (changeMap M hM a b x) Y) =
        localMetric M hM b (changeMap M hM a b x) X Y)
    (hf : ∀ X : Native (changeMap M hM a b x), localFuture M hM a
      (changeMap M hM b a (changeMap M hM a b x))
      (mfderiv I I (changeMap M hM b a) (changeMap M hM a b x) X) ↔
        localFuture M hM b (changeMap M hM a b x) X) :
    (∀ X Y : Native x, localMetric M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) (mfderiv I I (changeMap M hM a b) x Y) = localMetric M hM a x X Y) ∧
    (∀ X : Native x, localFuture M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) ↔ localFuture M hM a x X) := by
  have hi := (change_mDifferentiable M hM a b).symm_comp_deriv hx
  have hrev : (⇑(changeMap M hM b a)) = ⇑(changeMap M hM a b).symm := rfl
  constructor
  · intro X Y
    have h := hg (mfderiv I I (changeMap M hM a b) x X) (mfderiv I I (changeMap M hM a b) x Y)
    rw [hrev] at h
    have hX := congrFun (congrArg DFunLike.coe hi) X
    have hY := congrFun (congrArg DFunLike.coe hi) Y
    change mfderiv I I (changeMap M hM a b).symm (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) = X at hX
    change mfderiv I I (changeMap M hM a b).symm (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x Y) = Y at hY
    rw [hX, hY, (changeMap M hM a b).left_inv hx] at h
    exact h.symm
  · intro X
    have h := hf (mfderiv I I (changeMap M hM a b) x X)
    rw [hrev] at h
    have hX := congrFun (congrArg DFunLike.coe hi) X
    change mfderiv I I (changeMap M hM a b).symm (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) = X at hX
    rw [hX, (changeMap M hM a b).left_inv hx] at h
    exact h.symm

private theorem self_compatibility (a : Piece) (x : Space) (hx : x ∈ (changeMap M hM a a).source) :
    (∀ X Y : Native x, localMetric M hM a (changeMap M hM a a x)
      (mfderiv I I (changeMap M hM a a) x X) (mfderiv I I (changeMap M hM a a) x Y) = localMetric M hM a x X Y) ∧
    (∀ X : Native x, localFuture M hM a (changeMap M hM a a x)
      (mfderiv I I (changeMap M hM a a) x X) ↔ localFuture M hM a x X) := by
  have he : changeMap M hM a a =ᶠ[𝓝 x] id := by
    filter_upwards [(changeMap M hM a a).open_source.mem_nhds hx] with y hy
    exact (parameter M hM a).left_inv hy.1
  rw [he.eq_of_nhds, he.mfderiv_eq, mfderiv_id]
  exact ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩

/-- ALL NINE actual overlap metric/cone returns through genuine manifold differentials. -/
theorem actual_local_compatibility (a b : Piece) (x : Space) (hx : x ∈ (changeMap M hM a b).source) :
    (∀ X Y : Native x, localMetric M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) (mfderiv I I (changeMap M hM a b) x Y) = localMetric M hM a x X Y) ∧
    (∀ X : Native x, localFuture M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) ↔ localFuture M hM a x X) := by
  cases a <;> cases b
  · exact self_compatibility M hM .native x hx
  · apply compatible_reverse M hM .native .right x hx
    · exact (end_native_compatibility M hM .right (by decide) _ (reverse_source M hM _ _ x hx)).1
    · exact (end_native_compatibility M hM .right (by decide) _ (reverse_source M hM _ _ x hx)).2
  · apply compatible_reverse M hM .native .left x hx
    · exact (end_native_compatibility M hM .left (by decide) _ (reverse_source M hM _ _ x hx)).1
    · exact (end_native_compatibility M hM .left (by decide) _ (reverse_source M hM _ _ x hx)).2
  · exact end_native_compatibility M hM .right (by decide) x hx
  · exact self_compatibility M hM .right x hx
  · exact cross_compatibility M hM .right .left (by decide) (by decide) (by decide) x hx
  · exact end_native_compatibility M hM .left (by decide) x hx
  · exact cross_compatibility M hM .left .right (by decide) (by decide) (by decide) x hx
  · exact self_compatibility M hM .left x hx

def transported (a : Piece) (z : Glued M hM) (X Y : GlobalNative M hM z) : ℝ :=
  localMetric M hM a ((parameter M hM a).symm z)
    (mfderiv I I (parameter M hM a).symm z X) (mfderiv I I (parameter M hM a).symm z Y)

def transportedFuture (a : Piece) (z : Glued M hM) (X : GlobalNative M hM z) : Prop :=
  localFuture M hM a ((parameter M hM a).symm z) (mfderiv I I (parameter M hM a).symm z X)

/-- Actual choice independence is earned BEFORE either global field is defined. -/
theorem actual_transport_independence (a b : Piece) (z : Glued M hM)
    (ha : z ∈ (parameter M hM a).target) (hb : z ∈ (parameter M hM b).target) :
    (∀ X Y : GlobalNative M hM z, transported M hM a z X Y = transported M hM b z X Y) ∧
    (∀ X : GlobalNative M hM z, transportedFuture M hM a z X ↔ transportedFuture M hM b z X) := by
  have hx : (parameter M hM b).symm z ∈ (changeMap M hM b a).source := by
    refine ⟨(parameter M hM b).map_target hb, ?_⟩
    change parameter M hM b ((parameter M hM b).symm z) ∈ (parameter M hM a).target
    rwa [(parameter M hM b).right_inv hb]
  constructor
  · intro X Y
    have h := (actual_local_compatibility M hM b a _ hx).1
      (mfderiv I I (parameter M hM b).symm z X) (mfderiv I I (parameter M hM b).symm z Y)
    rw [actual_parameter_differential_transport M hM a b z ha hb X,
      actual_parameter_differential_transport M hM a b z ha hb Y] at h
    change localMetric M hM a ((parameter M hM a).symm
      (parameter M hM b ((parameter M hM b).symm z))) _ _ = _ at h
    rw [(parameter M hM b).right_inv hb] at h
    exact h
  · intro X
    have h := (actual_local_compatibility M hM b a _ hx).2 (mfderiv I I (parameter M hM b).symm z X)
    rw [actual_parameter_differential_transport M hM a b z ha hb X] at h
    change localFuture M hM a ((parameter M hM a).symm
      (parameter M hM b ((parameter M hM b).symm z))) _ ↔ _ at h
    rw [(parameter M hM b).right_inv hb] at h
    exact h

def metric (z : Glued M hM) (X Y : GlobalNative M hM z) : ℝ :=
  transported M hM (chosenPiece M hM z) z X Y

def Future (z : Glued M hM) (X : GlobalNative M hM z) : Prop :=
  transportedFuture M hM (chosenPiece M hM z) z X

private theorem metric_transport_return (a : Piece) (z : Glued M hM)
    (hz : z ∈ (parameter M hM a).target) (X Y : GlobalNative M hM z) :
    metric M hM z X Y = transported M hM a z X Y :=
  (actual_transport_independence M hM _ a z (chosen_mem M hM z) hz).1 X Y

private theorem future_transport_return (a : Piece) (z : Glued M hM)
    (hz : z ∈ (parameter M hM a).target) (X : GlobalNative M hM z) :
    Future M hM z X ↔ transportedFuture M hM a z X :=
  (actual_transport_independence M hM _ a z (chosen_mem M hM z) hz).2 X

private theorem parameter_metric_return (a : Piece) (x : Space)
    (hx : x ∈ (parameter M hM a).source) (X Y : Native x) :
    metric M hM (parameter M hM a x) (mfderiv I I (parameter M hM a) x X)
      (mfderiv I I (parameter M hM a) x Y) = localMetric M hM a x X Y := by
  rw [metric_transport_return M hM a _ ((parameter M hM a).map_source hx)]
  unfold transported
  rw [(actual_parameter_differential_inverse M hM a x hx).2.1 X,
    (actual_parameter_differential_inverse M hM a x hx).2.1 Y, (parameter M hM a).left_inv hx]

private theorem parameter_future_return (a : Piece) (x : Space)
    (hx : x ∈ (parameter M hM a).source) (X : Native x) :
    Future M hM (parameter M hM a x) (mfderiv I I (parameter M hM a) x X) ↔ localFuture M hM a x X := by
  rw [future_transport_return M hM a _ ((parameter M hM a).map_source hx)]
  unfold transportedFuture
  rw [(actual_parameter_differential_inverse M hM a x hx).2.1 X, (parameter M hM a).left_inv hx]

private theorem native_inclusion_hasMFDerivAt (x : FullTarget) :
    HasMFDerivAt I I (Subtype.val : FullTarget → Space) x
      (show TangentSpace I x →L[ℝ] TangentSpace I x.val from ContinuousLinearMap.id ℝ E) := by
  have hs := productOpen.chartAt_subtype_val_symm_eventuallyEq (H := H) (x := x)
  have ht : Tendsto I.symm (𝓝 ((extChartAt I x) x)) (𝓝 (chartAt H x.val x.val)) := by
    change Tendsto modelHomeomorph.symm _ _
    have hh := modelHomeomorph.symm.continuous.tendsto ((extChartAt I x) x)
    convert hh using 1 <;> rfl
  have hi := hs.comp_tendsto ht
  have he : writtenInExtChartAt I I x (Subtype.val : FullTarget → Space) =ᶠ[𝓝 ((extChartAt I x) x)]
      writtenInExtChartAt I I x.val (id : Space → Space) := by
    filter_upwards [hi] with y hy
    change extChartAt I x.val (Subtype.val ((chartAt H x).symm (I.symm y))) =
      extChartAt I x.val ((chartAt H x.val).symm (I.symm y))
    exact congrArg (extChartAt I x.val) hy.symm
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have hid := (hasMFDerivAt_id (I := I) x.val).2
  change HasFDerivWithinAt (writtenInExtChartAt I I x.val (id : Space → Space))
    (ContinuousLinearMap.id ℝ E) (Set.range I) ((extChartAt I x) x) at hid
  exact hid.congr_of_eventuallyEq (he.filter_mono inf_le_left) he.eq_of_nhds

private theorem native_inclusion_derivative (x : FullTarget) (X : TangentSpace I x) :
    mfderiv I I (Subtype.val : FullTarget → Space) x X = X := by
  rw [(native_inclusion_hasMFDerivAt x).mfderiv]
  rfl

private theorem native_parameter_value (x : FullTarget) :
    parameter M hM .native x.val = intoNative M hM x := parameter_apply M hM .native x

private theorem native_injection_derivative (x : FullTarget) (X : TangentSpace I x) :
    mfderiv I I (intoNative M hM) x X = mfderiv I I (parameter M hM .native) x.val X := by
  have he : intoNative M hM = parameter M hM .native ∘ (Subtype.val : FullTarget → Space) := by
    funext y
    exact (native_parameter_value M hM y).symm
  have hs : x.val ∈ (parameter M hM .native).source := by rw [parameter_source]; exact x.property
  rw [he, mfderiv_comp_apply x
    ((parameter_analyticAt M hM .native x.val hs).mdifferentiableAt (by simp))
    (native_inclusion_hasMFDerivAt x).mdifferentiableAt X, native_inclusion_derivative]

/-- Literal old-native g/r^2 and original Future through TRUE intoNative mfderiv. -/
theorem actual_native_global_return (x : FullTarget) (X Y : TangentSpace I x) :
    metric M hM (intoNative M hM x) (mfderiv I I (intoNative M hM) x X)
      (mfderiv I I (intoNative M hM) x Y) = ((productRadius M hM x.val)⁻¹)^2 *
        productPairing M hM x.val (actualProductTangentEquiv x.val X) (actualProductTangentEquiv x.val Y) ∧
    (Future M hM (intoNative M hM x) (mfderiv I I (intoNative M hM) x X) ↔
      ProductFuture M hM x.val (actualProductTangentEquiv x.val X)) := by
  have hs : x.val ∈ (parameter M hM .native).source := by rw [parameter_source]; exact x.property
  have hg := parameter_metric_return M hM .native x.val hs X Y
  have hf := parameter_future_return M hM .native x.val hs X
  rw [native_parameter_value M hM x] at hg hf
  rw [native_injection_derivative M hM x X, native_injection_derivative M hM x Y]
  exact ⟨hg, hf⟩

/-- Actual end injections; the native branch is never consumed by an end theorem. -/
def endInjection : Piece → Space → Glued M hM
  | .native => parameter M hM .native
  | .right => intoRight M hM
  | .left => intoLeft M hM

private theorem end_source (a : Piece) (ha : a ≠ .native) (x : Space) :
    x ∈ (parameter M hM a).source := by
  rw [parameter_source]
  cases a
  · exact False.elim (ha rfl)
  · exact Set.mem_univ _
  · exact Set.mem_univ _

private theorem end_parameter_value (a : Piece) (ha : a ≠ .native) (x : Space) :
    parameter M hM a x = endInjection M hM a x := by
  cases a
  · exact False.elim (ha rfl)
  · exact right_parameter_return M hM x
  · exact left_parameter_return M hM x

private theorem end_injection_derivative (a : Piece) (ha : a ≠ .native) (x : Space) (X : Native x) :
    mfderiv I I (endInjection M hM a) x X = mfderiv I I (parameter M hM a) x X := by
  have he : endInjection M hM a = parameter M hM a := by
    funext y
    exact (end_parameter_value M hM a ha y).symm
  rw [he]

/-- Both WHOLE all-real-R end forms/cones return through actual injection mfderivs. -/
theorem actual_end_global_return (a : Piece) (ha : a ≠ .native) (x : EndSpace) (X Y : Native x) :
    metric M hM (endInjection M hM a x) (mfderiv I I (endInjection M hM a) x X)
      (mfderiv I I (endInjection M hM a) x Y) = C2KruskalConformalEnd.metric M x
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) ∧
    (Future M hM (endInjection M hM a x) (mfderiv I I (endInjection M hM a) x X) ↔
      C2KruskalConformalEnd.Future M x (actualProductTangentEquiv x X)) := by
  have hg := parameter_metric_return M hM a x (end_source M hM a ha x) X Y
  have hf := parameter_future_return M hM a x (end_source M hM a ha x) X
  rw [end_parameter_value M hM a ha x] at hg hf
  rw [end_injection_derivative M hM a ha x X, end_injection_derivative M hM a ha x Y]
  cases a
  · exact False.elim (ha rfl)
  · exact ⟨hg, hf⟩
  · exact ⟨hg, hf⟩

theorem actual_right_global_return (x : EndSpace) (X Y : Native x) :
    metric M hM (intoRight M hM x) (mfderiv I I (intoRight M hM) x X)
      (mfderiv I I (intoRight M hM) x Y) = C2KruskalConformalEnd.metric M x
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) ∧
    (Future M hM (intoRight M hM x) (mfderiv I I (intoRight M hM) x X) ↔
      C2KruskalConformalEnd.Future M x (actualProductTangentEquiv x X)) :=
  actual_end_global_return M hM .right (by decide) x X Y

theorem actual_left_global_return (x : EndSpace) (X Y : Native x) :
    metric M hM (intoLeft M hM x) (mfderiv I I (intoLeft M hM) x X)
      (mfderiv I I (intoLeft M hM) x Y) = C2KruskalConformalEnd.metric M x
        (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) ∧
    (Future M hM (intoLeft M hM x) (mfderiv I I (intoLeft M hM) x X) ↔
      C2KruskalConformalEnd.Future M x (actualProductTangentEquiv x X)) :=
  actual_end_global_return M hM .left (by decide) x X Y

private theorem local_symmetric (a : Piece) (x : Space) (X Y : Native x) :
    localMetric M hM a x X Y = localMetric M hM a x Y X := by
  cases a <;> dsimp only [localMetric, productPairing, C2KruskalConformalEnd.metric] <;>
    rw [round_symmetric] <;> ring

private theorem local_add_left (a : Piece) (x : Space) (X Y Z : Native x) :
    localMetric M hM a x (X + Y) Z = localMetric M hM a x X Z + localMetric M hM a x Y Z := by
  cases a <;> simp (config := {congrConsts := false}) [localMetric, productPairing,
    C2KruskalConformalEnd.metric, C2GlobalSphere.round, map_add, inner_add_left] <;> ring

private theorem local_smul_left (a : Piece) (x : Space) (c : ℝ) (X Y : Native x) :
    localMetric M hM a x (c • X) Y = c * localMetric M hM a x X Y := by
  cases a <;> simp (config := {congrConsts := false}) [localMetric, productPairing,
    C2KruskalConformalEnd.metric, C2GlobalSphere.round, map_smul, inner_smul_left, smul_eq_mul] <;> ring

theorem metric_symmetric (z : Glued M hM) (X Y : GlobalNative M hM z) :
    metric M hM z X Y = metric M hM z Y X := local_symmetric M hM _ _ _ _

private theorem metric_add_left (z : Glued M hM) (X Y Z : GlobalNative M hM z) :
    metric M hM z (X + Y) Z = metric M hM z X Z + metric M hM z Y Z := by
  simp (config := {congrConsts := false}) only [metric, transported, map_add, local_add_left]

private theorem metric_smul_left (z : Glued M hM) (c : ℝ) (X Y : GlobalNative M hM z) :
    metric M hM z (c • X) Y = c * metric M hM z X Y := by
  simp (config := {congrConsts := false}) only [metric, transported, map_smul, local_smul_left]

private theorem metric_add_right (z : Glued M hM) (X Y Z : GlobalNative M hM z) :
    metric M hM z X (Y + Z) = metric M hM z X Y + metric M hM z X Z := by
  rw [metric_symmetric M hM z X (Y + Z), metric_add_left,
    metric_symmetric M hM z Y X, metric_symmetric M hM z Z X]

private theorem metric_smul_right (z : Glued M hM) (c : ℝ) (X Y : GlobalNative M hM z) :
    metric M hM z X (c • Y) = c * metric M hM z X Y := by
  rw [metric_symmetric M hM z X (c • Y), metric_smul_left, metric_symmetric M hM z Y X]

def metricBilin (z : Glued M hM) : LinearMap.BilinForm ℝ (GlobalNative M hM z) where
  toFun X := { toFun := metric M hM z X
               map_add' := metric_add_right M hM z X
               map_smul' := fun c Y => metric_smul_right M hM z c X Y }
  map_add' := fun X Y => by ext Z; exact metric_add_left M hM z X Y Z
  map_smul' := fun c X => by ext Y; exact metric_smul_left M hM z c X Y

theorem future_is_causal (z : Glued M hM) (X : GlobalNative M hM z) (hX : Future M hM z X) :
    metric M hM z X X ≤ (0 : ℝ) := by
  cases hp : chosenPiece M hM z
  · simp (config := {congrConsts := false}) only [Future, transportedFuture, metric, transported, hp, localFuture, localMetric] at hX ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hX.1
  · simp (config := {congrConsts := false}) only [Future, transportedFuture, metric, transported, hp, localFuture, localMetric] at hX ⊢
    exact hX.1
  · simp (config := {congrConsts := false}) only [Future, transportedFuture, metric, transported, hp, localFuture, localMetric] at hX ⊢
    exact hX.1

def localFrame (a : Piece) (x : Space) (hx : x ∈ domainSet a) : StableModel ≃ₗ[ℝ] Native x := by
  cases a
  · exact (LinearEquiv.smulOfNeZero ℝ StableModel (productRadius M hM x)
      (ne_of_gt (productRadius_positive M hM hx))).trans
        ((productFrameEquiv M hM x hx).trans (actualProductTangentEquiv x).symm)
  · exact (C2KruskalConformalEnd.frameEquiv M x).trans (actualProductTangentEquiv x).symm
  · exact (C2KruskalConformalEnd.frameEquiv M x).trans (actualProductTangentEquiv x).symm

private theorem localFrame_pairing (a : Piece) (x : Space) (hx : x ∈ domainSet a) (Y Z : StableModel) :
    localMetric M hM a x (localFrame M hM a x hx Y) (localFrame M hM a x hx Z) =
      -Y.1 * Z.1 + inner ℝ Y.2 Z.2 := by
  cases a
  · simp (config := {congrConsts := false}) only [localMetric, localFrame, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change ((productRadius M hM x)⁻¹)^2 * productPairing M hM x
      (productFrame M hM x ((productRadius M hM x) • Y))
      (productFrame M hM x ((productRadius M hM x) • Z)) = _
    rw [productFrame_pairing M hM x hx]
    change ((productRadius M hM x)⁻¹)^2 *
      (-((productRadius M hM x) * Y.1) * ((productRadius M hM x) * Z.1) +
        inner ℝ ((productRadius M hM x) • Y.2) ((productRadius M hM x) • Z.2)) = _
    simp (config := {congrConsts := false}) only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    field_simp [ne_of_gt (productRadius_positive M hM hx)] <;> ring
  · simpa (config := {congrConsts := false}) only [localMetric, localFrame, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply] using C2KruskalConformalEnd.regular_Lorentz_frame M x Y Z
  · simpa (config := {congrConsts := false}) only [localMetric, localFrame, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply] using C2KruskalConformalEnd.regular_Lorentz_frame M x Y Z

/-- Actual Lorentz frame at EVERY genuine global tangent, signature (-,+,+,+). -/
theorem actual_global_lorentz_frame (z : Glued M hM) :
    ∃ F : StableModel ≃ₗ[ℝ] GlobalNative M hM z,
      ∀ Y Z, metric M hM z (F Y) (F Z) = -Y.1 * Z.1 + inner ℝ Y.2 Z.2 := by
  let a := chosenPiece M hM z
  have hz := chosen_mem M hM z
  let x := (parameter M hM a).symm z
  have hx : x ∈ (parameter M hM a).source := (parameter M hM a).map_target hz
  have hdom : x ∈ domainSet a := (parameter_source M hM a) ▸ hx
  have hp : parameter M hM a x = z := (parameter M hM a).right_inv hz
  rw [← hp]
  let D : Native x ≃ₗ[ℝ] GlobalNative M hM (parameter M hM a x) :=
    LinearEquiv.ofBijective (mfderiv I I (parameter M hM a) x).toLinearMap
      (actual_parameter_differential_inverse M hM a x hx).1
  refine ⟨(localFrame M hM a x hdom).trans D, ?_⟩
  intro Y Z
  exact (parameter_metric_return M hM a x hx _ _).trans (localFrame_pairing M hM a x hdom Y Z)

theorem actual_global_metric_nondegenerate (z : Glued M hM) :
    (∀ X Y, metricBilin M hM z X Y = metricBilin M hM z Y X) ∧
    (∀ X : GlobalNative M hM z, (∀ Y, metric M hM z X Y = 0) → X = 0) := by
  refine ⟨metric_symmetric M hM z, ?_⟩
  intro X hX
  rcases actual_global_lorentz_frame M hM z with ⟨F, hF⟩
  let u := F.symm X
  have hu : F u = X := F.apply_symm_apply X
  have ht := hX (F (1, 0))
  rw [← hu, hF] at ht
  have hut : u.1 = 0 := by simpa (config := {congrConsts := false}) using ht
  have hs := hX (F (0, u.2))
  rw [← hu, hF] at hs
  have hn : ‖u.2‖^2 = (0 : ℝ) := by
    simpa (config := {congrConsts := false}) [real_inner_self_eq_norm_sq] using hs
  have hu0 : u = 0 := Prod.ext hut (norm_eq_zero.mp (by nlinarith [norm_nonneg u.2]))
  rw [← hu, hu0]
  exact F.map_zero

private theorem end_derivative_bijective (a : Piece) (ha : a ≠ .native) (x : Space) :
    Bijective (mfderiv I I (endInjection M hM a) x) := by
  have he : mfderiv I I (endInjection M hM a) x = mfderiv I I (parameter M hM a) x := by
    ext X
    exact end_injection_derivative M hM a ha x X
  rw [he]
  exact (actual_parameter_differential_inverse M hM a x (end_source M hM a ha x)).1

private theorem endInjection_analytic (a : Piece) (ha : a ≠ .native) :
    ContMDiff I I ω (endInjection M hM a) := by
  cases a
  · exact False.elim (ha rfl)
  · exact intoRight_analytic M hM
  · exact intoLeft_analytic M hM

private theorem end_scalar_return (a : Piece) (ha : a ≠ .native) (x : Space) :
    conformalFactor M hM (endInjection M hM a x) = omega x := by
  cases a
  · exact False.elim (ha rfl)
  · exact factor_right M hM x
  · exact factor_left M hM x

private theorem omega_mfderiv (x : Space) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) omega x X = X.1 1 := by
  have hh : HasMFDerivAt I 𝓘(ℝ,ℝ) omega x (omegaDifferential x) :=
    (angleProj 1).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)
  rw [hh.mfderiv]
  rfl

private theorem global_omega_end_differential (a : Piece) (ha : a ≠ .native) (x : Space) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (endInjection M hM a x)
      (mfderiv I I (endInjection M hM a) x X) = X.1 1 := by
  have he : conformalFactor M hM ∘ endInjection M hM a = omega := by
    funext y
    exact end_scalar_return M hM a ha y
  rw [← mfderiv_comp_apply x
    ((actual_global_conformal_factor_analytic M hM).contMDiffAt.mdifferentiableAt (by simp))
    ((endInjection_analytic M hM a ha).contMDiffAt.mdifferentiableAt (by simp)) X, he, omega_mfderiv]

def sourceGenerator (x : EndSpace) : Native x := (angles 1 0, 0)

/-- A genuine global tangent ALONG the literal chosen end inclusion. -/
def boundaryGenerator (a : Piece) (x : EndSpace) : GlobalNative M hM (endInjection M hM a x) :=
  mfderiv I I (endInjection M hM a) x (sourceGenerator x)

def rightBoundaryGenerator (x : EndSpace) : GlobalNative M hM (intoRight M hM x) :=
  boundaryGenerator M hM .right x

def leftBoundaryGenerator (x : EndSpace) : GlobalNative M hM (intoLeft M hM x) :=
  boundaryGenerator M hM .left x

private theorem sourceGenerator_return (x : EndSpace) :
    actualProductTangentEquiv x (sourceGenerator x) = (angles 1 0, 0) := by
  change (angles 1 0, (manifoldTangentEquiv x.2) 0) = (angles 1 0, 0)
  exact Prod.ext rfl (map_zero _)

private theorem sourceGenerator_ne_zero (x : EndSpace) : sourceGenerator x ≠ 0 := by
  intro h
  have hu := congrArg (fun X : Native x => X.1 0) h
  norm_num [sourceGenerator, angles] at hu

private theorem boundaryGenerator_ne_zero (a : Piece) (ha : a ≠ .native) (x : EndSpace) :
    boundaryGenerator M hM a x ≠ 0 := by
  intro h
  apply sourceGenerator_ne_zero x
  apply (end_derivative_bijective M hM a ha x).1
  simpa (config := {congrConsts := false}) only [boundaryGenerator, map_zero] using h

/-- BOTH actual pushed partial_u generators are nonzero, Future-null and
raise the EXISTING dOmega on EVERY actual global tangent at their R0 ends. -/
theorem actual_global_raised_null_boundary (a : Piece) (ha : a ≠ .native)
    (x : EndSpace) (hx : omega x = (0 : ℝ)) :
    conformalFactor M hM (endInjection M hM a x) = (0 : ℝ) ∧
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (endInjection M hM a x) ≠ 0 ∧
    boundaryGenerator M hM a x ≠ 0 ∧
    (∀ Z : GlobalNative M hM (endInjection M hM a x),
      metric M hM (endInjection M hM a x) (boundaryGenerator M hM a x) Z =
        mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (endInjection M hM a x) Z) ∧
    metric M hM (endInjection M hM a x) (boundaryGenerator M hM a x)
      (boundaryGenerator M hM a x) = (0 : ℝ) ∧
    Future M hM (endInjection M hM a x) (boundaryGenerator M hM a x) := by
  have hb := C2KruskalConformalEnd.regular_future_null_boundary M x hx
  have hs := actual_end_boundary_defining_function M hM a ha x hx
  rw [end_parameter_value M hM a ha x] at hs
  refine ⟨hs.1, hs.2, boundaryGenerator_ne_zero M hM a ha x, ?_, ?_, ?_⟩
  · intro Z
    rcases (end_derivative_bijective M hM a ha x).2 Z with ⟨Y, hY⟩
    rw [← hY]
    change metric M hM (endInjection M hM a x)
      (mfderiv I I (endInjection M hM a) x (sourceGenerator x))
      (mfderiv I I (endInjection M hM a) x Y) = _
    rw [(actual_end_global_return M hM a ha x (sourceGenerator x) Y).1,
      sourceGenerator_return, hb.2.1 (actualProductTangentEquiv x Y),
      global_omega_end_differential M hM a ha x Y]
    rfl
  · change metric M hM (endInjection M hM a x)
      (mfderiv I I (endInjection M hM a) x (sourceGenerator x))
      (mfderiv I I (endInjection M hM a) x (sourceGenerator x)) = 0
    rw [(actual_end_global_return M hM a ha x (sourceGenerator x) (sourceGenerator x)).1,
      sourceGenerator_return]
    exact hb.2.2.1
  · change Future M hM (endInjection M hM a x)
      (mfderiv I I (endInjection M hM a) x (sourceGenerator x))
    apply (actual_end_global_return M hM a ha x (sourceGenerator x) (sourceGenerator x)).2.mpr
    rw [sourceGenerator_return]
    exact hb.2.2.2

theorem actual_right_raised_null_boundary (x : EndSpace) (hx : omega x = (0 : ℝ)) :
    rightBoundaryGenerator M hM x ≠ 0 ∧
    (∀ Z : GlobalNative M hM (intoRight M hM x),
      metric M hM (intoRight M hM x) (rightBoundaryGenerator M hM x) Z =
        mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (intoRight M hM x) Z) ∧
    metric M hM (intoRight M hM x) (rightBoundaryGenerator M hM x) (rightBoundaryGenerator M hM x) = 0 ∧
    Future M hM (intoRight M hM x) (rightBoundaryGenerator M hM x) := by
  have h := actual_global_raised_null_boundary M hM .right (by decide) x hx
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem actual_left_raised_null_boundary (x : EndSpace) (hx : omega x = (0 : ℝ)) :
    leftBoundaryGenerator M hM x ≠ 0 ∧
    (∀ Z : GlobalNative M hM (intoLeft M hM x),
      metric M hM (intoLeft M hM x) (leftBoundaryGenerator M hM x) Z =
        mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (intoLeft M hM x) Z) ∧
    metric M hM (intoLeft M hM x) (leftBoundaryGenerator M hM x) (leftBoundaryGenerator M hM x) = 0 ∧
    Future M hM (intoLeft M hM x) (leftBoundaryGenerator M hM x) := by
  have h := actual_global_raised_null_boundary M hM .left (by decide) x hx
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

def stereoPoint (p : Sphere) (z : StereoCoordinates) : Space := (z.1, (chart p).symm z.2)
def stereoTangent (p : Sphere) (z U : StereoCoordinates) : Native (stereoPoint p z) :=
  (actualProductTangentEquiv (stereoPoint p z)).symm (U.1, inverseTangentMap p z.2 U.2)

def endCoefficient (a : Piece) (p : Sphere) (z U V : StereoCoordinates) : ℝ :=
  metric M hM (endInjection M hM a (stereoPoint p z))
    (mfderiv I I (endInjection M hM a) (stereoPoint p z) (stereoTangent p z U))
    (mfderiv I I (endInjection M hM a) (stereoPoint p z) (stereoTangent p z V))

private theorem endCoefficient_value (a : Piece) (ha : a ≠ .native) (p : Sphere)
    (z U V : StereoCoordinates) :
    endCoefficient M hM a p z U V = C2KruskalConformalEnd.stereoMetric M z U V := by
  unfold endCoefficient
  rw [(actual_end_global_return M hM a ha _ _ _).1]
  simp (config := {congrConsts := false}) only [stereoTangent, LinearEquiv.apply_symm_apply]
  exact (C2KruskalConformalEnd.analytic_chart_metric_return M p z U V).1

/-- Actual global coefficients in BOTH all-real-R covering stereographic families. -/
theorem actual_end_analytic_coefficients (a : Piece) (ha : a ≠ .native) (p : Sphere)
    (z U V : StereoCoordinates) :
    endCoefficient M hM a p z U V = C2KruskalConformalEnd.stereoMetric M z U V ∧
      AnalyticAt ℝ (fun w => endCoefficient M hM a p w U V) z := by
  refine ⟨endCoefficient_value M hM a ha p z U V, ?_⟩
  have he : (fun w => endCoefficient M hM a p w U V) =
      (fun w => C2KruskalConformalEnd.stereoMetric M w U V) := by
    funext w
    exact endCoefficient_value M hM a ha p w U V
  rw [he]
  exact (C2KruskalConformalEnd.analytic_chart_metric_return M p z U V).2

def nativeCoefficient (p : Sphere) (z U V : StereoCoordinates) : ℝ :=
  metric M hM (parameter M hM .native (stereoPoint p z))
    (mfderiv I I (parameter M hM .native) (stereoPoint p z) (stereoTangent p z U))
    (mfderiv I I (parameter M hM .native) (stereoPoint p z) (stereoTangent p z V))

def nativeStereoFormula (z U V : StereoCoordinates) : ℝ :=
  -(16 * M^3 / (C2Kruskal.radius M hM (z.1 0 * z.1 1))^3 *
    Real.exp (-(C2Kruskal.radius M hM (z.1 0 * z.1 1)) / (2 * M))) *
      (U.1 0 * V.1 1 + U.1 1 * V.1 0) +
    (16 / ((z.2 0)^2 + (z.2 1)^2 + 4)^2) * inner ℝ U.2 V.2

private theorem e2_norm_sq (w : E2) : ‖w‖^2 = (w 0)^2 + (w 1)^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  change (∑ i : Fin 2, w i * w i) = (w 0)^2 + (w 1)^2
  simp (config := {congrConsts := false}) only [Fin.sum_univ_two, pow_two]

private theorem nativeCoefficient_value (p : Sphere) (z U V : StereoCoordinates)
    (hz : z.1 0 * z.1 1 < (1 : ℝ)) : nativeCoefficient M hM p z U V = nativeStereoFormula M hM z U V := by
  have hs : stereoPoint p z ∈ (parameter M hM .native).source := by
    rw [parameter_source]
    exact hz
  unfold nativeCoefficient
  rw [parameter_metric_return M hM .native _ hs]
  simp (config := {congrConsts := false}) only [localMetric, stereoTangent, LinearEquiv.apply_symm_apply]
  dsimp only [stereoPoint]
  rw [product_stereo_pullback]
  unfold productC productRadius nativeStereoFormula
  rw [e2_norm_sq]
  field_simp [ne_of_gt (C2Kruskal.radius_spec M hM hz).1] <;> ring

private theorem nativeStereoFormula_analytic (z U V : StereoCoordinates) (hz : z.1 0 * z.1 1 < (1 : ℝ)) :
    AnalyticAt ℝ (fun w => nativeStereoFormula M hM w U V) z := by
  have h0 : AnalyticAt ℝ (fun w : StereoCoordinates => w.1 0) z :=
    ((angleProj 0).comp (ContinuousLinearMap.fst ℝ E2 E2)).analyticAt z
  have h1 : AnalyticAt ℝ (fun w : StereoCoordinates => w.1 1) z :=
    ((angleProj 1).comp (ContinuousLinearMap.fst ℝ E2 E2)).analyticAt z
  have h20 : AnalyticAt ℝ (fun w : StereoCoordinates => w.2 0) z :=
    ((angleProj 0).comp (ContinuousLinearMap.snd ℝ E2 E2)).analyticAt z
  have h21 : AnalyticAt ℝ (fun w : StereoCoordinates => w.2 1) z :=
    ((angleProj 1).comp (ContinuousLinearMap.snd ℝ E2 E2)).analyticAt z
  have hr : AnalyticAt ℝ (fun w : StereoCoordinates => C2Kruskal.radius M hM (w.1 0 * w.1 1)) z :=
    (C2Kruskal.radius_analyticAt M hM hz).comp
      (f := fun w : StereoCoordinates => w.1 0 * w.1 1) (h0.mul h1)
  have hp : (0 : ℝ) < C2Kruskal.radius M hM (z.1 0 * z.1 1) := (C2Kruskal.radius_spec M hM hz).1
  unfold nativeStereoFormula
  fun_prop (disch := positivity)

/-- Actual global native coefficients on ALL original UV<1 stereographic sources.
No bundled analytic tensor section over every maximal chart is asserted. -/
theorem actual_native_analytic_coefficients (p : Sphere) (z U V : StereoCoordinates)
    (hz : z.1 0 * z.1 1 < (1 : ℝ)) :
    nativeCoefficient M hM p z U V = nativeStereoFormula M hM z U V ∧
      AnalyticAt ℝ (fun w => nativeCoefficient M hM p w U V) z := by
  refine ⟨nativeCoefficient_value M hM p z U V hz, ?_⟩
  have ho : IsOpen {w : StereoCoordinates | w.1 0 * w.1 1 < (1 : ℝ)} :=
    isOpen_lt (((angleProj 0).continuous.comp continuous_fst).mul
      ((angleProj 1).continuous.comp continuous_fst)) continuous_const
  have he : (fun w => nativeCoefficient M hM p w U V) =ᶠ[𝓝 z]
      (fun w => nativeStereoFormula M hM w U V) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact nativeCoefficient_value M hM p w U V hw
  exact (nativeStereoFormula_analytic M hM z U V hz).congr he.symm

end SixBirdsQGGR.Continuum.C2KruskalTwoEndMetricDescent

end
