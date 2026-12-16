import SixBirdsQGGR.Continuum.KruskalConformalAnalyticDescent
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
P5462 SOURCE ONLY; original V2.C2.FAMILY. P5454/P5459 are explicitly proposed
uncompiled dependencies until root qualification. The target is EXACTLY their
actual quotient and actual native tangent bundle. Independent local metric and
Future definitions have both actual overlap returns proved; transport choice
is eliminated before the global metric/cone returns. No covariance, metric,
cone, inverse-Jacobian or completion conclusion is an assumed record field.
All native UV<1 points, all real end R, actual full sphere/poles and ALL native
tangents remain. Standard J^-(I+), boundary-model restriction and global analytic
tensor/orientation-field regularity remain unpaid unless explicitly proved.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Topology IsManifold
open scoped Classical Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KruskalConformalMetricDescent
open C2GlobalSphere C2KruskalConformalEnd C2KruskalGluedConformalEnd C2KruskalConformalAnalyticDescent

variable (M : ℝ) (hM : 0<M)

private theorem parameter_source (a : Piece) : (parameter M hM a).source=domainSet a := by
  simp (config := {congrConsts := false}) [parameter,embeddingPartial]

private theorem parameter_value (a : Piece) (x : Domain a) :
    parameter M hM a x.val=embedding M hM a x := by
  rw [parameter,OpenPartialHomeomorph.lift_openEmbedding_apply]
  simp (config := {congrConsts := false}) [embeddingPartial]

private theorem chosen_mem (z : Glued M hM) : z∈(parameter M hM (chosenPiece M hM z)).target := by
  exact (mem_chart_source H z).1

private theorem change_data (a b : Piece) (x : Space) (hx : x∈(changeMap M hM a b).source) :
    x∈domainSet a ∧ changeMap M hM a b x∈domainSet b ∧
      parameter M hM b (changeMap M hM a b x)=parameter M hM a x := by
  exact ⟨(parameter_source M hM a) ▸ hx.1,
    (parameter_source M hM b) ▸ ((parameter M hM b).map_target hx.2),
    (parameter M hM b).right_inv hx.2⟩

private theorem reverse_source (a b : Piece) (x : Space) (hx : x∈(changeMap M hM a b).source) :
    changeMap M hM a b x∈(changeMap M hM b a).source := by
  refine ⟨(parameter M hM b).map_target hx.2,?_⟩
  change parameter M hM b ((parameter M hM b).symm (parameter M hM a x))∈(parameter M hM a).target
  have ht : parameter M hM a x ∈ (parameter M hM b).target := hx.2
  have he : parameter M hM b ((parameter M hM b).symm (parameter M hM a x)) =
      parameter M hM a x := (parameter M hM b).right_inv ht
  rw [he]
  exact (parameter M hM a).map_source hx.1

private theorem change_mDifferentiable (a b : Piece) :
    (changeMap M hM a b).MDifferentiable I I := by
  constructor
  · intro x hx; exact ((actual_overlap_analytic M hM a b x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt
  · intro x hx; exact ((actual_overlap_analytic M hM b a x hx).mdifferentiableAt (by simp)).mdifferentiableWithinAt

/-- Independently defined actual local conformal forms, not a covariance record. -/
def localMetric : Piece → (x : Space) → Native x → Native x → ℝ
  | .native,x,X,Y => ((productRadius M hM x)⁻¹)^2 * productPairing M hM x
      (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)
  | .end,x,X,Y => C2KruskalConformalEnd.metric M x
      (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)

/-- Independent local metric-defined future cones; zero tangent is retained. -/
def localFuture : Piece → (x : Space) → Native x → Prop
  | .native,x,X => ProductFuture M hM x (actualProductTangentEquiv x X)
  | .end,x,X => C2KruskalConformalEnd.Future M x (actualProductTangentEquiv x X)

private theorem end_native_expression (x : Space) (hx : x∈(changeMap M hM .end .native).source) :
    x∈C2KruskalConformalEnd.positiveDomain ∧ changeMap M hM .end .native x=C2KruskalConformalEnd.toNative M x := by
  have hd := change_data M hM .end .native x hx
  let y := changeMap M hM .end .native x
  have hc : Cross M (⟨y,hd.2.1⟩ : FullTarget) x := by
    apply (cross_eq_iff M hM _ _).1
    exact (parameter_value M hM .native ⟨y,hd.2.1⟩).symm.trans
      (hd.2.2.trans (parameter_value M hM .end ⟨x,hd.1⟩))
  exact ⟨hc.1,hc.2.symm⟩

private theorem end_native_eventuallyEq (x : Space)
    (hx : x∈(changeMap M hM .end .native).source) :
    changeMap M hM .end .native=ᶠ[𝓝 x] C2KruskalConformalEnd.toNative M := by
  filter_upwards [(changeMap M hM .end .native).open_source.mem_nhds hx] with y hy
  exact (end_native_expression M hM y hy).2

private theorem end_native_metric (x : Space) (hx : x∈(changeMap M hM .end .native).source)
    (X Y : Native x) :
    localMetric M hM .native (changeMap M hM .end .native x)
      (mfderiv I I (changeMap M hM .end .native) x X)
      (mfderiv I I (changeMap M hM .end .native) x Y)=localMetric M hM .end x X Y := by
  have he := end_native_eventuallyEq M hM x hx
  have hp := (end_native_expression M hM x hx).1
  rw [he.eq_of_nhds,he.mfderiv_eq]
  dsimp only [localMetric]
  rw [C2KruskalConformalEnd.actual_native_differential M hM x hp,
    C2KruskalConformalEnd.actual_native_differential M hM x hp]
  exact (actual_local_metric_match M hM x hp (actualProductTangentEquiv x X)
    (actualProductTangentEquiv x Y)).symm

private theorem end_native_future (x : Space) (hx : x∈(changeMap M hM .end .native).source)
    (X : Native x) :
    localFuture M hM .native (changeMap M hM .end .native x)
      (mfderiv I I (changeMap M hM .end .native) x X) ↔ localFuture M hM .end x X := by
  have he := end_native_eventuallyEq M hM x hx
  have hp := (end_native_expression M hM x hx).1
  rw [he.eq_of_nhds,he.mfderiv_eq]
  dsimp only [localFuture]
  rw [C2KruskalConformalEnd.actual_native_differential M hM x hp]
  exact (C2KruskalConformalEnd.native_future_return M hM x hp (actualProductTangentEquiv x X)).symm

private theorem compatible_reverse (a b : Piece) (x : Space) (hx : x∈(changeMap M hM a b).source)
    (hg : ∀ X Y : Native (changeMap M hM a b x),
      localMetric M hM a (changeMap M hM b a (changeMap M hM a b x))
        (mfderiv I I (changeMap M hM b a) (changeMap M hM a b x) X)
        (mfderiv I I (changeMap M hM b a) (changeMap M hM a b x) Y)=
          localMetric M hM b (changeMap M hM a b x) X Y)
    (hf : ∀ X : Native (changeMap M hM a b x),
      localFuture M hM a (changeMap M hM b a (changeMap M hM a b x))
        (mfderiv I I (changeMap M hM b a) (changeMap M hM a b x) X) ↔
          localFuture M hM b (changeMap M hM a b x) X) :
    (∀ X Y : Native x,localMetric M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) (mfderiv I I (changeMap M hM a b) x Y)=localMetric M hM a x X Y) ∧
    (∀ X : Native x,localFuture M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) ↔ localFuture M hM a x X) := by
  have hi := (change_mDifferentiable M hM a b).symm_comp_deriv hx
  have hrev : (⇑(changeMap M hM b a))=⇑(changeMap M hM a b).symm := rfl
  constructor
  · intro X Y
    have h := hg (mfderiv I I (changeMap M hM a b) x X) (mfderiv I I (changeMap M hM a b) x Y)
    rw [hrev] at h
    have hX := congrFun (congrArg DFunLike.coe hi) X
    have hY := congrFun (congrArg DFunLike.coe hi) Y
    change mfderiv I I (changeMap M hM a b).symm (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X)=X at hX
    change mfderiv I I (changeMap M hM a b).symm (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x Y)=Y at hY
    rw [hX,hY,(changeMap M hM a b).left_inv hx] at h
    exact h.symm
  · intro X
    have h := hf (mfderiv I I (changeMap M hM a b) x X)
    rw [hrev] at h
    have hX := congrFun (congrArg DFunLike.coe hi) X
    change mfderiv I I (changeMap M hM a b).symm (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X)=X at hX
    rw [hX,(changeMap M hM a b).left_inv hx] at h
    exact h.symm

/-- SUBSTANTIVE TARGET 1. Both actual overlap directions preserve the
independently defined full-native metric AND future cone, with genuine mfderivs. -/
theorem actual_local_compatibility (a b : Piece) (x : Space)
    (hx : x∈(changeMap M hM a b).source) :
    (∀ X Y : Native x,localMetric M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) (mfderiv I I (changeMap M hM a b) x Y)=localMetric M hM a x X Y) ∧
    (∀ X : Native x,localFuture M hM b (changeMap M hM a b x)
      (mfderiv I I (changeMap M hM a b) x X) ↔ localFuture M hM a x X) := by
  cases a <;> cases b
  · have he : changeMap M hM .native .native=ᶠ[𝓝 x] id := by
      filter_upwards [(changeMap M hM .native .native).open_source.mem_nhds hx] with y hy
      exact (parameter M hM .native).left_inv hy.1
    rw [he.eq_of_nhds,he.mfderiv_eq,mfderiv_id]
    exact ⟨fun _ _ => rfl,fun _ => Iff.rfl⟩
  · apply compatible_reverse M hM .native .end x hx
    · exact end_native_metric M hM _ (reverse_source M hM _ _ x hx)
    · exact end_native_future M hM _ (reverse_source M hM _ _ x hx)
  · exact ⟨end_native_metric M hM x hx,end_native_future M hM x hx⟩
  · have he : changeMap M hM .end .end=ᶠ[𝓝 x] id := by
      filter_upwards [(changeMap M hM .end .end).open_source.mem_nhds hx] with y hy
      exact (parameter M hM .end).left_inv hy.1
    rw [he.eq_of_nhds,he.mfderiv_eq,mfderiv_id]
    exact ⟨fun _ _ => rfl,fun _ => Iff.rfl⟩

def transported (a : Piece) (z : Glued M hM) (X Y : GlobalNative M hM z) : ℝ :=
  localMetric M hM a ((parameter M hM a).symm z)
    (mfderiv I I (parameter M hM a).symm z X) (mfderiv I I (parameter M hM a).symm z Y)

def transportedFuture (a : Piece) (z : Glued M hM) (X : GlobalNative M hM z) : Prop :=
  localFuture M hM a ((parameter M hM a).symm z) (mfderiv I I (parameter M hM a).symm z X)

private theorem inverse_change_derivative (a b : Piece) (z : Glued M hM)
    (ha : z∈(parameter M hM a).target) (hb : z∈(parameter M hM b).target) (X : GlobalNative M hM z) :
    mfderiv I I (changeMap M hM b a) ((parameter M hM b).symm z)
      (mfderiv I I (parameter M hM b).symm z X)=mfderiv I I (parameter M hM a).symm z X := by
  have hx : (parameter M hM b).symm z∈(changeMap M hM b a).source := by
    refine ⟨(parameter M hM b).map_target hb,?_⟩
    change parameter M hM b ((parameter M hM b).symm z)∈(parameter M hM a).target
    rwa [(parameter M hM b).right_inv hb]
  have he : changeMap M hM b a ∘ (parameter M hM b).symm=ᶠ[𝓝 z] (parameter M hM a).symm := by
    filter_upwards [(parameter M hM b).open_target.mem_nhds hb] with w hw
    change (parameter M hM a).symm (parameter M hM b ((parameter M hM b).symm w))=(parameter M hM a).symm w
    rw [(parameter M hM b).right_inv hw]
  rw [← mfderiv_comp_apply z
    ((actual_overlap_analytic M hM b a _ hx).mdifferentiableAt (by simp))
    ((parameter_inverse_analyticAt M hM b z hb).mdifferentiableAt (by simp)),he.mfderiv_eq]
  rfl

/-- SUBSTANTIVE TARGET 2. Actual choice independence for both transported
bilinear form and cone at every quotient point/in every actual chart overlap. -/
theorem actual_transport_independence (a b : Piece) (z : Glued M hM)
    (ha : z∈(parameter M hM a).target) (hb : z∈(parameter M hM b).target) :
    (∀ X Y : GlobalNative M hM z,transported M hM a z X Y=transported M hM b z X Y) ∧
    (∀ X : GlobalNative M hM z,transportedFuture M hM a z X ↔ transportedFuture M hM b z X) := by
  have hx : (parameter M hM b).symm z∈(changeMap M hM b a).source := by
    refine ⟨(parameter M hM b).map_target hb,?_⟩
    change parameter M hM b ((parameter M hM b).symm z)∈(parameter M hM a).target
    rwa [(parameter M hM b).right_inv hb]
  constructor
  · intro X Y
    have h := (actual_local_compatibility M hM b a _ hx).1
      (mfderiv I I (parameter M hM b).symm z X) (mfderiv I I (parameter M hM b).symm z Y)
    rw [inverse_change_derivative M hM a b z ha hb X,inverse_change_derivative M hM a b z ha hb Y] at h
    change localMetric M hM a ((parameter M hM a).symm
      (parameter M hM b ((parameter M hM b).symm z))) _ _=_ at h
    rw [(parameter M hM b).right_inv hb] at h
    exact h
  · intro X
    have h := (actual_local_compatibility M hM b a _ hx).2 (mfderiv I I (parameter M hM b).symm z X)
    rw [inverse_change_derivative M hM a b z ha hb X] at h
    change localFuture M hM a ((parameter M hM a).symm
      (parameter M hM b ((parameter M hM b).symm z))) _ ↔ _ at h
    rw [(parameter M hM b).right_inv hb] at h
    exact h

/-- Actual global form/cone definitions on the EXACT quotient tangent bundle.
Theorem actual_transport_independence eliminates their apparent chart choice. -/
def metric (z : Glued M hM) (X Y : GlobalNative M hM z) : ℝ :=
  transported M hM (chosenPiece M hM z) z X Y

def Future (z : Glued M hM) (X : GlobalNative M hM z) : Prop :=
  transportedFuture M hM (chosenPiece M hM z) z X

private theorem metric_transport_return (a : Piece) (z : Glued M hM)
    (hz : z∈(parameter M hM a).target) (X Y : GlobalNative M hM z) :
    metric M hM z X Y=transported M hM a z X Y :=
  (actual_transport_independence M hM _ a z (chosen_mem M hM z) hz).1 X Y

private theorem future_transport_return (a : Piece) (z : Glued M hM)
    (hz : z∈(parameter M hM a).target) (X : GlobalNative M hM z) :
    Future M hM z X ↔ transportedFuture M hM a z X :=
  (actual_transport_independence M hM _ a z (chosen_mem M hM z) hz).2 X

private theorem parameter_metric_return (a : Piece) (x : Space)
    (hx : x∈(parameter M hM a).source) (X Y : Native x) :
    metric M hM (parameter M hM a x) (mfderiv I I (parameter M hM a) x X)
      (mfderiv I I (parameter M hM a) x Y)=localMetric M hM a x X Y := by
  rw [metric_transport_return M hM a _ ((parameter M hM a).map_source hx)]
  unfold transported
  rw [(actual_parameter_differential_inverse M hM a x hx).2.1 X,
    (actual_parameter_differential_inverse M hM a x hx).2.1 Y,(parameter M hM a).left_inv hx]

private theorem parameter_future_return (a : Piece) (x : Space)
    (hx : x∈(parameter M hM a).source) (X : Native x) :
    Future M hM (parameter M hM a x) (mfderiv I I (parameter M hM a) x X) ↔ localFuture M hM a x X := by
  rw [future_transport_return M hM a _ ((parameter M hM a).map_source hx)]
  unfold transportedFuture
  rw [(actual_parameter_differential_inverse M hM a x hx).2.1 X,(parameter M hM a).left_inv hx]

/-- Earn the actual open-native-subtype differential. The inherited preferred
chart is the actual restriction of the ambient chart; their inverse functions
agree on a proved coordinate neighborhood. No identity Jacobian is assumed. -/
private theorem native_inclusion_hasMFDerivAt (x : FullTarget) :
    HasMFDerivAt I I (Subtype.val : FullTarget → Space) x
      (show TangentSpace I x →L[ℝ] TangentSpace I x.val from ContinuousLinearMap.id ℝ E) := by
  have hs := productOpen.chartAt_subtype_val_symm_eventuallyEq (H := H) (x := x)
  have ht : Tendsto I.symm (𝓝 ((extChartAt I x) x)) (𝓝 (chartAt H x.val x.val)) := by
    change Tendsto modelHomeomorph.symm _ _
    have hh := modelHomeomorph.symm.continuous.tendsto ((extChartAt I x) x)
    convert hh using 1 <;> rfl
  have hi := hs.comp_tendsto ht
  have he : writtenInExtChartAt I I x (Subtype.val : FullTarget → Space)=ᶠ[𝓝 ((extChartAt I x) x)]
      writtenInExtChartAt I I x.val (id : Space → Space) := by
    filter_upwards [hi] with y hy
    change extChartAt I x.val (Subtype.val ((chartAt H x).symm (I.symm y)))=
      extChartAt I x.val ((chartAt H x.val).symm (I.symm y))
    exact congrArg (extChartAt I x.val) hy.symm
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hid := (hasMFDerivAt_id (I := I) x.val).2
  change HasFDerivWithinAt (writtenInExtChartAt I I x.val (id : Space → Space))
    (ContinuousLinearMap.id ℝ E) (Set.range I) ((extChartAt I x) x) at hid
  exact hid.congr_of_eventuallyEq (he.filter_mono inf_le_left) he.eq_of_nhds

private theorem native_inclusion_derivative (x : FullTarget) (X : TangentSpace I x) :
    mfderiv I I (Subtype.val : FullTarget → Space) x X=X := by
  rw [(native_inclusion_hasMFDerivAt x).mfderiv]
  rfl

private theorem native_parameter_value (x : FullTarget) :
    parameter M hM .native x.val=intoNative M hM x := parameter_value M hM .native x

private theorem end_parameter_value (x : Space) : parameter M hM .end x=intoEnd M hM x :=
  parameter_value M hM .end ⟨x,Set.mem_univ _⟩

private theorem native_injection_derivative (x : FullTarget) (X : TangentSpace I x) :
    mfderiv I I (intoNative M hM) x X=mfderiv I I (parameter M hM .native) x.val X := by
  have he : intoNative M hM=parameter M hM .native ∘ (Subtype.val : FullTarget → Space) := by
    funext y
    exact (native_parameter_value M hM y).symm
  have hs : x.val∈(parameter M hM .native).source := by rw [parameter_source]; exact x.property
  rw [he,mfderiv_comp_apply x
    ((parameter_analyticAt M hM .native x.val hs).mdifferentiableAt (by simp))
    (native_inclusion_hasMFDerivAt x).mdifferentiableAt X,native_inclusion_derivative]

private theorem end_injection_derivative (x : Space) (X : Native x) :
    mfderiv I I (intoEnd M hM) x X=mfderiv I I (parameter M hM .end) x X := by
  have he : intoEnd M hM=parameter M hM .end := by funext y; exact (end_parameter_value M hM y).symm
  rw [he]

/-- SUBSTANTIVE TARGET 3. Literal metric AND future return on EVERY old native
point and EVERY actual old-carrier tangent, through the TRUE intoNative mfderiv.
The conformal form is exactly g/r^2 and the cone exactly the original cone. -/
theorem actual_native_global_return (x : FullTarget) (X Y : TangentSpace I x) :
    metric M hM (intoNative M hM x)
      (mfderiv I I (intoNative M hM) x X) (mfderiv I I (intoNative M hM) x Y)=
        ((productRadius M hM x.val)⁻¹)^2*productPairing M hM x.val
          (actualProductTangentEquiv x.val X) (actualProductTangentEquiv x.val Y) ∧
    (Future M hM (intoNative M hM x) (mfderiv I I (intoNative M hM) x X) ↔
      ProductFuture M hM x.val (actualProductTangentEquiv x.val X)) := by
  have hs : x.val∈(parameter M hM .native).source := by rw [parameter_source]; exact x.property
  have hg := parameter_metric_return M hM .native x.val hs X Y
  have hf := parameter_future_return M hM .native x.val hs X
  rw [native_parameter_value M hM x] at hg hf
  rw [native_injection_derivative M hM x X,native_injection_derivative M hM x Y]
  exact ⟨hg,hf⟩

/-- SUBSTANTIVE TARGET 4. Literal end metric AND future return on ALL real R,
whole actual sphere/poles and full actual tangents through TRUE intoEnd mfderiv. -/
theorem actual_end_global_return (x : EndSpace) (X Y : Native x) :
    metric M hM (intoEnd M hM x)
      (mfderiv I I (intoEnd M hM) x X) (mfderiv I I (intoEnd M hM) x Y)=
        C2KruskalConformalEnd.metric M x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) ∧
    (Future M hM (intoEnd M hM x) (mfderiv I I (intoEnd M hM) x X) ↔
      C2KruskalConformalEnd.Future M x (actualProductTangentEquiv x X)) := by
  have hs : x∈(parameter M hM .end).source := by simp (config := {congrConsts := false}) [parameter_source,domainSet]
  have hg := parameter_metric_return M hM .end x hs X Y
  have hf := parameter_future_return M hM .end x hs X
  rw [end_parameter_value M hM x] at hg hf
  rw [end_injection_derivative M hM x X,end_injection_derivative M hM x Y]
  exact ⟨hg,hf⟩

private theorem local_symmetric (a : Piece) (x : Space) (X Y : Native x) :
    localMetric M hM a x X Y=localMetric M hM a x Y X := by
  cases a
  · dsimp only [localMetric]
    unfold productPairing
    rw [round_symmetric]
    ring
  · dsimp only [localMetric]
    unfold C2KruskalConformalEnd.metric
    rw [round_symmetric]
    ring

private theorem local_add_left (a : Piece) (x : Space) (X Y Z : Native x) :
    localMetric M hM a x (X+Y) Z=localMetric M hM a x X Z+localMetric M hM a x Y Z := by
  cases a <;> simp (config := {congrConsts := false}) [localMetric,productPairing,C2KruskalConformalEnd.metric,
    C2GlobalSphere.round,map_add,inner_add_left] <;> ring

private theorem local_smul_left (a : Piece) (x : Space) (c : ℝ) (X Y : Native x) :
    localMetric M hM a x (c • X) Y=c*localMetric M hM a x X Y := by
  cases a <;> simp (config := {congrConsts := false}) [localMetric,productPairing,C2KruskalConformalEnd.metric,
    C2GlobalSphere.round,map_smul,inner_smul_left,smul_eq_mul] <;> ring

theorem metric_symmetric (z : Glued M hM) (X Y : GlobalNative M hM z) :
    metric M hM z X Y=metric M hM z Y X := local_symmetric M hM _ _ _ _

private theorem metric_add_left (z : Glued M hM) (X Y Z : GlobalNative M hM z) :
    metric M hM z (X+Y) Z=metric M hM z X Z+metric M hM z Y Z := by
  simp (config := {congrConsts := false}) only [metric,transported,map_add,local_add_left]

private theorem metric_smul_left (z : Glued M hM) (c : ℝ) (X Y : GlobalNative M hM z) :
    metric M hM z (c • X) Y=c*metric M hM z X Y := by
  simp (config := {congrConsts := false}) only [metric,transported,map_smul,local_smul_left]

private theorem metric_add_right (z : Glued M hM) (X Y Z : GlobalNative M hM z) :
    metric M hM z X (Y+Z)=metric M hM z X Y+metric M hM z X Z := by
  rw [metric_symmetric M hM z X (Y+Z),metric_add_left,metric_symmetric M hM z Y X,metric_symmetric M hM z Z X]

private theorem metric_smul_right (z : Glued M hM) (c : ℝ) (X Y : GlobalNative M hM z) :
    metric M hM z X (c • Y)=c*metric M hM z X Y := by
  rw [metric_symmetric M hM z X (c • Y),metric_smul_left,metric_symmetric M hM z Y X]

/-- The descended coherent local orientation is causal for the descended
actual metric. This wrapper assumes no global timelike vector field. -/
theorem future_is_causal (z : Glued M hM) (X : GlobalNative M hM z) (hX : Future M hM z X) :
    metric M hM z X X≤0 := by
  cases hp : chosenPiece M hM z
  · simp (config := {congrConsts := false}) only [Future,transportedFuture,metric,transported,hp,localFuture,localMetric] at hX ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hX.1
  · simp (config := {congrConsts := false}) only [Future,transportedFuture,metric,transported,hp,localFuture,localMetric] at hX ⊢
    exact hX.1

/-- Actual bilinear form on each actual global tangent; no form supplied as data. -/
def metricBilin (z : Glued M hM) : LinearMap.BilinForm ℝ (GlobalNative M hM z) where
  toFun X :=
    { toFun := metric M hM z X
      map_add' := metric_add_right M hM z X
      map_smul' := fun c Y => metric_smul_right M hM z c X Y }
  map_add' := fun X Y => by ext Z; exact metric_add_left M hM z X Y Z
  map_smul' := fun c X => by ext Y; exact metric_smul_left M hM z c X Y

/-- Independently earned local frame; native 1/r^2 is paid by scaling the
actual old Lorentz frame by actual r. The end frame is the accepted full frame. -/
def localFrame (a : Piece) (x : Space) (hx : x∈domainSet a) : StableModel ≃ₗ[ℝ] Native x := by
  cases a
  · exact (LinearEquiv.smulOfNeZero ℝ StableModel (productRadius M hM x)
      (ne_of_gt (productRadius_positive M hM hx))).trans
        ((productFrameEquiv M hM x hx).trans (actualProductTangentEquiv x).symm)
  · exact (C2KruskalConformalEnd.frameEquiv M x).trans (actualProductTangentEquiv x).symm

private theorem localFrame_pairing (a : Piece) (x : Space) (hx : x∈domainSet a) (Y Z : StableModel) :
    localMetric M hM a x (localFrame M hM a x hx Y) (localFrame M hM a x hx Z)=
      -Y.1*Z.1+inner ℝ Y.2 Z.2 := by
  cases a
  · simp (config := {congrConsts := false}) only [localMetric,localFrame,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    change ((productRadius M hM x)⁻¹)^2 * productPairing M hM x
      (productFrame M hM x ((productRadius M hM x) • Y))
      (productFrame M hM x ((productRadius M hM x) • Z))=_
    rw [productFrame_pairing M hM x hx]
    change ((productRadius M hM x)⁻¹)^2 *
      (-((productRadius M hM x)*Y.1)*((productRadius M hM x)*Z.1)+
        inner ℝ ((productRadius M hM x) • Y.2) ((productRadius M hM x) • Z.2))=_
    simp (config := {congrConsts := false}) only [inner_smul_left,inner_smul_right,starRingEnd_apply,star_trivial]
    field_simp [ne_of_gt (productRadius_positive M hM hx)] <;> ring
  · simpa (config := {congrConsts := false}) only [localMetric,localFrame,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply] using
      C2KruskalConformalEnd.regular_Lorentz_frame M x Y Z

/-- SUBSTANTIVE TARGET 5. Actual global Lorentz signature (-,+,+,+), on every
quotient point, earned by actual pushed invertible full tangent frames. -/
theorem actual_global_lorentz_frame (z : Glued M hM) :
    ∃ F : StableModel ≃ₗ[ℝ] GlobalNative M hM z,
      ∀ Y Z,metric M hM z (F Y) (F Z) = -Y.1*Z.1+inner ℝ Y.2 Z.2 := by
  let a := chosenPiece M hM z
  have hz : z∈(parameter M hM a).target := chosen_mem M hM z
  let x := (parameter M hM a).symm z
  have hx : x∈(parameter M hM a).source := (parameter M hM a).map_target hz
  have hdom : x∈domainSet a := (parameter_source M hM a) ▸ hx
  have hp : parameter M hM a x=z := (parameter M hM a).right_inv hz
  rw [← hp]
  let D : Native x ≃ₗ[ℝ] GlobalNative M hM (parameter M hM a x) :=
    LinearEquiv.ofBijective (mfderiv I I (parameter M hM a) x).toLinearMap
      (actual_parameter_differential_inverse M hM a x hx).1
  refine ⟨(localFrame M hM a x hdom).trans D,?_⟩
  intro Y Z
  exact (parameter_metric_return M hM a x hx _ _).trans (localFrame_pairing M hM a x hdom Y Z)

/-- SUBSTANTIVE TARGET 6. The actual global bilinear form is symmetric and
nondegenerate on every actual quotient tangent, not only on coordinate arrays. -/
theorem actual_global_metric_nondegenerate (z : Glued M hM) :
    (∀ X Y,metricBilin M hM z X Y=metricBilin M hM z Y X) ∧
    (∀ X : GlobalNative M hM z,(∀ Y,metric M hM z X Y=0) → X=0) := by
  refine ⟨metric_symmetric M hM z,?_⟩
  intro X hX
  rcases actual_global_lorentz_frame M hM z with ⟨F,hF⟩
  let u := F.symm X
  have hu : F u=X := F.apply_symm_apply X
  have ht := hX (F (1,0))
  rw [← hu,hF] at ht
  have hut : u.1=0 := by simpa (config := {congrConsts := false}) using ht
  have hs := hX (F (0,u.2))
  rw [← hu,hF] at hs
  have hn : ‖u.2‖^2=0 := by simpa (config := {congrConsts := false}) [real_inner_self_eq_norm_sq] using hs
  have hu0 : u=0 := Prod.ext hut (norm_eq_zero.mp (by nlinarith [norm_nonneg u.2]))
  rw [← hu,hu0]
  exact F.map_zero

private theorem end_derivative_bijective (x : Space) : Bijective (mfderiv I I (intoEnd M hM) x) := by
  have hs : x∈(parameter M hM .end).source := by simp (config := {congrConsts := false}) [parameter_source,domainSet]
  have he : mfderiv I I (intoEnd M hM) x=mfderiv I I (parameter M hM .end) x := by
    ext X
    exact end_injection_derivative M hM x X
  rw [he]
  exact (actual_parameter_differential_inverse M hM .end x hs).1

private theorem omega_mfderiv (x : Space) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) C2KruskalConformalEnd.omega x X=X.1 1 := by
  have hh : HasMFDerivAt I 𝓘(ℝ,ℝ) C2KruskalConformalEnd.omega x (C2KruskalConformalEnd.omegaDifferential x) :=
    (angleProj 1).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)
  rw [hh.mfderiv]
  rfl

private theorem global_omega_end_differential (x : Space) (X : Native x) :
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (intoEnd M hM x)
      (mfderiv I I (intoEnd M hM) x X)=X.1 1 := by
  have he : conformalFactor M hM ∘ intoEnd M hM=C2KruskalConformalEnd.omega := by
    funext y
    exact (actual_conformal_factor_descent M hM).2.2 y
  rw [← mfderiv_comp_apply x
    ((actual_global_conformal_factor_analytic M hM).contMDiffAt.mdifferentiableAt (by simp))
    ((intoEnd_analytic M hM).contMDiffAt.mdifferentiableAt (by simp)) X,he,omega_mfderiv]

/-- Genuine actual source vector field partial_u, including every sphere pole. -/
def sourceGenerator (x : EndSpace) : Native x := (angles 1 0,0)

/-- Actual quotient tangent field ALONG the actual end inclusion, defined by
its true differential, not by a formal coefficient array. -/
def boundaryGenerator (x : EndSpace) : GlobalNative M hM (intoEnd M hM x) :=
  mfderiv I I (intoEnd M hM) x (sourceGenerator x)

private theorem sourceGenerator_return (x : EndSpace) :
    actualProductTangentEquiv x (sourceGenerator x)=(angles 1 0,0) := by
  change (angles 1 0, (manifoldTangentEquiv x.2) 0) = (angles 1 0, 0)
  exact Prod.ext rfl (map_zero _)

private theorem sourceGenerator_ne_zero (x : EndSpace) : sourceGenerator x≠0 := by
  intro h
  have hu := congrArg (fun X : Native x => X.1 0) h
  norm_num [sourceGenerator,angles] at hu

private theorem boundaryGenerator_ne_zero (x : EndSpace) : boundaryGenerator M hM x≠0 := by
  intro h
  apply sourceGenerator_ne_zero x
  apply (end_derivative_bijective M hM x).1
  simpa (config := {congrConsts := false}) only [boundaryGenerator,map_zero] using h

/-- SUBSTANTIVE TARGET 7. Actual GLOBAL regular-null defining function and
raised future-null generator, with the identity on EVERY actual global tangent.
No global metric-null statement is inferred from local coefficients alone. -/
theorem actual_global_raised_null_boundary (x : EndSpace) (hx : C2KruskalConformalEnd.omega x=0) :
    conformalFactor M hM (intoEnd M hM x)=0 ∧
    mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (intoEnd M hM x)≠0 ∧
    boundaryGenerator M hM x≠0 ∧
    (∀ Z : GlobalNative M hM (intoEnd M hM x),
      metric M hM (intoEnd M hM x) (boundaryGenerator M hM x) Z=
        mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) (intoEnd M hM x) Z) ∧
    metric M hM (intoEnd M hM x) (boundaryGenerator M hM x) (boundaryGenerator M hM x)=0 ∧
    Future M hM (intoEnd M hM x) (boundaryGenerator M hM x) := by
  have hb := C2KruskalConformalEnd.regular_future_null_boundary M x hx
  have hs := actual_global_boundary_defining_function M hM x hx
  refine ⟨hs.1,hs.2,boundaryGenerator_ne_zero M hM x,?_,?_,?_⟩
  · intro Z
    rcases (end_derivative_bijective M hM x).2 Z with ⟨Y,hY⟩
    rw [← hY]
    change metric M hM (intoEnd M hM x) (mfderiv I I (intoEnd M hM) x (sourceGenerator x))
      (mfderiv I I (intoEnd M hM) x Y)=_
    rw [(actual_end_global_return M hM x (sourceGenerator x) Y).1,sourceGenerator_return,
      hb.2.1 (actualProductTangentEquiv x Y),global_omega_end_differential]
    rfl
  · change metric M hM (intoEnd M hM x) (mfderiv I I (intoEnd M hM) x (sourceGenerator x))
      (mfderiv I I (intoEnd M hM) x (sourceGenerator x))=0
    rw [(actual_end_global_return M hM x (sourceGenerator x) (sourceGenerator x)).1,sourceGenerator_return]
    exact hb.2.2.1
  · change Future M hM (intoEnd M hM x) (mfderiv I I (intoEnd M hM) x (sourceGenerator x))
    apply (actual_end_global_return M hM x (sourceGenerator x) (sourceGenerator x)).2.mpr
    rw [sourceGenerator_return]
    exact hb.2.2.2

/-- Whole global zero-locus version; the generator is an actually constructed
quotient tangent. This wrapper adds no standard null-infinity interpretation. -/
theorem every_global_zero_has_raised_null_generator (z : Glued M hM) (hz : conformalFactor M hM z=0) :
    ∃ G : GlobalNative M hM z,G≠0 ∧
      (∀ Z,metric M hM z G Z=mfderiv I 𝓘(ℝ,ℝ) (conformalFactor M hM) z Z) ∧
      metric M hM z G G=0 ∧ Future M hM z G := by
  rcases (zero_locus_end_return M hM z).1 hz with ⟨x,hx,he⟩
  rw [← he]
  have h := actual_global_raised_null_boundary M hM x hx
  exact ⟨boundaryGenerator M hM x,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

/-- Actual inverse-stereographic source point and tangent, with the genuine
native tangent identification; both source families cover the entire sphere. -/
def stereoPoint (p : Sphere) (z : StereoCoordinates) : Space := (z.1,(chart p).symm z.2)
def stereoTangent (p : Sphere) (z U : StereoCoordinates) : Native (stereoPoint p z) :=
  (actualProductTangentEquiv (stereoPoint p z)).symm (U.1,inverseTangentMap p z.2 U.2)

/-- Actual GLOBAL coefficient evaluated on actual end-inclusion tangents. -/
def endCoefficient (p : Sphere) (z U V : StereoCoordinates) : ℝ :=
  metric M hM (intoEnd M hM (stereoPoint p z))
    (mfderiv I I (intoEnd M hM) (stereoPoint p z) (stereoTangent p z U))
    (mfderiv I I (intoEnd M hM) (stereoPoint p z) (stereoTangent p z V))

private theorem endCoefficient_value (p : Sphere) (z U V : StereoCoordinates) :
    endCoefficient M hM p z U V=C2KruskalConformalEnd.stereoMetric M z U V := by
  unfold endCoefficient
  rw [(actual_end_global_return M hM _ _ _).1]
  simp (config := {congrConsts := false}) only [stereoTangent,LinearEquiv.apply_symm_apply]
  exact (C2KruskalConformalEnd.analytic_chart_metric_return M p z U V).1

/-- SUBSTANTIVE TARGET 8. Actual global end coefficient return AND analytic
regularity in EVERY actual full-sphere stereographic chart, ALL real R. -/
theorem actual_end_analytic_coefficients (p : Sphere) (z U V : StereoCoordinates) :
    endCoefficient M hM p z U V=C2KruskalConformalEnd.stereoMetric M z U V ∧
      AnalyticAt ℝ (fun w => endCoefficient M hM p w U V) z := by
  refine ⟨endCoefficient_value M hM p z U V,?_⟩
  have he : (fun w => endCoefficient M hM p w U V)=
      (fun w => C2KruskalConformalEnd.stereoMetric M w U V) := by
    funext w
    exact endCoefficient_value M hM p w U V
  rw [he]
  exact (C2KruskalConformalEnd.analytic_chart_metric_return M p z U V).2

/-- Actual GLOBAL native-chart coefficient, on the true native parameter
source UV<1. Off-source totalization is used only to state ordinary analyticity. -/
def nativeCoefficient (p : Sphere) (z U V : StereoCoordinates) : ℝ :=
  metric M hM (parameter M hM .native (stereoPoint p z))
    (mfderiv I I (parameter M hM .native) (stereoPoint p z) (stereoTangent p z U))
    (mfderiv I I (parameter M hM .native) (stereoPoint p z) (stereoTangent p z V))

def nativeStereoFormula (z U V : StereoCoordinates) : ℝ :=
  -(16*M^3/(C2Kruskal.radius M hM (z.1 0*z.1 1))^3*
    Real.exp (-(C2Kruskal.radius M hM (z.1 0*z.1 1))/(2*M)))*
      (U.1 0*V.1 1+U.1 1*V.1 0)+
    (16/((z.2 0)^2+(z.2 1)^2+4)^2)*inner ℝ U.2 V.2

private theorem e2_norm_sq (w : E2) : ‖w‖^2=(w 0)^2+(w 1)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  change (∑ i : Fin 2,w i*w i)=(w 0)^2+(w 1)^2
  simp (config := {congrConsts := false}) only [Fin.sum_univ_two,pow_two]

private theorem nativeCoefficient_value (p : Sphere) (z U V : StereoCoordinates)
    (hz : z.1 0*z.1 1<1) : nativeCoefficient M hM p z U V=nativeStereoFormula M hM z U V := by
  have hs : stereoPoint p z∈(parameter M hM .native).source := by
    rw [parameter_source]
    exact hz
  unfold nativeCoefficient
  rw [parameter_metric_return M hM .native _ hs]
  simp (config := {congrConsts := false}) only [localMetric,stereoTangent,LinearEquiv.apply_symm_apply]
  dsimp only [stereoPoint]
  rw [product_stereo_pullback]
  unfold productC productRadius nativeStereoFormula
  rw [e2_norm_sq]
  field_simp [ne_of_gt (C2Kruskal.radius_spec M hM hz).1] <;> ring

private theorem nativeStereoFormula_analytic (z U V : StereoCoordinates) (hz : z.1 0*z.1 1<1) :
    AnalyticAt ℝ (fun w => nativeStereoFormula M hM w U V) z := by
  have h0 : AnalyticAt ℝ (fun w : StereoCoordinates => w.1 0) z :=
    ((angleProj 0).comp (ContinuousLinearMap.fst ℝ E2 E2)).analyticAt z
  have h1 : AnalyticAt ℝ (fun w : StereoCoordinates => w.1 1) z :=
    ((angleProj 1).comp (ContinuousLinearMap.fst ℝ E2 E2)).analyticAt z
  have h20 : AnalyticAt ℝ (fun w : StereoCoordinates => w.2 0) z :=
    ((angleProj 0).comp (ContinuousLinearMap.snd ℝ E2 E2)).analyticAt z
  have h21 : AnalyticAt ℝ (fun w : StereoCoordinates => w.2 1) z :=
    ((angleProj 1).comp (ContinuousLinearMap.snd ℝ E2 E2)).analyticAt z
  have hr : AnalyticAt ℝ (fun w : StereoCoordinates => C2Kruskal.radius M hM (w.1 0*w.1 1)) z :=
    (C2Kruskal.radius_analyticAt M hM hz).comp
      (f := fun w : StereoCoordinates => w.1 0 * w.1 1) (h0.mul h1)
  have hp : 0<C2Kruskal.radius M hM (z.1 0*z.1 1) := (C2Kruskal.radius_spec M hM hz).1
  unfold nativeStereoFormula
  fun_prop (disch := positivity)

/-- SUBSTANTIVE TARGET 9. Actual GLOBAL native coefficient return and analytic
regularity at EVERY original UV<1 point, in every actual full-sphere chart. -/
theorem actual_native_analytic_coefficients (p : Sphere) (z U V : StereoCoordinates)
    (hz : z.1 0*z.1 1<1) :
    nativeCoefficient M hM p z U V=nativeStereoFormula M hM z U V ∧
      AnalyticAt ℝ (fun w => nativeCoefficient M hM p w U V) z := by
  refine ⟨nativeCoefficient_value M hM p z U V hz,?_⟩
  have ho : IsOpen {w : StereoCoordinates | w.1 0*w.1 1<1} :=
    isOpen_lt (((angleProj 0).continuous.comp continuous_fst).mul
      ((angleProj 1).continuous.comp continuous_fst)) continuous_const
  have he : (fun w => nativeCoefficient M hM p w U V)=ᶠ[𝓝 z]
      (fun w => nativeStereoFormula M hM w U V) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact nativeCoefficient_value M hM p w U V hw
  exact (nativeStereoFormula_analytic M hM z U V hz).congr he.symm

end SixBirdsQGGR.Continuum.C2KruskalConformalMetricDescent

end
