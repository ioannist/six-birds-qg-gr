import SixBirdsQGGR.Continuum.KerrGlobalConnectionGluing
import SixBirdsQGGR.Continuum.KerrNativeRiemannReturn
import Mathlib.Geometry.Manifold.VectorBundle.SmoothSection

/-! P5232 SOURCE ONLY, original V2.C2.FAMILY. Literal GLOBAL native
curvature of the actual globalCovariant. The fixed-anchor EF return is
proved on a GENUINE NEIGHBORHOOD, with actual inner C1 applicability.
P5219 is an UNACCEPTED source dependency pending root qualification.
P5222 all-chart47 and P5218 local nativeRiemann32 are accepted parents.
No compiler/checker/generator/scratch/review/subagent was run. No scalar
contraction, global multilinear tensor/naturality/extension claim is made.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function IsManifold
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrGlobalNativeCurvature
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
open C2KerrGlobalConnectionGluing C2KerrNativeRiemannReturn
variable (P : C2KerrCornerAttachment.Parameters)

/-- Exact convention R(U,V)W. The definition contains only the actual
GLOBAL native operator and the actual native Lie bracket. -/
noncomputable def globalRiemann (U V W : Field P) : Field P := fun z =>
  globalCovariant P U (globalCovariant P V W) z-
    globalCovariant P V (globalCovariant P U W) z-
    globalCovariant P (VectorField.mlieBracket ProductModel U V) W z

/-- Earned C1 of the actual GLOBAL inner section, at EVERY native point.
The outer derivative is therefore applied to a genuine C1 native field. -/
theorem inner_global_section_C1 (z : Attached P) (V W : Field P)
    (hV : FieldC1At P V z)
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P))) z) :
    FieldC1At P (globalCovariant P V W) z :=
  globalCovariant_contMDiffAt P z 1 V W hV hW

theorem inner_global_section_C1_neighborhood (z : Attached P) (V W : Field P)
    (hV : FieldC1At P V z)
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P))) z) :
    ∀ᶠ q in 𝓝 z,FieldC1At P (globalCovariant P V W) q :=
  (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp (inner_global_section_C1 P z V W hV hW)

/-- The already accepted fixed-anchor EF native operator respects actual
native section germs. Its guarded inverse is used only when it really
maps back to the same point; the local derivative then sees a whole germ. -/
theorem EF_localNativeCovariant_germ (c : Chart) (x₀ : E4)
    (hθ₀ : Real.sin (x₀ 2)≠0) (z : Attached P) (U U' V V' : Field P)
    (hU : U=ᶠ[𝓝 z]U') (hV : V=ᶠ[𝓝 z]V') :
    C2KerrNativeLocalConnection.localNativeCovariant P c x₀ hθ₀ U V z=
      C2KerrNativeLocalConnection.localNativeCovariant P c x₀ hθ₀ U' V' z := by
  let y := attachedEulerInverse P c x₀ hθ₀ z
  change (if h : y∈eulerRegularSet P ∧ Real.sin (y 2)≠0 ∧ attachedEuler P c y=z then
    h.2.2 ▸ C2KerrNativeLocalConnection.localCovariant P c y h.1 h.2.1 U V else 0)=
    (if h : y∈eulerRegularSet P ∧ Real.sin (y 2)≠0 ∧ attachedEuler P c y=z then
    h.2.2 ▸ C2KerrNativeLocalConnection.localCovariant P c y h.1 h.2.1 U' V' else 0)
  by_cases h : y∈eulerRegularSet P ∧ Real.sin (y 2)≠0 ∧ attachedEuler P c y=z
  · rw [dif_pos h,dif_pos h]
    have hUy : U=ᶠ[𝓝 (attachedEuler P c y)]U' := by rw [h.2.2]; exact hU
    have hVy : V=ᶠ[𝓝 (attachedEuler P c y)]V' := by rw [h.2.2]; exact hV
    have he := C2KerrNativeLocalConnection.localCovariant_germ P c y h.1 h.2.1 U U' V V' hUy hVy
    exact congrArg (fun X : GlobalNative P (attachedEuler P c y) =>
      (show GlobalNative P z from h.2.2 ▸ X)) he
  · rw [dif_neg h,dif_neg h]

theorem EF_localNativeCovariant_eventuallyEq (c : Chart) (x₀ : E4)
    (hθ₀ : Real.sin (x₀ 2)≠0) (z : Attached P) (U U' V V' : Field P)
    (hU : U=ᶠ[𝓝 z]U') (hV : V=ᶠ[𝓝 z]V') :
    C2KerrNativeLocalConnection.localNativeCovariant P c x₀ hθ₀ U V=ᶠ[𝓝 z]
      C2KerrNativeLocalConnection.localNativeCovariant P c x₀ hθ₀ U' V' := by
  filter_upwards [hU.eventuallyEq_nhds,hV.eventuallyEq_nhds] with q hqU hqV
  exact EF_localNativeCovariant_germ P c x₀ hθ₀ q U U' V V' hqU hqV

/-- Nested derivative return on a GENUINE fixed-anchor neighborhood.
The inner global section is C1 by actual output regularity, and equality
of inner sections is used as a germ before taking any outer derivative. -/
theorem iterated_global_eventuallyEq_EF (c : Chart) (x₀ : E4)
    (hx₀ : x₀∈eulerRegularSet P) (hθ₀ : Real.sin (x₀ 2)≠0) (U V W : Field P)
    (hV : FieldC1At P V (attachedEuler P c x₀))
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P))) (attachedEuler P c x₀)) :
    globalCovariant P U (globalCovariant P V W)=ᶠ[𝓝 (attachedEuler P c x₀)]
      C2KerrNativeLocalConnection.localNativeCovariant P c x₀ hθ₀ U
        (C2KerrNativeLocalConnection.localNativeCovariant P c x₀ hθ₀ V W) := by
  have hW₁ : FieldC1At P W (attachedEuler P c x₀) := hW.of_le (by norm_num)
  have hI := inner_global_section_C1 P (attachedEuler P c x₀) V W hV hW
  have houter := globalCovariant_eventuallyEq_EF P c x₀ hx₀ hθ₀ U (globalCovariant P V W) hI
  have hinner := globalCovariant_eventuallyEq_EF P c x₀ hx₀ hθ₀ V W hW₁
  exact houter.trans (EF_localNativeCovariant_eventuallyEq P c x₀ hθ₀ _ U U
    (globalCovariant P V W) (C2KerrNativeLocalConnection.localNativeCovariant P c x₀ hθ₀ V W)
    (Filter.EventuallyEq.refl _ _) hinner)

/-- The literal global curvature equals the SAME accepted nativeRiemann
section on a fixed actual native EF neighborhood. No center-only equality
is differentiated. Orders: U,V C1; W C2; no C3 premise is needed here. -/
theorem globalRiemann_eventuallyEq_nativeRiemann (c : Chart) (x₀ : E4)
    (hx₀ : x₀∈eulerRegularSet P) (hθ₀ : Real.sin (x₀ 2)≠0) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x₀))
    (hV : FieldC1At P V (attachedEuler P c x₀))
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P))) (attachedEuler P c x₀)) :
    globalRiemann P U V W=ᶠ[𝓝 (attachedEuler P c x₀)]nativeRiemann P c x₀ hθ₀ U V W := by
  have hW₁ : FieldC1At P W (attachedEuler P c x₀) := hW.of_le (by norm_num)
  have h₁ := iterated_global_eventuallyEq_EF P c x₀ hx₀ hθ₀ U V W hV hW
  have h₂ := iterated_global_eventuallyEq_EF P c x₀ hx₀ hθ₀ V U W hU hW
  have h₃ := globalCovariant_eventuallyEq_EF P c x₀ hx₀ hθ₀
    (VectorField.mlieBracket ProductModel U V) W hW₁
  filter_upwards [h₁,h₂,h₃] with q hq₁ hq₂ hq₃
  dsimp only [globalRiemann,nativeRiemann]
  simp (config := {congrConsts := false}) only [hq₁,hq₂,hq₃]

theorem globalRiemann_EF_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x))
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P))) (attachedEuler P c x)) :
    globalRiemann P U V W (attachedEuler P c x)=nativeRiemann P c x hθ U V W (attachedEuler P c x) :=
  (globalRiemann_eventuallyEq_nativeRiemann P c x hx hθ U V W hU hV hW).eq_of_nhds

/-- Global-to-actual-local coordinate return, using the accepted native
Riemann theorem only AFTER the global/native section-germ bridge. -/
theorem globalRiemann_EF_coordinate_return (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x))
    (hW : ContMDiffAt ProductModel ProductModel.tangent 2
      (fun q => (W q : TangentBundle ProductModel (Attached P))) (attachedEuler P c x)) :
    globalRiemann P U V W (attachedEuler P c x)=
      attachedDerivativeEquiv P c x hx hθ
        (coordinateCurvature P c (C2KerrNativeLocalConnection.pulled P c U)
          (C2KerrNativeLocalConnection.pulled P c V) (C2KerrNativeLocalConnection.pulled P c W) x) := by
  rw [globalRiemann_EF_return P c x hx hθ U V W hU hV hW]
  exact nativeRiemann_coordinate_return P c x hx hθ U V W hU hV

/-- Native output SECTION order law at every actual native point. U,V
need C^(n+1), W C^(n+2). In particular C1,C1,C2 give C0 curvature and
C2,C2,C3 give C1 curvature. This is not a tensor-field regularity claim. -/
theorem globalRiemann_contMDiffAt (z : Attached P) (n : ℕ) (U V W : Field P)
    (hU : ContMDiffAt ProductModel ProductModel.tangent (n+1:ℕ)
      (fun q => (U q : TangentBundle ProductModel (Attached P))) z)
    (hV : ContMDiffAt ProductModel ProductModel.tangent (n+1:ℕ)
      (fun q => (V q : TangentBundle ProductModel (Attached P))) z)
    (hW : ContMDiffAt ProductModel ProductModel.tangent (n+2:ℕ)
      (fun q => (W q : TangentBundle ProductModel (Attached P))) z) :
    ContMDiffAt ProductModel ProductModel.tangent n
      (fun q => (globalRiemann P U V W q : TangentBundle ProductModel (Attached P))) z := by
  have hUn : ContMDiffAt ProductModel ProductModel.tangent n
      (fun q => (U q : TangentBundle ProductModel (Attached P))) z :=
    hU.of_le (by exact_mod_cast Nat.le_succ n)
  have hVn : ContMDiffAt ProductModel ProductModel.tangent n
      (fun q => (V q : TangentBundle ProductModel (Attached P))) z :=
    hV.of_le (by exact_mod_cast Nat.le_succ n)
  have hW₁ : ContMDiffAt ProductModel ProductModel.tangent (n+1:ℕ)
      (fun q => (W q : TangentBundle ProductModel (Attached P))) z :=
    hW.of_le (by exact_mod_cast Nat.le_succ (n+1))
  have hVW : ContMDiffAt ProductModel ProductModel.tangent (n+1:ℕ)
      (fun q => (globalCovariant P V W q : TangentBundle ProductModel (Attached P))) z :=
    globalCovariant_contMDiffAt P z (n+1) V W hV hW
  have hUW : ContMDiffAt ProductModel ProductModel.tangent (n+1:ℕ)
      (fun q => (globalCovariant P U W q : TangentBundle ProductModel (Attached P))) z :=
    globalCovariant_contMDiffAt P z (n+1) U W hU hW
  have h₁ := globalCovariant_contMDiffAt P z n U (globalCovariant P V W) hUn hVW
  have h₂ := globalCovariant_contMDiffAt P z n V (globalCovariant P U W) hVn hUW
  have hB : ContMDiffAt ProductModel ProductModel.tangent n
      (fun q => (VectorField.mlieBracket ProductModel U V q : TangentBundle ProductModel (Attached P))) z :=
    hU.mlieBracket_vectorField (m := (n:ℕ∞)) hV (by simp)
  have h₃ := globalCovariant_contMDiffAt P z n (VectorField.mlieBracket ProductModel U V) W hB hW₁
  exact (h₁.sub_section h₂).sub_section h₃

theorem globalRiemann_smoothAt (z : Attached P) (U V W : Field P)
    (hU : ContMDiffAt ProductModel ProductModel.tangent ∞
      (fun q => (U q : TangentBundle ProductModel (Attached P))) z)
    (hV : ContMDiffAt ProductModel ProductModel.tangent ∞
      (fun q => (V q : TangentBundle ProductModel (Attached P))) z)
    (hW : ContMDiffAt ProductModel ProductModel.tangent ∞
      (fun q => (W q : TangentBundle ProductModel (Attached P))) z) :
    ContMDiffAt ProductModel ProductModel.tangent ∞
      (fun q => (globalRiemann P U V W q : TangentBundle ProductModel (Attached P))) z := by
  apply contMDiffAt_infty.mpr
  intro n
  exact globalRiemann_contMDiffAt P z n U V W
    (hU.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (n+1))) (hV.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (n+1))) (hW.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl (n+2)))

/-- Actual all-chart native test sections are regular to EVERY finite
order. The field is the actual forward-chart mpullback of a constant, not
a constant native component alias. The actual inverse differential is used. -/
theorem nativeTestField_contMDiffAt (a : Piece) (p : Sphere) (u : E4)
    (hu : u∈(C2KerrAllChartLocalConnection.allChart P a p).target)
    (Z : GlobalNative P (C2KerrAllChartLocalConnection.allParameter P a p u)) (n : ℕ) :
    ContMDiffAt ProductModel ProductModel.tangent n
      (fun q => (C2KerrAllChartLocalConnection.nativeTestField P a p u hu Z q :
        TangentBundle ProductModel (Attached P))) (C2KerrAllChartLocalConnection.allParameter P a p u) := by
  have hq : C2KerrAllChartLocalConnection.allParameter P a p u∈
      (C2KerrAllChartLocalConnection.allChart P a p).source := by
    simpa (config := {congrConsts := false}) only [C2KerrAllChartLocalConnection.allChart_inverse] using
      (C2KerrAllChartLocalConnection.allChart P a p).map_target hu
  have hi : (mfderiv ProductModel CoordinateModel (C2KerrAllChartLocalConnection.allChart P a p)
      (C2KerrAllChartLocalConnection.allParameter P a p u)).IsInvertible :=
    ⟨(C2KerrAllChartLocalConnection.allDerivativeEquiv P a p u hu).symm,
      (C2KerrAllChartLocalConnection.allChart_derivative_return P a p u hu).symm⟩
  have hc : ContMDiffAt CoordinateModel CoordinateModel.tangent n
      (fun v => (⟨v,(C2KerrAllChartLocalConnection.allDerivativeEquiv P a p u hu).symm Z⟩ :
        TangentBundle CoordinateModel E4))
      (C2KerrAllChartLocalConnection.allChart P a p (C2KerrAllChartLocalConnection.allParameter P a p u)) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hc.mpullback_vectorField_preimage
    (C2KerrAllChartLocalConnection.allChart_analyticAt P a p _ hq) hi (by simp)

/-- All-point/every-tangent applicability, including every corner sphere
and pole. This earns smooth test extensions, NOT extension-independence
or a multilinear tensor endpoint. -/
theorem exists_native_smooth_test (z : Attached P) (Z : GlobalNative P z) :
    ∃ T : Field P,T z=Z ∧ ContMDiffAt ProductModel ProductModel.tangent ∞
      (fun q => (T q : TangentBundle ProductModel (Attached P))) z := by
  obtain ⟨a,p,u,hu,hz⟩ := C2KerrAllChartLocalConnection.all_point_parameter_cover P z
  subst z
  refine ⟨C2KerrAllChartLocalConnection.nativeTestField P a p u hu Z,?_,?_⟩
  · exact C2KerrAllChartLocalConnection.nativeTestField_value P a p u hu Z
  · exact contMDiffAt_infty.mpr (fun n => nativeTestField_contMDiffAt P a p u hu Z n)

/-- Every triple of genuine native tangents is attained by actual smooth
native sections, whose literal global curvature is itself smooth at the
point. No equality between different extensions is asserted here. -/
theorem globalRiemann_every_tangent_applicability (z : Attached P) (X Y Z : GlobalNative P z) :
    ∃ U V W : Field P,U z=X ∧ V z=Y ∧ W z=Z ∧
      ContMDiffAt ProductModel ProductModel.tangent ∞
        (fun q => (U q : TangentBundle ProductModel (Attached P))) z ∧
      ContMDiffAt ProductModel ProductModel.tangent ∞
        (fun q => (V q : TangentBundle ProductModel (Attached P))) z ∧
      ContMDiffAt ProductModel ProductModel.tangent ∞
        (fun q => (W q : TangentBundle ProductModel (Attached P))) z ∧
      ContMDiffAt ProductModel ProductModel.tangent ∞
        (fun q => (globalRiemann P U V W q : TangentBundle ProductModel (Attached P))) z := by
  obtain ⟨U,hUX,hU⟩ := exists_native_smooth_test P z X
  obtain ⟨V,hVY,hV⟩ := exists_native_smooth_test P z Y
  obtain ⟨W,hWZ,hW⟩ := exists_native_smooth_test P z Z
  exact ⟨U,V,W,hUX,hVY,hWZ,hU,hV,hW,globalRiemann_smoothAt P z U V W hU hV hW⟩

/-- The global actual native VECTOR curvature returns to the SAME earned
equatorial 4D jet, using smooth actual native frame fields. No scalar
contraction or frame independence is claimed by this return. -/
theorem globalRiemann_at_equator (c : Chart) (t r phi : ℝ) (hr : r≠0) (b k l : Fin 4) :
    globalRiemann P
      (nativeFrame P c (C2KerrRingCurvature.equatorPoint t r phi) (equator_nonpolar t r phi) k)
      (nativeFrame P c (C2KerrRingCurvature.equatorPoint t r phi) (equator_nonpolar t r phi) l)
      (nativeFrame P c (C2KerrRingCurvature.equatorPoint t r phi) (equator_nonpolar t r phi) b)
      (attachedEuler P c (C2KerrRingCurvature.equatorPoint t r phi))=
      equatorDerivativeEquiv P c t r phi hr
        (Matrix.mulVec (C2KerrRingCurvature.equatorInverse (chartSign c) P.M P.a r)
          (fun i => C2KerrRingCurvature.jetRiemann (chartSign c) P.M P.a r i b k l)) := by
  rw [globalRiemann_EF_return P c _ (equator_regular P t r phi hr) (equator_nonpolar t r phi) _ _ _
    (nativeFrame_C1 P c _ (equator_regular P t r phi hr) (equator_nonpolar t r phi) k)
    (nativeFrame_C1 P c _ (equator_regular P t r phi hr) (equator_nonpolar t r phi) l)
    (nativeFrame_contMDiffAt P c _ (equator_regular P t r phi hr) (equator_nonpolar t r phi) b 2)]
  exact nativeRiemann_at_equator P c t r phi hr b k l

end SixBirdsQGGR.Continuum.C2KerrGlobalNativeCurvature
end
