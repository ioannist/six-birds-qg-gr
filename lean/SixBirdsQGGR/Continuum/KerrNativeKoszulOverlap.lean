import SixBirdsQGGR.Continuum.KerrNativeFieldMetricCompatibility
import SixBirdsQGGR.Continuum.KerrNativeConnectionVariation

/-! P5204 SOURCE ONLY, original V2.C2.FAMILY. Operator-free native Koszul
pairing, actual C1 test-field applicability for EVERY native tangent, and
actual point/EF overlap uniqueness. Metric25 is accepted P5202; local26,
musical24, Euler44/derivative26 stand. P5200 variation is SOURCE ONLY pending
root acceptance. No compiler/checker/generator or review run here.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrNativeKoszulOverlap
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrNativeMusicalChristoffel
open C2KerrNativeLocalConnection C2KerrNativeFieldMetricCompatibility C2KerrNativeConnectionVariation
variable (P : C2KerrCornerAttachment.Parameters)

/-- Only the actual native scalar derivative of the literal metric pairing.
No covariant derivative operator occurs in this definition. -/
noncomputable def pairDerivative (z : Attached P) (U V W : Field P) : ℝ :=
  mfderiv NativeModel 𝓘(ℝ,ℝ) (fun q => metric P q (V q) (W q)) z (U z)

/-- Operator-free intrinsic right side: actual native scalar derivatives,
actual native Lie brackets, and the actual native metric only. -/
noncomputable def nativeKoszulRHS (z : Attached P) (U V W : Field P) : ℝ :=
  pairDerivative P z U V W+pairDerivative P z V W U-pairDerivative P z W U V-
    metric P z (U z) (VectorField.mlieBracket NativeModel V W z)+
    metric P z (V z) (VectorField.mlieBracket NativeModel W U z)+
    metric P z (W z) (VectorField.mlieBracket NativeModel U V z)

theorem native_metric_sub_right (z : Attached P) (X Y Z : GlobalNative P z) :
    metric P z X (Y-Z)=metric P z X Y-metric P z X Z :=
  (metricBilin P z X).map_sub Y Z

/-- The actual operator satisfies the invariant native Koszul identity,
derived from ACCEPTED arbitrary-field metric compatibility and native
Lie-bracket torsion. All three fields are arbitrary native C1 sections. -/
theorem localCovariant_Koszul (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x))
    (hW : FieldC1At P W (attachedEuler P c x)) :
    2*metric P (attachedEuler P c x) (localCovariant P c x hx hθ U V) (W (attachedEuler P c x))=
      nativeKoszulRHS P (attachedEuler P c x) U V W := by
  have hM₁ := localCovariant_metric_compatible P c x hx hθ U V W hV hW
  have hM₂ := localCovariant_metric_compatible P c x hx hθ V W U hW hU
  have hM₃ := localCovariant_metric_compatible P c x hx hθ W U V hU hV
  have hT₁ := localCovariant_torsion P c x hx hθ V W hV hW
  have hT₂ := localCovariant_torsion P c x hx hθ W U hW hU
  have hT₃ := localCovariant_torsion P c x hx hθ U V hU hV
  unfold nativeKoszulRHS pairDerivative
  rw [hM₁,hM₂,hM₃,←hT₁,←hT₂,←hT₃,
    native_metric_sub_right,native_metric_sub_right,native_metric_sub_right]
  simp (config := {congrConsts := false}) only [
    metric_symmetric P _ (V (attachedEuler P c x)) (localCovariant P c x hx hθ U W),
    metric_symmetric P _ (W (attachedEuler P c x)) (localCovariant P c x hx hθ V U),
    metric_symmetric P _ (U (attachedEuler P c x)) (localCovariant P c x hx hθ W V),
    metric_symmetric P _ (U (attachedEuler P c x)) (localCovariant P c x hx hθ V W),
    metric_symmetric P _ (V (attachedEuler P c x)) (localCovariant P c x hx hθ W U),
    metric_symmetric P _ (W (attachedEuler P c x)) (localCovariant P c x hx hθ U V)]
  ring

theorem localNativeCovariant_Koszul_center (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V W : Field P)
    (hU : FieldC1At P U (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x))
    (hW : FieldC1At P W (attachedEuler P c x)) :
    2*metric P (attachedEuler P c x)
      (localNativeCovariant P c x hθ U V (attachedEuler P c x)) (W (attachedEuler P c x))=
        nativeKoszulRHS P (attachedEuler P c x) U V W := by
  rw [localNativeCovariant_center P c x hx hθ]
  exact localCovariant_Koszul P c x hx hθ U V W hU hV hW

/-- Construct an ACTUAL native test field with any prescribed native value.
This is P5200's actual inversePush of a constant coordinate field, not an
assumed spanning family and not a constant native component alias. -/
noncomputable def nativeTestField (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (Z : GlobalNative P (attachedEuler P c x)) : Field P :=
  inversePush P c x hθ (fun _ => (attachedDerivativeEquiv P c x hx hθ).symm Z)

theorem nativeTestField_C1 (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (Z : GlobalNative P (attachedEuler P c x)) :
    FieldC1At P (nativeTestField P c x hx hθ Z) (attachedEuler P c x) :=
  inversePush_contMDiffAt P c x hx hθ (1:WithTop ℕ∞) (by simp)
    (fun _ => (attachedDerivativeEquiv P c x hx hθ).symm Z) contDiffAt_const

theorem nativeTestField_value (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (Z : GlobalNative P (attachedEuler P c x)) :
    nativeTestField P c x hx hθ Z (attachedEuler P c x)=Z := by
  change (mfderiv NativeModel CoordinateModel (attachedEulerInverse P c x hθ)
      (attachedEuler P c x)).inverse ((attachedDerivativeEquiv P c x hx hθ).symm Z)=Z
  rw [inverse_mfderiv_center P c x hx hθ,ContinuousLinearMap.inverse_equiv]
  simpa (config := {congrConsts := false}) only [ContinuousLinearEquiv.symm_symm] using
    (attachedDerivativeEquiv P c x hx hθ).apply_symm_apply Z

/-- EVERY genuine native tangent is attained by an earned C1 native section.
The locality/regularity witness is constructed, not an applicability premise. -/
theorem exists_native_C1_test (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (Z : GlobalNative P (attachedEuler P c x)) :
    ∃ W : Field P,FieldC1At P W (attachedEuler P c x) ∧ W (attachedEuler P c x)=Z :=
  ⟨nativeTestField P c x hx hθ Z,nativeTestField_C1 P c x hx hθ Z,
    nativeTestField_value P c x hx hθ Z⟩

/-- Constructed existence AND pointwise uniqueness of the Koszul vector.
The candidate condition here is the theorem's conclusion, not an input
record supplying an actual connection/compatibility/overlap endpoint. -/
theorem exists_unique_native_Koszul_vector (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (U V : Field P)
    (hU : FieldC1At P U (attachedEuler P c x))
    (hV : FieldC1At P V (attachedEuler P c x)) :
    ∃! X : GlobalNative P (attachedEuler P c x),∀ W : Field P,
      FieldC1At P W (attachedEuler P c x) →
      2*metric P (attachedEuler P c x) X (W (attachedEuler P c x))=
        nativeKoszulRHS P (attachedEuler P c x) U V W := by
  refine ⟨localCovariant P c x hx hθ U V,?_,?_⟩
  · intro W hW
    exact localCovariant_Koszul P c x hx hθ U V W hU hV hW
  · intro X hX
    apply native_pairing_ext P (attachedEuler P c x)
    intro Z
    obtain ⟨W,hW,hWZ⟩ := exists_native_C1_test P c x hx hθ Z
    have h₁ := hX W hW
    have h₂ := localCovariant_Koszul P c x hx hθ U V W hU hV hW
    rw [hWZ] at h₁ h₂
    linarith

/-- Existing ACTUAL native operators at a common actual native point agree
for arbitrary native C1 U,V. No coordinate coefficient comparison or
overlap-compatibility field is a premise. -/
theorem localNativeCovariant_EF_overlap (z : Attached P) (c d : Chart) (x y : E4)
    (hx : x∈eulerRegularSet P) (hy : y∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) (hψ : Real.sin (y 2)≠0)
    (hcx : attachedEuler P c x=z) (hdy : attachedEuler P d y=z) (U V : Field P)
    (hU : FieldC1At P U z) (hV : FieldC1At P V z) :
    localNativeCovariant P c x hθ U V z=localNativeCovariant P d y hψ U V z := by
  cases hcx
  apply native_pairing_ext P (attachedEuler P c x)
  intro Z
  obtain ⟨W,hW,hWZ⟩ := exists_native_C1_test P c x hx hθ Z
  have hUy : FieldC1At P U (attachedEuler P d y) := by rw [hdy]; exact hU
  have hVy : FieldC1At P V (attachedEuler P d y) := by rw [hdy]; exact hV
  have hWy : FieldC1At P W (attachedEuler P d y) := by rw [hdy]; exact hW
  have h₁ := localNativeCovariant_Koszul_center P c x hx hθ U V W hU hV hW
  have h₂ := localNativeCovariant_Koszul_center P d y hy hψ U V W hUy hVy hWy
  rw [hdy] at h₂
  rw [hWZ] at h₁ h₂
  linarith

/-- Direct overlap return for the existing localCovariant outputs, with
their native tangent fibers transported to the SAME actual point z. -/
theorem localCovariant_EF_overlap (z : Attached P) (c d : Chart) (x y : E4)
    (hx : x∈eulerRegularSet P) (hy : y∈eulerRegularSet P)
    (hθ : Real.sin (x 2)≠0) (hψ : Real.sin (y 2)≠0)
    (hcx : attachedEuler P c x=z) (hdy : attachedEuler P d y=z) (U V : Field P)
    (hU : FieldC1At P U z) (hV : FieldC1At P V z) :
    (show GlobalNative P z from hcx ▸ localCovariant P c x hx hθ U V)=
      (show GlobalNative P z from hdy ▸ localCovariant P d y hy hψ U V) := by
  have hL : (hcx ▸ localCovariant P c x hx hθ U V)=localNativeCovariant P c x hθ U V z := by
    cases hcx
    exact (localNativeCovariant_center P c x hx hθ U V).symm
  have hR : (hdy ▸ localCovariant P d y hy hψ U V)=localNativeCovariant P d y hψ U V z := by
    cases hdy
    exact (localNativeCovariant_center P d y hy hψ U V).symm
  rw [hL,hR]
  exact localNativeCovariant_EF_overlap P z c d x y hx hy hθ hψ hcx hdy U V hU hV

end SixBirdsQGGR.Continuum.C2KerrNativeKoszulOverlap
end
