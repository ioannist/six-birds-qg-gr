import SixBirdsQGGR.Continuum.KerrAttachedMetric
import SixBirdsQGGR.Continuum.KerrEquatorialDerivativeBridges
import SixBirdsQGGR.Continuum.KerrNativeEulerCoordinates
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
P5187 SOURCE ONLY, original V2.C2.FAMILY. The actual native metric's
musical inverse and its actual coordinate Christoffel-vector lift.
Derivative26 is accepted P5182; native Euler44 is accepted P5186. This
consumer is uncompiled. No local field connection, intrinsic Riemann tensor,
coordinate naturality, or maximality is claimed. Root owns qualification.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology Manifold Classical
namespace SixBirdsQGGR.Continuum.C2KerrNativeMusicalChristoffel
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates
open C2KerrRingCurvature C2KerrEquatorialDerivativeBridges
abbrev E4 := C2KerrRingCurvature.Coord
variable (P : C2KerrCornerAttachment.Parameters)

/-- Both separation directions are derived from the ACCEPTED actual native
metric's nondegeneracy and symmetry. Positivity is not used. -/
theorem nativeMetric_nondegenerate (z : Attached P) :
    (metricBilin P z).Nondegenerate := by
  constructor
  · intro X hX
    exact metric_nondegenerate P z X hX
  · intro X hX
    apply metric_nondegenerate P z X
    intro Y
    rw [metric_symmetric P z X Y]
    exact hX Y

noncomputable def nativeFlat (z : Attached P) :
    GlobalNative P z ≃ₗ[ℝ] Module.Dual ℝ (GlobalNative P z) := by
  letI : FiniteDimensional ℝ (GlobalNative P z) := by
    change FiniteDimensional ℝ (E2 × E2)
    infer_instance
  exact (metricBilin P z).toDual (nativeMetric_nondegenerate P z)

noncomputable def nativeSharp (z : Attached P) :
    Module.Dual ℝ (GlobalNative P z) ≃ₗ[ℝ] GlobalNative P z :=
  (nativeFlat P z).symm

theorem nativeFlat_pairing (z : Attached P) (X Y : GlobalNative P z) :
    nativeFlat P z X Y=metric P z X Y := rfl

theorem nativeSharp_pairing (z : Attached P)
    (omega : Module.Dual ℝ (GlobalNative P z)) (Y : GlobalNative P z) :
    metric P z (nativeSharp P z omega) Y=omega Y := by
  change nativeFlat P z ((nativeFlat P z).symm omega) Y=omega Y
  rw [LinearEquiv.apply_symm_apply]

theorem native_pairing_ext (z : Attached P) (X Y : GlobalNative P z)
    (h : ∀ Z,metric P z X Z=metric P z Y Z) : X=Y := by
  apply (nativeFlat P z).injective
  ext Z
  exact h Z

theorem nativeSharp_unique (z : Attached P)
    (omega : Module.Dual ℝ (GlobalNative P z)) (X : GlobalNative P z)
    (hX : ∀ Y,metric P z X Y=omega Y) : X=nativeSharp P z omega := by
  apply native_pairing_ext P z
  intro Y
  rw [hX Y,nativeSharp_pairing]

theorem native_covector_has_unique_metric_lift (z : Attached P)
    (omega : Module.Dual ℝ (GlobalNative P z)) :
    ∃! X : GlobalNative P z,∀ Y,metric P z X Y=omega Y := by
  refine ⟨nativeSharp P z omega,nativeSharp_pairing P z omega,?_⟩
  intro X hX
  exact nativeSharp_unique P z omega X hX

/-- Actual derivative of the earned Euler parameter, not a supplied frame. -/
noncomputable def attachedDerivativeEquiv (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) :
    E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x) := by
  letI : FiniteDimensional ℝ (TangentSpace CoordinateModel x) := by
    change FiniteDimensional ℝ E4
    infer_instance
  letI : FiniteDimensional ℝ (GlobalNative P (attachedEuler P c x)) := by
    change FiniteDimensional ℝ (E2 × E2)
    infer_instance
  exact (LinearEquiv.ofBijective
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) x).toLinearMap
    (attachedEuler_derivative_bijective P c x hx hθ)).toContinuousLinearEquiv

theorem attachedDerivativeEquiv_apply (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (u : E4) :
    attachedDerivativeEquiv P c x hx hθ u=
      mfderiv CoordinateModel NativeModel (attachedEuler P c) x u := rfl

def dotCovector (h : E4) : Module.Dual ℝ E4 where
  toFun u := ∑ i,h i*u i
  map_add' := by
    intro u v
    simp (config := {congrConsts := false}) only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro b u
    change (∑ i,h i*(b*u i))=b*(∑ i,h i*u i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

noncomputable def pushCovector (z : Attached P)
    (E : E4 ≃L[ℝ] GlobalNative P z) (h : E4) : Module.Dual ℝ (GlobalNative P z) :=
  (dotCovector h).comp E.symm.toLinearEquiv.toLinearMap

theorem nativeSharp_pushCovector_pairing (z : Attached P)
    (E : E4 ≃L[ℝ] GlobalNative P z) (h u : E4) :
    metric P z (nativeSharp P z (pushCovector P z E h)) (E u)=∑ i,h i*u i := by
  rw [nativeSharp_pairing]
  change dotCovector h (E.symm (E u))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

/-- First-kind coefficients of the ORIGINAL actual coordinate derivatives.
This definition does not import an assumed connection or curvature formula. -/
def actualFirstKind (s M a : ℝ) (x : E4) (e b d : Fin 4) : ℝ :=
  (actualFirstJet s M a x b e d+actualFirstJet s M a x d e b-
    actualFirstJet s M a x e b d)/2

theorem fullMetric_symmetric (s M a : ℝ) (x : E4) (i j : Fin 4) :
    fullMetric s M a x i j=fullMetric s M a x j i := by
  fin_cases i <;> fin_cases j <;> simp (config := {congrConsts := false}) [fullMetric]

theorem actualFirstJet_symmetric (s M a : ℝ) (x : E4) (k i j : Fin 4) :
    actualFirstJet s M a x k i j=actualFirstJet s M a x k j i := by
  have hf : (fun y => fullMetric s M a y i j)=(fun y => fullMetric s M a y j i) :=
    funext (fun y => fullMetric_symmetric s M a y i j)
  dsimp only [actualFirstJet]
  rw [hf]

theorem actualFirstKind_symmetric (s M a : ℝ) (x : E4) (e b d : Fin 4) :
    actualFirstKind s M a x e b d=actualFirstKind s M a x e d b := by
  unfold actualFirstKind
  rw [actualFirstJet_symmetric s M a x e b d]
  ring

theorem actualFirstKind_metric_identity (s M a : ℝ) (x : E4) (e b d : Fin 4) :
    actualFirstKind s M a x e b d+actualFirstKind s M a x d b e=
      actualFirstJet s M a x b e d := by
  unfold actualFirstKind
  rw [actualFirstJet_symmetric s M a x b d e,
    actualFirstJet_symmetric s M a x e d b,
    actualFirstJet_symmetric s M a x d b e]
  ring

noncomputable def nativeChristoffel (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (b d : Fin 4) :
    GlobalNative P (attachedEuler P c x) :=
  nativeSharp P (attachedEuler P c x)
    (pushCovector P (attachedEuler P c x) (attachedDerivativeEquiv P c x hx hθ)
      (fun e => actualFirstKind (chartSign c) P.M P.a x e b d))

theorem nativeChristoffel_pairing (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (b d : Fin 4) (u : E4) :
    metric P (attachedEuler P c x) (nativeChristoffel P c x hx hθ b d)
      (attachedDerivativeEquiv P c x hx hθ u)=
        ∑ e,actualFirstKind (chartSign c) P.M P.a x e b d*u e :=
  nativeSharp_pushCovector_pairing P _ _ _ u

theorem nativeChristoffel_pair_basis (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (e b d : Fin 4) :
    metric P (attachedEuler P c x) (nativeChristoffel P c x hx hθ b d)
      (attachedDerivativeEquiv P c x hx hθ (coordinateVector e))=
        actualFirstKind (chartSign c) P.M P.a x e b d := by
  rw [nativeChristoffel_pairing]
  simp (config := {congrConsts := false}) [coordinateVector,mul_ite]

theorem nativeChristoffel_unique (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (b d : Fin 4)
    (X : GlobalNative P (attachedEuler P c x))
    (hX : ∀ u,metric P (attachedEuler P c x) X (attachedDerivativeEquiv P c x hx hθ u)=
      ∑ e,actualFirstKind (chartSign c) P.M P.a x e b d*u e) :
    X=nativeChristoffel P c x hx hθ b d := by
  apply native_pairing_ext P _
  intro Z
  obtain ⟨u,rfl⟩ := (attachedDerivativeEquiv P c x hx hθ).surjective Z
  rw [hX u,nativeChristoffel_pairing]

/-- Coordinate-frame torsion coefficient identity, not yet torsion-freeness
of a globally assembled vector-field connection. -/
theorem nativeChristoffel_symmetric (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (b d : Fin 4) :
    nativeChristoffel P c x hx hθ b d=nativeChristoffel P c x hx hθ d b := by
  apply nativeChristoffel_unique P c x hx hθ d b
  intro u
  rw [nativeChristoffel_pairing]
  apply Finset.sum_congr rfl
  intro e he
  rw [actualFirstKind_symmetric]

/-- Actual native frame-pair metric function on the full coordinate domain. -/
noncomputable def framePair (c : Chart) (i j : Fin 4) (y : E4) : ℝ :=
  metric P (attachedEuler P c y)
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) y (coordinateVector i))
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) y (coordinateVector j))

/-- The first-kind input is earned from derivatives of the ACTUAL native
frame metric on a whole regular neighborhood, not just pointwise pairing. -/
theorem framePair_coordinateD (c : Chart) (x : E4) (hx : x∈eulerRegularSet P)
    (k i j : Fin 4) :
    coordinateD (framePair P c i j) x k=actualFirstJet (chartSign c) P.M P.a x k i j := by
  have hn : ∀ᶠ y in 𝓝 x,y∈eulerRegularSet P := (eulerRegularSet_open P).mem_nhds hx
  have hup : Tendsto (Function.update x k) (𝓝 (x k)) (𝓝 x) := by
    simpa (config := {congrConsts := false}) only [Function.update_eq_self] using
      (hasDerivAt_update x k (x k)).continuousAt.tendsto
  have heq : (fun z : ℝ => framePair P c i j (Function.update x k z))=ᶠ[𝓝 (x k)]
      (fun z : ℝ => fullMetric (chartSign c) P.M P.a (Function.update x k z) i j) := by
    filter_upwards [hup.eventually hn] with z hz
    exact attachedEuler_fullMetric_entry P c (Function.update x k z) hz i j
  exact heq.deriv_eq

theorem nativeChristoffel_frame_metric_identity (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) (e b d : Fin 4) :
    metric P (attachedEuler P c x) (nativeChristoffel P c x hx hθ b d)
        (attachedDerivativeEquiv P c x hx hθ (coordinateVector e))+
      metric P (attachedEuler P c x) (attachedDerivativeEquiv P c x hx hθ (coordinateVector d))
        (nativeChristoffel P c x hx hθ b e)=coordinateD (framePair P c e d) x b := by
  rw [metric_symmetric P _ (attachedDerivativeEquiv P c x hx hθ (coordinateVector d))
      (nativeChristoffel P c x hx hθ b e),
    nativeChristoffel_pair_basis,nativeChristoffel_pair_basis,framePair_coordinateD P c x hx]
  exact actualFirstKind_metric_identity (chartSign c) P.M P.a x e b d

theorem equator_regular (t r phi : ℝ) (hr : r≠0) :
    equatorPoint t r phi∈eulerRegularSet P :=
  eulerRegular_of_radius_ne_zero P _ (by simpa (config := {congrConsts := false}) [equatorPoint] using hr)
theorem equator_nonpolar (t r phi : ℝ) : Real.sin ((equatorPoint t r phi) 2)≠0 := by
  simp (config := {congrConsts := false}) [equatorPoint]

noncomputable def equatorDerivativeEquiv (c : Chart) (t r phi : ℝ) (hr : r≠0) :
    E4 ≃L[ℝ] GlobalNative P (attachedEuler P c (equatorPoint t r phi)) :=
  attachedDerivativeEquiv P c _ (equator_regular P t r phi hr) (equator_nonpolar t r phi)

/-- The explicit equatorial inverse really performs metric raising in the
ACTUAL native tangent fiber, against every coordinate/native tangent test. -/
theorem equator_raised_pairing (c : Chart) (t r phi : ℝ) (hr : r≠0) (h u : E4) :
    metric P (attachedEuler P c (equatorPoint t r phi))
      (equatorDerivativeEquiv P c t r phi hr
        (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r) h))
      (equatorDerivativeEquiv P c t r phi hr u)=∑ i,h i*u i := by
  rw [metric_symmetric]
  change metric P (attachedEuler P c (equatorPoint t r phi))
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) (equatorPoint t r phi) u)
    (mfderiv CoordinateModel NativeModel (attachedEuler P c) (equatorPoint t r phi)
      (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r) h))=_
  rw [attachedEuler_fullMetric_return P c _ _ _ (equator_regular P t r phi hr),
    fullMetric_at_equator (chartSign c) P.M P.a t r phi hr]
  calc
    _=∑ i,u i*(Matrix.mulVec (equatorMetric (chartSign c) P.M P.a r)
        (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r) h)) i := by
      apply Finset.sum_congr rfl
      intro i hi
      change (∑ j,equatorMetric (chartSign c) P.M P.a r i j*u i*
          (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r) h) j)=
        u i*(∑ j,equatorMetric (chartSign c) P.M P.a r i j*
          (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r) h) j)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _=∑ i,u i*h i := by
      rw [Matrix.mulVec_mulVec,equatorMetric_mul_inverse (chartSign c) P.M P.a r
        (chartSign_square c) hr,Matrix.one_mulVec]
    _=∑ i,h i*u i := by
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem equator_nativeSharp_return (c : Chart) (t r phi : ℝ) (hr : r≠0) (h : E4) :
    nativeSharp P (attachedEuler P c (equatorPoint t r phi))
      (pushCovector P _ (equatorDerivativeEquiv P c t r phi hr) h)=
        equatorDerivativeEquiv P c t r phi hr
          (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r) h) := by
  apply native_pairing_ext P _
  intro Z
  obtain ⟨u,rfl⟩ := (equatorDerivativeEquiv P c t r phi hr).surjective Z
  rw [nativeSharp_pushCovector_pairing,equator_raised_pairing]

theorem actualFirstKind_at_equator (s M a t r phi : ℝ) (hr : r≠0) (e b d : Fin 4) :
    actualFirstKind s M a (equatorPoint t r phi) e b d=christoffelFirst s M a r e b d := by
  simp (config := {congrConsts := false}) only [actualFirstKind,christoffelFirst,actualFirstJet_at_equator s M a t r phi hr]

/-- The precise next connection input: actual native metric-derived
Christoffel vectors equal the coordinate-raised, genuinely differentiated
first-kind coefficients, for arbitrary real r!=0 and every full4D index. -/
theorem nativeChristoffel_at_equator (c : Chart) (t r phi : ℝ) (hr : r≠0) (b d : Fin 4) :
    nativeChristoffel P c (equatorPoint t r phi) (equator_regular P t r phi hr)
      (equator_nonpolar t r phi) b d=
        equatorDerivativeEquiv P c t r phi hr
          (Matrix.mulVec (equatorInverse (chartSign c) P.M P.a r)
            (fun e => christoffelFirst (chartSign c) P.M P.a r e b d)) := by
  have hL : (fun e => actualFirstKind (chartSign c) P.M P.a (equatorPoint t r phi) e b d)=
      (fun e => christoffelFirst (chartSign c) P.M P.a r e b d) :=
    funext (fun e => actualFirstKind_at_equator (chartSign c) P.M P.a t r phi hr e b d)
  unfold nativeChristoffel
  rw [hL]
  exact equator_nativeSharp_return P c t r phi hr _

end SixBirdsQGGR.Continuum.C2KerrNativeMusicalChristoffel
end
