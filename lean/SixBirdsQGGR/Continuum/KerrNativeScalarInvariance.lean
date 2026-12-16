import SixBirdsQGGR.Continuum.KerrNativeCurvatureTensoriality
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Fintype.BigOperators

/-!
P5231 SOURCE ONLY, original V2.C2.FAMILY. P5220 tensoriality remains a
SOURCE-ONLY parent until root acceptance; P5218 native curvature is accepted.
Define a native scalar by actual curvature, actual nativeSharp and an
algebraically selected native basis. Prove independence from EVERY finite
basis, then its genuine full four-index readout in every native frame.
No Euler-frame number defines this scalar. No compiler/checker/generator
ran; root owns qualification. Global gluing/naturality remain downstream.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Module
open scoped BigOperators Topology Manifold ContDiff Classical
namespace SixBirdsQGGR.Continuum.C2KerrNativeScalarInvariance
open C2GlobalSphere C2KerrCornerAttachment C2CarterRegularEF.Patches
open C2KerrAttachedMetric C2KerrNativeEulerCoordinates C2KerrRingCurvature
open C2KerrNativeMusicalChristoffel C2KerrNativeLocalConnection
open C2KerrNativeConnectionVariation C2KerrNativeFieldMetricCompatibility
open C2KerrFullTensorContraction C2KerrNativeRiemannReturn
open C2KerrNativeCurvatureTensoriality

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One-leg dual resolution. This is an actual equality of covectors,
earned by testing the finite basis decomposition of every vector. -/
theorem raised_dual_resolution (S : Module.Dual ℝ V →ₗ[ℝ] V)
    (b : Basis ι ℝ V) (omega : Module.Dual ℝ V) :
    (∑ i,omega (b i) • S (b.coord i))=S omega := by
  simp_rw (config := {congrConsts := false}) [←map_smul]
  rw [←map_sum,b.sum_dual_apply_smul_coord]

/-- Simultaneous finite-sum expansion is obtained from the library's
proved repeated multilinearity, not by enumerating coordinate cases. -/
theorem multilinear_basis_resolution (R : MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ)
    (b : Basis ι ℝ V) (v : Fin 4 → V) :
    R v=∑ p : Fin 4 → ι,(∏ k : Fin 4,b.coord (p k) (v k))*R (fun k => b (p k)) := by
  have hv : v=fun k => ∑ i,b.coord i (v k) • b i := by
    funext k
    exact (b.sum_repr (v k)).symm
  calc
    R v=R (fun k => ∑ i,b.coord i (v k) • b i) := congrArg R hv
    _=_ := by
      rw [R.map_sum]
      apply Finset.sum_congr rfl
      intro p hp
      simpa (config := {congrConsts := false}) only [smul_eq_mul] using
        R.map_smul_univ (fun k => b.coord (p k) (v k)) (fun k => b (p k))

theorem multilinear_raised_resolution (R : MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ)
    (S : Module.Dual ℝ V →ₗ[ℝ] V) (b : Basis ι ℝ V)
    (omega : Fin 4 → Module.Dual ℝ V) :
    R (fun k => S (omega k))=∑ p : Fin 4 → ι,
      (∏ k : Fin 4,omega k (b (p k)))*R (fun k => S (b.coord (p k))) := by
  have hv : (fun k => S (omega k))=
      (fun k => ∑ i,omega k (b i) • S (b.coord i)) := by
    funext k
    exact (raised_dual_resolution S b (omega k)).symm
  rw [hv,R.map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simpa (config := {congrConsts := false}) only [smul_eq_mul] using
    R.map_smul_univ (fun k => omega k (b (p k))) (fun k => S (b.coord (p k)))

/-- A contraction of the ACTUAL four-form with four actual musical
raisings. The arbitrary basis here is an ordinary finite vector-space
basis; no coordinate metric, Euler frame or desired scalar is involved. -/
noncomputable def contractionInBasis
    (R : MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ)
    (S : Module.Dual ℝ V →ₗ[ℝ] V) (b : Basis ι ℝ V) : ℝ :=
  ∑ p : Fin 4 → ι,R (fun k => b (p k))*R (fun k => S (b.coord (p k)))

/-- Exact finite-basis independence. The sum interchange and dual
resolution replace all four raised legs at once without a 4^8 expansion.
No metric positivity, basis transition or invariance assumption is used. -/
theorem contractionInBasis_eq
    (R : MultilinearMap ℝ (fun _ : Fin 4 => V) ℝ)
    (S : Module.Dual ℝ V →ₗ[ℝ] V) (b : Basis ι ℝ V) (d : Basis κ ℝ V) :
    contractionInBasis R S b=contractionInBasis R S d := by
  unfold contractionInBasis
  calc
    _=∑ p : Fin 4 → ι,∑ q : Fin 4 → κ,
        ((∏ k : Fin 4,d.coord (q k) (b (p k)))*R (fun k => d (q k)))*
          R (fun k => S (b.coord (p k))) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [multilinear_basis_resolution R d (fun k => b (p k)),Finset.sum_mul]
    _=∑ q : Fin 4 → κ,∑ p : Fin 4 → ι,
        R (fun k => d (q k))*
          ((∏ k : Fin 4,d.coord (q k) (b (p k)))*R (fun k => S (b.coord (p k)))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q hq
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _=∑ q : Fin 4 → κ,R (fun k => d (q k))*R (fun k => S (d.coord (q k))) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [←Finset.mul_sum,←multilinear_raised_resolution R S b (fun k => d.coord (q k))]
end

/-- Function indices to four independent sums, with a proved bijection.
This reorders a finite family; it does not enumerate scalar components. -/
def fourIndexEquiv (ι : Type*) : (Fin 4 → ι) ≃ ι × (ι × (ι × ι)) where
  toFun p := (p 0,p 1,p 2,p 3)
  invFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv p := by ext k; fin_cases k <;> rfl
  right_inv p := by rcases p with ⟨i,j,k,l⟩; rfl

theorem map_four {α β : Type*} (f : α → β) (a b c d : α) :
    (fun k : Fin 4 => f (![a,b,c,d] k))=![f a,f b,f c,f d] := by
  ext k
  fin_cases k <;> rfl

theorem sum_four_indices {ι : Type*} [Fintype ι] (f : (Fin 4 → ι) → ℝ) :
    (∑ p : Fin 4 → ι,f p)=∑ i,∑ j,∑ k,∑ l,f ![i,j,k,l] := by
  calc
    _=∑ q : ι × (ι × (ι × ι)),f ((fourIndexEquiv ι).symm q) :=
      Fintype.sum_equiv (fourIndexEquiv ι) _ _ (fun p => by simp)
    _=_ := by
      simp (config := {congrConsts := false}) only [Fintype.sum_prod_type] <;> rfl

theorem multilinear_coordinate_four
    (T : MultilinearMap ℝ (fun _ : Fin 4 => E4) ℝ) (u v w z : E4) :
    T ![u,v,w,z]=∑ a,∑ b,∑ c,∑ d,
      (u a*v b*w c*z d)*T ![coordinateVector a,coordinateVector b,
        coordinateVector c,coordinateVector d] := by
  have h : ![u,v,w,z]=fun k => ∑ i,(![u,v,w,z] k) i • coordinateVector i := by
    funext k
    exact (coordinateVector_sum _).symm
  rw [h,T.map_sum,sum_four_indices]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  rw [T.map_smul_univ,map_four coordinateVector a b c d]
  simp (config := {congrConsts := false}) [Fin.prod_univ_succ,smul_eq_mul,mul_assoc]

variable (P : C2KerrCornerAttachment.Parameters)

/-- An algebraically chosen native tangent basis. This uses neither the
Euler parameter/differential nor the already calculated scalar number. -/
noncomputable def canonicalNativeBasis (z : Attached P) :
    Basis (Fin (Module.finrank ℝ (GlobalNative P z))) ℝ (GlobalNative P z) := by
  letI : FiniteDimensional ℝ (GlobalNative P z) := by
    change FiniteDimensional ℝ (E2 × E2)
    infer_instance
  exact Module.finBasis ℝ (GlobalNative P z)

/-- Actual native contraction scalar. Basis independence is proved below;
the definition uses actual curvature and the actual native metric inverse,
not a preferred Euler-frame scalar or the value48*M²/r⁶. -/
noncomputable def nativeScalar (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0) : ℝ :=
  contractionInBasis (nativeLoweredTensor P c x hx hθ)
    (nativeSharp P (attachedEuler P c x)).toLinearMap
    (canonicalNativeBasis P (attachedEuler P c x))

noncomputable def nativeFrameBasis (c : Chart) (x : E4)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) :
    Basis (Fin 4) ℝ (GlobalNative P (attachedEuler P c x)) :=
  Basis.ofEquivFun F.symm.toLinearEquiv

theorem nativeFrameBasis_apply (c : Chart) (x : E4)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) (i : Fin 4) :
    nativeFrameBasis P c x F i=F (coordinateVector i) := by
  have he : Pi.single i (1:ℝ)=coordinateVector i := by
    ext j
    dsimp only [coordinateVector]
    by_cases hj : j=i <;> simp (config := {congrConsts := false}) [Pi.single_apply,hj]
  change Basis.ofEquivFun F.symm.toLinearEquiv i=_
  rw [Basis.coe_ofEquivFun]
  change F (Pi.single i (1:ℝ))=_
  rw [he]

theorem nativeFrameBasis_coord (c : Chart) (x : E4)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) (i : Fin 4)
    (Z : GlobalNative P (attachedEuler P c x)) :
    (nativeFrameBasis P c x F).coord i Z=F.symm Z i := rfl

/-- The matrix is the actual nativeSharp in the actual full frame. Its
row i lists the coordinates of the metric-dual of coordinate covector i. -/
noncomputable def inverseInFrame (c : Chart) (x : E4)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) : Mat := fun i a =>
  F.symm (nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord i)) a

noncomputable def coefficientsInFrame (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) : Tensor4 := fun i j k l =>
  nativeLoweredTensor P c x hx hθ
    ![F (coordinateVector i),F (coordinateVector j),F (coordinateVector k),F (coordinateVector l)]

/-- Genuine full four-index contraction in EVERY full native frame.
No invariance, metric inverse or tensor transformation premise is supplied. -/
noncomputable def fullContractionInFrame (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) : ℝ :=
  let R := coefficientsInFrame P c x hx hθ F
  ∑ i,∑ j,∑ k,∑ l,R i j k l*raiseFour (inverseInFrame P c x F) R i j k l

theorem inverseInFrame_native_pairing (c : Chart) (x : E4)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) (i : Fin 4) (u : E4) :
    metric P (attachedEuler P c x) (F (inverseInFrame P c x F i)) (F u)=u i := by
  unfold inverseInFrame
  rw [ContinuousLinearEquiv.apply_symm_apply,nativeSharp_pairing,nativeFrameBasis_coord,
    ContinuousLinearEquiv.symm_apply_apply]

theorem raised_component_in_frame (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) (i j k l : Fin 4) :
    nativeLoweredTensor P c x hx hθ
      ![nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord i),
        nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord j),
        nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord k),
        nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord l)]=
      raiseFour (inverseInFrame P c x F) (coefficientsInFrame P c x hx hθ F) i j k l := by
  let T := loweredInFrame P c x hx hθ F
  have hval : nativeLoweredTensor P c x hx hθ
      ![nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord i),
        nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord j),
        nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord k),
        nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord l)]=
      T ![inverseInFrame P c x F i,inverseInFrame P c x F j,
        inverseInFrame P c x F k,inverseInFrame P c x F l] := by
    dsimp only [T,loweredInFrame,MultilinearMap.compLinearMap_apply]
    have hargs :
        ![nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord i),
          nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord j),
          nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord k),
          nativeSharp P (attachedEuler P c x) ((nativeFrameBasis P c x F).coord l)]=
        (fun n : Fin 4 => F (![inverseInFrame P c x F i,inverseInFrame P c x F j,
          inverseInFrame P c x F k,inverseInFrame P c x F l] n)) := by
      funext n
      fin_cases n <;> exact (F.apply_symm_apply _).symm
    exact congrArg (fun v : Fin 4 → GlobalNative P (attachedEuler P c x) =>
      nativeLoweredTensor P c x hx hθ v) hargs
  rw [hval,multilinear_coordinate_four,raiseFour_expanded]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  change _=inverseInFrame P c x F i a*inverseInFrame P c x F j b*
    inverseInFrame P c x F k d*inverseInFrame P c x F l e*
      coefficientsInFrame P c x hx hθ F a b d e
  have hT : T ![coordinateVector a,coordinateVector b,coordinateVector d,coordinateVector e]=
      coefficientsInFrame P c x hx hθ F a b d e := by
    rfl
  rw [hT]

/-- Exact arbitrary-frame finite readout of the native dual-basis
contraction. Both the tensor and musical inverse are the actual objects. -/
theorem native_basis_full_frame_readout (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) :
    contractionInBasis (nativeLoweredTensor P c x hx hθ)
      (nativeSharp P (attachedEuler P c x)).toLinearMap (nativeFrameBasis P c x F)=
        fullContractionInFrame P c x hx hθ F := by
  unfold contractionInBasis
  rw [sum_four_indices]
  unfold fullContractionInFrame
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  rw [map_four (nativeFrameBasis P c x F) i j k l]
  change (nativeLoweredTensor P c x hx hθ)
      ![nativeFrameBasis P c x F i,nativeFrameBasis P c x F j,
        nativeFrameBasis P c x F k,nativeFrameBasis P c x F l] *
    (nativeLoweredTensor P c x hx hθ)
      (fun n : Fin 4 => nativeSharp P (attachedEuler P c x)
        ((nativeFrameBasis P c x F).coord (![i,j,k,l] n))) =
    coefficientsInFrame P c x hx hθ F i j k l *
      raiseFour (inverseInFrame P c x F) (coefficientsInFrame P c x hx hθ F) i j k l
  rw [map_four (fun q : Fin 4 => nativeSharp P (attachedEuler P c x)
      ((nativeFrameBasis P c x F).coord q)) i j k l,
    raised_component_in_frame P c x hx hθ F i j k l]
  have hcoef : nativeLoweredTensor P c x hx hθ
      ![nativeFrameBasis P c x F i,nativeFrameBasis P c x F j,
        nativeFrameBasis P c x F k,nativeFrameBasis P c x F l]=
      coefficientsInFrame P c x hx hθ F i j k l := by
    dsimp only [coefficientsInFrame]
    rw [nativeFrameBasis_apply P c x F i,nativeFrameBasis_apply P c x F j,
      nativeFrameBasis_apply P c x F k,nativeFrameBasis_apply P c x F l]
  rw [hcoef]

theorem fullContractionInFrame_eq_nativeScalar (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) :
    fullContractionInFrame P c x hx hθ F=nativeScalar P c x hx hθ := by
  rw [←native_basis_full_frame_readout P c x hx hθ F]
  exact contractionInBasis_eq _ _ _ _

/-- Full scalar invariance under arbitrary actual native frame changes. -/
theorem fullContractionInFrame_independent (c : Chart) (x : E4)
    (hx : x∈eulerRegularSet P) (hθ : Real.sin (x 2)≠0)
    (F H : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) :
    fullContractionInFrame P c x hx hθ F=fullContractionInFrame P c x hx hθ H := by
  rw [fullContractionInFrame_eq_nativeScalar P c x hx hθ F,
    fullContractionInFrame_eq_nativeScalar P c x hx hθ H]

theorem nativeFrameBasis_coord_pushCovector (c : Chart) (x : E4)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c x)) (i : Fin 4) :
    (nativeFrameBasis P c x F).coord i=
      pushCovector P (attachedEuler P c x) F (coordinateVector i) := by
  ext Z
  rw [nativeFrameBasis_coord]
  dsimp only [pushCovector,dotCovector,coordinateVector]
  simp (config := {congrConsts := false}) [ite_mul]

/-- The arbitrary-frame actual nativeSharp specializes to the ACCEPTED
equatorial inverse, with its symmetry earned by P5184, not assumed. -/
theorem inverseInFrame_equator (c : Chart) (t r phi : ℝ) (hr : r≠0) :
    inverseInFrame P c (equatorPoint t r phi) (equatorDerivativeEquiv P c t r phi hr)=
      equatorInverse (chartSign c) P.M P.a r := by
  ext i a
  unfold inverseInFrame
  rw [nativeFrameBasis_coord_pushCovector P c (equatorPoint t r phi),
    equator_nativeSharp_return P c t r phi hr,ContinuousLinearEquiv.symm_apply_apply]
  dsimp only [Matrix.mulVec,dotProduct,coordinateVector]
  simpa (config := {congrConsts := false}) [Matrix.mulVec,dotProduct,mul_ite] using
    inverse_symmetric (chartSign c) P.M P.a r a i

theorem coefficientsInFrame_equator (c : Chart) (t r phi : ℝ) (hr : r≠0) :
    coefficientsInFrame P c (equatorPoint t r phi) (equator_regular P t r phi hr)
      (equator_nonpolar t r phi) (equatorDerivativeEquiv P c t r phi hr)=
        nativeFrameLowered P c (equatorPoint t r phi) (equator_nonpolar t r phi) := by
  funext i j k l
  have h := nativeLoweredTensor_frame_return P c (equatorPoint t r phi)
    (equator_regular P t r phi hr) (equator_nonpolar t r phi) i j k l
  simp (config := {congrConsts := false}) only
    [nativeFrame_value P c (equatorPoint t r phi) (equator_regular P t r phi hr)
      (equator_nonpolar t r phi)] at h
  exact h

/-- Genuine return to the accepted P5218 native frame readout. The scalar
was independently defined via native curvature and native dual resolution. -/
theorem nativeScalar_equatorial_return (c : Chart) (t r phi : ℝ) (hr : r≠0) :
    nativeScalar P c (equatorPoint t r phi) (equator_regular P t r phi hr)
      (equator_nonpolar t r phi)=nativeEquatorialFrameContraction P c t r phi := by
  rw [←fullContractionInFrame_eq_nativeScalar P c (equatorPoint t r phi)
    (equator_regular P t r phi hr) (equator_nonpolar t r phi)
    (equatorDerivativeEquiv P c t r phi hr)]
  unfold fullContractionInFrame
  rw [coefficientsInFrame_equator P c t r phi hr,inverseInFrame_equator P c t r phi hr]
  rfl

theorem nativeScalar_equatorial_eq (c : Chart) (t r phi : ℝ) (hr : r≠0) :
    nativeScalar P c (equatorPoint t r phi) (equator_regular P t r phi hr)
      (equator_nonpolar t r phi)=48*P.M^2/r^6 := by
  rw [nativeScalar_equatorial_return P c t r phi hr]
  exact nativeEquatorialFrameContraction_eq P c t r phi hr

/-- The full readout in EVERY native frame has the same actual equatorial
value, all real nonzero radii and both actual EF signs. -/
theorem every_native_frame_equatorial_eq (c : Chart) (t r phi : ℝ) (hr : r≠0)
    (F : E4 ≃L[ℝ] GlobalNative P (attachedEuler P c (equatorPoint t r phi))) :
    fullContractionInFrame P c (equatorPoint t r phi) (equator_regular P t r phi hr)
      (equator_nonpolar t r phi) F=48*P.M^2/r^6 := by
  rw [fullContractionInFrame_eq_nativeScalar P c _ (equator_regular P t r phi hr)
    (equator_nonpolar t r phi) F,nativeScalar_equatorial_eq P c t r phi hr]

end SixBirdsQGGR.Continuum.C2KerrNativeScalarInvariance
end
