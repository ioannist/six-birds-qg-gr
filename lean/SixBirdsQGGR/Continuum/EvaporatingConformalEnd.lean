import SixBirdsQGGR.Continuum.NullMassLossRicci
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! P5589: actual source construction, UNCOMPILED. Original V2.C2.FAMILY.
The prescribed mass is a geometric model, not a quantum evaporation law.
The ambient carrier contains ALL real R, and the physical carrier all v and r>0.
No completion, causal-past classification or original-C2 completion is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function
open scoped Topology Manifold ContDiff RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.C2EvaporatingConformalEnd
open C2GlobalSphere

abbrev Space := ProductSpace
abbrev Native (x : Space) := TangentSpace ProductModel x

def mass (μ κ v : ℝ) : ℝ := μ * Real.exp (-κ*v)
def physicalDomain : Set Space := {x | 0 < x.1 1}
def physicalLapse (μ κ : ℝ) (x : Space) : ℝ := 1-2*mass μ κ (x.1 0)/(x.1 1)

def physicalMetric (μ κ : ℝ) (x : Space) (X Y : Fiber x) : ℝ :=
  -physicalLapse μ κ x*X.1 0*Y.1 0 + X.1 0*Y.1 1 + X.1 1*Y.1 0 +
    (x.1 1)^2*round x.2 X.2 Y.2

def physicalOrientation (μ κ : ℝ) (x : Space) : Fiber x :=
  (angles 1 (physicalLapse μ κ x/2-1),0)

/-- Strict pairing excludes the zero causal vector. -/
def physicalFuture (μ κ : ℝ) (x : Space) (X : Fiber x) : Prop :=
  physicalMetric μ κ x X X ≤ 0 ∧
    physicalMetric μ κ x X (physicalOrientation μ κ x) < 0

def physicalNativeMetric (μ κ : ℝ) (x : Space) (X Y : Native x) : ℝ :=
  physicalMetric μ κ x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)

def physicalNativeFuture (μ κ : ℝ) (x : Space) (X : Native x) : Prop :=
  physicalFuture μ κ x (actualProductTangentEquiv x X)

theorem mass_positive (μ κ v : ℝ) (hμ : 0< μ) : 0< mass μ κ v :=
  mul_pos hμ (Real.exp_pos _)

theorem mass_smooth (μ κ : ℝ) : ContDiff ℝ ∞ (mass μ κ) := by
  unfold mass
  fun_prop

theorem mass_hasDerivAt (μ κ v : ℝ) :
    HasDerivAt (mass μ κ) (-κ*mass μ κ v) v := by
  convert (((hasDerivAt_id v).const_mul (-κ)).exp.const_mul μ) using 1 <;>
    dsimp [mass] <;> ring

theorem mass_derivative_negative (μ κ v : ℝ) (hμ : 0< μ) (hκ : 0< κ) :
    deriv (mass μ κ) v<0 := by
  rw [(mass_hasDerivAt μ κ v).deriv]
  have hn : -κ<0 := by linarith
  exact mul_neg_of_neg_of_pos hn (mass_positive μ κ v hμ)

theorem physicalMetric_signedNative (μ κ : ℝ) (x : Space) (X Y : Fiber x) :
    physicalMetric μ κ x X Y = C2NullMassLossRicci.signedNative 1 (mass μ κ) x X Y := by
  delta C2NullMassLossRicci.signedNative
  delta C2KerrVaidya.sphericalH
  simp (config := {congrConsts := false}) [physicalMetric,physicalLapse,
    C2KerrVaidya.Null.pairing,C2KerrVaidya.Null.L,C2KerrVaidya.Null.N]
  ring

theorem physical_orientation_pairing (μ κ : ℝ) (x : Space) (X : Fiber x) :
    physicalMetric μ κ x X (physicalOrientation μ κ x) =
      (X.1 1-physicalLapse μ κ x/2*X.1 0)-X.1 0 := by
  simp (config := {congrConsts := false}) [physicalMetric,physicalOrientation,angles,C2GlobalSphere.round]
  ring

theorem physical_orientation_timelike (μ κ : ℝ) (x : Space) :
    physicalMetric μ κ x (physicalOrientation μ κ x) (physicalOrientation μ κ x) = -2 := by
  rw [physical_orientation_pairing]
  simp (config := {congrConsts := false}) [physicalOrientation,angles]
  ring

/-- The strict future condition is DERIVED from the metric and timelike field.
It keeps the full angular causal inequality; it is not a radial surrogate. -/
theorem physicalFuture_coframe (μ κ : ℝ) (x : Space) (hx : x∈physicalDomain)
    (X : Fiber x) (hX : physicalFuture μ κ x X) :
    0≤ X.1 0 ∧ X.1 1≤ physicalLapse μ κ x/2*X.1 0 ∧
      0< X.1 0-(X.1 1-physicalLapse μ κ x/2*X.1 0) := by
  rcases hX with ⟨hg,ht⟩
  rw [physical_orientation_pairing] at ht
  have ha : 0≤(x.1 1)^2*round x.2 X.2 X.2 := by
    rw [round_positive]
    positivity
  have hp : X.1 0*(X.1 1-physicalLapse μ κ x/2*X.1 0) ≤ 0 := by
    dsimp only [physicalMetric] at hg
    nlinarith only [hg,ha]
  have hv : 0≤ X.1 0 := by
    by_contra hn
    have hv : X.1 0<0 := lt_of_not_ge hn
    have hn : 0≤ X.1 1-physicalLapse μ κ x/2*X.1 0 := by
      by_contra hn
      have := mul_pos_of_neg_of_neg hv (lt_of_not_ge hn)
      linarith
    linarith
  refine ⟨hv,?_,by linarith⟩
  rcases eq_or_lt_of_le hv with hz | hz
  · rw [←hz] at ht ⊢
    linarith
  · have hn : X.1 1-physicalLapse μ κ x/2*X.1 0≤0 := by
      by_contra hn
      have := mul_pos hz (lt_of_not_ge hn)
      linarith
    linarith

theorem physicalFuture_iff (μ κ : ℝ) (x : Space) (hx : x∈physicalDomain) (X : Fiber x) :
    physicalFuture μ κ x X ↔ physicalMetric μ κ x X X≤0 ∧
      0≤ X.1 0 ∧ X.1 1≤ physicalLapse μ κ x/2*X.1 0 ∧
      0< X.1 0-(X.1 1-physicalLapse μ κ x/2*X.1 0) := by
  constructor
  · intro h
    exact ⟨h.1,physicalFuture_coframe μ κ x hx X h⟩
  · rintro ⟨hg,hv,hr,ht⟩
    exact ⟨hg,by rw [physical_orientation_pairing]; linarith⟩

theorem physicalMetric_nondegenerate (μ κ : ℝ) (x : Space) (hx : x∈physicalDomain)
    (X : Fiber x) (hX : ∀Y,physicalMetric μ κ x X Y=0) : X=0 := by

  apply C2KerrVaidya.Null.pairing_nondegenerate x.2 0
    (C2KerrVaidya.sphericalH (mass μ κ) x) (x.1 1) 1 hx (by norm_num) X
  intro Y
  change C2NullMassLossRicci.signedNative 1 (mass μ κ) x X Y=0
  rw [←physicalMetric_signedNative]
  exact hX Y

/-- One scalar coordinate's TRUE native derivative, useful to native curves. -/
def coordinateDifferential (i : Fin 2) (x : Space) : Native x →L[ℝ] ℝ :=
  (angleProj i).comp (ContinuousLinearMap.fst ℝ E2 (TangentSpace (𝓡 2) x.2))

theorem coordinate_hasMFDerivAt (i : Fin 2) (x : Space) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) (fun y : Space => y.1 i) x
      (coordinateDifferential i x) :=
  (angleProj i).hasFDerivAt.hasMFDerivAt.comp x (hasMFDerivAt_fst x)

/-- The flat extension is a concrete Mathlib function, not a supplied jet. -/
def flat (κ R : ℝ) : ℝ := expNegInvGlue (R/(2*κ))
def flatQuotient (κ R : ℝ) : ℝ := R/(2*κ)*deriv (flat κ) R

theorem flat_smooth (κ : ℝ) : ContDiff ℝ ∞ (flat κ) :=
  expNegInvGlue.contDiff.comp (contDiff_id.div_const (2*κ))

theorem flatQuotient_smooth (κ : ℝ) : ContDiff ℝ ∞ (flatQuotient κ) :=
  (contDiff_id.div_const (2*κ)).mul (contDiff_infty_iff_deriv.mp (flat_smooth κ)).2

theorem flat_hasDerivAt (κ R : ℝ) :
    HasDerivAt (flat κ) (((R/(2*κ))⁻¹)^2*flat κ R/(2*κ)) R := by

  delta flat
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) (R/(2*κ))).comp R
    ((hasDerivAt_id R).div_const (2*κ))
  simpa (config := {congrConsts := false}) [Function.comp_def,div_eq_mul_inv] using h

theorem flat_nonpositive (κ R : ℝ) (hκ : 0< κ) (hR : R≤0) : flat κ R=0 :=
  expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hR (by positivity))

theorem flat_positive_formula (κ R : ℝ) (hκ : 0< κ) (hR : 0< R) :
    flat κ R=Real.exp (-2*κ/R) := by
  unfold flat expNegInvGlue
  rw [if_neg (not_le.mpr (div_pos hR (by positivity)))]
  congr 1
  field_simp <;> ring

theorem radial_flatQuotient (κ R : ℝ) (hκ : 0< κ) :
    R*flatQuotient κ R=flat κ R := by
  by_cases hR : R=0
  · subst R
    simp (config := {congrConsts := false}) [flatQuotient,flat]
  · unfold flatQuotient
    rw [(flat_hasDerivAt κ R).deriv]
    field_simp [hR,ne_of_gt hκ]
    <;> ring

theorem flatQuotient_positive_formula (κ R : ℝ) (hκ : 0< κ) (hR : 0< R) :
    flatQuotient κ R=flat κ R/R := by
  apply (eq_div_iff (ne_of_gt hR)).2
  simpa (config := {congrConsts := false}) [mul_comm] using radial_flatQuotient κ R hκ

theorem flatQuotient_nonpositive (κ R : ℝ) (hκ : 0< κ) (hR : R≤0) :
    flatQuotient κ R=0 := by
  rcases eq_or_lt_of_le hR with hR | hR
  · subst R
    simp (config := {congrConsts := false}) [flatQuotient]
  · have h := radial_flatQuotient κ R hκ
    rw [flat_nonpositive κ R hκ hR.le] at h
    exact (mul_eq_zero.mp h).resolve_left hR.ne

def omega (x : Space) : ℝ := x.1 1
def positiveDomain : Set Space := {x | 0< omega x}
def boundary : Set Space := {x | omega x=0}
def mhat (μ κ : ℝ) (x : Space) : ℝ := μ*Real.exp (-κ*x.1 0)*flat κ (omega x)
def qhat (μ κ : ℝ) (x : Space) : ℝ := μ*Real.exp (-κ*x.1 0)*flatQuotient κ (omega x)
def ambientLapse (μ κ : ℝ) (x : Space) : ℝ := 1-2*omega x*mhat μ κ x

def Lhat (x : Space) (X : Fiber x) : ℝ := (omega x)^2*X.1 0-2*X.1 1
def Nhat (μ κ : ℝ) (x : Space) (X : Fiber x) : ℝ :=
  -ambientLapse μ κ x/2*X.1 0-2*qhat μ κ x*X.1 1

def ambientMetric (μ κ : ℝ) (x : Space) (X Y : Fiber x) : ℝ :=
  Lhat x X*Nhat μ κ x Y+Nhat μ κ x X*Lhat x Y+round x.2 X.2 Y.2

def ambientOrientation (μ κ : ℝ) (x : Space) : Fiber x :=
  (angles (2*qhat μ κ x+2) ((omega x)^2-ambientLapse μ κ x/2),0)

def ambientFuture (μ κ : ℝ) (x : Space) (X : Fiber x) : Prop :=
  ambientMetric μ κ x X X≤0 ∧ ambientMetric μ κ x X (ambientOrientation μ κ x)<0

def ambientNativeMetric (μ κ : ℝ) (x : Space) (X Y : Native x) : ℝ :=
  ambientMetric μ κ x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y)
def ambientNativeFuture (μ κ : ℝ) (x : Space) (X : Native x) : Prop :=
  ambientFuture μ κ x (actualProductTangentEquiv x X)

theorem radial_qhat (μ κ : ℝ) (hκ : 0< κ) (x : Space) :
    omega x*qhat μ κ x=mhat μ κ x := by
  unfold qhat mhat
  calc
    _ = μ*Real.exp (-κ*x.1 0)*(omega x*flatQuotient κ (omega x)) := by ring
    _ = _ := by rw [radial_flatQuotient κ (omega x) hκ]

def coframeMatrix (μ κ : ℝ) (x : Space) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(omega x)^2,-2; -ambientLapse μ κ x/2,-2*qhat μ κ x]

theorem coframeMatrix_det (μ κ : ℝ) (hκ : 0< κ) (x : Space) :
    (coframeMatrix μ κ x).det = -1 := by

  have h := radial_qhat μ κ hκ x
  rw [Matrix.det_fin_two]
  change (omega x)^2*(-2*qhat μ κ x)-(-2)*(-ambientLapse μ κ x/2)= -1
  unfold ambientLapse
  linear_combination -2*omega x*h

theorem orientation_coframes (μ κ : ℝ) (hκ : 0< κ) (x : Space) :
    Lhat x (ambientOrientation μ κ x)=1 ∧ Nhat μ κ x (ambientOrientation μ κ x)= -1 := by
  have h := radial_qhat μ κ hκ x
  simp (config := {congrConsts := false}) only [Lhat,Nhat,ambientOrientation,angles,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold ambientLapse
  constructor
  · linear_combination 2*omega x*h
  · linear_combination -2*omega x*h

theorem ambient_orientation_pairing (μ κ : ℝ) (hκ : 0< κ) (x : Space) (X : Fiber x) :
    ambientMetric μ κ x X (ambientOrientation μ κ x)=Nhat μ κ x X-Lhat x X := by

  rcases orientation_coframes μ κ hκ x with ⟨hL,hN⟩
  unfold ambientMetric
  rw [hN,hL]
  simp (config := {congrConsts := false}) [ambientOrientation,C2GlobalSphere.round]
  ring

theorem ambient_orientation_timelike (μ κ : ℝ) (hκ : 0< κ) (x : Space) :
    ambientMetric μ κ x (ambientOrientation μ κ x) (ambientOrientation μ κ x)= -2 := by
  rw [ambient_orientation_pairing μ κ hκ]
  rcases orientation_coframes μ κ hκ x with ⟨hL,hN⟩
  rw [hN,hL]
  norm_num

theorem ambientFuture_iff (μ κ : ℝ) (hκ : 0< κ) (x : Space) (X : Fiber x) :
    ambientFuture μ κ x X ↔ ambientMetric μ κ x X X≤0 ∧
      0≤ Lhat x X ∧ Nhat μ κ x X≤0 ∧ 0< Lhat x X-Nhat μ κ x X := by
  rw [ambientFuture,ambient_orientation_pairing μ κ hκ]
  have ha : 0≤ round x.2 X.2 X.2 := by rw [round_positive]; positivity
  constructor
  · rintro ⟨hg,ht⟩
    have hp : Lhat x X*Nhat μ κ x X≤0 := by
      dsimp only [ambientMetric] at hg
      nlinarith only [hg,ha]
    have hL : 0≤ Lhat x X := by
      by_contra hL
      have hL := lt_of_not_ge hL
      have hN : 0≤ Nhat μ κ x X := by
        by_contra hN
        have := mul_pos_of_neg_of_neg hL (lt_of_not_ge hN)
        linarith
      linarith
    have hN : Nhat μ κ x X≤0 := by
      rcases eq_or_lt_of_le hL with hz | hz
      · rw [←hz] at ht
        linarith
      · by_contra hN
        have := mul_pos hz (lt_of_not_ge hN)
        linarith
    exact ⟨hg,hL,hN,by linarith⟩
  · rintro ⟨hg,hL,hN,ht⟩
    exact ⟨hg,by linarith⟩

def coframeInverse (μ κ : ℝ) (x : Space) (a b : ℝ) : E2 :=
  angles (2*qhat μ κ x*a-2*b) (-ambientLapse μ κ x/2*a-(omega x)^2*b)

theorem coframe_inverse_return (μ κ : ℝ) (hκ : 0< κ) (x : Space) (a b : ℝ)
    (W : Tangent x.2) :
    Lhat x (coframeInverse μ κ x a b,W)=a ∧
      Nhat μ κ x (coframeInverse μ κ x a b,W)=b := by
  have h := radial_qhat μ κ hκ x
  have h2 : (omega x)^2*qhat μ κ x=omega x*mhat μ κ x := by
    calc
      _ = omega x*(omega x*qhat μ κ x) := by ring
      _ = _ := by rw [h]
  simp (config := {congrConsts := false}) only [Lhat,Nhat,coframeInverse,angles,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold ambientLapse
  constructor
  · linear_combination 2*a*h2
  · linear_combination 2*b*h2

theorem inverse_coframe_return (μ κ : ℝ) (hκ : 0< κ) (x : Space) (X : Fiber x) :
    coframeInverse μ κ x (Lhat x X) (Nhat μ κ x X)=X.1 := by

  have h := radial_qhat μ κ hκ x
  have h2 : (omega x)^2*qhat μ κ x=omega x*mhat μ κ x := by
    calc
      _ = omega x*(omega x*qhat μ κ x) := by ring
      _ = _ := by rw [h]
  ext i
  fin_cases i
  · change 2*qhat μ κ x*Lhat x X-2*Nhat μ κ x X=X.1 0
    unfold Lhat Nhat ambientLapse
    linear_combination 2*X.1 0*h2
  · change -ambientLapse μ κ x/2*Lhat x X-(omega x)^2*Nhat μ κ x X=X.1 1
    unfold Lhat Nhat ambientLapse
    linear_combination 2*X.1 1*h2

/-- This equivalence is EARNED from the determinant-one coframe algebra. -/
def coframeEquiv (μ κ : ℝ) (hκ : 0< κ) (x : Space) : Fiber x ≃ₗ[ℝ] Fiber x where
  toFun X := (angles (Lhat x X) (Nhat μ κ x X),X.2)
  invFun X := (coframeInverse μ κ x (X.1 0) (X.1 1),X.2)
  left_inv X := Prod.ext (inverse_coframe_return μ κ hκ x X) rfl
  right_inv X := by
    rcases coframe_inverse_return μ κ hκ x (X.1 0) (X.1 1) X.2 with ⟨hL,hN⟩
    apply Prod.ext
    · ext i
      fin_cases i <;> simp (config := {congrConsts := false}) [hL,hN,angles]
    · rfl
  map_add' X Y := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp (config := {congrConsts := false}) [angles,Lhat,Nhat] <;> ring
    · rfl
  map_smul' c X := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp (config := {congrConsts := false}) [angles,Lhat,Nhat,smul_eq_mul] <;> ring
    · rfl

theorem ambient_null_return (μ κ : ℝ) (hκ : 0< κ) (x : Space) (X Y : Fiber x) :
    ambientMetric μ κ x X Y = C2KerrVaidya.Null.pairing x.2 0 1 1 1
      (coframeEquiv μ κ hκ x X) (coframeEquiv μ κ hκ x Y) := by
  simp (config := {congrConsts := false}) [ambientMetric,coframeEquiv,
    C2KerrVaidya.Null.pairing,C2KerrVaidya.Null.L,C2KerrVaidya.Null.N,angles]

/-- A pointwise genuine four-dimensional Lorentz frame, with the actual
angular tangent; no continuous parallelization of the sphere is asserted. -/
def ambientFrame (μ κ : ℝ) (hκ : 0< κ) (x : Space) :
    C2KerrVaidya.Null.Coord ≃ₗ[ℝ] Fiber x :=
  (C2KerrVaidya.Null.frameEquiv x.2 0 1 1 1 (by norm_num) (by norm_num)).trans
    (coframeEquiv μ κ hκ x).symm

theorem ambient_Lorentz_frame (μ κ : ℝ) (hκ : 0< κ) (x : Space)
    (y z : C2KerrVaidya.Null.Coord) :
    ambientMetric μ κ x (ambientFrame μ κ hκ x y) (ambientFrame μ κ hκ x z)=
      -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  rw [ambient_null_return μ κ hκ]
  simp (config := {congrConsts := false}) only [ambientFrame,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact C2KerrVaidya.Null.frame_pairing x.2 0 1 1 1 (by norm_num) (by norm_num) y z

theorem ambientMetric_nondegenerate (μ κ : ℝ) (hκ : 0< κ) (x : Space)
    (X : Fiber x) (hX : ∀Y,ambientMetric μ κ x X Y=0) : X=0 := by
  have hz : coframeEquiv μ κ hκ x X=0 := by
    apply C2KerrVaidya.Null.pairing_nondegenerate x.2 0 1 1 1
      (by norm_num) (by norm_num)
    intro Y
    have h := hX ((coframeEquiv μ κ hκ x).symm Y)
    rw [ambient_null_return μ κ hκ] at h
    simpa (config := {congrConsts := false}) only [LinearEquiv.apply_symm_apply] using h
  exact (coframeEquiv μ κ hκ x).injective (by simpa (config := {congrConsts := false}) using hz)

theorem ambientNativeMetric_nondegenerate (μ κ : ℝ) (hκ : 0< κ) (x : Space)
    (X : Native x) (hX : ∀Y,ambientNativeMetric μ κ x X Y=0) : X=0 := by
  have h := ambientMetric_nondegenerate μ κ hκ x (actualProductTangentEquiv x X)
    (fun Y => by simpa (config := {congrConsts := false}) [ambientNativeMetric] using hX ((actualProductTangentEquiv x).symm Y))
  exact (actualProductTangentEquiv x).injective (by simpa (config := {congrConsts := false}) using h)

/-- The whole physical chart; total values at R=0 make no geometric claim. -/
def chartRadial (z : E2) : E2 := angles (z 0+2/(z 1)) ((z 1)⁻¹)
def inverseRadial (z : E2) : E2 := angles (z 0-2*z 1) ((z 1)⁻¹)
def physicalPoint : Space → Space := Prod.map chartRadial id
def inversePoint : Space → Space := Prod.map inverseRadial id

theorem positiveDomain_open : IsOpen positiveDomain :=
  isOpen_lt continuous_const ((angleProj 1).continuous.comp continuous_fst)
theorem physicalDomain_open : IsOpen physicalDomain := positiveDomain_open

theorem physicalPoint_mem (x : Space) (hx : x∈positiveDomain) :
    physicalPoint x∈physicalDomain := by

  change 0<(x.1 1)⁻¹
  exact inv_pos.mpr (show 0<x.1 1 from hx)

theorem inversePoint_mem (x : Space) (hx : x∈physicalDomain) :
    inversePoint x∈positiveDomain := by

  change 0<(x.1 1)⁻¹
  exact inv_pos.mpr (show 0<x.1 1 from hx)

theorem inversePoint_physicalPoint (x : Space) (hx : x∈positiveDomain) :
    inversePoint (physicalPoint x)=x := by

  apply Prod.ext
  · ext i
    fin_cases i
    · change x.1 0+2/(x.1 1)-2*(x.1 1)⁻¹=x.1 0
      simp (config := {congrConsts := false}) only [div_eq_mul_inv]
      ring
    · change ((x.1 1)⁻¹)⁻¹=x.1 1
      exact inv_inv _
  · rfl

theorem physicalPoint_inversePoint (x : Space) (hx : x∈physicalDomain) :
    physicalPoint (inversePoint x)=x := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [inversePoint,physicalPoint,
      inverseRadial,chartRadial,angles] <;> field_simp [ne_of_gt (show 0<x.1 1 from hx)] <;> ring
  · rfl

theorem chartRadial_smoothAt (z : E2) (hz : z 1≠0) : ContDiffAt ℝ ∞ chartRadial z := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i <;> change ContDiffAt ℝ ∞ _ z <;>
    dsimp [chartRadial,angles] <;> fun_prop (disch := assumption)
theorem inverseRadial_smoothAt (z : E2) (hz : z 1≠0) : ContDiffAt ℝ ∞ inverseRadial z := by
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i <;> change ContDiffAt ℝ ∞ _ z <;>
    dsimp [inverseRadial,angles] <;> fun_prop (disch := assumption)

theorem physicalPoint_smoothAt (x : Space) (hx : x∈positiveDomain) :
    ContMDiffAt ProductModel ProductModel ∞ physicalPoint x :=
  (chartRadial_smoothAt x.1 (ne_of_gt (show 0<x.1 1 from hx))).contMDiffAt.prodMap contMDiffAt_id
theorem inversePoint_smoothAt (x : Space) (hx : x∈physicalDomain) :
    ContMDiffAt ProductModel ProductModel ∞ inversePoint x :=
  (inverseRadial_smoothAt x.1 (ne_of_gt (show 0<x.1 1 from hx))).contMDiffAt.prodMap contMDiffAt_id

def physicalChart : OpenPartialHomeomorph Space Space where
  toFun := physicalPoint
  invFun := inversePoint
  source := positiveDomain
  target := physicalDomain
  map_source' := physicalPoint_mem
  map_target' := inversePoint_mem
  left_inv' := inversePoint_physicalPoint
  right_inv' := physicalPoint_inversePoint
  open_source := positiveDomain_open
  open_target := physicalDomain_open
  continuousOn_toFun := fun x hx => (physicalPoint_smoothAt x hx).continuousAt.continuousWithinAt
  continuousOn_invFun := fun x hx => (inversePoint_smoothAt x hx).continuousAt.continuousWithinAt

private abbrev toE2 : (Fin 2 → ℝ) →L[ℝ] E2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap

def chartDifferential (z : E2) : E2 →L[ℝ] E2 :=
  toE2.comp (ContinuousLinearMap.pi (fun i =>
    ![angleProj 0-((2/(z 1)^2) • angleProj 1),
      -((1/(z 1)^2) • angleProj 1)] i))

theorem chartDifferential_apply (z W : E2) :
    chartDifferential z W=angles (W 0-2/(z 1)^2*W 1) (-W 1/(z 1)^2) := by
  ext i
  fin_cases i <;>
    simp (config := {congrConsts := false}) [chartDifferential,toE2,angles,angleProj,
      smul_eq_mul,div_eq_mul_inv] <;> ring

theorem chartRadial_hasFDerivAt (z : E2) (hz : z 1≠0) :
    HasFDerivAt chartRadial (chartDifferential z) z := by
  have hi : HasFDerivAt (fun y : E2 => (y 1)⁻¹)
      (-((z 1)^2)⁻¹ • angleProj 1) z :=
    (hasDerivAt_inv hz).comp_hasFDerivAt z (angleProj 1).hasFDerivAt
  have hv := (angleProj 0).hasFDerivAt.add (hi.const_mul 2)
  have hp : HasFDerivAt (fun y : E2 => ![y 0+2/(y 1),(y 1)⁻¹])
      (ContinuousLinearMap.pi (fun i =>
        ![angleProj 0-((2/(z 1)^2) • angleProj 1),
          -((1/(z 1)^2) • angleProj 1)] i)) z := by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert hv using 1 <;> ext W <;>
        simp (config := {congrConsts := false}) [smul_eq_mul,div_eq_mul_inv] <;> ring
    · simpa (config := {congrConsts := false}) [div_eq_mul_inv] using hi
  exact toE2.hasFDerivAt.comp z hp

def push (x : Space) (X : Fiber x) : Fiber (physicalPoint x) :=
  (chartDifferential x.1 X.1,X.2)

/-- This is the TRUE manifold differential, not an assumed matrix field. -/
theorem actual_physicalChart_differential (x : Space) (hx : x∈positiveDomain)
    (X : Native x) :
    actualProductTangentEquiv (physicalPoint x)
      (mfderiv ProductModel ProductModel physicalChart x X)=
        push x (actualProductTangentEquiv x X) := by
  have hf := chartRadial_hasFDerivAt x.1 (ne_of_gt (show 0<x.1 1 from hx))
  change actualProductTangentEquiv (physicalPoint x)
    (mfderiv ProductModel ProductModel (Prod.map chartRadial id) x X)=_
  rw [mfderiv_prodMap hf.differentiableAt.mdifferentiableAt mdifferentiableAt_id,
    mfderiv_eq_fderiv,hf.fderiv,mfderiv_id]
  rfl

theorem mass_chart_return (μ κ : ℝ) (hκ : 0< κ) (x : Space) (hx : x∈positiveDomain) :
    mass μ κ ((physicalPoint x).1 0)=mhat μ κ x := by

  change μ*Real.exp (-κ*(x.1 0+2/(x.1 1)))=
    μ*Real.exp (-κ*x.1 0)*flat κ (x.1 1)
  rw [flat_positive_formula κ (x.1 1) hκ (show 0<x.1 1 from hx),mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem lapse_chart_return (μ κ : ℝ) (hκ : 0< κ) (x : Space) (hx : x∈positiveDomain) :
    physicalLapse μ κ (physicalPoint x)=ambientLapse μ κ x := by
  unfold physicalLapse
  rw [mass_chart_return μ κ hκ x hx]
  change 1-2*mhat μ κ x/((x.1 1)⁻¹)=1-2*omega x*mhat μ κ x
  simp (config := {congrConsts := false}) [omega,div_eq_mul_inv]
  ring

theorem push_coframes (μ κ : ℝ) (hκ : 0< κ) (x : Space) (hx : x∈positiveDomain)
    (X : Fiber x) :
    (push x X).1 0=Lhat x X/(omega x)^2 ∧
      (push x X).1 1-physicalLapse μ κ (physicalPoint x)/2*(push x X).1 0=Nhat μ κ x X := by
  have hq := radial_qhat μ κ hκ x
  rw [lapse_chart_return μ κ hκ x hx]
  simp (config := {congrConsts := false}) only [push,chartDifferential_apply,angles,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold Lhat Nhat ambientLapse omega at *
  constructor
  · field_simp [ne_of_gt (show 0<x.1 1 from hx)]
    <;> ring
  · rw [←hq]
    field_simp [ne_of_gt (show 0<x.1 1 from hx)]
    <;> ring

theorem conformal_metric_return (μ κ : ℝ) (hκ : 0< κ) (x : Space) (hx : x∈positiveDomain)
    (X Y : Fiber x) :
    ambientMetric μ κ x X Y=(omega x)^2*
      physicalMetric μ κ (physicalPoint x) (push x X) (push x Y) := by
  rcases push_coframes μ κ hκ x hx X with ⟨hLX,hNX⟩
  rcases push_coframes μ κ hκ x hx Y with ⟨hLY,hNY⟩
  have hr : (physicalPoint x).1 1=(omega x)⁻¹ := rfl
  have he : physicalMetric μ κ (physicalPoint x) (push x X) (push x Y)=
      (push x X).1 0*((push x Y).1 1-physicalLapse μ κ (physicalPoint x)/2*(push x Y).1 0)+
      ((push x X).1 1-physicalLapse μ κ (physicalPoint x)/2*(push x X).1 0)*(push x Y).1 0+
      ((omega x)⁻¹)^2*round x.2 X.2 Y.2 := by
    change -physicalLapse μ κ (physicalPoint x)*(push x X).1 0*(push x Y).1 0+
      (push x X).1 0*(push x Y).1 1+(push x X).1 1*(push x Y).1 0+
      ((omega x)⁻¹)^2*round x.2 X.2 Y.2 = _
    ring
  rw [he,hNX,hNY,hLX,hLY]
  unfold ambientMetric
  field_simp [ne_of_gt (show 0<omega x from hx)]
  <;> ring

theorem actual_native_conformal_metric_return (μ κ : ℝ) (hκ : 0< κ)
    (x : Space) (hx : x∈positiveDomain) (X Y : Native x) :
    ambientNativeMetric μ κ x X Y=(omega x)^2*
      physicalNativeMetric μ κ (physicalChart x)
        (mfderiv ProductModel ProductModel physicalChart x X)
        (mfderiv ProductModel ProductModel physicalChart x Y) := by
  unfold ambientNativeMetric physicalNativeMetric
  change ambientMetric μ κ x _ _ = (omega x)^2*physicalMetric μ κ (physicalPoint x)
    (actualProductTangentEquiv (physicalPoint x) (mfderiv ProductModel ProductModel physicalChart x X))
    (actualProductTangentEquiv (physicalPoint x) (mfderiv ProductModel ProductModel physicalChart x Y))
  rw [actual_physicalChart_differential x hx X,actual_physicalChart_differential x hx Y]
  exact conformal_metric_return μ κ hκ x hx _ _

theorem physicalFuture_return (μ κ : ℝ) (hκ : 0< κ) (x : Space) (hx : x∈positiveDomain)
    (X : Fiber x) : ambientFuture μ κ x X ↔ physicalFuture μ κ (physicalPoint x) (push x X) := by
  have hs : 0<(omega x)^2 := sq_pos_of_pos hx
  have hc := conformal_metric_return μ κ hκ x hx X X
  rcases push_coframes μ κ hκ x hx X with ⟨hL,hN⟩
  rw [ambientFuture_iff μ κ hκ,physicalFuture_iff μ κ (physicalPoint x) (physicalPoint_mem x hx)]
  have hsign (a b : ℝ) (ha : 0≤ a) (hb : b≤0) :
      0< a-b ↔ 0< a/(omega x)^2-b := by
    by_cases hz : a=0
    · simp (config := {congrConsts := false}) [hz]
    · have hp : 0< a := lt_of_le_of_ne ha (Ne.symm hz)
      have hd := div_pos hp hs
      constructor <;> intro ht <;> linarith
  constructor
  · rintro ⟨hg,ha,hb,ht⟩
    refine ⟨?_,?_,?_,?_⟩
    · by_contra hn
      have hp := mul_pos hs (lt_of_not_ge hn)
      rw [←hc] at hp
      linarith
    · rw [hL]
      exact div_nonneg ha hs.le
    · linarith only [hN,hb]
    · rw [hN,hL]
      exact (hsign _ _ ha hb).mp ht
  · rintro ⟨hg,ha,hb,ht⟩
    have hA : 0≤ Lhat x X := by
      rw [hL] at ha
      have hm := mul_nonneg ha hs.le
      rw [div_mul_cancel₀ _ (ne_of_gt hs)] at hm
      exact hm
    have hB : Nhat μ κ x X≤0 := by linarith only [hN,hb]
    refine ⟨?_,hA,hB,?_⟩
    · rw [hc]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le hg
    · rw [hN,hL] at ht
      exact (hsign _ _ hA hB).mpr ht

theorem actual_native_future_return (μ κ : ℝ) (hκ : 0< κ)
    (x : Space) (hx : x∈positiveDomain) (X : Native x) :
    ambientNativeFuture μ κ x X ↔ physicalNativeFuture μ κ (physicalChart x)
      (mfderiv ProductModel ProductModel physicalChart x X) := by
  unfold ambientNativeFuture physicalNativeFuture
  change ambientFuture μ κ x _ ↔ physicalFuture μ κ (physicalPoint x)
    (actualProductTangentEquiv (physicalPoint x) (mfderiv ProductModel ProductModel physicalChart x X))
  rw [actual_physicalChart_differential x hx X]
  exact physicalFuture_return μ κ hκ x hx _

theorem coordinate_smooth (i : Fin 2) :
    ContMDiff ProductModel 𝓘(ℝ,ℝ) ∞ (fun x : Space => x.1 i) :=
  (angleProj i).contMDiff.comp contMDiff_fst

theorem mhat_smooth (μ κ : ℝ) : ContMDiff ProductModel 𝓘(ℝ,ℝ) ∞ (mhat μ κ) := by
  have hf := (flat_smooth κ).contMDiff.comp (coordinate_smooth 1)
  change ContMDiff ProductModel 𝓘(ℝ,ℝ) ∞
    (fun x : Space => μ*Real.exp (-κ*x.1 0)*flat κ (x.1 1))
  exact (contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp
    (contMDiff_const.mul (coordinate_smooth 0)))).mul hf

theorem qhat_smooth (μ κ : ℝ) : ContMDiff ProductModel 𝓘(ℝ,ℝ) ∞ (qhat μ κ) := by
  have hf := (flatQuotient_smooth κ).contMDiff.comp (coordinate_smooth 1)
  change ContMDiff ProductModel 𝓘(ℝ,ℝ) ∞
    (fun x : Space => μ*Real.exp (-κ*x.1 0)*flatQuotient κ (x.1 1))
  exact (contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp
    (contMDiff_const.mul (coordinate_smooth 0)))).mul hf

def ambientNativeOrientation (μ κ : ℝ) (x : Space) : Native x :=
  (angles (2*qhat μ κ x+2) ((omega x)^2-ambientLapse μ κ x/2),0)
def ambientOrientationSection (μ κ : ℝ) (x : Space) : TangentBundle ProductModel Space :=
  ⟨x,ambientNativeOrientation μ κ x⟩

theorem ambientNativeOrientation_return (μ κ : ℝ) (x : Space) :
    actualProductTangentEquiv x (ambientNativeOrientation μ κ x)=ambientOrientation μ κ x := by
  change (_,manifoldTangentEquiv x.2 0)=(_,0)
  rw [map_zero]
  rfl

/-- Continuity here is in the ACTUAL native tangent-bundle topology. -/
theorem ambientOrientationSection_continuous (μ κ : ℝ) :
    Continuous (ambientOrientationSection μ κ) := by
  let radial : Space → E2 := fun x =>
    angles (2*qhat μ κ x+2) ((omega x)^2-ambientLapse μ κ x/2)
  have hR : Continuous omega := (angleProj 1).continuous.comp continuous_fst
  have hm := (mhat_smooth μ κ).continuous
  have hq := (qhat_smooth μ κ).continuous
  have hc : Continuous radial := by
    change Continuous (fun x : Space => toE2
      ![2*qhat μ κ x+2,(omega x)^2-ambientLapse μ κ x/2])
    apply toE2.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [radial,angles,ambientLapse] <;> fun_prop
  let rad : Space → TangentBundle 𝓘(ℝ,E2) E2 := fun x =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).symm (x.1,radial x)
  let ang : Space → TangentBundle (𝓡 2) Sphere := fun x => ⟨x.2,0⟩
  have hr : Continuous rad :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2)).symm.continuous.comp
      (continuous_fst.prodMk hc)
  have ha : Continuous ang := by
    let sphereTangents : Sphere → Type := fun p => TangentSpace (𝓡 2) p
    have hz : Continuous (Bundle.zeroSection E2 sphereTangents) :=
      (Bundle.contMDiff_zeroSection (𝕜:=ℝ) (B:=Sphere) (F:=E2)
        (E:=sphereTangents) (IB:=𝓡 2) (n:=∞)).continuous
    exact hz.comp continuous_snd
  have hi : Continuous (equivTangentBundleProd 𝓘(ℝ,E2) E2 (𝓡 2) Sphere).symm :=
    (contMDiff_equivTangentBundleProd_symm (I:=𝓘(ℝ,E2)) (I':=𝓡 2) (n:=∞)).continuous
  exact hi.comp (hr.prodMk ha)

theorem ambient_native_orientation_timelike (μ κ : ℝ) (hκ : 0< κ) (x : Space) :
    ambientNativeMetric μ κ x (ambientNativeOrientation μ κ x) (ambientNativeOrientation μ κ x)= -2 := by
  unfold ambientNativeMetric
  rw [ambientNativeOrientation_return,ambient_orientation_timelike μ κ hκ]

/-- All actual stereographic coordinates, including charts covering poles. -/
def stereoAmbientMetric (μ κ : ℝ) (z X Y : StereoCoordinates) : ℝ :=
  let R := z.1 1
  let m := μ*Real.exp (-κ*z.1 0)*flat κ R
  let q := μ*Real.exp (-κ*z.1 0)*flatQuotient κ R
  (R^2*X.1 0-2*X.1 1)*(-(1-2*R*m)/2*Y.1 0-2*q*Y.1 1)+
    (-(1-2*R*m)/2*X.1 0-2*q*X.1 1)*(R^2*Y.1 0-2*Y.1 1)+
    (16/((z.2 0)^2+(z.2 1)^2+4)^2)*inner ℝ X.2 Y.2

private theorem e2_norm_sq (w : E2) : ‖w‖^2=(w 0)^2+(w 1)^2 := by
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
  change (∑ i : Fin 2,w i*w i)=(w 0)^2+(w 1)^2
  simp (config := {congrConsts := false}) only [Fin.sum_univ_two,pow_two]

theorem ambient_stereo_metric_return (μ κ : ℝ) (p : Sphere) (z X Y : StereoCoordinates) :
    ambientMetric μ κ (z.1,(chart p).symm z.2)
      (X.1,inverseTangentMap p z.2 X.2) (Y.1,inverseTangentMap p z.2 Y.2)=
        stereoAmbientMetric μ κ z X Y := by
  unfold ambientMetric Lhat Nhat ambientLapse mhat qhat omega stereoAmbientMetric
  rw [intrinsic_stereographic_return,e2_norm_sq]

/-- Literal actual-chart return above + this coefficient theorem prove global
smoothness of the actual bilinear form; no angular frame is frozen globally. -/
theorem ambient_stereo_metric_smooth (μ κ : ℝ) (X Y : StereoCoordinates) :
    ContDiff ℝ ∞ (fun z => stereoAmbientMetric μ κ z X Y) := by
  have hR : ContDiff ℝ ∞ (fun z : StereoCoordinates => z.1 1) :=
    ((angleProj 1).comp (ContinuousLinearMap.fst ℝ E2 E2)).contDiff
  have hF := (flat_smooth κ).comp hR
  have hB := (flatQuotient_smooth κ).comp hR
  unfold stereoAmbientMetric
  dsimp only
  fun_prop (disch := first | positivity | (intro z; positivity))

def stereoPhysicalMetric (μ κ : ℝ) (z X Y : StereoCoordinates) : ℝ :=
  -(1-2*mass μ κ (z.1 0)/(z.1 1))*X.1 0*Y.1 0+
    X.1 0*Y.1 1+X.1 1*Y.1 0+
    (z.1 1)^2*(16/((z.2 0)^2+(z.2 1)^2+4)^2)*inner ℝ X.2 Y.2

theorem physical_stereo_metric_return (μ κ : ℝ) (p : Sphere) (z X Y : StereoCoordinates) :
    physicalMetric μ κ (z.1,(chart p).symm z.2)
      (X.1,inverseTangentMap p z.2 X.2) (Y.1,inverseTangentMap p z.2 Y.2)=
        stereoPhysicalMetric μ κ z X Y := by
  unfold physicalMetric physicalLapse stereoPhysicalMetric
  rw [intrinsic_stereographic_return,e2_norm_sq]
  ring

theorem physical_stereo_metric_smoothAt (μ κ : ℝ) (z X Y : StereoCoordinates)
    (hz : 0< z.1 1) : ContDiffAt ℝ ∞ (fun w => stereoPhysicalMetric μ κ w X Y) z := by
  unfold stereoPhysicalMetric mass
  fun_prop (disch := first | exact ne_of_gt hz | positivity)

def zeroSection (a : ℝ × Sphere) : Space := (angles a.1 0,a.2)

theorem omega_zeroSection (a : ℝ × Sphere) : omega (zeroSection a)=0 := rfl
theorem omega_positive_iff (x : Space) : x∈physicalChart.source ↔ 0< omega x := Iff.rfl
theorem zero_locus (x : Space) : omega x=0 ↔ ∃a : ℝ × Sphere,zeroSection a=x := by
  constructor
  · intro hx
    refine ⟨(x.1 0,x.2),Prod.ext ?_ rfl⟩
    ext i
    fin_cases i
    · rfl
    · exact hx.symm
  · rintro ⟨a,rfl⟩
    rfl

/-- The zero section is the ENTIRE real-u times actual sphere, not a finite
coordinate patch. In particular, no endpoint of the u generator is removed. -/
def boundaryHomeomorph : (ℝ × Sphere) ≃ₜ ↥boundary where
  toFun a := ⟨zeroSection a,omega_zeroSection a⟩
  invFun x := (x.val.1 0,x.val.2)
  left_inv a := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · ext i
      fin_cases i
      · rfl
      · exact x.property.symm
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk _ continuous_snd
    change Continuous (fun a : ℝ × Sphere => toE2 ![a.1,0])
    apply toE2.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun a : ℝ × Sphere => a.1)
      exact continuous_fst
    · change Continuous (fun _ : ℝ × Sphere => (0 : ℝ))
      exact continuous_const
  continuous_invFun :=
    (((angleProj 0).continuous.comp continuous_fst).comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val)

theorem boundary_mass_terms (μ κ : ℝ) (hκ : 0< κ) (x : Space) (hx : x∈boundary) :
    mhat μ κ x=0 ∧ qhat μ κ x=0 := by
  change omega x=0 at hx
  constructor
  · simp (config := {congrConsts := false}) [mhat,hx,flat]
  · simp (config := {congrConsts := false}) [qhat,hx,flatQuotient]

theorem boundary_metric_return (μ κ : ℝ) (hκ : 0< κ) (x : Space) (hx : x∈boundary)
    (X Y : Fiber x) :
    ambientMetric μ κ x X Y=X.1 0*Y.1 1+X.1 1*Y.1 0+round x.2 X.2 Y.2 := by
  change omega x=0 at hx
  rcases boundary_mass_terms μ κ hκ x hx with ⟨hm,hq⟩
  simp (config := {congrConsts := false}) [ambientMetric,Lhat,Nhat,ambientLapse,hx,hm,hq]
  ring

def omegaDifferential (x : Space) : Native x →L[ℝ] ℝ := coordinateDifferential 1 x
theorem omega_hasMFDerivAt (x : Space) :
    HasMFDerivAt ProductModel 𝓘(ℝ,ℝ) omega x (omegaDifferential x) :=
  coordinate_hasMFDerivAt 1 x

theorem boundary_regular_future_null_generator (μ κ : ℝ) (hκ : 0< κ)
    (x : Space) (hx : x∈boundary) :
    mfderiv ProductModel 𝓘(ℝ,ℝ) omega x≠0 ∧
      (∀X : Fiber x,ambientMetric μ κ x (angles 1 0,0) X=X.1 1) ∧
      ambientMetric μ κ x (angles 1 0,0) (angles 1 0,0)=0 ∧
      ambientFuture μ κ x (angles 1 0,0) := by
  change omega x=0 at hx
  refine ⟨?_,?_,?_,?_⟩
  · rw [(omega_hasMFDerivAt x).mfderiv]
    intro hz
    have h := congrArg (fun A : Native x →L[ℝ] ℝ => A (angles 0 1,0)) hz
    change (1 : ℝ)=0 at h
    norm_num at h
  · intro X
    rw [boundary_metric_return μ κ hκ x hx]
    simp (config := {congrConsts := false}) [angles,C2GlobalSphere.round]
  · rw [boundary_metric_return μ κ hκ x hx]
    simp (config := {congrConsts := false}) [angles,C2GlobalSphere.round]
  · constructor
    · rw [boundary_metric_return μ κ hκ x hx]
      simp (config := {congrConsts := false}) [angles,C2GlobalSphere.round]
    · rw [ambient_orientation_pairing μ κ hκ]
      simp (config := {congrConsts := false}) [Lhat,Nhat,ambientLapse,hx,angles]
      norm_num

def physicalFrame (μ κ : ℝ) (x : Space) (hx : x∈physicalDomain) :
    C2KerrVaidya.Null.Coord ≃ₗ[ℝ] Fiber x :=
  C2KerrVaidya.Null.frameEquiv x.2 0 (C2KerrVaidya.sphericalH (mass μ κ) x)
    (x.1 1) 1 hx (by norm_num)

theorem physical_Lorentz_frame (μ κ : ℝ) (x : Space) (hx : x∈physicalDomain)
    (y z : C2KerrVaidya.Null.Coord) :
    physicalMetric μ κ x (physicalFrame μ κ x hx y) (physicalFrame μ κ x hx z)=
      -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  rw [physicalMetric_signedNative]
  exact C2KerrVaidya.Null.frame_pairing x.2 0 (C2KerrVaidya.sphericalH (mass μ κ) x)
    (x.1 1) 1 hx (by norm_num) y z

/-- Every u0 and EVERY sphere point has actual finite-parameter future arcs
to the boundary, constructed below; smallness is earned by continuity. -/
def endArc (u0 R0 : ℝ) (p : Sphere) (t : ℝ) : Space :=
  (angles u0 R0+t • angles R0 (-R0),p)

def endArcVelocity (u0 R0 : ℝ) (p : Sphere) (t : ℝ) : Fiber (endArc u0 R0 p t) :=
  (angles R0 (-R0),0)

theorem endArc_coordinates (u0 R0 : ℝ) (p : Sphere) (t : ℝ) :
    (endArc u0 R0 p t).1 0=u0+R0*t ∧ omega (endArc u0 R0 p t)=R0*(1-t) := by
  constructor <;>
    simp (config := {congrConsts := false}) [endArc,omega,angles,smul_eq_mul] <;> ring

theorem endArc_smooth (u0 R0 : ℝ) (p : Sphere) :
    ContMDiff 𝓘(ℝ,ℝ) ProductModel ∞ (endArc u0 R0 p) := by
  have hr : ContDiff ℝ ∞ (fun t : ℝ => angles u0 R0+t • angles R0 (-R0)) := by fun_prop
  exact hr.contMDiff.prodMk contMDiff_const

/-- TRUE velocity for ALL real t, so in particular BOTH endpoints. -/
theorem endArc_actual_velocity (u0 R0 : ℝ) (p : Sphere) (t : ℝ) :
    actualProductTangentEquiv (endArc u0 R0 p t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (endArc u0 R0 p) t 1)=endArcVelocity u0 R0 p t := by
  have hr : HasDerivAt (fun s : ℝ => angles u0 R0+s • angles R0 (-R0))
      (angles R0 (-R0)) t := by
    simpa (config := {congrConsts := false}) only [zero_add,one_smul] using
      (hasDerivAt_const t (angles u0 R0)).add ((hasDerivAt_id t).smul_const (angles R0 (-R0)))
  let D : ℝ →L[ℝ] (E2 × TangentSpace (𝓡 2) p) :=
    ContinuousLinearMap.prod ((1 : ℝ →L[ℝ] ℝ).smulRight (angles R0 (-R0)))
      (0 : ℝ →L[ℝ] TangentSpace (𝓡 2) p)
  have hd : mfderiv 𝓘(ℝ,ℝ) ProductModel (endArc u0 R0 p) t = D :=
    (hr.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const p t)).mfderiv
  rw [hd]
  apply Prod.ext
  · change (1 : ℝ) • angles R0 (-R0)=angles R0 (-R0)
    exact one_smul _ _
  · change manifoldTangentEquiv p 0=0
    exact map_zero _

private def arcControl (μ κ u R : ℝ) (p : Sphere) : ℝ :=
  4*qhat μ κ (angles u R,p)+2*R*mhat μ κ (angles u R,p)

private theorem arcControl_continuous (μ κ : ℝ) (p : Sphere) :
    Continuous (fun a : ℝ × ℝ => arcControl μ κ a.1 a.2 p) := by
  have hF := (flat_smooth κ).continuous
  have hB := (flatQuotient_smooth κ).continuous
  unfold arcControl mhat qhat omega
  simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero,Matrix.cons_val_one]
  fun_prop

private theorem arcControl_zero (μ κ u0 : ℝ) (p : Sphere) : arcControl μ κ u0 0 p=0 := by
  simp (config := {congrConsts := false}) [arcControl,qhat,mhat,omega,angles,flatQuotient]

theorem exists_future_endArc (μ κ : ℝ) (hκ : 0< κ) (u0 : ℝ) (p : Sphere) :
    ∃R0 : ℝ,0< R0 ∧
      (∀t∈Ico (0:ℝ) 1,endArc u0 R0 p t∈positiveDomain) ∧
      endArc u0 R0 p 1=zeroSection (u0+R0,p) ∧
      (∀t∈Icc (0:ℝ) 1,ambientFuture μ κ (endArc u0 R0 p t) (endArcVelocity u0 R0 p t)) := by
  have hcont : ContinuousAt (fun a : ℝ × ℝ => arcControl μ κ a.1 a.2 p) (u0,0) :=
    (arcControl_continuous μ κ p).continuousAt
  have hlt : arcControl μ κ u0 0 p < 1 := by rw [arcControl_zero]; norm_num
  have hneigh : ∀ᶠ a : ℝ × ℝ in 𝓝 (u0,0),arcControl μ κ a.1 a.2 p < 1 :=
    hcont.tendsto.eventually (eventually_lt_nhds hlt)
  rcases Metric.eventually_nhds_iff.mp hneigh with ⟨ε,hε,hball⟩
  let R0 : ℝ := ε/2
  have hR0 : 0< R0 := half_pos hε
  refine ⟨R0,hR0,?_,?_,?_⟩
  · intro t ht
    change 0< omega (endArc u0 R0 p t)
    rw [(endArc_coordinates u0 R0 p t).2]
    exact mul_pos hR0 (sub_pos.mpr ht.2)
  · apply Prod.ext
    · ext i
      fin_cases i <;> simp (config := {congrConsts := false}) [endArc,zeroSection,angles,smul_eq_mul] <;> ring
    · rfl
  · intro t ht
    have hb : dist (u0+R0*t,R0*(1-t)) (u0,0)< ε := by
      rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
      apply max_lt
      · rw [show u0+R0*t-u0=R0*t by ring,abs_of_nonneg (mul_nonneg hR0.le ht.1)]
        have hbound : R0*t≤ R0 := by nlinarith only [hR0,ht.2]
        exact hbound.trans_lt (by dsimp [R0]; linarith)
      · rw [sub_zero,abs_of_nonneg (mul_nonneg hR0.le (sub_nonneg.mpr ht.2))]
        have hbound : R0*(1-t)≤ R0 := by nlinarith only [hR0,ht.1]
        exact hbound.trans_lt (by dsimp [R0]; linarith)
    have hC := hball hb
    have heq : endArc u0 R0 p t=(angles (u0+R0*t) (R0*(1-t)),p) := by
      apply Prod.ext
      · ext i
        fin_cases i <;> simp (config := {congrConsts := false}) [endArc,angles,smul_eq_mul] <;> ring
      · rfl
    have hL : 0< Lhat (endArc u0 R0 p t) (endArcVelocity u0 R0 p t) := by
      change 0<(omega (endArc u0 R0 p t))^2*R0-2*(-R0)
      have hs := mul_nonneg (sq_nonneg (omega (endArc u0 R0 p t))) hR0.le
      linarith only [hs,hR0]
    have hN : Nhat μ κ (endArc u0 R0 p t) (endArcVelocity u0 R0 p t)<0 := by
      change -ambientLapse μ κ (endArc u0 R0 p t)/2*R0-2*qhat μ κ (endArc u0 R0 p t)*(-R0)<0
      rw [heq]
      have he : -ambientLapse μ κ (angles (u0+R0*t) (R0*(1-t)),p)/2*R0-
          2*qhat μ κ (angles (u0+R0*t) (R0*(1-t)),p)*(-R0)=
          R0*(arcControl μ κ (u0+R0*t) (R0*(1-t)) p-1)/2 := by
        let z : Space := (angles (u0+R0*t) (R0*(1-t)),p)
        have hz : omega z=R0*(1-t) := rfl
        change -(1-2*omega z*mhat μ κ z)/2*R0-2*qhat μ κ z*(-R0)=
          R0*(4*qhat μ κ z+2*(R0*(1-t))*mhat μ κ z-1)/2
        rw [hz]
        ring
      rw [he]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR0 (sub_neg.mpr hC)) (by norm_num)
    rw [ambientFuture_iff μ κ hκ]
    refine ⟨?_,hL.le,hN.le,by linarith⟩
    have ha : round (endArc u0 R0 p t).2 (endArcVelocity u0 R0 p t).2
      (endArcVelocity u0 R0 p t).2=0 := by simp (config := {congrConsts := false}) [endArcVelocity,C2GlobalSphere.round]
    unfold ambientMetric
    rw [ha]
    have hp := mul_neg_of_pos_of_neg hL hN
    linarith

/-- Elementary bilinear constructor. Its fields prove linearity; none assumes
a metric/signature/covariance endpoint. -/
private def radialAngularBilin (x : Space) (A B C D S : ℝ) : LinearMap.BilinForm ℝ (Fiber x) where
  toFun X :=
    { toFun Y := A*X.1 0*Y.1 0+B*X.1 0*Y.1 1+C*X.1 1*Y.1 0+D*X.1 1*Y.1 1+
        S*round x.2 X.2 Y.2
      map_add' := by
        intro Y Z
        simp (config := {congrConsts := false}) [C2GlobalSphere.round,inner_add_right]
        ring
      map_smul' := by
        intro c Y
        simp (config := {congrConsts := false}) [C2GlobalSphere.round,inner_smul_right,smul_eq_mul]
        ring }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro Z
    simp (config := {congrConsts := false}) [C2GlobalSphere.round,inner_add_left]
    ring
  map_smul' := by
    intro c X
    apply LinearMap.ext
    intro Y
    simp (config := {congrConsts := false}) [C2GlobalSphere.round,inner_smul_left,smul_eq_mul]
    ring

def physicalBilinForm (μ κ : ℝ) (x : Space) : LinearMap.BilinForm ℝ (Fiber x) :=
  radialAngularBilin x (-physicalLapse μ κ x) 1 1 0 ((x.1 1)^2)

def ambientBilinForm (μ κ : ℝ) (x : Space) : LinearMap.BilinForm ℝ (Fiber x) :=
  radialAngularBilin x (-(omega x)^2*ambientLapse μ κ x)
    (ambientLapse μ κ x-2*(omega x)^2*qhat μ κ x)
    (ambientLapse μ κ x-2*(omega x)^2*qhat μ κ x) (8*qhat μ κ x) 1

theorem physicalBilinForm_apply (μ κ : ℝ) (x : Space) (X Y : Fiber x) :
    physicalBilinForm μ κ x X Y=physicalMetric μ κ x X Y := by
  unfold physicalBilinForm radialAngularBilin physicalMetric
  simp (config := {congrConsts := false}) <;> ring

theorem ambientBilinForm_apply (μ κ : ℝ) (x : Space) (X Y : Fiber x) :
    ambientBilinForm μ κ x X Y=ambientMetric μ κ x X Y := by
  unfold ambientBilinForm radialAngularBilin ambientMetric Lhat Nhat
  simp (config := {congrConsts := false}) only [LinearMap.coe_mk,AddHom.coe_mk]
  ring

def physicalNativeBilinForm (μ κ : ℝ) (x : Space) : LinearMap.BilinForm ℝ (Native x) :=
  (physicalBilinForm μ κ x).comp (actualProductTangentEquiv x).toLinearMap
    (actualProductTangentEquiv x).toLinearMap
def ambientNativeBilinForm (μ κ : ℝ) (x : Space) : LinearMap.BilinForm ℝ (Native x) :=
  (ambientBilinForm μ κ x).comp (actualProductTangentEquiv x).toLinearMap
    (actualProductTangentEquiv x).toLinearMap

theorem physicalNativeBilinForm_apply (μ κ : ℝ) (x : Space) (X Y : Native x) :
    physicalNativeBilinForm μ κ x X Y=physicalNativeMetric μ κ x X Y := by
  exact physicalBilinForm_apply μ κ x _ _
theorem ambientNativeBilinForm_apply (μ κ : ℝ) (x : Space) (X Y : Native x) :
    ambientNativeBilinForm μ κ x X Y=ambientNativeMetric μ κ x X Y := by
  exact ambientBilinForm_apply μ κ x _ _

theorem physicalMetric_symmetric (μ κ : ℝ) (x : Space) (X Y : Fiber x) :
    physicalMetric μ κ x X Y=physicalMetric μ κ x Y X := by
  unfold physicalMetric
  rw [round_symmetric]
  ring
theorem ambientMetric_symmetric (μ κ : ℝ) (x : Space) (X Y : Fiber x) :
    ambientMetric μ κ x X Y=ambientMetric μ κ x Y X := by
  unfold ambientMetric
  rw [round_symmetric]
  ring

theorem physicalNativeMetric_nondegenerate (μ κ : ℝ) (x : Space) (hx : x∈physicalDomain)
    (X : Native x) (hX : ∀Y,physicalNativeMetric μ κ x X Y=0) : X=0 := by
  have h := physicalMetric_nondegenerate μ κ x hx (actualProductTangentEquiv x X)
    (fun Y => by simpa (config := {congrConsts := false}) [physicalNativeMetric] using hX ((actualProductTangentEquiv x).symm Y))
  exact (actualProductTangentEquiv x).injective (by simpa (config := {congrConsts := false}) using h)

/-- A complete real-parameter family of actual null boundary generators.
Completeness here means this explicit native flow exists at EVERY real t;
no assertion of geodesic completeness of the spacetime is smuggled in. -/
def boundaryGenerator (u0 : ℝ) (p : Sphere) (t : ℝ) : Space :=
  (angles u0 0+t • angles 1 0,p)

theorem boundaryGenerator_section (u0 : ℝ) (p : Sphere) (t : ℝ) :
    boundaryGenerator u0 p t=zeroSection (u0+t,p) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp (config := {congrConsts := false}) [boundaryGenerator,zeroSection,angles,smul_eq_mul]
  · rfl

theorem boundaryGenerator_actual_velocity (u0 : ℝ) (p : Sphere) (t : ℝ) :
    actualProductTangentEquiv (boundaryGenerator u0 p t)
      (mfderiv 𝓘(ℝ,ℝ) ProductModel (boundaryGenerator u0 p) t 1)=(angles 1 0,0) := by
  have hr : HasDerivAt (fun s : ℝ => angles u0 0+s • angles 1 0)
      (angles 1 0) t := by
    simpa (config := {congrConsts := false}) only [zero_add,one_smul] using
      (hasDerivAt_const t (angles u0 0)).add ((hasDerivAt_id t).smul_const (angles 1 0))
  let D : ℝ →L[ℝ] (E2 × TangentSpace (𝓡 2) p) :=
    ContinuousLinearMap.prod ((1 : ℝ →L[ℝ] ℝ).smulRight (angles 1 0))
      (0 : ℝ →L[ℝ] TangentSpace (𝓡 2) p)
  have hd : mfderiv 𝓘(ℝ,ℝ) ProductModel (boundaryGenerator u0 p) t = D :=
    (hr.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const p t)).mfderiv
  rw [hd]
  apply Prod.ext
  · change (1 : ℝ) • angles 1 0=angles 1 0
    exact one_smul _ _
  · change manifoldTangentEquiv p 0=0
    exact map_zero _

theorem complete_native_future_null_boundary (μ κ : ℝ) (hκ : 0< κ)
    (u0 : ℝ) (p : Sphere) (t : ℝ) :
    boundaryGenerator u0 p t∈boundary ∧
      ambientNativeFuture μ κ (boundaryGenerator u0 p t)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel (boundaryGenerator u0 p) t 1) ∧
      ambientNativeMetric μ κ (boundaryGenerator u0 p t)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel (boundaryGenerator u0 p) t 1)
        (mfderiv 𝓘(ℝ,ℝ) ProductModel (boundaryGenerator u0 p) t 1)=0 := by
  have hb : boundaryGenerator u0 p t∈boundary := by
    rw [boundaryGenerator_section]
    exact omega_zeroSection _
  have hh := boundary_regular_future_null_generator μ κ hκ _ hb
  refine ⟨hb,?_,?_⟩
  · unfold ambientNativeFuture
    rw [boundaryGenerator_actual_velocity]
    exact hh.2.2.2
  · unfold ambientNativeMetric
    rw [boundaryGenerator_actual_velocity]
    exact hh.2.2.1

private theorem sphere_inverse_smooth (p : Sphere) :
    ContMDiff 𝓘(ℝ,E2) (𝓡 2) ∞ (chart p).symm := by
  let f : E2 → Sphere := fun w => ⟨ambientInverse p w,by
    rw [mem_sphere_zero_iff_norm]
    exact ambientInverse_norm p w⟩
  have hf : ContMDiff 𝓘(ℝ,E2) (𝓡 2) ∞ f :=
    (ambientInverse_smooth p).contMDiff.codRestrict_sphere (fun w => by
      rw [mem_sphere_zero_iff_norm]
      exact ambientInverse_norm p w)
  have he : f=(chart p).symm := by
    funext w
    apply Subtype.ext
    exact (chart_inverse_ambient p w).symm
  rwa [he] at hf

/-- Explicitly identifies the previously computed angular derivative with
the TRUE inverse-chart manifold derivative. -/
theorem actual_sphere_inverse_differential (p : Sphere) (w V : E2) :
    manifoldTangentEquiv ((chart p).symm w)
      (mfderiv 𝓘(ℝ,E2) (𝓡 2) (chart p).symm w V)=inverseTangentMap p w V := by
  apply Subtype.ext
  change inclusionDerivative ((chart p).symm w)
    (mfderiv 𝓘(ℝ,E2) (𝓡 2) (chart p).symm w V)=inverseDerivative p w V
  have hi : MDifferentiableAt (𝓡 2) 𝓘(ℝ,E3) (Subtype.val : Sphere → E3) ((chart p).symm w) :=
    (contMDiff_coe_sphere (m:=∞) ((chart p).symm w)).mdifferentiableAt (by norm_num)
  have hs := (sphere_inverse_smooth p w).mdifferentiableAt (by norm_num)
  unfold inclusionDerivative
  have hchain := mfderiv_comp_apply w hi hs V
  calc
    _ = mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) ((Subtype.val : Sphere → E3) ∘ (chart p).symm) w V := hchain.symm
    _ = _ := by
      have he : (Subtype.val : Sphere → E3) ∘ (chart p).symm=ambientInverse p :=
        funext (chart_inverse_ambient p)
      rw [he,mfderiv_eq_fderiv,(inverse_hasFDerivAt p w).fderiv]
      rfl

def stereoPoint (p : Sphere) : StereoCoordinates → Space := Prod.map id (chart p).symm

theorem actual_stereo_differential (p : Sphere) (z X : StereoCoordinates) :
    actualProductTangentEquiv (stereoPoint p z)
      (mfderiv ((𝓘(ℝ,E2)).prod (𝓘(ℝ,E2))) ProductModel (stereoPoint p) z X)=
        (X.1,inverseTangentMap p z.2 X.2) := by
  have hs := (sphere_inverse_smooth p z.2).mdifferentiableAt (by norm_num)
  unfold stereoPoint
  rw [mfderiv_prodMap mdifferentiableAt_id hs,mfderiv_id]
  apply Prod.ext
  · rfl
  · exact actual_sphere_inverse_differential p z.2 X.2

theorem actual_native_stereo_ambient_metric_return (μ κ : ℝ) (p : Sphere)
    (z X Y : StereoCoordinates) :
    ambientNativeMetric μ κ (stereoPoint p z)
      (mfderiv ((𝓘(ℝ,E2)).prod (𝓘(ℝ,E2))) ProductModel (stereoPoint p) z X)
      (mfderiv ((𝓘(ℝ,E2)).prod (𝓘(ℝ,E2))) ProductModel (stereoPoint p) z Y)=
        stereoAmbientMetric μ κ z X Y := by
  unfold ambientNativeMetric
  rw [actual_stereo_differential,actual_stereo_differential]
  exact ambient_stereo_metric_return μ κ p z X Y

theorem actual_native_stereo_physical_metric_return (μ κ : ℝ) (p : Sphere)
    (z X Y : StereoCoordinates) :
    physicalNativeMetric μ κ (stereoPoint p z)
      (mfderiv ((𝓘(ℝ,E2)).prod (𝓘(ℝ,E2))) ProductModel (stereoPoint p) z X)
      (mfderiv ((𝓘(ℝ,E2)).prod (𝓘(ℝ,E2))) ProductModel (stereoPoint p) z Y)=
        stereoPhysicalMetric μ κ z X Y := by
  unfold physicalNativeMetric
  rw [actual_stereo_differential,actual_stereo_differential]
  exact physical_stereo_metric_return μ κ p z X Y

end SixBirdsQGGR.Continuum.C2EvaporatingConformalEnd

end
