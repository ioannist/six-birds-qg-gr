import SixBirdsQGGR.Continuum.KerrRingCurvature
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
P5572, original V2.C2.FAMILY. Proposed owner:
SixBirdsQGGR.Continuum.NullMassLossRicci.

UNCOMPILED construction. The actual Function.update derivatives of a real C2
mass metric feed the ordinary coordinate Levi-Civita and Riemann formulas.
The computed table is a proved intermediate, never a record hypothesis.
All four coordinates and both signs are retained, including f=0 radii.
This does not identify a global evaporating black hole, a native full-sphere
curvature tensor, a quantum stress tensor, or the original complete C2 payload.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section
open Set Filter Function
open scoped BigOperators Topology Classical

namespace SixBirdsQGGR.Continuum.C2NullMassLossRicci

abbrev Coord := Fin 4 → ℝ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev coordinateD := C2KerrRingCurvature.coordinateD

def domain : Set Coord := {x | 0 < x 1 ∧ Real.sin (x 2) ≠ 0}

def metric (s : ℝ) (m : ℝ → ℝ) (x : Coord) : Mat :=
  !![2*m (x 0)/(x 1)-1,s,0,0;
     s,0,0,0;
     0,0,(x 1)^2,0;
     0,0,0,(x 1)^2*(Real.sin (x 2))^2]

/-- Explicit inverse candidate, subsequently verified against the metric.
Its denominators contain neither f nor a mass-dependent horizon polynomial. -/
def inverseMetric (s : ℝ) (m : ℝ → ℝ) (x : Coord) : Mat :=
  !![0,s,0,0;
     s,1-2*m (x 0)/(x 1),0,0;
     0,0,1/(x 1)^2,0;
     0,0,0,1/((x 1)^2*(Real.sin (x 2))^2)]

/-- The independently constructed whole-sphere null-coframe form, now with
the same real mass history and either sign. Only its coordinate pullback is
used here; native connection/curvature covariance remains a later bridge. -/
def signedNative (s : ℝ) (m : ℝ → ℝ) (x : C2GlobalSphere.ProductSpace)
    (u v : C2GlobalSphere.Fiber x) : ℝ :=
  C2KerrVaidya.Null.pairing x.2 0 (C2KerrVaidya.sphericalH m x) (x.1 1) s u v

theorem signedNative_outgoing (m : ℝ → ℝ) (x : C2GlobalSphere.ProductSpace)
    (u v : C2GlobalSphere.Fiber x) :
    signedNative (-1) m x u v = C2KerrVaidya.outgoing m x u v :=
  (C2KerrVaidya.outgoing_null_return m x u v).symm

/-- Literal pullback of that ACTUAL full-sphere form along the accepted Euler
map and its true angular differential, for arbitrary four-coordinate vectors. -/
theorem metric_native_return (s : ℝ) (m : ℝ → ℝ) (x u v : Coord) :
    signedNative s m (C2KerrVaidya.EulerPoint x)
      (C2KerrVaidya.EulerTangent x u) (C2KerrVaidya.EulerTangent x v)=
      ∑ i, ∑ j, metric s m x i j*u i*v j := by
  delta signedNative
  delta C2KerrVaidya.sphericalH
  simp (config := {congrConsts := false}) [C2KerrVaidya.Null.pairing,C2KerrVaidya.Null.L,C2KerrVaidya.Null.N,
    C2KerrVaidya.EulerPoint,C2KerrVaidya.EulerTangent,
    C2GlobalSphere.intrinsic_Euler_return,C2GlobalSphere.angles,metric,Fin.sum_univ_succ] <;>
    ring

theorem metric_symmetric (s : ℝ) (m : ℝ → ℝ) (x : Coord) (i j : Fin 4) :
    metric s m x i j = metric s m x j i := by
  fin_cases i <;> fin_cases j <;> simp (config := {congrConsts := false}) [metric]

theorem metric_mul_inverse (s : ℝ) (m : ℝ → ℝ) (x : Coord)
    (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0) :
    metric s m x * inverseMetric s m x = 1 := by
  rcases hs with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [Matrix.mul_apply,metric,inverseMetric,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

theorem inverse_mul_metric (s : ℝ) (m : ℝ → ℝ) (x : Coord)
    (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0) :
    inverseMetric s m x * metric s m x = 1 := by
  rcases hs with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [Matrix.mul_apply,metric,inverseMetric,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

/-! Expression calculus with genuine variable mass leaves. The old stationary
Kerr expression calculus is insufficient here because its leaves are constants.
Regular assumes ONLY ordinary derivatives of leaf functions, not derivatives
of metric entries, connection coefficients, curvature, or a desired readout. -/
inductive Expr where
  | const : ℝ → Expr
  | coord : Fin 4 → Expr
  | profile : ℕ → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | neg : Expr → Expr
  | inv : Expr → Expr
  | sin : Expr → Expr
  | cos : Expr → Expr

namespace Expr

def eval (J : ℕ → ℝ → ℝ) : Expr → Coord → ℝ :=
  Expr.rec (motive := fun _ => Coord → ℝ)
    (fun c _ => c)
    (fun i x => x i)
    (fun n x => J n (x 0))
    (fun _ _ he hf x => he x+hf x)
    (fun _ _ he hf x => he x*hf x)
    (fun _ he x => -he x)
    (fun _ he x => (he x)⁻¹)
    (fun _ he x => Real.sin (he x))
    (fun _ he x => Real.cos (he x))

def Good (J : ℕ → ℝ → ℝ) : Expr → Coord → Prop :=
  Expr.rec (motive := fun _ => Coord → Prop)
    (fun _ _ => True)
    (fun _ _ => True)
    (fun _ _ => True)
    (fun _ _ he hf x => he x ∧ hf x)
    (fun _ _ he hf x => he x ∧ hf x)
    (fun _ he x => he x)
    (fun e he x => he x ∧ eval J e x≠0)
    (fun _ he x => he x)
    (fun _ he x => he x)

def Regular (J : ℕ → ℝ → ℝ) : Expr → Prop :=
  Expr.rec (motive := fun _ => Prop)
    (fun _ => True)
    (fun _ => True)
    (fun n => ∀ t, HasDerivAt (J n) (J (n+1) t) t)
    (fun _ _ he hf => he ∧ hf)
    (fun _ _ he hf => he ∧ hf)
    (fun _ he => he)
    (fun _ he => he)
    (fun _ he => he)
    (fun _ he => he)

def d (k : Fin 4) : Expr → Expr :=
  Expr.rec (motive := fun _ => Expr)
    (fun _ => .const 0)
    (fun i => .const (if k=i then 1 else 0))
    (fun n => if k=0 then .profile (n+1) else .const 0)
    (fun _ _ he hf => .add he hf)
    (fun e f he hf => .add (.mul he f) (.mul e hf))
    (fun _ he => .neg he)
    (fun e he => .mul (.neg he) (.inv (.mul e e)))
    (fun e he => .mul (.cos e) he)
    (fun e he => .mul (.neg (.sin e)) he)

theorem eval_continuousAt (J : ℕ → ℝ → ℝ) (e : Expr) (x : Coord)
    (hR : Regular J e) (hg : Good J e x) : ContinuousAt (eval J e) x := by
  induction e with
  | const c => exact continuousAt_const
  | coord i => exact (continuous_apply i).continuousAt
  | profile n =>
    have hp : ContinuousAt (fun y : Coord => y 0) x := (continuous_apply 0).continuousAt
    exact ContinuousAt.comp (f := fun y : Coord => y 0) (g := J n) (x := x)
      (hR (x 0)).continuousAt hp
  | add e f he hf => exact (he hR.1 hg.1).add (hf hR.2 hg.2)
  | mul e f he hf => exact (he hR.1 hg.1).mul (hf hR.2 hg.2)
  | neg e he => exact (he hR hg).neg
  | inv e he => exact (he hR hg.1).inv₀ hg.2
  | sin e he => exact Real.continuous_sin.continuousAt.comp (he hR hg)
  | cos e he => exact Real.continuous_cos.continuousAt.comp (he hR hg)

theorem good_eventually (J : ℕ → ℝ → ℝ) (e : Expr) (x : Coord)
    (hR : Regular J e) (hg : Good J e x) :
    ∀ᶠ y in 𝓝 x, Good J e y := by
  induction e with
  | const c => exact Filter.Eventually.of_forall (fun _ => trivial)
  | coord i => exact Filter.Eventually.of_forall (fun _ => trivial)
  | profile n => exact Filter.Eventually.of_forall (fun _ => trivial)
  | add e f he hf =>
    filter_upwards [he hR.1 hg.1,hf hR.2 hg.2] with y hy hz
    exact ⟨hy,hz⟩
  | mul e f he hf =>
    filter_upwards [he hR.1 hg.1,hf hR.2 hg.2] with y hy hz
    exact ⟨hy,hz⟩
  | neg e he => exact he hR hg
  | inv e he =>
    have hn := (eval_continuousAt J e x hR hg.1).eventually_ne hg.2
    filter_upwards [he hR hg.1,hn] with y hy hz
    exact ⟨hy,hz⟩
  | sin e he => exact he hR hg
  | cos e he => exact he hR hg

theorem good_d (J : ℕ → ℝ → ℝ) (e : Expr) (x : Coord) (k : Fin 4)
    (hg : Good J e x) : Good J (d k e) x := by
  induction e with
  | const c => trivial
  | coord i => trivial
  | profile n => by_cases hk : k=0 <;> simp (config := {congrConsts := false}) [d,hk,Good]
  | add e f he hf => exact ⟨he hg.1,hf hg.2⟩
  | mul e f he hf => exact ⟨⟨he hg.1,hg.2⟩,⟨hg.1,hf hg.2⟩⟩
  | neg e he => exact he hg
  | inv e he => exact ⟨he hg.1,⟨⟨hg.1,hg.1⟩,mul_ne_zero hg.2 hg.2⟩⟩
  | sin e he => exact ⟨hg,he hg⟩
  | cos e he => exact ⟨hg,he hg⟩

/-- Actual scalar derivative along the SAME update curve as coordinateD. -/
theorem hasDerivAt_eval_update (J : ℕ → ℝ → ℝ) (e : Expr) (x : Coord)
    (k : Fin 4) (hR : Regular J e) (hg : Good J e x) :
    HasDerivAt (fun z : ℝ => eval J e (Function.update x k z))
      (eval J (d k e) x) (x k) := by
  induction e with
  | const c => simpa (config := {congrConsts := false}) only [eval,d] using hasDerivAt_const (x k) c
  | coord i =>
    by_cases h : k=i
    · subst i
      simpa (config := {congrConsts := false}) [eval,d] using hasDerivAt_id (x k)
    · have hi : i≠k := Ne.symm h
      simpa (config := {congrConsts := false}) [eval,d,h,Function.update_of_ne hi] using hasDerivAt_const (x k) (x i)
  | profile n =>
    by_cases hk : k=0
    · subst k
      simpa (config := {congrConsts := false}) [eval,d] using hR (x 0)
    · have h0 : (0 : Fin 4)≠k := Ne.symm hk
      simpa (config := {congrConsts := false}) [eval,d,hk,Function.update_of_ne h0] using
        hasDerivAt_const (x k) (J n (x 0))
  | add e f he hf =>
    simpa (config := {congrConsts := false}) only [eval,d] using (he hR.1 hg.1).add (hf hR.2 hg.2)
  | mul e f he hf =>
    simpa (config := {congrConsts := false}) only [eval,d,Function.update_eq_self] using (he hR.1 hg.1).mul (hf hR.2 hg.2)
  | neg e he => simpa (config := {congrConsts := false}) only [eval,d] using (he hR hg).neg
  | inv e he =>
    have hn : eval J e (Function.update x k (x k))≠0 := by simpa (config := {congrConsts := false}) using hg.2
    simpa (config := {congrConsts := false}) only [eval,d,Function.update_eq_self,pow_two,div_eq_mul_inv]
      using (he hR hg.1).inv hn
  | sin e he =>
    simpa (config := {congrConsts := false}) only [eval,d,Function.update_eq_self] using (he hR hg).sin
  | cos e he =>
    simpa (config := {congrConsts := false}) only [eval,d,Function.update_eq_self] using (he hR hg).cos

theorem coordinateD_eval (J : ℕ → ℝ → ℝ) (e : Expr) (x : Coord) (k : Fin 4)
    (hR : Regular J e) (hg : Good J e x) :
    coordinateD (eval J e) x k = eval J (d k e) x :=
  (hasDerivAt_eval_update J e x k hR hg).deriv

end Expr

/-- Only orders 0,1 occur in expressions differentiated in this file;
order 2 is a resulting value, never an assumed third derivative. -/
def massJet (m : ℝ → ℝ) : ℕ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ) m (fun _ f => deriv f)

theorem mass_regular_zero (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m) :
    Expr.Regular (massJet m) (.profile 0) := by
  intro t
  exact (hm.differentiable (by norm_num) t).hasDerivAt

theorem mass_regular_one (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m) :
    Expr.Regular (massJet m) (.profile 1) := by
  intro t
  exact (hm.differentiable_deriv_two t).hasDerivAt

def metricExpr (s : ℝ) : Matrix (Fin 4) (Fin 4) Expr :=
  let R := Expr.coord 1
  let Z := Expr.const 0
  let H := Expr.mul (.const 2) (.mul (.profile 0) (.inv R))
  !![Expr.add H (.const (-1)),.const s,Z,Z;
     .const s,Z,Z,Z;
     Z,Z,.mul R R,Z;
     Z,Z,Z,.mul (.mul R R) (.mul (.sin (.coord 2)) (.sin (.coord 2)))]

theorem eval_metricExpr (s : ℝ) (m : ℝ → ℝ) (x : Coord) (i j : Fin 4) :
    Expr.eval (massJet m) (metricExpr s i j) x = metric s m x i j := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [metricExpr,Expr.eval,metric,massJet,div_eq_mul_inv,pow_two] <;> ring

theorem metricExpr_regular (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (i j : Fin 4) : Expr.Regular (massJet m) (metricExpr s i j) := by
  have h0 : ∀ t, HasDerivAt (massJet m 0) (massJet m 1 t) t := mass_regular_zero m hm
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [metricExpr,Expr.Regular,h0]

theorem metricExpr_good (s : ℝ) (m : ℝ → ℝ) (x : Coord) (hr : x 1≠0)
    (i j : Fin 4) : Expr.Good (massJet m) (metricExpr s i j) x := by
  fin_cases i <;> fin_cases j <;> simp (config := {congrConsts := false}) [metricExpr,Expr.Good,Expr.eval,hr]

theorem coordinateD_metric (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hr : x 1≠0) (k i j : Fin 4) :
    coordinateD (fun y => metric s m y i j) x k =
      Expr.eval (massJet m) (Expr.d k (metricExpr s i j)) x := by
  have he : (fun y => metric s m y i j)=Expr.eval (massJet m) (metricExpr s i j) :=
    funext (fun y => (eval_metricExpr s m y i j).symm)
  rw [he]
  exact Expr.coordinateD_eval _ _ _ _ (metricExpr_regular s m hm i j)
    (metricExpr_good s m x hr i j)

/-- Ordinary coordinate Koszul/Levi-Civita formula, using the actual metric
partials and the independently verified inverse, not a supplied Gamma table. -/
def christoffel (s : ℝ) (m : ℝ → ℝ) (x : Coord) (a b c : Fin 4) : ℝ :=
  (∑ e, inverseMetric s m x a e *
    (coordinateD (fun y => metric s m y e c) x b +
     coordinateD (fun y => metric s m y e b) x c -
     coordinateD (fun y => metric s m y b c) x e))/2

/-- A sparse expression for the connection, whose equality to the actual
Koszul computation is the theorem christoffel_eq_eval below. -/
def gammaExpr (s : ℝ) (a b c : Fin 4) : Expr :=
  let R := Expr.coord 1
  let I := Expr.inv R
  let M := Expr.profile 0
  let P := Expr.profile 1
  let S := Expr.sin (.coord 2)
  let C := Expr.cos (.coord 2)
  let Z := Expr.const 0
  let A := Expr.mul (.const s) (.mul M (.mul I I))
  let F := Expr.add (.const 1) (.neg (.mul (.const 2) (.mul M I)))
  let B := Expr.add (.mul (.const s) (.mul P I)) (.mul F (.mul M (.mul I I)))
  let Q := Expr.add (.mul (.const 2) M) (.neg R)
  ![!![A,Z,Z,Z;
        Z,Z,Z,Z;
        Z,Z,.neg (.mul (.const s) R),Z;
        Z,Z,Z,.neg (.mul (.const s) (.mul R (.mul S S)))],
    !![B,.neg A,Z,Z;
        .neg A,Z,Z,Z;
        Z,Z,Q,Z;
        Z,Z,Z,.mul Q (.mul S S)],
    !![Z,Z,Z,Z;
        Z,Z,I,Z;
        Z,I,Z,Z;
        Z,Z,Z,.neg (.mul S C)],
    !![Z,Z,Z,Z;
        Z,Z,Z,I;
        Z,Z,Z,.mul C (.inv S);
        Z,I,.mul C (.inv S),Z]] a b c

theorem gammaExpr_regular (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (a b c : Fin 4) : Expr.Regular (massJet m) (gammaExpr s a b c) := by
  have h0 : ∀ t, HasDerivAt (massJet m 0) (massJet m 1 t) t := mass_regular_zero m hm
  have h1 : ∀ t, HasDerivAt (massJet m 1) (massJet m 2 t) t := mass_regular_one m hm
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp (config := {congrConsts := false}) [gammaExpr,Expr.Regular,h0,h1]

theorem gammaExpr_good (s : ℝ) (m : ℝ → ℝ) (x : Coord)
    (hr : x 1≠0) (hθ : Real.sin (x 2)≠0) (a b c : Fin 4) :
    Expr.Good (massJet m) (gammaExpr s a b c) x := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp (config := {congrConsts := false}) [gammaExpr,Expr.Good,Expr.eval,hr,hθ]

/-- All 64 coefficients, both signs, every regular angular value. No
equatorial specialization and no assumption that 1-2m/r is nonzero. -/
private theorem christoffel_eq_eval_case0 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (b c : Fin 4) :
    christoffel s m x 0 b c = Expr.eval (massJet m) (gammaExpr s 0 b c) x := by
  unfold christoffel
  simp_rw (config := {congrConsts := false}) [coordinateD_metric s m hm x hr]
  rcases hs with rfl | rfl <;> fin_cases b <;> fin_cases c <;>
    simp (config := {congrConsts := false}) [inverseMetric,metricExpr,gammaExpr,Expr.eval,Expr.d,massJet,
      Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

private theorem christoffel_eq_eval_case1 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (b c : Fin 4) :
    christoffel s m x 1 b c = Expr.eval (massJet m) (gammaExpr s 1 b c) x := by
  unfold christoffel
  simp_rw (config := {congrConsts := false}) [coordinateD_metric s m hm x hr]
  rcases hs with rfl | rfl <;> fin_cases b <;> fin_cases c <;>
    simp (config := {congrConsts := false}) [inverseMetric,metricExpr,gammaExpr,Expr.eval,Expr.d,massJet,
      Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

private theorem christoffel_eq_eval_case2 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (b c : Fin 4) :
    christoffel s m x 2 b c = Expr.eval (massJet m) (gammaExpr s 2 b c) x := by
  unfold christoffel
  simp_rw (config := {congrConsts := false}) [coordinateD_metric s m hm x hr]
  rcases hs with rfl | rfl <;> fin_cases b <;> fin_cases c <;>
    simp (config := {congrConsts := false}) [inverseMetric,metricExpr,gammaExpr,Expr.eval,Expr.d,massJet,
      Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

private theorem christoffel_eq_eval_case3 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (b c : Fin 4) :
    christoffel s m x 3 b c = Expr.eval (massJet m) (gammaExpr s 3 b c) x := by
  unfold christoffel
  simp_rw (config := {congrConsts := false}) [coordinateD_metric s m hm x hr]
  rcases hs with rfl | rfl <;> fin_cases b <;> fin_cases c <;>
    simp (config := {congrConsts := false}) [inverseMetric,metricExpr,gammaExpr,Expr.eval,Expr.d,massJet,
      Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

theorem christoffel_eq_eval (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (a b c : Fin 4) :
    christoffel s m x a b c = Expr.eval (massJet m) (gammaExpr s a b c) x := by
  fin_cases a
  · exact christoffel_eq_eval_case0 s m hm x hs hr hθ b c
  · exact christoffel_eq_eval_case1 s m hm x hs hr hθ b c
  · exact christoffel_eq_eval_case2 s m hm x hs hr hθ b c
  · exact christoffel_eq_eval_case3 s m hm x hs hr hθ b c

/-- The earned connection table holds on a whole coordinate neighborhood. -/
theorem christoffel_eventuallyEq (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (a b c : Fin 4) :
    (fun y => christoffel s m y a b c)=ᶠ[𝓝 x]
      Expr.eval (massJet m) (gammaExpr s a b c) := by
  have hc1 : Continuous (fun y : Coord => y 1) := continuous_apply 1
  have hc2 : Continuous (fun y : Coord => Real.sin (y 2)) :=
    Real.continuous_sin.comp (continuous_apply 2)
  have hnr := hc1.continuousAt.eventually_ne hr
  have hnt := hc2.continuousAt.eventually_ne hθ
  filter_upwards [hnr,hnt] with y hyr hyt
  exact christoffel_eq_eval s m hm y hs hyr hyt a b c

/-- The actual connection derivative, not differentiation of a pointwise
jet surrogate. Continuity of the update line transports the proved germ. -/
theorem coordinateD_christoffel (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (k a b c : Fin 4) :
    coordinateD (fun y => christoffel s m y a b c) x k =
      Expr.eval (massJet m) (Expr.d k (gammaExpr s a b c)) x := by
  have hup : Tendsto (Function.update x k) (𝓝 (x k)) (𝓝 x) := by
    simpa (config := {congrConsts := false}) only [Function.update_eq_self] using
      (hasDerivAt_update x k (x k)).continuousAt.tendsto
  have heq := (christoffel_eventuallyEq s m hm x hs hr hθ a b c).comp_tendsto hup
  change deriv (fun z => christoffel s m (Function.update x k z) a b c) (x k)=_
  have hd : deriv (fun z => christoffel s m (Function.update x k z) a b c) (x k) =
      deriv (fun z => Expr.eval (massJet m) (gammaExpr s a b c) (Function.update x k z)) (x k) :=
    heq.deriv_eq
  rw [hd]
  exact (Expr.hasDerivAt_eval_update (massJet m) (gammaExpr s a b c) x k
    (gammaExpr_regular s m hm a b c) (gammaExpr_good s m x hr hθ a b c)).deriv

theorem christoffel_torsion_free (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (a b c : Fin 4) : christoffel s m x a b c=christoffel s m x a c b := by
  rw [christoffel_eq_eval s m hm x hs hr hθ,christoffel_eq_eval s m hm x hs hr hθ]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Coordinate metric compatibility is derived from the same actual metric
derivatives and computed coefficients; it is not a structure field. -/
private theorem christoffel_metric_compatible_case0 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (i j : Fin 4) :
    coordinateD (fun y => metric s m y i j) x 0 =
      ∑ a, (metric s m x a j*christoffel s m x a 0 i+
        metric s m x i a*christoffel s m x a 0 j) := by
  rw [coordinateD_metric s m hm x hr]
  simp_rw (config := {congrConsts := false}) [christoffel_eq_eval s m hm x hs hr hθ]
  rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [metric,metricExpr,gammaExpr,Expr.eval,Expr.d,massJet,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

private theorem christoffel_metric_compatible_case1 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (i j : Fin 4) :
    coordinateD (fun y => metric s m y i j) x 1 =
      ∑ a, (metric s m x a j*christoffel s m x a 1 i+
        metric s m x i a*christoffel s m x a 1 j) := by
  rw [coordinateD_metric s m hm x hr]
  simp_rw (config := {congrConsts := false}) [christoffel_eq_eval s m hm x hs hr hθ]
  rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [metric,metricExpr,gammaExpr,Expr.eval,Expr.d,massJet,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

private theorem christoffel_metric_compatible_case2 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (i j : Fin 4) :
    coordinateD (fun y => metric s m y i j) x 2 =
      ∑ a, (metric s m x a j*christoffel s m x a 2 i+
        metric s m x i a*christoffel s m x a 2 j) := by
  rw [coordinateD_metric s m hm x hr]
  simp_rw (config := {congrConsts := false}) [christoffel_eq_eval s m hm x hs hr hθ]
  rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [metric,metricExpr,gammaExpr,Expr.eval,Expr.d,massJet,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

private theorem christoffel_metric_compatible_case3 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (i j : Fin 4) :
    coordinateD (fun y => metric s m y i j) x 3 =
      ∑ a, (metric s m x a j*christoffel s m x a 3 i+
        metric s m x i a*christoffel s m x a 3 j) := by
  rw [coordinateD_metric s m hm x hr]
  simp_rw (config := {congrConsts := false}) [christoffel_eq_eval s m hm x hs hr hθ]
  rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [metric,metricExpr,gammaExpr,Expr.eval,Expr.d,massJet,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;> ring

theorem christoffel_metric_compatible (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (k i j : Fin 4) :
    coordinateD (fun y => metric s m y i j) x k =
      ∑ a, (metric s m x a j*christoffel s m x a k i+
        metric s m x i a*christoffel s m x a k j) := by
  fin_cases k
  · exact christoffel_metric_compatible_case0 s m hm x hs hr hθ i j
  · exact christoffel_metric_compatible_case1 s m hm x hs hr hθ i j
  · exact christoffel_metric_compatible_case2 s m hm x hs hr hθ i j
  · exact christoffel_metric_compatible_case3 s m hm x hs hr hθ i j

/-- Convention R^a_bcd = partial_c Gamma^a_bd - partial_d Gamma^a_bc
  + Gamma^a_ec Gamma^e_bd - Gamma^a_ed Gamma^e_bc.
All partials here act on the ACTUAL metric-derived connection field. -/
def riemann (s : ℝ) (m : ℝ → ℝ) (x : Coord) (a b c d : Fin 4) : ℝ :=
  coordinateD (fun y => christoffel s m y a b d) x c -
  coordinateD (fun y => christoffel s m y a b c) x d +
    ∑ e, (christoffel s m x a e c*christoffel s m x e b d-
      christoffel s m x a e d*christoffel s m x e b c)

def ricci (s : ℝ) (m : ℝ → ℝ) (x : Coord) (b d : Fin 4) : ℝ :=
  ∑ a, riemann s m x a b a d

def scalar (s : ℝ) (m : ℝ → ℝ) (x : Coord) : ℝ :=
  ∑ b, ∑ d, inverseMetric s m x b d*ricci s m x b d

def einstein (s : ℝ) (m : ℝ → ℝ) (x : Coord) (b d : Fin 4) : ℝ :=
  ricci s m x b d-metric s m x b d*scalar s m x/2

/-- First coordinate Ricci law for a genuinely twice-differentiable real
mass history. The second mass derivative cancels in the actual contraction. -/
private theorem ricci_formula_case0 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (d : Fin 4) :
    ricci s m x 0 d = if 0=0 ∧ d=0 then 2*s*deriv m (x 0)/(x 1)^2 else 0 := by
  unfold ricci riemann
  simp_rw (config := {congrConsts := false}) [coordinateD_christoffel s m hm x hs hr hθ,
    christoffel_eq_eval s m hm x hs hr hθ]
  rcases hs with rfl | rfl <;> fin_cases d <;>
    simp (config := {congrConsts := false}) [gammaExpr,Expr.eval,Expr.d,massJet,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;>
    ring_nf <;>
    simp (config := {congrConsts := false}) [Real.cos_sq'] <;> ring

private theorem ricci_formula_case1 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (d : Fin 4) :
    ricci s m x 1 d = if 1=0 ∧ d=0 then 2*s*deriv m (x 0)/(x 1)^2 else 0 := by
  unfold ricci riemann
  simp_rw (config := {congrConsts := false}) [coordinateD_christoffel s m hm x hs hr hθ,
    christoffel_eq_eval s m hm x hs hr hθ]
  rcases hs with rfl | rfl <;> fin_cases d <;>
    simp (config := {congrConsts := false}) [gammaExpr,Expr.eval,Expr.d,massJet,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;>
    ring_nf <;>
    simp (config := {congrConsts := false}) [Real.cos_sq'] <;> ring

private theorem ricci_formula_case2 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (d : Fin 4) :
    ricci s m x 2 d = if 2=0 ∧ d=0 then 2*s*deriv m (x 0)/(x 1)^2 else 0 := by
  unfold ricci riemann
  simp_rw (config := {congrConsts := false}) [coordinateD_christoffel s m hm x hs hr hθ,
    christoffel_eq_eval s m hm x hs hr hθ]
  rcases hs with rfl | rfl <;> fin_cases d <;>
    simp (config := {congrConsts := false}) [gammaExpr,Expr.eval,Expr.d,massJet,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;>
    ring_nf <;>
    simp (config := {congrConsts := false}) [Real.cos_sq'] <;> ring

private theorem ricci_formula_case3 (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (d : Fin 4) :
    ricci s m x 3 d = if 3=0 ∧ d=0 then 2*s*deriv m (x 0)/(x 1)^2 else 0 := by
  unfold ricci riemann
  simp_rw (config := {congrConsts := false}) [coordinateD_christoffel s m hm x hs hr hθ,
    christoffel_eq_eval s m hm x hs hr hθ]
  rcases hs with rfl | rfl <;> fin_cases d <;>
    simp (config := {congrConsts := false}) [gammaExpr,Expr.eval,Expr.d,massJet,Fin.sum_univ_succ] <;>
    field_simp [hr,hθ] <;>
    ring_nf <;>
    simp (config := {congrConsts := false}) [Real.cos_sq'] <;> ring

theorem ricci_formula (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (b d : Fin 4) :
    ricci s m x b d = if b=0 ∧ d=0 then 2*s*deriv m (x 0)/(x 1)^2 else 0 := by
  fin_cases b
  · simpa (config := {congrConsts := false}) using ricci_formula_case0 s m hm x hs hr hθ d
  · simpa (config := {congrConsts := false}) using ricci_formula_case1 s m hm x hs hr hθ d
  · simpa (config := {congrConsts := false}) using ricci_formula_case2 s m hm x hs hr hθ d
  · simpa (config := {congrConsts := false}) using ricci_formula_case3 s m hm x hs hr hθ d

theorem scalar_zero (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0) :
    scalar s m x=0 := by
  unfold scalar
  simp_rw (config := {congrConsts := false}) [ricci_formula s m hm x hs hr hθ]
  simp (config := {congrConsts := false}) [inverseMetric,Fin.sum_univ_succ]

theorem einstein_formula (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hr : x 1≠0) (hθ : Real.sin (x 2)≠0)
    (b d : Fin 4) :
    einstein s m x b d = if b=0 ∧ d=0 then 2*s*deriv m (x 0)/(x 1)^2 else 0 := by
  rw [einstein,scalar_zero s m hm x hs hr hθ]
  simpa (config := {congrConsts := false}) using ricci_formula s m hm x hs hr hθ b d

/-- The matrix identity acts on EVERY coordinate tangent pair. -/
theorem ricci_pairing (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hx : x∈domain) (u v : Coord) :
    (∑ b, ∑ d, ricci s m x b d*u b*v d)=
      (2*s*deriv m (x 0)/(x 1)^2)*u 0*v 0 := by
  simp_rw (config := {congrConsts := false}) [ricci_formula s m hm x hs (ne_of_gt hx.1) hx.2]
  simp (config := {congrConsts := false}) [Fin.sum_univ_succ]

theorem einstein_pairing (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hx : x∈domain) (u v : Coord) :
    (∑ b, ∑ d, einstein s m x b d*u b*v d)=
      (2*s*deriv m (x 0)/(x 1)^2)*u 0*v 0 := by
  simp_rw (config := {congrConsts := false}) [einstein_formula s m hm x hs (ne_of_gt hx.1) hx.2]
  simp (config := {congrConsts := false}) [Fin.sum_univ_succ]

/-- Discriminating constant-history control: not an assumed vacuum field. -/
theorem constant_mass_ricci_zero (s M : ℝ) (x : Coord)
    (hs : s=1 ∨ s= -1) (hx : x∈domain) (b d : Fin 4) :
    ricci s (fun _ => M) x b d=0 := by
  rw [ricci_formula s (fun _ => M) contDiff_const x hs (ne_of_gt hx.1) hx.2]
  simp (config := {congrConsts := false})

/-- A radial null test with dt=1, independently fixed from the metric. -/
def nullTest (s : ℝ) (m : ℝ → ℝ) (x : Coord) : Coord :=
  ![1,s*(1-2*m (x 0)/(x 1))/2,0,0]

theorem nullTest_is_null (s : ℝ) (m : ℝ → ℝ) (x : Coord)
    (hs : s=1 ∨ s= -1) :
    (∑ i, ∑ j, metric s m x i j*nullTest s m x i*nullTest s m x j)=0 := by
  rcases hs with rfl | rfl <;> simp (config := {congrConsts := false}) [metric,nullTest,Fin.sum_univ_succ] <;> ring

theorem einstein_null_readout (s : ℝ) (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hs : s=1 ∨ s= -1) (hx : x∈domain) :
    (∑ b, ∑ d, einstein s m x b d*nullTest s m x b*nullTest s m x d)=
      2*s*deriv m (x 0)/(x 1)^2 := by
  rw [einstein_pairing s m hm x hs hx]
  simp (config := {congrConsts := false}) [nullTest]

/-- A decreasing real mass has positive outgoing null Einstein readout.
No source law or quantum interpretation is assumed or inferred. -/
theorem outgoing_loss_flux_positive (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hx : x∈domain) (hd : deriv m (x 0)<0) :
    0 < ∑ b, ∑ d, einstein (-1) m x b d*nullTest (-1) m x b*nullTest (-1) m x d := by
  rw [einstein_null_readout (-1) m hm x (Or.inr rfl) hx]
  apply div_pos _ (sq_pos_of_pos hx.1)
  nlinarith

theorem ingoing_loss_flux_negative (m : ℝ → ℝ) (hm : ContDiff ℝ 2 m)
    (x : Coord) (hx : x∈domain) (hd : deriv m (x 0)<0) :
    (∑ b, ∑ d, einstein 1 m x b d*nullTest 1 m x b*nullTest 1 m x d)<0 := by
  rw [einstein_null_readout 1 m hm x (Or.inl rfl) hx]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hx.1)
  nlinarith

end SixBirdsQGGR.Continuum.C2NullMassLossRicci

end
