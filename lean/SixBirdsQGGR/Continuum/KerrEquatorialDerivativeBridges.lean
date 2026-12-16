import SixBirdsQGGR.Continuum.KerrRingCurvature
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
P5172 SOURCE ONLY. Original milestone V2.C2.FAMILY.
Actual analytic derivatives of the unrestricted four-dimensional EF metric.
P5167 is a SOURCE-ONLY dependency, not accepted evidence. Root owns all
compilation/axiom checks. No compiler, generator, SymPy premise, or native
intrinsic-curvature identification is used by this construction.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped BigOperators Topology Classical
namespace SixBirdsQGGR.Continuum.C2KerrEquatorialDerivativeBridges
open C2KerrRingCurvature

/-! A small expression calculus. Its derivative theorem below is proved
from Mathlib's genuine HasDerivAt rules, including the EXACT coordinateD
Function.update line. Good records only nonzero denominators, never a
derivative, curvature formula, or desired target equality. -/
inductive Expr where
  | const : ℝ → Expr
  | coord : Fin 4 → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | neg : Expr → Expr
  | inv : Expr → Expr
  | sin : Expr → Expr
  | cos : Expr → Expr

namespace Expr
noncomputable def eval : Expr → Coord → ℝ
  | .const c,_ => c
  | .coord i,x => x i
  | .add e f,x => eval e x+eval f x
  | .mul e f,x => eval e x*eval f x
  | .neg e,x => -eval e x
  | .inv e,x => (eval e x)⁻¹
  | .sin e,x => Real.sin (eval e x)
  | .cos e,x => Real.cos (eval e x)

noncomputable def Good : Expr → Coord → Prop
  | .const _,_ => True
  | .coord _,_ => True
  | .add e f,x => Good e x ∧ Good f x
  | .mul e f,x => Good e x ∧ Good f x
  | .neg e,x => Good e x
  | .inv e,x => Good e x ∧ eval e x≠0
  | .sin e,x => Good e x
  | .cos e,x => Good e x

noncomputable def d (k : Fin 4) : Expr → Expr
  | .const _ => .const 0
  | .coord i => .const (if k=i then 1 else 0)
  | .add e f => .add (d k e) (d k f)
  | .mul e f => .add (.mul (d k e) f) (.mul e (d k f))
  | .neg e => .neg (d k e)
  | .inv e => .mul (.neg (d k e)) (.inv (.mul e e))
  | .sin e => .mul (.cos e) (d k e)
  | .cos e => .mul (.neg (.sin e)) (d k e)

theorem eval_analyticAt (e : Expr) (x : Coord) (hg : Good e x) :
    AnalyticAt ℝ (eval e) x := by
  induction e with
  | const c => exact analyticAt_const
  | coord i =>
    change AnalyticAt ℝ (fun y : Coord => y i) x
    exact (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x
  | add e f he hf => exact (he hg.1).add (hf hg.2)
  | mul e f he hf => exact (he hg.1).mul (hf hg.2)
  | neg e he => exact (he hg).neg
  | inv e he => exact (he hg.1).inv hg.2
  | sin e he => exact Real.analyticAt_sin.comp (he hg)
  | cos e he => exact Real.analyticAt_cos.comp (he hg)

/-- Denominator admissibility holds on a whole neighborhood. This is the
step that permits another differentiation; equator-only equality would not. -/
theorem good_eventually (e : Expr) (x : Coord) (hg : Good e x) :
    ∀ᶠ y in 𝓝 x,Good e y := by
  induction e with
  | const c => exact Filter.Eventually.of_forall (fun _ => trivial)
  | coord i => exact Filter.Eventually.of_forall (fun _ => trivial)
  | add e f he hf =>
    filter_upwards [he hg.1,hf hg.2] with y hy hz
    exact ⟨hy,hz⟩
  | mul e f he hf =>
    filter_upwards [he hg.1,hf hg.2] with y hy hz
    exact ⟨hy,hz⟩
  | neg e he => exact he hg
  | inv e he =>
    have hn := (eval_analyticAt e x hg.1).continuousAt.eventually_ne hg.2
    filter_upwards [he hg.1,hn] with y hy hz
    exact ⟨hy,hz⟩
  | sin e he => exact he hg
  | cos e he => exact he hg

theorem good_d (e : Expr) (x : Coord) (k : Fin 4) (hg : Good e x) :
    Good (d k e) x := by
  induction e with
  | const c => trivial
  | coord i => trivial
  | add e f he hf => exact ⟨he hg.1,hf hg.2⟩
  | mul e f he hf => exact ⟨⟨he hg.1,hg.2⟩,⟨hg.1,hf hg.2⟩⟩
  | neg e he => exact he hg
  | inv e he => exact ⟨he hg.1,⟨⟨hg.1,hg.1⟩,mul_ne_zero hg.2 hg.2⟩⟩
  | sin e he => exact ⟨hg,he hg⟩
  | cos e he => exact ⟨hg,he hg⟩

/-- Genuine scalar chain/product/inverse derivatives along Function.update.
The base point is update x k (x k)=x, exactly as in P5167.coordinateD. -/
theorem hasDerivAt_eval_update (e : Expr) (x : Coord) (k : Fin 4)
    (hg : Good e x) :
    HasDerivAt (fun z : ℝ => eval e (Function.update x k z))
      (eval (d k e) x) (x k) := by
  induction e with
  | const c => simpa (config := {congrConsts := false}) only [eval,d] using hasDerivAt_const (x k) c
  | coord i =>
    by_cases h : k=i
    · subst i
      simpa (config := {congrConsts := false}) [eval,d] using hasDerivAt_id (x k)
    · have hi : i≠k := Ne.symm h
      simpa (config := {congrConsts := false}) [eval,d,h,Function.update_of_ne hi] using hasDerivAt_const (x k) (x i)
  | add e f he hf =>
    simpa (config := {congrConsts := false}) only [eval,d] using (he hg.1).add (hf hg.2)
  | mul e f he hf =>
    simpa (config := {congrConsts := false}) only [eval,d,Function.update_eq_self] using (he hg.1).mul (hf hg.2)
  | neg e he => simpa (config := {congrConsts := false}) only [eval,d] using (he hg).neg
  | inv e he =>
    have hn : eval e (Function.update x k (x k))≠0 := by simpa (config := {congrConsts := false}) using hg.2
    simpa (config := {congrConsts := false}) only [eval,d,Function.update_eq_self,pow_two,div_eq_mul_inv]
      using (he hg.1).inv hn
  | sin e he =>
    simpa (config := {congrConsts := false}) only [eval,d,Function.update_eq_self] using (he hg).sin
  | cos e he =>
    simpa (config := {congrConsts := false}) only [eval,d,Function.update_eq_self] using (he hg).cos

theorem coordinateD_eval (e : Expr) (x : Coord) (k : Fin 4) (hg : Good e x) :
    coordinateD (eval e) x k=eval (d k e) x :=
  (hasDerivAt_eval_update e x k hg).deriv

/-- The first coordinate derivative itself is analytic near every admissible
point, by a NEIGHBORHOOD identity with the proven derivative expression. -/
theorem coordinateD_analyticAt (e : Expr) (x : Coord) (k : Fin 4) (hg : Good e x) :
    AnalyticAt ℝ (fun y => coordinateD (eval e) y k) x := by
  have heq : (fun y => coordinateD (eval e) y k)=ᶠ[𝓝 x] eval (d k e) := by
    filter_upwards [good_eventually e x hg] with y hy
    exact coordinateD_eval e y k hy
  exact (analyticAt_congr heq).mpr (eval_analyticAt (d k e) x (good_d e x k hg))

/-- The second operator is d_k d_l, matching actualSecondJet's index order.
We transport the first-derivative identity along the actual update curve
using its proven continuity before taking another derivative. -/
theorem coordinateD_coordinateD_eval (e : Expr) (x : Coord) (k l : Fin 4)
    (hg : Good e x) :
    coordinateD (fun y => coordinateD (eval e) y l) x k=eval (d k (d l e)) x := by
  have hup : Tendsto (Function.update x k) (𝓝 (x k)) (𝓝 x) := by
    simpa (config := {congrConsts := false}) only [Function.update_eq_self] using
      (hasDerivAt_update x k (x k)).continuousAt.tendsto
  have hn := hup.eventually (good_eventually e x hg)
  have heq : (fun z : ℝ => coordinateD (eval e) (Function.update x k z) l)=ᶠ[𝓝 (x k)]
      (fun z : ℝ => eval (d l e) (Function.update x k z)) := by
    filter_upwards [hn] with z hz
    exact coordinateD_eval e (Function.update x k z) l hz
  change deriv (fun z : ℝ => coordinateD (eval e) (Function.update x k z) l) (x k)=_
  rw [heq.deriv_eq]
  exact (hasDerivAt_eval_update (d l e) x k (good_d e x l hg)).deriv
end Expr

/-! Encoding the actual unrestricted 4D coefficients. No target derivatives
or rational replacement coefficients are primitives of this encoding. -/
def squareExpr (e : Expr) : Expr := .mul e e
def sigmaExpr (a : ℝ) : Expr :=
  .add (squareExpr (.coord 1)) (.mul (.const (a^2)) (squareExpr (.cos (.coord 2))))
def qExpr : Expr := squareExpr (.sin (.coord 2))
def hExpr (M a : ℝ) : Expr :=
  .mul (.mul (.const (2*M)) (.coord 1)) (.inv (sigmaExpr a))
def metricExpr (s M a : ℝ) : Matrix (Fin 4) (Fin 4) Expr :=
  let S := sigmaExpr a
  let Q := qExpr
  let H := hExpr M a
  let Z := Expr.const 0
  let B := Expr.mul (.const (-a)) (.mul H Q)
  let C := Expr.mul (.const (-s*a)) Q
  !![Expr.add H (.const (-1)),.const s,Z,B;
     .const s,Z,Z,C;
     Z,Z,S,Z;
     B,C,Z,Expr.add (.mul S Q) (.mul (.const (a^2))
       (.mul (.add (.const 1) H) (squareExpr Q)))]

def Sigma (a : ℝ) (x : Coord) : ℝ := (x 1)^2+a^2*(Real.cos (x 2))^2

theorem eval_metricExpr (s M a : ℝ) (x : Coord) (i j : Fin 4) :
    Expr.eval (metricExpr s M a i j) x=fullMetric s M a x i j := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false})
      [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.eval,fullMetric,
       div_eq_mul_inv,pow_two] <;> ring

theorem good_metricExpr (s M a : ℝ) (x : Coord) (i j : Fin 4) (hS : Sigma a x≠0) :
    Expr.Good (metricExpr s M a i j) x := by
  have h : x 1*x 1+a^2*(Real.cos (x 2)*Real.cos (x 2))≠0 := by
    simpa (config := {congrConsts := false}) only [Sigma,pow_two] using hS
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false})
      [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.Good,Expr.eval,h]

theorem equator_Sigma_ne_zero (a t r phi : ℝ) (hr : r≠0) :
    Sigma a (equatorPoint t r phi)≠0 := by
  simpa (config := {congrConsts := false}) [Sigma,equatorPoint] using pow_ne_zero 2 hr

/-- Genuine coefficient analyticity on the whole regular neighborhood,
before restriction to the equator, for arbitrary real s,M,a and radii. -/
theorem fullMetric_analyticAt (s M a : ℝ) (x : Coord) (i j : Fin 4) (hS : Sigma a x≠0) :
    AnalyticAt ℝ (fun y => fullMetric s M a y i j) x := by
  have hf : (fun y => fullMetric s M a y i j)=Expr.eval (metricExpr s M a i j) :=
    funext (fun y => (eval_metricExpr s M a y i j).symm)
  rw [hf]
  exact Expr.eval_analyticAt _ x (good_metricExpr s M a x i j hS)

theorem actualFirstJet_eq_expression (s M a : ℝ) (x : Coord) (k i j : Fin 4)
    (hS : Sigma a x≠0) :
    actualFirstJet s M a x k i j=Expr.eval (Expr.d k (metricExpr s M a i j)) x := by
  have hf : (fun y => fullMetric s M a y i j)=Expr.eval (metricExpr s M a i j) :=
    funext (fun y => (eval_metricExpr s M a y i j).symm)
  change coordinateD (fun y => fullMetric s M a y i j) x k=_
  rw [hf]
  exact Expr.coordinateD_eval _ x k (good_metricExpr s M a x i j hS)

theorem actualFirstJet_analyticAt (s M a : ℝ) (x : Coord) (l i j : Fin 4)
    (hS : Sigma a x≠0) :
    AnalyticAt ℝ (fun y => actualFirstJet s M a y l i j) x := by
  have hf : (fun y => fullMetric s M a y i j)=Expr.eval (metricExpr s M a i j) :=
    funext (fun y => (eval_metricExpr s M a y i j).symm)
  change AnalyticAt ℝ (fun y => coordinateD (fun z => fullMetric s M a z i j) y l) x
  rw [hf]
  exact Expr.coordinateD_analyticAt _ x l (good_metricExpr s M a x i j hS)

theorem actualSecondJet_eq_expression (s M a : ℝ) (x : Coord) (k l i j : Fin 4)
    (hS : Sigma a x≠0) :
    actualSecondJet s M a x k l i j=
      Expr.eval (Expr.d k (Expr.d l (metricExpr s M a i j))) x := by
  have hf : (fun y => fullMetric s M a y i j)=Expr.eval (metricExpr s M a i j) :=
    funext (fun y => (eval_metricExpr s M a y i j).symm)
  change coordinateD (fun y => coordinateD (fun z => fullMetric s M a z i j) y l) x k=_
  rw [hf]
  exact Expr.coordinateD_coordinateD_eval _ x k l (good_metricExpr s M a x i j hS)

/-! Only now do we evaluate the proved unrestricted derivative expressions
at theta=pi/2. The finite cases cover ALL four tensor/derivative indices. -/
theorem expression_first_radial (s M a t r phi : ℝ) (hr : r≠0) (i j : Fin 4) :
    Expr.eval (Expr.d 1 (metricExpr s M a i j)) (equatorPoint t r phi)=
      radialFirst s M a r i j := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false})
      [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.d,Expr.eval,
       equatorPoint,radialFirst] <;> field_simp [hr] <;> ring

theorem expression_first_transverse (s M a t r phi : ℝ) (i j : Fin 4) :
    Expr.eval (Expr.d 2 (metricExpr s M a i j)) (equatorPoint t r phi)=0 := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false})
      [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.d,Expr.eval,equatorPoint]

theorem expression_first_inactive (s M a : ℝ) (x : Coord) (k i j : Fin 4)
    (h1 : k≠1) (h2 : k≠2) :
    Expr.eval (Expr.d k (metricExpr s M a i j)) x=0 := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false})
      [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.d,Expr.eval,h1,h2]

theorem expression_second_radial (s M a t r phi : ℝ) (hr : r≠0) (i j : Fin 4) :
    Expr.eval (Expr.d 1 (Expr.d 1 (metricExpr s M a i j))) (equatorPoint t r phi)=
      radialSecond s M a r i j := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false})
      [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.d,Expr.eval,
       equatorPoint,radialSecond] <;> field_simp [hr] <;> ring

theorem expression_second_transverse (s M a t r phi : ℝ) (hr : r≠0) (i j : Fin 4) :
    Expr.eval (Expr.d 2 (Expr.d 2 (metricExpr s M a i j))) (equatorPoint t r phi)=
      transverseSecond s M a r i j := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false})
      [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.d,Expr.eval,
       equatorPoint,transverseSecond] <;> field_simp [hr] <;> ring

theorem expression_second_radial_transverse (s M a t r phi : ℝ) (i j : Fin 4) :
    Expr.eval (Expr.d 1 (Expr.d 2 (metricExpr s M a i j))) (equatorPoint t r phi)=0 := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false})
      [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.d,Expr.eval,equatorPoint]

theorem expression_second_transverse_radial (s M a t r phi : ℝ) (i j : Fin 4) :
    Expr.eval (Expr.d 2 (Expr.d 1 (metricExpr s M a i j))) (equatorPoint t r phi)=0 := by
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false})
      [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.d,Expr.eval,equatorPoint]

theorem expression_second_inactive (s M a : ℝ) (x : Coord) (k l i j : Fin 4)
    (h : (k≠1 ∧ k≠2) ∨ (l≠1 ∧ l≠2)) :
    Expr.eval (Expr.d k (Expr.d l (metricExpr s M a i j))) x=0 := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp (config := {congrConsts := false})
        [metricExpr,hExpr,sigmaExpr,qExpr,squareExpr,Expr.d,Expr.eval,h1,h2]

theorem expression_first_eq_table (s M a t r phi : ℝ) (hr : r≠0) (k i j : Fin 4) :
    Expr.eval (Expr.d k (metricExpr s M a i j)) (equatorPoint t r phi)=
      firstJet s M a r k i j := by
  fin_cases k
  · simpa (config := {congrConsts := false}) [firstJet] using
      expression_first_inactive s M a (equatorPoint t r phi) 0 i j (by decide) (by decide)
  · simpa (config := {congrConsts := false}) [firstJet] using expression_first_radial s M a t r phi hr i j
  · simpa (config := {congrConsts := false}) [firstJet] using expression_first_transverse s M a t r phi i j
  · simpa (config := {congrConsts := false}) [firstJet] using
      expression_first_inactive s M a (equatorPoint t r phi) 3 i j (by decide) (by decide)

theorem expression_second_eq_table (s M a t r phi : ℝ) (hr : r≠0) (k l i j : Fin 4) :
    Expr.eval (Expr.d k (Expr.d l (metricExpr s M a i j))) (equatorPoint t r phi)=
      secondJet s M a r k l i j := by
  by_cases hk : k=1 ∨ k=2
  · by_cases hl : l=1 ∨ l=2
    · rcases hk with rfl | rfl <;> rcases hl with rfl | rfl
      · simpa (config := {congrConsts := false}) [secondJet] using expression_second_radial s M a t r phi hr i j
      · simpa (config := {congrConsts := false}) [secondJet] using expression_second_radial_transverse s M a t r phi i j
      · simpa (config := {congrConsts := false}) [secondJet] using expression_second_transverse_radial s M a t r phi i j
      · simpa (config := {congrConsts := false}) [secondJet] using expression_second_transverse s M a t r phi hr i j
    · have hl1 : l≠1 := fun h => hl (Or.inl h)
      have hl2 : l≠2 := fun h => hl (Or.inr h)
      simpa (config := {congrConsts := false}) [secondJet,hl1,hl2] using expression_second_inactive s M a
        (equatorPoint t r phi) k l i j (Or.inr ⟨hl1,hl2⟩)
  · have hk1 : k≠1 := fun h => hk (Or.inl h)
    have hk2 : k≠2 := fun h => hk (Or.inr h)
    simpa (config := {congrConsts := false}) [secondJet,hk1,hk2] using expression_second_inactive s M a
      (equatorPoint t r phi) k l i j (Or.inl ⟨hk1,hk2⟩)

/-- Original missing first-derivative target, with all indices and arbitrary
real EF sign and radius. There is no supplied derivative identity premise. -/
theorem actualFirstJet_at_equator (s M a t r phi : ℝ) (hr : r≠0) (k i j : Fin 4) :
    actualFirstJet s M a (equatorPoint t r phi) k i j=firstJet s M a r k i j := by
  rw [actualFirstJet_eq_expression s M a _ k i j (equator_Sigma_ne_zero a t r phi hr)]
  exact expression_first_eq_table s M a t r phi hr k i j

/-- Original missing second-derivative target. The first derivative was
identified on a regular neighborhood and differentiated there, BEFORE
theta=pi/2 was imposed. Both mixed orders and all zero directions are covered. -/
theorem actualSecondJet_at_equator (s M a t r phi : ℝ) (hr : r≠0) (k l i j : Fin 4) :
    actualSecondJet s M a (equatorPoint t r phi) k l i j=secondJet s M a r k l i j := by
  rw [actualSecondJet_eq_expression s M a _ k l i j (equator_Sigma_ne_zero a t r phi hr)]
  exact expression_second_eq_table s M a t r phi hr k l i j

end SixBirdsQGGR.Continuum.C2KerrEquatorialDerivativeBridges
end
