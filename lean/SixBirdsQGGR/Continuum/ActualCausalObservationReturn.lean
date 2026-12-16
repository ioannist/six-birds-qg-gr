import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualFourierEinstein
import SixBirdsQGGR.Continuum.ActualCurvatureVariation
import SixBirdsQGGR.Continuum.C4NativeMetricReconstruction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

/-!
P6639 SOURCE PROPOSAL. ROOT owns all compilation and qualification.

The actual arc alphabet has ambient derivatives at EVERY point of [0,1];
there is no continuity or integrability assumption on its velocity. The
carrier is all Fin4 -> R, including the completion's timelike line.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000

open Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal NNReal Matrix Classical

namespace SixBirdsQGGR.Continuum.P6639

abbrev E := Fin 4 → ℝ
abbrev Mat := C4NativeMetricReconstruction.Metric
abbrev Field := E → Mat

private abbrev rawMatrixNormedGroup : NormedAddCommGroup Mat :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedGroup
private abbrev rawMatrixNormedSpace : NormedSpace ℝ Mat :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedSpace
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

private theorem norm_le_sub_norm_add (u v : E) : ‖u‖ ≤ ‖u-v‖+‖v‖ := by
  calc
    ‖u‖ = ‖(u-v)+v‖ := by rw [sub_add_cancel]
    _ ≤ ‖u-v‖+‖v‖ := norm_add_le _ _

def B (g : Mat) (v w : E) : ℝ := ∑ i, ∑ j, v i * g i j * w j
def Q (g : Mat) (v : E) : ℝ := B g v v
def e0 : E := ![1, 0, 0, 0]
def space (v : E) : E := ![0, v 1, v 2, v 3]
def flat : Mat := !![-1, 0, 0, 0; 0, 1, 0, 0;
  0, 0, 1, 0; 0, 0, 0, 1]
def squareSum (v : E) : ℝ := ∑ i, v i ^ 2
def coefficientMass (g : Mat) : ℝ := ∑ i, ∑ j, |g i j|

def Future (g : Field) (x v : E) : Prop := 0 ≤ v 0 ∧ Q (g x) v ≤ 0

structure FutureArc (g : Field) where
  curve : ℝ → E
  velocity : ℝ → E
  derivative : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt curve (velocity t) t
  future : ∀ t ∈ Icc (0 : ℝ) 1, Future g (curve t) (velocity t)

def ArcStep (g : Field) (p q : E) : Prop :=
  ∃ a : FutureArc g, a.curve 0 = p ∧ a.curve 1 = q

/-- Literal finite concatenations of actual differentiable future arcs. -/
def NativeOrder (g : Field) : E → E → Prop := Relation.ReflTransGen (ArcStep g)

private theorem Q_smul (g : Mat) (a : ℝ) (v : E) :
    Q g (a • v) = a ^ 2 * Q g v := by
  simp only [Q, B, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem B_sub_left (g : Mat) (u v w : E) :
    B g (u-v) w = B g u w - B g v w := by
  simp only [B, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem B_sub_right (g : Mat) (u v w : E) :
    B g u (v-w) = B g u v - B g u w := by
  simp only [B, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem Q_flat (v : E) :
    Q flat v = -(v 0)^2+(v 1)^2+(v 2)^2+(v 3)^2 := by
  simp [Q, B, flat, Fin.sum_univ_succ]
  ring

private theorem space_zero (v : E) : space v 0 = 0 := rfl

private theorem squareSum_nonneg (v : E) : 0 ≤ squareSum v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

private theorem abs_component_le_norm (v : E) (i : Fin 4) : |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i

private theorem norm_square_le_four_squareSum (v : E) :
    ‖v‖ ^ 2 ≤ 4 * squareSum v := by
  let a : ℝ := |v 0|+|v 1|+|v 2|+|v 3|
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hn : ‖v‖ ≤ a := by
    apply (pi_norm_le_iff_of_nonneg ha).2
    intro i
    fin_cases i <;> simp only [Real.norm_eq_abs] <;>
      dsimp [a] <;> linarith [abs_nonneg (v 0), abs_nonneg (v 1),
        abs_nonneg (v 2), abs_nonneg (v 3)]
  have hsq : a^2 ≤ 4*squareSum v := by
    dsimp [a, squareSum]
    simp [Fin.sum_univ_succ]
    nlinarith [sq_nonneg (|v 0|-|v 1|), sq_nonneg (|v 0|-|v 2|),
      sq_nonneg (|v 0|-|v 3|), sq_nonneg (|v 1|-|v 2|),
      sq_nonneg (|v 1|-|v 3|), sq_nonneg (|v 2|-|v 3|),
      sq_abs (v 0), sq_abs (v 1), sq_abs (v 2), sq_abs (v 3)]
  exact (sq_le_sq₀ (norm_nonneg v) ha).2 hn |>.trans hsq

private theorem bilinear_bound (g : Mat) (v w : E) :
    |B g v w| ≤ coefficientMass g * ‖v‖ * ‖w‖ := by
  calc
    |B g v w| ≤ ∑ i, ∑ j, |v i * g i j * w j| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |g i j| * ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul]
      calc
        |v i| *|g i j| *|w j| ≤ ‖v‖*|g i j| *‖w‖ := by
          gcongr
          · exact abs_component_le_norm v i
          · exact abs_component_le_norm w j
        _ = |g i j| *‖v‖*‖w‖ := by ring
    _ = coefficientMass g * ‖v‖ * ‖w‖ := by
      simp only [coefficientMass, Finset.sum_mul]

def Near (g : Field) : Prop :=
  ∀ x v, |Q (g x) v-Q flat v| ≤ (1/4 : ℝ)*squareSum v

def Speed (g : Field) : Prop :=
  ∀ x v, Future g x v → ‖v‖ ≤ 2*v 0

private theorem near_speed (g : Field) (hn : Near g) : Speed g := by
  intro x v hv
  have h := (abs_le.mp (hn x v)).1
  rw [Q_flat] at h
  have hs : (v 1)^2+(v 2)^2+(v 3)^2 ≤ (5/3 : ℝ)*(v 0)^2 := by
    simp [squareSum, Fin.sum_univ_succ] at h
    nlinarith [hv.2]
  apply (pi_norm_le_iff_of_nonneg (by nlinarith [hv.1] : 0 ≤ 2*v 0)).2
  intro i
  have hsq : (v i)^2 ≤ 4*(v 0)^2 := by
    fin_cases i
    · change (v 0)^2 ≤ 4*(v 0)^2
      nlinarith [sq_nonneg (v 0)]
    · change (v 1)^2 ≤ 4*(v 0)^2
      nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
    · change (v 2)^2 ≤ 4*(v 0)^2
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)]
    · change (v 3)^2 ≤ 4*(v 0)^2
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (v i), abs_nonneg (v i), hv.1]

private theorem future_zero_time (g : Field) (hs : Speed g) (x v : E)
    (hv : Future g x v) (ht : v 0 = 0) : v = 0 := by
  apply norm_eq_zero.mp
  have h := hs x v hv
  rw [ht] at h
  exact le_antisymm (by linarith) (norm_nonneg v)

namespace FutureArc

variable {g : Field}

def restrict (a : FutureArc g) (s t : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    FutureArc g where
  curve r := a.curve (s+(t-s)*r)
  velocity r := (t-s) • a.velocity (s+(t-s)*r)
  derivative r hr := by
    have hz : s+(t-s)*r ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2,
        mul_nonneg (sub_nonneg.mpr hst) hr.1,
        mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hr.2)]
    simpa only [Function.comp_apply, smul_eq_mul, mul_one] using
      (a.derivative _ hz).scomp r
        (((hasDerivAt_id r).const_mul (t-s)).const_add s)
  future r hr := by
    have hz : s+(t-s)*r ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2,
        mul_nonneg (sub_nonneg.mpr hst) hr.1,
        mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hr.2)]
    have hf := a.future _ hz
    refine ⟨?_, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr hst) hf.1
    · rw [Q_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hf.2

theorem linear_mono (a : FutureArc g) (L : E →L[ℝ] ℝ)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ L (a.velocity t)) :
    MonotoneOn (fun t => L (a.curve t)) (Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro t ht
    exact (L.hasFDerivAt.comp_hasDerivAt t (a.derivative t ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (L.hasFDerivAt.comp_hasDerivAt t
      (a.derivative t (interior_subset ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    have hd := (L.hasFDerivAt.comp_hasDerivAt t
      (a.derivative t (interior_subset ht))).deriv
    change deriv (L ∘ a.curve) t ≥ 0
    rw [hd]
    exact hL t (interior_subset ht)

theorem point_orders (a : FutureArc g) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    NativeOrder g (a.curve 0) (a.curve t) ∧
      NativeOrder g (a.curve t) (a.curve 1) := by
  constructor
  · apply Relation.ReflTransGen.single
    refine ⟨a.restrict 0 t ⟨le_rfl, by norm_num⟩ ht ht.1, ?_, ?_⟩ <;>
      simp [restrict]
  · apply Relation.ReflTransGen.single
    refine ⟨a.restrict t 1 ht ⟨by norm_num, le_rfl⟩ ht.2, ?_, ?_⟩ <;>
      simp [restrict]

end FutureArc

private theorem order_linear_mono (g : Field) (L : E →L[ℝ] ℝ)
    (hL : ∀ x v, Future g x v → 0 ≤ L v) {p q : E}
    (hpq : NativeOrder g p q) : L p ≤ L q := by
  induction hpq with
  | refl => exact le_rfl
  | @tail q r hpq hqr ih =>
    obtain ⟨a, ha0, ha1⟩ := hqr
    have hm := a.linear_mono L (fun t ht => hL _ _ (a.future t ht))
    have h := hm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    change L (a.curve 0) ≤ L (a.curve 1) at h
    rw [ha0, ha1] at h
    exact ih.trans h

private def time : E →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private theorem order_speed (g : Field) (hs : Speed g) {p q : E}
    (hpq : NativeOrder g p q) :
    p 0 ≤ q 0 ∧ ‖q-p‖ ≤ 2*(q 0-p 0) := by
  have ht : p 0 ≤ q 0 := order_linear_mono g time
    (fun x v hv => hv.1) hpq
  refine ⟨ht, (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2*(q 0-p 0))).2 ?_⟩
  intro i
  have hplus := order_linear_mono g
    ((2 : ℝ) • time + ContinuousLinearMap.proj i)
    (fun x v hv => by
      have ha := (abs_component_le_norm v i).trans (hs x v hv)
      simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, time, smul_eq_mul] using
          (show 0 ≤ 2*v 0+v i by linarith [(abs_le.mp ha).1])) hpq
  have hminus := order_linear_mono g
    ((2 : ℝ) • time - ContinuousLinearMap.proj i)
    (fun x v hv => by
      have ha := (abs_component_le_norm v i).trans (hs x v hv)
      simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, time, smul_eq_mul] using
          (show 0 ≤ 2*v 0-v i by linarith [(abs_le.mp ha).2])) hpq
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, time,
    smul_eq_mul] at hplus hminus
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem order_linear_mono_interval (g : Field) (p q : E)
    (L : E →L[ℝ] ℝ) (hpq : NativeOrder g p q)
    (hL : ∀ z, NativeOrder g p z → NativeOrder g z q →
      ∀ v, Future g z v → 0 ≤ L v) : L p ≤ L q := by
  have aux : ∀ {a b : E}, NativeOrder g a b → NativeOrder g p a →
      NativeOrder g b q → L a ≤ L b := by
    intro a b hab
    induction hab with
    | refl => intros; exact le_rfl
    | @tail b c hab hbc ih =>
      intro hpa hcq
      have hbq : NativeOrder g b q :=
        (Relation.ReflTransGen.single hbc).trans hcq
      have habL := ih hpa hbq
      obtain ⟨arc, ha0, ha1⟩ := hbc
      have hm := arc.linear_mono L (fun t ht => by
        obtain ⟨h0t, ht1⟩ := arc.point_orders t ht
        rw [ha0] at h0t
        rw [ha1] at ht1
        exact hL _ (hpa.trans (hab.trans h0t)) (ht1.trans hcq)
          _ (arc.future t ht))
      have hbcL := hm ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
      change L (arc.curve 0) ≤ L (arc.curve 1) at hbcL
      rw [ha0, ha1] at hbcL
      exact habL.trans hbcL
  exact aux hpq Relation.ReflTransGen.refl Relation.ReflTransGen.refl

/-- The explicit supporting covector of a spatial quadratic sublevel.
Its existence is algebraic; no root, inverse or integrability premise. -/
def support (g : Mat) (u : E) (κ : ℝ) : E →L[ℝ] ℝ :=
  (g 0 0-Q g u-κ) • ContinuousLinearMap.proj 0 +
    ∑ j : Fin 3,
      (2*(g 0 j.succ+∑ i : Fin 3, u i.succ*g i.succ j.succ)) •
        ContinuousLinearMap.proj j.succ

private theorem support_identity (g : Mat)
    (hsym : ∀ i j, g i j = g j i) (u w : E) (hu : u 0 = 0) (κ : ℝ) :
    w 0 * support g u κ w =
      Q g w-κ*(w 0)^2-Q g (space w-w 0 • u) := by
  have h10 := hsym (1 : Fin 4) 0
  have h20 := hsym (2 : Fin 4) 0
  have h30 := hsym (3 : Fin 4) 0
  have h21 := hsym (2 : Fin 4) 1
  have h31 := hsym (3 : Fin 4) 1
  have h32 := hsym (3 : Fin 4) 2
  simp [support, Q, B, space, Fin.sum_univ_succ, hu,
    h10, h20, h30, h21, h31, h32, smul_eq_mul]
  ring

/-- Mean-value/convexity endpoint law for ACTUAL arbitrary differentiable
arc concatenations. The frozen tangent quadratic estimate is a local primitive
coefficient/cone input, not an assumed endpoint or observation conclusion. -/
theorem frozen_cone_endpoint (g : Field) (hs : Speed g) (p q : E) (G : Mat)
    (hsym : ∀ i j, G i j = G j i)
    (hsp : ∀ v : E, v 0 = 0 → 0 ≤ Q G v) (κ : ℝ)
    (hpq : NativeOrder g p q)
    (hcone : ∀ z, NativeOrder g p z → NativeOrder g z q →
      ∀ v, Future g z v → Q G v ≤ κ*(v 0)^2) :
    Q G (q-p) ≤ κ*(q 0-p 0)^2 := by
  have hspeed := order_speed g hs hpq
  by_cases ht : q 0-p 0 = 0
  · have he : q-p = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [ht, mul_zero] using hspeed.2) (norm_nonneg _)
    rw [he]
    simp [Q, B, ht]
  · have htpos : 0 < q 0-p 0 := lt_of_le_of_ne (sub_nonneg.mpr hspeed.1) (Ne.symm ht)
    let u : E := (q 0-p 0)⁻¹ • space (q-p)
    have hu : u 0 = 0 := by simp [u, space]
    have hL : support G u κ q ≤ support G u κ p := by
      have h := order_linear_mono_interval g p q (-(support G u κ)) hpq ?_
      · simpa only [ContinuousLinearMap.neg_apply, neg_le_neg_iff] using h
      intro z hpz hzq v hv
      change 0 ≤ -support G u κ v
      have hv0 := hv.1
      by_cases hzero : v 0 = 0
      · rw [future_zero_time g hs z v hv hzero, map_zero, neg_zero]
      · have hvpos : 0 < v 0 := lt_of_le_of_ne hv0 (Ne.symm hzero)
        have hres : 0 ≤ Q G (space v-v 0 • u) :=
          hsp _ (by simp [space, hu])
        have hid := support_identity G hsym u v hu κ
        have hc := hcone z hpz hzq v hv
        have hmul : v 0*support G u κ v ≤ 0 := by linarith
        have hn := nonpos_of_mul_nonpos_right hmul hvpos
        linarith
    have hzero : space (q-p)-(q 0-p 0) • u = 0 := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul, sub_self]
    have hid := support_identity G hsym u (q-p) hu κ
    rw [Pi.sub_apply, hzero] at hid
    have hQzero : Q G (0 : E) = 0 := by simp [Q, B]
    rw [hQzero] at hid
    have hLv : support G u κ (q-p) ≤ 0 := by
      rw [map_sub]
      linarith
    have hm := mul_nonpos_of_nonneg_of_nonpos htpos.le hLv
    linarith

private theorem Q_sub_matrix (g h : Mat) (v : E) :
    Q (g-h) v = Q g v-Q h v := by
  simp only [Q, B, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private theorem coefficientMass_nonneg (g : Mat) : 0 ≤ coefficientMass g := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))

private theorem coefficientMass_triangle (g h : Mat) :
    coefficientMass g ≤ coefficientMass (g-h)+coefficientMass h := by
  simp only [coefficientMass, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
    simpa only [sub_add_cancel] using abs_add_le (g i j-h i j) (h i j)))

structure CoefficientBounds (g : Field) (L : ℝ) : Prop where
  symmetric : ∀ x i j, g x i j = g x j i
  small : ∀ x, coefficientMass (g x-flat) ≤ 1/16
  nonnegative : 0 ≤ L
  lipschitz : ∀ x y, coefficientMass (g x-g y) ≤ L*‖x-y‖

private theorem coefficient_near (g : Field) (L : ℝ) (hb : CoefficientBounds g L) :
    Near g := by
  intro x v
  rw [← Q_sub_matrix]
  calc
    |Q (g x-flat) v| ≤ coefficientMass (g x-flat)*‖v‖*‖v‖ := bilinear_bound _ _ _
    _ ≤ (1/16 : ℝ)*‖v‖^2 := by
      nlinarith [mul_le_mul_of_nonneg_right (hb.small x) (sq_nonneg ‖v‖)]
    _ ≤ (1/4 : ℝ)*squareSum v := by
      nlinarith [norm_square_le_four_squareSum v]

private theorem coefficient_total_le (g : Field) (L : ℝ) (hb : CoefficientBounds g L)
    (x : E) : coefficientMass (g x) ≤ 5 := by
  have hf : coefficientMass flat = 4 := by norm_num [coefficientMass, flat,
    Fin.sum_univ_succ]
  have ht := coefficientMass_triangle (g x) flat
  rw [hf] at ht
  linarith [hb.small x]

theorem actual_native_order_antisymmetric (g : Field) (L : ℝ)
    (hb : CoefficientBounds g L) (p q : E)
    (hpq : NativeOrder g p q) (hqp : NativeOrder g q p) : p = q := by
  have hs := near_speed g (coefficient_near g L hb)
  have h1 := order_speed g hs hpq
  have h2 := order_speed g hs hqp
  have ht : q 0-p 0 = 0 := by linarith [h1.1, h2.1]
  have hn : ‖q-p‖ = 0 := by
    have hh := h1.2
    rw [ht] at hh
    linarith [norm_nonneg (q-p)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm

private theorem phase_norm (P x : P6614.Coord) : ‖P6614.physicalPhase P x‖ = 1 := by
  unfold P6614.physicalPhase
  exact Complex.norm_exp_ofReal_mul_I _

private theorem angle_lipschitz (P x y : P6614.Coord) :
    |(∑ a, P6614.sign a*P a*x a)-(∑ a, P6614.sign a*P a*y a)| ≤
      4*‖P‖*‖x-y‖ := by
  rw [← Finset.sum_sub_distrib]
  calc
    |(∑ a : P6614.Index, (P6614.sign a*P a*x a-P6614.sign a*P a*y a))| ≤
        ∑ a : P6614.Index, ‖P‖*‖x-y‖ := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro a ha
      rw [← mul_sub, abs_mul, abs_mul]
      have hsign : |P6614.sign a| = 1 := by cases a <;> norm_num [P6614.sign]
      rw [hsign, one_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm P a)
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x-y) a)
        (abs_nonneg _) (norm_nonneg _)
    _ = 4*‖P‖*‖x-y‖ := by simp [Fintype.card_option]; ring

private theorem phase_lipschitz (P x y : P6614.Coord) :
    ‖P6614.physicalPhase P x-P6614.physicalPhase P y‖ ≤ 4*‖P‖*‖x-y‖ := by
  let a : ℝ := ∑ i, P6614.sign i*P i*x i
  let b : ℝ := ∑ i, P6614.sign i*P i*y i
  have hid : P6614.physicalPhase P x-P6614.physicalPhase P y =
      P6614.physicalPhase P y*(Complex.exp (Complex.I*(a-b))-1) := by
    dsimp [P6614.physicalPhase, a, b]
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 1
    push_cast
    ring
  rw [hid, norm_mul, phase_norm, one_mul]
  simpa only [Complex.ofReal_sub] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b)).trans
      (by simpa only [Real.norm_eq_abs, a, b] using angle_lipschitz P x y)

private theorem source_mass_pos (s : P6614.SpinTwoSource) {P : P6614.Coord}
    (hP : P ∈ tsupport s.chi) : 0 < P6614.mass P :=
  Real.sqrt_pos.2 (s.timelike P hP).2

private theorem source_column_continuous (s : P6614.SpinTwoSource)
    (a : Fin 3) (i : P6614.Index) :
    ContinuousOn (fun P => P6614.boostColumn P a i) (tsupport s.chi) := by
  have hd : Continuous P6614.waveDenominator := by unfold P6614.waveDenominator; fun_prop
  have hm : Continuous P6614.mass := hd.sqrt
  cases i with
  | none =>
    exact (continuous_apply (some a)).continuousOn.neg.div hm.continuousOn
      (fun P hP => (source_mass_pos s hP).ne')
  | some j =>
    exact continuousOn_const.add
      (((continuous_apply (some j)).continuousOn.mul
        (continuous_apply (some a)).continuousOn).div
        (hm.continuousOn.mul ((continuous_apply none).continuousOn.add hm.continuousOn))
        (fun P hP => (mul_pos (source_mass_pos s hP)
          (add_pos (s.timelike P hP).1 (source_mass_pos s hP))).ne'))

private theorem source_amplitude_continuous (s : P6614.SpinTwoSource) (GN : ℝ)
    (a b : P6614.Index) :
    ContinuousOn (fun P => (P6614.metricAmplitude s GN P a b : ℂ)) (tsupport s.chi) := by
  have hd : Continuous P6614.waveDenominator := by unfold P6614.waveDenominator; fun_prop
  have hs : ContinuousOn (fun P => P6614.stressAmplitude s P a b) (tsupport s.chi) := by
    unfold P6614.stressAmplitude P6614.boostedQuadrupole
    exact (((((continuousOn_const.mul s.smooth.continuous.continuousOn).mul
      continuousOn_const).mul (hd.continuousOn.div_const 4)).mul continuousOn_const).mul
      (continuousOn_finset_sum _ (fun i _ =>
        (continuousOn_const.mul (source_column_continuous s i a)).mul
          (source_column_continuous s i b))))
  exact Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_const.mul hs).div hd.continuousOn
      (fun P hP => (s.timelike P hP).2.ne'))

def moment (s : P6614.SpinTwoSource) (GN : ℝ) (a b : P6614.Index) (n : ℕ) : ℝ :=
  ∫ P, ‖P‖^n*‖(P6614.metricAmplitude s GN P a b : ℂ)‖ ∂P6614.sourceMeasure s

private theorem moment_integrable (s : P6614.SpinTwoSource) (GN : ℝ)
    (a b : P6614.Index) (n : ℕ) :
    Integrable (fun P => ‖P‖^n*‖(P6614.metricAmplitude s GN P a b : ℂ)‖)
      (P6614.sourceMeasure s) :=
  ((continuous_norm.pow n).continuousOn.mul
    (source_amplitude_continuous s GN a b).norm).integrableOn_compact s.compact

private theorem moment_nonneg (s : P6614.SpinTwoSource) (GN : ℝ)
    (a b : P6614.Index) (n : ℕ) : 0 ≤ moment s GN a b n := by
  exact integral_nonneg (fun P => mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (norm_nonneg _))

private theorem phase_amplitude_integrable (s : P6614.SpinTwoSource) (GN : ℝ)
    (a b : P6614.Index) (x : P6614.Coord) :
    Integrable (fun P => P6614.physicalPhase P x*
      (P6614.metricAmplitude s GN P a b : ℂ)) (P6614.sourceMeasure s) := by
  have hc : Continuous (fun P => P6614.physicalPhase P x) := by
    unfold P6614.physicalPhase; fun_prop
  exact (hc.continuousOn.mul (source_amplitude_continuous s GN a b)).integrableOn_compact
    s.compact

/-- Global amplitude bound from the literal checked integral, with no
additional admitted source or supplied boundedness premise. -/
theorem actual_fourier_component_bound (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (x : P6614.Coord) (a b : P6614.Index) :
    |P6614.metric s hbar GN x a b| ≤
      |2*Real.sqrt 2*hbar| *moment s GN a b 0 := by
  rw [P6614.actual_metric_literal, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (Complex.abs_re_le_norm _).trans
  have hi := moment_integrable s GN a b 0
  have hb := norm_integral_le_of_norm_le
    (f := fun P => P6614.physicalPhase P x*(P6614.metricAmplitude s GN P a b : ℂ))
    hi (ae_of_all _ (fun P => by simp [norm_mul, phase_norm]))
  simpa only [P6614.metricAmplitude, moment, pow_zero, one_mul] using hb

/-- Global first-order control from phase modulus and the FIRST actual compact
moment. This also gives the actual Frechet derivative bound below. -/
theorem actual_fourier_component_lipschitz (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (x y : P6614.Coord) (a b : P6614.Index) :
    |P6614.metric s hbar GN x a b-P6614.metric s hbar GN y a b| ≤
      (|2*Real.sqrt 2*hbar| *(4*moment s GN a b 1))*‖x-y‖ := by
  rw [P6614.actual_metric_literal, P6614.actual_metric_literal, ← mul_sub, abs_mul]
  have hi0 := phase_amplitude_integrable s GN a b x
  have hi1 := phase_amplitude_integrable s GN a b y
  change |2*Real.sqrt 2*hbar| *
    |(∫ P, P6614.physicalPhase P x*(P6614.metricAmplitude s GN P a b : ℂ)
      ∂P6614.sourceMeasure s).re -
      (∫ P, P6614.physicalPhase P y*(P6614.metricAmplitude s GN P a b : ℂ)
      ∂P6614.sourceMeasure s).re| ≤ _
  rw [← Complex.sub_re, ← integral_sub hi0 hi1]
  have hg : Integrable (fun P => (4*‖P‖*‖(P6614.metricAmplitude s GN P a b : ℂ)‖)*
      ‖x-y‖) (P6614.sourceMeasure s) := by
    simpa only [pow_one, mul_assoc] using
      ((moment_integrable s GN a b 1).const_mul 4).mul_const ‖x-y‖
  have hb := norm_integral_le_of_norm_le
    (f := fun P => P6614.physicalPhase P x*(P6614.metricAmplitude s GN P a b : ℂ)-
      P6614.physicalPhase P y*(P6614.metricAmplitude s GN P a b : ℂ))
    hg (ae_of_all _ (fun P => by
    dsimp only
    rw [← sub_mul, norm_mul]
    calc
      ‖P6614.physicalPhase P x-P6614.physicalPhase P y‖*
          ‖(P6614.metricAmplitude s GN P a b : ℂ)‖ ≤
          (4*‖P‖*‖x-y‖)*‖(P6614.metricAmplitude s GN P a b : ℂ)‖ := by
        gcongr
        exact phase_lipschitz P x y
      _ = (4*‖P‖*‖(P6614.metricAmplitude s GN P a b : ℂ)‖)*‖x-y‖ := by ring))
  calc
    |2*Real.sqrt 2*hbar| *|(∫ P, P6614.physicalPhase P x*
      (P6614.metricAmplitude s GN P a b : ℂ)-P6614.physicalPhase P y*
        (P6614.metricAmplitude s GN P a b : ℂ) ∂P6614.sourceMeasure s).re| ≤
        |2*Real.sqrt 2*hbar| *(∫ P,
          (4*‖P‖*‖(P6614.metricAmplitude s GN P a b : ℂ)‖)*‖x-y‖
            ∂P6614.sourceMeasure s) := by
      gcongr
      exact (Complex.abs_re_le_norm _).trans hb
    _ = (|2*Real.sqrt 2*hbar| *(4*moment s GN a b 1))*‖x-y‖ := by
      rw [integral_mul_const]
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      simp only [moment, pow_one]
      ring

theorem actual_fourier_first_derivative_bound (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (x : P6614.Coord) (a b : P6614.Index) :
    ‖fderiv ℝ (fun y => P6614.metric s hbar GN y a b) x‖ ≤
      |2*Real.sqrt 2*hbar| *(4*moment s GN a b 1) := by
  let C : ℝ≥0 := ⟨|2*Real.sqrt 2*hbar| *(4*moment s GN a b 1),
    mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (moment_nonneg _ _ _ _ _))⟩
  apply norm_fderiv_le_of_lipschitz ℝ (C := C)
  apply LipschitzWith.of_dist_le_mul
  intro y z
  simpa only [Real.dist_eq, dist_eq_norm, C] using
    actual_fourier_component_lipschitz s hbar GN y z a b

def unindex : Fin 4 → P6614.Index := Fin.cases none some
@[simp] private theorem unindex_zero : unindex 0 = none := rfl
@[simp] private theorem unindex_one : unindex 1 = some 0 := rfl
@[simp] private theorem unindex_two : unindex 2 = some 1 := rfl
@[simp] private theorem unindex_three : unindex 3 = some 2 := rfl

/-- The raw matrix of the SAME P6619.family through its fixed coordinate
adapter. No metric is selected from entropy or after a region label. -/
def actualField (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (x : E) : Mat :=
  fun i j => P6619.family (P6614.metric s hbar GN) e (P6619.chart.symm x)
    (unindex i) (unindex j)

def sourceBound (s : P6614.SpinTwoSource) (hbar GN : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    |2*Real.sqrt 2*hbar| *moment s GN (unindex i) (unindex j) 0

def sourceSlope (s : P6614.SpinTwoSource) (hbar GN : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (|2*Real.sqrt 2*hbar| *(4*moment s GN (unindex i) (unindex j) 1))*‖P6619.chart.symm.toContinuousLinearMap‖

def sourceInterval (s : P6614.SpinTwoSource) (hbar GN : ℝ) : ℝ :=
  1/(16*(1+sourceBound s hbar GN))

private theorem sourceBound_nonneg (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    0 ≤ sourceBound s hbar GN := by
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (abs_nonneg _) (moment_nonneg _ _ _ _ _)))

theorem sourceInterval_positive (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    0 < sourceInterval s hbar GN := by
  have hH := sourceBound_nonneg s hbar GN
  unfold sourceInterval
  positivity

private theorem actualField_entry (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (x : E) (i j : Fin 4) :
    actualField s hbar GN e x i j = flat i j+
      e*P6614.metric s hbar GN (P6619.chart.symm x) (unindex i) (unindex j) := by
  have hf : P6619.eta (unindex i) (unindex j) = flat i j := by
    fin_cases i <;> fin_cases j <;> rfl
  simp only [actualField, P6619.family, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf]

private theorem actualField_symmetric (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (x : E) (i j : Fin 4) : actualField s hbar GN e x i j = actualField s hbar GN e x j i := by
  have ha : ∀ P, P6614.metricAmplitude s GN P (unindex i) (unindex j) =
      P6614.metricAmplitude s GN P (unindex j) (unindex i) := by
    intro P
    unfold P6614.metricAmplitude P6614.stressAmplitude P6614.boostedQuadrupole
    congr 3
    apply Finset.sum_congr rfl
    intros
    ring
  have hm : P6614.metric s hbar GN (P6619.chart.symm x) (unindex i) (unindex j) =
      P6614.metric s hbar GN (P6619.chart.symm x) (unindex j) (unindex i) := by
    rw [P6614.actual_metric_literal, P6614.actual_metric_literal]
    unfold P6614.metricAmplitude at ha
    simp_rw [ha]
  have hf : flat i j = flat j i := by fin_cases i <;> fin_cases j <;> norm_num [flat]
  rw [actualField_entry, actualField_entry, hf, hm]

/-- ALL original sources receive one GLOBAL near-Minkowski interval and
one GLOBAL coefficient Lipschitz constant. Boundedness and first-derivative
control are derived from actual compact Fourier moments, not admission fields. -/
theorem actual_fourier_coefficient_bounds (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) :
    CoefficientBounds (actualField s hbar GN e) (sourceSlope s hbar GN) := by
  have hH := sourceBound_nonneg s hbar GN
  have hε : sourceInterval s hbar GN ≤ 1 := by
    unfold sourceInterval
    apply (div_le_iff₀ (by positivity : 0 < 16*(1+sourceBound s hbar GN))).2
    nlinarith
  have he1 : |e| ≤ 1 := he.trans hε
  have heH : |e| *sourceBound s hbar GN ≤ 1/16 := by
    have hc : sourceInterval s hbar GN * (16*(1+sourceBound s hbar GN)) = 1 := by
      exact div_mul_cancel₀ 1 (by positivity)
    have hm := mul_le_mul_of_nonneg_right he hH
    have hpos := sourceInterval_positive s hbar GN
    nlinarith
  refine ⟨actualField_symmetric s hbar GN e, ?_, ?_, ?_⟩
  · intro x
    calc
      coefficientMass (actualField s hbar GN e x-flat) ≤ |e| *sourceBound s hbar GN := by
        unfold coefficientMass sourceBound
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        rw [Matrix.sub_apply, actualField_entry, add_sub_cancel_left, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (actual_fourier_component_bound s hbar GN _ _ _) (abs_nonneg e)
      _ ≤ 1/16 := heH
  · unfold sourceSlope
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _)
        (mul_nonneg (by norm_num) (moment_nonneg _ _ _ _ _))) (norm_nonneg _)))
  · intro x y
    have hxy : ‖P6619.chart.symm x-P6619.chart.symm y‖ ≤ ‖P6619.chart.symm.toContinuousLinearMap‖*‖x-y‖ := by
      rw [← map_sub]
      exact P6619.chart.symm.toContinuousLinearMap.le_opNorm _
    unfold coefficientMass sourceSlope
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [Matrix.sub_apply, actualField_entry, actualField_entry]
    rw [show flat i j+e*P6614.metric s hbar GN (P6619.chart.symm x) (unindex i) (unindex j)-
        (flat i j+e*P6614.metric s hbar GN (P6619.chart.symm y) (unindex i) (unindex j)) =
        e*(P6614.metric s hbar GN (P6619.chart.symm x) (unindex i) (unindex j)-
          P6614.metric s hbar GN (P6619.chart.symm y) (unindex i) (unindex j)) by ring,
      abs_mul]
    calc
      _ ≤ 1*((|2*Real.sqrt 2*hbar| *(4*moment s GN (unindex i) (unindex j) 1))*
          (‖P6619.chart.symm.toContinuousLinearMap‖*‖x-y‖)) := by
        have hc : 0 ≤ |2*Real.sqrt 2*hbar| *
            (4*moment s GN (unindex i) (unindex j) 1) :=
          mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (moment_nonneg _ _ _ _ _))
        exact mul_le_mul he1
          ((actual_fourier_component_lipschitz s hbar GN _ _ _ _).trans
            (mul_le_mul_of_nonneg_left hxy hc))
          (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ = _ := by ring

private theorem quadratic_vector_difference (G : Mat) (v w : E) :
    |Q G v-Q G w| ≤ coefficientMass G*‖v-w‖*(‖v‖+‖w‖) := by
  have hid : Q G v-Q G w = B G (v-w) v+B G w (v-w) := by
    rw [B_sub_left, B_sub_right]
    simp only [Q]
    ring
  rw [hid]
  calc
    |B G (v-w) v+B G w (v-w)| ≤ |B G (v-w) v|+|B G w (v-w)| := abs_add_le _ _
    _ ≤ coefficientMass G*‖v-w‖*‖v‖+coefficientMass G*‖w‖*‖v-w‖ :=
      add_le_add (bilinear_bound _ _ _) (bilinear_bound _ _ _)
    _ = _ := by ring

private theorem near_spatial_nonnegative (g : Field) (hn : Near g) (x : E)
    (v : E) (hv : v 0 = 0) : 0 ≤ Q (g x) v := by
  have h := (abs_le.mp (hn x v)).1
  rw [Q_flat, hv] at h
  simp [squareSum, Fin.sum_univ_succ, hv] at h
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

private theorem frozen_tangent_bound (g : Field) (L : ℝ) (hb : CoefficientBounds g L)
    (x z v : E) (hv : Future g z v) :
    Q (g x) v ≤ 4*L*‖x-z‖*(v 0)^2 := by
  have hs := near_speed g (coefficient_near g L hb) z v hv
  have hnorm : 0 ≤ 2*v 0 := by linarith [norm_nonneg v]
  have hsquare : ‖v‖^2 ≤ 4*(v 0)^2 := by nlinarith [norm_nonneg v]
  have hdiff := bilinear_bound (g x-g z) v v
  change |Q (g x-g z) v| ≤ _ at hdiff
  rw [Q_sub_matrix] at hdiff
  have hcoeff := hb.lipschitz x z
  have hmass := coefficientMass_nonneg (g x-g z)
  have hnormxz := norm_nonneg (x-z)
  have hLnorm : 0 ≤ L*‖x-z‖ := mul_nonneg hb.nonnegative hnormxz
  have hb1 : coefficientMass (g x-g z)*‖v‖*‖v‖ ≤ L*‖x-z‖*(4*(v 0)^2) := by
    calc
      _ = coefficientMass (g x-g z)*‖v‖^2 := by ring
      _ ≤ (L*‖x-z‖)*‖v‖^2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ ≤ (L*‖x-z‖)*(4*(v 0)^2) := mul_le_mul_of_nonneg_left hsquare hLnorm
  have hright := (abs_le.mp (hdiff.trans hb1)).2
  nlinarith [hv.2]

private theorem endpoint_errors (x p q v : E) (h δ : ℝ) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hv : v 0 = 1)
    (hp : ‖p-x‖ ≤ δ) (hq : ‖q-(x+h • v)‖ ≤ δ) :
    |(q 0-p 0)-h| ≤ 2*δ ∧
      ‖h⁻¹ • (q-p)-v‖ ≤ 2*δ/h := by
  have hid : (q 0-p 0)-h =
      (q-(x+h • v)) 0-(p-x) 0 := by simp [hv]; ring
  constructor
  · rw [hid]
    exact (abs_sub _ _).trans (by
      have h1 := (abs_component_le_norm (q-(x+h • v)) 0).trans hq
      have h2 := (abs_component_le_norm (p-x) 0).trans hp
      linarith)
  · have he : h⁻¹ • (q-p)-v = h⁻¹ • ((q-(x+h • v))-(p-x)) := by
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hh.ne']
      ring
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    have he2 : ‖(q-(x+h • v))-(p-x)‖ ≤ 2*δ :=
      (norm_sub_le _ _).trans (by linarith)
    have hm := mul_le_mul_of_nonneg_left he2 (inv_nonneg.mpr hh.le)
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hm

private theorem ratio_bounds (h δ : ℝ) (hh : 0 < h) (hδ : 0 ≤ δ) (hmesh : δ ≤ h/4) :
    0 ≤ δ/h ∧ δ/h ≤ 1/4 ∧ h-2*δ > 0 := by
  refine ⟨div_nonneg hδ hh.le, (div_le_iff₀ hh).2 ?_, ?_⟩ <;> linarith

def observationConstant (L : ℝ) : ℝ := 1000*(1+L)

/-- The upper half of P6636(A), for actual finite concatenations of the
original differentiable arcs. The error bound is uniform in x. -/
theorem actual_bit_upper (g : Field) (L : ℝ) (hb : CoefficientBounds g L)
    (x p q v : E) (h δ : ℝ) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hmesh : δ ≤ h/4) (hv0 : v 0 = 1) (hv : ‖v‖ ≤ 4)
    (hp : ‖p-x‖ ≤ δ) (hq : ‖q-(x+h • v)‖ ≤ δ)
    (hbit : NativeOrder g p q) :
    Q (g x) v ≤ observationConstant L*(h+δ/h) := by
  have hn := coefficient_near g L hb
  have hs := near_speed g hn
  obtain ⟨hT, herror⟩ := endpoint_errors x p q v h δ hh hδ hv0 hp hq
  obtain ⟨hr0, hr1, htime⟩ := ratio_bounds h δ hh hδ hmesh
  have hT0 : 0 < q 0-p 0 := by linarith [(abs_le.mp hT).1]
  have hT2 : q 0-p 0 ≤ 2*h := by linarith [(abs_le.mp hT).2]
  have hfreeze : Q (g x) (q-p) ≤ (16*L*h)*(q 0-p 0)^2 := by
    apply frozen_cone_endpoint g hs p q (g x) (hb.symmetric x)
      (near_spatial_nonnegative g hn x) (16*L*h) hbit
    intro z hpz hzq w hw
    have hzp := order_speed g hs hpz
    have hzq0 := (order_speed g hs hzq).1
    have hxz : ‖x-z‖ ≤ 4*h := by
      calc
        ‖x-z‖ = ‖z-x‖ := norm_sub_rev _ _
        _ ≤ ‖z-p‖+‖p-x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2*(z 0-p 0)+δ := add_le_add hzp.2 hp
        _ ≤ 4*h := by linarith [(abs_le.mp hT).2]
    have hf := frozen_tangent_bound g L hb x z w hw
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxz (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) hb.nonnegative))
      (sq_nonneg (w 0))
    exact hf.trans (by nlinarith)
  let w : E := h⁻¹ • (q-p)
  have hw : ‖w‖ ≤ 5 := by
    calc
      ‖w‖ ≤ ‖w-v‖+‖v‖ := norm_le_sub_norm_add _ _
      _ ≤ 2*δ/h+4 := add_le_add herror hv
      _ ≤ 5 := by
        have hr : 2*δ/h = 2*(δ/h) := by ring
        rw [hr]
        linarith
  have hQw : Q (g x) w ≤ 64*L*h := by
    have hsquare : (q 0-p 0)^2 ≤ (2*h)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hsquare
      (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 16 by norm_num) hb.nonnegative) hh.le)
    have hi : (h⁻¹)^2*(16*L*h)*(2*h)^2 = 64*L*h := by field_simp [hh.ne']; ring
    dsimp only [w]
    rw [Q_smul]
    calc
      (h⁻¹)^2*Q (g x) (q-p) ≤ (h⁻¹)^2*((16*L*h)*(q 0-p 0)^2) :=
        mul_le_mul_of_nonneg_left hfreeze (sq_nonneg _)
      _ ≤ (h⁻¹)^2*((16*L*h)*(2*h)^2) :=
        mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ = 64*L*h := by nlinarith only [hi]
  have hdiff : |Q (g x) v-Q (g x) w| ≤ 90*(δ/h) := by
    have hvw : ‖v-w‖ ≤ 2*(δ/h) := by simpa only [norm_sub_rev, div_mul_eq_mul_div,
      mul_div_assoc] using herror
    calc
      _ ≤ coefficientMass (g x)*‖v-w‖*(‖v‖+‖w‖) := quadratic_vector_difference _ _ _
      _ ≤ 5*(2*(δ/h))*(4+5) := by
        gcongr <;> first
          | exact coefficient_total_le g L hb x
          | exact hvw
      _ = 90*(δ/h) := by ring
  have he : Q (g x) v ≤ 64*L*h+90*(δ/h) := by
    linarith [(abs_le.mp hdiff).2]
  have hLh := mul_nonneg hb.nonnegative hh.le
  have hLr := mul_nonneg hb.nonnegative hr0
  unfold observationConstant
  nlinarith

/-- The lower half of P6636(A). The bit is witnessed by a literal straight
future arc on completed R4, not by a quadratic-sign Boolean definition. -/
theorem strict_negative_actual_bit (g : Field) (L : ℝ) (hb : CoefficientBounds g L)
    (x p q v : E) (h δ : ℝ) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hmesh : δ ≤ h/4) (hv0 : v 0 = 1) (hv : ‖v‖ ≤ 4)
    (hp : ‖p-x‖ ≤ δ) (hq : ‖q-(x+h • v)‖ ≤ δ)
    (hnegative : Q (g x) v < -observationConstant L*(h+δ/h)) :
    NativeOrder g p q := by
  obtain ⟨hT, herror⟩ := endpoint_errors x p q v h δ hh hδ hv0 hp hq
  obtain ⟨hr0, hr1, htime⟩ := ratio_bounds h δ hh hδ hmesh
  have hT0 : 0 < q 0-p 0 := by linarith [(abs_le.mp hT).1]
  let w : E := h⁻¹ • (q-p)
  have hw : ‖w‖ ≤ 5 := by
    calc
      ‖w‖ ≤ ‖w-v‖+‖v‖ := norm_le_sub_norm_add _ _
      _ ≤ 2*δ/h+4 := add_le_add herror hv
      _ ≤ 5 := by
        have hr : 2*δ/h = 2*(δ/h) := by ring
        rw [hr]
        linarith
  have hdiff : |Q (g x) w-Q (g x) v| ≤ 90*(δ/h) := by
    calc
      _ ≤ coefficientMass (g x)*‖w-v‖*(‖w‖+‖v‖) := quadratic_vector_difference _ _ _
      _ ≤ 5*(2*(δ/h))*(5+4) := by
        gcongr
        · exact coefficient_total_le g L hb x
        · simpa only [mul_div_assoc] using herror
      _ = 90*(δ/h) := by ring
  have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Q (g (p+t • (q-p))) (q-p) < 0 := by
    have hlineclose : ‖p+t • (q-p)-x‖ ≤ 6*h := by
      have hqw : q-p = h • w := by
        dsimp only [w]
        rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      calc
        ‖p+t • (q-p)-x‖ = ‖(p-x)+t • (q-p)‖ := by congr 1; abel
        _ ≤ ‖p-x‖+‖t • (q-p)‖ := norm_add_le _ _
        _ = ‖p-x‖+t*(h*‖w‖) := by
          rw [hqw, norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
            Real.norm_of_nonneg hh.le]
        _ ≤ δ+1*(h*5) := by
          gcongr
          exact ht.2
        _ ≤ 6*h := by linarith
    have hvar : |Q (g (p+t • (q-p))) w-Q (g x) w| ≤ 150*L*h := by
      have hL := hb.nonnegative
      rw [← Q_sub_matrix]
      calc
        _ ≤ coefficientMass (g (p+t • (q-p))-g x)*‖w‖*‖w‖ := bilinear_bound _ _ _
        _ ≤ (L*(6*h))*5*5 := by
          gcongr <;> first
            | positivity
            | exact (hb.lipschitz _ _).trans
                (mul_le_mul_of_nonneg_left hlineclose hb.nonnegative)
        _ = 150*L*h := by ring
    have hQnegative : Q (g (p+t • (q-p))) w < 0 := by
      have hLh := mul_nonneg hb.nonnegative hh.le
      have hLr := mul_nonneg hb.nonnegative hr0
      unfold observationConstant at hnegative
      nlinarith [(abs_le.mp hdiff).2, (abs_le.mp hvar).2]
    have hq : q-p = h • w := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    calc
      Q (g (p+t • (q-p))) (q-p) = h^2*Q (g (p+t • (q-p))) w := by
        exact (congrArg (Q (g (p+t • (q-p)))) hq).trans (Q_smul _ _ _)
      _ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hh) hQnegative
  apply Relation.ReflTransGen.single
  let a : FutureArc g := {
    curve := fun t => p+t • (q-p)
    velocity := fun _ => q-p
    derivative := fun t _ => by
      simpa only [one_smul] using ((hasDerivAt_id t).smul_const (q-p)).const_add p
    future := fun t ht => ⟨hT0.le, (hline t ht).le⟩ }
  exact ⟨a, by simp [a], by simp [a]⟩

/-- The same actual source, all original source intervals and ALL points.
Compact point-family uniformity follows from this global constant. -/
theorem actual_fourier_observation_law (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN)
    (x p q v : E) (h δ : ℝ) (hh : 0 < h) (hδ : 0 ≤ δ)
    (hmesh : δ ≤ h/4) (hv0 : v 0 = 1) (hv : ‖v‖ ≤ 4)
    (hp : ‖p-x‖ ≤ δ) (hq : ‖q-(x+h • v)‖ ≤ δ) :
    (Q (actualField s hbar GN e x) v <
      -observationConstant (sourceSlope s hbar GN)*(h+δ/h) →
      NativeOrder (actualField s hbar GN e) p q) ∧
    (NativeOrder (actualField s hbar GN e) p q →
      Q (actualField s hbar GN e x) v ≤
        observationConstant (sourceSlope s hbar GN)*(h+δ/h)) := by
  have hb := actual_fourier_coefficient_bounds s hbar GN e he
  exact ⟨strict_negative_actual_bit _ _ hb x p q v h δ hh hδ hmesh hv0 hv hp hq,
    actual_bit_upper _ _ hb x p q v h δ hh hδ hmesh hv0 hv hp hq⟩

private theorem exists_grid (σ : ℝ) (hσ : 0 < σ) :
    ∃ S : Finset ℝ, (∀ r ∈ S, r ∈ Icc (-4 : ℝ) 4) ∧ 0 ∈ S ∧
      ∀ t ∈ Icc (-4 : ℝ) 4, ∃ r ∈ S, |r-t| < σ := by
  classical
  obtain ⟨s, hs, hfin, hcover⟩ :=
    (isCompact_Icc : IsCompact (Icc (-4 : ℝ) 4)).finite_cover_balls hσ
  refine ⟨insert 0 hfin.toFinset, ?_, Finset.mem_insert_self _ _, ?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · norm_num
    · exact hs (hfin.mem_toFinset.mp hr)
  · intro t ht
    obtain ⟨r, hr, htr⟩ := mem_iUnion₂.mp (hcover ht)
    refine ⟨r, Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hr), ?_⟩
    simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using htr

/-- A fixed finite grid, independent of source, metric, center and direction. -/
def grid (σ : ℝ) (hσ : 0 < σ) : Finset ℝ := Classical.choose (exists_grid σ hσ)

private theorem grid_bounds (σ : ℝ) (hσ : 0 < σ) :
    (∀ r ∈ grid σ hσ, r ∈ Icc (-4 : ℝ) 4) ∧ 0 ∈ grid σ hσ ∧
      ∀ t ∈ Icc (-4 : ℝ) 4, ∃ r ∈ grid σ hσ, |r-t| < σ :=
  Classical.choose_spec (exists_grid σ hσ)

def accepted (S : Finset ℝ) (bit : ℝ → Bool) : Finset ℝ := by
  classical
  exact S.filter (fun r => bit r = true)

/-- Extrema of actual bits, with a total early fallback. No monotonicity of
sampled membership in the scalar query parameter is used. -/
def observedRoots (S : Finset ℝ) (bit : ℝ → Bool) : ℝ × ℝ := by
  classical
  exact if h : (accepted S bit).Nonempty then
    ((accepted S bit).min' h, (accepted S bit).max' h) else (0, 0)

/-- One all-grid structural extremal-root estimate. The primitive inputs are
the actual bit sandwich and the raw quadratic factorization, not root limits.
The same proof pays BOTH root coordinates for every direction. -/
theorem finite_grid_root_bound (S : Finset ℝ) (bit : ℝ → Bool)
    (a rm rp E σ : ℝ) (ha : 1/2 ≤ a)
    (hm : -2 ≤ rm) (hms : rm ≤ -1/4) (hps : 1/4 ≤ rp) (hp : rp ≤ 2)
    (hE : 0 ≤ E) (hσ : 0 < σ) (hsmall : E+σ ≤ 1/512)
    (hcover : ∀ t ∈ Icc (-4 : ℝ) 4, ∃ r ∈ S, |r-t| < σ)
    (hinner : ∀ r ∈ S, a*(r-rm)*(r-rp) < -E → bit r = true)
    (houter : ∀ r ∈ S, bit r = true → a*(r-rm)*(r-rp) ≤ E) :
    |(observedRoots S bit).1-rm| ≤ 16*E+3*σ ∧
      |(observedRoots S bit).2-rp| ≤ 16*E+3*σ := by
  classical
  have ha0 : 0 < a := by linarith
  have hgap : 1/2 ≤ rp-rm := by linarith
  have hd : 0 < 16*E+2*σ := by positivity
  have hds : 16*E+3*σ < 1/8 := by linarith
  obtain ⟨rL, hrLS, hrL⟩ := hcover (rm+(16*E+2*σ)) (by constructor <;> linarith)
  obtain ⟨rR, hrRS, hrR⟩ := hcover (rp-(16*E+2*σ)) (by constructor <;> linarith)
  have hrLlo : 16*E+σ < rL-rm := by linarith [(abs_lt.mp hrL).1]
  have hrLhi : rL-rm < 16*E+3*σ := by linarith [(abs_lt.mp hrL).2]
  have hrLgap : 3/8 < rp-rL := by linarith
  have hrLnegative : a*(rL-rm)*(rL-rp) < -E := by
    have hprod : (1/2 : ℝ)*(16*E+σ)*(3/8) ≤ a*(rL-rm)*(rp-rL) := by
      exact mul_le_mul
        (mul_le_mul ha hrLlo.le (by positivity) ha0.le)
        hrLgap.le (by norm_num) (mul_nonneg ha0.le (by linarith))
    nlinarith
  have hrRlo : 16*E+σ < rp-rR := by linarith [(abs_lt.mp hrR).2]
  have hrRhi : rp-rR < 16*E+3*σ := by linarith [(abs_lt.mp hrR).1]
  have hrRgap : 3/8 < rR-rm := by linarith
  have hrRnegative : a*(rR-rm)*(rR-rp) < -E := by
    have hprod : (1/2 : ℝ)*(3/8)*(16*E+σ) ≤ a*(rR-rm)*(rp-rR) := by
      exact mul_le_mul
        (mul_le_mul ha hrRgap.le (by norm_num) ha0.le)
        hrRlo.le (by positivity) (mul_nonneg ha0.le (by linarith))
    nlinarith
  have hrLA : rL ∈ accepted S bit := Finset.mem_filter.mpr
    ⟨hrLS, hinner rL hrLS hrLnegative⟩
  have hrRA : rR ∈ accepted S bit := Finset.mem_filter.mpr
    ⟨hrRS, hinner rR hrRS hrRnegative⟩
  have hA : (accepted S bit).Nonempty := ⟨rL, hrLA⟩
  have houtside : ∀ r ∈ accepted S bit, rm-4*E ≤ r ∧ r ≤ rp+4*E := by
    intro r hr
    obtain ⟨hrS, hrbit⟩ := Finset.mem_filter.mp hr
    have hq := houter r hrS hrbit
    constructor
    · by_cases h : rm ≤ r
      · linarith
      · have hdist : 0 < rm-r := by linarith
        have hgapr : 1/2 ≤ rp-r := by linarith
        have hprod : (1/2 : ℝ)*(rm-r)*(1/2) ≤ a*(rm-r)*(rp-r) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right ha hdist.le) hgapr
            (by norm_num) (mul_nonneg ha0.le hdist.le)
        nlinarith
    · by_cases h : r ≤ rp
      · linarith
      · have hdist : 0 < r-rp := by linarith
        have hgapr : 1/2 ≤ r-rm := by linarith
        have hprod : (1/2 : ℝ)*(1/2)*(r-rp) ≤ a*(r-rm)*(r-rp) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul ha hgapr (by norm_num) ha0.le) hdist.le
        nlinarith
  have hminmem := Finset.min'_mem (accepted S bit) hA
  have hmaxmem := Finset.max'_mem (accepted S bit) hA
  have hminL := Finset.min'_le (accepted S bit) rL hrLA
  have hmaxR := Finset.le_max' (accepted S bit) rR hrRA
  obtain ⟨hminlo, _⟩ := houtside _ hminmem
  obtain ⟨_, hmaxhi⟩ := houtside _ hmaxmem
  unfold observedRoots
  rw [dif_pos hA]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

abbrev ray := C4NativeMetricReconstruction.ray

def spatialDirection (k : Fin 6) : E :=
  ![0, C4NativeMetricReconstruction.direction k 0,
    C4NativeMetricReconstruction.direction k 1,
    C4NativeMetricReconstruction.direction k 2]

private theorem ray_time (k : Fin 6) (r : ℝ) : ray k r 0 = 1 := rfl

private theorem ray_norm (k : Fin 6) (r : ℝ) (hr : |r| ≤ 4) : ‖ray k r‖ ≤ 4 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).2
  intro i
  fin_cases k <;> fin_cases i <;>
    simp [C4NativeMetricReconstruction.ray, C4NativeMetricReconstruction.direction,
      Real.norm_eq_abs] <;> exact hr

private theorem ray_polynomial (G : Mat) (hs : ∀ i j, G i j = G j i)
    (k : Fin 6) (r : ℝ) :
    Q G (ray k r) = G 0 0+2*r*B G e0 (spatialDirection k)+
      r^2*Q G (spatialDirection k) := by
  have h10 := hs (1 : Fin 4) 0
  have h20 := hs (2 : Fin 4) 0
  have h30 := hs (3 : Fin 4) 0
  have h21 := hs (2 : Fin 4) 1
  have h31 := hs (3 : Fin 4) 1
  have h32 := hs (3 : Fin 4) 2
  fin_cases k <;> simp [Q, B, e0, spatialDirection, ray,
    C4NativeMetricReconstruction.ray, C4NativeMetricReconstruction.direction,
    Fin.sum_univ_succ, h10, h20, h30, h21, h31, h32] <;> ring

private theorem near_ray_signs (g : Field) (hn : Near g) (x : E) (k : Fin 6) :
    0 < Q (g x) (ray k (-2)) ∧ Q (g x) (ray k (-1/4)) < 0 ∧
      Q (g x) (ray k (1/4)) < 0 ∧ 0 < Q (g x) (ray k 2) := by
  have h1 := abs_le.mp (hn x (ray k (-2)))
  have h2 := abs_le.mp (hn x (ray k (-1/4)))
  have h3 := abs_le.mp (hn x (ray k (1/4)))
  have h4 := abs_le.mp (hn x (ray k 2))
  simp only [Q_flat] at h1 h2 h3 h4
  fin_cases k <;>
    norm_num [ray, C4NativeMetricReconstruction.ray,
      C4NativeMetricReconstruction.direction, squareSum, Fin.sum_univ_succ] at * <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem near_direction_positive (g : Field) (hn : Near g) (x : E) (k : Fin 6) :
    1/2 ≤ Q (g x) (spatialDirection k) := by
  have h := (abs_le.mp (hn x (spatialDirection k))).1
  rw [Q_flat] at h
  fin_cases k <;>
    norm_num [spatialDirection, C4NativeMetricReconstruction.direction,
      squareSum, Fin.sum_univ_succ] at * <;> linarith

private theorem quadratic_ray_continuous (G : Mat) (k : Fin 6) :
    Continuous (fun r : ℝ => Q G (ray k r)) := by
  unfold Q B ray C4NativeMetricReconstruction.ray
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- Signed actual roots exist with uniform quantitative margins for ALL six
directions, derived from the same near-Minkowski metric bound. -/
theorem actual_signed_roots (g : Field) (hn : Near g) (x : E) (k : Fin 6) :
    ∃ rm rp : ℝ, rm ∈ Icc (-2 : ℝ) (-1/4) ∧ rp ∈ Icc (1/4 : ℝ) 2 ∧
      Q (g x) (ray k rm) = 0 ∧ Q (g x) (ray k rp) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := near_ray_signs g hn x k
  have hc := quadratic_ray_continuous (g x) k
  obtain ⟨rm, hrm, hm⟩ := intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1/4)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (Q (g x) (ray k (-1/4)))
      (Q (g x) (ray k (-2))) from ⟨h2.le, h1.le⟩)
  obtain ⟨rp, hrp, hp⟩ := intermediate_value_Icc (by norm_num : (1/4 : ℝ) ≤ 2)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (Q (g x) (ray k (1/4)))
      (Q (g x) (ray k 2)) from ⟨h3.le, h4.le⟩)
  exact ⟨rm, rp, hrm, hrp, hm, hp⟩

def trueRoots (g : Field) (hn : Near g) (x : E) :
    C4NativeMetricReconstruction.RootData := fun k =>
  let H := actual_signed_roots g hn x k
  (Classical.choose H, Classical.choose (Classical.choose_spec H))

private theorem trueRoots_spec (g : Field) (hn : Near g) (x : E) (k : Fin 6) :
    (trueRoots g hn x k).1 ∈ Icc (-2 : ℝ) (-1/4) ∧
      (trueRoots g hn x k).2 ∈ Icc (1/4 : ℝ) 2 ∧
      Q (g x) (ray k (trueRoots g hn x k).1) = 0 ∧
      Q (g x) (ray k (trueRoots g hn x k).2) = 0 := by
  exact Classical.choose_spec (Classical.choose_spec (actual_signed_roots g hn x k))

private theorem two_root_factorization (c b a rm rp : ℝ) (hmr : rm < rp)
    (hm : c+2*rm*b+rm^2*a = 0) (hp : c+2*rp*b+rp^2*a = 0) (r : ℝ) :
    c+2*r*b+r^2*a = a*(r-rm)*(r-rp) := by
  have hn : rp-rm ≠ 0 := (sub_pos.mpr hmr).ne'
  have hfac : (rp-rm)*(a*(rp+rm)+2*b) = 0 := by nlinarith [hm, hp]
  have hs : a*(rp+rm)+2*b = 0 := (mul_eq_zero.mp hfac).resolve_left hn
  have hprod : a*(rm*rp) = c := by nlinarith [hm, congrArg (fun z : ℝ => z*rm) hs]
  nlinarith [hs, hprod, congrArg (fun z : ℝ => z*r) hs]

private theorem trueRoots_factorization (g : Field) (hn : Near g) (x : E)
    (hs : ∀ i j, g x i j = g x j i) (k : Fin 6) (r : ℝ) :
    Q (g x) (ray k r) = Q (g x) (spatialDirection k)*
      (r-(trueRoots g hn x k).1)*(r-(trueRoots g hn x k).2) := by
  obtain ⟨hm, hp, hnm, hnp⟩ := trueRoots_spec g hn x k
  rw [ray_polynomial (g x) hs k] at hnm hnp ⊢
  exact two_root_factorization _ _ _ _ _ (by linarith [hm.2, hp.1]) hnm hnp r

def scale (n : ℕ) : ℝ := 1/((n : ℝ)+1)
def mesh (n : ℕ) : ℝ := (scale n)^4/16
def stage (n : ℕ) : Set E := Metric.closedBall 0 ((n : ℝ)+10)

private theorem scale_positive (n : ℕ) : 0 < scale n := by unfold scale; positivity
private theorem scale_le_one (n : ℕ) : scale n ≤ 1 := by
  unfold scale
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [Nat.cast_nonneg (α := ℝ) n]
private theorem mesh_positive (n : ℕ) : 0 < mesh n := by
  have hh := scale_positive n
  unfold mesh
  positivity
private theorem mesh_ratio (n : ℕ) : mesh n/scale n = (scale n)^3/16 := by
  unfold mesh
  field_simp [(scale_positive n).ne'] <;> ring

private theorem mesh_scale (n : ℕ) : mesh n ≤ scale n/4 := by
  have hp := scale_positive n
  have h1 := scale_le_one n
  have h3 : (scale n)^3 ≤ 1 := pow_le_one₀ hp.le h1
  have hm := mesh_ratio n
  have hr : mesh n/scale n ≤ 1/4 := by rw [hm]; linarith
  have hm := (div_le_iff₀ hp).mp hr
  nlinarith

private theorem scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem mesh_ratio_tendsto : Tendsto (fun n => mesh n/scale n) atTop (𝓝 0) := by
  simp_rw [mesh_ratio]
  simpa only [zero_pow (by decide : 3 ≠ 0), zero_div] using (scale_tendsto.pow 3).div_const 16

private theorem exists_simple_close_on (K : Set E) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : SimpleFunc E E, ∀ x ∈ K, dist x (q x) < ε := by
  classical
  have aux : ∀ s : Finset E, ∃ q : SimpleFunc E E,
      ∀ x, (∃ c ∈ s, dist x c < ε) → dist x (q x) < ε := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨SimpleFunc.const E 0, ?_⟩
      intro x hx
      exact False.elim (by simpa using hx)
    | @insert a s ha ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨SimpleFunc.piecewise (Metric.ball a ε) Metric.isOpen_ball.measurableSet
        (SimpleFunc.const E a) q, ?_⟩
      intro x hx
      by_cases hxa : x ∈ Metric.ball a ε
      · simpa only [SimpleFunc.piecewise_apply, if_pos hxa] using hxa
      · obtain ⟨c, hc, hdist⟩ := hx
        have hcs : c ∈ s := by
          rcases Finset.mem_insert.mp hc with rfl | h
          · exact False.elim (hxa hdist)
          · exact h
        simpa [SimpleFunc.piecewise_apply, hxa] using hq x ⟨c, hcs, hdist⟩
  obtain ⟨s, hs, hfin, hcover⟩ := hK.finite_cover_balls hε
  obtain ⟨q, hq⟩ := aux hfin.toFinset
  refine ⟨q, fun x hx => hq x ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hcover hx)
  exact ⟨c, hfin.mem_toFinset.mpr hc, hxc⟩

def rawSampler (n : ℕ) : SimpleFunc E E :=
  Classical.choose (exists_simple_close_on (stage n) (isCompact_closedBall _ _)
    (mesh n/2) (half_pos (mesh_positive n)))

/-- Move only sites on the completion line, by less than the reserved mesh
budget. Every resulting site is a literal old dense-carrier point. -/
def offLine (n : ℕ) (x : E) : E :=
  if x 1 = 0 then Function.update x 1 (mesh n/4) else x

private theorem offLine_nonzero (n : ℕ) (x : E) : offLine n x 1 ≠ 0 := by
  classical
  by_cases hx : x 1 = 0
  · simp only [offLine, if_pos hx, Function.update_self]
    exact ne_of_gt (div_pos (mesh_positive n) (by norm_num : (0 : ℝ) < 4))
  · simpa [offLine, hx] using hx

private theorem offLine_close (n : ℕ) (x : E) : ‖offLine n x-x‖ ≤ mesh n/4 := by
  classical
  have hm := mesh_positive n
  by_cases hx : x 1 = 0
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ mesh n/4)).2
    intro i
    fin_cases i <;> simp [offLine, hx, Real.norm_eq_abs, abs_of_nonneg hm.le] <;>
      positivity
  · simp only [offLine, if_neg hx, sub_self, norm_zero]
    positivity

def sampler (n : ℕ) : SimpleFunc E E := (rawSampler n).map (offLine n)

theorem sampler_close (n : ℕ) (x : E) (hx : x ∈ stage n) :
    ‖sampler n x-x‖ ≤ mesh n := by
  have hr := Classical.choose_spec (exists_simple_close_on (stage n)
    (isCompact_closedBall _ _) (mesh n/2) (half_pos (mesh_positive n))) x hx
  have ho := offLine_close n (rawSampler n x)
  change ‖offLine n (rawSampler n x)-x‖ ≤ mesh n
  have ht := norm_sub_le_norm_sub_add_norm_sub (offLine n (rawSampler n x))
    (rawSampler n x) x
  have hr' : ‖rawSampler n x-x‖ < mesh n/2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hr
  have hm := mesh_positive n
  linarith

theorem sampler_site_old_carrier (n : ℕ) (x : E) : sampler n x 1 ≠ 0 :=
  offLine_nonzero n (rawSampler n x)

abbrev Sample (n : ℕ) := ↥(sampler n).range
def site (n : ℕ) (i : Sample n) : E := i.val
def cell (n : ℕ) (i : Sample n) : Set E := stage n ∩ (sampler n) ⁻¹' {i.val}

theorem cell_measurable (n : ℕ) (i : Sample n) : MeasurableSet (cell n i) :=
  Metric.isClosed_closedBall.measurableSet.inter ((sampler n).measurableSet_fiber _)

def queryBit (g : Field) (n : ℕ) (x : E) (k : Fin 6) (r : ℝ) : Bool := by
  classical
  exact decide (NativeOrder g (sampler n x) (sampler n (x+scale n • ray k r)))

def rootObservation (g : Field) (n : ℕ) (x : E) :
    C4NativeMetricReconstruction.RootData := fun k =>
  observedRoots (grid (scale n) (scale_positive n)) (queryBit g n x k)

def rootError (L : ℝ) (n : ℕ) : ℝ := observationConstant L*(scale n+mesh n/scale n)

private theorem rootError_tendsto (L : ℝ) : Tendsto (rootError L) atTop (𝓝 0) := by
  simpa only [rootError, add_zero, mul_zero] using
    (scale_tendsto.add mesh_ratio_tendsto).const_mul (observationConstant L)

private theorem eventually_stage_queries (K : Set E) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, x ∈ stage n ∧
      ∀ k : Fin 6, ∀ r ∈ Icc (-4 : ℝ) 4, x+scale n • ray k r ∈ stage n := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (R+4)
  refine eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
  have hR' : R+4 < (n : ℝ)+10 := by
    have hNN : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨?_, ?_⟩
  · simpa only [stage, Metric.mem_closedBall, dist_zero_right] using
      (show ‖x‖ ≤ (n : ℝ)+10 by linarith [hR x hx])
  · intro k r hr
    have hr' : |r| ≤ 4 := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
    have hnorm : ‖x+scale n • ray k r‖ ≤ R+4 := by
      calc
        _ ≤ ‖x‖+‖scale n • ray k r‖ := norm_add_le _ _
        _ = ‖x‖+scale n*‖ray k r‖ := by
          rw [norm_smul, Real.norm_of_nonneg (scale_positive n).le]
        _ ≤ R+1*4 := by gcongr; exact hR x hx; exact scale_le_one n; exact ray_norm k r hr'
        _ = R+4 := by ring
    simpa only [stage, Metric.mem_closedBall, dist_zero_right] using hnorm.trans hR'.le

/-- ALL six actual root coordinates, uniformly over a compact point family
and the entire declared source interval. No observation-limit field occurs. -/
theorem actual_fourier_root_errors (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ (e : ℝ) (he : |e| ≤ sourceInterval s hbar GN),
      ∀ x ∈ K, ∀ k : Fin 6,
        |(rootObservation (actualField s hbar GN e) n x k).1-
          (trueRoots (actualField s hbar GN e)
            (coefficient_near _ _ (actual_fourier_coefficient_bounds s hbar GN e he)) x k).1| ≤
              16*rootError (sourceSlope s hbar GN) n+3*scale n ∧
        |(rootObservation (actualField s hbar GN e) n x k).2-
          (trueRoots (actualField s hbar GN e)
            (coefficient_near _ _ (actual_fourier_coefficient_bounds s hbar GN e he)) x k).2| ≤
              16*rootError (sourceSlope s hbar GN) n+3*scale n := by
  have hE := rootError_tendsto (sourceSlope s hbar GN)
  have hsmall : ∀ᶠ n in atTop, rootError (sourceSlope s hbar GN) n+scale n ≤ 1/512 :=
    ((hE.add scale_tendsto).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ)+0 < 1/512))).mono
      (fun _ h => h.le)
  filter_upwards [eventually_stage_queries K hK, hsmall] with n hstage hsmalln
  intro e he x hx k
  let g := actualField s hbar GN e
  have hb := actual_fourier_coefficient_bounds s hbar GN e he
  have hn := coefficient_near g _ hb
  obtain ⟨hm, hp, hnm, hnp⟩ := trueRoots_spec g hn x k
  have hf := trueRoots_factorization g hn x (hb.symmetric x) k
  have hErr : 0 ≤ rootError (sourceSlope s hbar GN) n := by
    have hL := hb.nonnegative
    have hh := scale_positive n
    have hm := mesh_positive n
    unfold rootError observationConstant
    positivity
  apply finite_grid_root_bound (grid (scale n) (scale_positive n))
    (queryBit g n x k) (Q (g x) (spatialDirection k))
    (trueRoots g hn x k).1 (trueRoots g hn x k).2
    (rootError (sourceSlope s hbar GN) n) (scale n)
    (near_direction_positive g hn x k) hm.1 hm.2 hp.1 hp.2 hErr
    (scale_positive n) hsmalln (grid_bounds _ _).2.2
  · intro r hr hneg
    have hrB := (grid_bounds _ _).1 r hr
    have hrabs : |r| ≤ 4 := abs_le.mpr ⟨by linarith [hrB.1], hrB.2⟩
    unfold queryBit
    rw [decide_eq_true_eq]
    apply strict_negative_actual_bit g _ hb x _ _ (ray k r) (scale n) (mesh n)
      (scale_positive n) (mesh_positive n).le (mesh_scale n) (ray_time k r)
      (ray_norm k r hrabs) (sampler_close n x (hstage x hx).1)
      (sampler_close n _ ((hstage x hx).2 k r hrB))
    simpa only [rootError, hf r, neg_mul] using hneg
  · intro r hr hbit
    have hrB := (grid_bounds _ _).1 r hr
    have hrabs : |r| ≤ 4 := abs_le.mpr ⟨by linarith [hrB.1], hrB.2⟩
    have horder : NativeOrder g (sampler n x) (sampler n (x+scale n • ray k r)) := by
      simpa only [queryBit, decide_eq_true_eq] using hbit
    have h := actual_bit_upper g _ hb x _ _ (ray k r) (scale n) (mesh n)
      (scale_positive n) (mesh_positive n).le (mesh_scale n) (ray_time k r)
      (ray_norm k r hrabs) (sampler_close n x (hstage x hx).1)
      (sampler_close n _ ((hstage x hx).2 k r hrB)) horder
    simpa only [rootError, hf r] using h

private theorem matrix_mulVec_bound (G : Mat) (v : E) :
    ‖G *ᵥ v‖ ≤ coefficientMass G*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (coefficientMass_nonneg G) (norm_nonneg v))).2
  intro i
  rw [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc
    |∑ j, G i j*v j| ≤ ∑ j, |G i j| *‖v‖ := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum (fun j _ => by rw [abs_mul]; gcongr; exact abs_component_le_norm v j)
    _ = (∑ j, |G i j|)*‖v‖ := by rw [Finset.sum_mul]
    _ ≤ coefficientMass G*‖v‖ := by
      gcongr
      exact Finset.single_le_sum
        (fun a _ => Finset.sum_nonneg (fun b _ => abs_nonneg (G a b)))
        (Finset.mem_univ i)

private theorem flat_mulVec_norm (v : E) : ‖flat *ᵥ v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
    intro i
    fin_cases i <;> simp [flat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      exact norm_le_pi_norm v _
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (flat *ᵥ v))).2
    intro i
    have h := norm_le_pi_norm (flat *ᵥ v) i
    fin_cases i <;> simpa [flat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] using h

private theorem near_matrix_det_ne_zero (G : Mat) (hG : coefficientMass (G-flat) ≤ 1/16) :
    G.det ≠ 0 := by
  intro hzero
  obtain ⟨v, hv, hkernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have he : (G-flat) *ᵥ v = -(flat *ᵥ v) := by rw [Matrix.sub_mulVec, hkernel, zero_sub]
  have hn := matrix_mulVec_bound (G-flat) v
  rw [he, norm_neg, flat_mulVec_norm] at hn
  have hm := mul_le_mul_of_nonneg_right hG (norm_nonneg v)
  have hvnorm : ‖v‖ = 0 := by linarith [norm_nonneg v]
  exact hv (norm_eq_zero.mp hvnorm)

private theorem flat_determinant : flat.det = -1 := by
  have hf : flat = Matrix.diagonal (![-1, 1, 1, 1] : E) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [flat, Matrix.diagonal]
  rw [hf, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

theorem near_matrix_determinant_negative (G : Mat)
    (hG : coefficientMass (G-flat) ≤ 1/16) : G.det < 0 := by
  let f : ℝ → Mat := fun t => flat+t • (G-flat)
  have hmass (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : coefficientMass (f t-flat) ≤ 1/16 := by
    have hid : coefficientMass (f t-flat) = t*coefficientMass (G-flat) := by
      simp only [coefficientMass, f, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1,
        Finset.mul_sum]
    rw [hid]
    have hm := mul_le_mul_of_nonneg_right ht.2 (coefficientMass_nonneg (G-flat))
    linarith
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (f t).det ≠ 0 :=
    near_matrix_det_ne_zero _ (hmass t ht)
  have hc : Continuous (fun t : ℝ => (f t).det) := by
    apply Continuous.matrix_det
    dsimp [f]
    fun_prop
  have h0 : (f 0).det = -1 := by simpa [f] using flat_determinant
  have h1 : (f 1).det = G.det := by simp [f]
  by_contra hbad
  have hnon : 0 ≤ G.det := le_of_not_gt hbad
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (f 0).det (f 1).det by rw [h0, h1]; exact ⟨by norm_num, hnon⟩)
  exact hn t ht htz

private theorem actual_time_negative (g : Field) (hn : Near g) (x : E) : g x 0 0 < 0 := by
  have h := (abs_le.mp (hn x e0)).2
  norm_num [Q, B, e0, flat, squareSum, Fin.sum_univ_succ] at h
  linarith

def density (g : Field) (x : E) : ℝ := C4NativeMetricReconstruction.volumeDensity (g x)
def spacetimeMeasure (g : Field) : Measure E := volume.withDensity (fun x => ENNReal.ofReal (density g x))
def atomicMeasure (g : Field) (n : ℕ) : Measure E :=
  Measure.map (sampler n) ((spacetimeMeasure g).restrict (stage n))
def weight (g : Field) (n : ℕ) (i : Sample n) : ℝ≥0∞ := spacetimeMeasure g (cell n i)

theorem actual_cell_weights (g : Field) (n : ℕ) (A : Set E) (hA : MeasurableSet A) :
    atomicMeasure g n A = ∑ i ∈ (sampler n).range.filter (fun i => i ∈ A),
      spacetimeMeasure g (stage n ∩ (sampler n) ⁻¹' {i}) := by
  classical
  rw [atomicMeasure, Measure.map_apply (sampler n).measurable hA,
    Measure.restrict_apply ((sampler n).measurableSet_preimage A)]
  have hsum := (sampler n).sum_measure_preimage_singleton
    (μ := (spacetimeMeasure g).restrict (stage n)) ((sampler n).range.filter (fun i => i ∈ A))
  have hpre : (sampler n) ⁻¹' ((sampler n).range.filter (fun i => i ∈ A) : Set E) =
      (sampler n) ⁻¹' A := by
    ext x
    simp only [mem_preimage, Finset.mem_coe, Finset.mem_filter,
      (sampler n).mem_range_self, true_and]
  rw [hpre] at hsum
  rw [Measure.restrict_apply ((sampler n).measurableSet_preimage A)] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Measure.restrict_apply ((sampler n).measurableSet_fiber i), inter_comm]

private theorem actual_joint_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × E => actualField s hbar GN z.1 z.2) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  have heq : (fun z : ℝ × E => actualField s hbar GN z.1 z.2 i j) =
      (fun z : ℝ × E => flat i j+z.1*P6614.metric s hbar GN
        (P6619.chart.symm z.2) (unindex i) (unindex j)) :=
    funext (fun z => actualField_entry s hbar GN z.1 z.2 i j)
  rw [heq]
  exact contDiff_const.add (contDiff_fst.mul
    ((P6614.actual_metric_smooth s hbar GN _ _).comp
      (P6619.chart.symm.contDiff.comp contDiff_snd)))

private theorem actual_determinant_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × E => (actualField s hbar GN z.1 z.2).det) := by
  have hG := actual_joint_smooth s hbar GN
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ hσ
  apply contDiff_const.mul
  apply contDiff_prod
  intro i hi
  exact (contDiff_apply_apply ℝ ℝ (σ i) i).comp hG

private theorem actual_density_continuous (s : P6614.SpinTwoSource) (hbar GN e : ℝ) :
    Continuous (density (actualField s hbar GN e)) := by
  have hd : Continuous (fun x : E => (actualField s hbar GN e x).det) := by
    simpa only [Function.comp_apply] using
      (actual_determinant_smooth s hbar GN).continuous.comp
        ((continuous_const : Continuous (fun _ : E => e)).prodMk continuous_id)
  change Continuous (fun x : E => Real.sqrt |(actualField s hbar GN e x).det|)
  exact hd.abs.sqrt

private theorem actual_density_smooth_on (s : P6614.SpinTwoSource) (hbar GN R : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => density (actualField s hbar GN z.1) z.2)
      (Icc (-sourceInterval s hbar GN) (sourceInterval s hbar GN) ×ˢ Metric.closedBall 0 R) := by
  let T := Icc (-sourceInterval s hbar GN) (sourceInterval s hbar GN) ×ˢ Metric.closedBall (0 : E) R
  have hneg (z : ℝ × E) (hz : z ∈ T) : (actualField s hbar GN z.1 z.2).det < 0 := by
    exact near_matrix_determinant_negative _
      ((actual_fourier_coefficient_bounds s hbar GN z.1
        (abs_le.mpr hz.1)).small z.2)
  have hs : ContDiffOn ℝ ∞ (fun z : ℝ × E => Real.sqrt (-(actualField s hbar GN z.1 z.2).det)) T :=
    (actual_determinant_smooth s hbar GN).neg.contDiffOn.sqrt
      (fun z hz => neg_ne_zero.mpr (ne_of_lt (hneg z hz)))
  apply hs.congr
  intro z hz
  change Real.sqrt |(actualField s hbar GN z.1 z.2).det| =
    Real.sqrt (-(actualField s hbar GN z.1 z.2).det)
  rw [abs_of_neg (hneg z hz)]

/-- Genuine compact-uniform determinant-density constants for the SAME entire
source interval. They are outputs of actual smoothness/compactness, not source
admission fields or a pointwise differentiation premise. -/
theorem actual_uniform_density_bounds (s : P6614.SpinTwoSource) (hbar GN R : ℝ) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
      ∀ e : ℝ, |e| ≤ sourceInterval s hbar GN →
        (∀ x ∈ Metric.closedBall (0 : E) R,
          density (actualField s hbar GN e) x ≤ M) ∧
        (∀ x ∈ Metric.closedBall (0 : E) R, ∀ y ∈ Metric.closedBall (0 : E) R,
          |density (actualField s hbar GN e) x-density (actualField s hbar GN e) y| ≤ L*‖x-y‖) := by
  let T : Set (ℝ × E) :=
    Icc (-sourceInterval s hbar GN) (sourceInterval s hbar GN) ×ˢ
      Metric.closedBall (0 : E) R
  let f : ℝ × E → ℝ := fun z => density (actualField s hbar GN z.1) z.2
  have hT : IsCompact T := isCompact_Icc.prod (isCompact_closedBall (0 : E) R)
  have hTc : Convex ℝ T := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hf : ContDiffOn ℝ ∞ f T := actual_density_smooth_on s hbar GN R
  have hf1 : ContDiffOn ℝ 1 f T := hf.of_le (by simp)
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, LipschitzOnWith C f T :=
    hf1.exists_lipschitzOnWith (by norm_num) hTc hT
  have hbounded : BddAbove (f '' T) := hT.bddAbove_image hf.continuousOn
  obtain ⟨M, hM⟩ := hbounded
  refine ⟨(C : ℝ), max 0 M, C.coe_nonneg, le_max_left _ _, ?_⟩
  intro e he
  have heT : e ∈ Icc (-sourceInterval s hbar GN) (sourceInterval s hbar GN) :=
    abs_le.mp he
  constructor
  · intro x hx
    have hfx : f (e, x) ≤ M := hM (mem_image_of_mem f ⟨heT, hx⟩)
    exact hfx.trans (le_max_right _ _)
  · intro x hx y hy
    have hxy := hC.dist_le_mul (e, x) (show (e, x) ∈ T from ⟨heT, hx⟩)
      (e, y) (show (e, y) ∈ T from ⟨heT, hy⟩)
    have hd : dist ((e, x) : ℝ × E) (e, y) = ‖x - y‖ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm,
        max_eq_right (norm_nonneg (x - y))]
    rw [hd, Real.dist_eq] at hxy
    exact hxy

def cube (x : E) (h : ℝ) : Set E :=
  Set.pi Set.univ (fun i => Ioc (x i-h/2) (x i+h/2))

private theorem cube_measurable (x : E) (h : ℝ) : MeasurableSet (cube x h) :=
  MeasurableSet.univ_pi (fun i => measurableSet_Ioc)

private theorem cube_volume (x : E) (h : ℝ) (hh : 0 < h) : volume.real (cube x h) = h^4 := by
  rw [measureReal_def, cube,
    Real.volume_pi_Ioc_toReal (show (fun i : Fin 4 => x i - h / 2) ≤
      (fun i : Fin 4 => x i + h / 2) from fun i => by linarith)]
  have hwidth : ∀ i : Fin 4, x i + h / 2 - (x i - h / 2) = h := by
    intro i
    ring
  simp only [hwidth, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem cube_bound (x z : E) (h : ℝ) (hh : 0 ≤ h) (hz : z ∈ cube x h) :
    ‖z-x‖ ≤ h/2 := by
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hh (by norm_num))).2
  intro i
  have hi := hz i (mem_univ i)
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩

private theorem cube_subset_closedBall (x : E) (h : ℝ) (hh : 0 ≤ h) :
    cube x h ⊆ Metric.closedBall x (h/2) := by
  intro z hz
  simpa only [Metric.mem_closedBall, dist_eq_norm] using cube_bound x z h hh hz

private theorem cube_mono (x : E) (a b : ℝ) (hab : a ≤ b) : cube x a ⊆ cube x b := by
  intro z hz i hi
  have hz' := hz i hi
  exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩

def densityObservation (g : Field) (n : ℕ) (x : E) : ℝ :=
  (atomicMeasure g n).real (cube x (scale n))/(scale n)^4

private theorem density_nonnegative (g : Field) (x : E) : 0 ≤ density g x := Real.sqrt_nonneg _

private theorem density_measure_real (g : Field) (A : Set E) (hA : MeasurableSet A)
    (hi : IntegrableOn (density g) A) :
    (spacetimeMeasure g).real A = ∫ z in A, density g z := by
  rw [measureReal_def, spacetimeMeasure, withDensity_apply _ hA]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (density_nonnegative g))]
  exact ENNReal.toReal_ofReal (integral_nonneg (density_nonnegative g))

private theorem cube_density_integrable (g : Field) (hc : Continuous (density g))
    (x : E) (h : ℝ) (hh : 0 ≤ h) : IntegrableOn (density g) (cube x h) :=
  (hc.continuousOn.integrableOn_compact (isCompact_closedBall x (h/2))).mono_set
    (cube_subset_closedBall x h hh)

private theorem cube_finite (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (x : E) (h : ℝ) (hh : 0 ≤ h) : μ (cube x h) ≠ (∞ : ℝ≥0∞) := by
  exact ne_of_lt ((measure_mono (cube_subset_closedBall x h hh)).trans_lt
    ((isCompact_closedBall x (h / 2)).measure_lt_top))

theorem actual_density_cell_error (g : Field) (hc : Continuous (density g))
    (n : ℕ) (x : E) (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hstage : cube x (scale n+2*mesh n) ⊆ stage n)
    (hbound : ∀ z ∈ cube x (scale n+2*mesh n), density g z ≤ M)
    (hlip : ∀ z ∈ cube x (scale n+2*mesh n),
      |density g z-density g x| ≤ L*‖z-x‖) :
    |densityObservation g n x-density g x| ≤ L*scale n+32*M*(mesh n/scale n) := by
  let h := scale n
  let δ := mesh n
  let U := cube x (h+2*δ)
  let V := cube x (h-2*δ)
  let W := cube x h
  let A := (sampler n) ⁻¹' W ∩ stage n
  let C := U \ V
  let μ := spacetimeMeasure g
  letI : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal hc
  have hh : 0 < h := scale_positive n
  have hδ : 0 < δ := mesh_positive n
  have hmesh : δ ≤ h/4 := mesh_scale n
  have hinner : 0 < h-2*δ := by linarith
  have houter : 0 < h+2*δ := by positivity
  have hWU : W ⊆ U := cube_mono x h (h+2*δ) (by linarith)
  have hVU : V ⊆ U := cube_mono x (h-2*δ) (h+2*δ) (by linarith)
  have hVW : V ⊆ W := cube_mono x (h-2*δ) h (by linarith)
  have hUm : MeasurableSet U := cube_measurable _ _
  have hVm : MeasurableSet V := cube_measurable _ _
  have hWm : MeasurableSet W := cube_measurable _ _
  have hCm : MeasurableSet C := hUm.diff hVm
  have hAm : MeasurableSet A := ((sampler n).measurableSet_preimage W).inter
    Metric.isClosed_closedBall.measurableSet
  have hAU : A ⊆ U := by
    intro z hz
    have hq := sampler_close n z hz.2
    intro i hi
    have ha := (abs_component_le_norm (sampler n z-z) i).trans hq
    have hzi := hz.1 i hi
    simp only [Pi.sub_apply] at ha
    exact ⟨by linarith [(abs_le.mp ha).2, hzi.1],
      by linarith [(abs_le.mp ha).1, hzi.2]⟩
  have hVA : V ⊆ A := by
    intro z hz
    have hzU := hVU hz
    have hzstage := hstage hzU
    refine ⟨?_, hzstage⟩
    have hq := sampler_close n z hzstage
    intro i hi
    have ha := (abs_component_le_norm (sampler n z-z) i).trans hq
    have hzi := hz i hi
    simp only [Pi.sub_apply] at ha
    exact ⟨by linarith [(abs_le.mp ha).1, hzi.1],
      by linarith [(abs_le.mp ha).2, hzi.2]⟩
  have hAC : A ⊆ W ∪ C := by
    intro z hz
    by_cases hzW : z ∈ W
    · exact Or.inl hzW
    · exact Or.inr ⟨hAU hz, fun hzV => hzW (hVW hzV)⟩
  have hWC : W ⊆ A ∪ C := by
    intro z hz
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · exact Or.inr ⟨hWU hz, fun hzV => hzA (hVA hzV)⟩
  have hUf : μ U ≠ (∞ : ℝ≥0∞) := cube_finite μ x _ houter.le
  have hAf : μ A ≠ (∞ : ℝ≥0∞) := measure_ne_top_of_subset hAU hUf
  have hWf : μ W ≠ (∞ : ℝ≥0∞) := measure_ne_top_of_subset hWU hUf
  have hCf : μ C ≠ (∞ : ℝ≥0∞) := measure_ne_top_of_subset diff_subset hUf
  have hmassDiff : |μ.real A-μ.real W| ≤ μ.real C := by
    have ha : μ.real A ≤ μ.real W+μ.real C :=
      (measureReal_mono hAC (measure_union_ne_top hWf hCf)).trans
        (measureReal_union_le _ _)
    have hw : μ.real W ≤ μ.real A+μ.real C :=
      (measureReal_mono hWC (measure_union_ne_top hAf hCf)).trans
        (measureReal_union_le _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hCU : C ⊆ U := diff_subset
  have hCVolf : volume C ≠ (∞ : ℝ≥0∞) := measure_ne_top_of_subset hCU
    (cube_finite volume x _ houter.le)
  have hCint : IntegrableOn (density g) C :=
    (cube_density_integrable g hc x _ houter.le).mono_set hCU
  have hμC : μ.real C ≤ M*volume.real C := by
    change (spacetimeMeasure g).real C ≤ M * volume.real C
    rw [density_measure_real g C hCm hCint]
    letI : IsFiniteMeasure (volume.restrict C) := ⟨by simpa using hCVolf.lt_top⟩
    have hb : (fun z => density g z) ≤ᵐ[volume.restrict C] fun _ => M := by
      filter_upwards [ae_restrict_mem hCm] with z hz
      exact hbound z (hCU hz)
    have hi := integral_mono_ae hCint (integrable_const M) hb
    simpa only [integral_const, Measure.real, Measure.restrict_apply_univ,
      smul_eq_mul, mul_comm] using hi
  have hvolC : volume.real C = (h+2*δ)^4-(h-2*δ)^4 := by
    rw [measureReal_diff hVU hVm (cube_finite volume x _ houter.le),
      cube_volume x _ houter, cube_volume x _ hinner]
  have hpoly : (h+2*δ)^4-(h-2*δ)^4 ≤ 20*h^3*δ := by
    have hsq : δ^2 ≤ h^2/16 := by
      have hm := mul_nonneg (sub_nonneg.mpr hmesh)
        (show 0 ≤ h/4+δ by positivity)
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ 64*h*δ)
    nlinarith
  have hboundary : |μ.real A-μ.real W| ≤ 20*M*h^3*δ := by
    apply hmassDiff.trans
    apply hμC.trans
    rw [hvolC]
    have hm := mul_le_mul_of_nonneg_left hpoly hM
    nlinarith
  have hsample : (atomicMeasure g n).real W = μ.real A := by
    rw [measureReal_def, atomicMeasure, Measure.map_apply (sampler n).measurable hWm,
      Measure.restrict_apply ((sampler n).measurableSet_preimage W)]
    rfl
  have haverage : |μ.real W/(h^4)-density g x| ≤ L*h := by
    have hi := cube_density_integrable g hc x h hh.le
    have hWvolf := cube_finite volume x h hh.le
    letI : IsFiniteMeasure (volume.restrict W) := ⟨by simpa using hWvolf.lt_top⟩
    have hI : |∫ z in W, density g z-density g x| ≤ (L*h)*volume.real W := by
      have hb : ∀ᵐ z ∂volume.restrict W, |density g z-density g x| ≤ L*h := by
        filter_upwards [ae_restrict_mem hWm] with z hz
        have hl := hlip z (hWU hz)
        have hdist := cube_bound x z h hh.le hz
        have hm := mul_le_mul_of_nonneg_left hdist hL
        nlinarith
      have hn := norm_integral_le_of_norm_le_const
        (μ := volume.restrict W) (f := fun z : E => density g z - density g x)
        (C := L * h) (by simpa only [Real.norm_eq_abs] using hb)
      simpa only [Real.norm_eq_abs, measureReal_restrict_apply_univ] using hn
    have hId : (∫ z in W, density g z-density g x) =
        μ.real W-density g x*h^4 := by
      rw [integral_sub hi (integrable_const _), ← density_measure_real g W hWm hi,
        integral_const, measureReal_restrict_apply_univ, cube_volume x h hh]
      simp only [μ, smul_eq_mul, mul_comm]
    rw [hId, cube_volume x h hh] at hI
    have hquot : μ.real W/h^4-density g x = (μ.real W-density g x*h^4)/h^4 := by
      field_simp [hh.ne'] <;> ring
    rw [hquot, abs_div, abs_of_pos (pow_pos hh _)]
    exact (div_le_iff₀ (pow_pos hh _)).2 (by nlinarith only [hI])
  have hsampleError : |(atomicMeasure g n).real W/h^4-μ.real W/h^4| ≤ 20*M*(δ/h) := by
    rw [hsample, ← sub_div, abs_div, abs_of_pos (pow_pos hh _)]
    apply (div_le_iff₀ (pow_pos hh _)).2
    have hid : (20*M*(δ/h))*h^4 = 20*M*h^3*δ := by
      field_simp [hh.ne'] <;> ring
    rw [hid]
    exact hboundary
  change |(atomicMeasure g n).real W/h^4-density g x| ≤ L*h+32*M*(δ/h)
  have htriangle := abs_sub_le ((atomicMeasure g n).real W/h^4)
    (μ.real W/h^4) (density g x)
  have hMr := mul_nonneg hM (div_nonneg hδ.le hh.le)
  linarith

theorem actual_fourier_density_errors (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E) (hK : IsCompact K) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧
      ∀ᶠ n : ℕ in atTop, ∀ e : ℝ, |e| ≤ sourceInterval s hbar GN →
        ∀ x ∈ K, |densityObservation (actualField s hbar GN e) n x-
          C4NativeMetricReconstruction.volumeDensity (actualField s hbar GN e x)| ≤
          L*scale n+32*M*(mesh n/scale n) := by
  obtain ⟨R, hRpos, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨L, M, hL, hM, hLM⟩ := actual_uniform_density_bounds s hbar GN (R+1)
  obtain ⟨N, hN⟩ := exists_nat_gt (R+1)
  refine ⟨L, M, hL, hM, eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hn e he x hx
  have hh := scale_positive n
  have hmpos := mesh_positive n
  have hRstage : R+1 ≤ (n : ℝ)+10 := by
    have hNN : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hxball : x ∈ Metric.closedBall (0 : E) (R+1) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (show ‖x‖ ≤ R+1 by linarith [hR x hx])
  have hout (z : E) (hz : z ∈ cube x (scale n+2*mesh n)) :
      z ∈ Metric.closedBall (0 : E) (R+1) := by
    have hclose := cube_bound x z (scale n+2*mesh n)
      (by positivity : 0 ≤ scale n+2*mesh n) hz
    have hnz : ‖z‖ ≤ R+1 := by
      have ht : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - x) x
      have hh := scale_le_one n
      have hm := mesh_scale n
      linarith [hR x hx]
    simpa only [Metric.mem_closedBall, dist_zero_right] using hnz
  apply actual_density_cell_error (actualField s hbar GN e)
    (actual_density_continuous s hbar GN e) n x L M hL hM
  · intro z hz
    have hb := hout z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hb
    simpa only [stage, Metric.mem_closedBall, dist_zero_right] using hb.trans hRstage
  · intro z hz
    exact (hLM e he).1 z (hout z hz)
  · intro z hz
    exact (hLM e he).2 z (hout z hz) x hxball

private theorem root_budget_tendsto (L : ℝ) :
    Tendsto (fun n => 16*rootError L n+3*scale n) atTop (𝓝 0) := by
  simpa only [mul_zero, add_zero] using
    ((rootError_tendsto L).const_mul 16).add (scale_tendsto.const_mul 3)

theorem actual_fourier_negative_root_limit (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) (x : E) (k : Fin 6) :
    Tendsto (fun n => (rootObservation (actualField s hbar GN e) n x k).1) atTop
      (𝓝 (trueRoots (actualField s hbar GN e)
        (coefficient_near _ _ (actual_fourier_coefficient_bounds s hbar GN e he)) x k).1) := by
  have herr := actual_fourier_root_errors s hbar GN {x} isCompact_singleton
  have hbudget := root_budget_tendsto (sourceSlope s hbar GN)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [herr, hbudget.eventually (Iio_mem_nhds hε)] with n hn hb
  simpa only [Real.dist_eq] using (hn e he x (mem_singleton x) k).1.trans_lt hb

theorem actual_fourier_positive_root_limit (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) (x : E) (k : Fin 6) :
    Tendsto (fun n => (rootObservation (actualField s hbar GN e) n x k).2) atTop
      (𝓝 (trueRoots (actualField s hbar GN e)
        (coefficient_near _ _ (actual_fourier_coefficient_bounds s hbar GN e he)) x k).2) := by
  have herr := actual_fourier_root_errors s hbar GN {x} isCompact_singleton
  have hbudget := root_budget_tendsto (sourceSlope s hbar GN)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [herr, hbudget.eventually (Iio_mem_nhds hε)] with n hn hb
  simpa only [Real.dist_eq] using (hn e he x (mem_singleton x) k).2.trans_lt hb

theorem actual_fourier_density_limit (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) (x : E) :
    Tendsto (fun n => densityObservation (actualField s hbar GN e) n x) atTop
      (𝓝 (C4NativeMetricReconstruction.volumeDensity (actualField s hbar GN e x))) := by
  obtain ⟨L, M, hL, hM, herr⟩ := actual_fourier_density_errors s hbar GN {x} isCompact_singleton
  have hb : Tendsto (fun n => L*scale n+32*M*(mesh n/scale n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (scale_tendsto.const_mul L).add (mesh_ratio_tendsto.const_mul (32*M))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  apply eventually_atTop.mp
  filter_upwards [herr, hb.eventually (Iio_mem_nhds hε)] with n hn hb
  simpa only [Real.dist_eq] using (hn e he x (mem_singleton x)).trans_lt hb

/-- The requested SAME raw Fourier-metric return from ACTUAL finite causal
bits and actual determinant cell masses. All twelve root-coordinate limits
and the density limit are proved outputs above. No target-valued admission,
observation-convergence, Einstein, smooth-flow, area or entropy premise occurs.

This is the flat-reference first-order source family; it is NOT an original
C4/139 closure, finite-e nonlinear Einstein solution or geodesic/tube/K return.
-/
theorem actual_native_fourier_metric_return (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) (x : E) :
    Tendsto (fun n => C4NativeMetricReconstruction.decode
      (rootObservation (actualField s hbar GN e) n x)
      (densityObservation (actualField s hbar GN e) n x)) atTop
        (𝓝 (actualField s hbar GN e x)) := by
  have hb := actual_fourier_coefficient_bounds s hbar GN e he
  have hn := coefficient_near _ _ hb
  let R := trueRoots (actualField s hbar GN e) hn x
  apply C4NativeMetricReconstruction.decode_observations_tendsto
    (actualField s hbar GN e x) (hb.symmetric x)
    (actual_time_negative _ hn x) (near_matrix_determinant_negative _ (hb.small x)) R
  · intro k
    have h := (trueRoots_spec (actualField s hbar GN e) hn x k).1.2
    dsimp only [R]
    linarith
  · intro k
    have h := (trueRoots_spec (actualField s hbar GN e) hn x k).2.1.1
    dsimp only [R]
    linarith
  · intro k
    change Q (actualField s hbar GN e x) (ray k (R k).1) = 0
    exact (trueRoots_spec (actualField s hbar GN e) hn x k).2.2.1
  · intro k
    change Q (actualField s hbar GN e x) (ray k (R k).2) = 0
    exact (trueRoots_spec (actualField s hbar GN e) hn x k).2.2.2
  · exact actual_fourier_negative_root_limit s hbar GN e he x
  · exact actual_fourier_positive_root_limit s hbar GN e he x
  · exact actual_fourier_density_limit s hbar GN e he x

end SixBirdsQGGR.Continuum.P6639

end

