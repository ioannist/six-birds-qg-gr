import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualGeodesicVariationalReturn
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000


/-! P6662 source-only. ROOT owns compilation and all qualification.
The auxiliary metric in `Lawful` is used only to prove applicability of a
decoder estimate. The native reconstruction `nativeMetric` does not read it.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter
open scoped Topology ContDiff BigOperators Classical NNReal

namespace SixBirdsQGGR.Continuum.P6662
open P6639
namespace Decoder
abbrev Roots := C4NativeMetricReconstruction.RootData
abbrev Obs := Roots × ℝ
abbrev Y := Obs × Mat
private abbrev rawMatrixNormedGroup : NormedAddCommGroup Mat :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedGroup
private abbrev rawMatrixNormedSpace : NormedSpace ℝ Mat :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedSpace

def read (o : Obs) : Mat := C4NativeMetricReconstruction.decode o.1 o.2
def nativeObs (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (n : ℕ) (x : E) : Obs :=
  (rootObservation (actualField s hbar GN e) n x,
    densityObservation (actualField s hbar GN e) n x)
def nativeMetric (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (n : ℕ) (x : E) : Mat :=
  read (nativeObs s hbar GN e n x)

theorem abs_entry_le_mass (G : Mat) (i j : Fin 4) : |G i j| ≤ coefficientMass G := by
  calc
    |G i j| ≤ ∑ b : Fin 4, |G i b| :=
      Finset.single_le_sum (fun b _ => abs_nonneg (G i b)) (Finset.mem_univ j)
    _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, |G a b| :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => abs_nonneg (G a b)))
        (Finset.mem_univ i)

theorem norm_le_mass (G : Mat) : ‖G‖ ≤ coefficientMass G := by
  have hnon : 0 ≤ coefficientMass G :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (G i j)))
  apply (pi_norm_le_iff_of_nonneg hnon).2
  intro i
  apply (pi_norm_le_iff_of_nonneg hnon).2
  intro j
  simpa only [Real.norm_eq_abs] using abs_entry_le_mass G i j

theorem small_time (G : Mat) (hG : coefficientMass (G-flat) ≤ 1/16) : G 0 0 < 0 := by
  have h := (abs_le.mp ((abs_entry_le_mass (G-flat) 0 0).trans hG)).2
  norm_num [Matrix.sub_apply, flat] at h
  linarith

/-- A direct mass-to-cone adapter, independent of all root choices. -/
theorem small_near (g : Field) (hg : ∀ x, coefficientMass (g x-flat) ≤ 1/16) : Near g := by
  intro x v
  have hsum : 0 ≤ squareSum v := Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hsq (i : Fin 4) : (v i)^2 ≤ squareSum v :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hpair (i j : Fin 4) : |v i| *|v j| ≤ squareSum v := by
    nlinarith [sq_nonneg (|v i|-|v j|), sq_abs (v i), sq_abs (v j), hsq i, hsq j]
  have hid : Q (g x) v-Q flat v =
      ∑ i : Fin 4, ∑ j : Fin 4, v i*(g x-flat) i j*v j := by
    simp only [Q, B, Matrix.sub_apply, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
  rw [hid]
  calc
    |∑ i : Fin 4, ∑ j : Fin 4, v i*(g x-flat) i j*v j| ≤
        ∑ i : Fin 4, ∑ j : Fin 4, |v i*(g x-flat) i j*v j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, |(g x-flat) i j| *squareSum v := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hpair i j) (abs_nonneg ((g x-flat) i j))]
    _ = coefficientMass (g x-flat)*squareSum v := by simp [coefficientMass, Finset.sum_mul]
    _ ≤ (1/16 : ℝ)*squareSum v := mul_le_mul_of_nonneg_right (hg x) hsum
    _ ≤ (1/4 : ℝ)*squareSum v := by nlinarith

def actualRoots (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) (x : E) : Roots :=
  trueRoots (actualField s hbar GN e)
    (small_near _ (actual_fourier_coefficient_bounds s hbar GN e he).small) x

theorem actualRoots_spec (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) (x : E) (k : Fin 6) :
    (actualRoots s hbar GN e he x k).1 ∈ Icc (-2 : ℝ) (-1/4) ∧
    (actualRoots s hbar GN e he x k).2 ∈ Icc (1/4 : ℝ) 2 ∧
    Q (actualField s hbar GN e x) (ray k (actualRoots s hbar GN e he x k).1) = 0 ∧
    Q (actualField s hbar GN e x) (ray k (actualRoots s hbar GN e he x k).2) = 0 := by
  exact Classical.choose_spec (Classical.choose_spec
    (actual_signed_roots (actualField s hbar GN e)
      (small_near _ (actual_fourier_coefficient_bounds s hbar GN e he).small) x k))

/-- Compact closed graph: no assertion that the selected roots are continuous. -/
def Base : Set (Roots × Mat) := {z |
  coefficientMass (z.2-flat) ≤ 1/16 ∧
  (∀ i j, z.2 i j = z.2 j i) ∧
  ∀ k : Fin 6, (z.1 k).1 ∈ Icc (-2 : ℝ) (-1/4) ∧
    (z.1 k).2 ∈ Icc (1/4 : ℝ) 2 ∧
    Q z.2 (ray k (z.1 k).1) = 0 ∧ Q z.2 (ray k (z.1 k).2) = 0}
def lift (z : Roots × Mat) : Y := ((z.1,C4NativeMetricReconstruction.volumeDensity z.2),z.2)
def Lawful : Set Y := lift '' Base

theorem base_closed : IsClosed Base := by
  have hm : Continuous (fun z : Roots × Mat => coefficientMass (z.2-flat)) := by
    unfold coefficientMass
    fun_prop
  unfold Base
  apply IsClosed.inter (isClosed_le hm continuous_const)
  apply IsClosed.inter
  · simpa only [iInter_setOf] using
      (isClosed_iInter (fun i : Fin 4 => isClosed_iInter (fun j : Fin 4 =>
        isClosed_eq (by fun_prop : Continuous (fun z : Roots × Mat => z.2 i j))
          (by fun_prop : Continuous (fun z : Roots × Mat => z.2 j i)))))
  · have hk (k : Fin 6) : IsClosed {z : Roots × Mat |
        (z.1 k).1 ∈ Icc (-2 : ℝ) (-1/4) ∧
        (z.1 k).2 ∈ Icc (1/4 : ℝ) 2 ∧
        Q z.2 (ray k (z.1 k).1) = 0 ∧ Q z.2 (ray k (z.1 k).2) = 0} := by
      apply IsClosed.inter
      · exact isClosed_Icc.preimage (by fun_prop)
      apply IsClosed.inter
      · exact isClosed_Icc.preimage (by fun_prop)
      apply IsClosed.inter <;> apply isClosed_eq
      all_goals
        first
        | exact continuous_const
        | unfold Q B ray C4NativeMetricReconstruction.ray
          simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
            Matrix.cons_val_zero,Matrix.cons_val_succ]
          fun_prop
    simpa only [iInter_setOf] using isClosed_iInter hk

theorem base_compact : IsCompact Base := by
  apply ((isCompact_closedBall (0 : Roots) 2).prod
    (isCompact_closedBall flat (1/16))).of_isClosed_subset base_closed
  intro z hz
  refine ⟨?_, ?_⟩
  · simp only [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).2
    intro k
    rw [Prod.norm_def]
    apply max_le
    · simpa only [Real.norm_eq_abs] using
        abs_le.mpr ⟨(hz.2.2 k).1.1, by linarith [(hz.2.2 k).1.2]⟩
    · simpa only [Real.norm_eq_abs] using
        abs_le.mpr ⟨by linarith [(hz.2.2 k).2.1.1], (hz.2.2 k).2.1.2⟩
  · simpa only [Metric.mem_closedBall, dist_eq_norm] using (norm_le_mass (z.2-flat)).trans hz.1

theorem lift_continuous : Continuous lift := by
  have hdet : Continuous (fun z : Roots × Mat => z.2.det) := continuous_snd.matrix_det
  exact (continuous_fst.prodMk hdet.abs.sqrt).prodMk continuous_snd

theorem lawful_compact : IsCompact Lawful := base_compact.image lift_continuous

def good : Set Y := {y | (∀ k : Fin 6, (y.1.1 k).1*(y.1.1 k).2 ≠ 0) ∧
  (C4NativeMetricReconstruction.normalized y.1.1).det ≠ 0 ∧ y.1.2 ≠ 0}

theorem normalized_smoothAt (R : Roots)
    (hR : ∀ k, (R k).1*(R k).2 ≠ 0) :
    ContDiffAt ℝ ∞ C4NativeMetricReconstruction.normalized R := by
  have hq (k : Fin 6) : ContDiffAt ℝ ∞
      (fun S : Roots => C4NativeMetricReconstruction.rootQ S k) R := by
    exact contDiffAt_const.div (by fun_prop) (hR k)
  have ha (k : Fin 6) : ContDiffAt ℝ ∞
      (fun S : Roots => C4NativeMetricReconstruction.rootA S k) R := by
    exact (by fun_prop : ContDiffAt ℝ ∞ (fun S : Roots => (S k).1+(S k).2) R).div
      (by fun_prop) (mul_ne_zero (by norm_num) (hR k))
  apply contDiffAt_pi.2
  intro i
  apply contDiffAt_pi.2
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [C4NativeMetricReconstruction.normalized, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    first | exact contDiffAt_const | exact ha _ | exact hq _ |
      exact (((hq _).sub (hq _)).sub (hq _)).div_const 2

theorem determinant_smoothAt {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : A → Mat) (a : A) (hf : ContDiffAt ℝ ∞ f a) :
    ContDiffAt ℝ ∞ (fun x => (f x).det) a := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ hσ
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i hi
  exact (contDiff_apply_apply ℝ ℝ (σ i) i).contDiffAt.comp a hf

theorem good_open : IsOpen good := by
  let A : Set Y := {y | ∀ k : Fin 6, (y.1.1 k).1*(y.1.1 k).2 ≠ 0}
  have hAo : IsOpen A := by
    dsimp only [A]
    simp only [setOf_forall]
    apply isOpen_iInter_of_finite
    intro k
    exact isOpen_ne_fun
      (by fun_prop : Continuous (fun y : Y => (y.1.1 k).1*(y.1.1 k).2))
      continuous_const
  apply isOpen_iff_mem_nhds.2
  intro y hy
  have hA : A ∈ 𝓝 y := hAo.mem_nhds hy.1
  have hN : ContinuousAt (fun z : Y => C4NativeMetricReconstruction.normalized z.1.1) y :=
    ContinuousAt.comp' (g:=C4NativeMetricReconstruction.normalized)
      (f:=fun z : Y => z.1.1)
      (normalized_smoothAt y.1.1 hy.1).continuousAt (by fun_prop)
  have hdet : ∀ᶠ z in 𝓝 y, (C4NativeMetricReconstruction.normalized z.1.1).det ≠ 0 :=
    ((continuous_id.matrix_det : Continuous (Matrix.det : Mat → ℝ)).continuousAt.comp hN).eventually_ne hy.2.1
  have hrho : ∀ᶠ z : Y in 𝓝 y, z.1.2 ≠ 0 :=
    (continuous_snd.comp continuous_fst).continuousAt.eventually_ne hy.2.2
  filter_upwards [hA,hdet,hrho] with z hz hd hr
  exact ⟨hz,hd,hr⟩

theorem read_smoothAt (y : Y) (hy : y ∈ good) :
    ContDiffAt ℝ ∞ (fun z : Y => read z.1) y := by
  have hN : ContDiffAt ℝ ∞ (fun z : Y => C4NativeMetricReconstruction.normalized z.1.1) y :=
    ContDiffAt.fun_comp (g:=C4NativeMetricReconstruction.normalized)
      (f:=fun z : Y => z.1.1) y (normalized_smoothAt y.1.1 hy.1)
      (by fun_prop)
  have hdet := determinant_smoothAt _ y hN
  have hV : ContDiffAt ℝ ∞
      (fun z : Y => C4NativeMetricReconstruction.volumeDensity
        (C4NativeMetricReconstruction.normalized z.1.1)) y :=
    by
      have ha : ContDiffAt ℝ ∞ (fun z : Y => |(C4NativeMetricReconstruction.normalized z.1.1).det|) y := by
        simpa only [Real.norm_eq_abs] using hdet.norm ℝ hy.2.1
      exact ha.sqrt (abs_ne_zero.mpr hy.2.1)
  have hVne : C4NativeMetricReconstruction.volumeDensity
      (C4NativeMetricReconstruction.normalized y.1.1) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (abs_pos.mpr hy.2.1)
  have hquot : ContDiffAt ℝ ∞
      (fun z : Y => z.1.2 / C4NativeMetricReconstruction.volumeDensity
        (C4NativeMetricReconstruction.normalized z.1.1)) y :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun z : Y => z.1.2) y).div hV hVne
  exact (hquot.sqrt (div_ne_zero hy.2.2 hVne)).smul hN

/-- Nondegeneracy is earned from the exact decoder identity and its 00 entry.
This deliberately avoids the inaccessible private normalized_eq theorem. -/
theorem lawful_good : Lawful ⊆ good := by
  rintro y ⟨⟨R,G⟩,h, rfl⟩
  have ht : G 0 0 < 0 := small_time G h.1
  have hd : G.det < 0 := near_matrix_determinant_negative G h.1
  have hm (k) : (R k).1 < 0 := by linarith [(h.2.2 k).1.2]
  have hp (k) : 0 < (R k).2 := by linarith [(h.2.2 k).2.1.1]
  have hex := C4NativeMetricReconstruction.decode_exact G h.2.1 ht hd R hm hp
    (fun k => (h.2.2 k).2.2.1) (fun k => (h.2.2 k).2.2.2)
  have hNdet : (C4NativeMetricReconstruction.normalized R).det ≠ 0 := by
    intro hz
    have hbad : G.det = 0 := by
      rw [← hex, C4NativeMetricReconstruction.decode, Matrix.det_smul, hz, mul_zero]
    exact (ne_of_lt hd) hbad
  exact ⟨fun k => mul_ne_zero (ne_of_lt (hm k)) (ne_of_gt (hp k)),hNdet,
    Real.sqrt_ne_zero'.2 (abs_pos.mpr (ne_of_lt hd))⟩

theorem lawful_read (y : Y) (hy : y ∈ Lawful) : read y.1 = y.2 := by
  rcases hy with ⟨⟨R,G⟩,h,rfl⟩
  exact C4NativeMetricReconstruction.decode_exact G h.2.1 (small_time G h.1)
    (near_matrix_determinant_negative G h.1) R
    (fun k => by linarith [(h.2.2 k).1.2])
    (fun k => by linarith [(h.2.2 k).2.1.1])
    (fun k => (h.2.2 k).2.2.1) (fun k => (h.2.2 k).2.2.2)

/-- ONE common Lipschitz constant and ONE common input margin, independently
earned on a closed lawful class. Neither is an estimator admission field. -/
theorem uniform_decoder : ∃ (δ : ℝ) (C : ℝ≥0), 0 < δ ∧
    ∀ y ∈ Lawful, ∀ o : Obs, ‖o-y.1‖ < δ → ‖read o-y.2‖ ≤ (C : ℝ)*‖o-y.1‖ := by
  let F : Y → Y := fun y => (0,read y.1)
  have hF : ContDiffOn ℝ ∞ F good := by
    intro y hy
    exact (contDiffAt_const.prodMk (read_smoothAt y hy)).contDiffWithinAt
  obtain ⟨G,U,hU,hCU,hUg,hG,hGc,hGF⟩ :=
    P6651.compact_field_extension F good good_open hF Lawful lawful_compact lawful_good
  obtain ⟨δ,hδ,hδU⟩ := lawful_compact.exists_thickening_subset_open hU hCU
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hGc hG (by simp)
  refine ⟨δ,C,hδ,?_⟩
  intro y hy o ho
  have hdist : dist (o,y.2) y = ‖o-y.1‖ := by simp [dist_eq_norm, Prod.norm_def]
  have hoU : (o,y.2) ∈ U := hδU (Metric.mem_thickening_iff.2 ⟨y,hy,by simpa [hdist] using ho⟩)
  have hyU : y ∈ U := hCU hy
  have hbound := hC.dist_le_mul (o,y.2) y
  have hGo := hGF hoU
  have hGy := hGF hyU
  rw [hGo,hGy] at hbound
  have hread : dist (F (o,y.2)) (F y) = ‖read o-y.2‖ := by
    simp [F,dist_eq_norm,Prod.norm_def,lawful_read y hy]
  rw [hread,hdist] at hbound
  exact hbound

theorem actual_lawful (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) (x : E) :
    ((actualRoots s hbar GN e he x,
      C4NativeMetricReconstruction.volumeDensity (actualField s hbar GN e x)),
      actualField s hbar GN e x) ∈ Lawful := by
  refine ⟨(actualRoots s hbar GN e he x,actualField s hbar GN e x),?_,rfl⟩
  have hb := actual_fourier_coefficient_bounds s hbar GN e he
  exact ⟨hb.small x,hb.symmetric x,actualRoots_spec s hbar GN e he x⟩

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_le_one (n : ℕ) : scale n ≤ 1 := by
  unfold scale
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [Nat.cast_nonneg (α := ℝ) n]
theorem mesh_ratio (n : ℕ) : mesh n/scale n = (scale n)^3/16 := by
  unfold mesh
  field_simp [(scale_pos n).ne'] <;> ring
theorem mesh_ratio_le (n : ℕ) : mesh n/scale n ≤ scale n/16 := by
  rw [mesh_ratio]
  have h := pow_le_one₀ (scale_pos n).le (scale_le_one n) (n := 2)
  nlinarith [mul_le_mul_of_nonneg_left h (scale_pos n).le]
theorem scale_zero : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Actual thirteen-coordinate native observation error, compact uniform in
points and uniform on the ENTIRE original source interval. -/
theorem actual_observation_error (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ e : ℝ, ∀ he : |e| ≤ sourceInterval s hbar GN, ∀ x ∈ K,
      ‖nativeObs s hbar GN e n x-
        (actualRoots s hbar GN e he x,
          C4NativeMetricReconstruction.volumeDensity (actualField s hbar GN e x))‖ ≤ B*scale n := by
  obtain ⟨L,M,hL,hM,hρ⟩ := actual_fourier_density_errors s hbar GN K hK
  let A : ℝ := 16*observationConstant (sourceSlope s hbar GN)*(17/16)+3
  let B : ℝ := A+L+2*M
  have hS : 0 ≤ sourceSlope s hbar GN :=
    (actual_fourier_coefficient_bounds s hbar GN 0 (by simpa using (sourceInterval_positive s hbar GN).le)).nonnegative
  have hA : 0 ≤ A := by unfold A observationConstant; positivity
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  filter_upwards [actual_fourier_root_errors s hbar GN K hK,hρ] with n hn hρn
  intro e he x hx
  have hroot (k : Fin 6) := hn e he x hx k
  have hroot' (k : Fin 6) :
      |(rootObservation (actualField s hbar GN e) n x k).1-(actualRoots s hbar GN e he x k).1| ≤ A*scale n ∧
      |(rootObservation (actualField s hbar GN e) n x k).2-(actualRoots s hbar GN e he x k).2| ≤ A*scale n := by
    have hb : 16*rootError (sourceSlope s hbar GN) n+3*scale n ≤ A*scale n := by
      have hO : 0 ≤ observationConstant (sourceSlope s hbar GN) := by unfold observationConstant; positivity
      dsimp only [rootError,A]
      nlinarith [mul_le_mul_of_nonneg_left (mesh_ratio_le n) hO]
    exact ⟨(hroot k).1.trans hb,(hroot k).2.trans hb⟩
  have hd := hρn e he x hx
  have hd' : |densityObservation (actualField s hbar GN e) n x-
      C4NativeMetricReconstruction.volumeDensity (actualField s hbar GN e x)| ≤ (L+2*M)*scale n := by
    nlinarith [mul_le_mul_of_nonneg_left (mesh_ratio_le n) (show 0 ≤ 32*M by positivity)]
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by dsimp [B]; positivity) (scale_pos n).le)).2
    intro k
    rw [Prod.norm_def]
    apply max_le
    · exact (hroot' k).1.trans (by dsimp [B]; nlinarith [scale_pos n])
    · exact (hroot' k).2.trans (by dsimp [B]; nlinarith [scale_pos n])
  · exact hd'.trans (by dsimp [B]; nlinarith [scale_pos n])

/-- The required quantitative C0 return. This is stronger than the accepted
pointwise decoder limit and is earned from ACTUAL native scalar bounds. -/
theorem actual_uniform_metric_error (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ e : ℝ, |e| ≤ sourceInterval s hbar GN → ∀ x ∈ K,
        ‖nativeMetric s hbar GN e n x-actualField s hbar GN e x‖ ≤ C*scale n := by
  obtain ⟨δ,A,hδ,hA⟩ := uniform_decoder
  obtain ⟨B,hB,hobs⟩ := actual_observation_error s hbar GN K hK
  have hsmall : ∀ᶠ n : ℕ in atTop, B*scale n < δ :=
    (scale_zero.const_mul B).eventually (Iio_mem_nhds (by simpa using hδ))
  refine ⟨(A : ℝ)*B,mul_nonneg A.coe_nonneg hB,?_⟩
  filter_upwards [hobs,hsmall] with n hn hsmalln
  intro e he x hx
  have ho := hn e he x hx
  have hb := hA _ (actual_lawful s hbar GN e he x) (nativeObs s hbar GN e n x)
    (ho.trans_lt hsmalln)
  exact hb.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ho A.coe_nonneg)

end Decoder
end SixBirdsQGGR.Continuum.P6662
end

noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators Classical NNReal
namespace SixBirdsQGGR.Continuum.P6662

section FiniteCalculus
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def central1 (f : V → W) (v : V) (d : ℝ) (x : V) : W :=
  (2*d)⁻¹ • (f (x+d • v)-f (x-d • v))
def central2 (f : V → W) (v w : V) (d : ℝ) (x : V) : W :=
  central1 (fun y => central1 f w d y) v d x
def stencil (f : V → W) (r : Fin 3) (v w : V) (d : ℝ) (x : V) : W :=
  if r = 0 then f x else if r = 1 then central1 f v d x else central2 f v w d x
def rawJet (f : V → W) (r : Fin 3) (v w : V) (x : V) : W :=
  if r = 0 then f x else if r = 1 then fderiv ℝ f x v else
    fderiv ℝ (fderiv ℝ f) x v w

theorem central2_literal (f : V → W) (v w : V) (d : ℝ) (x : V) :
    central2 f v w d x = (4*d^2)⁻¹ •
      (f (x+d • v+d • w)-f (x+d • v-d • w)-
       f (x-d • v+d • w)+f (x-d • v-d • w)) := by
  by_cases hd : d = 0
  · simp [central2,central1,hd]
  simp only [central2,central1,smul_sub,smul_smul]
  match_scalars <;> (try field_simp [hd]) <;> ring

theorem central1_linear (f g : V → W) (c : ℝ) (v : V) (d : ℝ) (x : V) :
    central1 (fun y => f y+c • g y) v d x =
      central1 f v d x+c • central1 g v d x := by
  simp only [central1]
  module
theorem stencil_linear (f g : V → W) (c : ℝ) (r : Fin 3)
    (v w : V) (d : ℝ) (x : V) :
    stencil (fun y => f y+c • g y) r v w d x =
      stencil f r v w d x+c • stencil g r v w d x := by
  fin_cases r <;> simp [stencil,central2,central1_linear]

theorem central1_error (f g : V → W) (v : V) (d ε : ℝ) (x : V)
    (hd : 0 < d) (hp : ‖f (x+d • v)-g (x+d • v)‖ ≤ ε)
    (hm : ‖f (x-d • v)-g (x-d • v)‖ ≤ ε) :
    ‖central1 f v d x-central1 g v d x‖ ≤ ε/d := by
  have hid : central1 f v d x-central1 g v d x =
      (2*d)⁻¹ • ((f (x+d • v)-g (x+d • v))-(f (x-d • v)-g (x-d • v))) := by
    simp only [central1]
    module
  rw [hid,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  calc
    (2*d)⁻¹*‖(f (x+d • v)-g (x+d • v))-(f (x-d • v)-g (x-d • v))‖ ≤
        (2*d)⁻¹*(ε+ε) := by gcongr; exact (norm_sub_le _ _).trans (add_le_add hp hm)
    _ = ε/d := by field_simp [hd.ne'] <;> ring

theorem one_shift (v : V) (hv : ‖v‖ ≤ 1) (d : ℝ) (hd : 0 ≤ d) (x : V) :
    ‖(x+d • v)-x‖ ≤ d ∧ ‖(x-d • v)-x‖ ≤ d := by
  have h : ‖d • v‖ ≤ d := by
    rw [norm_smul,Real.norm_of_nonneg hd]
    nlinarith
  constructor
  · simpa only [add_sub_cancel_left] using h
  · simpa only [sub_sub_cancel_left,norm_neg] using h

theorem double_shift (v w : V) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (d : ℝ) (hd : 0 ≤ d) (x : V) :
    (‖(x+d • v+d • w)-x‖ ≤ 2*d ∧ ‖(x+d • v-d • w)-x‖ ≤ 2*d) ∧
    (‖(x-d • v+d • w)-x‖ ≤ 2*d ∧ ‖(x-d • v-d • w)-x‖ ≤ 2*d) := by
  have hv' := one_shift v hv d hd x
  have hw' := one_shift w hw d hd x
  have hnormp : ‖d • v‖ ≤ d := by simpa using hv'.1
  have hnormq : ‖d • w‖ ≤ d := by simpa using hw'.1
  constructor <;> constructor
  · have h : (x+d • v+d • w)-x = d • v+d • w := by abel
    rw [h]
    exact (norm_add_le _ _).trans (by linarith)
  · have h : (x+d • v-d • w)-x = d • v-d • w := by abel
    rw [h]
    exact (norm_sub_le _ _).trans (by linarith)
  · have h : (x-d • v+d • w)-x = -(d • v)+d • w := by abel
    rw [h]
    exact (norm_add_le _ _).trans (by simpa only [norm_neg] using (show ‖d • v‖+‖d • w‖ ≤ 2*d by linarith))
  · have h : (x-d • v-d • w)-x = -(d • v)-d • w := by abel
    rw [h]
    exact (norm_sub_le _ _).trans (by simpa only [norm_neg] using (show ‖d • v‖+‖d • w‖ ≤ 2*d by linarith))

/-- Exact absolute-coefficient noise amplification of the literal stencil. -/
theorem stencil_error (f g : V → W) (r : Fin 3) (v w : V)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (d ε : ℝ) (x : V)
    (hd : 0 < d) (hε : 0 ≤ ε)
    (hfg : ∀ y : V, ‖y-x‖ ≤ 2*d → ‖f y-g y‖ ≤ ε) :
    ‖stencil f r v w d x-stencil g r v w d x‖ ≤ ε/d^r.val := by
  have hs := one_shift v hv d hd.le x
  have hc := double_shift v w hv hw d hd.le x
  fin_cases r
  · simpa [stencil] using hfg x (by simp; positivity)
  · simpa [stencil] using central1_error f g v d ε x hd
      (hfg _ (hs.1.trans (by linarith))) (hfg _ (hs.2.trans (by linarith)))
  · have hp := central1_error f g w d ε (x+d • v) hd (hfg _ hc.1.1) (hfg _ hc.1.2)
    have hm := central1_error f g w d ε (x-d • v) hd (hfg _ hc.2.1) (hfg _ hc.2.2)
    have h := central1_error (fun y => central1 f w d y)
      (fun y => central1 g w d y) v d (ε/d) x hd hp hm
    simpa only [stencil,Fin.reduceFinMk,Fin.isValue,ite_false,central2,
      div_div,← pow_two] using h

/-- The local version of P6651's first Taylor law. Convexity and a genuine
Lipschitz derivative are the complete analytic inputs. -/
theorem taylor1_local (f : V → W) (D : V → V →L[ℝ] W)
    (hD : ∀ x, HasFDerivAt f (D x) x) (S : Set V) (hS : Convex ℝ S)
    (M : ℝ≥0) (hM : LipschitzOnWith M D S) (x y : V) (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y-f x-D x (y-x)‖ ≤ (M : ℝ)*‖y-x‖^2 := by
  let T := S ∩ Metric.closedBall x ‖y-x‖
  have hT : Convex ℝ T := hS.inter (convex_closedBall x ‖y-x‖)
  have hbound : ∀ z ∈ T, ‖D z-D x‖ ≤ (M : ℝ)*‖y-x‖ := by
    intro z hz
    calc
      ‖D z-D x‖ = dist (D z) (D x) := (dist_eq_norm _ _).symm
      _ ≤ (M : ℝ)*dist z x := hM.dist_le_mul z hz.1 x hx
      _ ≤ (M : ℝ)*‖y-x‖ := mul_le_mul_of_nonneg_left hz.2 M.coe_nonneg
  have h := hT.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (x := x) (y := y) (fun z _ => (hD z).hasFDerivWithinAt)
    hbound ⟨hx,by simp⟩ ⟨hy,by simp [Metric.mem_closedBall,dist_eq_norm]⟩
  simpa [pow_two,mul_assoc] using h

def quadraticTaylor (f : V → W) (x : V) (y : V) : W :=
  f x+fderiv ℝ f x (y-x)+(1/2 : ℝ) • fderiv ℝ (fderiv ℝ f) x (y-x) (y-x)

/-- A multivariate cubic remainder earned by applying the first Taylor law
to Df, then the ordinary one-dimensional vector-valued MVT to the residual.
No sampled derivative errors, Taylor remainder, or jet convergence is assumed. -/
theorem taylor2_local (f : V → W) (hf : ContDiff ℝ ∞ f)
    (S : Set V) (hS : Convex ℝ S) (M : ℝ≥0)
    (hM : LipschitzOnWith M (fderiv ℝ (fderiv ℝ f)) S)
    (x y : V) (hx : x ∈ S) (hy : y ∈ S) :
    ‖f y-quadraticTaylor f x y‖ ≤ (M : ℝ)*‖y-x‖^3 := by
  let v := y-x
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  have hD : ∀ z, HasFDerivAt f (D z) z :=
    fun z => (hf.differentiable (by simp) z).hasFDerivAt
  have hH : ∀ z, HasFDerivAt D (H z) z :=
    fun z => ((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  let R : ℝ → W := fun t => f (x+t • v)-f x-t • D x v-
    (t^2/2 : ℝ) • H x v v
  let R' : ℝ → W := fun t => D (x+t • v) v-D x v-t • H x v v
  have hR (t : ℝ) : HasDerivAt R (R' t) t := by
    have hl : HasDerivAt (fun t : ℝ => x+t • v) v t := by
      simpa only [Pi.add_apply,id_eq,zero_add,one_smul] using
        (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
    have hf' := (hD (x+t • v)).comp_hasDerivAt t hl
    have hp : HasDerivAt (fun t : ℝ => t^2/2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1 <;> ring
    convert ((hf'.sub_const (f x)).sub ((hasDerivAt_id t).smul_const (D x v))).sub
      (hp.smul_const (H x v v)) using 1 <;>
      simp only [Function.comp_apply,one_smul,R,R']
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖R' t‖ ≤ (M : ℝ)*‖v‖^3 := by
    intro t ht
    have hzt : x+t • v ∈ S := hS.add_smul_sub_mem hx hy ⟨ht.1,ht.2.le⟩
    have htay := taylor1_local D H hH S hS M hM x (x+t • v) hx hzt
    have hid : R' t = (D (x+t • v)-D x-H x ((x+t • v)-x)) v := by
      simp only [R',ContinuousLinearMap.sub_apply,add_sub_cancel_left,map_smul,
        ContinuousLinearMap.smul_apply]
    rw [hid]
    have hz : ‖(x+t • v)-x‖ ≤ ‖v‖ := by
      simp only [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg v)).trans_eq (one_mul _)
    calc
      ‖(D (x+t • v)-D x-H x ((x+t • v)-x)) v‖ ≤
          ‖D (x+t • v)-D x-H x ((x+t • v)-x)‖*‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((M : ℝ)*‖(x+t • v)-x‖^2)*‖v‖ := mul_le_mul_of_nonneg_right htay (norm_nonneg v)
      _ ≤ ((M : ℝ)*‖v‖^2)*‖v‖ := by gcongr
      _ = (M : ℝ)*‖v‖^3 := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hR t).hasDerivWithinAt) hb
  simpa only [R,v,D,H,zero_smul,one_smul,zero_pow (by decide : 2 ≠ 0),
    zero_div,one_pow,one_div,sub_zero,add_zero,sub_self,add_sub_cancel,
    quadraticTaylor,sub_sub,add_assoc] using h

theorem quadraticTaylor_stencil (f : V → W) (hf : ContDiff ℝ ∞ f)
    (r : Fin 3) (v w : V) (d : ℝ) (hd : d ≠ 0) (x : V) :
    stencil (quadraticTaylor f x) r v w d x = rawJet f r v w x := by
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ f) x v w =
      fderiv ℝ (fderiv ℝ f) x w v :=
    second_derivative_symmetric
      (fun z => (hf.differentiable (by simp) z).hasFDerivAt)
      (((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
  fin_cases r
  · simp [stencil,rawJet,quadraticTaylor]
  · change central1 (quadraticTaylor f x) v d x = (fderiv ℝ f x) v
    simp only [central1,quadraticTaylor,add_sub_cancel_left,sub_sub_cancel_left,map_neg,
      map_smul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_smul]
    match_scalars <;> (try field_simp [hd]) <;> ring
  · change central2 (quadraticTaylor f x) v w d x = ((fderiv ℝ (fderiv ℝ f) x) v) w
    rw [central2_literal]
    simp only [quadraticTaylor]
    have hp : x+d • v+d • w-x = d • v+d • w := by abel
    have hm : x+d • v-d • w-x = d • v-d • w := by abel
    have hmp : x-d • v+d • w-x = -(d • v)+d • w := by abel
    have hmm : x-d • v-d • w-x = -(d • v)-d • w := by abel
    rw [hp,hm,hmp,hmm]
    simp only [map_add,map_sub,map_neg,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply,smul_smul,hs w v]
    match_scalars <;> (try field_simp [hd]) <;> ring

theorem stencil_taylor_error (f : V → W) (hf : ContDiff ℝ ∞ f)
    (S : Set V) (hS : Convex ℝ S) (M : ℝ≥0)
    (hM : LipschitzOnWith M (fderiv ℝ (fderiv ℝ f)) S)
    (r : Fin 3) (v w : V) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (x : V)
    (hball : Metric.closedBall x (2*d) ⊆ S) :
    ‖stencil f r v w d x-rawJet f r v w x‖ ≤ 8*(M : ℝ)*d := by
  have hx : x ∈ S := hball (by simp; positivity)
  have herr : ∀ y : V, ‖y-x‖ ≤ 2*d →
      ‖f y-quadraticTaylor f x y‖ ≤ 8*(M : ℝ)*d^3 := by
    intro y hy
    have h := taylor2_local f hf S hS M hM x y hx
      (hball (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy))
    calc
      _ ≤ (M : ℝ)*‖y-x‖^3 := h
      _ ≤ (M : ℝ)*(2*d)^3 := by gcongr
      _ = 8*(M : ℝ)*d^3 := by ring
  have h := stencil_error f (quadraticTaylor f x) r v w hv hw d
    (8*(M : ℝ)*d^3) x hd (by positivity) herr
  rw [quadraticTaylor_stencil f hf r v w d hd.ne' x] at h
  apply h.trans
  have hM0 := M.coe_nonneg
  fin_cases r <;> simp only [Fin.val_zero,Fin.val_one,Fin.reduceFinMk,pow_zero,pow_one,div_one]
  · have hd2 : d^2 ≤ 1 := pow_le_one₀ hd.le hd1
    have hd3 : d^3 ≤ d := by nlinarith [mul_le_mul_of_nonneg_left hd2 hd.le]
    nlinarith [mul_le_mul_of_nonneg_left hd3 (show 0 ≤ 8*(M : ℝ) by positivity)]
  · apply (div_le_iff₀ hd).2
    have hd2 : d^2 ≤ d := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 8*(M : ℝ)*d by positivity)]
  · apply (div_le_iff₀ (sq_pos_of_pos hd)).2
    nlinarith
end FiniteCalculus

end SixBirdsQGGR.Continuum.P6662
end

noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators Classical NNReal
namespace SixBirdsQGGR.Continuum.P6662
open P6639 Decoder

private abbrev rawMatrixNormedGroup : NormedAddCommGroup Mat :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedGroup
private abbrev rawMatrixNormedSpace : NormedSpace ℝ Mat :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedSpace

def coordinate (i : Fin 4) : E := Pi.single i 1
theorem coordinate_norm (i : Fin 4) : ‖coordinate i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
  intro j
  simp only [coordinate,Pi.single_apply,Real.norm_eq_abs]
  split_ifs <;> norm_num

def perturbation (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : E) : Mat :=
  fun i j => P6614.metric s hbar GN (P6619.chart.symm x) (unindex i) (unindex j)
theorem perturbation_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiff ℝ ∞ (perturbation s hbar GN) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  exact (P6614.actual_metric_smooth s hbar GN _ _).comp P6619.chart.symm.contDiff

theorem actual_affine (s : P6614.SpinTwoSource) (hbar GN e : ℝ) :
    actualField s hbar GN e = fun x => flat+e • perturbation s hbar GN x := by
  funext x
  ext i j
  have hf : P6619.eta (unindex i) (unindex j) = flat i j := by
    fin_cases i <;> fin_cases j <;> rfl
  simp only [actualField,P6619.family,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    hf,perturbation,Matrix.add_apply,Matrix.smul_apply]

def sourceDifference (F : ℝ → E → Mat) (a e : ℝ) (x : E) : Mat :=
  (2*a)⁻¹ • (F (e+a) x-F (e-a) x)

/-- The physical source difference is EXACT, at every point, for every nonzero
source step. There is no O(a) physical source bias. -/
theorem actual_source_difference (s : P6614.SpinTwoSource) (hbar GN a e : ℝ)
    (ha : a ≠ 0) : sourceDifference (actualField s hbar GN) a e = perturbation s hbar GN := by
  funext x
  rw [sourceDifference,actual_affine,actual_affine]
  match_scalars <;> field_simp [ha] <;> ring

theorem stencil_source_commute (F : ℝ → E → Mat) (r : Fin 3) (i j : Fin 4)
    (a e d : ℝ) (x : E) :
    sourceDifference (fun e y => stencil (F e) r (coordinate i) (coordinate j) d y) a e x =
      stencil (sourceDifference F a e) r (coordinate i) (coordinate j) d x := by
  fin_cases r
  · rfl
  · change sourceDifference (fun t y => central1 (F t) (coordinate i) d y) a e x =
      central1 (sourceDifference F a e) (coordinate i) d x
    simp only [sourceDifference,central1]
    module
  · change sourceDifference (fun t y => central2 (F t) (coordinate i) (coordinate j) d y) a e x =
      central2 (sourceDifference F a e) (coordinate i) (coordinate j) d x
    simp only [sourceDifference,central2,central1]
    module

theorem actual_jet_affine (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (r : Fin 3) (i j : Fin 4) (x : E) :
    rawJet (actualField s hbar GN e) r (coordinate i) (coordinate j) x =
      (if r = 0 then flat else 0)+e •
        rawJet (perturbation s hbar GN) r (coordinate i) (coordinate j) x := by
  have hD : fderiv ℝ (actualField s hbar GN e) =
      e • fderiv ℝ (perturbation s hbar GN) := by
    rw [actual_affine]
    funext y
    rw [fderiv_const_add]
    exact congrFun (fderiv_const_smul_field (𝕜:=ℝ) (f:=perturbation s hbar GN) e) y
  have hH : fderiv ℝ (fderiv ℝ (actualField s hbar GN e)) =
      e • fderiv ℝ (fderiv ℝ (perturbation s hbar GN)) := by
    rw [hD]
    exact fderiv_const_smul_field (𝕜:=ℝ) (f:=fderiv ℝ (perturbation s hbar GN)) e
  fin_cases r
  · simpa only [rawJet,Fin.reduceFinMk,Fin.isValue,ite_true] using congrFun (actual_affine s hbar GN e) x
  · norm_num [rawJet,hD,Pi.smul_apply,ContinuousLinearMap.smul_apply]
  · norm_num [rawJet,hH,Pi.smul_apply,ContinuousLinearMap.smul_apply]

/-- Literal first source derivatives of ALL metric jets, through order two. -/
theorem actual_jet_source_derivative (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (r : Fin 3) (i j : Fin 4) (x : E) :
    HasDerivAt (fun e => rawJet (actualField s hbar GN e) r (coordinate i) (coordinate j) x)
      (rawJet (perturbation s hbar GN) r (coordinate i) (coordinate j) x) e := by
  have hfun : (fun t : ℝ => rawJet (actualField s hbar GN t) r (coordinate i) (coordinate j) x) =
      (fun t : ℝ => (if r = 0 then flat else (0 : Mat))+t •
        rawJet (perturbation s hbar GN) r (coordinate i) (coordinate j) x) := by
    funext t
    exact actual_jet_affine s hbar GN t r i j x
  rw [hfun]
  convert (hasDerivAt_const e (if r = 0 then flat else (0 : Mat))).add
    ((hasDerivAt_id e).smul_const
      (rawJet (perturbation s hbar GN) r (coordinate i) (coordinate j) x)) using 1 <;> simp

def nativeJet (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (n : ℕ) (r : Fin 3) (i j : Fin 4) (d : ℝ) (x : E) : Mat :=
  stencil (nativeMetric s hbar GN e n) r (coordinate i) (coordinate j) d x
def nativeSourceJet (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (n : ℕ) (r : Fin 3) (i j : Fin 4) (a d : ℝ) (x : E) : Mat :=
  sourceDifference (fun e y => nativeJet s hbar GN e n r i j d y) a e x

theorem sourceDifference_error (F G : ℝ → E → Mat) (a e ε : ℝ) (x : E)
    (ha : 0 < a) (hp : ‖F (e+a) x-G (e+a) x‖ ≤ ε)
    (hm : ‖F (e-a) x-G (e-a) x‖ ≤ ε) :
    ‖sourceDifference F a e x-sourceDifference G a e x‖ ≤ ε/a := by
  have h := central1_error (V:=ℝ) (W:=Mat)
    (fun t : ℝ => F t x) (fun t : ℝ => G t x) (1 : ℝ) a ε e ha
    (by simpa only [smul_eq_mul,mul_one] using hp)
    (by simpa only [smul_eq_mul,mul_one] using hm)
  convert h using 1 <;> simp only [sourceDifference,central1,smul_eq_mul,mul_one]

theorem source_margin (b e a : ℝ) (ha : 0 ≤ a) (he : |e|+a ≤ b) :
    |e+a| ≤ b ∧ |e-a| ≤ b ∧ |e| ≤ b := by
  have hp := abs_add_le e a
  have hm : |e-a| ≤ |e|+|a| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le e (-a)
  rw [abs_of_nonneg ha] at hp hm
  exact ⟨hp.trans he,hm.trans he,by linarith⟩

/-- Quantitative packing with the exact noisy source amplification. -/
theorem pack_budget (B L C ζ a d : ℝ) (r : Fin 3)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hζ : 0 ≤ ζ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hd : 0 < d) (hCB : B ≤ C) (hCL : L ≤ C) :
    B*ζ/d^r.val+L*d ≤ C*(ζ/(a*d^r.val)+d) := by
  have hp : 0 < d^r.val := pow_pos hd _
  have ht : 0 ≤ ζ/(a*d^r.val) := div_nonneg hζ (mul_nonneg ha.le hp.le)
  have hn : B*ζ/d^r.val ≤ B*(ζ/(a*d^r.val)) := by
    have hden : a*d^r.val ≤ d^r.val := by nlinarith
    have hdiv := div_le_div_of_nonneg_left hζ (mul_pos ha hp) hden
    have h := mul_le_mul_of_nonneg_left hdiv hB
    simpa only [mul_div_assoc] using h
  nlinarith [mul_le_mul_of_nonneg_right hCB ht,
    mul_le_mul_of_nonneg_right hCL hd.le]

theorem pack_source_budget (B L C ζ a d : ℝ) (r : Fin 3)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hζ : 0 ≤ ζ) (ha : 0 < a)
    (hd : 0 < d) (hCB : B ≤ C) (hCL : L ≤ C) :
    (B*ζ/a)/d^r.val+L*d ≤ C*(ζ/(a*d^r.val)+d) := by
  have hp : 0 < d^r.val := pow_pos hd _
  have hid : (B*ζ/a)/d^r.val = B*(ζ/(a*d^r.val)) := by field_simp <;> ring
  rw [hid]
  have ht : 0 ≤ ζ/(a*d^r.val) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hCB ht,
    mul_le_mul_of_nonneg_right hCL hd.le]

/-- Main quantitative endpoint, before choosing a diagonal. One finite native
stage n and the SAME total decoder supply every coordinate case. The source
margin is the original interior admission; no interval endpoint is claimed. -/
theorem actual_native_metric_source_jet_error (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (e a d : ℝ), 0 < a → a ≤ 1 → |e|+a ≤ sourceInterval s hbar GN →
        0 < d → d ≤ 1 → ∀ x ∈ K, ∀ r : Fin 3, ∀ i j : Fin 4,
      ‖nativeJet s hbar GN e n r i j d x-
        rawJet (actualField s hbar GN e) r (coordinate i) (coordinate j) x‖ ≤
          C*(scale n/(a*d^r.val)+d) ∧
      ‖nativeSourceJet s hbar GN e n r i j a d x-
        rawJet (perturbation s hbar GN) r (coordinate i) (coordinate j) x‖ ≤
          C*(scale n/(a*d^r.val)+d) := by
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.exists_pos_norm_le
  let S : Set E := Metric.closedBall 0 (R+2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hSc : Convex ℝ S := convex_closedBall _ _
  let H := perturbation s hbar GN
  have hH : ContDiff ℝ ∞ H := perturbation_smooth s hbar GN
  have hHH : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ H)) :=
    (hH.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
  obtain ⟨M,hM⟩ := hHH.contDiffOn.exists_lipschitzOnWith (by simp) hSc hS
  obtain ⟨B,hB,hC0⟩ := actual_uniform_metric_error s hbar GN S hS
  let E₀ := sourceInterval s hbar GN
  have hE : 0 < E₀ := sourceInterval_positive s hbar GN
  let C : ℝ := B+8*(M : ℝ)*(E₀+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCB : B ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  have hCM : 8*(M : ℝ) ≤ C := by
    dsimp [C]
    nlinarith [M.coe_nonneg,mul_nonneg M.coe_nonneg hE.le]
  have hCEM : 8*E₀*(M : ℝ) ≤ C := by dsimp [C]; nlinarith [M.coe_nonneg]
  refine ⟨C,hC,?_⟩
  filter_upwards [hC0] with n hn
  intro e a d ha ha1 hea hd hd1 x hx r i j
  have hes := source_margin E₀ e a ha.le hea
  have hball : Metric.closedBall x (2*d) ⊆ S := by
    intro y hy
    have hnorm : ‖y‖ ≤ ‖y-x‖+‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y-x) x
    simp only [Metric.mem_closedBall,dist_eq_norm] at hy
    simpa only [S,Metric.mem_closedBall,dist_zero_right] using
      (show ‖y‖ ≤ R+2 by linarith [hKR x hx])
  have hP : ‖stencil H r (coordinate i) (coordinate j) d x-
      rawJet H r (coordinate i) (coordinate j) x‖ ≤ 8*(M : ℝ)*d :=
    stencil_taylor_error H hH S hSc M hM r (coordinate i) (coordinate j)
      (coordinate_norm i) (coordinate_norm j) d hd hd1 x hball
  have hmetricNoise : ‖nativeJet s hbar GN e n r i j d x-
      stencil (actualField s hbar GN e) r (coordinate i) (coordinate j) d x‖ ≤
      B*scale n/d^r.val := by
    apply stencil_error _ _ _ _ _ (coordinate_norm i) (coordinate_norm j) d
      (B*scale n) x hd (mul_nonneg hB (scale_pos n).le)
    intro y hy
    exact hn e hes.2.2 y (hball (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy))
  have hmetricBias : ‖stencil (actualField s hbar GN e) r (coordinate i) (coordinate j) d x-
      rawJet (actualField s hbar GN e) r (coordinate i) (coordinate j) x‖ ≤
      (8*E₀*(M : ℝ))*d := by
    rw [actual_jet_affine,actual_affine,stencil_linear]
    have hflat : stencil (fun _ : E => flat) r (coordinate i) (coordinate j) d x =
        if r = 0 then flat else 0 := by fin_cases r <;> simp [stencil,central2,central1]
    rw [hflat]
    have hid : (if r = 0 then flat else (0 : Mat))+e • stencil H r (coordinate i) (coordinate j) d x-
        ((if r = 0 then flat else (0 : Mat))+e • rawJet H r (coordinate i) (coordinate j) x) =
        e • (stencil H r (coordinate i) (coordinate j) d x-rawJet H r (coordinate i) (coordinate j) x) := by module
    rw [hid,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |e| *(8*(M : ℝ)*d) := mul_le_mul_of_nonneg_left hP (abs_nonneg e)
      _ ≤ E₀*(8*(M : ℝ)*d) := mul_le_mul_of_nonneg_right hes.2.2 (by positivity)
      _ = (8*E₀*(M : ℝ))*d := by ring
  have hsourceC0 : ∀ y ∈ S,
      ‖sourceDifference (fun e => nativeMetric s hbar GN e n) a e y-H y‖ ≤ B*scale n/a := by
    intro y hy
    dsimp only [H]
    rw [← actual_source_difference s hbar GN a e ha.ne']
    exact sourceDifference_error _ _ a e (B*scale n) y ha
      (hn (e+a) hes.1 y hy) (hn (e-a) hes.2.1 y hy)
  have hsourceNoise : ‖nativeSourceJet s hbar GN e n r i j a d x-
      stencil H r (coordinate i) (coordinate j) d x‖ ≤ (B*scale n/a)/d^r.val := by
    dsimp only [nativeSourceJet,nativeJet]
    rw [stencil_source_commute (fun t => nativeMetric s hbar GN t n) r i j a e d x]
    apply stencil_error _ _ _ _ _ (coordinate_norm i) (coordinate_norm j) d
      (B*scale n/a) x hd (div_nonneg (mul_nonneg hB (scale_pos n).le) ha.le)
    intro y hy
    exact hsourceC0 y (hball (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy))
  constructor
  · calc
      _ ≤ ‖nativeJet s hbar GN e n r i j d x-
          stencil (actualField s hbar GN e) r (coordinate i) (coordinate j) d x‖+
          ‖stencil (actualField s hbar GN e) r (coordinate i) (coordinate j) d x-
            rawJet (actualField s hbar GN e) r (coordinate i) (coordinate j) x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B*scale n/d^r.val+(8*E₀*(M : ℝ))*d := add_le_add hmetricNoise hmetricBias
      _ ≤ C*(scale n/(a*d^r.val)+d) := pack_budget B (8*E₀*(M : ℝ)) C
        (scale n) a d r hB (by positivity) (scale_pos n).le ha ha1 hd hCB hCEM
  · calc
      _ ≤ ‖nativeSourceJet s hbar GN e n r i j a d x-
          stencil H r (coordinate i) (coordinate j) d x‖+
          ‖stencil H r (coordinate i) (coordinate j) d x-
            rawJet H r (coordinate i) (coordinate j) x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (B*scale n/a)/d^r.val+8*(M : ℝ)*d := add_le_add hsourceNoise hP
      _ ≤ C*(scale n/(a*d^r.val)+d) := pack_source_budget B (8*(M : ℝ)) C
        (scale n) a d r hB (by positivity) (scale_pos n).le ha hd hCB hCM

/-- Polynomial representation of the prescribed eighth-root diagonal. Every
stage is the original P6639 stage; no estimator, sampler, mesh or decoder changes. -/
def diagonalStage (k : ℕ) : ℕ := (k+1)^8-1
def diagonalStep (k : ℕ) : ℝ := scale k

theorem diagonal_stage_cofinal : Tendsto diagonalStage atTop atTop := by
  apply tendsto_atTop_mono (fun k => ?_) tendsto_id
  have h := Nat.le_self_pow (by decide : (8 : ℕ) ≠ 0) (k+1)
  dsimp [diagonalStage]
  omega

theorem diagonal_scale (k : ℕ) : scale (diagonalStage k) = (diagonalStep k)^8 := by
  have hp : 1 ≤ (k+1)^8 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos k) 8)
  have hn : diagonalStage k+1 = (k+1)^8 := Nat.sub_add_cancel hp
  have hc : (diagonalStage k : ℝ)+1 = ((k : ℝ)+1)^8 := by exact_mod_cast hn
  unfold scale diagonalStep
  rw [hc]
  simp only [scale,one_div,inv_pow]

theorem diagonal_budget (k : ℕ) (r : Fin 3) :
    scale (diagonalStage k)/(diagonalStep k*(diagonalStep k)^r.val)+diagonalStep k ≤
      (diagonalStep k)^5+diagonalStep k := by
  rw [diagonal_scale]
  have hd := scale_pos k
  have hd1 := scale_le_one k
  dsimp [diagonalStep]
  have hle : (scale k)^2 ≤ 1 := pow_le_one₀ hd.le hd1
  have h1 : (scale k)^6 ≤ (scale k)^5 := by
    nlinarith [mul_le_mul_of_nonneg_left hd1 (pow_nonneg hd.le 5)]
  have h2 : (scale k)^7 ≤ (scale k)^5 := by
    nlinarith [mul_le_mul_of_nonneg_left hle (pow_nonneg hd.le 5)]
  fin_cases r <;> norm_num only [Fin.reduceFinMk,pow_zero,pow_one,mul_one]
  · have heq : (scale k)^8/scale k = (scale k)^7 := by field_simp [hd.ne'] <;> ring
    rw [heq]
    linarith
  · have heq : (scale k)^8/(scale k*scale k) = (scale k)^6 := by field_simp [hd.ne'] <;> ring
    rw [heq]
    linarith
  · have heq : (scale k)^8/(scale k*(scale k)^2) = (scale k)^5 := by field_simp [hd.ne'] <;> ring
    rw [heq]

/-- ONE simultaneous uniform native return, including every time/mixed
coordinate and every original completed point x on K, including K meeting D.
The source family J retains its required common compact-interior margin μ.
Its compactness is not needed once that uniform margin is explicitly given. -/
theorem actual_simultaneous_native_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E) (hK : IsCompact K) (J : Set ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hJ : ∀ e ∈ J, |e|+μ ≤ sourceInterval s hbar GN) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∀ e ∈ J, ∀ x ∈ K, ∀ r : Fin 3, ∀ i j : Fin 4,
      ‖nativeJet s hbar GN e (diagonalStage k) r i j (diagonalStep k) x-
        rawJet (actualField s hbar GN e) r (coordinate i) (coordinate j) x‖ < ε ∧
      ‖nativeSourceJet s hbar GN e (diagonalStage k) r i j (diagonalStep k) (diagonalStep k) x-
        rawJet (perturbation s hbar GN) r (coordinate i) (coordinate j) x‖ < ε := by
  obtain ⟨C,hC,hquant⟩ := actual_native_metric_source_jet_error s hbar GN K hK
  have hstep : Tendsto diagonalStep atTop (𝓝 0) := scale_zero
  have hbudget : Tendsto (fun k => C*((diagonalStep k)^5+diagonalStep k)) atTop (𝓝 0) := by
    simpa using ((hstep.pow 5).add hstep).const_mul C
  intro ε hε
  have hmargin : ∀ᶠ k : ℕ in atTop, diagonalStep k ≤ μ :=
    (hstep.eventually (Iio_mem_nhds hμ)).mono (fun k h => h.le)
  filter_upwards [diagonal_stage_cofinal.eventually hquant,hmargin,
    hbudget.eventually (Iio_mem_nhds hε)] with k hk hm hb
  intro e he x hx r i j
  have h := hk e (diagonalStep k) (diagonalStep k) (scale_pos k) (scale_le_one k)
    (by linarith [hJ e he]) (scale_pos k) (scale_le_one k) x hx r i j
  have hbd := mul_le_mul_of_nonneg_left (diagonal_budget k r) hC
  exact ⟨h.1.trans_lt (hbd.trans_lt hb),h.2.trans_lt (hbd.trans_lt hb)⟩

end SixBirdsQGGR.Continuum.P6662
end

