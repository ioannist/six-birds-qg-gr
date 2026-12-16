import Mathlib
import Lean.Util.CollectAxioms


/-! Root P3981 candidate repaired from P3972; not yet successfully compiled. Actual four-coordinate EF volume-form
integrals for disjoint cells, rather than the false identification of a point
atom with smooth geometric volume. See CONSTRUCTION.md for the global measure
adapter and target-profile obligations this does not discharge. -/
noncomputable section
open Set MeasureTheory
namespace SixBirdsQGGR.Continuum.C2EFVolumeCells

abbrev Coord := Fin 4 → ℝ
def metric (m : ℝ → ℝ) (x : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-(1-2*m (x 0)/x 1),1,0,0],![1,0,0,0],
    ![0,0,(x 1)^2,0],![0,0,0,(x 1)^2*(Real.sin (x 2))^2]]

theorem actual_metric_determinant (m : ℝ → ℝ) (x : Coord) :
    Matrix.det (metric m x)=-(x 1)^4*(Real.sin (x 2))^2 := by
  simp [metric,Matrix.det_succ_row_zero,Fin.sum_univ_succ,
    Matrix.submatrix_apply,Fin.succAbove]
  <;> ring

def lower (w : ℝ) : ℝ := (8-3*w/2)^(1/3:ℝ)
def upper (w : ℝ) : ℝ := (8+3*w/2)^(1/3:ℝ)

theorem lower_positive {w : ℝ} (hw : 0<w ∧ w<2) : 0<lower w := by
  exact Real.rpow_pos_of_pos (by linarith [hw.2]) _
theorem upper_positive {w : ℝ} (hw : 0<w ∧ w<2) : 0<upper w := by
  exact Real.rpow_pos_of_pos (by linarith [hw.1]) _

theorem lower_cube {w : ℝ} (hw : 0<w ∧ w<2) : (lower w)^3=8-3*w/2 := by
  simpa [lower,one_div] using
    (Real.rpow_inv_natCast_pow (show 0≤8-3*w/2 by linarith [hw.2]) (show (3:ℕ)≠0 by decide))
theorem upper_cube {w : ℝ} (hw : 0<w ∧ w<2) : (upper w)^3=8+3*w/2 := by
  simpa [upper,one_div] using
    (Real.rpow_inv_natCast_pow (show 0≤8+3*w/2 by linarith [hw.1]) (show (3:ℕ)≠0 by decide))

theorem cos_two_pi_div_three : Real.cos (2*Real.pi/3)=-(1/2:ℝ) := by
  rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
    Real.cos_pi_sub,Real.cos_pi_div_three]

theorem sphere_band_integral :
    (∫ θ in (Real.pi/3)..(2*Real.pi/3),Real.sin θ)=1 := by
  rw [integral_sin,
    show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
    Real.cos_pi_sub,Real.cos_pi_div_three]
  norm_num

/-- The EF coordinate volume density on the positive-sine chart. Its metric
origin is det(g)=-r^4 sin(theta)^2, not the inserted source weight. -/
def volumeDensity (x : Coord) : ℝ := (x 1)^2*Real.sin (x 2)

theorem actual_metric_density (m : ℝ → ℝ) (x : Coord) (hs : 0≤Real.sin (x 2)) :
    Real.sqrt |Matrix.det (metric m x)|=volumeDensity x := by
  have hp : 0≤volumeDensity x := mul_nonneg (sq_nonneg _) hs
  have he : |Matrix.det (metric m x)|=(volumeDensity x)^2 := by
    rw [actual_metric_determinant]
    rw [abs_mul,abs_neg,abs_of_nonneg (show 0≤(x 1)^4 by positivity),
      abs_of_nonneg (sq_nonneg _)]
    dsimp only [volumeDensity]
    ring
  rw [he,Real.sqrt_sq hp]

def cell (w a : ℝ) : Set Coord := {x |
  x 0∈Ioo (0:ℝ) 1 ∧ x 1∈Ioo (lower w) (upper w) ∧
    x 2∈Ioo (Real.pi/3) (2*Real.pi/3) ∧ x 3∈Ioo a (a+1)}

/-- Literal nested coordinate integral of the geometric volume form on cell.
The integrand is r² sin(theta); weights enter only through cell boundaries. -/
def cellIntegral (w a : ℝ) : ℝ :=
  ∫ _v in (0:ℝ)..1, ∫ r in (lower w)..(upper w),
    ∫ θ in (Real.pi/3)..(2*Real.pi/3), ∫ _φ in a..(a+1), r^2*Real.sin θ

theorem actual_cellIntegral {w : ℝ} (hw : 0<w ∧ w<2) (a : ℝ) : cellIntegral w a=w := by
  have h : cellIntegral w a=((upper w)^3-(lower w)^3)/3 := by
    simp [cellIntegral,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const,sphere_band_integral,cos_two_pi_div_three]
    <;> norm_num <;> ring
  rw [h,upper_cube hw,lower_cube hw]
  ring

/-- Positive mass cells of angular widths one; these can be assigned to the
two native sites with a=-1 and a=0. Their open interiors are disjoint. -/
theorem cells_disjoint (w₀ w₁ : ℝ) : Disjoint (cell w₀ (-1)) (cell w₁ 0) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h0 : x 3<0 := by simpa using hx.2.2.2.2
  have h1 : 0<x 3 := hy.2.2.2.1
  linarith

theorem two_native_mass_cells {p q : ℝ} (hp : 0<p ∧ p<1) (hq : 0<q ∧ q<1) :
    cellIntegral p (-1)=p ∧ cellIntegral (2*q) 0=2*q ∧
      cellIntegral p (-1)+cellIntegral (2*q) 0=p+2*q := by
  have h0 := actual_cellIntegral (w:=p) ⟨hp.1,by linarith [hp.2]⟩ (-1)
  have h1 := actual_cellIntegral (w:=2*q) ⟨by linarith [hq.1],by linarith [hq.2]⟩ 0
  exact ⟨h0,h1,by rw [h0,h1]⟩

/-- The same bounded continuous angular hats as ThreeProbeObstruction.lean. -/
def scalarHat (c x : ℝ) : ℝ := max 0 (1-4*|x-c|)

theorem affine_integral (a b l u : ℝ) :
    (∫ x in l..u,a+b*x)=a*(u-l)+b*(u^2-l^2)/2 := by
  have ha : IntervalIntegrable (fun _x : ℝ => a) volume l u :=
    continuous_const.intervalIntegrable l u
  have hb : IntervalIntegrable (fun x : ℝ => b*x) volume l u :=
    (show Continuous (fun x : ℝ => b*x) by fun_prop).intervalIntegrable l u
  rw [intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    integral_id]
  simp only [smul_eq_mul]
  ring

/-- Exact analytic integral; the rational 1/4 is the proved value of the
continuous triangular test, rather than a substitute for a volume measure. -/
theorem scalarHat_integral {c : ℝ} (hc : c∈Icc (-1:ℝ) 1) :
    (∫ x in (-2:ℝ)..2,scalarHat c x)=1/4 := by
  have hcont : Continuous (scalarHat c) := by unfold scalarHat; fun_prop
  have hL : (∫ x in (-2:ℝ)..(c-1/4),scalarHat c x)=0 := by
    calc
      _ = ∫ _x in (-2:ℝ)..(c-1/4),(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x∈Icc (-2:ℝ) (c-1/4) := by
          simpa only [uIcc_of_le (by linarith [hc.1] : (-2:ℝ)≤c-1/4)] using hx
        unfold scalarHat
        rw [abs_of_nonpos (by linarith [hx'.2]),max_eq_left (by linarith [hx'.2])]
      _ = 0 := by simp
  have hR : (∫ x in (c+1/4)..(2:ℝ),scalarHat c x)=0 := by
    calc
      _ = ∫ _x in (c+1/4)..(2:ℝ),(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x∈Icc (c+1/4) (2:ℝ) := by
          simpa only [uIcc_of_le (by linarith [hc.2] : c+1/4≤(2:ℝ))] using hx
        unfold scalarHat
        rw [abs_of_nonneg (by linarith [hx'.1]),max_eq_left (by linarith [hx'.1])]
      _ = 0 := by simp
  have hML : (∫ x in (c-1/4)..c,scalarHat c x)=1/8 := by
    calc
      _ = ∫ x in (c-1/4)..c,(1-4*c)+4*x := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x∈Icc (c-1/4) c := by
          simpa only [uIcc_of_le (by linarith : c-1/4≤c)] using hx
        unfold scalarHat
        rw [abs_of_nonpos (by linarith [hx'.2]),max_eq_right (by linarith [hx'.1])]
        ring
      _ = 1/8 := by rw [affine_integral]; ring
  have hMR : (∫ x in c..(c+1/4),scalarHat c x)=1/8 := by
    calc
      _ = ∫ x in c..(c+1/4),(1+4*c)+(-4)*x := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hx' : x∈Icc c (c+1/4) := by
          simpa only [uIcc_of_le (by linarith : c≤c+1/4)] using hx
        unfold scalarHat
        rw [abs_of_nonneg (by linarith [hx'.1]),max_eq_right (by linarith [hx'.2])]
        ring
      _ = 1/8 := by rw [affine_integral]; ring
  have hs0 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hcont.intervalIntegrable (-2) (c-1/4)) (hcont.intervalIntegrable (c-1/4) c)
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hcont.intervalIntegrable (-2) c) (hcont.intervalIntegrable c (c+1/4))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hcont.intervalIntegrable (-2) (c+1/4)) (hcont.intervalIntegrable (c+1/4) 2)
  linarith

/-- Unnormalized EF volume-form moment on the fixed four-dimensional box.
Its boundary and density are independent of the two-event embedding/weights. -/
def probeIntegral (i : Fin 3) : ℝ :=
  ∫ _v in (0:ℝ)..1, ∫ r in (1:ℝ)..2,
    ∫ θ in (Real.pi/3)..(2*Real.pi/3),
      ∫ φ in (-2:ℝ)..2,r^2*Real.sin θ*scalarHat ((i.val:ℝ)-1) φ

theorem actual_probeIntegral (i : Fin 3) : probeIntegral i=7/12 := by
  have hi : (i.val:ℝ)-1∈Icc (-1:ℝ) 1 := by fin_cases i <;> norm_num
  simp [probeIntegral,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,scalarHat_integral hi,sphere_band_integral,cos_two_pi_div_three]
  <;> norm_num

/-- Total volume of the same fixed box, keeping normalization explicit. -/
def boxIntegral : ℝ :=
  ∫ _v in (0:ℝ)..1, ∫ r in (1:ℝ)..2,
    ∫ θ in (Real.pi/3)..(2*Real.pi/3), ∫ _φ in (-2:ℝ)..2,r^2*Real.sin θ

theorem actual_boxIntegral : boxIntegral=28/3 := by
  simp [boxIntegral,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,sphere_band_integral,cos_two_pi_div_three]
    <;> norm_num <;> ring
  <;> norm_num

theorem normalized_probeIntegral (i : Fin 3) : probeIntegral i/boxIntegral=1/16 := by
  rw [actual_probeIntegral,actual_boxIntegral]
  norm_num

end SixBirdsQGGR.Continuum.C2EFVolumeCells


/-! P3972 construction SOURCE ONLY, uncompiled. Uniform obstruction for exactly
two point atoms. No conclusion for refined/growing event families or C2 itself.
The source weights need not even be nonnegative for the combinatorial theorem.
-/
noncomputable section
open Set Filter
open MeasureTheory
open scoped ENNReal
open scoped Topology
namespace SixBirdsQGGR.Continuum.C2ThreeProbes

def TwoMoment {X : Type*} (e : Fin 2 → X) (w : Fin 2 → ℝ) (f : X → ℝ) : ℝ :=
  w 0*f (e 0)+w 1*f (e 1)

def DisjointProbes {X : Type*} (F : Fin 3 → X → ℝ) : Prop :=
  ∀ i j : Fin 3, i≠j → ∀ x, F i x=0 ∨ F j x=0

def pointMeasure {X : Type*} [MeasurableSpace X] (e : Fin 2 → X) (w : Fin 2 → ℝ) : Measure X :=
  ENNReal.ofReal (w 0) • Measure.dirac (e 0)+ENNReal.ofReal (w 1) • Measure.dirac (e 1)

theorem pointMeasure_integral {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : Fin 2 → X) (w : Fin 2 → ℝ) (hw : ∀ i,0≤w i) (f : X → ℝ) :
    (∫ x,f x ∂pointMeasure e w)=TwoMoment e w f := by
  have h0 : Integrable f (ENNReal.ofReal (w 0) • Measure.dirac (e 0)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable f (ENNReal.ofReal (w 1) • Measure.dirac (e 1)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [pointMeasure,integral_add_measure h0 h1]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw 0),
    ENNReal.toReal_ofReal (hw 1),smul_eq_mul,TwoMoment]

/-- A genuine three-disjoint-probe covering obstruction. Quantifies over every
embedding, not merely the chosen angular EF embedding. -/
theorem missed_probe {X : Type*} (F : Fin 3 → X → ℝ) (hF : DisjointProbes F)
    (e : Fin 2 → X) : ∃ i : Fin 3, F i (e 0)=0 ∧ F i (e 1)=0 := by
  classical
  by_contra hn
  have hsome (i : Fin 3) : F i (e 0)≠0 ∨ F i (e 1)≠0 := by
    by_contra hi
    push_neg at hi
    exact hn ⟨i,hi⟩
  rcases hsome 0 with h00 | h01
  · have h10 : F 1 (e 0)=0 := (hF 0 1 (by decide) (e 0)).resolve_left h00
    have h20 : F 2 (e 0)=0 := (hF 0 2 (by decide) (e 0)).resolve_left h00
    have h11 : F 1 (e 1)≠0 := (hsome 1).resolve_left (not_not.mpr h10)
    have h21 : F 2 (e 1)≠0 := (hsome 2).resolve_left (not_not.mpr h20)
    exact (hF 1 2 (by decide) (e 1)).elim h11 h21
  · have h11 : F 1 (e 1)=0 := (hF 0 1 (by decide) (e 1)).resolve_left h01
    have h21 : F 2 (e 1)=0 := (hF 0 2 (by decide) (e 1)).resolve_left h01
    have h10 : F 1 (e 0)≠0 := (hsome 1).resolve_right (not_not.mpr h11)
    have h20 : F 2 (e 0)≠0 := (hsome 2).resolve_right (not_not.mpr h21)
    exact (hF 1 2 (by decide) (e 0)).elim h10 h20

theorem zero_source_moment {X : Type*} (F : Fin 3 → X → ℝ) (hF : DisjointProbes F)
    (e : Fin 2 → X) (w : Fin 2 → ℝ) : ∃ i : Fin 3, TwoMoment e w (F i)=0 := by
  obtain ⟨i,hi0,hi1⟩ := missed_probe F hF e
  exact ⟨i,by simp [TwoMoment,hi0,hi1]⟩

def maxError {X : Type*} (F : Fin 3 → X → ℝ) (e : Fin 2 → X)
    (w : Fin 2 → ℝ) (target : Fin 3 → ℝ) : ℝ :=
  max |TwoMoment e w (F 0)-target 0|
    (max |TwoMoment e w (F 1)-target 1| |TwoMoment e w (F 2)-target 2|)

theorem coordinate_error_le_max {X : Type*} (F : Fin 3 → X → ℝ)
    (e : Fin 2 → X) (w : Fin 2 → ℝ) (target : Fin 3 → ℝ) (i : Fin 3) :
    |TwoMoment e w (F i)-target i| ≤ maxError F e w target := by
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-- Uniform over all two-event embeddings and all source weights. -/
theorem uniform_error_lower {X : Type*} (F : Fin 3 → X → ℝ) (hF : DisjointProbes F)
    (target : Fin 3 → ℝ) (ε : ℝ) (hε : 0<ε) (ht : ∀ i, ε≤target i)
    (e : Fin 2 → X) (w : Fin 2 → ℝ) : ε≤ maxError F e w target := by
  obtain ⟨i,hi⟩ := zero_source_moment F hF e w
  have he := coordinate_error_le_max F e w target i
  rw [hi,zero_sub,abs_neg,abs_of_nonneg (le_trans hε.le (ht i))] at he
  exact (ht i).trans he

/-- Exact measure version: target moments are actual Bochner integrals; neither
the source moment formula nor target moment values are encoded as fields. -/
theorem uniform_measure_readout_error {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (F : Fin 3 → X → ℝ) (hF : DisjointProbes F)
    (ν : Measure X) (ε : ℝ) (hε : 0<ε) (ht : ∀ i,ε≤∫ x,F i x ∂ν)
    (e : Fin 2 → X) (w : Fin 2 → ℝ) (hw : ∀ i,0≤w i) :
    ε≤ max |(∫ x,F 0 x ∂pointMeasure e w)-(∫ x,F 0 x ∂ν)|
      (max |(∫ x,F 1 x ∂pointMeasure e w)-(∫ x,F 1 x ∂ν)|
        |(∫ x,F 2 x ∂pointMeasure e w)-(∫ x,F 2 x ∂ν)|) := by
  simpa only [pointMeasure_integral e w hw,maxError] using
    uniform_error_lower F hF (fun i => ∫ x,F i x ∂ν) ε hε ht e w

theorem no_error_convergence {X : Type*} (F : Fin 3 → X → ℝ) (hF : DisjointProbes F)
    (target : Fin 3 → ℝ) (ε : ℝ) (hε : 0<ε) (ht : ∀ i, ε≤target i)
    (e : ℕ → Fin 2 → X) (w : ℕ → Fin 2 → ℝ) :
    ¬Tendsto (fun n => maxError F (e n) (w n) target) atTop (𝓝 0) := by
  intro h
  have hs : ∀ᶠ n in atTop, maxError F (e n) (w n) target<ε :=
    h.eventually (Iio_mem_nhds hε)
  obtain ⟨n,hn⟩ := hs.exists
  exact (not_lt_of_ge (uniform_error_lower F hF target ε hε ht (e n) (w n))) hn

/-- Any convergence topology that continuously consumes these three moment
readouts inherits this scoped obstruction. -/
theorem no_three_moment_convergence {X : Type*} (F : Fin 3 → X → ℝ)
    (hF : DisjointProbes F) (target : Fin 3 → ℝ) (ε : ℝ)
    (hε : 0<ε) (ht : ∀ i, ε≤target i)
    (e : ℕ → Fin 2 → X) (w : ℕ → Fin 2 → ℝ) :
    ¬(∀ i : Fin 3, Tendsto (fun n => TwoMoment (e n) (w n) (F i)) atTop (𝓝 (target i))) := by
  intro h
  have ha (i : Fin 3) :
      Tendsto (fun n => |TwoMoment (e n) (w n) (F i)-target i|) atTop (𝓝 0) := by
    simpa using ((h i).sub (show Tendsto (fun _ : ℕ => target i) atTop (𝓝 (target i)) from tendsto_const_nhds)).abs
  have hm : Tendsto (fun n => maxError F (e n) (w n) target) atTop (𝓝 0) := by
    simpa [maxError] using (ha 0).max ((ha 1).max (ha 2))
  exact no_error_convergence F hF target ε hε ht e w hm

abbrev EFCoord := Fin 4 → ℝ
def center (i : Fin 3) : ℝ := (i.val:ℝ)-1
def angularHat (i : Fin 3) (x : EFCoord) : ℝ := max 0 (1-4*|x 3-center i|)

theorem angularHat_nonnegative (i : Fin 3) (x : EFCoord) : 0≤angularHat i x := le_max_left _ _
theorem angularHat_bounded (i : Fin 3) (x : EFCoord) : angularHat i x≤1 := by
  apply max_le (by norm_num)
  linarith [abs_nonneg (x 3-center i)]
theorem angularHat_continuous (i : Fin 3) : Continuous (angularHat i) := by
  unfold angularHat
  fun_prop
theorem angularHat_support (i : Fin 3) (x : EFCoord) (h : angularHat i x≠0) :
    |x 3-center i|<1/4 := by
  by_contra hn
  have hc : 1-4*|x 3-center i|≤0 := by linarith [le_of_not_gt hn]
  exact h (max_eq_left hc)

theorem centers_separated (i j : Fin 3) (hij : i≠j) : 1≤|center i-center j| := by
  fin_cases i <;> fin_cases j <;> norm_num [center] at *

theorem angularHat_disjoint : DisjointProbes angularHat := by
  intro i j hij x
  by_cases hi : angularHat i x=0
  · exact Or.inl hi
  · right
    by_contra hj
    have hi' := angularHat_support i x hi
    have hj' := angularHat_support j x hj
    have hs := centers_separated i j hij
    have ht : |center i-center j|≤|x 3-center i|+|x 3-center j| := by
      simpa only [abs_sub_comm (center i) (x 3)] using abs_sub_le (center i) (x 3) (center j)
    linarith

/-- Explicit fixed source-independent continuous tests for every EF embedding.
The geometric-volume calculation supplying each target moment 7/12 is given
in CONSTRUCTION.md; its four-dimensional measure/integral adapter remains a
separate uncompiled source task, rather than being assumed as a field here. -/
theorem EF_uniform_two_event_gap (e : Fin 2 → EFCoord) (w : Fin 2 → ℝ) :
    (7/12:ℝ)≤ maxError angularHat e w (fun _ => 7/12) :=
  uniform_error_lower angularHat angularHat_disjoint (fun _ => 7/12) (7/12)
    (by norm_num) (fun _ => le_rfl) e w

end SixBirdsQGGR.Continuum.C2ThreeProbes

/- P3972 SOURCE ONLY; Root supplies these local source-module aliases. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace SixBirdsQGGR.Continuum.C2BorelVolume
open C2EFVolumeCells

/-- Four genuine coordinate variables, in product-measure order v,r,theta,phi.
pack is a coordinate regrouping, never a lower-dimensional trajectory. -/
abbrev Four := ℝ × (ℝ × (ℝ × ℝ))
def pack (y : Four) : Coord := ![y.1,y.2.1,y.2.2.1,y.2.2.2]
def unpack (x : Coord) : Four := (x 0,(x 1,(x 2,x 3)))

theorem unpack_pack (y : Four) : unpack (pack y)=y := by
  rcases y with ⟨v,r,θ,φ⟩
  rfl
theorem pack_unpack (x : Coord) : pack (unpack x)=x := by
  ext a
  fin_cases a <;> rfl
theorem pack_continuous : Continuous pack := by
  apply continuous_pi
  intro a
  fin_cases a <;> dsimp [pack] <;> fun_prop
theorem pack_measurable : Measurable pack := pack_continuous.measurable

def μv : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
def μr : Measure ℝ := volume.restrict (Ioc (1:ℝ) 2)
def μθ : Measure ℝ := volume.restrict (Ioc (Real.pi/3) (2*Real.pi/3))
def μφ : Measure ℝ := volume.restrict (Ioc (-2:ℝ) 2)

instance vFinite : IsFiniteMeasure μv := by dsimp [μv]; infer_instance
instance rFinite : IsFiniteMeasure μr := by dsimp [μr]; infer_instance
instance θFinite : IsFiniteMeasure μθ := by dsimp [μθ]; infer_instance
instance φFinite : IsFiniteMeasure μφ := by dsimp [μφ]; infer_instance

def raw : Measure Four := μv.prod (μr.prod (μθ.prod μφ))
instance rawFinite : IsFiniteMeasure raw := by dsimp [raw]; infer_instance

/-- Actual restriction to the four-coordinate Borel box. Choosing Ioc fixes
the boundary convention; the next theorem gives the original open box too. -/
def productBox : Set Four :=
  Ioc (0:ℝ) 1 ×ˢ (Ioc (1:ℝ) 2 ×ˢ
    (Ioc (Real.pi/3) (2*Real.pi/3) ×ˢ Ioc (-2:ℝ) 2))
def ambientLebesgue : Measure Four :=
  (volume : Measure ℝ).prod (volume.prod (volume.prod volume))

theorem raw_is_box_restriction : raw=ambientLebesgue.restrict productBox := by
  simp only [raw,ambientLebesgue,productBox,μv,μr,μθ,μφ,
    Measure.prod_restrict]

theorem raw_is_open_box : raw=
    (volume.restrict (Ioo (0:ℝ) 1)).prod
      ((volume.restrict (Ioo (1:ℝ) 2)).prod
        ((volume.restrict (Ioo (Real.pi/3) (2*Real.pi/3))).prod
          (volume.restrict (Ioo (-2:ℝ) 2)))) := by
  simp only [raw,μv,μr,μθ,μφ,restrict_Ioo_eq_restrict_Ioc]

/-- The density is defined from the actual coefficient determinant. -/
def density (m : ℝ → ℝ) (y : Four) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt |Matrix.det (metric m (pack y))|)
def densityReal (y : Four) : ℝ := (y.2.1)^2*|Real.sin y.2.2.1|

theorem densityReal_nonnegative (y : Four) : 0 ≤ densityReal y :=
  mul_nonneg (sq_nonneg _) (abs_nonneg _)

theorem actual_density_all (m : ℝ → ℝ) (y : Four) :
    Real.sqrt |Matrix.det (metric m (pack y))|=densityReal y := by
  have hp : 0≤densityReal y := mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have he : |Matrix.det (metric m (pack y))|=(densityReal y)^2 := by
    rw [actual_metric_determinant]
    change |-(y.2.1)^4*(Real.sin y.2.2.1)^2|=(densityReal y)^2
    rw [abs_mul,abs_neg,abs_of_nonneg (show 0≤(y.2.1)^4 by positivity),
      abs_of_nonneg (sq_nonneg _)]
    dsimp only [densityReal]
    rw [mul_pow,sq_abs]
    ring
  rw [he,Real.sqrt_sq hp]

theorem density_formula (m : ℝ → ℝ) : density m=fun y => ENNReal.ofReal (densityReal y) := by
  funext y
  rw [density,actual_density_all]

theorem density_toReal (m : ℝ → ℝ) (y : Four) : (density m y).toReal = densityReal y := by
  rw [density,actual_density_all,ENNReal.toReal_ofReal (densityReal_nonnegative y)]

theorem density_measurable (m : ℝ → ℝ) : Measurable (density m) := by
  rw [density_formula]
  unfold densityReal
  fun_prop

/-- Finite coordinate Borel volume with the actual EF determinant density. -/
def borelVolume (m : ℝ → ℝ) : Measure Four := raw.withDensity (density m)
def coordinateVolume (m : ℝ → ℝ) : Measure Coord := (borelVolume m).map pack

theorem densityReal_integrable : Integrable densityReal raw := by
  have hv : Integrable (fun _ : ℝ => (1:ℝ)) μv := integrable_const _
  have hr : Integrable (fun r : ℝ => r^2) μr := by
    exact ((continuous_id.pow 2).intervalIntegrable 1 2).1
  have hθ : Integrable (fun θ : ℝ => |Real.sin θ|) μθ := by
    exact (Real.continuous_sin.abs.intervalIntegrable (Real.pi/3) (2*Real.pi/3)).1
  have hφ : Integrable (fun _ : ℝ => (1:ℝ)) μφ := integrable_const _
  simpa only [raw,densityReal,mul_one,one_mul] using hv.mul_prod (hr.mul_prod (hθ.mul_prod hφ))

instance borelFinite (m : ℝ → ℝ) : IsFiniteMeasure (borelVolume m) := by
  apply isFiniteMeasure_withDensity
  rw [density_formula,←ofReal_integral_eq_lintegral_ofReal densityReal_integrable]
  · exact ENNReal.ofReal_ne_top
  · exact ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (abs_nonneg _)

instance coordinateFinite (m : ℝ → ℝ) : IsFiniteMeasure (coordinateVolume m) := by
  dsimp [coordinateVolume]
  infer_instance

/-- Product/Fubini return proved for separated test factors; no desired
four-dimensional integral equality is supplied as an interface field. -/
theorem product_integral (a b c d : ℝ → ℝ) :
    (∫ y : Four,a y.1*(b y.2.1*(c y.2.2.1*d y.2.2.2)) ∂raw)=
      (∫ v,a v ∂μv)*((∫ r,b r ∂μr)*((∫ θ,c θ ∂μθ)*(∫ φ,d φ ∂μφ))) := by
  change (∫ y : Four,a y.1*(b y.2.1*(c y.2.2.1*d y.2.2.2))
    ∂μv.prod (μr.prod (μθ.prod μφ)))=_
  rw [integral_prod_mul (μ:=μv) (ν:=μr.prod (μθ.prod μφ)) a
    (fun z : ℝ × (ℝ × ℝ) => b z.1*(c z.2.1*d z.2.2)),
    integral_prod_mul (μ:=μr) (ν:=μθ.prod μφ) b
      (fun z : ℝ × ℝ => c z.1*d z.2),
    integral_prod_mul (μ:=μθ) (ν:=μφ) c d]

theorem v_integral : (∫ _v : ℝ,(1:ℝ) ∂μv)=1 := by
  change (∫ _v in Ioc (0:ℝ) 1,(1:ℝ))=1
  rw [←intervalIntegral.integral_of_le zero_le_one]
  norm_num

theorem radial_integral : (∫ r : ℝ,r^2 ∂μr)=7/3 := by
  change (∫ r in Ioc (1:ℝ) 2,r^2)=7/3
  rw [←intervalIntegral.integral_of_le (by norm_num : (1:ℝ)≤2)]
  norm_num

theorem angular_abs_integral : (∫ θ : ℝ,|Real.sin θ| ∂μθ)=1 := by
  change (∫ θ in Ioc (Real.pi/3) (2*Real.pi/3),|Real.sin θ|)=1
  have hle : Real.pi/3≤2*Real.pi/3 := by linarith [Real.pi_pos]
  rw [←intervalIntegral.integral_of_le hle]
  calc
    _ = ∫ θ in (Real.pi/3)..(2*Real.pi/3),Real.sin θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      have ht : θ∈Icc (Real.pi/3) (2*Real.pi/3) := by simpa only [uIcc_of_le hle] using hθ
      exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith [ht.1,Real.pi_pos],
        by linarith [ht.2,Real.pi_pos]⟩)
    _ = 1 := sphere_band_integral

theorem phi_integral : (∫ _φ : ℝ,(1:ℝ) ∂μφ)=4 := by
  change (∫ _φ in Ioc (-2:ℝ) 2,(1:ℝ))=4
  rw [←intervalIntegral.integral_of_le (by norm_num : (-2:ℝ)≤2)]
  norm_num

theorem hat_phi_integral (i : Fin 3) :
    (∫ φ : ℝ,scalarHat ((i.val:ℝ)-1) φ ∂μφ)=1/4 := by
  change (∫ φ in Ioc (-2:ℝ) 2,scalarHat ((i.val:ℝ)-1) φ)=1/4
  rw [←intervalIntegral.integral_of_le (by norm_num : (-2:ℝ)≤2)]
  exact scalarHat_integral (by fin_cases i <;> norm_num)

theorem densityReal_integral : (∫ y,densityReal y ∂raw)=28/3 := by
  have h := product_integral (fun _ => 1) (fun r => r^2) (fun θ => |Real.sin θ|) (fun _ => 1)
  simp only [mul_one,one_mul] at h
  rw [v_integral,radial_integral,angular_abs_integral,phi_integral] at h
  norm_num [densityReal] at h
  exact h

/-- Actual finite measure mass, not only a real iterated functional. -/
theorem borel_total (m : ℝ → ℝ) : borelVolume m univ=ENNReal.ofReal (28/3:ℝ) := by
  rw [borelVolume,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    density_formula,←ofReal_integral_eq_lintegral_ofReal densityReal_integrable
      (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (abs_nonneg _)),densityReal_integral]

theorem coordinate_total (m : ℝ → ℝ) : coordinateVolume m univ=ENNReal.ofReal (28/3:ℝ) := by
  rw [coordinateVolume,Measure.map_apply pack_measurable MeasurableSet.univ]
  simpa using borel_total m

/-- The requested actual Borel integral to fourfold analytic-density return. -/
theorem borel_hat_eq_fourfold (m : ℝ → ℝ) (i : Fin 3) :
    (∫ y,C2ThreeProbes.angularHat i (pack y) ∂borelVolume m)=probeIntegral i := by
  rw [borelVolume,integral_withDensity_eq_integral_toReal_smul (density_measurable m)
    (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
  simp only [density_toReal,smul_eq_mul]
  have he : (fun y : Four => densityReal y*C2ThreeProbes.angularHat i (pack y))=
      (fun y : Four => (1:ℝ)*((y.2.1)^2*(|Real.sin y.2.2.1| *
        scalarHat ((i.val:ℝ)-1) y.2.2.2))) := by
    funext y
    simp [densityReal,C2ThreeProbes.angularHat,C2ThreeProbes.center,pack,scalarHat] <;> ring
  rw [he,product_integral (fun _ : ℝ => 1) (fun r : ℝ => r^2)
      (fun θ : ℝ => |Real.sin θ|) (scalarHat ((i.val:ℝ)-1)),
    v_integral,radial_integral,angular_abs_integral,hat_phi_integral,
    actual_probeIntegral]
  norm_num

theorem coordinate_hat_eq_fourfold (m : ℝ → ℝ) (i : Fin 3) :
    (∫ x,C2ThreeProbes.angularHat i x ∂coordinateVolume m)=probeIntegral i := by
  rw [coordinateVolume,integral_map_of_stronglyMeasurable pack_measurable
    (C2ThreeProbes.angularHat_continuous i).stronglyMeasurable]
  exact borel_hat_eq_fourfold m i

theorem coordinate_hat_integral (m : ℝ → ℝ) (i : Fin 3) :
    (∫ x,C2ThreeProbes.angularHat i x ∂coordinateVolume m)=7/12 := by
  rw [coordinate_hat_eq_fourfold,actual_probeIntegral]

def normalizedCoordinateVolume (m : ℝ → ℝ) : Measure Coord :=
  ENNReal.ofReal (3/28:ℝ) • coordinateVolume m

theorem normalized_total (m : ℝ → ℝ) : normalizedCoordinateVolume m univ=1 := by
  change ENNReal.ofReal (3/28:ℝ) * coordinateVolume m univ = 1
  rw [coordinate_total,←ENNReal.ofReal_mul (by norm_num : 0 ≤ (3/28:ℝ))]
  norm_num

theorem normalized_hat_integral (m : ℝ → ℝ) (i : Fin 3) :
    (∫ x,C2ThreeProbes.angularHat i x ∂normalizedCoordinateVolume m)=1/16 := by
  rw [normalizedCoordinateVolume,integral_smul_measure,coordinate_hat_integral]
  norm_num

/-- Now the uniform two-atom obstruction has an ACTUAL target Borel measure.
It excludes only the frozen unrefined source family in these moment readouts. -/
theorem every_embedding_Borel_gap (m : ℝ → ℝ) (e : Fin 2 → Coord) (w : Fin 2 → ℝ)
    (hw : ∀ i,0≤w i) :
    (7/12:ℝ)≤ max
      |(∫ x,C2ThreeProbes.angularHat 0 x ∂C2ThreeProbes.pointMeasure e w)-
        (∫ x,C2ThreeProbes.angularHat 0 x ∂coordinateVolume m)|
      (max |(∫ x,C2ThreeProbes.angularHat 1 x ∂C2ThreeProbes.pointMeasure e w)-
        (∫ x,C2ThreeProbes.angularHat 1 x ∂coordinateVolume m)|
        |(∫ x,C2ThreeProbes.angularHat 2 x ∂C2ThreeProbes.pointMeasure e w)-
          (∫ x,C2ThreeProbes.angularHat 2 x ∂coordinateVolume m)|) :=
  C2ThreeProbes.uniform_measure_readout_error C2ThreeProbes.angularHat
    C2ThreeProbes.angularHat_disjoint (coordinateVolume m) (7/12) (by norm_num)
    (fun i => le_of_eq (coordinate_hat_integral m i).symm) e w hw

end SixBirdsQGGR.Continuum.C2BorelVolume

#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.actual_metric_determinant
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.lower_positive
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.upper_positive
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.lower_cube
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.upper_cube
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.cos_two_pi_div_three
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.sphere_band_integral
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.actual_metric_density
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.actual_cellIntegral
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.cells_disjoint
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.two_native_mass_cells
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.affine_integral
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.scalarHat_integral
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.actual_probeIntegral
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.actual_boxIntegral
#print axioms SixBirdsQGGR.Continuum.C2EFVolumeCells.normalized_probeIntegral
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.pointMeasure_integral
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.missed_probe
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.zero_source_moment
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.coordinate_error_le_max
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.uniform_error_lower
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.uniform_measure_readout_error
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.no_error_convergence
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.no_three_moment_convergence
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.angularHat_nonnegative
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.angularHat_bounded
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.angularHat_continuous
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.angularHat_support
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.centers_separated
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.angularHat_disjoint
#print axioms SixBirdsQGGR.Continuum.C2ThreeProbes.EF_uniform_two_event_gap
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.unpack_pack
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.pack_unpack
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.pack_continuous
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.pack_measurable
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.vFinite
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.rFinite
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.θFinite
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.φFinite
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.rawFinite
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.raw_is_box_restriction
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.raw_is_open_box
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.densityReal_nonnegative
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.actual_density_all
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.density_formula
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.density_toReal
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.density_measurable
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.densityReal_integrable
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.borelFinite
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.coordinateFinite
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.product_integral
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.v_integral
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.radial_integral
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.angular_abs_integral
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.phi_integral
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.hat_phi_integral
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.densityReal_integral
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.borel_total
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.coordinate_total
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.borel_hat_eq_fourfold
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.coordinate_hat_eq_fourfold
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.coordinate_hat_integral
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.normalized_total
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.normalized_hat_integral
#print axioms SixBirdsQGGR.Continuum.C2BorelVolume.every_embedding_Borel_gap
