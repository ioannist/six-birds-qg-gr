import Lean.Util.CollectAxioms
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Order.Compact
import SixBirdsQGGR.Literature.ActualFreePhysicalScaling
import SixBirdsQGGR.Literature.ActualFreeHeatSource
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
P6284 source intake; qualification is recorded by the ROOT owner receipt.
Boundary-zero uniqueness without differentiability on the boundary.
The seam extension is constructed, not supplied as a hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex MeasureTheory Set Filter Metric
open scoped Topology Interval
namespace SixBirdsQGGR.Literature.ActualFreeReadoutWitness.BoundaryZero

def upper : Set ℂ := {z | 0 < z.im}
def strip (a b : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b}
def zeroExtend (F : ℂ → ℂ) (z : ℂ) : ℂ := if 0 < z.im then F z else 0

theorem upper_open : IsOpen upper := isOpen_lt continuous_const continuous_im

theorem strip_open (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem strip_preconnected (a b : ℝ) : IsPreconnected (strip a b) :=
  ((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).isPreconnected

theorem upper_preconnected : IsPreconnected upper :=
  (convex_halfSpace_im_gt 0).isPreconnected

theorem zero_extend_eq_zero {F : ℂ → ℂ} {z : ℂ} (hz : z.im ≤ 0) : zeroExtend F z=0 := by
  simp [zeroExtend,not_lt.mpr hz]

theorem zero_extend_eq {F : ℂ → ℂ} {z : ℂ} (hz : z ∈ upper) : zeroExtend F z=F z := by
  exact if_pos hz

/-- Continuity to the given boundary interval suffices; no derivative on
that interval, and no pre-existing holomorphic extension, is assumed. -/
theorem zero_extension_continuous {F : ℂ → ℂ} {a b : ℝ}
    (hc : ContinuousOn F (strip a b ∩ {z | 0 ≤ z.im}))
    (hz : ∀ x ∈ Ioo a b,F (x:ℂ)=0) :
    ContinuousOn (zeroExtend F) (strip a b) := by
  classical
  change ContinuousOn (fun z =>if 0<z.im then F z else 0) (strip a b)
  apply ContinuousOn.if
  · intro z h
    have hi : z.im=0 := by simpa only [frontier_setOf_lt_im,mem_setOf_eq] using h.2
    have he : (z.re:ℂ)=z := by apply Complex.ext <;> simp [hi]
    rw [← he]
    exact hz z.re h.1
  · simpa only [closure_setOf_lt_im] using hc
  · exact continuousOn_const

theorem zero_extension_differentiable_upper {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F upper) : DifferentiableOn ℂ (zeroExtend F) upper := by
  apply (differentiableOn_congr (fun z hz =>zero_extend_eq hz)).mpr
  exact hd

/-- Counterclockwise rectangle integral, in the orientation used by
mathlib's Goursat and wedgeIntegral theorems. -/
def rectangleIntegral (G : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x in a..b,G ((x:ℂ)+c*I))-(∫ x in a..b,G ((x:ℂ)+d*I))+
    I • (∫ y in c..d,G ((b:ℂ)+y*I))-I • (∫ y in c..d,G ((a:ℂ)+y*I))

/-- Clipping a horizontal edge to the seam changes no integral below it:
the constructed extension is exactly zero on the entire lower half-plane. -/
theorem horizontal_clip (F : ℂ → ℂ) (a b y : ℝ) :
    (∫ x in a..b,zeroExtend F ((x:ℂ)+y*I))=
      ∫ x in a..b,zeroExtend F ((x:ℂ)+(max y 0)*I) := by
  by_cases hy : 0 ≤ y
  · rw [max_eq_left hy]
  · rw [max_eq_right (le_of_not_ge hy)]
    apply intervalIntegral.integral_congr
    intro x hx
    simp [zeroExtend,not_lt.mpr (le_of_not_ge hy : y ≤ 0)]

/-- The vertical seam cancellation is proved through actual interval
integrals and their adjacent-interval law. No Morera premise is assumed. -/
theorem vertical_clip {F : ℂ → ℂ} {a b : ℝ}
    (hc : ContinuousOn (zeroExtend F) (strip a b)) {x : ℝ} (hx : x ∈ Ioo a b)
    (c d : ℝ) :
    (∫ y in c..d,zeroExtend F ((x:ℂ)+y*I))=
      ∫ y in max c 0..max d 0,zeroExtend F ((x:ℂ)+y*I) := by
  have hcont : Continuous (fun y : ℝ =>zeroExtend F ((x:ℂ)+y*I)) :=
    hc.comp_continuous (by fun_prop) (by intro y; simpa [strip] using hx)
  have hint (s t : ℝ) : IntervalIntegrable (fun y : ℝ =>zeroExtend F ((x:ℂ)+y*I)) volume s t :=
    hcont.intervalIntegrable s t
  have hprim (y : ℝ) :
      (∫ t in 0..y,zeroExtend F ((x:ℂ)+t*I))=
        ∫ t in 0..max y 0,zeroExtend F ((x:ℂ)+t*I) := by
    by_cases hy : 0 ≤ y
    · rw [max_eq_left hy]
    · have hy' : y ≤ 0 := le_of_not_ge hy
      rw [max_eq_right hy']
      calc
        _ = ∫ t in (0:ℝ)..y,(0:ℂ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          have ht0 : t ≤ 0 := by
            rw [uIcc_of_ge hy'] at ht
            exact ht.2
          exact zero_extend_eq_zero (by simpa using ht0)
        _ = _ := by simp
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hint 0 c) (hint c d)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 (max c 0)) (hint (max c 0) (max d 0))
  rw [← hprim c,← hprim d] at h₂
  exact add_left_cancel (h₁.trans h₂.symm)

theorem rectangle_clip {F : ℂ → ℂ} {a b : ℝ}
    (hc : ContinuousOn (zeroExtend F) (strip a b)) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (c d : ℝ) :
    rectangleIntegral (zeroExtend F) x y c d=
      rectangleIntegral (zeroExtend F) x y (max c 0) (max d 0) := by
  unfold rectangleIntegral
  rw [horizontal_clip F x y c,horizontal_clip F x y d,vertical_clip hc hy,vertical_clip hc hx]

/-- Goursat on the CLIPPED upper rectangle. Its open vertical interval
lies strictly above the seam, even when one endpoint is zero. Degenerate
rectangles cause no exceptional hypothesis. -/
theorem rectangle_nonnegative_zero {F : ℂ → ℂ} {a b : ℝ}
    (hc : ContinuousOn (zeroExtend F) (strip a b))
    (hd : DifferentiableOn ℂ F upper) {x y c d : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) :
    rectangleIntegral (zeroExtend F) x y c d=0 := by
  have hs : [[x,y]] ×ℂ [[c,d]] ⊆ strip a b := by
    intro z hz
    exact ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) hz.1.1,
      lt_of_le_of_lt hz.1.2 (max_lt hx.2 hy.2)⟩
  have hd' : DifferentiableOn ℂ (zeroExtend F)
      (Ioo (min x y) (max x y) ×ℂ Ioo (min c d) (max c d)) := by
    apply (zero_extension_differentiable_upper hd).mono
    intro z hz
    exact lt_of_le_of_lt (le_min hc0 hd0) hz.2.1
  have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (zeroExtend F) ((x:ℂ)+c*I) ((y:ℂ)+d*I)
    (by simpa using hc.mono hs) (by simpa using hd')
  simpa [rectangleIntegral] using h

/-- Fully constructed rectangle conservation across the zero-trace seam. -/
theorem zero_extension_conservative {F : ℂ → ℂ} {a b : ℝ}
    (hc : ContinuousOn (zeroExtend F) (strip a b)) (hd : DifferentiableOn ℂ F upper) :
    IsConservativeOn (zeroExtend F) (strip a b) := by
  intro z w hzw
  have hz : z ∈ strip a b := hzw ⟨left_mem_uIcc,left_mem_uIcc⟩
  have hw : w ∈ strip a b := hzw ⟨right_mem_uIcc,right_mem_uIcc⟩
  rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  change rectangleIntegral (zeroExtend F) z.re w.re z.im w.im=0
  rw [rectangle_clip hc hz hw]
  exact rectangle_nonnegative_zero hc hd hz hw (le_max_right _ _) (le_max_right _ _)

/-- The seam adapter: zero extension is holomorphic on the whole open
strip, earned from continuity and a zero boundary trace by Goursat/Morera. -/
theorem zero_extension_holomorphic {F : ℂ → ℂ} {a b : ℝ}
    (hc : ContinuousOn F (strip a b ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ F upper) (hz : ∀ x ∈ Ioo a b,F (x:ℂ)=0) :
    DifferentiableOn ℂ (zeroExtend F) (strip a b) := by
  have hg := zero_extension_continuous hc hz
  exact (isConservativeOn_and_continuousOn_iff_isDifferentiableOn (strip_open a b)).mp
    ⟨zero_extension_conservative hg hd,hg⟩

/-- Minimal local boundary uniqueness. Only continuity on the upper
half-plane together with the specified open real boundary interval is used. -/
theorem boundary_zero_unique {F : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn F (upper ∪ Complex.ofReal '' Ioo a b))
    (hd : DifferentiableOn ℂ F upper) (hz : ∀ x ∈ Ioo a b,F (x:ℂ)=0) :
    EqOn F 0 upper := by
  have hc' : ContinuousOn F (strip a b ∩ {z | 0 ≤ z.im}) := by
    apply hc.mono
    intro z hz'
    by_cases hi : 0<z.im
    · exact Or.inl hi
    · have hi0 : z.im=0 := le_antisymm (le_of_not_gt hi) hz'.2
      exact Or.inr ⟨z.re,hz'.1,by apply Complex.ext <;> simp [hi0]⟩
  have hg := zero_extension_holomorphic hc' hd hz
  let mid : ℝ := (a+b)/2
  let zMinus : ℂ := (mid:ℂ)-I
  let zPlus : ℂ := (mid:ℂ)+I
  have hm : mid ∈ Ioo a b := by dsimp [mid]; constructor <;> linarith
  have hmMinus : zMinus ∈ strip a b := by simpa [zMinus,strip] using hm
  have hmPlus : zPlus ∈ strip a b ∩ upper := by
    exact ⟨by simpa [zPlus,strip] using hm,by simp [zPlus,upper]⟩
  have hlocMinus : zeroExtend F =ᶠ[𝓝 zMinus] 0 := by
    have hnh : {z : ℂ | z.im<0} ∈ 𝓝 zMinus :=
      (isOpen_lt continuous_im continuous_const).mem_nhds (by simp [zMinus])
    filter_upwards [hnh] with z hz'
    exact zero_extend_eq_zero hz'.le
  have hall : EqOn (zeroExtend F) 0 (strip a b) :=
    (hg.analyticOnNhd (strip_open a b)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (strip_preconnected a b) hmMinus hlocMinus
  have hlocPlus : F =ᶠ[𝓝 zPlus] 0 := by
    filter_upwards [((strip_open a b).inter upper_open).mem_nhds hmPlus] with z hz'
    simpa only [zero_extend_eq hz'.2,Pi.zero_apply] using hall hz'.1
  exact (hd.analyticOnNhd upper_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    upper_preconnected hmPlus.2 hlocPlus

/-- An independently nonzero interior value forces a nonzero real point
in EVERY nondegenerate compact interval with the stated continuity. -/
theorem exists_nonzero_on_real_interval {F : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn F (upper ∪ Complex.ofReal '' Icc a b))
    (hd : DifferentiableOn ℂ F upper) {z : ℂ} (hz : z ∈ upper) (hnz : F z≠0) :
    ∃ t ∈ Ioo a b,F (t:ℂ)≠0 := by
  by_contra h
  push_neg at h
  have hc' : ContinuousOn F (upper ∪ Complex.ofReal '' Ioo a b) :=
    hc.mono (union_subset_union_right _ (image_mono Ioo_subset_Icc_self))
  exact hnz (boundary_zero_unique hab hc' hd h hz)

/-- Compact continuity supplies an ACTUAL positive maximizer, not an
essential supremum or boundary-limit witness. There is no quantitative
lower bound here beyond positivity; no boundedness premise is needed. -/
theorem exists_attained_positive_maximum {F : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn F (upper ∪ Complex.ofReal '' Icc a b))
    (hd : DifferentiableOn ℂ F upper) {z : ℂ} (hz : z ∈ upper) (hnz : F z≠0) :
    ∃ t ∈ Icc a b,0 < ‖F (t:ℂ)‖ ∧
      ∀ s ∈ Icc a b,‖F (s:ℂ)‖≤‖F (t:ℂ)‖ := by
  obtain ⟨u,hu,hFu⟩ := exists_nonzero_on_real_interval hab hc hd hz hnz
  have hcont : ContinuousOn (fun t : ℝ =>‖F (t:ℂ)‖) (Icc a b) :=
    (hc.comp continuous_ofReal.continuousOn
      (fun t ht =>Or.inr ⟨t,ht,rfl⟩)).norm
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont
  have hmax' := isMaxOn_iff.mp hmax
  have hpos : 0<‖F (t:ℂ)‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hFu) (hmax' u (Ioo_subset_Icc_self hu))
  exact ⟨t,ht,hpos,fun s hs =>hmax' s hs⟩

end SixBirdsQGGR.Literature.ActualFreeReadoutWitness.BoundaryZero
end

/-!
P6284 actual-source consumer, nested with its new seam law under one owner.
The accepted P6280 canonical physical-scaling proof and receipt are bound by
ROOT; accepted source proofs and reviews are reused unchanged.
The ACTUAL determinant's analytic extension and nonzero interior value are
explicit unpaid applicability hypotheses, never fields assuming uniqueness.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set MeasureTheory
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeReadoutWitness.Consumer
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
open SixBirdsQGGR.Literature.ActualFreePhysicalScaling
open SixBirdsQGGR.Literature.ActualFreeReadoutWitness.BoundaryZero

/-- The determinant of the original four GENUINE actual-source free Fock
amplitudes, not an arbitrary polynomial substituted for the Fock readout. -/
def actualDet (rho Delta d : ℝ) (N : ℕ) (theta : ℝ) : ℂ :=
  coefficientDet (actualBranchCoefficient 1 theta rho N Delta d)

/-- Attained positivity returns directly to the accepted source protocol,
with SAME positive readout and success at EVERY physical mass m>0. -/
theorem actual_source_boundary_return {rho Delta d : ℝ}
    (hrho : 0 < rho) (hDelta : 2*rho<Delta) (hd : 2*rho<d)
    (N : ℕ) {a b : ℝ} (hab : a < b) (F : ℂ → ℂ)
    (hcont : ContinuousOn F (upper ∪ Complex.ofReal '' Icc a b))
    (hhol : DifferentiableOn ℂ F upper)
    (htrace : ∀ t ∈ Icc a b,F (t:ℂ)=actualDet rho Delta d N t)
    {z : ℂ} (hz : z ∈ upper) (hinterior : F z≠0) :
    ∃ theta ∈ Icc a b,0<‖actualDet rho Delta d N theta‖ ∧
      (∀ t ∈ Icc a b,‖actualDet rho Delta d N t‖≤‖actualDet rho Delta d N theta‖) ∧
      ∃ epsilon > 0,∃ p > 0,∀ m : ℝ,0 < m →
        conditionalDeterminantReadout (freeUnitary m (theta/m))
          (originalBranchPairs (rho/m) (Delta/m) (d/m))
          (originalBranchPairs (rho/m) (Delta/m) (d/m)) N=epsilon ∧
        successProbability (freeUnitary m (theta/m))
          (originalBranchPairs (rho/m) (Delta/m) (d/m))
          (originalBranchPairs (rho/m) (Delta/m) (d/m)) N=p ∧
        ‖conditionalSpin (freeUnitary m (theta/m))
          (originalBranchPairs (rho/m) (Delta/m) (d/m))
          (originalBranchPairs (rho/m) (Delta/m) (d/m)) N‖=1 ∧
        ∀ branch,Orthonormal ℂ (originalBranchPairs (rho/m) (Delta/m) (d/m) branch) := by
  obtain ⟨theta,htheta,hpos,hmax⟩ := exists_attained_positive_maximum hab hcont hhol hz hinterior
  have hD : actualDet rho Delta d N theta≠0 := by
    rw [← htrace theta htheta]
    exact norm_pos_iff.mp hpos
  let U := freeUnitary 1 theta
  let q := originalBranchPairs rho Delta d
  have hD' : coefficientDet (branchCoefficient U q q N)≠0 := hD
  have hp : 0<successProbability U q q N := nonzero_det_has_success U q q N hD'
  have hS : 0<coefficientNorm (branchCoefficient U q q N) := by
    have h := actual_success_probability U q q N
    linarith
  have hr : 0<conditionalDeterminantReadout U q q N := by
    rw [actual_conditional_readout U q q N hp]
    exact div_pos (norm_pos_iff.mpr hD') hS
  refine ⟨theta,htheta,?_,?_,conditionalDeterminantReadout U q q N,hr,
    successProbability U q q N,hp,?_⟩
  · simpa only [htrace theta htheta] using hpos
  · intro t ht
    simpa only [htrace t ht,htrace theta htheta] using hmax t ht
  · intro m hm
    refine ⟨actual_conditional_readout_physical_scaling hm hrho theta N Delta d,
      actual_success_probability_physical_scaling hm hrho theta N Delta d,?_,
      physical_original_pairs_orthonormal hm hrho hDelta hd⟩
    exact (actual_normalized_readout_physical_return hm hrho theta N Delta d hp).1

/-- The unchanged P6227 scale family: original four disjoint ball sources,
all points of their CLOSED supports timelike throughout the chosen interval,
and the original external radius/time relations, for every physical mass. -/
theorem original_timelike_geometry {K theta m : ℝ} (hK : 1000≤K)
    (htheta : theta ∈ Icc (3*K^6) (4*K^6)) (hm : 0 < m) :
    0<K^4/m ∧
    (∀ i j : Fin 4,i≠j → 2*(K^4/m)<
      dist (Counterexample.collinearCenters (K^6/m) (K^5/m) i)
        (Counterexample.collinearCenters (K^6/m) (K^5/m) j)) ∧
    (∀ i j : Fin 4,∀ x y : Source.Space,
      x ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) i) (K^4/m) →
      y ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) j) (K^4/m) →
      dist x y<theta/m) ∧
    m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2 := by
  have hKpos : 0<K := by linarith
  have hK1 : 1≤K := by linarith
  have hR : 0<K^4 := pow_pos hKpos 4
  have hgap : 2*K^4<K^5 := by
    have h := mul_pos hR (show 0<K-2 by linarith)
    nlinarith
  have horder : K^5≤K^6 := by
    have h := mul_nonneg (pow_nonneg hKpos.le 5) (sub_nonneg.mpr hK1)
    nlinarith
  have htime : 2*K^6+K^5+2*K^4<3*K^6 := by
    have hpoly : 0<K^2-K-2 := by nlinarith
    have h := mul_pos hR hpoly
    nlinarith
  refine ⟨div_pos hR hm,?_,?_,?_,?_⟩
  · intro i j hij
    have h := Counterexample.collinear_distance_lower
      (show 0≤K^5/m by positivity) ((div_le_div_iff_of_pos_right hm).mpr horder) i j hij
    have hgap' : 2*(K^4/m)<K^5/m := by
      convert (div_lt_div_iff_of_pos_right hm).mpr hgap using 1 <;> ring
    exact hgap'.trans_le h
  · intro i j x y hx hy
    have hdist := Counterexample.collinear_distance_upper
      (show 0≤K^6/m by positivity) (show 0≤K^5/m by positivity) i j
    have hx' := Metric.mem_closedBall.mp hx
    have hy' := Metric.mem_closedBall.mp hy
    have htri := dist_triangle4 x
      (Counterexample.collinearCenters (K^6/m) (K^5/m) i)
      (Counterexample.collinearCenters (K^6/m) (K^5/m) j) y
    rw [dist_comm (Counterexample.collinearCenters (K^6/m) (K^5/m) j) y] at htri
    have ht : (2*K^6+K^5+2*K^4)/m<theta/m :=
      (div_lt_div_iff_of_pos_right hm).mpr (htime.trans_le htheta.1)
    have he : (2*K^6+K^5+2*K^4)/m=2*(K^6/m)+K^5/m+2*(K^4/m) := by ring
    rw [he] at ht
    linarith
  · field_simp [hm.ne']
  · have he : (theta/m)/(m*(K^4/m)^2)=theta/K^8 := by
      field_simp [hm.ne',hKpos.ne']
      <;> ring
    rw [he]
    apply (div_le_iff₀ (pow_pos hKpos 8)).mpr
    calc
      theta ≤ 4*K^6 := htheta.2
      _ = (4/K^2)*K^8 := by field_simp [hKpos.ne'] <;> ring

/-- Original P6227 consumer, EVERY N>=1 and K>=1000(N+1). The supplied
analytic extension and nonzero interior heat value are exact unpaid
APPLICABILITY, not conclusions of the seam law. Positivity is obtained at
an attained theta in the original TIMELIKE interval, and its same readout
and success persist for ALL m>0 by frozen P6278, before any mass choice. -/
theorem p6227_actual_timelike_all_mass_return (N : ℕ) (hN : 1≤N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1)≤K) (F : ℂ → ℂ)
    (hcont : ContinuousOn F (upper ∪ Complex.ofReal '' Icc (3*K^6) (4*K^6)))
    (hhol : DifferentiableOn ℂ F upper)
    (htrace : ∀ t : ℝ,t ∈ Icc (3*K^6) (4*K^6) → F (t:ℂ)=actualDet (K^4) (K^6) (K^5) N t)
    (hheat : F (((1/K:ℝ):ℂ)*I)≠0) :
    ∃ theta ∈ Icc (3*K^6) (4*K^6),0<‖actualDet (K^4) (K^6) (K^5) N theta‖ ∧
      (∀ t ∈ Icc (3*K^6) (4*K^6),
        ‖actualDet (K^4) (K^6) (K^5) N t‖≤‖actualDet (K^4) (K^6) (K^5) N theta‖) ∧
      ∃ epsilon > 0,∃ p > 0,∀ m : ℝ,0 < m →
        conditionalDeterminantReadout (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=epsilon ∧
        successProbability (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=p ∧
        ‖conditionalSpin (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N‖=1 ∧
        (∀ branch,Orthonormal ℂ (originalBranchPairs (K^4/m) (K^6/m) (K^5/m) branch)) ∧
        (∀ i j : Fin 4,i≠j → 2*(K^4/m)<
          dist (Counterexample.collinearCenters (K^6/m) (K^5/m) i)
            (Counterexample.collinearCenters (K^6/m) (K^5/m) j)) ∧
        (∀ i j : Fin 4,∀ x y : Source.Space,
          x ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) i) (K^4/m) →
          y ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) j) (K^4/m) →
          dist x y<theta/m) ∧
        m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2 := by
  have hK0 : 1000≤K := by nlinarith [show (0:ℝ) ≤ (N:ℝ) from Nat.cast_nonneg N]
  have hKpos : 0<K := by linarith
  have hR : 0<K^4 := pow_pos hKpos 4
  have hd : 2*K^4<K^5 := by
    have h := mul_pos hR (show 0<K-2 by linarith)
    nlinarith
  have hDelta : 2*K^4<K^6 := by
    have hp : 0<K^2-2 := by nlinarith
    have h := mul_pos hR hp
    nlinarith
  have hab : 3*K^6<4*K^6 := by nlinarith [pow_pos hKpos 6]
  have hz : (((1/K:ℝ):ℂ)*I) ∈ upper := by
    simp only [upper,mem_setOf_eq,mul_im,Complex.ofReal_re,Complex.ofReal_im,I_im,I_re,
      mul_one,zero_mul,add_zero]
    positivity
  obtain ⟨theta,htheta,hD,hmax,epsilon,hepsilon,p,hp,hreturn⟩ :=
    actual_source_boundary_return hR hDelta hd N hab F hcont hhol htrace hz hheat
  refine ⟨theta,htheta,hD,hmax,epsilon,hepsilon,p,hp,?_⟩
  intro m hm
  obtain ⟨hr,hprob,hnorm,horth⟩ := hreturn m hm
  obtain ⟨hRphys,hsep,htime,hscale,hratio⟩ := original_timelike_geometry hK0 htheta hm
  exact ⟨hr,hprob,hnorm,horth,hsep,htime,hscale,hratio⟩

end SixBirdsQGGR.Literature.ActualFreeReadoutWitness.Consumer
end

/-! P6285: actual weighted-heat Gram and original sharp-packet diagonal.
Source intake; consult the ROOT qualification receipt. The actual P6281 parent is now
accepted/canonical and is reused unchanged; consult the ROOT receipt for this child's qualification.
No abstract positive-Gram record, packet smoothing or generator domain. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open MeasureTheory Set Real
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness
open SixBirdsQGGR.Literature.ActualFreeHeatSource
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualFreeSourceSymmetry

def weightedHeatPacket {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A : Source.Space) : Kernel.H :=
  heatProduct (half_pos hb) hg (Kernel.fourier (Source.packet R A))

def heatDiagonal {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma) (R : ℝ) : ℝ :=
  (sourceHeatCoefficient hb hg R 0 0).re

theorem heat_half_multiplier_square (beta gamma : ℝ) (xi : Kernel.E) :
    heatMultiplier (beta/2) gamma xi ^ 2 = heatMultiplier beta gamma xi := by
  change Real.exp (-(beta/2)*Kernel.massiveFrequency gamma xi)^2=
    Real.exp (-beta*Kernel.massiveFrequency gamma xi)
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Actual spectral matrix element equals an actual L2 inner product of
weighted original packets. This EARNS the Gram/CS applicability. -/
theorem source_heat_actual_gram {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) :
    sourceHeatCoefficient hb hg R A B =
      inner ℂ (weightedHeatPacket hb hg R A) (weightedHeatPacket hb hg R B) := by
  rw [sourceHeatCoefficient, heat_line_integral, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [heat_product_ae (half_pos hb) hg (Kernel.fourier (Source.packet R A)),
    heat_product_ae (half_pos hb) hg (Kernel.fourier (Source.packet R B))] with xi hA hB
  change (heatMultiplier beta gamma xi : ℂ) *
      inner ℂ (Kernel.fourier (Source.packet R A) xi) (Kernel.fourier (Source.packet R B) xi) =
    inner ℂ (weightedHeatPacket hb hg R A xi) (weightedHeatPacket hb hg R B xi)
  change _ = inner ℂ
    (heatProduct (half_pos hb) hg (Kernel.fourier (Source.packet R A)) xi)
    (heatProduct (half_pos hb) hg (Kernel.fourier (Source.packet R B)) xi)
  rw [hA, hB]
  have hs : (heatMultiplier (beta/2) gamma xi : ℂ)^2 = (heatMultiplier beta gamma xi : ℂ) := by
    exact_mod_cast heat_half_multiplier_square beta gamma xi
  simp only [RCLike.inner_apply', Complex.star_def, map_mul, Complex.conj_ofReal]
  rw [← hs]
  ring

theorem source_heat_common_diagonal {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A : Source.Space) :
    sourceHeatCoefficient hb hg R A A = sourceHeatCoefficient hb hg R 0 0 := by
  rw [source_heat_spectral, source_heat_spectral]
  apply integral_congr_ae
  exact ae_of_all _ fun xi => by
    have hw : star (packetWave xi A) * packetWave xi A = 1 := by
      rw [packet_wave_star, ← packet_wave_add, neg_add_cancel]
      simp [packetWave]
    simp only [packetPairDensity]
    rw [packet_transform_translate R A]
    simp only [star_mul]
    calc
      _ = (heatMultiplier beta gamma xi : ℂ) *
          (star (packetWave xi A)*packetWave xi A) *
          (star (packetTransform R 0 xi)*packetTransform R 0 xi) := by ring
      _ = _ := by rw [hw, mul_one]

theorem weighted_heat_packet_norm_sq {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A : Source.Space) :
    ‖weightedHeatPacket hb hg R A‖^2 = heatDiagonal hb hg R := by
  calc
    _ = (inner ℂ (weightedHeatPacket hb hg R A) (weightedHeatPacket hb hg R A)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (sourceHeatCoefficient hb hg R A A).re :=
      congrArg Complex.re (source_heat_actual_gram hb hg R A A).symm
    _ = _ := congrArg Complex.re (source_heat_common_diagonal hb hg R A)

theorem source_heat_norm_le_diagonal {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (A B : Source.Space) :
    ‖sourceHeatCoefficient hb hg R A B‖ ≤ heatDiagonal hb hg R := by
  have hA := weighted_heat_packet_norm_sq hb hg R A
  have hB := weighted_heat_packet_norm_sq hb hg R B
  have he : ‖weightedHeatPacket hb hg R A‖ = ‖weightedHeatPacket hb hg R B‖ := by
    nlinarith [norm_nonneg (weightedHeatPacket hb hg R A),
      norm_nonneg (weightedHeatPacket hb hg R B)]
  rw [source_heat_actual_gram]
  calc
    _ ≤ ‖weightedHeatPacket hb hg R A‖ * ‖weightedHeatPacket hb hg R B‖ :=
      norm_inner_le_norm _ _
    _ = _ := by rw [he]; nlinarith

/-- Positive ACTUAL diagonal, even though no near-unit estimate is needed.
The same-ball pair measure has mass V², and its coefficient retains1/V. -/
theorem heat_diagonal_lower {beta gamma R : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (hR : 0 < R) :
    Source.ballVolume R * radialKernel beta gamma (2*R) ≤ heatDiagonal hb hg R := by
  have hV := Source.ballVolume_positive hR
  have hi := ball_kernel_integrable hb hg R 0 0
  have hu : (∫ _ : Kernel.E × Kernel.E, radialKernel beta gamma (2*R) ∂ballPair R 0 0) ≤
      ∫ p, radialKernel beta gamma (dist p.1 p.2) ∂ballPair R 0 0 := by
    apply integral_mono_ae (integrable_const _) hi
    filter_upwards [ball_pair_ae_mem R 0 0] with p hp
    have hd := (original_ball_distance R 0 0 hp.1 hp.2).2
    simp only [dist_self, zero_add] at hd
    exact radial_kernel_antitone hb hg (dist_nonneg) (show 0 ≤ 2*R by positivity) hd
  rw [integral_const, ball_pair_mass hR] at hu
  have hc : heatDiagonal hb hg R = ballHeatValue beta gamma R 0 0 := by
    unfold heatDiagonal
    rw [actual_source_heat_ball_return hb hg hR]
    rfl
  rw [hc]
  change Source.ballVolume R*radialKernel beta gamma (2*R) ≤
    (1/Source.ballVolume R)*∫ p : Kernel.E × Kernel.E,
      radialKernel beta gamma (dist p.1 p.2) ∂ballPair R 0 0
  calc
    _ = (1/Source.ballVolume R) *
        (Source.ballVolume R^2 * radialKernel beta gamma (2*R)) := by field_simp [hV.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (one_div_pos.mpr hV).le

theorem heat_diagonal_pos {beta gamma R : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (hR : 0 < R) : 0 < heatDiagonal hb hg R :=
  lt_of_lt_of_le (mul_pos (Source.ballVolume_positive hR) (radial_kernel_pos hb hg _))
    (heat_diagonal_lower hb hg hR)

theorem actual_heat_cross_le_diagonal {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R r : ℝ) : packetHeatCross hb hg R r ≤ heatDiagonal hb hg R := by
  exact (Complex.re_le_norm _).trans
    (source_heat_norm_le_diagonal hb hg R 0 (Counterexample.axis r))

end SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness
end

/-! P6285 positive-Schwinger spatial decay, gamma=1 as in the unchanged
witness. Source intake; consult the ROOT qualification receipt. No Bessel hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open MeasureTheory Set Real
namespace SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness
open SixBirdsQGGR.Literature.ActualFreeHeatSource
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.HelmholtzCoordinateReturn

def heatLength (beta r : ℝ) : ℝ := Real.sqrt (beta^2+r^2)
def schwingerDensity (beta s t : ℝ) : ℝ :=
  (beta/(16*Real.pi^2))*Real.exp (-t-s^2/(4*t))/t^3

theorem heat_length_pos {beta : ℝ} (hb : 0 < beta) (r : ℝ) : 0 < heatLength beta r := by
  unfold heatLength
  apply Real.sqrt_pos.2
  nlinarith [sq_pos_of_pos hb, sq_nonneg r]

theorem density_schwinger {t : ℝ} (ht : 0 < t) (beta r : ℝ) :
    radialDensity beta 1 r t = schwingerDensity beta (heatLength beta r) t := by
  rw [radial_density_normalization ht]
  unfold schwingerDensity heatLength
  rw [Real.sq_sqrt (by positivity)]
  simp only [one_pow, one_mul]
  rw [show -t-(beta^2+r^2)/(4*t) =
    (-t+(-(beta^2/4)/t))+(-r^2/(4*t)) by ring, Real.exp_add, Real.exp_add]
  ring

/-- A positive dilation, with the Schwinger exponent controlled at every
positive time by t+s²/(4t)>=s. This earns exponential relative decay. -/
theorem schwinger_dilation_bound {beta s c t : ℝ} (hb : 0 < beta)
    (hs : 0 < s) (hc : 1 ≤ c) (ht : 0 < t) :
    c*schwingerDensity beta (c*s) (c*t) ≤
      (1/c^2)*Real.exp (-(c-1)*s)*schwingerDensity beta s t := by
  have hcp : 0 < c := by linarith
  have hf : s ≤ t+s^2/(4*t) := by
    have hraw : s ≤ (4*t^2+s^2)/(4*t) :=
      (le_div_iff₀ (by positivity : 0 < 4*t)).2 (by nlinarith [sq_nonneg (2*t-s)])
    calc
      s ≤ (4*t^2+s^2)/(4*t) := hraw
      _ = t+s^2/(4*t) := by field_simp [ht.ne'] <;> ring
  have he : -(c*t)-(c*s)^2/(4*(c*t)) = c*(-t-s^2/(4*t)) := by
    field_simp [hcp.ne', ht.ne'] <;> ring
  have hcomp : c*(-t-s^2/(4*t)) ≤ (-t-s^2/(4*t))-(c-1)*s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hf)]
  have hExp : Real.exp (c*(-t-s^2/(4*t))) ≤
      Real.exp (-t-s^2/(4*t))*Real.exp (-(c-1)*s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  have hleft : c*schwingerDensity beta (c*s) (c*t) =
      (beta/(16*Real.pi^2)/(c^2*t^3))*Real.exp (c*(-t-s^2/(4*t))) := by
    unfold schwingerDensity
    rw [he]
    field_simp [hcp.ne', ht.ne', Real.pi_ne_zero] <;> ring
  have hright : (1/c^2)*Real.exp (-(c-1)*s)*schwingerDensity beta s t =
      (beta/(16*Real.pi^2)/(c^2*t^3))*
        (Real.exp (-t-s^2/(4*t))*Real.exp (-(c-1)*s)) := by
    unfold schwingerDensity
    field_simp [hcp.ne', ht.ne', Real.pi_ne_zero] <;> ring
  rw [hleft, hright]
  exact mul_le_mul_of_nonneg_left hExp (by positivity)

theorem heat_length_mono {beta r rp : ℝ} (hr : 0 ≤ r) (hrr : r ≤ rp) :
    heatLength beta r ≤ heatLength beta rp := by
  unfold heatLength
  apply Real.sqrt_le_sqrt
  nlinarith

/-- Actual positive radial kernel ratio. Both kernel integrals/L1 are the
P6281 inputs; the newly scaled integral is independently dominated before
integral comparison. Dilation is an exact Ioi change of variables. -/
theorem radial_kernel_relative_decay {beta r rp : ℝ} (hb : 0 < beta)
    (hr : 0 ≤ r) (hrr : r ≤ rp) :
    radialKernel beta 1 rp ≤
      Real.exp (-(heatLength beta rp-heatLength beta r))*radialKernel beta 1 r := by
  let s := heatLength beta r
  let sp := heatLength beta rp
  let c := sp/s
  have hs : 0 < s := heat_length_pos hb r
  have hsp : 0 < sp := heat_length_pos hb rp
  have hss : s ≤ sp := heat_length_mono hr hrr
  have hc : 1 ≤ c := (one_le_div hs).2 hss
  have hcp : 0 < c := by linarith
  have hcs : c*s = sp := div_mul_cancel₀ _ hs.ne'
  let b := (1/c^2)*Real.exp (-(sp-s))
  let g := fun t => c*radialDensity beta 1 rp (c*t)
  have hpoint : ∀ t : ℝ, 0 < t → g t ≤ b*radialDensity beta 1 r t := by
    intro t ht
    have hd := schwinger_dilation_bound hb hs hc ht
    have he : (c-1)*s = sp-s := by nlinarith [hcs]
    rw [hcs, neg_mul, he] at hd
    simpa only [g, b, density_schwinger ht, density_schwinger (mul_pos hcp ht)] using hd
  have hm : Measurable g := by
    dsimp [g]
    unfold radialDensity subDensity HeatLaplace.heatDensity
    fun_prop
  have hi : Integrable g positiveTime := by
    apply ((radial_density_integrable hb (by norm_num : (0 : ℝ)<1) r).const_mul b).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ g t by
      exact (mul_pos hcp (radial_density_pos hb (mul_pos hcp ht) 1 rp)).le)]
    exact hpoint t ht
  have hchange : (∫ t, g t ∂positiveTime) = radialKernel beta 1 rp := by
    unfold g positiveTime radialKernel
    rw [integral_const_mul, integral_comp_mul_left_Ioi _ 0 hcp]
    simp only [mul_zero, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul]
  have hbound : radialKernel beta 1 rp ≤ b*radialKernel beta 1 r := by
    rw [← hchange, radialKernel, ← integral_const_mul]
    apply integral_mono_ae hi
      ((radial_density_integrable hb (by norm_num : (0 : ℝ)<1) r).const_mul b)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hpoint t ht
  have hinv : 1/c^2 ≤ 1 := (div_le_one (sq_pos_of_pos hcp)).2 (by nlinarith)
  have hbnd : b ≤ Real.exp (-(sp-s)) := by
    dsimp [b]
    nlinarith [Real.exp_pos (-(sp-s))]
  exact hbound.trans (mul_le_mul_of_nonneg_right hbnd
    (radial_kernel_nonneg hb (by norm_num : (0 : ℝ)<1) r))

/-- The ACTUAL original normalized double-ball coefficients inherit the
relative decay. V cancels by using the near lower and far upper bound. -/
theorem actual_heat_cross_relative {beta R r0 r1 gap : ℝ} (hb : 0 < beta)
    (hR : 0 < R) (h0 : 2*R < r0) (h1 : 2*R < r1)
    (hsep : r0+2*R ≤ r1-2*R)
    (hgap : gap ≤ heatLength beta (r1-2*R)-heatLength beta (r0+2*R)) :
    packetHeatCross hb (by norm_num : (0 : ℝ)<1) R r1 ≤
      Real.exp (-gap)*packetHeatCross hb (by norm_num : (0 : ℝ)<1) R r0 := by
  have hn := original_sharp_ball_heat_return hb (by norm_num : (0 : ℝ)<1) hR h0
  have hf := original_sharp_ball_heat_return hb (by norm_num : (0 : ℝ)<1) hR h1
  have hk := radial_kernel_relative_decay hb (show 0 ≤ r0+2*R by linarith) hsep
  have he : Real.exp (-(heatLength beta (r1-2*R)-heatLength beta (r0+2*R))) ≤
      Real.exp (-gap) := Real.exp_le_exp.2 (neg_le_neg hgap)
  have hV := (Source.ballVolume_positive hR).le
  have hQ := radial_kernel_nonneg hb (by norm_num : (0 : ℝ)<1) (r0+2*R)
  calc
    _ ≤ Source.ballVolume R*radialKernel beta 1 (r1-2*R) := hf.2.2.2
    _ ≤ Source.ballVolume R*(Real.exp (-gap)*radialKernel beta 1 (r0+2*R)) :=
      mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right he hQ)) hV
    _ = Real.exp (-gap)*(Source.ballVolume R*radialKernel beta 1 (r0+2*R)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn.2.2.1 (Real.exp_pos _).le

theorem heat_length_lower {beta r : ℝ} (hr : 0 ≤ r) : r ≤ heatLength beta r := by
  have h := Real.sq_sqrt (show 0 ≤ beta^2+r^2 by positivity)
  have hn := Real.sqrt_nonneg (beta^2+r^2)
  unfold heatLength
  nlinarith [sq_nonneg beta]

theorem heat_length_upper {beta r : ℝ} (hb : 0 ≤ beta) (hr : 0 ≤ r) :
    heatLength beta r ≤ r+beta := by
  have h := Real.sq_sqrt (show 0 ≤ beta^2+r^2 by positivity)
  have hn := Real.sqrt_nonneg (beta^2+r^2)
  unfold heatLength
  nlinarith [mul_nonneg hb hr]

end SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness
end

/-! P6285: Source intake; consult the ROOT qualification receipt. Full original
choose-square polynomial, with no exchange truncation and no Fock theorem
for a nonunitary heat map. ROOT alone owns compilation. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness
open SixBirdsQGGR.Literature.ActualFreeHeatSource

def chooseSquarePolynomial (N : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N+1), (Nat.choose N k : ℝ)^2 * w^k

def heatOccupationPolynomial (N : ℕ) (a q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N+1), (Nat.choose N k : ℝ)^2 * a^(2*(N-k)) * q^(2*k)

def heatPolynomialDeterminant (N : ℕ) (a q0 q1 q2 : ℝ) : ℝ :=
  heatOccupationPolynomial N a q1 ^ 2 -
    heatOccupationPolynomial N a q2 * heatOccupationPolynomial N a q0

theorem choose_square_nonneg (N : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ chooseSquarePolynomial N w := by
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg hw _))

theorem choose_square_ge_one (N : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    1 ≤ chooseSquarePolynomial N w := by
  have h := Finset.single_le_sum
    (f := fun k => (Nat.choose N k : ℝ)^2 * w^k)
    (fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hw k))
    (show 0 ∈ Finset.range (N+1) by simp)
  simpa [chooseSquarePolynomial] using h

theorem choose_square_linear_lower {N : ℕ} (hN : 1 ≤ N) {w : ℝ} (hw : 0 ≤ w) :
    1 + (N : ℝ)^2*w ≤ chooseSquarePolynomial N w := by
  have hs : Finset.range 2 ⊆ Finset.range (N+1) :=
    Finset.range_mono (by omega)
  have h := Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun k _ _ => mul_nonneg (sq_nonneg (Nat.choose N k : ℝ)) (pow_nonneg hw k))
  simpa [chooseSquarePolynomial, Finset.sum_range_succ] using h

theorem choose_square_coeff_bound (N k : ℕ) :
    (Nat.choose N k : ℝ)^2 ≤ ((N : ℝ)^2)^k := by
  have h : (Nat.choose N k : ℝ) ≤ (N : ℝ)^k := by
    exact_mod_cast Nat.choose_le_pow N k
  calc
    _ ≤ ((N : ℝ)^k)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    _ = _ := by rw [← pow_mul, ← pow_mul]; congr 1; omega

/-- A geometric MAJORANT of the entire finite polynomial, not a truncation. -/
theorem choose_square_geometric_upper (N : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hsmall : (N : ℝ)^2*x < 1) :
    chooseSquarePolynomial N x ≤ 1/(1-(N : ℝ)^2*x) := by
  let z := (N : ℝ)^2*x
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z < 1 := hsmall
  have hsum : chooseSquarePolynomial N x ≤ ∑ k ∈ Finset.range (N+1), z^k := by
    apply Finset.sum_le_sum
    intro k hk
    calc
      _ ≤ ((N : ℝ)^2)^k*x^k :=
        mul_le_mul_of_nonneg_right (choose_square_coeff_bound N k) (pow_nonneg hx k)
      _ = z^k := by dsimp [z]; rw [mul_pow]
  have hg := geom_sum_mul_neg z (N+1)
  have hpow : 0 ≤ z^(N+1) := pow_nonneg hz0 _
  have hgeom : (∑ k ∈ Finset.range (N+1), z^k) ≤ 1/(1-z) := by
    apply (le_div_iff₀ (sub_pos.mpr hz1)).2
    nlinarith
  exact hsum.trans hgeom

theorem inverse_square_small {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1/16) :
    (1/(1-z))^2 ≤ 1+4*z := by
  have hd : 0 < 1-z := by linarith
  rw [div_pow, one_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hd)).2
  have hp : 0 ≤ z*(2-7*z+4*z^2) :=
    mul_nonneg hz (by nlinarith [sq_nonneg z])
  nlinarith

/-- All coefficients and every exchange grade are retained. Unlike the
older remainder estimate, w need not satisfy N²*w small; w<=1 suffices. -/
theorem choose_square_scaled_square_upper (N : ℕ) {w t : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht : 0 ≤ t)
    (hsmall : (N : ℝ)^2*t ≤ 1/16) :
    chooseSquarePolynomial N (t*w)^2 ≤ 1+4*(N : ℝ)^2*t*w := by
  let z := (N : ℝ)^2*(t*w)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : z ≤ 1/16 := by
    dsimp [z]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (N : ℝ)) ht) (sub_nonneg.mpr hw1)]
  have hu := choose_square_geometric_upper N (mul_nonneg ht hw0)
    (show (N : ℝ)^2*(t*w) < 1 by change z < 1; linarith)
  have hp := choose_square_nonneg N (mul_nonneg ht hw0)
  have hi : 0 ≤ 1/(1-z) := one_div_nonneg.mpr (by linarith)
  have hs : chooseSquarePolynomial N (t*w)^2 ≤ (1/(1-z))^2 := by
    change chooseSquarePolynomial N (t*w) ≤ 1/(1-z) at hu
    exact pow_le_pow_left₀ hp hu 2
  have hb := inverse_square_small hz0 hz1
  dsimp [z] at hs hb
  nlinarith

theorem full_polynomial_strict_comparison {N : ℕ} (hN : 1 ≤ N)
    {w t y : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (ht : 0 ≤ t)
    (ht1 : t ≤ 1/8) (hsmall : (N : ℝ)^2*t ≤ 1/16) (hy : 0 ≤ y) :
    chooseSquarePolynomial N (t*w)^2 -
      chooseSquarePolynomial N y * chooseSquarePolynomial N w < 0 := by
  have hu := choose_square_scaled_square_upper N hw0.le hw1 ht hsmall
  have hl := choose_square_linear_lower hN hw0.le
  have hf := choose_square_ge_one N hy
  have hp := choose_square_ge_one N hw0.le
  have hp0 := choose_square_nonneg N hw0.le
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnw : 0 < (N : ℝ)^2*w := mul_pos (sq_pos_of_pos hn) hw0
  have htw : 4*(N : ℝ)^2*t*w ≤ ((N : ℝ)^2*w)/2 := by
    nlinarith [mul_nonneg (hnw.le) (show 0 ≤ 1/2-4*t by linarith)]
  have hm := mul_le_mul_of_nonneg_right hf hp0
  nlinarith

theorem heat_polynomial_factor (N : ℕ) {a : ℝ} (ha : a ≠ 0) (q : ℝ) :
    heatOccupationPolynomial N a q = a^(2*N)*chooseSquarePolynomial N ((q/a)^2) := by
  unfold heatOccupationPolynomial chooseSquarePolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by have h := Finset.mem_range.mp hk; omega
  have he : 2*N = 2*(N-k)+2*k := by omega
  have hp : a^(2*N) = a^(2*(N-k))*a^(2*k) := by rw [he, pow_add]
  have hq : ((q/a)^2)^k = q^(2*k)/a^(2*k) := by rw [← pow_mul, div_pow]
  rw [hp, hq]
  field_simp [ha]
  <;> ring

theorem heat_determinant_factor (N : ℕ) {a : ℝ} (ha : a ≠ 0) (q0 q1 q2 : ℝ) :
    heatPolynomialDeterminant N a q0 q1 q2 =
      a^(4*N) * (chooseSquarePolynomial N ((q1/a)^2)^2 -
        chooseSquarePolynomial N ((q2/a)^2)*chooseSquarePolynomial N ((q0/a)^2)) := by
  simp only [heatPolynomialDeterminant, heat_polynomial_factor N ha]
  have hp : a^(4*N) = (a^(2*N))^2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hp]
  ring

/-- This algebra is applied to earned actual heat coefficients below. The
inequalities here are ordinary reusable scalar applicability, not a target
record or an asserted physical Gram package. -/
theorem heat_determinant_negative_of_relative_bound {N : ℕ} (hN : 1 ≤ N)
    {a q0 q1 q2 rho : ℝ} (ha : 0 < a) (hq0 : 0 < q0) (hq0a : q0 ≤ a)
    (hq1 : 0 ≤ q1) (hrho : 0 ≤ rho) (hrel : q1 ≤ rho*q0)
    (hrhosq : rho^2 ≤ 1/8) (hsmall : (N : ℝ)^2*rho^2 ≤ 1/16) :
    heatPolynomialDeterminant N a q0 q1 q2 < 0 := by
  let w := (q0/a)^2
  let t := (q1/q0)^2
  let y := (q2/a)^2
  have hw0 : 0 < w := sq_pos_of_pos (div_pos hq0 ha)
  have hw1 : w ≤ 1 := by
    have h := (div_le_one ha).2 hq0a
    dsimp [w]
    exact pow_le_one₀ (div_nonneg hq0.le ha.le) h
  have ht0 : 0 ≤ t := sq_nonneg _
  have hqdiv : q1/q0 ≤ rho := (div_le_iff₀ hq0).2 hrel
  have htR : t ≤ rho^2 := by
    dsimp [t]
    exact pow_le_pow_left₀ (div_nonneg hq1 hq0.le) hqdiv 2
  have hsmallt : (N : ℝ)^2*t ≤ 1/16 :=
    (mul_le_mul_of_nonneg_left htR (sq_nonneg _)).trans hsmall
  have hpoly := full_polynomial_strict_comparison hN hw0 hw1 ht0
    (htR.trans hrhosq) hsmallt (show 0 ≤ y from sq_nonneg _)
  have he : (q1/a)^2 = t*w := by
    dsimp [t, w]
    field_simp [hq0.ne', ha.ne'] <;> ring
  rw [heat_determinant_factor N ha.ne', he]
  exact mul_neg_of_pos_of_neg (pow_pos ha _) hpoly

theorem heat_polynomial_N_zero (a q : ℝ) : heatOccupationPolynomial 0 a q = 1 := by
  simp [heatOccupationPolynomial]

theorem heat_polynomial_N_one (a q : ℝ) : heatOccupationPolynomial 1 a q = a^2+q^2 := by
  simp [heatOccupationPolynomial, Finset.sum_range_succ]

theorem heat_determinant_N_zero (a q0 q1 q2 : ℝ) :
    heatPolynomialDeterminant 0 a q0 q1 q2 = 0 := by
  simp [heatPolynomialDeterminant, heat_polynomial_N_zero]

theorem heat_determinant_N_one (a q0 q1 q2 : ℝ) :
    heatPolynomialDeterminant 1 a q0 q1 q2 =
      a^2*(2*q1^2-q0^2-q2^2)+q1^4-q0^2*q2^2 := by
  simp only [heatPolynomialDeterminant, heat_polynomial_N_one]
  ring

end SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness
end

/-! P6285 actual original gamma1 heat determinant. Source intake; consult the ROOT qualification receipt. Heat polynomial is the continuation candidate of the
accepted actual real source coefficient; no unitary Fock theorem is applied
to heat. Complex analytic/real boundary identification belongs to P6286. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Real
namespace SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness
open SixBirdsQGGR.Literature.ActualFreeHeatSource

def actualHeatSeparation {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  heatOccupationPolynomial N (heatDiagonal hb hg R) (packetHeatCross hb hg R r)

def actualHeatDeterminant {beta gamma : ℝ} (hb : 0 < beta) (hg : 0 < gamma)
    (R : ℝ) (N : ℕ) (Delta d : ℝ) : ℝ :=
  actualHeatSeparation hb hg R N (Delta+d)^2 -
    actualHeatSeparation hb hg R N (2*Delta+d)*actualHeatSeparation hb hg R N d

theorem witness_geometric_gap {K : ℝ} (hK : 4 ≤ K) :
    K^6/2 ≤ K^6-4*K^4-1/K := by
  have hk0 : 0 < K := by linarith
  have hk2 : 16 ≤ K^2 := by nlinarith
  have hR : 1 ≤ K^4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤4) hK 4
    norm_num at h
    linarith
  have hDelta : 16*K^4 ≤ K^6 := by
    have h := mul_le_mul_of_nonneg_right hk2 (pow_nonneg hk0.le 4)
    nlinarith [show K^2*K^4=K^6 by ring]
  have hb : 1/K ≤ 1 := (div_le_one hk0).2 (by linarith)
  nlinarith

theorem witness_mid_length_gap {K : ℝ} (hK : 4 ≤ K) :
    K^6/2 ≤ heatLength (1/K) (K^6+K^5-2*K^4) -
      heatLength (1/K) (K^5+2*K^4) := by
  have hk0 : 0 < K := by linarith
  have hR : 0 < K^4 := pow_pos hk0 4
  have hd : 2*K^4 < K^5 := by
    have h := mul_lt_mul_of_pos_right (show 2 < K by linarith) hR
    nlinarith [show K*K^4=K^5 by ring]
  have hl := heat_length_lower (beta := 1/K)
    (show 0 ≤ K^6+K^5-2*K^4 by nlinarith [pow_nonneg hk0.le 6])
  have hu := heat_length_upper (one_div_pos.mpr hk0).le (show 0 ≤ K^5+2*K^4 by positivity)
  have hg := witness_geometric_gap hK
  linarith

theorem witness_rho_square (K : ℝ) : (Real.exp (-K^6/2))^2 = Real.exp (-K^6) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem witness_polynomial_budget {N : ℕ} (hN : 1 ≤ N) {K : ℝ}
    (hK : 1000*((N : ℝ)+1) ≤ K) :
    (Real.exp (-K^6/2))^2 ≤ 1/8 ∧
      (N : ℝ)^2*(Real.exp (-K^6/2))^2 ≤ 1/16 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk1 : 1 ≤ K := by linarith
  have hkN : 4*(N : ℝ) ≤ K := by linarith
  have hsq : 16*(N : ℝ)^2 ≤ K^2 := by nlinarith
  have hpow : K^2 ≤ K^6 := pow_le_pow_right₀ hk1 (by decide : 2 ≤ 6)
  have hexp : 16*(N : ℝ)^2 ≤ Real.exp (K^6) :=
    (hsq.trans hpow).trans (by linarith [Real.add_one_le_exp (K^6)])
  rw [witness_rho_square, Real.exp_neg, inv_eq_one_div]
  have he := Real.exp_pos (K^6)
  constructor
  · apply (div_le_iff₀ he).2
    nlinarith
  · rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ he).2
    nlinarith

/-- Concrete actual heat witness at EVERY unchanged original N,K. The
redundant positivity proof hK0 is construction data for beta=1/K and follows
immediately from hK; it is not a new physical premise. -/
theorem original_heat_determinant_negative (N : ℕ) (hN : 1 ≤ N)
    (K : ℝ) (hK0 : 0 < K) (hK : 1000*((N : ℝ)+1) ≤ K) :
    actualHeatDeterminant (one_div_pos.mpr hK0) (by norm_num : (0 : ℝ)<1)
      (K^4) N (K^6) (K^5) < 0 := by
  let hb : 0 < 1/K := one_div_pos.mpr hK0
  let hg : (0 : ℝ)<1 := by norm_num
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hk4 : 4 ≤ K := by linarith
  have hR : 0 < K^4 := pow_pos hK0 4
  have hd : 2*K^4 < K^5 := by
    have h := mul_lt_mul_of_pos_right (show 2 < K by linarith) hR
    nlinarith [show K*K^4=K^5 by ring]
  have hmid : 2*K^4 < K^6+K^5 := by nlinarith [pow_pos hK0 6]
  have hsep : K^5+2*K^4 ≤ K^6+K^5-2*K^4 := by
    have hg := witness_geometric_gap hk4
    nlinarith [pow_nonneg hK0.le 6, one_div_pos.mpr hK0]
  have hnear := original_sharp_ball_heat_return hb hg hR hd
  have hmidpos := original_sharp_ball_heat_return hb hg hR hmid
  have hrel := actual_heat_cross_relative hb hR hd hmid hsep (witness_mid_length_gap hk4)
  have hbudget := witness_polynomial_budget hN hK
  simp only [neg_div] at hbudget
  change heatPolynomialDeterminant N (heatDiagonal hb hg (K^4))
    (packetHeatCross hb hg (K^4) (K^5))
    (packetHeatCross hb hg (K^4) (K^6+K^5))
    (packetHeatCross hb hg (K^4) (2*K^6+K^5)) < 0
  exact heat_determinant_negative_of_relative_bound hN (heat_diagonal_pos hb hg hR)
    hnear.2.1 (actual_heat_cross_le_diagonal hb hg _ _) hmidpos.2.1.le
    (Real.exp_pos _).le hrel hbudget.1 hbudget.2

theorem original_heat_determinant_nonzero (N : ℕ) (hN : 1 ≤ N)
    (K : ℝ) (hK0 : 0 < K) (hK : 1000*((N : ℝ)+1) ≤ K) :
    actualHeatDeterminant (one_div_pos.mpr hK0) (by norm_num : (0 : ℝ)<1)
      (K^4) N (K^6) (K^5) ≠ 0 :=
  ne_of_lt (original_heat_determinant_negative N hN K hK0 hK)

end SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness
end

/-!
P6286 source intake; consult the ROOT qualification receipt. ROOT owns compilation/axiom qualification.
The heat import is accepted P6281; scaling is accepted P6280. Both are reused.
An actual sharp-source scalar integral, not an entire unbounded-generator action.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set Filter MeasureTheory Metric
open scoped Topology InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeReadoutWitness.ComplexSource
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.SourceModeFockIsometry
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
open SixBirdsQGGR.Literature.ActualFreePhysicalScaling
open SixBirdsQGGR.Literature.ActualFreeHeatSource
open SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness

def upper : Set ℂ := {z | 0<z.im}
def closedUpper : Set ℂ := {z | 0≤z.im}

def complexPhase (gamma : ℝ) (z : ℂ) (xi : Kernel.E) : ℂ :=
  Complex.exp ((z*(Kernel.massiveFrequency gamma xi:ℂ))*I)

theorem frequency_nonnegative (gamma : ℝ) (xi : Kernel.E) :
    0≤Kernel.massiveFrequency gamma xi := Real.sqrt_nonneg _

theorem complex_phase_norm (gamma : ℝ) (z : ℂ) (xi : Kernel.E) :
    ‖complexPhase gamma z xi‖=Real.exp (-z.im*Kernel.massiveFrequency gamma xi) := by
  rw [complexPhase,Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,I_re,I_im]
  ring

theorem complex_phase_bound (gamma : ℝ) {z : ℂ} (hz : z ∈ closedUpper) (xi : Kernel.E) :
    ‖complexPhase gamma z xi‖≤1 := by
  rw [complex_phase_norm]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (frequency_nonnegative gamma xi)

theorem complex_phase_continuous_spectral (gamma : ℝ) (z : ℂ) :
    Continuous (complexPhase gamma z) := by
  have h := Kernel.continuous_massiveFrequency gamma
  unfold complexPhase
  fun_prop

theorem complex_phase_continuous_parameter (gamma : ℝ) (xi : Kernel.E) :
    Continuous (fun z : ℂ =>complexPhase gamma z xi) := by
  unfold complexPhase
  fun_prop

theorem complex_phase_real (gamma theta : ℝ) (xi : Kernel.E) :
    complexPhase gamma (theta:ℂ) xi=freePhase gamma theta xi := by
  unfold complexPhase freePhase
  congr 1
  push_cast <;> ring

theorem complex_phase_heat (gamma beta : ℝ) (xi : Kernel.E) :
    complexPhase gamma ((beta:ℂ)*I) xi=(heatMultiplier beta gamma xi:ℂ) := by
  have he : (((beta:ℂ)*I)*(Kernel.massiveFrequency gamma xi:ℂ))*I=
      ((-beta*Kernel.massiveFrequency gamma xi:ℝ):ℂ) := by
    calc
      _ = ((beta:ℂ)*(Kernel.massiveFrequency gamma xi:ℂ))*(I*I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast <;> ring
  change Complex.exp ((((beta:ℂ)*I)*(Kernel.massiveFrequency gamma xi:ℂ))*I)=
    (Real.exp (-beta*Kernel.massiveFrequency gamma xi):ℂ)
  rw [he]
  exact (Complex.ofReal_exp (-beta*Kernel.massiveFrequency gamma xi)).symm

/-- Ordinary ACTUAL sharp-source density; integrability comes from the
accepted L2 Plancherel pairing, without any first energy moment premise. -/
def kernelIntegrand (gamma R : ℝ) (A B : Source.Space) (z : ℂ) (xi : Kernel.E) : ℂ :=
  complexPhase gamma z xi*packetPairDensity R A B xi

def complexKernel (gamma R : ℝ) (A B : Source.Space) (z : ℂ) : ℂ :=
  ∫ xi,kernelIntegrand gamma R A B z xi

theorem integrand_measurable (gamma R : ℝ) (A B : Source.Space) (z : ℂ) :
    AEStronglyMeasurable (kernelIntegrand gamma R A B z) volume :=
  (complex_phase_continuous_spectral gamma z).aestronglyMeasurable.mul
    (packet_pair_density_integrable R A B).aestronglyMeasurable

theorem integrand_norm_bound (gamma R : ℝ) (A B : Source.Space)
    {z : ℂ} (hz : z ∈ closedUpper) (xi : Kernel.E) :
    ‖kernelIntegrand gamma R A B z xi‖≤‖packetPairDensity R A B xi‖ := by
  rw [kernelIntegrand,norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (complex_phase_bound gamma hz xi) (norm_nonneg (packetPairDensity R A B xi))

theorem kernel_integrand_integrable (gamma R : ℝ) (A B : Source.Space)
    {z : ℂ} (hz : z ∈ closedUpper) : Integrable (kernelIntegrand gamma R A B z) volume :=
  (packet_pair_density_integrable R A B).norm.mono' (integrand_measurable gamma R A B z)
    (ae_of_all _ (integrand_norm_bound gamma R A B hz))

/-- Domination by the SAME L1 sharp-source Fourier density proves
continuity through EVERY real boundary point; no boundary derivative used. -/
theorem complex_kernel_continuous_closed (gamma R : ℝ) (A B : Source.Space) :
    ContinuousOn (complexKernel gamma R A B) closedUpper := by
  apply continuousOn_of_dominated (bound:=fun xi =>‖packetPairDensity R A B xi‖)
  · intro z hz
    exact integrand_measurable gamma R A B z
  · intro z hz
    exact ae_of_all _ (integrand_norm_bound gamma R A B hz)
  · exact (packet_pair_density_integrable R A B).norm
  · exact ae_of_all _ fun xi =>
      ((complex_phase_continuous_parameter gamma xi).mul continuous_const).continuousOn

/-- Interior derivative budget: the exponential supplies the energy
factor missing from the sharp packet's unweighted L1 density. -/
theorem energy_exp_budget {delta eta E : ℝ} (hdelta : 0<delta) (heta : delta≤eta) (hE : 0≤E) :
    E*Real.exp (-eta*E)≤1/delta := by
  have h₁ : E*Real.exp (-eta*E)≤E*Real.exp (-delta*E) := by
    apply mul_le_mul_of_nonneg_left _ hE
    apply Real.exp_le_exp.mpr
    nlinarith
  have h₂ : (delta*E)*Real.exp (-delta*E)≤1 := by
    simpa only [neg_mul] using (Real.mul_exp_neg_le_exp_neg_one (delta*E)).trans
      (Real.exp_le_one_iff.mpr (by norm_num))
  apply h₁.trans
  apply (le_div_iff₀ hdelta).mpr
  nlinarith

def kernelDerivative (gamma R : ℝ) (A B : Source.Space) (z : ℂ) (xi : Kernel.E) : ℂ :=
  complexPhase gamma z xi*((Kernel.massiveFrequency gamma xi:ℂ)*I)*packetPairDensity R A B xi

theorem kernel_integrand_has_deriv (gamma R : ℝ) (A B : Source.Space) (z : ℂ) (xi : Kernel.E) :
    HasDerivAt (fun w : ℂ =>kernelIntegrand gamma R A B w xi)
      (kernelDerivative gamma R A B z xi) z := by
  simpa only [kernelIntegrand,complexPhase,kernelDerivative,one_mul] using
    ((((hasDerivAt_id z).mul_const (Kernel.massiveFrequency gamma xi:ℂ)).mul_const I).cexp.mul_const
      (packetPairDensity R A B xi))

theorem kernel_derivative_measurable (gamma R : ℝ) (A B : Source.Space) (z : ℂ) :
    AEStronglyMeasurable (kernelDerivative gamma R A B z) volume := by
  have hfreq := Kernel.continuous_massiveFrequency gamma
  have hp := complex_phase_continuous_spectral gamma z
  have hm : Continuous (fun xi : Kernel.E =>complexPhase gamma z xi*
      ((Kernel.massiveFrequency gamma xi:ℂ)*I)) := by fun_prop
  exact hm.aestronglyMeasurable.mul (packet_pair_density_integrable R A B).aestronglyMeasurable

theorem kernel_derivative_bound (gamma R : ℝ) (A B : Source.Space)
    {delta : ℝ} (hdelta : 0<delta) {z : ℂ} (hz : delta≤z.im) (xi : Kernel.E) :
    ‖kernelDerivative gamma R A B z xi‖≤(1/delta)*‖packetPairDensity R A B xi‖ := by
  have hE := frequency_nonnegative gamma xi
  have hb := energy_exp_budget hdelta hz hE
  calc
    _ = (Kernel.massiveFrequency gamma xi*Real.exp (-z.im*Kernel.massiveFrequency gamma xi))*
        ‖packetPairDensity R A B xi‖ := by
      rw [kernelDerivative,norm_mul,norm_mul,norm_mul,complex_phase_norm,Complex.norm_real,
        Real.norm_of_nonneg hE,norm_I,mul_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- This is a genuine dominated COMPLEX derivative theorem on an
interior neighborhood uniform in xi, not a pointwise formal differentiation. -/
theorem complex_kernel_has_deriv (gamma R : ℝ) (A B : Source.Space)
    {z : ℂ} (hz : z ∈ upper) :
    HasDerivAt (complexKernel gamma R A B)
      (∫ xi,kernelDerivative gamma R A B z xi) z := by
  let delta : ℝ := z.im/2
  have hdelta : 0<delta := by dsimp [delta]; exact half_pos hz
  let s : Set ℂ := {w | delta<w.im}
  have hs : s ∈ 𝓝 z := (isOpen_lt continuous_const continuous_im).mem_nhds (by
    change delta<z.im
    dsimp [delta]
    linarith [show 0<z.im from hz])
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜:=ℂ)
    (F:=kernelIntegrand gamma R A B) (F':=kernelDerivative gamma R A B)
    (bound:=fun xi =>(1/delta)*‖packetPairDensity R A B xi‖) hs
    (Eventually.of_forall (integrand_measurable gamma R A B))
    (kernel_integrand_integrable gamma R A B (show 0 ≤ z.im from (show 0 < z.im from hz).le))
    (kernel_derivative_measurable gamma R A B z)
    (ae_of_all _ fun xi w hw =>kernel_derivative_bound gamma R A B hdelta hw.le xi)
    ((packet_pair_density_integrable R A B).norm.const_mul (1/delta))
    (ae_of_all _ fun xi w hw =>kernel_integrand_has_deriv gamma R A B w xi)
  exact h.2

theorem complex_kernel_holomorphic (gamma R : ℝ) (A B : Source.Space) :
    DifferentiableOn ℂ (complexKernel gamma R A B) upper :=
  fun z hz =>(complex_kernel_has_deriv gamma R A B hz).differentiableAt.differentiableWithinAt

/-- Real trace is the SAME actual sharp-source free matrix element,
with the accepted +i sign, bra A/ket B orientation and Fourier2pi. -/
theorem complex_kernel_real_trace (gamma R theta : ℝ) (A B : Source.Space) :
    complexKernel gamma R A B (theta:ℂ)=packetKernel gamma theta R A B := by
  change (∫ xi,kernelIntegrand gamma R A B (theta:ℂ) xi)=
    inner ℂ (Source.packet R A) (freeUnitary gamma theta (Source.packet R B))
  rw [actual_free_pairing]
  apply integral_congr_ae
  filter_upwards [packet_transform_ae R A,packet_transform_ae R B] with xi hA hB
  simp only [kernelIntegrand,complex_phase_real,packetPairDensity,RCLike.inner_apply',
    ← Complex.star_def,hA,hB]

/-- Heat trace is the independently constructed ACTUAL L2 heat source
coefficient; no coordinate formula or desired analytic trace is assumed. -/
theorem complex_kernel_heat_trace {beta gamma : ℝ} (hb : 0<beta) (hg : 0<gamma)
    (R : ℝ) (A B : Source.Space) :
    complexKernel gamma R A B ((beta:ℂ)*I)=sourceHeatCoefficient hb hg R A B := by
  rw [complexKernel,source_heat_spectral]
  apply integral_congr_ae
  exact ae_of_all _ fun xi =>by rw [kernelIntegrand,complex_phase_heat]

/-- Finite analytic continuation of the ACTUAL full source-Fock C_N.
Only real traces are identified with the genuine unitary/Fock amplitude;
no fictitious entire complex-time generator or Fock action is defined. -/
def complexPairCoefficient (gamma R : ℝ) (N : ℕ) (A B : Source.Space) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N+1),(Nat.choose N k:ℂ)^2*
    complexKernel gamma R 0 0 z^(2*(N-k))*complexKernel gamma R 0 (B-A) z^(2*k)

def complexSeparation (gamma R : ℝ) (N : ℕ) (r : ℝ) (z : ℂ) : ℂ :=
  complexPairCoefficient gamma R N 0 (Counterexample.axis r) z

theorem complex_pair_continuous_closed (gamma R : ℝ) (N : ℕ) (A B : Source.Space) :
    ContinuousOn (complexPairCoefficient gamma R N A B) closedUpper := by
  apply continuousOn_finset_sum
  intro k hk
  exact (continuousOn_const.mul ((complex_kernel_continuous_closed gamma R 0 0).pow _)).mul
    ((complex_kernel_continuous_closed gamma R 0 (B-A)).pow _)

theorem complex_pair_holomorphic (gamma R : ℝ) (N : ℕ) (A B : Source.Space) :
    DifferentiableOn ℂ (complexPairCoefficient gamma R N A B) upper := by
  apply DifferentiableOn.fun_sum
  intro k hk
  exact ((differentiableOn_const ((Nat.choose N k:ℂ)^2)).mul ((complex_kernel_holomorphic gamma R 0 0).pow _)).mul
    ((complex_kernel_holomorphic gamma R 0 (B-A)).pow _)

theorem complex_pair_real_trace (gamma R theta : ℝ) (N : ℕ) (A B : Source.Space) :
    complexPairCoefficient gamma R N A B (theta:ℂ)=pairCoefficient gamma theta R N A B := by
  rw [actual_pair_coefficient_polynomial]
  unfold complexPairCoefficient
  simp_rw [complex_kernel_real_trace]
  rfl

theorem complex_pair_actual_source_trace {R : ℝ} (hR : 0<R)
    (gamma theta : ℝ) (N : ℕ) (A B : Source.Space) (hsep : 2*R<dist A B) :
    complexPairCoefficient gamma R N A B (theta:ℂ)=
      inner ℂ (sourceIsometry A B hR hsep (ActualOccupationWickReturn.hket N N))
        (gravityOffW gamma theta
          (sourceIsometry A B hR hsep (ActualOccupationWickReturn.hket N N))) := by
  rw [complex_pair_real_trace,actual_pair_source_matrix]

theorem complex_separation_real_trace (gamma R theta r : ℝ) (N : ℕ) :
    complexSeparation gamma R N r (theta:ℂ)=separationCoefficient gamma theta R N r := by
  exact complex_pair_real_trace gamma R theta N 0 (Counterexample.axis r)

theorem complex_pair_heat_trace {beta gamma : ℝ} (hb : 0<beta) (hg : 0<gamma)
    (R : ℝ) (N : ℕ) (A B : Source.Space) :
    complexPairCoefficient gamma R N A B ((beta:ℂ)*I)=
      ∑ k ∈ Finset.range (N+1),(Nat.choose N k:ℂ)^2*
        sourceHeatCoefficient hb hg R 0 0^(2*(N-k))*
        sourceHeatCoefficient hb hg R 0 (B-A)^(2*k) := by
  unfold complexPairCoefficient
  simp_rw [complex_kernel_heat_trace hb hg]

def complexBranch (gamma R : ℝ) (N : ℕ) (Delta d : ℝ) (z : ℂ) (branch : Branch) : ℂ :=
  complexSeparation gamma R N (sourceSeparation Delta d branch) z

def complexDeterminant (gamma R : ℝ) (N : ℕ) (Delta d : ℝ) (z : ℂ) : ℂ :=
  coefficientDet (complexBranch gamma R N Delta d z)

theorem complex_branch_real_trace (gamma R theta : ℝ) (N : ℕ) (Delta d : ℝ) (branch : Branch) :
    complexBranch gamma R N Delta d (theta:ℂ) branch=
      actualBranchCoefficient gamma theta R N Delta d branch := by
  rw [complexBranch,complex_separation_real_trace,actual_branch_separation_return]

theorem complex_determinant_original_geometry (gamma R : ℝ) (N : ℕ) (Delta d : ℝ) (z : ℂ) :
    complexDeterminant gamma R N Delta d z=
      complexSeparation gamma R N (Delta+d) z^2-
        complexSeparation gamma R N (2*Delta+d) z*complexSeparation gamma R N d z := by
  unfold complexDeterminant coefficientDet complexBranch
  simp only [sourceSeparation,Prod.fst,Prod.snd,ite_true,
    show (1:Fin 2)≠0 by decide,ite_false]
  ring

theorem complex_determinant_continuous_closed (gamma R : ℝ) (N : ℕ) (Delta d : ℝ) :
    ContinuousOn (complexDeterminant gamma R N Delta d) closedUpper := by
  unfold complexDeterminant coefficientDet complexBranch complexSeparation
  exact ((complex_pair_continuous_closed gamma R N _ _).mul
    (complex_pair_continuous_closed gamma R N _ _)).sub
      ((complex_pair_continuous_closed gamma R N _ _).mul
        (complex_pair_continuous_closed gamma R N _ _))

theorem complex_determinant_holomorphic (gamma R : ℝ) (N : ℕ) (Delta d : ℝ) :
    DifferentiableOn ℂ (complexDeterminant gamma R N Delta d) upper := by
  unfold complexDeterminant coefficientDet complexBranch complexSeparation
  exact ((complex_pair_holomorphic gamma R N _ _).mul
    (complex_pair_holomorphic gamma R N _ _)).sub
      ((complex_pair_holomorphic gamma R N _ _).mul
        (complex_pair_holomorphic gamma R N _ _))

theorem complex_determinant_real_trace (gamma R theta : ℝ) (N : ℕ) (Delta d : ℝ) :
    complexDeterminant gamma R N Delta d (theta:ℂ)=
      coefficientDet (actualBranchCoefficient gamma theta R N Delta d) := by
  unfold complexDeterminant coefficientDet
  simp_rw [complex_branch_real_trace]

/-- Actual scalar heat coefficients are REAL for every positive radius,
including the diagonal. This follows from P6281's actual coordinate return,
not from assuming reverse-cross conjugation or a source normalization. -/
theorem source_heat_real {beta gamma R : ℝ} (hb : 0<beta) (hg : 0<gamma) (hR : 0<R)
    (A B : Source.Space) :
    sourceHeatCoefficient hb hg R A B=((sourceHeatCoefficient hb hg R A B).re:ℂ) := by
  rw [actual_source_heat_ball_return hb hg hR]
  rfl

/-- Exact real-coefficient heat polynomial, ready for P6285's independent
nonzero witness. This theorem asserts equality, NEVER nonvanishing. -/
theorem complex_separation_heat_real_polynomial {beta gamma R : ℝ}
    (hb : 0<beta) (hg : 0<gamma) (hR : 0<R) (N : ℕ) (r : ℝ) :
    complexSeparation gamma R N r ((beta:ℂ)*I)=
      ((∑ k ∈ Finset.range (N+1),(Nat.choose N k:ℝ)^2*
        (sourceHeatCoefficient hb hg R 0 0).re^(2*(N-k))*
        packetHeatCross hb hg R r^(2*k):ℝ):ℂ) := by
  rw [complexSeparation,complex_pair_heat_trace hb hg]
  simp only [sub_zero]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [source_heat_real hb hg hR 0 0,source_heat_real hb hg hR 0 (Counterexample.axis r)]
  simp only [packetHeatCross,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_re]

/-- All actual physical masses have this SAME dimensionless boundary
trace, using the now accepted P6280 scaling theorem; no scaling premise. -/
theorem complex_determinant_actual_mass_trace {m rho : ℝ} (hm : 0 < m) (hrho : 0<rho)
    (theta : ℝ) (N : ℕ) (Delta d : ℝ) :
    complexDeterminant 1 rho N Delta d (theta:ℂ)=
      coefficientDet (actualBranchCoefficient m (theta/m) (rho/m) N (Delta/m) (d/m)) := by
  rw [complex_determinant_real_trace,actual_determinant_physical_scaling hm hrho]

/-- At N=0 the analytic continuation is the genuine vacuum coefficient,
so the determinant vanishes; no hidden positive-vacuum claim. -/
theorem complex_pair_vacuum (gamma R : ℝ) (A B : Source.Space) (z : ℂ) :
    complexPairCoefficient gamma R 0 A B z=1 := by
  simp [complexPairCoefficient]

theorem complex_pair_one (gamma R : ℝ) (A B : Source.Space) (z : ℂ) :
    complexPairCoefficient gamma R 1 A B z=
      complexKernel gamma R 0 0 z^2+complexKernel gamma R 0 (B-A) z^2 := by
  simp [complexPairCoefficient,Finset.sum_range_succ]

theorem complex_determinant_vacuum (gamma R Delta d : ℝ) (z : ℂ) :
    complexDeterminant gamma R 0 Delta d z=0 := by
  simp [complexDeterminant,coefficientDet,complexBranch,complexSeparation,complex_pair_vacuum]

end SixBirdsQGGR.Literature.ActualFreeReadoutWitness.ComplexSource
end

/-!
P6286 source intake; consult the ROOT qualification receipt. These are intended canonical imports.
New P6284 combined boundary/ActualConsumer and P6285 heat-witness modules await ROOT
qualification. Only their definitions are needed for the analytic/trace joins.
No negative/nonzero heat theorem is used or assumed by these proofs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set
open scoped Topology BigOperators
namespace SixBirdsQGGR.Literature.ActualFreeReadoutWitness.ComplexSource
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreeSourceSymmetry
open SixBirdsQGGR.Literature.ActualFreeHeatSource
open SixBirdsQGGR.Literature.ActualFreeReadoutWitness.HeatWitness

/-- Exact join with the independently owned actual HEAT polynomial.
No sign, quantitative lower bound or nonzero premise enters this equality. -/
theorem complex_separation_actual_heat_trace {beta gamma R : ℝ}
    (hb : 0<beta) (hg : 0<gamma) (hR : 0<R) (N : ℕ) (r : ℝ) :
    complexSeparation gamma R N r ((beta:ℂ)*I)=(actualHeatSeparation hb hg R N r:ℂ) := by
  simpa only [actualHeatSeparation,heatOccupationPolynomial,heatDiagonal] using
    complex_separation_heat_real_polynomial hb hg hR N r

theorem complex_determinant_actual_heat_trace {beta gamma R : ℝ}
    (hb : 0<beta) (hg : 0<gamma) (hR : 0<R) (N : ℕ) (Delta d : ℝ) :
    complexDeterminant gamma R N Delta d ((beta:ℂ)*I)=
      (actualHeatDeterminant hb hg R N Delta d:ℂ) := by
  rw [complex_determinant_original_geometry]
  simp_rw [complex_separation_actual_heat_trace hb hg hR]
  simp only [actualHeatDeterminant,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_mul]

/-- The three analytic/real-boundary hypotheses formerly supplied to
P6284 are now earned for the SAME actual determinant. The independent
nonzero heat witness is intentionally absent from this construction. -/
theorem actual_source_boundary_applicability (rho Delta d : ℝ) (N : ℕ) (a b : ℝ) :
    ContinuousOn (complexDeterminant 1 rho N Delta d)
      (SixBirdsQGGR.Literature.ActualFreeReadoutWitness.BoundaryZero.upper ∪ Complex.ofReal '' Icc a b) ∧
    DifferentiableOn ℂ (complexDeterminant 1 rho N Delta d)
      SixBirdsQGGR.Literature.ActualFreeReadoutWitness.BoundaryZero.upper ∧
    ∀ theta ∈ Icc a b,complexDeterminant 1 rho N Delta d (theta:ℂ)=
      SixBirdsQGGR.Literature.ActualFreeReadoutWitness.Consumer.actualDet rho Delta d N theta := by
  refine ⟨(complex_determinant_continuous_closed 1 rho N Delta d).mono ?_,
    complex_determinant_holomorphic 1 rho N Delta d,?_⟩
  · intro z hz
    rcases hz with hz | ⟨theta,htheta,rfl⟩
    · exact (show 0 < z.im from hz).le
    · simp [closedUpper]
  · intro theta htheta
    exact complex_determinant_real_trace 1 rho theta N Delta d

/-- Original all-N source family, including N=0/1 algebraically. The
function F is CONSTRUCTED from actual scalar source integrals. Every real
time and EVERY physical mass retain the original determinant trace.
For N>=1,K>=1000(N+1), P6284 can now consume the first three facts and
P6285's independent actual nonzero heat theorem can consume the fourth. -/
theorem p6227_original_analytic_applicability (N : ℕ) {K : ℝ} (hK : 0<K) :
    let F := complexDeterminant 1 (K^4) N (K^6) (K^5)
    ContinuousOn F
      (SixBirdsQGGR.Literature.ActualFreeReadoutWitness.BoundaryZero.upper ∪
        Complex.ofReal '' Icc (3*K^6) (4*K^6)) ∧
    DifferentiableOn ℂ F SixBirdsQGGR.Literature.ActualFreeReadoutWitness.BoundaryZero.upper ∧
    (∀ theta : ℝ,theta ∈ Icc (3*K^6) (4*K^6) → F (theta:ℂ)=
      SixBirdsQGGR.Literature.ActualFreeReadoutWitness.Consumer.actualDet (K^4) (K^6) (K^5) N theta) ∧
    F (((1/K:ℝ):ℂ)*I)=
      (actualHeatDeterminant (one_div_pos.mpr hK) (by norm_num : (0:ℝ)<1)
        (K^4) N (K^6) (K^5):ℂ) ∧
    ∀ m : ℝ,0 < m → ∀ theta : ℝ,F (theta:ℂ)=
      coefficientDet (actualBranchCoefficient m (theta/m) (K^4/m) N (K^6/m) (K^5/m)) := by
  dsimp only
  obtain ⟨hc,hd,htrace⟩ := actual_source_boundary_applicability (K^4) (K^6) (K^5) N
    (3*K^6) (4*K^6)
  refine ⟨hc,hd,htrace,complex_determinant_actual_heat_trace
    (one_div_pos.mpr hK) (by norm_num) (pow_pos hK 4) N (K^6) (K^5),?_⟩
  intro m hm theta
  exact complex_determinant_actual_mass_trace hm (pow_pos hK 4) theta N (K^6) (K^5)

end SixBirdsQGGR.Literature.ActualFreeReadoutWitness.ComplexSource
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Complex Set
open scoped Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.ActualFreeReadoutWitness
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualFreeOccupationReturn
open SixBirdsQGGR.Literature.ActualFreePhysicalScaling
open SixBirdsQGGR.Literature.ActualFreeReadoutWitness.Consumer

/-- Actual original-source witness. The analytic function, every analytic
applicability input, and its nonzero heat value are CONSTRUCTED in this
module; none is supplied as a premise. Same positive success/readout before
EVERY physical mass, with original occupations and closed-support geometry. -/
theorem actual_positive_timelike_readout_all_mass (N : ℕ) (hN : 1 ≤ N)
    {K : ℝ} (hK : 1000*((N:ℝ)+1) ≤ K) :
    ∃ theta ∈ Icc (3*K^6) (4*K^6),0<‖actualDet (K^4) (K^6) (K^5) N theta‖ ∧
      (∀ t ∈ Icc (3*K^6) (4*K^6),
        ‖actualDet (K^4) (K^6) (K^5) N t‖≤‖actualDet (K^4) (K^6) (K^5) N theta‖) ∧
      ∃ epsilon > 0,∃ p > 0,∀ m : ℝ,0 < m →
        conditionalDeterminantReadout (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=epsilon ∧
        successProbability (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N=p ∧
        ‖conditionalSpin (freeUnitary m (theta/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m))
          (originalBranchPairs (K^4/m) (K^6/m) (K^5/m)) N‖=1 ∧
        (∀ branch,Orthonormal ℂ (originalBranchPairs (K^4/m) (K^6/m) (K^5/m) branch)) ∧
        (∀ i j : Fin 4,i≠j → 2*(K^4/m)<
          dist (Counterexample.collinearCenters (K^6/m) (K^5/m) i)
            (Counterexample.collinearCenters (K^6/m) (K^5/m) j)) ∧
        (∀ i j : Fin 4,∀ x y : Source.Space,
          x ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) i) (K^4/m) →
          y ∈ Metric.closedBall (Counterexample.collinearCenters (K^6/m) (K^5/m) j) (K^4/m) →
          dist x y<theta/m) ∧
        m*(K^4/m)=K^4 ∧ (theta/m)/(m*(K^4/m)^2)≤4/K^2 := by
  have hn : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hK0 : 0 < K := by linarith
  let F : ℂ → ℂ := ComplexSource.complexDeterminant 1 (K^4) N (K^6) (K^5)
  obtain ⟨hc,hhol,htrace,hheat,_⟩ :=
    ComplexSource.p6227_original_analytic_applicability N hK0
  have hheatNonzero : F (((1/K:ℝ):ℂ)*I) ≠ 0 := by
    dsimp only [F]
    rw [hheat]
    exact_mod_cast HeatWitness.original_heat_determinant_nonzero N hN K hK0 hK
  exact Consumer.p6227_actual_timelike_all_mass_return N hN hK F hc hhol htrace hheatNonzero

end SixBirdsQGGR.Literature.ActualFreeReadoutWitness
end
