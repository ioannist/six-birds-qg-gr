import SixBirdsQGGR.Continuum.KerrNativeRegionMass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
P5771, original V2.C2.JOINT/FAMILY. SOURCE ONLY, UNCOMPILED.
Pointwise ACTUAL chart density from ORIGINAL all-label selected-region masses.
Accepted actual precompact/null-frontier basis regions are refined inside
shrinking genuine chart windows. Their TRUE coordinate Lebesgue volumes are
earned positive/finite and used as denominators. Actual chart integral return,
continuous-density averaging, and relative fixed-region mass cutoffs give the
limit for EVERY supplied stage(k)>=max(k,N(k)). No new observed metric field,
reweighting, proper native metric or candidate-metric compactness is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Classical Topology BigOperators ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativePointwiseDensityReadout
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection
open C2KerrNativeDensityTransport C2KerrNativeGlobalMeasure
open C2KerrNativeNullFrontierBasis C2KerrNativeRegionMass

abbrev Coord := C2KerrNativeDensityTransport.Coord
variable (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- TRUE coordinate Lebesgue volume, not native auxiliary-ball volume and
not a reweighting of original finite source labels. -/
def coordinateDenominator (S : Set (Attached P)) : ℝ :=
  (volume (coordinateSet P a p S)).toReal

/-- The true inverse chart makes the coordinates of ANY native open region
open. No global continuity of the chart outside its source is used. -/
theorem coordinateSet_open (S : Set (Attached P)) (hS : IsOpen S) :
    IsOpen (coordinateSet P a p S) := by
  have heq : coordinateSet P a p S =
      (allChart P a p).target ∩ (allChart P a p).symm ⁻¹' S := by
    ext u
    exact mem_coordinateSet P a p S u
  rw [heq]
  exact (allChart P a p).symm.isOpen_inter_preimage hS

/-- Open nonempty coordinate images have positive TRUE Lebesgue measure;
coordinate boundedness earns finite measure. Only COORDINATE properness is
used, through finite-dimensional compact closed coordinate balls. -/
theorem coordinate_denominator_pos_finite (S : Set (Attached P))
    (hS : IsOpen S) (hne : (coordinateSet P a p S).Nonempty)
    (u0 : Coord) (R : ℝ) (hsub : coordinateSet P a p S ⊆ closedBall u0 R) :
    0 < coordinateDenominator P a p S ∧
      volume (coordinateSet P a p S) < ∞ := by
  have hp : 0 < volume (coordinateSet P a p S) :=
    (coordinateSet_open P a p S hS).measure_pos volume hne
  have hf : volume (coordinateSet P a p S) < ∞ :=
    (measure_mono hsub).trans_lt (isCompact_closedBall u0 R).measure_lt_top
  refine ⟨?_,hf⟩
  change 0 < (volume (coordinateSet P a p S)).toReal
  exact ENNReal.toReal_pos hp.ne' hf.ne

/-- Full actual native chart mass = Bochner integral of ACTUAL density over
the TRUE coordinate region. Integrability and the density-weight substitution
are earned on a compact chart-contained coordinate ball. -/
theorem native_mass_eq_coordinate_integral (S : Set (Attached P))
    (hS : MeasurableSet S) (hsource : S ⊆ (allChart P a p).source)
    (u0 : Coord) (R : ℝ)
    (hball : closedBall u0 R ⊆ (allChart P a p).target)
    (hsub : coordinateSet P a p S ⊆ closedBall u0 R) :
    IntegrableOn (density P a p) (coordinateSet P a p S) volume ∧
      (nativeVolume P S).toReal = ∫ u in coordinateSet P a p S, density P a p u := by
  let T := coordinateSet P a p S
  have hT : MeasurableSet T := coordinateSet_measurable P a p S hS
  have hfin : volume T < ∞ :=
    (measure_mono hsub).trans_lt (isCompact_closedBall u0 R).measure_lt_top
  have hcont : ContinuousOn (density P a p) (closedBall u0 R) := by
    intro u hu
    exact (density_continuousAt P a p u (hball hu)).continuousWithinAt
  have hI : IntegrableOn (density P a p) T volume :=
    hcont.integrableOn_of_subset_isCompact (isCompact_closedBall u0 R) hT hsub hfin.ne
  have hcoord : coordinateMeasure P a p T =
      ∫⁻ u in T, ENNReal.ofReal (density P a p u) := by
    change (volume.withDensity (densityWeight P a p)) T = _
    rw [withDensity_apply _ hT]
    apply setLIntegral_congr_fun hT
    intro u hu
    exact densityWeight_of_mem P a p u (hball (hsub hu))
  have hnative : nativeVolume P S = ∫⁻ u in T, ENNReal.ofReal (density P a p u) :=
    (nativeVolume_apply_within P a p S hS hsource).trans hcoord
  have hnonneg : ∀ u : Coord, 0 ≤ density P a p u := by
    intro u
    change 0 ≤ Real.sqrt _
    exact Real.sqrt_nonneg _
  have hint : (∫ u in T, density P a p u) =
      (∫⁻ u in T, ENNReal.ofReal (density P a p u)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hI.aestronglyMeasurable
  refine ⟨hI,?_⟩
  rw [hnative]
  exact hint.symm

/-- Elementary normalized-average estimate. No differentiation theorem,
shape regularity, coordinate rate or target-average premise is used. -/
theorem normalized_integral_error (T : Set Coord) (f : Coord → ℝ)
    (hfin : volume T < ∞) (hd : 0 < (volume T).toReal)
    (hI : IntegrableOn f T volume) (c b : ℝ)
    (hosc : ∀ u ∈ T, |f u-c| ≤ b) :
    |(∫ u in T, f u)/(volume T).toReal-c| ≤ b := by
  have hcI : IntegrableOn (fun _ : Coord => c) T volume := integrableOn_const hfin.ne
  have heq : (∫ u in T, f u-c) = (∫ u in T, f u)-(volume T).toReal*c := by
    rw [integral_sub hI hcI,setIntegral_const]
    rfl
  have hh := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := T)
    (f := fun u => f u-c) hfin (fun u hu => by
      simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using hosc u hu)
  rw [heq,Real.norm_eq_abs] at hh
  change |(∫ u in T, f u)-(volume T).toReal*c| ≤ b*(volume T).toReal at hh
  have hlo : c-b ≤ (∫ u in T, f u)/(volume T).toReal := by
    apply (le_div_iff₀ hd).mpr
    have := (abs_le.mp hh).1
    nlinarith
  have hhi : (∫ u in T, f u)/(volume T).toReal ≤ c+b := by
    apply (div_le_iff₀ hd).mpr
    have := (abs_le.mp hh).2
    nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Actual earned region for ANY requested positive spatial/oscillation
tolerance. Accepted native good-radius basis refinement pays measurability,
precompact closure and native-null frontier; true chart openness and bounded
coordinate image independently pay the TRUE coordinate denominator. -/
theorem exists_controlled_native_region (u0 : Coord)
    (hu0 : u0 ∈ (allChart P a p).target) (b : ℝ) (hb : 0 < b) :
    ∃ A : Set (Attached P),
      (allChart P a p).symm u0 ∈ A ∧ IsOpen A ∧ MeasurableSet A ∧
      IsCompact (closure A) ∧ nativeVolume P (frontier A) = 0 ∧
      A ⊆ (allChart P a p).source ∧ coordinateSet P a p A ⊆ ball u0 b ∧
      0 < coordinateDenominator P a p A ∧ volume (coordinateSet P a p A) < ∞ ∧
      IntegrableOn (density P a p) (coordinateSet P a p A) volume ∧
      (nativeVolume P A).toReal = ∫ u in coordinateSet P a p A, density P a p u ∧
      (∀ u ∈ coordinateSet P a p A, |density P a p u-density P a p u0| < b) ∧
      |(nativeVolume P A).toReal/coordinateDenominator P a p A-density P a p u0| ≤ b := by
  obtain ⟨R,hR,hRball⟩ := nhds_basis_closedBall.mem_iff.mp
    ((allChart P a p).open_target.mem_nhds hu0)
  have hpre : (density P a p) ⁻¹' ball (density P a p u0) b ∈ 𝓝 u0 :=
    (density_continuousAt P a p u0 hu0).preimage_mem_nhds (ball_mem_nhds _ hb)
  obtain ⟨s,hs,hsball⟩ := Metric.mem_nhds_iff.mp hpre
  let r := min (R/2) (min (b/2) (s/2))
  have hr : 0 < r := lt_min (half_pos hR) (lt_min (half_pos hb) (half_pos hs))
  have hrR : r ≤ R := (min_le_left _ _).trans (half_le_self hR.le)
  have hrb : r ≤ b := (min_le_right _ _).trans
    ((min_le_left _ _).trans (half_le_self hb.le))
  have hrs : r ≤ s := (min_le_right _ _).trans
    ((min_le_right _ _).trans (half_le_self hs.le))
  let U : Set (Attached P) := (allChart P a p).source ∩ (allChart P a p) ⁻¹' ball u0 r
  have hU : IsOpen U := (allChart P a p).isOpen_inter_preimage isOpen_ball
  have hbase : (allChart P a p).symm u0 ∈ U := by
    refine ⟨(allChart P a p).map_target hu0,?_⟩
    change allChart P a p ((allChart P a p).symm u0) ∈ ball u0 r
    rw [(allChart P a p).right_inv hu0]
    exact mem_ball_self hr
  obtain ⟨i,hbaseA,hAU,hcompact,_,_⟩ := precompact_basis_refinement P U hU _ hbase
  let A := basisBall P i
  have hAopen : IsOpen A := basisBall_open P i
  have hAmeas : MeasurableSet A := (basisBall_region_hypotheses P i).1
  have hAnull : nativeVolume P (frontier A) = 0 := (basisBall_region_hypotheses P i).2
  have hAsource : A ⊆ (allChart P a p).source := fun q hq => (hAU hq).1
  have hcoordr : coordinateSet P a p A ⊆ ball u0 r := by
    intro u hu
    obtain ⟨hut,hua⟩ := (mem_coordinateSet P a p A u).mp hu
    have hh : allChart P a p ((allChart P a p).symm u) ∈ ball u0 r := (hAU hua).2
    rwa [(allChart P a p).right_inv hut] at hh
  have hcoordR : coordinateSet P a p A ⊆ closedBall u0 R :=
    hcoordr.trans ((ball_subset_ball hrR).trans ball_subset_closedBall)
  have hcoordb : coordinateSet P a p A ⊆ ball u0 b := hcoordr.trans (ball_subset_ball hrb)
  have hcoordne : (coordinateSet P a p A).Nonempty :=
    ⟨u0,(mem_coordinateSet P a p A u0).mpr ⟨hu0,hbaseA⟩⟩
  obtain ⟨hd,hfin⟩ := coordinate_denominator_pos_finite P a p A hAopen hcoordne u0 R hcoordR
  obtain ⟨hI,hint⟩ := native_mass_eq_coordinate_integral P a p A hAmeas hAsource u0 R hRball hcoordR
  have hosc : ∀ u ∈ coordinateSet P a p A, |density P a p u-density P a p u0| < b := by
    intro u hu
    have hh := hsball ((ball_subset_ball hrs) (hcoordr hu))
    simpa (config := {congrConsts := false}) only [mem_ball,Real.dist_eq] using hh
  refine ⟨A,hbaseA,hAopen,hAmeas,hcompact,hAnull,hAsource,hcoordb,hd,hfin,hI,hint,hosc,?_⟩
  rw [hint]
  change |(∫ u in coordinateSet P a p A, density P a p u)/
    (volume (coordinateSet P a p A)).toReal-density P a p u0| ≤ b
  exact normalized_integral_error _ _ hfin hd hI (density P a p u0) b
    (fun u hu => (hosc u hu).le)

/-- Main constructive ORIGINAL finite-data pointwise density readout.
Every region/denominator/integral/oscillation claim is earned, then the actual
fixed-region selectedMass theorem pays the relative-error cutoffs. The final
limit holds for EVERY supplied tail stage schedule, making later max-merging
with quantum/cone schedules lawful. ALL original labels/zero weights remain. -/
theorem pointwise_density_from_original_selected_masses (u0 : Coord)
    (hu0 : u0 ∈ (allChart P a p).target) :
    ∃ (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (N : ℕ → ℕ),
      (∀ k,
        (allChart P a p).symm u0 ∈ A k ∧ IsOpen (A k) ∧ MeasurableSet (A k) ∧
        IsCompact (closure (A k)) ∧ nativeVolume P (frontier (A k)) = 0 ∧
        A k ⊆ (allChart P a p).source ∧
        coordinateSet P a p (A k) ⊆ ball u0 (1/((k : ℝ)+1)) ∧
        d k = (volume (coordinateSet P a p (A k))).toReal ∧ 0 < d k ∧
        volume (coordinateSet P a p (A k)) < ∞ ∧
        (nativeVolume P (A k)).toReal = ∫ u in coordinateSet P a p (A k), density P a p u ∧
        (∀ u ∈ coordinateSet P a p (A k),
          |density P a p u-density P a p u0| < 1/((k : ℝ)+1)) ∧
        |(nativeVolume P (A k)).toReal/d k-density P a p u0| ≤ 1/((k : ℝ)+1)) ∧
      Tendsto (fun k => (nativeVolume P (A k)).toReal/d k) atTop
        (𝓝 (density P a p u0)) ∧
      (∀ k n, N k ≤ n →
        |selectedMass P n (A k)-(nativeVolume P (A k)).toReal| < d k/((k : ℝ)+1)) ∧
      (∀ stage : ℕ → ℕ, (∀ k, max k (N k) ≤ stage k) →
        Tendsto (fun k => selectedMass P (stage k) (A k)/d k) atTop
          (𝓝 (density P a p u0))) := by
  let b : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hb : ∀ k, 0 < b k := by intro k; dsimp [b]; positivity
  have hb0 : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A hA using (fun k => exists_controlled_native_region P a p u0 hu0 (b k) (hb k))
  let d : ℕ → ℝ := fun k => coordinateDenominator P a p (A k)
  have hd : ∀ k, 0 < d k := by
    intro k
    obtain ⟨_,_,_,_,_,_,_,hk,_,_,_,_,_⟩ := hA k
    exact hk
  have havg : ∀ k, |(nativeVolume P (A k)).toReal/d k-density P a p u0| ≤ b k := by
    intro k
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hk⟩ := hA k
    exact hk
  have hfixed (k : ℕ) : Tendsto (fun n => selectedMass P n (A k)) atTop
      (𝓝 ((nativeVolume P (A k)).toReal)) := by
    obtain ⟨_,_,hs,hc,hnull,_,_,_,_,_,_,_,_⟩ := hA k
    exact region_mass_tendsto P (A k) hs hc hnull
  have hcut (k : ℕ) : ∃ M : ℕ, ∀ n ≥ M,
      |selectedMass P n (A k)-(nativeVolume P (A k)).toReal| < d k*b k := by
    have hevent := (hfixed k).eventually
      (ball_mem_nhds ((nativeVolume P (A k)).toReal) (mul_pos (hd k) (hb k)))
    have hevent' : ∀ᶠ n in atTop,
        |selectedMass P n (A k)-(nativeVolume P (A k)).toReal| < d k*b k := by
      simpa (config := {congrConsts := false}) only [mem_ball,Real.dist_eq] using hevent
    exact eventually_atTop.mp hevent'
  choose N hN using hcut
  refine ⟨A,d,N,?_,?_,?_,?_⟩
  · intro k
    obtain ⟨hbase,ho,hm,hc,hnull,hs,hcoord,hden,hfin,_,hint,hosc,haverage⟩ := hA k
    exact ⟨hbase,ho,hm,hc,hnull,hs,hcoord,rfl,hden,hfin,hint,hosc,haverage⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall (fun k => by simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using havg k)) hb0
  · intro k n hn
    simpa (config := {congrConsts := false}) only [b,div_eq_mul_inv,one_mul] using hN k n hn
  · intro stage hstage
    have herror (k : ℕ) :
        |selectedMass P (stage k) (A k)/d k-density P a p u0| ≤ 2*b k := by
      have hm := hN k (stage k) ((le_max_right k (N k)).trans (hstage k))
      have hrel : |selectedMass P (stage k) (A k)/d k-
          (nativeVolume P (A k)).toReal/d k| < b k := by
        rw [← sub_div,abs_div,abs_of_pos (hd k)]
        apply (div_lt_iff₀ (hd k)).mpr
        nlinarith
      have ht := norm_sub_le_norm_sub_add_norm_sub
        (selectedMass P (stage k) (A k)/d k) ((nativeVolume P (A k)).toReal/d k)
        (density P a p u0)
      simp (config := {congrConsts := false}) only [Real.norm_eq_abs] at ht
      linarith [havg k]
    have htwo : Tendsto (fun k => 2*b k) atTop (𝓝 0) := by
      simpa (config := {congrConsts := false}) only [mul_zero] using tendsto_const_nhds.mul hb0
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
      (Eventually.of_forall (fun k => by simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using herror k)) htwo

end SixBirdsQGGR.Continuum.C2KerrNativePointwiseDensityReadout
end
