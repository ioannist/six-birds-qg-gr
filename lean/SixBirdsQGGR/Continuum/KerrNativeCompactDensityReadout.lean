import SixBirdsQGGR.Continuum.KerrNativePointwiseDensityReadout
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Data.Finset.Lattice.Fold

/-!
P5777, original V2.C2.JOINT/FAMILY. SOURCE ONLY, UNCOMPILED.
One finite spatial cover and one original-stage cutoff at each accuracy level
earn uniform-on-K actual density return. Local actual region, denominator,
integral and sampler analysis is imported from the FULL P5771 contracts.
The selector is fixed before the original mass stage; no continuity of the
piecewise constant approximant is assumed or inferred. Empty K is lawful.
P5771 canonical acceptance/binding remains a root gate at delivery time.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Classical Topology BigOperators ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeCompactDensityReadout
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection
open C2KerrNativeDensityTransport C2KerrNativeGlobalMeasure C2KerrNativeRegionMass
open C2KerrNativePointwiseDensityReadout

abbrev Coord := C2KerrNativeDensityTransport.Coord
variable (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- Exact specialization of P5771 to ONE accuracy window, including its
ORIGINAL all-tail selected-mass cutoff. No local analysis is reproved. -/
theorem window_at_accuracy (u : Coord) (hu : u ∈ (allChart P a p).target) (k : ℕ) :
    ∃ (A : Set (Attached P)) (d : ℝ) (M : ℕ),
      ((allChart P a p).symm u ∈ A ∧ IsOpen A ∧ MeasurableSet A ∧
        IsCompact (closure A) ∧ nativeVolume P (frontier A) = 0 ∧
        A ⊆ (allChart P a p).source ∧
        coordinateSet P a p A ⊆ ball u (1/((k : ℝ)+1)) ∧
        d = (volume (coordinateSet P a p A)).toReal ∧ 0 < d ∧
        volume (coordinateSet P a p A) < ∞ ∧
        (nativeVolume P A).toReal = ∫ v in coordinateSet P a p A, density P a p v ∧
        (∀ v ∈ coordinateSet P a p A, |density P a p v-density P a p u| < 1/((k : ℝ)+1)) ∧
        |(nativeVolume P A).toReal/d-density P a p u| ≤ 1/((k : ℝ)+1)) ∧
      (∀ n, M ≤ n → |selectedMass P n A-(nativeVolume P A).toReal| < d/((k : ℝ)+1)) := by
  obtain ⟨A,d,M,hregion,_,hcut,_⟩ := pointwise_density_from_original_selected_masses P a p u hu
  exact ⟨A k,d k,M k,hregion k,fun n hn => hcut k n hn⟩

/-- EVERY fixed compact K inside the TRUE chart target receives one spatial
finite-window approximant and one cutoff per accuracy level, serving ALL x∈K
and EVERY later original stage. The final tail is universal, so max-merging
with other earned schedules preserves uniform convergence. -/
theorem compact_density_from_original_selected_masses
    (K : Set Coord) (hK : IsCompact K) (hKT : K ⊆ (allChart P a p).target) :
    ∃ (W : ℕ → K → Set (Attached P)) (D : ℕ → K → ℝ)
      (J : ℕ → Finset K) (N : ℕ → ℕ) (select : ℕ → K → K)
      (F : ℕ → ℕ → Coord → ℝ),
      (∀ k (u : K),
        (allChart P a p).symm u.val ∈ W k u ∧ IsOpen (W k u) ∧ MeasurableSet (W k u) ∧
        IsCompact (closure (W k u)) ∧ nativeVolume P (frontier (W k u)) = 0 ∧
        W k u ⊆ (allChart P a p).source ∧
        coordinateSet P a p (W k u) ⊆ ball u.val (1/((k : ℝ)+1)) ∧
        D k u = (volume (coordinateSet P a p (W k u))).toReal ∧ 0 < D k u ∧
        volume (coordinateSet P a p (W k u)) < ∞ ∧
        (nativeVolume P (W k u)).toReal = ∫ v in coordinateSet P a p (W k u), density P a p v ∧
        (∀ v ∈ coordinateSet P a p (W k u),
          |density P a p v-density P a p u.val| < 1/((k : ℝ)+1)) ∧
        |(nativeVolume P (W k u)).toReal/D k u-density P a p u.val| ≤ 1/((k : ℝ)+1)) ∧
      (∀ k, K ⊆ ⋃ u ∈ J k, coordinateSet P a p (W k u)) ∧
      (∀ k (x : K), select k x ∈ J k ∧ x.val ∈ coordinateSet P a p (W k (select k x))) ∧
      (∀ k n (x : K), F k n x.val =
        selectedMass P n (W k (select k x))/D k (select k x)) ∧
      (∀ k n, (F k n '' K).Finite) ∧
      (∀ k n, N k ≤ n → ∀ x ∈ K,
        |F k n x-density P a p x| ≤ 3/((k : ℝ)+1)) ∧
      (∀ stage : ℕ → ℕ, (∀ k, max k (N k) ≤ stage k) →
        TendstoUniformlyOn (fun k x => F k (stage k) x) (density P a p) atTop K) := by
  classical
  choose W D M hwindow using
    (fun k (u : K) => window_at_accuracy P a p u.val (hKT u.property) k)
  have hregion (k : ℕ) (u : K) := (hwindow k u).1
  have hcut (k : ℕ) (u : K) := (hwindow k u).2
  have hOpen (k : ℕ) (u : K) : IsOpen (coordinateSet P a p (W k u)) :=
    coordinateSet_open P a p (W k u) (hregion k u).2.1
  have hcover (k : ℕ) : K ⊆ ⋃ u : K, coordinateSet P a p (W k u) := by
    intro x hx
    let u : K := ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨u,?_⟩
    exact (mem_coordinateSet P a p (W k u) x).mpr ⟨hKT hx,(hregion k u).1⟩
  have hfinite (k : ℕ) : ∃ J : Finset K, K ⊆ ⋃ u ∈ J, coordinateSet P a p (W k u) :=
    hK.elim_finite_subcover (fun u : K => coordinateSet P a p (W k u)) (hOpen k) (hcover k)
  choose J hJ using hfinite
  have hselect : ∀ k (x : K), ∃ u : K, u ∈ J k ∧ x.val ∈ coordinateSet P a p (W k u) := by
    intro k x
    obtain ⟨u,hu⟩ := mem_iUnion.mp (hJ k x.property)
    obtain ⟨huJ,hxu⟩ := mem_iUnion.mp hu
    exact ⟨u,huJ,hxu⟩
  choose select hs using hselect
  have hsJ (k : ℕ) (x : K) := (hs k x).1
  have hsPoint (k : ℕ) (x : K) := (hs k x).2
  let N : ℕ → ℕ := fun k => (J k).sup (M k)
  have hMN (k : ℕ) (u : K) (hu : u ∈ J k) : M k u ≤ N k := Finset.le_sup hu
  let F : ℕ → ℕ → Coord → ℝ := fun k n x =>
    if hx : x ∈ K then selectedMass P n (W k (select k ⟨x,hx⟩))/D k (select k ⟨x,hx⟩)
    else 0
  have hF (k n : ℕ) (x : K) : F k n x.val =
      selectedMass P n (W k (select k x))/D k (select k x) := by
    simp (config := {congrConsts := false}) only [F,dif_pos x.property]
  have herror (k n : ℕ) (hn : N k ≤ n) (x : K) :
      |F k n x.val-density P a p x.val| ≤ 3/((k : ℝ)+1) := by
    let u := select k x
    obtain ⟨_,_,_,_,_,_,_,_,hd,_,_,hosc,havg⟩ := hregion k u
    have hm := hcut k u n ((hMN k u (hsJ k x)).trans hn)
    have hrel : |selectedMass P n (W k u)/D k u-
        (nativeVolume P (W k u)).toReal/D k u| < 1/((k : ℝ)+1) := by
      rw [← sub_div,abs_div,abs_of_pos hd]
      apply (div_lt_iff₀ hd).mpr
      convert hm using 1 <;> ring
    have hoscx := hosc x.val (hsPoint k x)
    have hrev : |density P a p u.val-density P a p x.val| < 1/((k : ℝ)+1) := by
      rw [abs_sub_comm]
      exact hoscx
    have ht1 := norm_sub_le_norm_sub_add_norm_sub
      (selectedMass P n (W k u)/D k u) ((nativeVolume P (W k u)).toReal/D k u)
      (density P a p x.val)
    have ht2 := norm_sub_le_norm_sub_add_norm_sub
      ((nativeVolume P (W k u)).toReal/D k u) (density P a p u.val) (density P a p x.val)
    simp (config := {congrConsts := false}) only [Real.norm_eq_abs] at ht1 ht2
    rw [hF]
    change |selectedMass P n (W k u)/D k u-density P a p x.val| ≤ 3/((k : ℝ)+1)
    have heq : 3/((k : ℝ)+1) = 3*(1/((k : ℝ)+1)) := by ring
    rw [heq]
    linarith
  refine ⟨W,D,J,N,select,F,hregion,hJ,?_,hF,?_,?_,?_⟩
  · intro k x
    exact ⟨hsJ k x,hsPoint k x⟩
  · intro k n
    let value : K → ℝ := fun u => selectedMass P n (W k u)/D k u
    have hsub : F k n '' K ⊆ value '' (↑(J k) : Set K) := by
      rintro y ⟨x,hx,rfl⟩
      refine ⟨select k ⟨x,hx⟩,hsJ k ⟨x,hx⟩,?_⟩
      exact (hF k n ⟨x,hx⟩).symm
    exact ((J k).finite_toSet.image value).subset hsub
  · intro k n hn x hx
    exact herror k n hn ⟨x,hx⟩
  · intro stage hstage
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hb : Tendsto (fun k : ℕ => 3/((k : ℝ)+1)) atTop (𝓝 0) := by
      have hh := (tendsto_const_nhds (x := (3 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa (config := {congrConsts := false}) only [mul_zero,mul_one_div] using hh
    filter_upwards [hb.eventually (Iio_mem_nhds hε)] with k hk
    intro x hx
    have hh := herror k (stage k) ((le_max_right k (N k)).trans (hstage k)) ⟨x,hx⟩
    have hh' : |density P a p x-F k (stage k) x| < ε := by
      rw [abs_sub_comm]
      exact hh.trans_lt hk
    simpa (config := {congrConsts := false}) only [Real.dist_eq] using hh'

end SixBirdsQGGR.Continuum.C2KerrNativeCompactDensityReadout
end
