import SixBirdsQGGR.Literature.ActualCellSourceReturn
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecificLimits.Basic
import SixBirdsQGGR.Literature.ActualFiniteSourceReadout
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import SixBirdsQGGR.Literature.FiniteExteriorBoxReturn
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Closure
import Mathlib.Topology.ContinuousOn



/-!
Actual arbitrarily small finite source partitions. SOURCE ONLY / UNCOMPILED.
The independent compact-cover law supplies finite distinct sites INSIDE each
original open ball. Ordered nearest-site cells preserve exact pointwise cover
and each contains an open neighborhood of its own site. No null cell is deleted.

This namespace is reserved before the owning build for ROOT's single
ActualNormalizedMeshReturn owner. No result about kernels, readouts, exterior
mesh, full dispersion, or continuum measurement is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped Topology

namespace SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.Geometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualCellSourceReturn

/-- Finite in-ball covering sites. These are geometric inputs constructed from
compactness below, not a partition, a mesh estimate, or the desired readout. -/
structure BallNet (center : Source.Space) (R epsilon : ℝ) where
  count : ℕ
  site : Fin count → Source.Space
  injective : Function.Injective site
  inside : ∀ i, site i ∈ Metric.ball center R
  covers : ∀ x ∈ Metric.ball center R, ∃ i, dist x (site i)  <  epsilon

/-- Applicability of compact finite covering to the actual three-dimensional
source balls. The sites are distinct because they enumerate a finite SET. -/
theorem ballNet_nonempty (center : Source.Space) (R : ℝ) {epsilon : ℝ}
    (he : 0  <  epsilon) : Nonempty (BallNet center R epsilon) := by
  classical
  obtain ⟨t, htball, htfinite, htcover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure
      (Metric.isBounded_ball (x := center) (r := R)).isCompact_closure he
  letI : Fintype t := htfinite.fintype
  let e : t ≃ Fin (Fintype.card t) := Fintype.equivFin t
  refine ⟨⟨Fintype.card t, (fun i => (e.symm i).1), ?_, ?_, ?_⟩⟩
  · intro i k hik
    apply e.symm.injective
    exact Subtype.ext hik
  · intro i
    exact htball (e.symm i).2
  · intro x hx
    rcases Set.mem_iUnion.mp (htcover hx) with ⟨y, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hyt, hxy⟩
    refine ⟨e ⟨y, hyt⟩, ?_⟩
    simpa (config := {congrConsts := false}) only [Equiv.symm_apply_apply, Metric.mem_ball] using hxy

def ballNet (center : Source.Space) (R : ℝ) {epsilon : ℝ}
    (he : 0  <  epsilon) : BallNet center R epsilon :=
  Classical.choice (ballNet_nonempty center R he)

variable {center : Source.Space} {R epsilon : ℝ}

/-- Smallest-index nearest site. All peers satisfy the weak comparison;
strictness against earlier peers is precisely the tie rule. -/
def cell (q : BallNet center R epsilon) (i : Fin q.count) : Set Source.Space :=
  {x | x ∈ Metric.ball center R ∧
    (∀ k, dist x (q.site i) ≤ dist x (q.site k)) ∧
    ∀ k, k  <  i → dist x (q.site i)  <  dist x (q.site k)}

theorem cell_in_ball (q : BallNet center R epsilon) (i : Fin q.count) :
    cell q i ⊆ Metric.ball center R := fun _ hx => hx.1

theorem cell_measurable (q : BallNet center R epsilon) (i : Fin q.count) :
    MeasurableSet (cell q i) := by
  classical
  have hset : cell q i = Metric.ball center R ∩
      ((⋂ k, {x : Source.Space | dist x (q.site i) ≤ dist x (q.site k)}) ∩
        ⋂ k, {x : Source.Space | k  <  i → dist x (q.site i)  <  dist x (q.site k)}) := by
    ext x
    simp (config := {congrConsts := false}) only [cell, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [hset]
  apply measurableSet_ball.inter
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro k
    exact measurableSet_le (continuous_id.dist continuous_const).measurable
      (continuous_id.dist continuous_const).measurable
  · apply MeasurableSet.iInter
    intro k
    by_cases hk : k  <  i
    · simpa (config := {congrConsts := false}) only [hk, true_implies] using
        (measurableSet_lt (continuous_id.dist continuous_const).measurable
          (continuous_id.dist continuous_const).measurable :
          MeasurableSet {x : Source.Space | dist x (q.site i)  <  dist x (q.site k)})
    · simpa (config := {congrConsts := false}) only [hk, false_implies, Set.setOf_true] using
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set Source.Space))

/-- Finite minimization followed by finite minimization of the index constructs
the assignment, including exact distance ties. -/
theorem cell_cover (q : BallNet center R epsilon) (x : Source.Space)
    (hx : x ∈ Metric.ball center R) : ∃ i, x ∈ cell q i := by
  classical
  obtain ⟨i0, hi0⟩ := q.covers x hx
  letI : Nonempty (Fin q.count) := ⟨i0⟩
  obtain ⟨i, hi, hmin⟩ := (Finset.univ : Finset (Fin q.count)).exists_min_image
    (fun k => dist x (q.site k)) Finset.univ_nonempty
  let minimizers : Finset (Fin q.count) :=
    Finset.univ.filter (fun k => dist x (q.site k) = dist x (q.site i))
  have hmi : i ∈ minimizers := by simp (config := {congrConsts := false}) only [minimizers, Finset.mem_filter,
    Finset.mem_univ, true_and]
  obtain ⟨j, hj, hfirst⟩ := minimizers.exists_min_image (fun k => k) ⟨i, hmi⟩
  have heq : dist x (q.site j) = dist x (q.site i) := (Finset.mem_filter.mp hj).2
  have hjmin : ∀ k, dist x (q.site j) ≤ dist x (q.site k) := by
    intro k
    rw [heq]
    exact hmin k (Finset.mem_univ _)
  refine ⟨j, hx, hjmin, ?_⟩
  intro k hkj
  apply lt_of_le_of_ne (hjmin k)
  intro hequal
  have hkm : k ∈ minimizers := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hequal.symm.trans heq⟩
  exact (not_le_of_gt hkj) (hfirst k hkm)

theorem cell_disjoint (q : BallNet center R epsilon) (i k : Fin q.count)
    (hik : i ≠ k) : Disjoint (cell q i) (cell q k) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxk
  rcases lt_or_gt_of_ne hik with hik' | hki'
  · exact (not_lt_of_ge (hxi.2.1 k)) (hxk.2.2 i hik')
  · exact (not_lt_of_ge (hxk.2.1 i)) (hxi.2.2 k hki')

/-- Each selected site owns an actual open neighborhood, stronger than a mere
nonempty cell. Distinctness of the finite sites pays every strict inequality. -/
def strictNeighborhood (q : BallNet center R epsilon) (i : Fin q.count) :
    Set Source.Space :=
  {x | x ∈ Metric.ball center R ∧
    ∀ k, k ≠ i → dist x (q.site i)  <  dist x (q.site k)}

theorem strictNeighborhood_open (q : BallNet center R epsilon) (i : Fin q.count) :
    IsOpen (strictNeighborhood q i) := by
  classical
  have hset : strictNeighborhood q i = Metric.ball center R ∩
      ⋂ k, {x : Source.Space | k ≠ i → dist x (q.site i)  <  dist x (q.site k)} := by
    ext x
    simp (config := {congrConsts := false}) only [strictNeighborhood, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [hset]
  apply Metric.isOpen_ball.inter
  apply isOpen_iInter_of_finite
  intro k
  by_cases hki : k ≠ i
  · have heq : {x : Source.Space | k ≠ i → dist x (q.site i) < dist x (q.site k)}=
        {x : Source.Space | dist x (q.site i) < dist x (q.site k)} := by
      ext x
      exact ⟨fun h => h hki,fun h _ => h⟩
    rw [heq]
    exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  · simpa (config := {congrConsts := false}) only [hki, false_implies, Set.setOf_true] using
      (isOpen_univ : IsOpen (Set.univ : Set Source.Space))

theorem site_mem_strictNeighborhood (q : BallNet center R epsilon)
    (i : Fin q.count) : q.site i ∈ strictNeighborhood q i := by
  refine ⟨q.inside i, ?_⟩
  intro k hki
  rw [dist_self]
  exact dist_pos.mpr (fun heq => hki (q.injective heq).symm)

theorem strictNeighborhood_subset_cell (q : BallNet center R epsilon)
    (i : Fin q.count) : strictNeighborhood q i ⊆ cell q i := by
  intro x hx
  refine ⟨hx.1, ?_, ?_⟩
  · intro k
    by_cases hki : k = i
    · subst k; exact le_rfl
    · exact (hx.2 k hki).le
  · intro k hki
    exact hx.2 k (ne_of_lt hki)

theorem cell_nonzero (q : BallNet center R epsilon) (i : Fin q.count) :
    volume (cell q i) ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (strictNeighborhood_open q i)
    (q.site i) (site_mem_strictNeighborhood q i)
  have hsub : Metric.ball (q.site i) r ⊆ cell q i :=
    hball.trans (strictNeighborhood_subset_cell q i)
  intro hz
  have hmono : volume (Metric.ball (q.site i) r) ≤ volume (cell q i) := measure_mono hsub
  rw [hz] at hmono
  have hballzero : volume (Metric.ball (q.site i) r) = 0 := le_antisymm hmono (zero_le _)
  have hv := Source.actual_ball_volume hr (q.site i)
  rw [measureReal_def, hballzero, ENNReal.toReal_zero] at hv
  have hp := Source.ballVolume_positive hr
  linarith

theorem cell_distance_to_site (q : BallNet center R epsilon)
    (i : Fin q.count) {x : Source.Space} (hx : x ∈ cell q i) :
    dist x (q.site i)  <  epsilon := by
  obtain ⟨k, hk⟩ := q.covers x hx.1
  exact lt_of_le_of_lt (hx.2.1 k) hk

/-- Strict bound is useful for a uniform-continuity modulus stated with ` < `. -/
theorem cell_diameter_lt (q : BallNet center R epsilon) (i : Fin q.count)
    {x y : Source.Space} (hx : x ∈ cell q i) (hy : y ∈ cell q i) :
    dist x y  <  2 * epsilon := by
  have hx' := cell_distance_to_site q i hx
  have hy' := cell_distance_to_site q i hy
  have htriangle := dist_triangle x (q.site i) y
  rw [dist_comm (q.site i) y] at htriangle
  linarith

variable {centers : Fin 4 → Source.Space}

/-- Tag local sites by the original four source labels. Separation is exactly
the original strict ball separation, not a strengthened global hypothesis. -/
def taggedPartition
    (q : ∀ j : Fin 4, BallNet (centers j) R epsilon)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k)) :
    BallPartition R centers (Σ j : Fin 4, Fin (q j).count) where
  cell := fun a => cell (q a.1) a.2
  label := fun a => a.1
  measurable := fun a => cell_measurable (q a.1) a.2
  inBall := fun a => cell_in_ball (q a.1) a.2
  disjoint := by
    intro a b hab
    rcases a with ⟨j, i⟩
    rcases b with ⟨k, l⟩
    by_cases hjk : j = k
    · subst k
      apply cell_disjoint (q j) i l
      intro hil
      exact hab (by cases hil; rfl)
    · have hd : Disjoint (Metric.ball (centers j) R) (Metric.ball (centers k) R) := by
        apply Metric.ball_disjoint_ball
        linarith [hsep j k hjk]
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact Set.disjoint_left.mp hd hx.1 hy.1
  cover := by
    intro j x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := cell_cover (q j) x hx
      exact ⟨⟨j, i⟩, rfl, hi⟩
    · rintro ⟨⟨k, i⟩, hlabel, hx⟩
      change k = j at hlabel
      subst k
      exact hx.1
  nonzero := fun a => cell_nonzero (q a.1) a.2

theorem taggedPartition_diameter_lt
    (q : ∀ j : Fin 4, BallNet (centers j) R epsilon)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (a : Σ j : Fin 4, Fin (q j).count) {x y : Source.Space}
    (hx : x ∈ (taggedPartition q hsep).cell a)
    (hy : y ∈ (taggedPartition q hsep).cell a) : dist x y  <  2 * epsilon :=
  cell_diameter_lt (q a.1) a.2 hx hy

/-- Reindexing changes neither sets nor their geometric content. -/
def reindex {C D : Type} [Fintype C] [Fintype D]
    (p : BallPartition R centers C) (e : D ≃ C) : BallPartition R centers D where
  cell := fun d => p.cell (e d)
  label := fun d => p.label (e d)
  measurable := fun d => p.measurable (e d)
  inBall := fun d => p.inBall (e d)
  disjoint := fun a b hab => p.disjoint (e a) (e b) (fun h => hab (e.injective h))
  cover := by
    intro j x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := (p.cover j x).mp hx
      exact ⟨e.symm c, by simpa (config := {congrConsts := false}) only [Equiv.apply_symm_apply] using hc,
        by simpa (config := {congrConsts := false}) only [Equiv.apply_symm_apply] using hxc⟩
    · rintro ⟨d, hd, hxd⟩
      exact (p.cover j x).mpr ⟨e d, hd, hxd⟩
  nonzero := fun d => p.nonzero (e d)

/-- Main actual construction: for EVERY positive requested scale, a finite
partition of the original source balls with strict same-cell distance bound.
The radius positivity is retained as an original source hypothesis, although
the geometric compact-cover construction also handles empty balls. -/
theorem exists_small_partition_strict (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    {h : ℝ} (hh : 0  <  h) :
    ∃ d : ℕ, ∃ p : BallPartition R centers (Fin d),
      ∀ c x, x ∈ p.cell c → ∀ y, y ∈ p.cell c → dist x y  <  h := by
  classical
  let epsilon : ℝ := h / 2
  have he : 0  <  epsilon := half_pos hh
  let q : ∀ j : Fin 4, BallNet (centers j) R epsilon := fun j => ballNet (centers j) R he
  let C := Σ j : Fin 4, Fin (q j).count
  let p : BallPartition R centers C := taggedPartition q hsep
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  refine ⟨Fintype.card C, reindex p e.symm, ?_⟩
  intro c x hx y hy
  have hd := taggedPartition_diameter_lt q hsep (e.symm c) hx hy
  dsimp only [epsilon] at hd
  linarith

theorem exists_small_partition (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    {h : ℝ} (hh : 0  <  h) :
    ∃ d : ℕ, ∃ p : BallPartition R centers (Fin d),
      ∀ c x, x ∈ p.cell c → ∀ y, y ∈ p.cell c → dist x y ≤ h := by
  obtain ⟨d, p, hp⟩ := exists_small_partition_strict hR hsep hh
  exact ⟨d, p, fun c x hx y hy => (hp c x hx y hy).le⟩

def meshScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem meshScale_pos (n : ℕ) : 0  <  meshScale n := by
  unfold meshScale
  positivity

theorem meshScale_tendsto_zero : Filter.Tendsto meshScale Filter.atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def meshCount (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) : ℕ :=
  Classical.choose (exists_small_partition_strict hR hsep (meshScale_pos n))

def meshPartition (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) : BallPartition R centers (Fin (meshCount hR hsep n)) :=
  Classical.choose (Classical.choose_spec
    (exists_small_partition_strict hR hsep (meshScale_pos n)))

theorem meshPartition_diameter_lt (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) (c : Fin (meshCount hR hsep n)) {x y : Source.Space}
    (hx : x ∈ (meshPartition hR hsep n).cell c)
    (hy : y ∈ (meshPartition hR hsep n).cell c) : dist x y  <  meshScale n :=
  Classical.choose_spec (Classical.choose_spec
    (exists_small_partition_strict hR hsep (meshScale_pos n))) c x hx y hy

theorem meshPartition_diameter_le (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) (c : Fin (meshCount hR hsep n)) {x y : Source.Space}
    (hx : x ∈ (meshPartition hR hsep n).cell c)
    (hy : y ∈ (meshPartition hR hsep n).cell c) : dist x y ≤ meshScale n :=
  (meshPartition_diameter_lt hR hsep n c hx hy).le

end SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.Geometry
end



/-! P6331 actual scalar mesh return. SOURCE ONLY until ROOT checks this source.
No desired kernel, averaging estimate or convergence is a structure field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.Scalar
open SixBirdsQGGR.Literature
open FiniteTimeScalarAdapter
open ActualCellSourceReturn ActualJointSourceContraction ActualFiniteSourceReadout

/-- The literal A²-B² formula avoids an unearned branch choice for sqrt. -/
def E (m c v : ℝ) : ℝ := Real.sqrt ((m*c^2+m*v)^2-(-3*m*v)^2)
def Q (m c hbar T v : ℝ) : ℂ :=
  (Real.cos (E m c v*T/hbar):ℂ)+
    (( (m*c^2+m*v)/E m c v*Real.sin (E m c v*T/hbar):ℝ):ℂ)*Complex.I
def K (m c hbar T v : ℝ) : ℂ := (Q m c hbar T v)⁻¹

def stableCell {m c hbar : ℝ} (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar)
    (v : ℝ) (hv : -(c^2)/4 < v) (hv0 : v≤0) : ActualPairOrbit.Cell where
  m := m
  c := c
  hbar := hbar
  Phi := v
  hm := hm
  hc := hc
  hhbar := hhbar
  hweak := hv
  hPhi := hv0

theorem K_eq_multiplier (s : ActualPairOrbit.Cell) (T : ℝ) :
    K s.m s.c s.hbar T s.Phi=ActualPairOrbit.conditionalMultiplier s T := rfl

theorem actualMultiplier_eq_K {d : ℕ} {R G M m c hbar : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers (Fin d))
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4) (i : Fin d) (T : ℝ) :
    ActualPairOrbit.conditionalMultiplier
      (actualSourceCells p hG hM hR hm hc hhbar hw i) T=
      K m c hbar T (cellPotential p G M i) := rfl

theorem norm_K_le_one {m c hbar v : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hv : -(c^2)/4 < v) (hv0 : v≤0) (T : ℝ) :
    ‖K m c hbar T v‖≤1 := by
  let s := stableCell hm hc hhbar v hv hv0
  have hb := ActualPairOrbit.canonical_budget s T
  have hq : 1≤‖ActualPairOrbit.q s T‖ := by
    nlinarith [sq_nonneg ‖ActualPairOrbit.b s T‖,norm_nonneg (ActualPairOrbit.q s T)]
  change ‖(ActualPairOrbit.q s T)⁻¹‖≤1
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hq

theorem continuous_E (m c : ℝ) : Continuous (E m c) := by
  unfold E
  fun_prop

theorem continuousOn_K {m c hbar a : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (ha : a < c^2/4) (T : ℝ) :
    ContinuousOn (K m c hbar T) (Icc (-a) 0) := by
  have he (v : ℝ) (hv : v∈Icc (-a) 0) : E m c v≠0 := by
    exact (ActualPairOrbit.energy_pos (stableCell hm hc hhbar v (by linarith [hv.1]) hv.2)).ne'
  have hangle : Continuous (fun v => E m c v*T/hbar) :=
    ((continuous_E m c).mul continuous_const).div_const hbar
  have hratio : ContinuousOn (fun v => (m*c^2+m*v)/E m c v) (Icc (-a) 0) :=
    (by fun_prop : Continuous (fun v : ℝ => m*c^2+m*v)).continuousOn.div
      (continuous_E m c).continuousOn he
  have hq : ContinuousOn (Q m c hbar T) (Icc (-a) 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_cos.comp hangle).continuousOn).add
      ((Complex.continuous_ofReal.comp_continuousOn
        (hratio.mul (Real.continuous_sin.comp hangle).continuousOn)).mul continuousOn_const)
  exact hq.inv₀ (fun v hv => ActualPairOrbit.q_ne_zero
    (stableCell hm hc hhbar v (by linarith [hv.1]) hv.2) T)

theorem K_uniform_modulus {m c hbar a : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (ha : a < c^2/4) (T epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ delta:ℝ,0 < delta ∧ ∀ v∈Icc (-a) 0,∀ w∈Icc (-a) 0,
      |v-w|≤delta → ‖K m c hbar T v-K m c hbar T w‖≤epsilon := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (continuousOn_K hm hc hhbar ha T)
  obtain ⟨delta,hd,h⟩ := Metric.uniformContinuousOn_iff_le.1 hu epsilon heps
  refine ⟨delta,hd,?_⟩
  intro v hv w hw hvw
  simpa (config := {congrConsts := false}) only [Real.dist_eq,dist_eq_norm] using h v hv w hw hvw

/-- A globally continuous formula for the printed profile, including r=R.
It agrees even for negative r; only nonnegative distances are used physically. -/
theorem sphereProfile_eq_max_min {R : ℝ} (hR : 0 < R) (r : ℝ) :
    Source.sphereProfile R r=
      1/max R r+(R^2-(min R r)^2)/(2*R^3) := by
  by_cases h : r≤R
  · rw [Source.sphereProfile,if_pos h,max_eq_left h,min_eq_right h]
    field_simp [hR.ne']
    <;> ring
  · have hr : R≤r := (lt_of_not_ge h).le
    rw [Source.sphereProfile,if_neg h,max_eq_right hr,min_eq_left hr]
    ring

theorem continuous_sphereProfile {R : ℝ} (hR : 0 < R) : Continuous (Source.sphereProfile R) := by
  have he : Source.sphereProfile R=(fun r : ℝ =>
      1/max R r+(R^2-(min R r)^2)/(2*R^3)) :=
    funext (sphereProfile_eq_max_min hR)
  rw [he]
  exact (continuous_const.div (continuous_const.max continuous_id)
    (fun r => (lt_of_lt_of_le hR (le_max_left R r)).ne')).add
      ((continuous_const.sub ((continuous_const.min continuous_id).pow 2)).div_const _)

theorem continuous_potential {R : ℝ} (hR : 0 < R) (G M : ℝ)
    (centers : Fin 4→Source.Space) : Continuous (Source.potential G M R centers) := by
  unfold Source.potential
  apply continuous_const.mul
  apply continuous_finset_sum
  intro j _
  exact (continuous_sphereProfile hR).comp (continuous_id.dist continuous_const)

def sourceRegion (R : ℝ) (centers : Fin 4→Source.Space) : Set Source.Space :=
  ⋃ j,Metric.closedBall (centers j) R

theorem sourceRegion_compact (R : ℝ) (centers : Fin 4→Source.Space) :
    IsCompact (sourceRegion R centers) := isCompact_iUnion (fun _ => isCompact_closedBall _ _)

theorem cell_in_sourceRegion {C : Type} [Fintype C] {R : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers C) (i : C)
    {x : Source.Space} (hx : x∈p.cell i) : x∈sourceRegion R centers :=
  mem_iUnion.2 ⟨p.label i,Metric.ball_subset_closedBall (p.inBall i hx)⟩

theorem potential_uniform_modulus {R : ℝ} (hR : 0 < R) (G M : ℝ)
    (centers : Fin 4→Source.Space) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ delta:ℝ,0 < delta ∧ ∀ x∈sourceRegion R centers,∀ y∈sourceRegion R centers,
      dist x y≤delta → |Source.potential G M R centers x-Source.potential G M R centers y|≤epsilon := by
  have hu := (sourceRegion_compact R centers).uniformContinuousOn_of_continuous
    (continuous_potential hR G M centers).continuousOn
  simpa (config := {congrConsts := false}) only [Real.dist_eq] using Metric.uniformContinuousOn_iff_le.1 hu epsilon heps

theorem cell_measure_finite {C : Type} [Fintype C] {R : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers C) (i : C) :
    volume (p.cell i) < ⊤ :=
  lt_of_le_of_lt (measure_mono (p.inBall i)) measure_ball_lt_top

/-- The potential modulus is earned before the partition is quantified. -/
theorem actual_average_modulus {G M R : ℝ} {centers : Fin 4→Source.Space}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ h:ℝ,0 < h ∧ ∀ {C : Type} [Fintype C] [DecidableEq C]
      (p : BallPartition R centers C),
      (∀ i,∀ x∈p.cell i,∀ y∈p.cell i,dist x y < h) →
      ∀ i,∀ x∈p.cell i,|cellPotential p G M i-Source.potential G M R centers x|≤epsilon := by
  obtain ⟨h,hh,hmod⟩ := potential_uniform_modulus hR G M centers epsilon heps
  refine ⟨h,hh,?_⟩
  intro C _ _ p hmesh i x hx
  let phi := Source.potential G M R centers
  have hi := actual_potential_integrable p hG hM hR i
  have hc : IntegrableOn (fun _ : Source.Space => phi x) (p.cell i) volume :=
    integrableOn_const (cell_measure_finite p i).ne
  have hid : cellPotential p G M i-phi x=
      (∫ y in p.cell i,phi y-phi x)/cellMass p i := by
    rw [integral_sub hi hc,setIntegral_const]
    change (∫ y in p.cell i,phi y)/cellMass p i-phi x=
      ((∫ y in p.cell i,phi y)-cellMass p i*phi x)/cellMass p i
    field_simp [(cell_mass_pos p i).ne']
    <;> ring
  rw [hid,abs_div,abs_of_pos (cell_mass_pos p i)]
  apply (div_le_iff₀ (cell_mass_pos p i)).2
  have hb := norm_setIntegral_le_of_norm_le_const (cell_measure_finite p i)
    (fun y hy => show ‖phi y-phi x‖≤epsilon from by
      rw [Real.norm_eq_abs]
      exact hmod y (cell_in_sourceRegion p i hy) x (cell_in_sourceRegion p i hx)
        (hmesh i y hy x hx).le)
  simpa (config := {congrConsts := false}) only [Real.norm_eq_abs,cellMass,measureReal_def,mul_comm] using hb

def continuumMoment (G M R : ℝ) (centers : Fin 4→Source.Space)
    (m c hbar T : ℝ) (j : Fin 4) : ℂ :=
  (Source.ballVolume R:ℂ)⁻¹ *
    ∫ x in Metric.ball (centers j) R,K m c hbar T (Source.potential G M R centers x)

theorem potential_in_interval {G M R : ℝ} (centers : Fin 4→Source.Space)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (x : Source.Space) :
    Source.potential G M R centers x∈Icc (-(3*G*M/R)) 0 := by
  refine ⟨?_,Source.potential_nonpositive centers hG hM hR x⟩
  exact (abs_le.1 (Source.potential_abs_upper centers hG hM hR x)).1

theorem average_in_interval {C : Type} [Fintype C] [DecidableEq C]
    {G M R : ℝ} {centers : Fin 4→Source.Space} (p : BallPartition R centers C)
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (i : C) :
    cellPotential p G M i∈Icc (-(3*G*M/R)) 0 := by
  simpa (config := {congrConsts := false}) only [neg_mul,neg_div] using actual_cell_potential_bounds p hG hM hR i

theorem continuous_actual_kernel {G M R m c hbar : ℝ} {centers : Fin 4→Source.Space}
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4) (T : ℝ) :
    Continuous (fun x => K m c hbar T (Source.potential G M R centers x)) :=
  (continuousOn_K hm hc hhbar hw T).comp_continuous
    (continuous_potential hR G M centers) (potential_in_interval centers hG hM hR)

theorem norm_actual_kernel_le_one {G M R m c hbar : ℝ}
    {centers : Fin 4→Source.Space} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4)
    (T : ℝ) (x : Source.Space) :
    ‖K m c hbar T (Source.potential G M R centers x)‖≤1 := by
  have hv := potential_in_interval centers hG hM hR x
  exact norm_K_le_one hm hc hhbar (by linarith [hv.1]) hv.2 T

theorem actual_kernel_integrable {G M R m c hbar : ℝ}
    {centers : Fin 4→Source.Space} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4)
    (T : ℝ) {s : Set Source.Space} (hs : volume s < ⊤) :
    IntegrableOn (fun x => K m c hbar T (Source.potential G M R centers x)) s volume :=
  IntegrableOn.of_bound hs
    (continuous_actual_kernel hG hM hR hm hc hhbar hw T).aestronglyMeasurable.restrict
    1 (ae_of_all _ (norm_actual_kernel_le_one hG hM hR hm hc hhbar hw T))

/-- The squared source coefficient is exactly the physical cell mass / ball volume. -/
theorem sourceWeight_squared {C : Type} [Fintype C] [DecidableEq C] {R : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers C)
    (hR : 0 < R) (j : Fin 4) (i : C) :
    star (sourceWeight p j i)*sourceWeight p j i=
      if p.label i=j then ((cellMass p i/Source.ballVolume R:ℝ):ℂ) else 0 := by
  by_cases hl : p.label i=j
  · simp (config := {congrConsts := false}) only [sourceWeight,if_pos hl]
    rw [show star (((Real.sqrt (cellMass p i)/Real.sqrt (Source.ballVolume R):ℝ):ℂ))=
      (((Real.sqrt (cellMass p i)/Real.sqrt (Source.ballVolume R):ℝ):ℂ)) from Complex.conj_ofReal _]
    have hreal : (Real.sqrt (cellMass p i)/Real.sqrt (Source.ballVolume R))*
        (Real.sqrt (cellMass p i)/Real.sqrt (Source.ballVolume R))=cellMass p i/Source.ballVolume R := by
      rw [← pow_two,div_pow,Real.sq_sqrt (cell_mass_pos p i).le,
        Real.sq_sqrt (Source.ballVolume_positive hR).le]
    exact_mod_cast hreal
  · simp (config := {congrConsts := false}) only [sourceWeight,if_neg hl,star_zero,mul_zero]

/-- Finite disjoint integral decomposition, using the exact original cover.
No a.e. coverage premise is substituted for that cover. -/
theorem ball_integral_decomposition {C : Type} [Fintype C] [DecidableEq C]
    {R : ℝ} {centers : Fin 4→Source.Space} (p : BallPartition R centers C)
    (j : Fin 4) (f : Source.Space→ℂ)
    (hf : ∀ i,IntegrableOn f (p.cell i) volume) :
    (∫ x in Metric.ball (centers j) R,f x)=
      ∑ i,if p.label i=j then ∫ x in p.cell i,f x else 0 := by
  classical
  let s : C→Set Source.Space := fun i => if p.label i=j then p.cell i else ∅
  have he : Metric.ball (centers j) R=⋃ i,s i := by
    ext x
    simp (config := {congrConsts := false}) only [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨i,hi,hx⟩ := (p.cover j x).1 hx
      exact ⟨i,by simpa (config := {congrConsts := false}) only [s,if_pos hi] using hx⟩
    · rintro ⟨i,hx⟩
      by_cases hi : p.label i=j
      · exact (p.cover j x).2 ⟨i,hi,by simpa (config := {congrConsts := false}) only [s,if_pos hi] using hx⟩
      · exact (show False from by simpa (config := {congrConsts := false}) only [s,if_neg hi,mem_empty_iff_false] using hx).elim
  rw [he,integral_iUnion_fintype]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.label i=j <;> simp (config := {congrConsts := false}) only [s,hi,if_true,if_false,setIntegral_empty]
  · intro i
    by_cases hi : p.label i=j <;> simp (config := {congrConsts := false}) only [s,hi,if_true,if_false]
    · exact p.measurable i
    · exact MeasurableSet.empty
  · intro i k hik
    change Disjoint (s i) (s k)
    by_cases hi : p.label i=j <;> by_cases hk : p.label k=j
    · simpa (config := {congrConsts := false}) only [s,if_pos hi,if_pos hk] using p.disjoint i k hik
    all_goals simp (config := {congrConsts := false}) [s,hi,hk]
  · intro i
    by_cases hi : p.label i=j
    · simpa (config := {congrConsts := false}) only [s,if_pos hi] using hf i
    · simp (config := {congrConsts := false}) only [s,if_neg hi,integrableOn_empty]

theorem labelled_mass_sum {C : Type} [Fintype C] [DecidableEq C] {R : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers C) (hR : 0 < R) (j : Fin 4) :
    (∑ i,if p.label i=j then cellMass p i else 0)=Source.ballVolume R := by
  have h := ball_integral_decomposition p j (fun _ => (1:ℂ))
    (fun i => integrableOn_const (cell_measure_finite p i).ne)
  simp (config := {congrConsts := false}) only [setIntegral_const,Complex.real_smul,mul_one] at h
  rw [Source.actual_ball_volume hR] at h
  change (∑ i,if p.label i=j then volume.real (p.cell i) else 0)=Source.ballVolume R
  apply Complex.ofReal_injective
  simpa (config := {congrConsts := false}) only
    [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero] using h.symm

theorem actual_packet_sum {d : ℕ} {G M R m c hbar : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers (Fin d))
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4) (j : Fin 4) (T : ℝ) :
    packetMoment p (actualSourceCells p hG hM hR hm hc hhbar hw) j T=
      (Source.ballVolume R:ℂ)⁻¹ *
        ∑ i,if p.label i=j then (cellMass p i:ℂ)*K m c hbar T (cellPotential p G M i) else 0 := by
  unfold packetMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceWeight_squared p hR,actualMultiplier_eq_K]
  by_cases hi : p.label i=j
  · simp (config := {congrConsts := false}) only [if_pos hi]
    push_cast
    ring
  · simp (config := {congrConsts := false}) only [if_neg hi,zero_mul,mul_zero]

theorem norm_continuumMoment_le_one {G M R m c hbar : ℝ}
    {centers : Fin 4→Source.Space} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4)
    (T : ℝ) (j : Fin 4) : ‖continuumMoment G M R centers m c hbar T j‖≤1 := by
  have hb := norm_setIntegral_le_of_norm_le_const (μ:=(volume : Measure Source.Space)) (s:=Metric.ball (centers j) R)
    measure_ball_lt_top (fun x _ => norm_actual_kernel_le_one (centers:=centers) hG hM hR hm hc hhbar hw T x)
  rw [Source.actual_ball_volume hR,one_mul] at hb
  rw [continuumMoment,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Source.ballVolume_positive hR)]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (Source.ballVolume_positive hR).le)).trans_eq
    (inv_mul_cancel₀ (Source.ballVolume_positive hR).ne')

theorem norm_packetMoment_le_one {d : ℕ} {G M R m c hbar : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers (Fin d))
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4) (T : ℝ) (j : Fin 4) :
    ‖packetMoment p (actualSourceCells p hG hM hR hm hc hhbar hw) j T‖≤1 := by
  rw [actual_packet_sum p hG hM hR hm hc hhbar hw,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Source.ballVolume_positive hR)]
  have hb : ‖∑ i,if p.label i=j then (cellMass p i:ℂ)*
      K m c hbar T (cellPotential p G M i) else 0‖≤Source.ballVolume R := by
    calc
      _≤∑ i,‖if p.label i=j then (cellMass p i:ℂ)*
        K m c hbar T (cellPotential p G M i) else 0‖ := norm_sum_le _ _
      _≤∑ i,if p.label i=j then cellMass p i else 0 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : p.label i=j
        · simp (config := {congrConsts := false}) only [if_pos hi,norm_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_pos (cell_mass_pos p i)]
          have hv := average_in_interval p hG hM hR i
          simpa (config := {congrConsts := false}) only [mul_one] using mul_le_mul_of_nonneg_left
            (norm_K_le_one hm hc hhbar (by linarith [hv.1]) hv.2 T) (cell_mass_pos p i).le
        · simp (config := {congrConsts := false}) only [if_neg hi,norm_zero,le_refl]
      _=Source.ballVolume R := labelled_mass_sum p hR j
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (Source.ballVolume_positive hR).le)).trans_eq
    (inv_mul_cancel₀ (Source.ballVolume_positive hR).ne')

/-- Exact quadrature defect in the actual source contraction. -/
theorem actual_packet_error_sum {d : ℕ} {G M R m c hbar : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers (Fin d))
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4) (T : ℝ) (j : Fin 4) :
    packetMoment p (actualSourceCells p hG hM hR hm hc hhbar hw) j T-
      continuumMoment G M R centers m c hbar T j=
      (Source.ballVolume R:ℂ)⁻¹ * ∑ i,if p.label i=j then
        ∫ x in p.cell i,K m c hbar T (cellPotential p G M i)-
          K m c hbar T (Source.potential G M R centers x) else 0 := by
  rw [actual_packet_sum p hG hM hR hm hc hhbar hw,continuumMoment,
    ball_integral_decomposition p j _
      (fun i => actual_kernel_integrable hG hM hR hm hc hhbar hw T (cell_measure_finite p i)),
    ← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : p.label i=j
  · have hcst : IntegrableOn (fun _ : Source.Space => K m c hbar T (cellPotential p G M i))
        (p.cell i) volume := integrableOn_const (cell_measure_finite p i).ne
    rw [if_pos hi,if_pos hi,if_pos hi,integral_sub hcst
      (actual_kernel_integrable hG hM hR hm hc hhbar hw T (cell_measure_finite p i)),setIntegral_const]
    rfl
  · simp (config := {congrConsts := false}) only [if_neg hi,sub_self]

theorem actual_packet_error_bound {d : ℕ} {G M R m c hbar epsilon : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers (Fin d))
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4) (T : ℝ)
    (herr : ∀ i,∀ x∈p.cell i,‖K m c hbar T (cellPotential p G M i)-
      K m c hbar T (Source.potential G M R centers x)‖≤epsilon) (j : Fin 4) :
    ‖packetMoment p (actualSourceCells p hG hM hR hm hc hhbar hw) j T-
      continuumMoment G M R centers m c hbar T j‖≤epsilon := by
  rw [actual_packet_error_sum p hG hM hR hm hc hhbar hw,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Source.ballVolume_positive hR)]
  have hb : ‖∑ i,if p.label i=j then
      ∫ x in p.cell i,K m c hbar T (cellPotential p G M i)-
        K m c hbar T (Source.potential G M R centers x) else 0‖≤epsilon*Source.ballVolume R := by
    calc
      _≤∑ i,‖if p.label i=j then
        ∫ x in p.cell i,K m c hbar T (cellPotential p G M i)-
          K m c hbar T (Source.potential G M R centers x) else 0‖ := norm_sum_le _ _
      _≤∑ i,epsilon*(if p.label i=j then cellMass p i else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : p.label i=j
        · rw [if_pos hi,if_pos hi]
          exact norm_setIntegral_le_of_norm_le_const (cell_measure_finite p i) (herr i)
        · simp (config := {congrConsts := false}) only [if_neg hi,norm_zero,mul_zero,le_refl]
      _=epsilon*Source.ballVolume R := by rw [← Finset.mul_sum,labelled_mass_sum p hR j]
  calc
    _≤(Source.ballVolume R)⁻¹*(epsilon*Source.ballVolume R) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (Source.ballVolume_positive hR).le)
    _=epsilon := by field_simp [(Source.ballVolume_positive hR).ne']

/-- EVERY fixed real time, uniformly over all actual positive-volume exact
source partitions. Both moduli and their actual-average applicability are earned. -/
theorem actual_packet_quadrature {G M R m c hbar : ℝ}
    {centers : Fin 4→Source.Space} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4)
    (T epsilon : ℝ) (heps : 0 < epsilon) :
    ∃ h:ℝ,0 < h ∧ ∀ {d:ℕ} (p : BallPartition R centers (Fin d)),
      (∀ i,∀ x∈p.cell i,∀ y∈p.cell i,dist x y < h) → ∀ j:Fin 4,
      ‖packetMoment p (actualSourceCells p hG hM hR hm hc hhbar hw) j T-
        continuumMoment G M R centers m c hbar T j‖≤epsilon := by
  obtain ⟨delta,hd,hK⟩ := K_uniform_modulus hm hc hhbar hw T epsilon heps
  obtain ⟨h,hh,havg⟩ := actual_average_modulus (centers:=centers) hG hM hR delta hd
  refine ⟨h,hh,?_⟩
  intro d p hmesh j
  apply actual_packet_error_bound p hG hM hR hm hc hhbar hw T _ j
  intro i x hx
  exact hK (cellPotential p G M i) (average_in_interval p hG hM hR i)
    (Source.potential G M R centers x) (potential_in_interval centers hG hM hR x)
    (havg p hmesh i x hx)

theorem E_zero {m c : ℝ} (hm : 0 < m) : E m c 0=m*c^2 := by
  simp (config := {congrConsts := false}) only [E,mul_zero,add_zero,zero_pow (by decide : 2≠0),sub_zero]
  exact Real.sqrt_sq (mul_nonneg hm.le (sq_nonneg c))

theorem K_zero_phase {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (hbar T : ℝ) :
    K m c hbar T 0=Complex.exp (-(((m*c^2*T/hbar:ℝ):ℂ)*Complex.I)) := by
  have hmc : m*c^2≠0 := mul_ne_zero hm.ne' (pow_ne_zero 2 hc.ne')
  have hq : Q m c hbar T 0=Complex.exp (((m*c^2*T/hbar:ℝ):ℂ)*Complex.I) := by
    rw [Q,E_zero hm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp (config := {congrConsts := false}) only [mul_zero,add_zero,div_self hmc,one_mul]
  rw [K,hq,Complex.exp_neg]

theorem norm_K_zero {m c hbar : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (T : ℝ) : ‖K m c hbar T 0‖=1 := by
  let s := stableCell hm hc hhbar 0 (by nlinarith [sq_pos_of_pos hc]) le_rfl
  have hb := ActualPairOrbit.canonical_budget s T
  have hB : ActualPairOrbit.b s T=0 := by
    change (((-(-3*m*0)/ActualPairOrbit.energy s*
      Real.sin (ActualPairOrbit.angle s T):ℝ):ℂ)*Complex.I)=0
    simp (config := {congrConsts := false}) only [mul_zero,neg_zero,zero_div,
      Complex.ofReal_zero,zero_mul]
  rw [hB,norm_zero,zero_pow (by decide : 2≠0),sub_zero] at hb
  have hq : ‖ActualPairOrbit.q s T‖=1 := by
    nlinarith [norm_nonneg (ActualPairOrbit.q s T)]
  change ‖(ActualPairOrbit.q s T)⁻¹‖=1
  rw [norm_inv,hq,inv_one]

/-- Actual packet moments inherit the coefficient neighborhood of the free phase.
The mass identity here is the exact source geometry proved above. -/
theorem actual_packet_close_zero {d : ℕ} {G M R m c hbar eta : ℝ}
    {centers : Fin 4→Source.Space} (p : BallPartition R centers (Fin d))
    (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c)
    (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4) (T : ℝ)
    (hK : ∀ v∈Icc (-(3*G*M/R)) 0,‖K m c hbar T v-K m c hbar T 0‖≤eta)
    (j : Fin 4) :
    ‖packetMoment p (actualSourceCells p hG hM hR hm hc hhbar hw) j T-K m c hbar T 0‖≤eta := by
  have hmass : (∑ i,if p.label i=j then (cellMass p i:ℂ) else 0)=(Source.ballVolume R:ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (labelled_mass_sum p hR j)
    simpa (config := {congrConsts := false}) only
      [Complex.ofReal_sum,apply_ite,Complex.ofReal_zero] using h
  have hconst : (Source.ballVolume R:ℂ)⁻¹*
      (∑ i,if p.label i=j then (cellMass p i:ℂ)*K m c hbar T 0 else 0)=K m c hbar T 0 := by
    have hs : (∑ i,if p.label i=j then (cellMass p i:ℂ)*K m c hbar T 0 else 0)=
        (∑ i,if p.label i=j then (cellMass p i:ℂ) else 0)*K m c hbar T 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p.label i=j <;> simp (config := {congrConsts := false}) only [hi,if_true,if_false,zero_mul]
    rw [hs,hmass,← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast (Source.ballVolume_positive hR).ne'),one_mul]
  have hid : packetMoment p (actualSourceCells p hG hM hR hm hc hhbar hw) j T-K m c hbar T 0=
      (Source.ballVolume R:ℂ)⁻¹*∑ i,if p.label i=j then
        (cellMass p i:ℂ)*(K m c hbar T (cellPotential p G M i)-K m c hbar T 0) else 0 := by
    conv_lhs => rw [actual_packet_sum p hG hM hR hm hc hhbar hw,← hconst]
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.label i=j <;> simp (config := {congrConsts := false}) only [hi,if_true,if_false,sub_self,mul_sub]
  rw [hid,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Source.ballVolume_positive hR)]
  have hb : ‖∑ i,if p.label i=j then
      (cellMass p i:ℂ)*(K m c hbar T (cellPotential p G M i)-K m c hbar T 0) else 0‖≤
      eta*Source.ballVolume R := by
    calc
      _≤∑ i,‖if p.label i=j then
        (cellMass p i:ℂ)*(K m c hbar T (cellPotential p G M i)-K m c hbar T 0) else 0‖ := norm_sum_le _ _
      _≤∑ i,eta*(if p.label i=j then cellMass p i else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : p.label i=j
        · rw [if_pos hi,if_pos hi,norm_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_pos (cell_mass_pos p i)]
          simpa (config := {congrConsts := false}) only [mul_comm] using mul_le_mul_of_nonneg_left
            (hK _ (average_in_interval p hG hM hR i)) (cell_mass_pos p i).le
        · simp (config := {congrConsts := false}) only [if_neg hi,norm_zero,mul_zero,le_refl]
      _=eta*Source.ballVolume R := by rw [← Finset.mul_sum,labelled_mass_sum p hR j]
  calc
    _≤(Source.ballVolume R)⁻¹*(eta*Source.ballVolume R) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (Source.ballVolume_positive hR).le)
    _=eta := by field_simp [(Source.ballVolume_positive hR).ne']

theorem continuumMoment_close_zero {G M R m c hbar eta : ℝ}
    {centers : Fin 4→Source.Space} (hG : 0 < G) (hM : 0 < M) (hR : 0 < R)
    (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar) (hw : 3*G*M/R < c^2/4) (T : ℝ)
    (hK : ∀ v∈Icc (-(3*G*M/R)) 0,‖K m c hbar T v-K m c hbar T 0‖≤eta)
    (j : Fin 4) : ‖continuumMoment G M R centers m c hbar T j-K m c hbar T 0‖≤eta := by
  have hconst : (Source.ballVolume R:ℂ)⁻¹*
      (∫ _x in Metric.ball (centers j) R,K m c hbar T 0)=K m c hbar T 0 := by
    rw [setIntegral_const,Source.actual_ball_volume hR,Complex.real_smul,← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast (Source.ballVolume_positive hR).ne'),one_mul]
  have hid : continuumMoment G M R centers m c hbar T j-K m c hbar T 0=
      (Source.ballVolume R:ℂ)⁻¹*(∫ x in Metric.ball (centers j) R,
        K m c hbar T (Source.potential G M R centers x)-K m c hbar T 0) := by
    conv_lhs => rw [continuumMoment,← hconst]
    rw [← mul_sub,integral_sub
      (actual_kernel_integrable hG hM hR hm hc hhbar hw T measure_ball_lt_top)
      (integrableOn_const measure_ball_lt_top.ne)]
  rw [hid,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Source.ballVolume_positive hR)]
  have hb := norm_setIntegral_le_of_norm_le_const (μ:=(volume : Measure Source.Space)) (s:=Metric.ball (centers j) R)
    measure_ball_lt_top (fun x _ => hK _ (potential_in_interval centers hG hM hR x))
  rw [Source.actual_ball_volume hR] at hb
  calc
    _≤(Source.ballVolume R)⁻¹*(eta*Source.ballVolume R) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.2 (Source.ballVolume_positive hR).le)
    _=eta := by field_simp [(Source.ballVolume_positive hR).ne']

/-- A positive-G neighborhood for EVERY fixed real T, uniformly over EVERY
finite source mesh. It also bounds the genuine continuum moments away from 0. -/
theorem weakCoupling_nonzero {M R m c hbar : ℝ} {centers : Fin 4→Source.Space}
    (hM : 0 < M) (hR : 0 < R) (hm : 0 < m) (hc : 0 < c) (hhbar : 0 < hbar)
    (T eta : ℝ) (heta : 0 < eta) (heta1 : eta < 1) :
    ∃ G0:ℝ,0 < G0 ∧ ∀ (G:ℝ) (hG:0 < G),G < G0→
      ∃ hw:3*G*M/R < c^2/4,
        (∀ {d:ℕ} (p : BallPartition R centers (Fin d)) (j : Fin 4),
          1-eta≤‖packetMoment p (actualSourceCells p hG hM hR hm hc hhbar hw) j T‖) ∧
        (∀ j:Fin 4,1-eta≤‖continuumMoment G M R centers m c hbar T j‖) := by
  have ha0 : 0 < c^2/8 := by positivity
  have ha1 : c^2/8 < c^2/4 := by nlinarith [sq_pos_of_pos hc]
  obtain ⟨delta,hd,hmod⟩ := K_uniform_modulus hm hc hhbar ha1 T eta heta
  let b : ℝ := 3*M/R
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨min (c^2/8) delta/b,div_pos (lt_min ha0 hd) hb,?_⟩
  intro G hG hGG0
  have hsmall : 3*G*M/R < min (c^2/8) delta := by
    have ht := (lt_div_iff₀ hb).1 hGG0
    change G*(3*M/R) < min (c^2/8) delta at ht
    calc
      _=G*(3*M/R) := by ring
      _ < min (c^2/8) delta := ht
  have hweak : 3*G*M/R < c^2/4 := (hsmall.trans_le (min_le_left _ _)).trans ha1
  have hK : ∀ v∈Icc (-(3*G*M/R)) 0,‖K m c hbar T v-K m c hbar T 0‖≤eta := by
    intro v hv
    apply hmod v ⟨by linarith [hv.1,(hsmall.trans_le (min_le_left _ _))],hv.2⟩ 0
      ⟨by linarith,le_rfl⟩
    rw [sub_zero,abs_of_nonpos hv.2]
    linarith [hv.1,(hsmall.trans_le (min_le_right _ _))]
  refine ⟨hweak,?_,?_⟩
  · intro d p j
    have he := actual_packet_close_zero p hG hM hR hm hc hhbar hweak T hK j
    have hn := norm_sub_norm_le (K m c hbar T 0)
      (packetMoment p (actualSourceCells p hG hM hR hm hc hhbar hweak) j T)
    rw [norm_K_zero hm hc hhbar,norm_sub_rev] at hn
    linarith
  · intro j
    have he := continuumMoment_close_zero (centers:=centers) hG hM hR hm hc hhbar hweak T hK j
    have hn := norm_sub_norm_le (K m c hbar T 0) (continuumMoment G M R centers m c hbar T j)
    rw [norm_K_zero hm hc hhbar,norm_sub_rev] at hn
    linarith

end SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.Scalar
end



/-! P6332 source: the genuine source/box readout returns to the SAME fixed
spin-density carrier as the spatial mesh varies. A limiting packet moment
is not assumed at the final physical endpoint; Scalar/Geometry provide it.
This file isolates the actual finite-family return used by that composition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped BigOperators Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.Readout
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit
open ActualJointSourceContraction ActualFiniteSourceReadout
open FiniteExteriorBoxReturn
open ActualSourceOperationReturn.PureNegativity

/-- The vacuum-divided original four amplitudes, with the original factor1/2.
The identification with actual Hilbert bras is proved below. -/
def wordSpin (N : ℕ) (z : Fin 4 → ℂ) : ActualFiniteSourceReadout.Spin :=
  WithLp.toLp 2 (fun ij => z (firstLabel ij.1)^N*z (secondLabel ij.2)^N/2)

theorem wordSpin_continuous (N : ℕ) : Continuous (wordSpin N) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Branch => ℂ)).comp
  apply continuous_pi
  intro ij
  exact (((continuous_apply (firstLabel ij.1)).pow N).mul
    ((continuous_apply (secondLabel ij.2)).pow N)).div_const 2

/-- Literal original squared amplitude mass, including the factor1/4 from
plus-spin preparation. This bridges the source's S>0 to the exact limit domain. -/
theorem wordSpin_norm_sq (N : ℕ) (z : Fin 4 → ℂ) :
    ‖wordSpin N z‖^2=
      (∑ ij:Branch,‖z (firstLabel ij.1)^N*z (secondLabel ij.2)^N‖^2)/4 := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ ij:Branch,‖z (firstLabel ij.1)^N*z (secondLabel ij.2)^N/(2:ℂ)‖^2)=_
  simp (config := {congrConsts := false}) only [norm_div,Complex.norm_ofNat]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ij _
  ring

theorem wordSpin_ne_zero_iff_mass_pos (N : ℕ) (z : Fin 4 → ℂ) :
    wordSpin N z≠0 ↔
      0  <  ∑ ij:Branch,‖z (firstLabel ij.1)^N*z (secondLabel ij.2)^N‖^2 := by
  constructor
  · intro hw
    have hp := sq_pos_of_pos (norm_pos_iff.2 hw)
    rw [wordSpin_norm_sq] at hp
    linarith
  · intro hp hw
    have hn : 0  <  ‖wordSpin N z‖^2 := by
      rw [wordSpin_norm_sq]
      exact div_pos hp (by norm_num)
    simpa (config := {congrConsts := false}) [hw] using hn

private theorem normalize_norm_of_ne {v : ActualFiniteSourceReadout.Spin} (hv : v≠0) :
    ‖normalizeSpin v‖=1 := by
  rw [normalizeSpin,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤1/‖v‖)]
  exact div_mul_cancel₀ 1 (norm_ne_zero_iff.2 hv)

theorem normalize_continuousAt {v : ActualFiniteSourceReadout.Spin} (hv : v≠0) :
    ContinuousAt normalizeSpin v := by
  change ContinuousAt (fun w : ActualFiniteSourceReadout.Spin =>
    ((1/‖w‖:ℝ):ℂ) • w) v
  exact (Complex.continuous_ofReal.continuousAt.comp
    (continuousAt_const.div continuousAt_id.norm (norm_ne_zero_iff.2 hv))).smul continuousAt_id

private theorem normalized_smul (z : ℂ) (v : ActualFiniteSourceReadout.Spin) :
    normalizeSpin (z • v)=unitScalar z • normalizeSpin v := by
  rw [normalizeSpin,norm_smul,normalizeSpin,unitScalar,smul_smul,smul_smul]
  congr 1
  push_cast
  simp (config := {congrConsts := false}) only [one_div,mul_inv_rev]
  ring

private theorem pureMatrix_unit (z : ℂ) (hz : ‖z‖=1) (v : ActualFiniteSourceReadout.Spin) :
    pureMatrix (z • v)=pureMatrix v := by
  have hzz : z*star z=1 := by
    change z*(starRingEnd ℂ) z=1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  ext i j
  change (z*v (TwoQubit.first i,TwoQubit.second i))*
      star (z*v (TwoQubit.first j,TwoQubit.second j))=
    v (TwoQubit.first i,TwoQubit.second i)*star (v (TwoQubit.first j,TwoQubit.second j))
  rw [star_mul]
  calc
    _=(z*star z)*(v (TwoQubit.first i,TwoQubit.second i)*
        star (v (TwoQubit.first j,TwoQubit.second j))) := by ring
    _=_ := by rw [hzz,one_mul]

/-- This is a genuine positive trace-one density whenever the limiting
vacuum-divided spin is nonzero. This is the exact S>0 condition. -/
def wordDensity (N : ℕ) (z : Fin 4 → ℂ) (hz : wordSpin N z≠0) : Density (Fin 4) :=
  pureState (normalizeSpin (wordSpin N z)) (normalize_norm_of_ne hz)

theorem word_matrix_continuousAt (N : ℕ) {z : Fin 4 → ℂ} (hz : wordSpin N z≠0) :
    ContinuousAt (fun a => pureMatrix (normalizeSpin (wordSpin N a))) z := by
  have hn := (normalize_continuousAt hz).comp (wordSpin_continuous N).continuousAt
  apply continuousAt_pi.2
  intro i
  apply continuousAt_pi.2
  intro j
  change ContinuousAt (fun a =>
    normalizeSpin (wordSpin N a) (TwoQubit.first i,TwoQubit.second i)*
      star (normalizeSpin (wordSpin N a) (TwoQubit.first j,TwoQubit.second j))) z
  exact ((PiLp.continuous_apply 2 (fun _ : Branch => ℂ) _).continuousAt.comp hn).mul
    (((PiLp.continuous_apply 2 (fun _ : Branch => ℂ) _).continuousAt.comp hn).star)

theorem wordSpin_ne_zero_of_moments (N : ℕ) (z : Fin 4 → ℂ) (hz : ∀ j,z j≠0) :
    wordSpin N z≠0 := by
  intro h
  have hh := congrArg (fun v : ActualFiniteSourceReadout.Spin => v (0,0)) h
  change z 0^N*z 2^N/(2:ℂ)=0 at hh
  exact (div_ne_zero (mul_ne_zero (pow_ne_zero _ (hz 0)) (pow_ne_zero _ (hz 2))) (by norm_num)) hh

theorem word_density_native_neg_zero (N : ℕ) (z : Fin 4 → ℂ) (hz : wordSpin N z≠0) :
    negativity (TwoQubit.partialTranspose (wordDensity N z hz).matrix)=0 := by
  rw [wordDensity,pureState_negativity]
  have hd : ActualFreeOccupationReturn.spinDet (normalizeSpin (wordSpin N z))=0 := by
    unfold ActualFreeOccupationReturn.spinDet
    change
      (((1/‖wordSpin N z‖:ℝ):ℂ)*(z 0^N*z 2^N/2))*
        (((1/‖wordSpin N z‖:ℝ):ℂ)*(z 1^N*z 3^N/2))-
      (((1/‖wordSpin N z‖:ℝ):ℂ)*(z 0^N*z 3^N/2))*
        (((1/‖wordSpin N z‖:ℝ):ℂ)*(z 1^N*z 2^N/2))=0
    ring
  rw [hd,norm_zero]

variable {d : ℕ} {R : ℝ} {centers : Fin 4 → Source.Space}
variable (p : BallPartition R centers (Fin d))

/-- Earned from the existing genuine source-bra law, not a new definition of
physical amplitudes. The common factor is the ACTUAL source vacuum product. -/
theorem actual_source_spin_word_return (hR : 0  <  R) (cells : Fin d → Cell)
    (N : ℕ) (T : ℝ) :
    sourceSuccessfulSpin p hR cells N T=
      vacuumProduct cells T • wordSpin N (fun j => packetMoment p cells j T) := by
  ext ij
  change branchAmplitude p hR cells N T ij/2=
    vacuumProduct cells T*(packetMoment p cells (firstLabel ij.1) T^N*
      packetMoment p cells (secondLabel ij.2) T^N/2)
  rw [source_branch_product_return]
  ring

theorem actual_source_success_iff_word (hR : 0  <  R) (cells : Fin d → Cell)
    (N : ℕ) (T : ℝ) :
    0  <  sourceSuccess p hR cells N T ↔ wordSpin N (fun j => packetMoment p cells j T)≠0 := by
  constructor
  · intro hp hw
    have hs : sourceSuccessfulSpin p hR cells N T=0 := by
      rw [actual_source_spin_word_return,hw,smul_zero]
    simpa (config := {congrConsts := false}) [sourceSuccess,hs] using hp
  · intro hw
    change 0  <  ‖sourceSuccessfulSpin p hR cells N T‖^2
    rw [actual_source_spin_word_return]
    exact sq_pos_of_pos (norm_pos_iff.2
      (smul_ne_zero (exterior_factor_nonzero cells T) hw))

theorem actual_source_density_word_return (hR : 0  <  R) (cells : Fin d → Cell)
    (N : ℕ) (T : ℝ) (hp : 0  <  sourceSuccess p hR cells N T) :
    (sourceConditionalDensity p hR cells N T hp).matrix=
      pureMatrix (normalizeSpin (wordSpin N (fun j => packetMoment p cells j T))) := by
  change pureMatrix (normalizeSpin (sourceSuccessfulSpin p hR cells N T))=_
  rw [actual_source_spin_word_return,normalized_smul]
  exact pureMatrix_unit _
    (unitScalar_norm (vacuumProduct cells T) (exterior_factor_nonzero cells T)) _

/-- A varying number of spatial modes still returns to the SAME fixed Fin4
matrix carrier. All success premises are actual finite Born probabilities. -/
theorem actual_source_family_matrix_tendsto
    (ds : ℕ → ℕ) (ps : ∀ n,BallPartition R centers (Fin (ds n)))
    (hR : 0  <  R) (cells : ∀ n,Fin (ds n) → Cell) (N : ℕ) (T : ℝ)
    (z : Fin 4 → ℂ) (hz : wordSpin N z≠0)
    (hmom : Tendsto (fun n => fun j => packetMoment (ps n) (cells n) j T) atTop (𝓝 z))
    (hp : ∀ n,0  <  sourceSuccess (ps n) hR (cells n) N T) :
    Tendsto (fun n => (sourceConditionalDensity (ps n) hR (cells n) N T (hp n)).matrix)
      atTop (𝓝 (wordDensity N z hz).matrix) := by
  have ht := (word_matrix_continuousAt N hz).tendsto.comp hmom
  have heq : (fun n => (sourceConditionalDensity (ps n) hR (cells n) N T (hp n)).matrix)=
      (fun n => pureMatrix (normalizeSpin
        (wordSpin N (fun j => packetMoment (ps n) (cells n) j T)))) := by
    funext n
    exact actual_source_density_word_return (ps n) hR (cells n) N T (hp n)
  rw [heq]
  exact ht

theorem actual_source_family_eventual_success
    (ds : ℕ → ℕ) (ps : ∀ n,BallPartition R centers (Fin (ds n)))
    (hR : 0  <  R) (cells : ∀ n,Fin (ds n) → Cell) (N : ℕ) (T : ℝ)
    (z : Fin 4 → ℂ) (hz : wordSpin N z≠0)
    (hmom : Tendsto (fun n => fun j => packetMoment (ps n) (cells n) j T) atTop (𝓝 z)) :
    ∀ᶠ n in atTop,0  <  sourceSuccess (ps n) hR (cells n) N T := by
  have hw := ((wordSpin_continuous N).tendsto z).comp hmom
  filter_upwards [hw.eventually_ne hz] with n hn
  exact (actual_source_success_iff_word (ps n) hR (cells n) N T).2 hn

/-- Actual finite-box state, with arbitrary finite genuine exterior factors;
the readout limit is invariant under them, rather than assuming they converge. -/
theorem actual_box_family_matrix_tendsto
    (ds es : ℕ → ℕ) (ps : ∀ n,BallPartition R centers (Fin (ds n)))
    (hR : 0  <  R) (cells : ∀ n,Fin (ds n) → Cell) (ext : ∀ n,Fin (es n) → Cell)
    (N : ℕ) (T : ℝ) (z : Fin 4 → ℂ) (hz : wordSpin N z≠0)
    (hmom : Tendsto (fun n => fun j => packetMoment (ps n) (cells n) j T) atTop (𝓝 z))
    (hp : ∀ n,0  <  boxSuccess (ps n) hR (cells n) (ext n) N T) :
    Tendsto (fun n => (boxConditionalDensity (ps n) hR (cells n) (ext n) N T (hp n)).matrix)
      atTop (𝓝 (wordDensity N z hz).matrix) := by
  have hs : ∀ n,0  <  sourceSuccess (ps n) hR (cells n) N T :=
    fun n => (box_success_iff (ps n) hR (cells n) (ext n) N T).1 (hp n)
  have ht := actual_source_family_matrix_tendsto ds ps hR cells N T z hz hmom hs
  have heq : (fun n => (boxConditionalDensity (ps n) hR (cells n) (ext n) N T (hp n)).matrix)=
      (fun n => (sourceConditionalDensity (ps n) hR (cells n) N T (hs n)).matrix) := by
    funext n
    rw [box_density_eq]
  rw [heq]
  exact ht

/-- The exact original S>0 domain earns eventual finite Born success and
an actual static/moving physical density sequence on a cofinal tail. No
uniform lower bound on the all-cell vacuum product is inserted. -/
theorem actual_box_family_tail_return
    (ds es : ℕ → ℕ) (ps : ∀ n,BallPartition R centers (Fin (ds n)))
    (hR : 0  <  R) (cells : ∀ n,Fin (ds n) → Cell) (ext : ∀ n,Fin (es n) → Cell)
    (m c hbar : ℝ) (N : ℕ) (T : ℝ) (z : Fin 4 → ℂ) (hz : wordSpin N z≠0)
    (hmom : Tendsto (fun n => fun j => packetMoment (ps n) (cells n) j T) atTop (𝓝 z)) :
    ∃ n0:ℕ,∃ hp : ∀ n,0  <  boxSuccess (ps (n+n0)) hR (cells (n+n0)) (ext (n+n0)) N T,
      ∃ hmp : ∀ n,0  <  boxMovingSuccess (ps (n+n0)) hR (cells (n+n0)) (ext (n+n0)) m c hbar N T,
        Tendsto (fun n => (boxConditionalDensity (ps (n+n0)) hR
          (cells (n+n0)) (ext (n+n0)) N T (hp n)).matrix)
          atTop (𝓝 (wordDensity N z hz).matrix) ∧
        Tendsto (fun n => (boxMovingConditionalDensity (ps (n+n0)) hR
          (cells (n+n0)) (ext (n+n0)) m c hbar N T (hmp n)).matrix)
          atTop (𝓝 (wordDensity N z hz).matrix) := by
  have hs := actual_source_family_eventual_success ds ps hR cells N T z hz hmom
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 hs
  have hp : ∀ n,0  <  boxSuccess (ps (n+n0)) hR (cells (n+n0)) (ext (n+n0)) N T := by
    intro n
    exact (box_success_iff _ hR _ _ N T).2 (hn0 (n+n0) (by omega))
  have hmp : ∀ n,0  <  boxMovingSuccess (ps (n+n0)) hR
      (cells (n+n0)) (ext (n+n0)) m c hbar N T := by
    intro n
    rw [box_moving_success_eq]
    exact hp n
  have hmom' := (tendsto_add_atTop_iff_nat n0).2 hmom
  have ht := actual_box_family_matrix_tendsto (fun n => ds (n+n0)) (fun n => es (n+n0))
    (fun n => ps (n+n0)) hR (fun n => cells (n+n0)) (fun n => ext (n+n0)) N T z hz hmom' hp
  refine ⟨n0,hp,hmp,ht,?_⟩
  have heq : (fun n => (boxMovingConditionalDensity (ps (n+n0)) hR
      (cells (n+n0)) (ext (n+n0)) m c hbar N T (hmp n)).matrix)=
      (fun n => (boxConditionalDensity (ps (n+n0)) hR
        (cells (n+n0)) (ext (n+n0)) N T (hp n)).matrix) := by
    funext n
    rw [box_moving_density_eq]
  rw [heq]
  exact ht

end SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.Readout
end



/-! Actual target composition. Geometry constructs the meshes; Scalar earns
uniform quadrature for the SAME printed potential/K and genuine source
moments; Readout returns the actual all-cell static/moving Born density.
All sources remain UNQUALIFIED until ROOT's owning-source check passes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped BigOperators Topology InnerProductSpace

namespace SixBirdsQGGR.Literature.ActualNormalizedMeshReturn
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit
open ActualJointSourceContraction ActualFiniteSourceReadout FiniteExteriorBoxReturn

variable {G M R m c hbar : ℝ} {centers : Fin 4 → Source.Space}

/-- An ACTUAL full box extension at each mesh, from the already proved
nonempty rectangular construction, not a field assuming its existence. -/
def meshBox (hR : 0  <  R)
    (hsep : ∀ j k:Fin 4,j≠k → 2*R < dist (centers j) (centers k)) (n : ℕ) :
    BoxPartition (Geometry.meshPartition hR hsep n) 1 :=
  Classical.choice (exists_box (Geometry.meshPartition hR hsep n) hR)

/-- Actual source moments on CONSTRUCTED shrinking adapted partitions,
returned to the SAME printed source-potential integral; no limit premise. -/
theorem actual_mesh_moments_tendsto
    (hG : 0  <  G) (hM : 0  <  M) (hR : 0  <  R) (hm : 0  <  m) (hc : 0  <  c)
    (hhbar : 0  <  hbar) (hweak : 3*G*M/R < c^2/4)
    (hsep : ∀ j k:Fin 4,j≠k → 2*R < dist (centers j) (centers k)) (T : ℝ) :
    Tendsto (fun n => fun j => packetMoment (Geometry.meshPartition hR hsep n)
      (actualSourceCells (Geometry.meshPartition hR hsep n) hG hM hR hm hc hhbar hweak) j T)
      atTop (𝓝 (fun j => Scalar.continuumMoment G M R centers m c hbar T j)) := by
  apply tendsto_pi_nhds.2
  intro j
  apply Metric.tendsto_atTop.2
  intro epsilon hepsilon
  obtain ⟨h,hh,hquad⟩ := Scalar.actual_packet_quadrature hG hM hR hm hc hhbar hweak
    T (epsilon/2) (half_pos hepsilon)
  have hsmall : ∀ᶠ n in atTop,Geometry.meshScale n < h :=
    Geometry.meshScale_tendsto_zero.eventually (gt_mem_nhds hh)
  obtain ⟨n0,hn0⟩ := eventually_atTop.1 hsmall
  refine ⟨n0,?_⟩
  intro n hn
  have hmesh : ∀ i,∀ x∈(Geometry.meshPartition hR hsep n).cell i,
      ∀ y∈(Geometry.meshPartition hR hsep n).cell i,dist x y < h := by
    intro i x hx y hy
    exact (Geometry.meshPartition_diameter_lt hR hsep n i hx hy).trans (hn0 n hn)
  have hb := hquad (Geometry.meshPartition hR hsep n) hmesh j
  rw [dist_eq_norm]
  exact hb.trans_lt (half_lt_self hepsilon)

/-- Required normalized finite-regulator return on the ORIGINAL S>0 domain.
Actual source and exterior cells use the SAME potential/common physical units.
The returned native density is positive trace-one; finite vacuum success need
not have a nonzero continuum limit. All N and fixed real times remain. -/
theorem actual_physical_mesh_tail_return
    (hG : 0  <  G) (hM : 0  <  M) (hR : 0  <  R) (hm : 0  <  m) (hc : 0  <  c)
    (hhbar : 0  <  hbar) (hweak : 3*G*M/R < c^2/4)
    (hsep : ∀ j k:Fin 4,j≠k → 2*R < dist (centers j) (centers k)) (N : ℕ) (T : ℝ) :
    let ps := Geometry.meshPartition hR hsep
    let cells := fun n => actualSourceCells (ps n) hG hM hR hm hc hhbar hweak
    let ext := fun n => physicalExterior (ps n) (meshBox hR hsep n) hG hM hR hm hc hhbar hweak
    let z := fun j => Scalar.continuumMoment G M R centers m c hbar T j
    ∀ hz : Readout.wordSpin N z≠0,
      negativity (TwoQubit.partialTranspose (Readout.wordDensity N z hz).matrix)=0 ∧
      ∃ n0:ℕ,∃ hp : ∀ n,0  <  boxSuccess (ps (n+n0)) hR (cells (n+n0)) (ext (n+n0)) N T,
        ∃ hmp : ∀ n,0  <  boxMovingSuccess (ps (n+n0)) hR
            (cells (n+n0)) (ext (n+n0)) m c hbar N T,
          Tendsto (fun n => (boxConditionalDensity (ps (n+n0)) hR
            (cells (n+n0)) (ext (n+n0)) N T (hp n)).matrix)
            atTop (𝓝 (Readout.wordDensity N z hz).matrix) ∧
          Tendsto (fun n => (boxMovingConditionalDensity (ps (n+n0)) hR
            (cells (n+n0)) (ext (n+n0)) m c hbar N T (hmp n)).matrix)
            atTop (𝓝 (Readout.wordDensity N z hz).matrix) := by
  dsimp only
  intro hz
  refine ⟨Readout.word_density_native_neg_zero N _ hz,?_⟩
  exact Readout.actual_box_family_tail_return
    (Geometry.meshCount hR hsep) (fun _ => 1) (Geometry.meshPartition hR hsep) hR
    (fun n => actualSourceCells (Geometry.meshPartition hR hsep n) hG hM hR hm hc hhbar hweak)
    (fun n => physicalExterior (Geometry.meshPartition hR hsep n) (meshBox hR hsep n)
      hG hM hR hm hc hhbar hweak) m c hbar N T _ hz
    (actual_mesh_moments_tendsto hG hM hR hm hc hhbar hweak hsep T)

/-- Inhabited original physical regime at EVERY fixed finite time, with
G chosen in an earned positive neighborhood. The original M=N*m relation
is retained; neither a success premise nor a mesh witness is supplied. -/
theorem actual_weak_physical_mesh_nonzero
    (hM : 0  <  M) (hR : 0  <  R) (hm : 0  <  m) (hc : 0  <  c) (hhbar : 0  <  hbar)
    (hsep : ∀ j k:Fin 4,j≠k → 2*R < dist (centers j) (centers k))
    (N : ℕ) (hMass : M=(N:ℝ)*m) (T : ℝ) :
    ∃ G0:ℝ,0  <  G0 ∧ ∀ (G:ℝ) (hG:0  <  G),G < G0 →
      ∃ hweak:3*G*M/R < c^2/4,
        Readout.wordSpin N (fun j => Scalar.continuumMoment G M R centers m c hbar T j)≠0 ∧
        ∀ n:ℕ,
          0  <  boxSuccess (Geometry.meshPartition hR hsep n) hR
            (actualSourceCells (Geometry.meshPartition hR hsep n) hG hM hR hm hc hhbar hweak)
            (physicalExterior (Geometry.meshPartition hR hsep n) (meshBox hR hsep n)
              hG hM hR hm hc hhbar hweak) N T := by
  obtain ⟨G0,hG0,hwindow⟩ := Scalar.weakCoupling_nonzero (centers:=centers) hM hR hm hc hhbar
    T (1/2) (by norm_num) (by norm_num)
  refine ⟨G0,hG0,?_⟩
  intro G hG hsmall
  obtain ⟨hweak,hdiscrete,hcontinuous⟩ := hwindow G hG hsmall
  have hlim : ∀ j,Scalar.continuumMoment G M R centers m c hbar T j≠0 := by
    intro j hz
    have hh := hcontinuous j
    rw [hz,norm_zero] at hh
    norm_num at hh
  refine ⟨hweak,Readout.wordSpin_ne_zero_of_moments N _ hlim,?_⟩
  intro n
  apply (box_success_iff _ hR _ _ N T).2
  apply (Readout.actual_source_success_iff_word _ hR _ N T).2
  apply Readout.wordSpin_ne_zero_of_moments
  intro j hz
  have hh := hdiscrete (Geometry.meshPartition hR hsep n) j
  rw [hz,norm_zero] at hh
  norm_num at hh

end SixBirdsQGGR.Literature.ActualNormalizedMeshReturn
end



/-!
P6335 SOURCE ONLY. The ActualNormalizedMeshReturn import above denotes ROOT's
single scientific owner for P6330 Geometry; REMOVE this self-import when ROOT
joins the packets in that same owner. No compiler run was made in this lane.

Construct actual finite meshes on ONE explicitly fixed enclosing rectangle,
including all exterior boundary points. Original strict source separation
proves exterior regularity; no exterior density or mesh premise is supplied.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped BigOperators Topology

namespace SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.ExteriorGeometry
open SixBirdsQGGR.Literature.FiniteTimeScalarAdapter
open SixBirdsQGGR.Literature.ActualCellSourceReturn
open SixBirdsQGGR.Literature.FiniteExteriorBoxReturn

def remotePoint (R : ℝ) (centers : Fin 4 → Source.Space) : Source.Space :=
  Classical.choose (NormedSpace.exists_lt_norm ℝ Source.Space (2 * R + ∑ j, ‖centers j‖))

theorem remotePoint_far (R : ℝ) (centers : Fin 4 → Source.Space) (j : Fin 4) :
    2 * R  <  dist (remotePoint R centers) (centers j) := by
  have hz := Classical.choose_spec
    (NormedSpace.exists_lt_norm ℝ Source.Space (2 * R + ∑ j, ‖centers j‖))
  change 2 * R + ∑ j, ‖centers j‖  <  ‖remotePoint R centers‖ at hz
  have hj : ‖centers j‖ ≤ ∑ k, ‖centers k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (centers k)) (Finset.mem_univ j)
  have ht : ‖remotePoint R centers‖ ≤
      ‖remotePoint R centers - centers j‖ + ‖centers j‖ := by
    simpa (config := {congrConsts := false}) only [sub_add_cancel] using norm_add_le (remotePoint R centers - centers j) (centers j)
  rw [dist_eq_norm]
  linarith

def boxRadius (R : ℝ) (centers : Fin 4 → Source.Space) : ℝ :=
  1 + R + ‖remotePoint R centers‖ + ∑ j, ‖centers j‖

/-- This exact rectangle, including its boundary, is independent of n. -/
def fixedBox (R : ℝ) (centers : Fin 4 → Source.Space) : Set Source.Space :=
  {x | ∀ i : Fin 3, ‖x i‖ ≤ boxRadius R centers}

def openBox (R : ℝ) (centers : Fin 4 → Source.Space) : Set Source.Space :=
  {x | ∀ i : Fin 3, ‖x i‖  <  boxRadius R centers}

def closedHoles (R : ℝ) (centers : Fin 4 → Source.Space) (s : Finset (Fin 4)) :
    Set Source.Space := ⋃ j ∈ s, Metric.closedBall (centers j) R

def openHoles (R : ℝ) (centers : Fin 4 → Source.Space) : Set Source.Space :=
  ⋃ j : Fin 4, Metric.ball (centers j) R

/-- The actual closed exterior includes both the rectangle and source spheres. -/
def exterior (R : ℝ) (centers : Fin 4 → Source.Space) : Set Source.Space :=
  fixedBox R centers \ openHoles R centers

def openExterior (R : ℝ) (centers : Fin 4 → Source.Space) : Set Source.Space :=
  openBox R centers ∩ (closedHoles R centers Finset.univ)ᶜ

variable {R : ℝ} {centers : Fin 4 → Source.Space}

theorem boxRadius_pos (hR : 0  <  R) : 0  <  boxRadius R centers := by
  unfold boxRadius
  positivity

/-- Definitional identification with the accepted actual canonical rectangle;
it holds for every supplied source partition, not merely a chosen mesh. -/
theorem fixedBox_eq_canonicalBox {d : ℕ} (p : BallPartition R centers (Fin d))
    (hR : 0  <  R) : fixedBox R centers =
      (canonicalBox p hR (remotePoint R centers) (remotePoint_far R centers)).box := rfl

theorem fixedBox_closed : IsClosed (fixedBox R centers) := by
  have heq : fixedBox R centers =
      ⋂ i : Fin 3, {x : Source.Space | ‖x i‖ ≤ boxRadius R centers} := by
    ext x
    simp (config := {congrConsts := false}) only [fixedBox, Set.mem_setOf_eq, Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter (fun i => isClosed_le
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).norm continuous_const)

theorem openBox_open : IsOpen (openBox R centers) := by
  have heq : openBox R centers =
      ⋂ i : Fin 3, {x : Source.Space | ‖x i‖  <  boxRadius R centers} := by
    ext x
    simp (config := {congrConsts := false}) only [openBox, Set.mem_setOf_eq, Set.mem_iInter]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).norm continuous_const)

theorem openBox_subset_fixedBox : openBox R centers ⊆ fixedBox R centers :=
  fun _ hx i => (hx i).le

/-- Scalar contraction supplies rectangle boundary approximation. -/
theorem closure_openBox (hR : 0  <  R) : closure (openBox R centers) = fixedBox R centers := by
  apply Set.Subset.antisymm
  · exact closure_minimal openBox_subset_fixedBox fixedBox_closed
  · intro x hx
    have hc : ContinuousWithinAt (fun t : ℝ => t • x) (Set.Ico 0 1) 1 :=
      (continuous_id.smul continuous_const).continuousWithinAt
    have h1 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    have hm : Set.MapsTo (fun t : ℝ => t • x) (Set.Ico 0 1) (openBox R centers) := by
      intro t ht i
      rw [PiLp.smul_apply, norm_smul_of_nonneg ht.1]
      calc
        t * ‖x i‖ ≤ t * boxRadius R centers := mul_le_mul_of_nonneg_left (hx i) ht.1
        _  <  1 * boxRadius R centers := mul_lt_mul_of_pos_right ht.2 (boxRadius_pos hR)
        _ = boxRadius R centers := one_mul _
    simpa (config := {congrConsts := false}) only [one_smul] using hc.mem_closure h1 hm

theorem fixedBox_bounded (hR : 0  <  R) : Bornology.IsBounded (fixedBox R centers) := by
  have hL : 0  <  boxRadius R centers := boxRadius_pos hR
  apply (Metric.isBounded_closedBall (x := (0 : Source.Space))
    (r := 3 * boxRadius R centers)).subset
  intro x hx
  have hs : ‖x‖ ^ 2 ≤ 3 * (boxRadius R centers) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ i : Fin 3, (boxRadius R centers) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        gcongr
        exact hx i
      _ = 3 * (boxRadius R centers) ^ 2 := by simp (config := {congrConsts := false})
  change dist x 0 ≤ 3 * boxRadius R centers
  rw [dist_zero_right]
  apply (sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ 3 * boxRadius R centers)).1
  nlinarith [sq_nonneg (boxRadius R centers)]

theorem closedHoles_closed (s : Finset (Fin 4)) : IsClosed (closedHoles R centers s) :=
  isClosed_biUnion_finset (fun _ _ => Metric.isClosed_closedBall)

theorem openHoles_open : IsOpen (openHoles R centers) :=
  isOpen_iUnion (fun _ => Metric.isOpen_ball)

/-- Strict original separation prevents touching closed source balls. -/
theorem closedHoles_interior (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (s : Finset (Fin 4)) :
    interior (closedHoles R centers s) = ⋃ j ∈ s, Metric.ball (centers j) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simp (config := {congrConsts := false}) [closedHoles]
  | @insert j s hjs ih =>
      have hins : closedHoles R centers (insert j s) =
          Metric.closedBall (centers j) R ∪ closedHoles R centers s := by
        ext x
        simp (config := {congrConsts := false}) [closedHoles]
      have hd : Disjoint (closure (Metric.closedBall (centers j) R))
          (closure (closedHoles R centers s)) := by
        rw [Metric.isClosed_closedBall.closure_eq, (closedHoles_closed s).closure_eq]
        apply Set.disjoint_left.mpr
        intro x hx hy
        rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
        rcases Set.mem_iUnion.mp hk with ⟨hks, hxk⟩
        have hjk : j ≠ k := by
          intro heq
          subst k
          exact hjs hks
        have hdk := Metric.closedBall_disjoint_closedBall
          (show R + R  <  dist (centers j) (centers k) by linarith [hsep j k hjk])
        exact Set.disjoint_left.mp hdk hx hxk
      rw [hins, interior_union_of_disjoint_closure hd,
        interior_closedBall (centers j) hR.ne', ih]
      ext x
      simp (config := {congrConsts := false})

theorem closedHoles_inside_openBox (hR : 0  <  R) :
    closedHoles R centers Finset.univ ⊆ openBox R centers := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
  rcases Set.mem_iUnion.mp hj with ⟨_, hxc⟩
  have hd : ‖x - centers j‖ ≤ R := by
    simpa (config := {congrConsts := false}) only [Metric.mem_closedBall, dist_eq_norm] using hxc
  have hn : ‖x‖ ≤ ‖x - centers j‖ + ‖centers j‖ := by
    simpa (config := {congrConsts := false}) only [sub_add_cancel] using norm_add_le (x - centers j) (centers j)
  have hjn : ‖centers j‖ ≤ ∑ k, ‖centers k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (centers k)) (Finset.mem_univ j)
  have hxl : ‖x‖  <  boxRadius R centers := by
    unfold boxRadius
    linarith [norm_nonneg (remotePoint R centers)]
  exact fun i => lt_of_le_of_lt (PiLp.norm_apply_le x i) hxl

theorem openExterior_open : IsOpen (openExterior R centers) :=
  openBox_open.inter (closedHoles_closed Finset.univ).isOpen_compl

/-- Earned regularity of the actual exterior: source boundaries and rectangle
faces, edges and corners are all reached by the same dense open exterior. -/
theorem closure_openExterior (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k)) :
    closure (openExterior R centers) = exterior R centers := by
  have hco : Codisjoint (interior (openBox R centers))
      (interior ((closedHoles R centers Finset.univ)ᶜ)) := by
    rw [openBox_open.interior_eq, (closedHoles_closed Finset.univ).isOpen_compl.interior_eq]
    apply codisjoint_iff_compl_le_left.mpr
    simpa (config := {congrConsts := false}) only [compl_compl] using closedHoles_inside_openBox hR
  have hh : closure ((closedHoles R centers Finset.univ)ᶜ) = (openHoles R centers)ᶜ := by
    rw [closure_compl, closedHoles_interior hR hsep]
    simp (config := {congrConsts := false}) only [Finset.mem_univ, Set.iUnion_true, openHoles]
  rw [openExterior, closure_inter_of_codisjoint_interior hco, closure_openBox hR, hh]
  rfl

theorem exterior_closed : IsClosed (exterior R centers) :=
  fixedBox_closed.sdiff openHoles_open

theorem exterior_compact (hR : 0  <  R) : IsCompact (exterior R centers) :=
  ((fixedBox_bounded hR).isCompact_closure).of_isClosed_subset exterior_closed
    (diff_subset.trans subset_closure)

theorem openExterior_subset_exterior (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k)) :
    openExterior R centers ⊆ exterior R centers := by
  rw [← closure_openExterior hR hsep]
  exact subset_closure

/-- Distinct sites in the EARNED open exterior, covering the WHOLE closed
exterior. No exterior regularity or finite mesh is a field of the final box. -/
structure ExteriorNet (R : ℝ) (centers : Fin 4 → Source.Space) (epsilon : ℝ) where
  count : ℕ
  site : Fin count → Source.Space
  injective : Function.Injective site
  inside : ∀ i, site i ∈ openExterior R centers
  covers : ∀ x ∈ exterior R centers, ∃ i, dist x (site i)  <  epsilon

theorem exteriorNet_nonempty (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    {epsilon : ℝ} (he : 0  <  epsilon) : Nonempty (ExteriorNet R centers epsilon) := by
  classical
  obtain ⟨t, ht⟩ := (exterior_compact hR).elim_finite_subcover
    (fun x : openExterior R centers => Metric.ball x.1 epsilon)
    (fun _ => Metric.isOpen_ball) (by
      intro x hx
      have hxc : x ∈ closure (openExterior R centers) := by
        rw [closure_openExterior hR hsep]
        exact hx
      obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hxc epsilon he
      exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩)
  let e : (↑t : Set (openExterior R centers)) ≃
      Fin (Fintype.card (↑t : Set (openExterior R centers))) := Fintype.equivFin _
  refine ⟨⟨_, (fun i => (e.symm i).1.1), ?_, ?_, ?_⟩⟩
  · intro i k hik
    apply e.symm.injective
    apply Subtype.ext
    exact Subtype.ext hik
  · intro i
    exact (e.symm i).1.2
  · intro x hx
    rcases Set.mem_iUnion.mp (ht hx) with ⟨y, hy⟩
    rcases Set.mem_iUnion.mp hy with ⟨hyt, hxy⟩
    refine ⟨e ⟨y, hyt⟩, ?_⟩
    simpa (config := {congrConsts := false}) only [Equiv.symm_apply_apply, Metric.mem_ball] using hxy

def exteriorNet (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    {epsilon : ℝ} (he : 0  <  epsilon) : ExteriorNet R centers epsilon :=
  Classical.choice (exteriorNet_nonempty hR hsep he)

variable {epsilon : ℝ}

def exteriorCell (q : ExteriorNet R centers epsilon) (i : Fin q.count) : Set Source.Space :=
  {x | x ∈ exterior R centers ∧
    (∀ k, dist x (q.site i) ≤ dist x (q.site k)) ∧
    ∀ k, k  <  i → dist x (q.site i)  <  dist x (q.site k)}

theorem exteriorCell_measurable (q : ExteriorNet R centers epsilon) (i : Fin q.count) :
    MeasurableSet (exteriorCell q i) := by
  classical
  have hset : exteriorCell q i = exterior R centers ∩
      ((⋂ k, {x : Source.Space | dist x (q.site i) ≤ dist x (q.site k)}) ∩
        ⋂ k, {x : Source.Space | k  <  i → dist x (q.site i)  <  dist x (q.site k)}) := by
    ext x
    simp (config := {congrConsts := false}) only [exteriorCell, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [hset]
  apply exterior_closed.measurableSet.inter
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro k
    exact measurableSet_le (continuous_id.dist continuous_const).measurable
      (continuous_id.dist continuous_const).measurable
  · apply MeasurableSet.iInter
    intro k
    by_cases hk : k  <  i
    · simpa (config := {congrConsts := false}) only [hk, true_implies] using
        (measurableSet_lt (continuous_id.dist continuous_const).measurable
          (continuous_id.dist continuous_const).measurable :
          MeasurableSet {x : Source.Space | dist x (q.site i)  <  dist x (q.site k)})
    · simpa (config := {congrConsts := false}) only [hk, false_implies, Set.setOf_true] using
        (MeasurableSet.univ : MeasurableSet (Set.univ : Set Source.Space))

theorem exteriorCell_cover (q : ExteriorNet R centers epsilon) (x : Source.Space)
    (hx : x ∈ exterior R centers) : ∃ i, x ∈ exteriorCell q i := by
  classical
  obtain ⟨i0, _⟩ := q.covers x hx
  letI : Nonempty (Fin q.count) := ⟨i0⟩
  obtain ⟨i, _, hmin⟩ := (Finset.univ : Finset (Fin q.count)).exists_min_image
    (fun k => dist x (q.site k)) Finset.univ_nonempty
  let minimizers : Finset (Fin q.count) :=
    Finset.univ.filter (fun k => dist x (q.site k) = dist x (q.site i))
  have hmi : i ∈ minimizers := by simp (config := {congrConsts := false}) only [minimizers, Finset.mem_filter,
    Finset.mem_univ, true_and]
  obtain ⟨j, hj, hfirst⟩ := minimizers.exists_min_image (fun k => k) ⟨i, hmi⟩
  have heq : dist x (q.site j) = dist x (q.site i) := (Finset.mem_filter.mp hj).2
  have hjmin : ∀ k, dist x (q.site j) ≤ dist x (q.site k) := by
    intro k
    rw [heq]
    exact hmin k (Finset.mem_univ _)
  refine ⟨j, hx, hjmin, ?_⟩
  intro k hkj
  apply lt_of_le_of_ne (hjmin k)
  intro hequal
  have hkm : k ∈ minimizers :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hequal.symm.trans heq⟩
  exact (not_le_of_gt hkj) (hfirst k hkm)

theorem exteriorCell_disjoint (q : ExteriorNet R centers epsilon) (i k : Fin q.count)
    (hik : i ≠ k) : Disjoint (exteriorCell q i) (exteriorCell q k) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxk
  rcases lt_or_gt_of_ne hik with hik' | hki'
  · exact (not_lt_of_ge (hxi.2.1 k)) (hxk.2.2 i hik')
  · exact (not_lt_of_ge (hxk.2.1 i)) (hxi.2.2 k hki')

def strictExteriorNeighborhood (q : ExteriorNet R centers epsilon) (i : Fin q.count) :
    Set Source.Space := {x | x ∈ openExterior R centers ∧
      ∀ k, k ≠ i → dist x (q.site i)  <  dist x (q.site k)}

theorem strictExteriorNeighborhood_open (q : ExteriorNet R centers epsilon)
    (i : Fin q.count) : IsOpen (strictExteriorNeighborhood q i) := by
  classical
  have hset : strictExteriorNeighborhood q i = openExterior R centers ∩
      ⋂ k, {x : Source.Space | k ≠ i → dist x (q.site i)  <  dist x (q.site k)} := by
    ext x
    simp (config := {congrConsts := false}) only [strictExteriorNeighborhood, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [hset]
  apply openExterior_open.inter
  apply isOpen_iInter_of_finite
  intro k
  by_cases hki : k ≠ i
  · have heq : {x : Source.Space | k ≠ i → dist x (q.site i) < dist x (q.site k)}=
        {x : Source.Space | dist x (q.site i) < dist x (q.site k)} := by
      ext x
      exact ⟨fun h => h hki,fun h _ => h⟩
    rw [heq]
    exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  · simpa (config := {congrConsts := false}) only [hki, false_implies, Set.setOf_true] using
      (isOpen_univ : IsOpen (Set.univ : Set Source.Space))

theorem site_mem_strictExteriorNeighborhood (q : ExteriorNet R centers epsilon)
    (i : Fin q.count) : q.site i ∈ strictExteriorNeighborhood q i := by
  refine ⟨q.inside i, ?_⟩
  intro k hki
  rw [dist_self]
  exact dist_pos.mpr (fun heq => hki (q.injective heq).symm)

theorem strictExteriorNeighborhood_subset_cell (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (q : ExteriorNet R centers epsilon) (i : Fin q.count) :
    strictExteriorNeighborhood q i ⊆ exteriorCell q i := by
  intro x hx
  refine ⟨openExterior_subset_exterior hR hsep hx.1, ?_, ?_⟩
  · intro k
    by_cases hki : k = i
    · subst k; exact le_rfl
    · exact (hx.2 k hki).le
  · intro k hki
    exact hx.2 k (ne_of_lt hki)

theorem exteriorCell_nonzero (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (q : ExteriorNet R centers epsilon) (i : Fin q.count) : volume (exteriorCell q i) ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (strictExteriorNeighborhood_open q i)
    (q.site i) (site_mem_strictExteriorNeighborhood q i)
  have hsub : Metric.ball (q.site i) r ⊆ exteriorCell q i :=
    hball.trans (strictExteriorNeighborhood_subset_cell hR hsep q i)
  intro hz
  have hmono : volume (Metric.ball (q.site i) r) ≤ volume (exteriorCell q i) := measure_mono hsub
  rw [hz] at hmono
  have hzero : volume (Metric.ball (q.site i) r) = 0 := le_antisymm hmono (zero_le _)
  have hv := Source.actual_ball_volume hr (q.site i)
  rw [measureReal_def, hzero, ENNReal.toReal_zero] at hv
  linarith [Source.ballVolume_positive hr]

theorem exteriorCell_diameter_lt (q : ExteriorNet R centers epsilon) (i : Fin q.count)
    {x y : Source.Space} (hx : x ∈ exteriorCell q i) (hy : y ∈ exteriorCell q i) :
    dist x y  <  2 * epsilon := by
  obtain ⟨k, hk⟩ := q.covers x hx.1
  obtain ⟨l, hl⟩ := q.covers y hy.1
  have hxi := lt_of_le_of_lt (hx.2.1 k) hk
  have hyi := lt_of_le_of_lt (hy.2.1 l) hl
  have ht := dist_triangle x (q.site i) y
  rw [dist_comm (q.site i) y] at ht
  linarith

theorem fixedBox_finite (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k)) :
    volume (fixedBox R centers) ≠ ⊤ := by
  rw [fixedBox_eq_canonicalBox (canonicalPartition hR hsep) hR]
  exact (canonicalBox (canonicalPartition hR hsep) hR
    (remotePoint R centers) (remotePoint_far R centers)).finiteBox

def exteriorPartition (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (q : ExteriorNet R centers epsilon) : Partition q.count where
  cell := exteriorCell q
  measurable := exteriorCell_measurable q
  finite := fun i => ne_top_of_le_ne_top (fixedBox_finite hR hsep)
    (measure_mono (fun _ hx => hx.1.1))
  positive := exteriorCell_nonzero hR hsep q
  disjoint := exteriorCell_disjoint q

def exteriorMeshNet (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) : ExteriorNet R centers (Geometry.meshScale n / 2) :=
  exteriorNet hR hsep (half_pos (Geometry.meshScale_pos n))

def exteriorCount (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) : ℕ := (exteriorMeshNet hR hsep n).count

/-- Actual BoxPartition for the accepted source mesh. The SAME explicit
rectangle is assigned before n and every exterior cell is freshly constructed. -/
def boxMesh (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) : BoxPartition (Geometry.meshPartition hR hsep n) (exteriorCount hR hsep n) where
  box := fixedBox R centers
  measurableBox := fixedBox_closed.measurableSet
  finiteBox := fixedBox_finite hR hsep
  containsClosures := by
    rw [fixedBox_eq_canonicalBox (Geometry.meshPartition hR hsep n) hR]
    exact (canonicalBox (Geometry.meshPartition hR hsep n) hR
      (remotePoint R centers) (remotePoint_far R centers)).containsClosures
  exterior := exteriorPartition hR hsep (exteriorMeshNet hR hsep n)
  outside := by
    intro i j
    apply Set.disjoint_left.mpr
    intro x hx hj
    exact hx.1.2 (Set.mem_iUnion.mpr ⟨j, hj⟩)
  cover := by
    intro x
    constructor
    · intro hx
      by_cases hh : x ∈ openHoles R centers
      · exact Or.inl (Set.mem_iUnion.mp hh)
      · exact Or.inr (exteriorCell_cover (exteriorMeshNet hR hsep n) x ⟨hx, hh⟩)
    · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
      · have hc := (canonicalBox (Geometry.meshPartition hR hsep n) hR
          (remotePoint R centers) (remotePoint_far R centers)).containsClosures j (subset_closure hj)
        rw [← fixedBox_eq_canonicalBox (Geometry.meshPartition hR hsep n) hR] at hc
        exact hc
      · exact hi.1.1

theorem boxMesh_fixed (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) : (boxMesh hR hsep n).box = fixedBox R centers := rfl

theorem boxMesh_exterior_diameter_lt (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) (i : Fin (exteriorCount hR hsep n)) {x y : Source.Space}
    (hx : x ∈ (boxMesh hR hsep n).exterior.cell i)
    (hy : y ∈ (boxMesh hR hsep n).exterior.cell i) : dist x y  <  Geometry.meshScale n := by
  have hd := exteriorCell_diameter_lt (exteriorMeshNet hR hsep n) i hx hy
  linarith

theorem boxMesh_full_diameter_lt (hR : 0  <  R)
    (hsep : ∀ j k : Fin 4, j ≠ k → 2 * R  <  dist (centers j) (centers k))
    (n : ℕ) (i : Fin (Geometry.meshCount hR hsep n + exteriorCount hR hsep n))
    {x y : Source.Space} (hx : x ∈ (boxMesh hR hsep n).full.cell i)
    (hy : y ∈ (boxMesh hR hsep n).full.cell i) : dist x y  <  Geometry.meshScale n := by
  have hall := stack_forall
    (fun s : Set Source.Space => ∀ x ∈ s, ∀ y ∈ s, dist x y  <  Geometry.meshScale n)
    (Geometry.meshCount hR hsep n) (exteriorCount hR hsep n)
    (boxMesh hR hsep n).exterior.cell (Geometry.meshPartition hR hsep n).cell
    (fun j x hx y hy => boxMesh_exterior_diameter_lt hR hsep n j hx hy)
    (fun j x hx y hy => Geometry.meshPartition_diameter_lt hR hsep n j hx hy)
  exact hall i x hx y hy

end SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.ExteriorGeometry
end



/-! P6332 full original fixed-box/all-cell mesh applicability and return.
Self-imports are removed when these new same-prefix sources join ONE owner.
No whole mesh completion until exterior construction and this return check. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped BigOperators Topology InnerProductSpace
namespace SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.FixedBoxReturn
open FiniteTimeScalarAdapter ActualCellSourceReturn ActualPairOrbit
open ActualJointSourceContraction ActualFiniteSourceReadout FiniteExteriorBoxReturn

variable {G M R m c hbar : ℝ} {centers : Fin 4 → Source.Space}

/-- The original ONE FIXED BOX and global source+exterior diameter condition
are CONSTRUCTED, then returned to actual successful static/moving densities.
The exact original S>0 condition is equivalent to hz by Readout's mass law. -/
theorem actual_fixed_box_mesh_tail_return
    (hG : 0  <  G) (hM : 0  <  M) (hR : 0  <  R) (hm : 0  <  m) (hc : 0  <  c)
    (hhbar : 0  <  hbar) (hweak : 3*G*M/R < c^2/4)
    (hsep : ∀ j k:Fin 4,j≠k → 2*R < dist (centers j) (centers k)) (N : ℕ) (T : ℝ) :
    let ps := Geometry.meshPartition hR hsep
    let bs := ExteriorGeometry.boxMesh hR hsep
    let cells := fun n => actualSourceCells (ps n) hG hM hR hm hc hhbar hweak
    let ext := fun n => physicalExterior (ps n) (bs n) hG hM hR hm hc hhbar hweak
    let z := fun j => Scalar.continuumMoment G M R centers m c hbar T j
    ∀ hz : Readout.wordSpin N z≠0,
      (∀ n,(bs n).box=ExteriorGeometry.fixedBox R centers) ∧
      (∀ n (i : Fin (Geometry.meshCount hR hsep n+ExteriorGeometry.exteriorCount hR hsep n))
        (x : Source.Space),x∈(bs n).full.cell i → ∀ y∈(bs n).full.cell i,
          dist x y < Geometry.meshScale n) ∧
      negativity (TwoQubit.partialTranspose (Readout.wordDensity N z hz).matrix)=0 ∧
      ∃ n0:ℕ,∃ hp : ∀ n,0  <  boxSuccess (ps (n+n0)) hR (cells (n+n0)) (ext (n+n0)) N T,
        ∃ hmp : ∀ n,0  <  boxMovingSuccess (ps (n+n0)) hR
            (cells (n+n0)) (ext (n+n0)) m c hbar N T,
          Tendsto (fun n => (boxConditionalDensity (ps (n+n0)) hR
            (cells (n+n0)) (ext (n+n0)) N T (hp n)).matrix)
            atTop (𝓝 (Readout.wordDensity N z hz).matrix) ∧
          Tendsto (fun n => (boxMovingConditionalDensity (ps (n+n0)) hR
            (cells (n+n0)) (ext (n+n0)) m c hbar N T (hmp n)).matrix)
            atTop (𝓝 (Readout.wordDensity N z hz).matrix) := by
  dsimp only
  intro hz
  refine ⟨ExteriorGeometry.boxMesh_fixed hR hsep,?_,
    Readout.word_density_native_neg_zero N _ hz,?_⟩
  · intro n i x hx y hy
    exact ExteriorGeometry.boxMesh_full_diameter_lt hR hsep n i hx hy
  · exact Readout.actual_box_family_tail_return
      (Geometry.meshCount hR hsep) (ExteriorGeometry.exteriorCount hR hsep)
      (Geometry.meshPartition hR hsep) hR
      (fun n => actualSourceCells (Geometry.meshPartition hR hsep n) hG hM hR hm hc hhbar hweak)
      (fun n => physicalExterior (Geometry.meshPartition hR hsep n)
        (ExteriorGeometry.boxMesh hR hsep n) hG hM hR hm hc hhbar hweak)
      m c hbar N T _ hz
      (actual_mesh_moments_tendsto hG hM hR hm hc hhbar hweak hsep T)

/-- Nonvacuity for the original physical M=N*m family at EVERY fixed finite T.
The actual finite Born probability is positive even though its limit may be0. -/
theorem actual_weak_fixed_box_mesh_nonzero
    (hM : 0  <  M) (hR : 0  <  R) (hm : 0  <  m) (hc : 0  <  c) (hhbar : 0  <  hbar)
    (hsep : ∀ j k:Fin 4,j≠k → 2*R < dist (centers j) (centers k))
    (N : ℕ) (hMass : M=(N:ℝ)*m) (T : ℝ) :
    ∃ G0:ℝ,0  <  G0 ∧ ∀ (G:ℝ) (hG:0  <  G),G < G0 →
      ∃ hweak:3*G*M/R < c^2/4,
        Readout.wordSpin N (fun j => Scalar.continuumMoment G M R centers m c hbar T j)≠0 ∧
        ∀ n:ℕ,
          0  <  boxSuccess (Geometry.meshPartition hR hsep n) hR
            (actualSourceCells (Geometry.meshPartition hR hsep n) hG hM hR hm hc hhbar hweak)
            (physicalExterior (Geometry.meshPartition hR hsep n)
              (ExteriorGeometry.boxMesh hR hsep n) hG hM hR hm hc hhbar hweak) N T := by
  obtain ⟨G0,hG0,hwindow⟩ := Scalar.weakCoupling_nonzero (centers:=centers) hM hR hm hc hhbar
    T (1/2) (by norm_num) (by norm_num)
  refine ⟨G0,hG0,?_⟩
  intro G hG hsmall
  obtain ⟨hweak,hdiscrete,hcontinuous⟩ := hwindow G hG hsmall
  have hlim : ∀ j,Scalar.continuumMoment G M R centers m c hbar T j≠0 := by
    intro j hz
    have hh := hcontinuous j
    rw [hz,norm_zero] at hh
    norm_num at hh
  refine ⟨hweak,Readout.wordSpin_ne_zero_of_moments N _ hlim,?_⟩
  intro n
  apply (box_success_iff _ hR _ _ N T).2
  apply (Readout.actual_source_success_iff_word _ hR _ N T).2
  apply Readout.wordSpin_ne_zero_of_moments
  intro j hz
  have hh := hdiscrete (Geometry.meshPartition hR hsep n) j
  rw [hz,norm_zero] at hh
  norm_num at hh

end SixBirdsQGGR.Literature.ActualNormalizedMeshReturn.FixedBoxReturn
end
