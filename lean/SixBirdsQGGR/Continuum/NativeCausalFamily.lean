import Mathlib
import Lean.Util.CollectAxioms
import SixBirdsQGGR.D3CountingMatter.ConstructedFiniteReturn
import SixBirdsQGGR.Continuum.AnalyticBorelVolume
import SixBirdsQGGR.Continuum.LorentzianTargets


/-!
P3972 CONSTRUCTION SOURCE; intentionally uncompiled. No imported sibling object.

This constructs the literal accepted D3 two-event antichain inside a genuine
four-coordinate EF causal-path family, and its native atomic measure transport.
It does not identify a maximal Schwarzschild/Kerr extension or an evaporation
solution. Those and the native capacity-to-BH-profile dictionary remain open.

The coefficient/frame formulas are adapted from the inspected sibling source
P7_EF_AFFINE_RAW_v01/Metric.lean. Its signature calculation is not used as an
embedding premise. The new bridge is the causal-arc angular rigidity proof.
-/
noncomputable section
open scoped BigOperators ENNReal Topology
open Set Filter MeasureTheory

namespace SixBirdsQGGR.Continuum.C2NativeEF

abbrev Coord := Fin 4 → ℝ
def regular (x : Coord) : Prop := 0 < x 1 ∧ Real.sin (x 2) ≠ 0
def lapse (m : ℝ → ℝ) (x : Coord) : ℝ := 1 - 2 * m (x 0) / x 1

theorem coordinate_dimension : Module.finrank ℝ Coord=4 := by simp [Coord]

theorem regular_open : IsOpen {x : Coord | regular x} := by
  exact (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 2)))

/-- The actual 4D ingoing Eddington--Finkelstein coefficient pairing. -/
def pairing (m : ℝ → ℝ) (x u w : Coord) : ℝ :=
  -lapse m x * u 0 * w 0 + u 0 * w 1 + u 1 * w 0 +
    (x 1)^2 * u 2 * w 2 + (x 1)^2 * (Real.sin (x 2))^2 * u 3 * w 3

def frame (m : ℝ → ℝ) (x y : Coord) : Coord :=
  ![y 0+y 1, (lapse m x-1)/2*y 0+(lapse m x+1)/2*y 1,
    y 2/x 1, y 3/(x 1*Real.sin (x 2))]
def unframe (m : ℝ → ℝ) (x u : Coord) : Coord :=
  ![(lapse m x+1)/2*u 0-u 1, u 1-(lapse m x-1)/2*u 0,
    x 1*u 2, x 1*Real.sin (x 2)*u 3]

theorem frame_left_inverse (m : ℝ → ℝ) (x y : Coord) (hx : regular x) :
    unframe m x (frame m x y) = y := by
  ext a
  fin_cases a <;> simp [frame,unframe] <;>
    field_simp [ne_of_gt hx.1,hx.2] <;> ring

theorem frame_right_inverse (m : ℝ → ℝ) (x u : Coord) (hx : regular x) :
    frame m x (unframe m x u) = u := by
  ext a
  fin_cases a <;> simp [frame,unframe] <;>
    field_simp [ne_of_gt hx.1,hx.2] <;> ring

theorem frame_pairing (m : ℝ → ℝ) (x y z : Coord) (hx : regular x) :
    pairing m x (frame m x y) (frame m x z) =
      -y 0*z 0+y 1*z 1+y 2*z 2+y 3*z 3 := by
  simp [pairing,frame]
  field_simp [ne_of_gt hx.1,hx.2]
  <;> ring

theorem pairing_unframe (m : ℝ → ℝ) (x u : Coord) (hx : regular x) :
    pairing m x u u = -(unframe m x u 0)^2+(unframe m x u 1)^2+
      (unframe m x u 2)^2+(unframe m x u 3)^2 := by
  have h := frame_pairing m x (unframe m x u) (unframe m x u) hx
  rw [frame_right_inverse m x u hx] at h
  simpa only [pow_two,neg_mul] using h

/-- Future cone from the unit timelike frame vector frame(e0). It includes
zero velocity, as is customary when allowing causal paths with pauses. -/
def Future (m : ℝ → ℝ) (x u : Coord) : Prop :=
  0 ≤ unframe m x u 0 ∧ pairing m x u u ≤ 0

theorem cone_advanced_nonnegative (m : ℝ → ℝ) (x u : Coord)
    (hx : regular x) (hu : Future m x u) : 0 ≤ u 0 := by
  have hq := hu.2
  rw [pairing_unframe m x u hx] at hq
  have hsum : unframe m x u 0+unframe m x u 1 = u 0 := by
    simp [unframe]
    ring
  have h0 := hu.1
  have h2 := sq_nonneg (unframe m x u 2)
  have h3 := sq_nonneg (unframe m x u 3)
  have hy : (unframe m x u 1)^2 ≤ (unframe m x u 0)^2 := by nlinarith
  have ha : |unframe m x u 1| ≤ unframe m x u 0 :=
    (sq_le_sq₀ (abs_nonneg _) h0).mp (by simpa only [sq_abs] using hy)
  have hab : -(unframe m x u 0) ≤ unframe m x u 1 := (abs_le.mp ha).1
  linarith

/-- Key rigidity: a future causal vector tangent to v=constant cannot have
either angular component. Radial null propagation is still allowed. -/
theorem cone_advanced_zero_angular (m : ℝ → ℝ) (x u : Coord)
    (hx : regular x) (hu : Future m x u) (hv : u 0=0) :
    u 2=0 ∧ u 3=0 := by
  have hq := hu.2
  simp only [pairing,hv,zero_mul,mul_zero,neg_zero,zero_add] at hq
  have ha : (x 1*u 2)^2+(x 1*Real.sin (x 2)*u 3)^2 ≤ 0 := by
    nlinarith [hq]
  have h2 : x 1*u 2=0 := by nlinarith [sq_nonneg (x 1*Real.sin (x 2)*u 3)]
  have h3 : x 1*Real.sin (x 2)*u 3=0 := by nlinarith [sq_nonneg (x 1*u 2)]
  exact ⟨(mul_eq_zero.mp h2).resolve_left (ne_of_gt hx.1),
    (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (ne_of_gt hx.1) hx.2)⟩

/-- A concrete coordinate differentiable-arc presentation. Each coordinate is differentiable
on a neighborhood of every parameter in [0,1]; no endpoint causal order is a
field. Finite concatenations below admit arbitrary piecewise such paths. -/
structure Arc (m : ℝ → ℝ) (x y : Coord) where
  curve : ℝ → Coord
  velocity : ℝ → Coord
  start : curve 0=x
  finish : curve 1=y
  inside : ∀ t ∈ Icc (0:ℝ) 1, regular (curve t)
  derivative : ∀ t ∈ Icc (0:ℝ) 1, ∀ a : Fin 4,
    HasDerivAt (fun s => curve s a) (velocity t a) t
  future : ∀ t ∈ Icc (0:ℝ) 1, Future m (curve t) (velocity t)

theorem arc_advanced_monotone {m : ℝ → ℝ} {x y : Coord} (c : Arc m x y) :
    MonotoneOn (fun t => c.curve t 0) (Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro t ht
    exact (c.derivative t ht 0).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := interior_subset ht
    exact (c.derivative t ht' 0).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := interior_subset ht
    rw [(c.derivative t ht' 0).deriv]
    exact cone_advanced_nonnegative m _ _ (c.inside t ht') (c.future t ht')

theorem arc_advanced_le {m : ℝ → ℝ} {x y : Coord} (c : Arc m x y) : x 0≤y 0 := by
  have h := arc_advanced_monotone c (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num) zero_le_one
  simpa only [c.start,c.finish] using h

/-- A small actual-calculus lemma used to earn angular endpoint equality. -/
theorem endpoint_eq_of_derivative_zero (f d : ℝ → ℝ)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (d t) t)
    (hz : ∀ t ∈ Ioo (0:ℝ) 1, d t=0) : f 0=f 1 := by
  have hp : MonotoneOn f (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv,hz t (by simpa using ht)]
  have hn : MonotoneOn (fun t => -f t) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro t ht; exact (hd t ht).neg.continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).neg.differentiableAt.differentiableWithinAt
    · intro t ht
      change 0 ≤ deriv (-f) t
      rw [((hd t (interior_subset ht)).neg).deriv,hz t (by simpa using ht)]
      norm_num
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hp' := hp h0 h1 zero_le_one
  have hn' := hn h0 h1 zero_le_one
  linarith

theorem arc_equal_advanced_angular {m : ℝ → ℝ} {x y : Coord} (c : Arc m x y)
    (hxy : x 0=y 0) : x 2=y 2 ∧ x 3=y 3 := by
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hc : ∀ t ∈ Icc (0:ℝ) 1, c.curve t 0=c.curve 0 0 := by
    intro t ht
    have hlo := arc_advanced_monotone c h0 ht ht.1
    have hhi := arc_advanced_monotone c ht h1 ht.2
    have he : c.curve 0 0=c.curve 1 0 := by simpa only [c.start,c.finish] using hxy
    linarith
  have hv : ∀ t ∈ Ioo (0:ℝ) 1, c.velocity t 0=0 := by
    intro t ht
    have he : (fun s => c.curve s 0) =ᶠ[𝓝 t] (fun _ => c.curve 0 0) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hc s hs
    have hz := (hasDerivAt_const t (c.curve 0 0)).congr_of_eventuallyEq he
    exact (c.derivative t ⟨ht.1.le,ht.2.le⟩ 0).unique hz
  have ha : ∀ t ∈ Ioo (0:ℝ) 1, c.velocity t 2=0 ∧ c.velocity t 3=0 := by
    intro t ht
    exact cone_advanced_zero_angular m _ _ (c.inside t ⟨ht.1.le,ht.2.le⟩)
      (c.future t ⟨ht.1.le,ht.2.le⟩) (hv t ht)
  constructor
  · have h := endpoint_eq_of_derivative_zero (fun t => c.curve t 2)
      (fun t => c.velocity t 2) (fun t ht => c.derivative t ht 2) (fun t ht => (ha t ht).1)
    simpa only [c.start,c.finish] using h
  · have h := endpoint_eq_of_derivative_zero (fun t => c.curve t 3)
      (fun t => c.velocity t 3) (fun t ht => c.derivative t ht 3) (fun t ht => (ha t ht).2)
    simpa only [c.start,c.finish] using h

/-- At constant advanced time, future radial null propagation has decreasing
radius. This earns antisymmetry of the target causal relation, not merely its
reflection on the two sample points. -/
theorem arc_equal_advanced_radial {m : ℝ → ℝ} {x y : Coord} (c : Arc m x y)
    (hxy : x 0=y 0) : y 1≤x 1 := by
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hc : ∀ t ∈ Icc (0:ℝ) 1,c.curve t 0=c.curve 0 0 := by
    intro t ht
    have hlo := arc_advanced_monotone c h0 ht ht.1
    have hhi := arc_advanced_monotone c ht h1 ht.2
    have he : c.curve 0 0=c.curve 1 0 := by simpa only [c.start,c.finish] using hxy
    linarith
  have hv : ∀ t ∈ Ioo (0:ℝ) 1,c.velocity t 0=0 := by
    intro t ht
    have he : (fun s => c.curve s 0) =ᶠ[𝓝 t] (fun _ => c.curve 0 0) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hc s hs
    exact (c.derivative t ⟨ht.1.le,ht.2.le⟩ 0).unique
      ((hasDerivAt_const t (c.curve 0 0)).congr_of_eventuallyEq he)
  have hm : MonotoneOn (fun t => -c.curve t 1) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro t ht; exact (c.derivative t ht 1).neg.continuousAt.continuousWithinAt
    · intro t ht
      exact (c.derivative t (interior_subset ht) 1).neg.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t∈Ioo (0:ℝ) 1 := by simpa using ht
      change 0 ≤ deriv (-(fun s => c.curve s 1)) t
      rw [((c.derivative t (interior_subset ht) 1).neg).deriv]
      have hf := (c.future t (interior_subset ht)).1
      simpa [unframe,hv t ht'] using hf
  have h := hm h0 h1 zero_le_one
  simpa only [c.start,c.finish,neg_le_neg_iff] using h

def causal (m : ℝ → ℝ) : Coord → Coord → Prop :=
  Relation.ReflTransGen (fun x y => Nonempty (Arc m x y))

/-- This inductive invariant concerns every admitted causal path, including
paths that leave the source image. No induced-image order was substituted. -/
theorem causal_invariant {m : ℝ → ℝ} {x y : Coord} (h : causal m x y) :
    x 0≤y 0 ∧ (x 0=y 0 → x 2=y 2 ∧ x 3=y 3) := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl a => exact ⟨le_rfl,fun _ => ⟨rfl,rfl⟩⟩
  | single h =>
    obtain ⟨c⟩ := h
    exact ⟨arc_advanced_le c,arc_equal_advanced_angular c⟩
  | @trans a b c hab hbc ihab ihbc =>
    refine ⟨ihab.1.trans ihbc.1,?_⟩
    intro hac
    have hab0 : a 0=b 0 := by linarith [ihab.1,ihbc.1]
    have hbc0 : b 0=c 0 := by linarith [ihab.1,ihbc.1]
    exact ⟨((ihab.2 hab0).1).trans ((ihbc.2 hbc0).1),
      ((ihab.2 hab0).2).trans ((ihbc.2 hbc0).2)⟩

theorem causal_radial_invariant {m : ℝ → ℝ} {x y : Coord} (h : causal m x y) :
    x 0=y 0 → y 1≤x 1 := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl a => exact fun _ => le_rfl
  | single h => obtain ⟨c⟩ := h; exact arc_equal_advanced_radial c
  | @trans a b c hab hbc ihab ihbc =>
    intro hac
    have hab0 : a 0=b 0 := by linarith [(causal_invariant hab).1,(causal_invariant hbc).1]
    have hbc0 : b 0=c 0 := by linarith [(causal_invariant hab).1,(causal_invariant hbc).1]
    exact (ihbc hbc0).trans (ihab hab0)

theorem causal_antisymmetric (m : ℝ → ℝ) :
    ∀ x y : Coord, causal m x y → causal m y x → x=y := by
  intro x y hxy hyx
  have h0 : x 0=y 0 := le_antisymm (causal_invariant hxy).1 (causal_invariant hyx).1
  have h1 : x 1=y 1 := le_antisymm
    (causal_radial_invariant hyx h0.symm) (causal_radial_invariant hxy h0)
  have ha := (causal_invariant hxy).2 h0
  ext a
  fin_cases a
  · exact h0
  · exact h1
  · exact ha.1
  · exact ha.2

def targetOrder (m : ℝ → ℝ) : PartialOrder Coord where
  le := causal m
  lt := fun x y => causal m x y ∧ ¬causal m y x
  le_refl := fun _ => Relation.ReflTransGen.refl
  le_trans := fun _ _ _ hxy hyz => hxy.trans hyz
  le_antisymm := causal_antisymmetric m
  lt_iff_le_not_ge := fun _ _ => Iff.rfl

/-- Two angularly separated events in the actual open four-dimensional target.
The two-event source remains an antichain, not a relabelled radial chain. -/
def event (v R : ℝ) (i : Fin 2) : Coord := ![v,R,Real.pi/2,(i.val:ℝ)-1/2]

theorem event_regular (v R : ℝ) (hR : 0<R) (i : Fin 2) : regular (event v R i) := by
  simpa [regular,event,Real.sin_pi_div_two] using hR

theorem event_injective (v R : ℝ) : Function.Injective (event v R) := by
  intro i j hij
  have h := congrFun hij 3
  change (i.val:ℝ)-1/2=(j.val:ℝ)-1/2 at h
  have he : (i.val:ℝ)=(j.val:ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast he)

theorem native_order_return (m : ℝ → ℝ) (v R : ℝ) (i j : Fin 2) :
    causal m (event v R i) (event v R j) ↔ D3CountingMatter.causalOrder.le i j := by
  change causal m (event v R i) (event v R j) ↔ i=j
  constructor
  · intro h
    have hp := ((causal_invariant h).2 rfl).2
    have he' : (i.val:ℝ)-1/2=(j.val:ℝ)-1/2 := by simpa [event] using hp
    have he : (i.val:ℝ)=(j.val:ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast he)
  · rintro rfl
    exact Relation.ReflTransGen.refl

def nativeOrderEmbedding (m : ℝ → ℝ) (v R : ℝ) :
    @OrderEmbedding (Fin 2) Coord D3CountingMatter.causalOrder.toPreorder.toLE
      (targetOrder m).toPreorder.toLE where
  toFun := event v R
  inj' := event_injective v R
  map_rel_iff' := fun {i j} => native_order_return m v R i j

/-- Native D3 measure, not a new target-coded measure input. -/
def sampledMeasure (v R : ℝ) (z : D3CountingMatter.Parameter) : Measure Coord :=
  (D3CountingMatter.countingMeasure z).map (event v R)

theorem event_measurable (v R : ℝ) : Measurable (event v R) := measurable_of_finite _

theorem native_measure_return (v R : ℝ) (z : D3CountingMatter.Parameter) :
    sampledMeasure v R z =
      ENNReal.ofReal z.1 • Measure.dirac (event v R 0) +
        ENNReal.ofReal (2*z.2) • Measure.dirac (event v R 1) := by
  simp [sampledMeasure,D3CountingMatter.countingMeasure,D3CountingMatter.atomMass,
    Fin.sum_univ_two,Measure.map_add _ _ (event_measurable v R),
    Measure.map_dirac (event_measurable v R)]

theorem native_total_return (v R : ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) :
    sampledMeasure v R z univ=ENNReal.ofReal (D3CountingMatter.volume z) := by
  rw [sampledMeasure,Measure.map_apply (event_measurable v R) MeasurableSet.univ]
  simpa using D3CountingMatter.measure_total hz

theorem native_atom_return (v R : ℝ) (z : D3CountingMatter.Parameter) (i : Fin 2) :
    sampledMeasure v R z {event v R i}=ENNReal.ofReal (D3CountingMatter.atomMass z i) := by
  rw [sampledMeasure,Measure.map_apply (event_measurable v R) (measurableSet_singleton _)]
  have hp : event v R ⁻¹' {event v R i} = {i} := by
    ext j
    simp only [mem_preimage,mem_singleton_iff]
    exact ⟨fun h => event_injective v R h, fun h => congrArg (event v R) h⟩
  rw [hp]
  fin_cases i <;>
    simp [D3CountingMatter.countingMeasure,D3CountingMatter.atomMass,Fin.sum_univ_two]

/-- Exact native measure moments, including the continuous probes consumed by
the separate two-atom obstruction. No surrogate moment definition is used. -/
theorem native_integral_return (v R : ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (f : Coord → ℝ) :
    (∫ x, f x ∂sampledMeasure v R z)=z.1*f (event v R 0)+2*z.2*f (event v R 1) := by
  have h0 : Integrable f (ENNReal.ofReal z.1 • Measure.dirac (event v R 0)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 : Integrable f (ENNReal.ofReal (2*z.2) • Measure.dirac (event v R 1)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [native_measure_return,integral_add_measure h0 h1]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,
    ENNReal.toReal_ofReal hz.1.le,
    ENNReal.toReal_ofReal (show 0≤2*z.2 by linarith [hz.2.2.1])]

/-- With locations fixed, every bounded-continuous-test topology sees an
ordinary continuous affine parameter family. This does not assert a limit. -/
theorem native_moment_parameter_continuous (v R : ℝ) (f : Coord → ℝ) :
    Continuous (fun z : D3CountingMatter.Parameter =>
      z.1*f (event v R 0)+2*z.2*f (event v R 1)) := by fun_prop

theorem no_point_atom_geometric_measure (v R : ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (ν : Measure Coord)
    (hn : ν {event v R 0}=0) : sampledMeasure v R z≠ν := by
  intro h
  have he := native_atom_return v R z 0
  rw [h,hn] at he
  have hp := ENNReal.ofReal_pos.mpr (D3CountingMatter.atomMass_positive hz 0)
  exact (ne_of_gt hp) he.symm

/-- The exact original volume and kernel survive the transport. -/
theorem native_fixed_volume_return (v R : ℝ) (z u : D3CountingMatter.Parameter)
    (hu : D3CountingMatter.lawfulTangent u) (t : ℝ)
    (hz : D3CountingMatter.chart z) (ht : D3CountingMatter.chart (D3CountingMatter.curve z u t)) :
    sampledMeasure v R (D3CountingMatter.curve z u t) univ=sampledMeasure v R z univ := by
  rw [native_total_return v R ht,native_total_return v R hz,
    D3CountingMatter.lawful_curve_volume z u hu t]

/-- On the chosen cut source, capacities retain their original actual Gram
entropy meaning. This theorem makes no continuum-area/profile identification. -/
theorem native_capacity_return (p : ℝ) :
    D3CountingMatter.Geometry.capacity p =
      ![D3CountingMatter.h (D3CountingMatter.safe p),Real.log 2] :=
  D3CountingMatter.Geometry.capacity_eq p

def stationaryMass (M : ℝ) : ℝ → ℝ := fun _ => M
def massLossCandidate (M ε v₀ : ℝ) : ℝ → ℝ := fun v => M-ε*(v-v₀)

theorem candidate_mass_loss (M ε v₀ v : ℝ) :
    HasDerivAt (massLossCandidate M ε v₀) (-ε) v := by
  simpa [massLossCandidate] using
    (hasDerivAt_const v M).sub (((hasDerivAt_id v).sub_const v₀).const_mul ε)

theorem candidate_is_not_stationaryMass (M ε v₀ : ℝ) (hε : ε≠0) :
    massLossCandidate M ε v₀≠stationaryMass M := by
  intro he
  have h := congrFun he (v₀+1)
  simp [massLossCandidate,stationaryMass] at h
  exact hε (by linarith)

theorem native_order_on_both_mass_branches (M ε v₀ v R : ℝ) (i j : Fin 2) :
    (causal (stationaryMass M) (event v R i) (event v R j) ↔
      D3CountingMatter.causalOrder.le i j) ∧
    (causal (massLossCandidate M ε v₀) (event v R i) (event v R j) ↔
      D3CountingMatter.causalOrder.le i j) :=
  ⟨native_order_return _ _ _ _ _,native_order_return _ _ _ _ _⟩

end SixBirdsQGGR.Continuum.C2NativeEF


/-! P3980 SOURCE ONLY. Exact connection to the frozen P3972 causal convention.
Root supplies the local CausalFamilyCandidate alias; it remains unchecked. -/
noncomputable section
namespace SixBirdsQGGR.Continuum.C2LorentzTargets

theorem same_P3972_pairing (m : ℝ → ℝ) (x u w : Coord) :
    pairing m x u w=C2NativeEF.pairing m x u w := rfl
theorem same_P3972_frame (m : ℝ → ℝ) (x y : Coord) :
    frame m x y=C2NativeEF.frame m x y := rfl
theorem same_P3972_unframe (m : ℝ → ℝ) (x u : Coord) :
    unframe m x u=C2NativeEF.unframe m x u := rfl

/-- The matrix used by the previous determinant/Borel-volume construction
is exactly the smooth Lorentzian coefficient field earned in this packet. -/
theorem same_P3972_volume_metric (m : ℝ → ℝ) (x : Coord) :
    metricCoefficients m x=C2EFVolumeCells.metric m x := by
  exact actual_volume_metric_return m x

/-- This is the metric-derived future nonspacelike cone selected by the
actual unit timelike orientation. The zero vector is admitted on both sides. -/
theorem P3972_future_iff_metricFuture (m : ℝ → ℝ) (x u : Coord) :
    C2NativeEF.Future m x u ↔ MetricFuture m x u := by
  rw [metricFuture_frame_iff]
  rfl

theorem P3972_future_nonzero_has_strict_orientation (m : ℝ → ℝ) (x u : Coord)
    (hx : x∈regularSet) (hu : C2NativeEF.Future m x u) (hne : u≠0) :
    pairing m x u (orientation m x)<0 :=
  nonzero_future_strict_orientation m x u hx ((P3972_future_iff_metricFuture m x u).mp hu) hne

theorem box_is_P3972_regular (x : Coord) (hx : x∈openBox) : C2NativeEF.regular x :=
  ⟨(box_regular hx).1,ne_of_gt (box_regular hx).2⟩

end SixBirdsQGGR.Continuum.C2LorentzTargets

/- P3972 SOURCE ONLY. Root must assign these three local source aliases in its
isolated overlay; these are not existing canonical/repository module imports. -/

noncomputable section
open MeasureTheory Filter
namespace SixBirdsQGGR.Continuum.C2ConstructionReturn
open C2NativeEF C2ThreeProbes C2EFVolumeCells

theorem same_coordinate_metric (m : ℝ → ℝ) (x u w : C2NativeEF.Coord) :
    (∑ a : Fin 4,∑ b : Fin 4,C2EFVolumeCells.metric m x a b*u a*w b)=
      C2NativeEF.pairing m x u w := by
  simp [C2EFVolumeCells.metric,C2NativeEF.pairing,C2NativeEF.lapse,Fin.sum_univ_succ]
  <;> ring

/-- Actual native Borel-measure moments on the source side; actual iterated
EF volume-form integrals on the target side. The target Borel/manifold measure
identification is not hidden in this declaration's name or premises. -/
theorem native_EF_volume_form_gap (v R : ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) :
    (7/12:ℝ) ≤
      max |(∫ x,angularHat 0 x ∂sampledMeasure v R z)-probeIntegral 0|
        (max |(∫ x,angularHat 1 x ∂sampledMeasure v R z)-probeIntegral 1|
          |(∫ x,angularHat 2 x ∂sampledMeasure v R z)-probeIntegral 2|) := by
  have h := EF_uniform_two_event_gap (event v R) ![z.1,2*z.2]
  simpa only [maxError,TwoMoment,Matrix.cons_val_zero,Matrix.cons_val_one,
    native_integral_return v R hz,actual_probeIntegral] using h

/-- Every choice of positions and weights, hence every normalization of a
two-atom source, misses the normalized target by at least 1/16 on these tests. -/
theorem normalized_volume_form_gap (e : Fin 2 → C2ThreeProbes.EFCoord) (w : Fin 2 → ℝ) :
    (1/16:ℝ) ≤ maxError angularHat e w (fun i => probeIntegral i/boxIntegral) := by
  have h := uniform_error_lower angularHat angularHat_disjoint (fun _ => (1/16:ℝ))
    (1/16) (by norm_num) (fun _ => le_rfl) e w
  simpa only [normalized_probeIntegral] using h

def nativeBorelError (m : ℝ → ℝ) (v R : ℝ) (z : D3CountingMatter.Parameter) : ℝ :=
  max |(∫ x,angularHat 0 x ∂sampledMeasure v R z)-
      (∫ x,angularHat 0 x ∂C2BorelVolume.coordinateVolume m)|
    (max |(∫ x,angularHat 1 x ∂sampledMeasure v R z)-
        (∫ x,angularHat 1 x ∂C2BorelVolume.coordinateVolume m)|
      |(∫ x,angularHat 2 x ∂sampledMeasure v R z)-
        (∫ x,angularHat 2 x ∂C2BorelVolume.coordinateVolume m)|)

/-- Original native source, actual constructed coordinate Borel target. -/
theorem original_native_actual_Borel_gap (m : ℝ → ℝ) (v R : ℝ)
    {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z) :
    (7/12:ℝ)≤nativeBorelError m v R z := by
  have hw : ∀ i : Fin 2,0≤(![z.1,2*z.2] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i
    · exact hz.1.le
    · exact mul_nonneg (by norm_num) hz.2.2.1.le
  have h := C2BorelVolume.every_embedding_Borel_gap m (event v R) ![z.1,2*z.2] hw
  simpa only [nativeBorelError,C2ThreeProbes.pointMeasure,native_measure_return,
    Matrix.cons_val_zero,Matrix.cons_val_one] using h

theorem every_embedding_no_Borel_moment_convergence (m : ℝ → ℝ)
    (e : ℕ → Fin 2 → C2ThreeProbes.EFCoord) (w : ℕ → Fin 2 → ℝ) :
    ¬(∀ i : Fin 3,Tendsto (fun n => TwoMoment (e n) (w n) (angularHat i)) Filter.atTop
      (nhds (∫ x,angularHat i x ∂C2BorelVolume.coordinateVolume m))) := by
  apply no_three_moment_convergence angularHat angularHat_disjoint
    (fun i => ∫ x,angularHat i x ∂C2BorelVolume.coordinateVolume m) (7/12)
    (by norm_num)
  intro i
  rw [C2BorelVolume.coordinate_hat_integral]

end SixBirdsQGGR.Continuum.C2ConstructionReturn

#print axioms SixBirdsQGGR.Continuum.C2NativeEF.coordinate_dimension
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.regular_open
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.frame_left_inverse
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.frame_right_inverse
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.frame_pairing
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.pairing_unframe
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.cone_advanced_nonnegative
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.cone_advanced_zero_angular
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.arc_advanced_monotone
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.arc_advanced_le
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.endpoint_eq_of_derivative_zero
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.arc_equal_advanced_angular
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.arc_equal_advanced_radial
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.causal_invariant
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.causal_radial_invariant
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.causal_antisymmetric
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.event_regular
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.event_injective
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.native_order_return
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.event_measurable
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.native_measure_return
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.native_total_return
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.native_atom_return
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.native_integral_return
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.native_moment_parameter_continuous
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.no_point_atom_geometric_measure
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.native_fixed_volume_return
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.native_capacity_return
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.candidate_mass_loss
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.candidate_is_not_stationaryMass
#print axioms SixBirdsQGGR.Continuum.C2NativeEF.native_order_on_both_mass_branches
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.same_P3972_pairing
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.same_P3972_frame
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.same_P3972_unframe
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.same_P3972_volume_metric
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.P3972_future_iff_metricFuture
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.P3972_future_nonzero_has_strict_orientation
#print axioms SixBirdsQGGR.Continuum.C2LorentzTargets.box_is_P3972_regular
#print axioms SixBirdsQGGR.Continuum.C2ConstructionReturn.same_coordinate_metric
#print axioms SixBirdsQGGR.Continuum.C2ConstructionReturn.native_EF_volume_form_gap
#print axioms SixBirdsQGGR.Continuum.C2ConstructionReturn.normalized_volume_form_gap
#print axioms SixBirdsQGGR.Continuum.C2ConstructionReturn.original_native_actual_Borel_gap
#print axioms SixBirdsQGGR.Continuum.C2ConstructionReturn.every_embedding_no_Borel_moment_convergence
