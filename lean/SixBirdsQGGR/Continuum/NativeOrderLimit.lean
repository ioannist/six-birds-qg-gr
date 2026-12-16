import Mathlib
import SixBirdsQGGR.Continuum.NativeMassRefinement

/-!
Actual deterministic grid/timelike order comparison, original V2.C2.JOINT.
Primitive path derivatives, clearance, speed and strict cone margins are inputs;
cone stability, actual accepted Arcs and native order comparisons are derived.
This does not assert full two-sided causal/global/metric/joint convergence.
-/
set_option autoImplicit false
noncomputable section
namespace SixBirdsQGGR.Continuum.C2NativeOrderLimit

/- From immutable P4048 construction source. Uniform stability of the ACTUAL accepted EF cone on
an actually constructed compact phase-space family, not a supplied order-
stability field. The universal regular box covers every actual native cell. -/
open Set Filter Metric
open scoped BigOperators Topology
open C2MassRefinement C2EFVolumeCells
abbrev Coord := C2NativeEF.Coord
abbrev State := Coord × Coord

def boxLo : Coord := ![0,1,Real.pi/3,-1]
def boxHi : Coord := ![1,3,2*Real.pi/3,1]
def regularBox : Set Coord := Icc boxLo boxHi

theorem regularBox_compact : IsCompact regularBox := isCompact_Icc
theorem regularBox_regular {x : Coord} (hx : x∈regularBox) : C2NativeEF.regular x := by
  have hr := hx.1 1
  have hθ0 := hx.1 2
  have hθ1 := hx.2 2
  change 1 ≤ x 1 at hr
  change Real.pi/3 ≤ x 2 at hθ0
  change x 2 ≤ 2*Real.pi/3 at hθ1
  refine ⟨by linarith,ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)⟩
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

theorem closureCell_subset_box {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z)
    (i : Fin 2) : closureCell (D3CountingMatter.atomMass z i) (labelOffset i)⊆regularBox := by
  intro x hx
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have hg := radial_geometry (chart_mass hz i)
  simp only [low,width,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  change Real.pi/3 ≤ x 2 ∧ x 2 ≤ Real.pi/3+Real.pi/3 at h2
  change labelOffset i ≤ x 3 ∧ x 3 ≤ labelOffset i+1 at h3
  have hφ : -1 ≤ x 3 ∧ x 3 ≤ 1 := by
    fin_cases i <;> norm_num [labelOffset] at h3 <;> constructor <;> linarith
  constructor <;> intro d <;> fin_cases d <;> simp [boxLo,boxHi] <;>
    linarith [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,hφ.1,hφ.2,hg.1,hg.2.2.2]

def coneTime (m : ℝ → ℝ) (s : State) : ℝ := C2NativeEF.unframe m s.1 s.2 0
def coneQuad (m : ℝ → ℝ) (s : State) : ℝ := C2NativeEF.pairing m s.1 s.2 s.2

theorem lapse_continuousAt (m : ℝ → ℝ) (hm : Continuous m) (s : State)
    (hs : C2NativeEF.regular s.1) : ContinuousAt (fun q : State => C2NativeEF.lapse m q.1) s := by
  have hv : ContinuousAt (fun q : State => m (q.1 0)) s :=
    hm.continuousAt.comp (((continuous_apply 0).comp continuous_fst).continuousAt)
  have hr : ContinuousAt (fun q : State => q.1 1) s :=
    ((continuous_apply 1).comp continuous_fst).continuousAt
  exact continuousAt_const.sub ((continuousAt_const.mul hv).div hr (ne_of_gt hs.1))

theorem coneTime_continuousAt (m : ℝ → ℝ) (hm : Continuous m) (s : State)
    (hs : C2NativeEF.regular s.1) : ContinuousAt (coneTime m) s := by
  have hL := lapse_continuousAt m hm s hs
  change ContinuousAt (fun q : State =>
    (C2NativeEF.lapse m q.1+1)/2*q.2 0-q.2 1) s
  fun_prop
theorem coneQuad_continuousAt (m : ℝ → ℝ) (hm : Continuous m) (s : State)
    (hs : C2NativeEF.regular s.1) : ContinuousAt (coneQuad m) s := by
  have hL := lapse_continuousAt m hm s hs
  unfold coneQuad C2NativeEF.pairing
  fun_prop

def baseStates (B : ℝ) : Set State := regularBox ×ˢ closedBall (0:Coord) B
def marginStates (m : ℝ → ℝ) (B μ : ℝ) : Set State :=
  {s | s∈baseStates B ∧ μ ≤ coneTime m s ∧ coneQuad m s≤ -μ}
def goodStates (m : ℝ → ℝ) (μ : ℝ) : Set State :=
  {s | C2NativeEF.regular s.1 ∧ μ/2 < coneTime m s ∧ coneQuad m s< -μ/2}

theorem marginStates_compact (m : ℝ → ℝ) (hm : Continuous m) (B μ : ℝ) :
    IsCompact (marginStates m B μ) := by
  have hb : IsCompact (baseStates B) := regularBox_compact.prod (isCompact_closedBall _ _)
  letI : CompactSpace (baseStates B) := isCompact_iff_compactSpace.mp hb
  have ht : Continuous (fun s : baseStates B => coneTime m s.val) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (coneTime_continuousAt m hm s.val (regularBox_regular s.property.1)).comp
      continuous_subtype_val.continuousAt
  have hq : Continuous (fun s : baseStates B => coneQuad m s.val) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (coneQuad_continuousAt m hm s.val (regularBox_regular s.property.1)).comp
      continuous_subtype_val.continuousAt
  let S : Set (baseStates B) := {s | μ ≤ coneTime m s.val ∧ coneQuad m s.val≤ -μ}
  have hS : IsClosed S := (isClosed_le continuous_const ht).inter (isClosed_le hq continuous_const)
  have he : marginStates m B μ=Subtype.val '' S := by
    ext s
    constructor
    · rintro ⟨hs,ht,hq⟩
      exact ⟨⟨s,hs⟩,⟨ht,hq⟩,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s.property,hs⟩
  rw [he]
  exact hS.isCompact.image continuous_subtype_val

theorem goodStates_open (m : ℝ → ℝ) (hm : Continuous m) (μ : ℝ) : IsOpen (goodStates m μ) := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have hreg : IsOpen {q : State | C2NativeEF.regular q.1} :=
    C2NativeEF.regular_open.preimage continuous_fst
  have ht := (coneTime_continuousAt m hm s hs.1).eventually (Ioi_mem_nhds hs.2.1)
  have hq := (coneQuad_continuousAt m hm s hs.1).eventually (Iio_mem_nhds hs.2.2)
  filter_upwards [hreg.mem_nhds hs.1,ht,hq] with q hqr hqt hqq
  exact ⟨hqr,hqt,hqq⟩

/-- A uniform positive radius is EARNED from the actual compact margin set
and open actual strict cone. It is uniform over all original parameters/cells
covered by regularBox, with the declared B and mu. -/
theorem uniform_cone_tube (m : ℝ → ℝ) (hm : Continuous m) (B μ : ℝ) (hμ : 0 < μ) :
    ∃ δ > 0,∀ s∈marginStates m B μ,∀ s' : State,dist s' s ≤ δ → s'∈goodStates m μ := by
  have hsub : marginStates m B μ⊆goodStates m μ := by
    rintro s ⟨hs,ht,hq⟩
    exact ⟨regularBox_regular hs.1,by linarith,by linarith⟩
  obtain ⟨δ,hδ,hthick⟩ := (marginStates_compact m hm B μ).exists_cthickening_subset_open
    (goodStates_open m hm μ) hsub
  exact ⟨δ,hδ,fun s hs s' hd => hthick (mem_cthickening_of_dist_le s' s δ _ hs hd)⟩

theorem goodStates_future {m : ℝ → ℝ} {μ : ℝ} (hμ : 0<μ) {s : State} (hs : s∈goodStates m μ) :
    C2NativeEF.Future m s.1 s.2 := by
  constructor
  · change 0 ≤ coneTime m s
    linarith [hs.2.1]
  · change coneQuad m s ≤ 0
    linarith [hs.2.2]

theorem strictly_timelike_advanced_positive (m : ℝ → ℝ) (x u : Coord)
    (hx : C2NativeEF.regular x) (hu : C2NativeEF.Future m x u)
    (hq : C2NativeEF.pairing m x u u < 0) : 0 < u 0 := by
  have hn := C2NativeEF.cone_advanced_nonnegative m x u hx hu
  by_contra h
  have hz : u 0=0 := by linarith
  have he : C2NativeEF.pairing m x u u=(x 1*u 2)^2+(x 1*Real.sin (x 2)*u 3)^2 := by
    simp [C2NativeEF.pairing,hz]
    ring
  rw [he] at hq
  nlinarith [sq_nonneg (x 1*u 2),sq_nonneg (x 1*Real.sin (x 2)*u 3)]



/- From immutable P4048 construction source. Primitive path regularity/margin data are input;
endpoint order, stability and grid return are outputs, not structure fields. -/
open Set Filter Metric
open scoped BigOperators Topology
open C2MassRefinement C2EFVolumeCells

structure TimelikeCellPath (m : ℝ → ℝ) (z : D3CountingMatter.Parameter) (i : Fin 2) (ρ B μ : ℝ) where
  curve : ℝ → Coord
  velocity : ℝ → Coord
  derivative : ∀ t∈Icc (0:ℝ) 1,∀ d : Fin 4,
    HasDerivAt (fun s => curve s d) (velocity t d) t
  inset : ∀ t∈Icc (0:ℝ) 1,∀ d : Fin 4,
    low (D3CountingMatter.atomMass z i) (labelOffset i) d+ρ ≤ curve t d ∧
      curve t d ≤ low (D3CountingMatter.atomMass z i) (labelOffset i) d+
        width (D3CountingMatter.atomMass z i) d-ρ
  speed_bound : ∀ t∈Icc (0:ℝ) 1,‖velocity t‖≤B
  time_margin : ∀ t∈Icc (0:ℝ) 1,μ ≤ coneTime m (curve t,velocity t)
  quad_margin : ∀ t∈Icc (0:ℝ) 1,coneQuad m (curve t,velocity t)≤ -μ

theorem path_curve_continuousOn {m z i ρ B μ} (c : TimelikeCellPath m z i ρ B μ) :
    ContinuousOn c.curve (Icc (0:ℝ) 1) := by
  apply continuousOn_pi.mpr
  intro d t ht
  exact (c.derivative t ht d).continuousAt.continuousWithinAt
theorem path_image_compact {m z i ρ B μ} (c : TimelikeCellPath m z i ρ B μ) :
    IsCompact (c.curve '' Icc (0:ℝ) 1) := isCompact_Icc.image_of_continuousOn (path_curve_continuousOn c)

theorem path_in_closure {m z i ρ B μ} (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    c.curve t∈closureCell (D3CountingMatter.atomMass z i) (labelOffset i) := by
  intro d
  have h := c.inset t ht d
  constructor <;> linarith

theorem path_state_in_margin {m z i ρ B μ} (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (c.curve t,c.velocity t)∈marginStates m B μ := by
  exact ⟨⟨closureCell_subset_box hz i (path_in_closure c hρ ht),
      by simpa only [Metric.mem_closedBall,dist_zero_right] using c.speed_bound t ht⟩,
    c.time_margin t ht,c.quad_margin t ht⟩

def correctedCurve (γ : ℝ → Coord) (a b : Coord) (t : ℝ) : Coord := γ t+(1-t) • a+t • b
def correctedVelocity (ν : ℝ → Coord) (a b : Coord) (t : ℝ) : Coord := ν t+(b-a)

theorem corrected_derivative (γ ν : ℝ → Coord) (a b : Coord) (t : ℝ) (d : Fin 4)
    (hd : HasDerivAt (fun s => γ s d) (ν t d) t) :
    HasDerivAt (fun s => correctedCurve γ a b s d) (correctedVelocity ν a b t d) t := by
  have h0 := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const (a d)
  have h1 := (hasDerivAt_id t).mul_const (b d)
  convert (hd.add h0).add h1 using 1 <;>
    simp [correctedCurve,correctedVelocity,smul_eq_mul] <;> ring

theorem corrected_position_error (γ : ℝ → Coord) (a b : Coord) {ε t : ℝ}
    (ha : ‖a‖≤ε) (hb : ‖b‖≤ε) (ht : t∈Icc (0:ℝ) 1) :
    dist (correctedCurve γ a b t) (γ t)≤ε := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  rw [dist_eq_norm]
  have he : correctedCurve γ a b t-γ t=(1-t) • a+t • b := by unfold correctedCurve; abel
  rw [he]
  calc
    _ ≤ ‖(1-t) • a‖+‖t • b‖ := norm_add_le _ _
    _ = (1-t)*‖a‖+t*‖b‖ := by
      simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (by linarith : 0 ≤ 1-t)]
    _ ≤ (1-t)*ε+t*ε := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hb ht.1)
    _ = ε := by ring

theorem corrected_velocity_error (ν : ℝ → Coord) (a b : Coord) {ε : ℝ}
    (ha : ‖a‖≤ε) (hb : ‖b‖≤ε) (t : ℝ) :
    dist (correctedVelocity ν a b t) (ν t)≤2*ε := by
  rw [dist_eq_norm]
  have he : correctedVelocity ν a b t-ν t=b-a := by unfold correctedVelocity; abel
  rw [he]
  exact (norm_sub_le b a).trans (by linarith)

theorem cell_of_strict_coordinate_bounds (w a : ℝ) {x : Coord}
    (hx : ∀ d,low w a d < x d ∧ x d < low w a d+width w d) : x∈cell w a := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  unfold cell
  simp only [low,width,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  change Real.pi/3 < x 2 ∧ x 2 < Real.pi/3+Real.pi/3 at h2
  change a < x 3 ∧ x 3 < a+1 at h3
  exact ⟨by simpa using h0,⟨h1.1,by linarith [h1.2]⟩,⟨h2.1,by linarith [h2.2]⟩,h3⟩

theorem corrected_in_cell {m z i ρ B μ} (c : TimelikeCellPath m z i ρ B μ)
    (a b : Coord) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε < ρ)
    (ha : ‖a‖≤ε) (hb : ‖b‖≤ε) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    correctedCurve c.curve a b t∈cell (D3CountingMatter.atomMass z i) (labelOffset i) := by
  apply cell_of_strict_coordinate_bounds
  intro d
  have hin := c.inset t ht d
  have hd := (dist_pi_le_iff hε).mp (corrected_position_error c.curve a b ha hb ht) d
  rw [Real.dist_eq,abs_le] at hd
  constructor <;> linarith

/-- A chosen radius of an independently proved ACTUAL uniform cone tube.
No caller supplies a causal-order stability premise. -/
def coneRadius (m : ℝ → ℝ) (hm : Continuous m) (B μ : ℝ) (hμ : 0 < μ) : ℝ :=
  Classical.choose (uniform_cone_tube m hm B μ hμ)
theorem coneRadius_positive (m : ℝ → ℝ) (hm : Continuous m) (B μ : ℝ) (hμ : 0 < μ) :
    0 < coneRadius m hm B μ hμ := (Classical.choose_spec (uniform_cone_tube m hm B μ hμ)).1
theorem coneRadius_spec (m : ℝ → ℝ) (hm : Continuous m) (B μ : ℝ) (hμ : 0 < μ) :
    ∀ s∈marginStates m B μ,∀ s' : State,dist s' s ≤ coneRadius m hm B μ hμ → s'∈goodStates m μ :=
  (Classical.choose_spec (uniform_cone_tube m hm B μ hμ)).2

theorem corrected_good {m z i ρ B μ} (hm : Continuous m) (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (a b : Coord) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : 2*ε ≤ coneRadius m hm B μ hμ) (ha : ‖a‖≤ε) (hb : ‖b‖≤ε)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    (correctedCurve c.curve a b t,correctedVelocity c.velocity a b t)∈goodStates m μ := by
  apply coneRadius_spec m hm B μ hμ (c.curve t,c.velocity t) (path_state_in_margin hz c hρ ht)
  rw [Prod.dist_eq]
  apply max_le
  · exact (corrected_position_error c.curve a b ha hb ht).trans (by linarith)
  · exact (corrected_velocity_error c.velocity a b ha hb t).trans hsmall

/-- The actual accepted Arc is BUILT, including coordinate derivative,
pointwise regularity, future cone, and exact perturbed endpoints. -/
def endpointArc {m z i ρ B μ} (hm : Continuous m) (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (x' y' : Coord) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : 2*ε ≤ coneRadius m hm B μ hμ)
    (hx : dist x' (c.curve 0)≤ε) (hy : dist y' (c.curve 1)≤ε) : C2NativeEF.Arc m x' y' where
  curve := correctedCurve c.curve (x'-c.curve 0) (y'-c.curve 1)
  velocity := correctedVelocity c.velocity (x'-c.curve 0) (y'-c.curve 1)
  start := by simp [correctedCurve]
  finish := by simp [correctedCurve]
  inside := by
    intro t ht
    have hg := corrected_good hm hz c hρ hμ (x'-c.curve 0) (y'-c.curve 1)
      (ε:=ε) hε hsmall (by simpa only [dist_eq_norm] using hx)
      (by simpa only [dist_eq_norm] using hy) ht
    exact hg.1
  derivative := fun t ht d => corrected_derivative c.curve c.velocity
    (x'-c.curve 0) (y'-c.curve 1) t d (c.derivative t ht d)
  future := by
    intro t ht
    have hg := corrected_good hm hz c hρ hμ (x'-c.curve 0) (y'-c.curve 1)
      (ε:=ε) hε hsmall (by simpa only [dist_eq_norm] using hx)
      (by simpa only [dist_eq_norm] using hy) ht
    exact goodStates_future (m:=m) (μ:=μ)
      (s:=(correctedCurve c.curve (x'-c.curve 0) (y'-c.curve 1) t,
        correctedVelocity c.velocity (x'-c.curve 0) (y'-c.curve 1) t)) hμ hg

theorem endpointArc_strict_margin {m z i ρ B μ} (hm : Continuous m) (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (x' y' : Coord) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : 2*ε ≤ coneRadius m hm B μ hμ)
    (hx : dist x' (c.curve 0)≤ε) (hy : dist y' (c.curve 1)≤ε) :
    ∀ t∈Icc (0:ℝ) 1,
      C2NativeEF.pairing m ((endpointArc hm hz c hρ hμ x' y' hε hsmall hx hy).curve t)
        ((endpointArc hm hz c hρ hμ x' y' hε hsmall hx hy).velocity t)
        ((endpointArc hm hz c hρ hμ x' y' hε hsmall hx hy).velocity t)< -μ/2 := by
  intro t ht
  exact (corrected_good hm hz c hρ hμ (x'-c.curve 0) (y'-c.curve 1)
    (ε:=ε) hε hsmall (by simpa only [dist_eq_norm] using hx)
    (by simpa only [dist_eq_norm] using hy) (t:=t) ht).2.2

theorem strict_arc_advanced {m : ℝ → ℝ} {x y : Coord} (a : C2NativeEF.Arc m x y)
    (hq : ∀ t∈Icc (0:ℝ) 1,C2NativeEF.pairing m (a.curve t) (a.velocity t) (a.velocity t)<0) : x 0 < y 0 := by
  have hs : StrictMonoOn (fun t => a.curve t 0) (Icc (0:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    · intro t ht
      exact (a.derivative t ht 0).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t∈Icc (0:ℝ) 1 := interior_subset ht
      rw [(a.derivative t ht' 0).deriv]
      exact strictly_timelike_advanced_positive m _ _ (a.inside t ht') (a.future t ht') (hq t ht')
  have h := hs (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
    (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num) zero_lt_one
  simpa only [a.start,a.finish] using h



/- From immutable P4048 construction source. The ACTUAL native Fine n grid events recover robust
strict timelike comparisons. No generic/order-stability return is assumed. -/
open Set Filter Metric
open scoped BigOperators Topology
open C2MassRefinement C2EFVolumeCells

def nearEvent (z : D3CountingMatter.Parameter) (i : Fin 2) (n : ℕ) (x : Coord) : Fine n :=
  (i,some (quantize (D3CountingMatter.atomMass z i) (labelOffset i) n x))
theorem nearEvent_embedding (z : D3CountingMatter.Parameter) (i : Fin 2) (n : ℕ) (x : Coord) :
    fineEmbedding z n (nearEvent z i n x)=
      gridPoint (D3CountingMatter.atomMass z i) (labelOffset i) n
        (quantize (D3CountingMatter.atomMass z i) (labelOffset i) n x) := rfl
theorem nearEvent_error {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z)
    (i : Fin 2) (n : ℕ) {x : Coord}
    (hx : x∈closureCell (D3CountingMatter.atomMass z i) (labelOffset i)) :
    dist (fineEmbedding z n (nearEvent z i n x)) x ≤ 2/(N n:ℝ) :=
  quantization_error (chart_mass hz i) (labelOffset i) n hx
theorem nearEvent_native_mass_positive (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (i : Fin 2) (n : ℕ) (x : Coord) :
    0 < fineMeasure m z n {nearEvent z i n x} := fine_atom_positive m hz n _

def startPoint {m z i ρ B μ} (c : TimelikeCellPath m z i ρ B μ) (n : ℕ) : Coord :=
  fineEmbedding z n (nearEvent z i n (c.curve 0))
def finishPoint {m z i ρ B μ} (c : TimelikeCellPath m z i ρ B μ) (n : ℕ) : Coord :=
  fineEmbedding z n (nearEvent z i n (c.curve 1))

theorem startPoint_error {m z i ρ B μ} (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (n : ℕ) :
    dist (startPoint c n) (c.curve 0)≤2/(N n:ℝ) :=
  nearEvent_error hz i n (path_in_closure c hρ (by norm_num))
theorem finishPoint_error {m z i ρ B μ} (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (n : ℕ) :
    dist (finishPoint c n) (c.curve 1)≤2/(N n:ℝ) :=
  nearEvent_error hz i n (path_in_closure c hρ (by norm_num))

/-- A literal accepted Arc between deterministic actual source events. -/
def gridArc {m z i ρ B μ} (hm : Continuous m) (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (n : ℕ)
    (hn : 4/(N n:ℝ)≤coneRadius m hm B μ hμ) : C2NativeEF.Arc m (startPoint c n) (finishPoint c n) :=
  endpointArc hm hz c hρ hμ _ _ (show 0 ≤ 2/(N n:ℝ) by positivity)
    (by convert hn using 1 <;> ring) (startPoint_error hz c hρ n) (finishPoint_error hz c hρ n)

theorem gridArc_strict_margin {m z i ρ B μ} (hm : Continuous m) (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (n : ℕ)
    (hn : 4/(N n:ℝ)≤coneRadius m hm B μ hμ) :
    ∀ t∈Icc (0:ℝ) 1,C2NativeEF.pairing m
      ((gridArc hm hz c hρ hμ n hn).curve t) ((gridArc hm hz c hρ hμ n hn).velocity t)
      ((gridArc hm hz c hρ hμ n hn).velocity t)< -μ/2 := by
  exact endpointArc_strict_margin hm hz c hρ hμ _ _ (by positivity)
    (by convert hn using 1 <;> ring) (startPoint_error hz c hρ n) (finishPoint_error hz c hρ n)

theorem gridArc_approximation {m z i ρ B μ} (hm : Continuous m) (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (n : ℕ)
    (hn : 4/(N n:ℝ)≤coneRadius m hm B μ hμ) :
    ∀ t∈Icc (0:ℝ) 1,
      dist ((gridArc hm hz c hρ hμ n hn).curve t) (c.curve t)≤2/(N n:ℝ) ∧
      dist ((gridArc hm hz c hρ hμ n hn).velocity t) (c.velocity t)≤4/(N n:ℝ) := by
  intro t ht
  have h0 : ‖startPoint c n-c.curve 0‖≤2/(N n:ℝ) := by
    simpa [dist_eq_norm] using startPoint_error hz c hρ n
  have h1 : ‖finishPoint c n-c.curve 1‖≤2/(N n:ℝ) := by
    simpa [dist_eq_norm] using finishPoint_error hz c hρ n
  constructor
  · exact corrected_position_error c.curve _ _ h0 h1 ht
  · convert corrected_velocity_error c.velocity _ _ h0 h1 t using 1 <;> ring

theorem gridArc_in_actual_cell {m z i ρ B μ} (hm : Continuous m) (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (n : ℕ)
    (hn : 4/(N n:ℝ)≤coneRadius m hm B μ hμ) (hcell : 2/(N n:ℝ)<ρ) :
    ∀ t∈Icc (0:ℝ) 1,(gridArc hm hz c hρ hμ n hn).curve t∈
      cell (D3CountingMatter.atomMass z i) (labelOffset i) := by
  intro t ht
  exact corrected_in_cell c _ _ (by positivity) hcell
    (by simpa [dist_eq_norm] using startPoint_error hz c hρ n)
    (by simpa [dist_eq_norm] using finishPoint_error hz c hρ n) ht

theorem native_strict_order_return {m z i ρ B μ} (hm : Continuous m) (hz : D3CountingMatter.chart z)
    (c : TimelikeCellPath m z i ρ B μ) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (n : ℕ)
    (hn : 4/(N n:ℝ)≤coneRadius m hm B μ hμ) :
    (fineOrder m hz n).lt (nearEvent z i n (c.curve 0)) (nearEvent z i n (c.curve 1)) := by
  change C2NativeEF.causal m (startPoint c n) (finishPoint c n) ∧
    ¬C2NativeEF.causal m (finishPoint c n) (startPoint c n)
  constructor
  · exact Relation.ReflTransGen.single ⟨gridArc hm hz c hρ hμ n hn⟩
  · intro hrev
    have hr := (C2NativeEF.causal_invariant hrev).1
    have hf := strict_arc_advanced (gridArc hm hz c hρ hμ n hn) (fun t ht =>
      (gridArc_strict_margin hm hz c hρ hμ n hn t ht).trans (by linarith))
    linarith

theorem mesh_four_tendsto_zero : Tendsto (fun n => 4/(N n:ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 2).mpr (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  convert h using 1
  ext n
  simp only [N,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  have hn2 : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp [hn2] <;> ring

/-- Uniform all-original-chart/all-cell/all-path quantifiers. The threshold
depends on m,rho,B,mu only, not on z,i or the chosen admitted path. No lower
mass/volume cutoff and no order-stability premise is supplied by the caller. -/
theorem uniform_native_timelike_comparison (m : ℝ → ℝ) (hm : Continuous m)
    (ρ B μ : ℝ) (hρ : 0 < ρ) (_hB : 0 ≤ B) (hμ : 0 < μ) :
    ∃ n₀ : ℕ,∀ n ≥ n₀,∀ z : D3CountingMatter.Parameter,∀ hz : D3CountingMatter.chart z,
      ∀ i : Fin 2,∀ c : TimelikeCellPath m z i ρ B μ,
      (fineOrder m hz n).lt (nearEvent z i n (c.curve 0)) (nearEvent z i n (c.curve 1)) ∧
      dist (startPoint c n) (c.curve 0)≤2/(N n:ℝ) ∧
      dist (finishPoint c n) (c.curve 1)≤2/(N n:ℝ) ∧
      ∃ a : C2NativeEF.Arc m (startPoint c n) (finishPoint c n),
        ∀ t∈Icc (0:ℝ) 1,a.curve t∈cell (D3CountingMatter.atomMass z i) (labelOffset i) ∧
          dist (a.curve t) (c.curve t)≤2/(N n:ℝ) ∧
          dist (a.velocity t) (c.velocity t)≤4/(N n:ℝ) ∧
          C2NativeEF.pairing m (a.curve t) (a.velocity t) (a.velocity t)< -μ/2 := by
  have hδ := coneRadius_positive m hm B μ hμ
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp
    (mesh_four_tendsto_zero.eventually (Iio_mem_nhds (lt_min hρ hδ)))
  refine ⟨n₀,?_⟩
  intro n hnn z hz i c
  have hmesh := hn n hnn
  have hcone : 4/(N n:ℝ)≤coneRadius m hm B μ hμ :=
    hmesh.le.trans (min_le_right _ _)
  have hcell : 2/(N n:ℝ)<ρ := by
    have hmρ := hmesh.trans_le (min_le_left _ _)
    have hN := N_real_positive n
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by norm_num : (2:ℝ)≤4) hN.le) hmρ
  refine ⟨native_strict_order_return hm hz c hρ.le hμ n hcone,
    startPoint_error hz c hρ.le n,finishPoint_error hz c hρ.le n,
    gridArc hm hz c hρ.le hμ n hcone,?_⟩
  intro t ht
  exact ⟨gridArc_in_actual_cell hm hz c hρ.le hμ n hcone hcell t ht,
    (gridArc_approximation hm hz c hρ.le hμ n hcone t ht).1,
    (gridArc_approximation hm hz c hρ.le hμ n hcone t ht).2,
    gridArc_strict_margin hm hz c hρ.le hμ n hcone t ht⟩



/- From immutable P4048 construction source. Independently earned partial reverse controls, using
all-admitted-path invariants. These do NOT assert full two-sided causal-order
or metric convergence, causal convexity, or standard global recognition. -/
open Set Filter Metric
open scoped BigOperators Topology
open C2MassRefinement C2EFVolumeCells

theorem nearEvent_coordinate_error {z : D3CountingMatter.Parameter} (hz : D3CountingMatter.chart z)
    (i : Fin 2) (n : ℕ) {x : Coord}
    (hx : x∈closureCell (D3CountingMatter.atomMass z i) (labelOffset i)) (d : Fin 4) :
    |fineEmbedding z n (nearEvent z i n x) d-x d|≤2/(N n:ℝ) := by
  have h := (dist_pi_le_iff (by positivity : 0 ≤ 2/(N n:ℝ))).mp (nearEvent_error hz i n hx) d
  simpa only [Real.dist_eq] using h

/-- A strictly reversed advanced-time comparison is excluded for EVERY
admitted causal path, including paths leaving the cell, once4/N is below its gap. -/
theorem reverse_advanced_gap_excludes (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (i j : Fin 2) (n : ℕ) {x y : Coord}
    (hx : x∈closureCell (D3CountingMatter.atomMass z i) (labelOffset i))
    (hy : y∈closureCell (D3CountingMatter.atomMass z j) (labelOffset j))
    {η : ℝ} (hgap : η ≤ x 0-y 0) (hmesh : 4/(N n:ℝ)<η) :
    ¬(fineOrder m hz n).le (nearEvent z i n x) (nearEvent z j n y) := by
  intro hord
  change C2NativeEF.causal m _ _ at hord
  have ht := (C2NativeEF.causal_invariant hord).1
  have hxe := abs_le.mp (nearEvent_coordinate_error hz i n hx 0)
  have hye := abs_le.mp (nearEvent_coordinate_error hz j n hy 0)
  have hfour : 4/(N n:ℝ)=2/(N n:ℝ)+2/(N n:ℝ) := by ring
  rw [hfour] at hmesh
  linarith [hxe.1,hxe.2,hye.1,hye.2]

theorem uniform_reverse_advanced_gap (η : ℝ) (hη : 0 < η) :
    ∃ n₀ : ℕ,∀ n ≥ n₀,∀ m : ℝ → ℝ,∀ z : D3CountingMatter.Parameter,
      ∀ hz : D3CountingMatter.chart z,∀ i j : Fin 2,∀ x y : Coord,
      x∈closureCell (D3CountingMatter.atomMass z i) (labelOffset i) →
      y∈closureCell (D3CountingMatter.atomMass z j) (labelOffset j) →
      η ≤ x 0-y 0 → ¬(fineOrder m hz n).le (nearEvent z i n x) (nearEvent z j n y) := by
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp (mesh_four_tendsto_zero.eventually (Iio_mem_nhds hη))
  exact ⟨n₀,fun n hnn m z hz i j x y hx hy hgap =>
    reverse_advanced_gap_excludes m hz i j n hx hy hgap (hn n hnn)⟩

/-- Time quantization is literally identical in every sector/cell. This
preserves exact equal-v comparisons under the declared deterministic protocol. -/
theorem nearEvent_time_synchronized (z : D3CountingMatter.Parameter) (i j : Fin 2) (n : ℕ)
    (x y : Coord) (hxy : x 0=y 0) :
    fineEmbedding z n (nearEvent z i n x) 0=fineEmbedding z n (nearEvent z j n y) 0 := by
  rw [nearEvent_embedding,nearEvent_embedding]
  change (0:ℝ)+1*(((min (Nat.floor ((N n:ℝ)*(x 0-0)/1)) (N n-1):ℕ):ℝ)+1/2)/(N n:ℝ)=
    (0:ℝ)+1*(((min (Nat.floor ((N n:ℝ)*(y 0-0)/1)) (N n-1):ℕ):ℝ)+1/2)/(N n:ℝ)
  rw [hxy]

/-- Partial angular reverse control, retaining EXACT equal advanced time.
It is not asserted robust when the input time equality is perturbed. -/
theorem same_advanced_angular_separation (m : ℝ → ℝ) {z : D3CountingMatter.Parameter}
    (hz : D3CountingMatter.chart z) (i j : Fin 2) (n : ℕ) {x y : Coord}
    (hx : x∈closureCell (D3CountingMatter.atomMass z i) (labelOffset i))
    (hy : y∈closureCell (D3CountingMatter.atomMass z j) (labelOffset j))
    (hxy : x 0=y 0) (d : Fin 4) (hd : d=2 ∨ d=3)
    {η : ℝ} (hgap : η≤|x d-y d|) (hmesh : 4/(N n:ℝ)<η) :
    ¬(fineOrder m hz n).le (nearEvent z i n x) (nearEvent z j n y) := by
  intro hord
  change C2NativeEF.causal m _ _ at hord
  have ht := nearEvent_time_synchronized z i j n x y hxy
  have ha := (C2NativeEF.causal_invariant hord).2 ht
  have he : fineEmbedding z n (nearEvent z i n x) d=fineEmbedding z n (nearEvent z j n y) d := by
    rcases hd with rfl | rfl
    · exact ha.1
    · exact ha.2
  have hxe := abs_le.mp (nearEvent_coordinate_error hz i n hx d)
  have hye := abs_le.mp (nearEvent_coordinate_error hz j n hy d)
  have hb : |x d-y d|≤4/(N n:ℝ) := by
    rw [show 4/(N n:ℝ)=2/(N n:ℝ)+2/(N n:ℝ) by ring]
    apply abs_le.mpr
    constructor <;> linarith [hxe.1,hxe.2,hye.1,hye.2]
  linarith

/-- A necessary outer-limit condition only. No full causal relation-closure
or causally-convex/global return is inferred from the closed time inequality. -/
theorem sampled_comparison_limit_advanced (m : ℝ → ℝ) (z : ℕ → D3CountingMatter.Parameter)
    (hz : ∀ n,D3CountingMatter.chart (z n)) (e f : ∀ n,Fine n) {x y : Coord}
    (hx : Tendsto (fun n => fineEmbedding (z n) n (e n)) atTop (𝓝 x))
    (hy : Tendsto (fun n => fineEmbedding (z n) n (f n)) atTop (𝓝 y))
    (ho : ∀ n,(fineOrder m (hz n) n).le (e n) (f n)) : x 0 ≤ y 0 := by
  have hxt := ((continuous_apply (0:Fin 4)).tendsto x).comp hx
  have hyt := ((continuous_apply (0:Fin 4)).tendsto y).comp hy
  apply le_of_tendsto_of_tendsto hxt hyt
  exact Eventually.of_forall (fun n => (C2NativeEF.causal_invariant (ho n)).1)



/- From immutable P4048 construction source. Nonempty applicability witness in the ACTUAL original
chart/cells and checked static EF profile; no new toy metric or carrier. -/
open Set Filter Metric
open scoped BigOperators Topology
open C2MassRefinement C2EFVolumeCells

def exampleParameter : D3CountingMatter.Parameter := (1/2,1/4)
theorem example_chart : D3CountingMatter.chart exampleParameter := by
  norm_num [D3CountingMatter.chart,exampleParameter]

def exampleRho : ℝ :=
  min (1/4) (min (2-lower (1/2)) (min (upper (1/2)-2) (Real.pi/6)))/2

theorem exampleRho_bounds : 0 < exampleRho ∧ exampleRho ≤ 1/4 ∧
    exampleRho ≤ 2-lower (1/2) ∧ exampleRho ≤ upper (1/2)-2 ∧ exampleRho ≤ Real.pi/6 := by
  have hg := radial_geometry (w:=1/2) (by norm_num)
  let d := min (1/4:ℝ) (min (2-lower (1/2)) (min (upper (1/2)-2) (Real.pi/6)))
  have hd : 0 < d := lt_min (by norm_num) (lt_min (by linarith [hg.2.1])
    (lt_min (by linarith [hg.2.2.1]) (by positivity)))
  have h0 : d ≤ 1/4 := min_le_left _ _
  have h1 : d ≤ 2-lower (1/2) := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : d ≤ upper (1/2)-2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : d ≤ Real.pi/6 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  change 0 < d/2 ∧ d/2 ≤ 1/4 ∧ d/2 ≤ 2-lower (1/2) ∧ d/2 ≤ upper (1/2)-2 ∧ d/2 ≤ Real.pi/6
  constructor
  · positivity
  · constructor
    · linarith
    · constructor
      · linarith
      · constructor <;> linarith

def exampleCurve (i : Fin 2) (t : ℝ) : Coord := ![1/4+t/2,2,Real.pi/2,labelOffset i+1/2]
def exampleVelocity (_ : ℝ) : Coord := ![1/2,0,0,0]

/-- An actual strictly timelike vertical static EF path, with real analytic
cell-dependent interior clearance, speed<=1 and actual margin mu=1/32. -/
def examplePath (i : Fin 2) : TimelikeCellPath C2LorentzTargets.staticMass exampleParameter i exampleRho 1 (1/32) where
  curve := exampleCurve i
  velocity := exampleVelocity
  derivative := by
    intro t ht d
    fin_cases d
    · change HasDerivAt (fun s : ℝ => (1/4:ℝ)+s/2) (1/2) t
      exact ((hasDerivAt_id t).div_const 2).const_add (1/4:ℝ)
    · simpa [exampleCurve,exampleVelocity] using hasDerivAt_const t (2:ℝ)
    · simpa [exampleCurve,exampleVelocity] using hasDerivAt_const t (Real.pi/2)
    · simpa [exampleCurve,exampleVelocity] using hasDerivAt_const t (labelOffset i+1/2)
  inset := by
    intro t ht d
    have hρ := exampleRho_bounds
    fin_cases i <;> fin_cases d <;>
      simp [exampleParameter,D3CountingMatter.atomMass,exampleCurve,low,width,labelOffset] <;>
      constructor <;> linarith [ht.1,ht.2,hρ.2.1,hρ.2.2.1,hρ.2.2.2.1,hρ.2.2.2.2]
  speed_bound := by
    intro t ht
    have h : dist (exampleVelocity t) 0 ≤ 1 := by
      apply (dist_pi_le_iff (by norm_num : (0:ℝ)≤1)).mpr
      intro d
      fin_cases d <;> norm_num [exampleVelocity,Real.dist_eq]
    simpa only [dist_zero_right] using h
  time_margin := by
    intro t ht
    norm_num [coneTime,C2NativeEF.unframe,C2NativeEF.lapse,C2LorentzTargets.staticMass,
      exampleCurve,exampleVelocity,Matrix.vecHead,Matrix.vecTail]
  quad_margin := by
    intro t ht
    change -(1-(2:ℝ)*(3/4)/2)*(1/2)*(1/2)+(1/2)*0+0*(1/2)+
      2^2*0*0+2^2*(Real.sin (Real.pi/2))^2*0*0 ≤ -(1/32)
    norm_num

theorem example_eventual_strict_comparisons : ∃ n₀ : ℕ,∀ n ≥ n₀,∀ i : Fin 2,
    (fineOrder C2LorentzTargets.staticMass example_chart n).lt
      (nearEvent exampleParameter i n ((examplePath i).curve 0))
      (nearEvent exampleParameter i n ((examplePath i).curve 1)) := by
  obtain ⟨n₀,hn⟩ := uniform_native_timelike_comparison C2LorentzTargets.staticMass
    C2LorentzTargets.staticMass_smooth.continuous exampleRho 1 (1/32)
    exampleRho_bounds.1 (by norm_num) (by norm_num)
  exact ⟨n₀,fun n hnn i => (hn n hnn exampleParameter example_chart i (examplePath i)).1⟩


end SixBirdsQGGR.Continuum.C2NativeOrderLimit
