import SixBirdsQGGR.Continuum.KerrNativeConeSampleRealization
import SixBirdsQGGR.Continuum.KerrNativePointwiseDensityReadout
import SixBirdsQGGR.Continuum.KerrNativeMixedMeasurement

/-!
P5779. Original V2.C2.JOINT / V2.C2.FAMILY. SOURCE ONLY, UNCOMPILED.
P5771 PointwiseDensityReadout is a delivered pending source dependency.
Root owns its qualification and this packet's first compiler/axiom gates.
First earn cone scales/cutoffs INDEPENDENTLY of every extra stage lower bound.
Then max-merge the actual earned shrinking-region density cutoffs. One SAME
cofinal original stage supports all countably many fixed cone probes, actual
normalized selected-cell density, and the actual native fixed-word mixed
finite-source operator/complex-Born/probability returns. No target limit is a
record field. No metric-candidate existence, whole-field topology/compactness,
physical preparation/admission, named BH matching/units or C2 closure follows.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function Metric MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeCommonWitness
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection C2KerrNativeLocalOrders
open C2KerrNativeTimelikeSampling C2KerrNativeConeSampleRealization
open C2KerrNativeGlobalMeasure C2KerrNativeRegionMass
open C2KerrNativeCellQuantum C2KerrNativeMixedContinuum
open C2KerrNativeMeasurementLimit C2KerrNativeMixedMeasurement

variable (P : Parameters) (a : Piece) (p : Sphere) (u0 : Coord)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- The SAME δ and earned cone cutoffs work for EVERY extra lower bound B.
After B is supplied, actual original labels are chosen at
stage(k)=max(max(k,Ncone(k)),B(k)). No old finite labels are transported to
new stages. Inactive probes use an earned reflexive pair at that SAME stage. -/
theorem countable_cone_realization_with_extra_cutoff
    (hu0 : u0 ∈ (allChart P a p).target) (V : ℕ → Coord)
    (hclosed : ∀ m, coordinateNorm P a p u0 (V m) ≤ 0 ∧
      coordinateOrientation P a p u0 (V m) ≤ 0) :
    ∃ (δ : ℕ → ℝ) (Ncone : ℕ → ℕ),
      (∀ k, 0 < δ k) ∧ (∀ k, δ k < 1/((k : ℝ)+1)) ∧
      Tendsto δ atTop (𝓝 0) ∧
      ∀ B : ℕ → ℕ,
        ∃ (stage : ℕ → ℕ)
          (i j : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k)),
          (∀ k, stage k = max (max k (Ncone k)) (B k)) ∧
          (∀ k, max k (B k) ≤ stage k) ∧ Tendsto stage atTop atTop ∧
          (∀ k m, @LE.le _
            (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE
              (i k m) (j k m)) ∧
          (∀ k m, m ≤ k →
            ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)-u0‖ <
              2*(1/((k : ℝ)+1)) ∧
            ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
              allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val))-V m‖ <
                (1/((k : ℝ)+1))*(1+‖timeCoordinates P a p u0‖)) ∧
          (∀ m,
            Tendsto (fun k => allChart P a p
              (C2KerrNativeSampling.site P (stage k) (i k m).val)) atTop (𝓝 u0) ∧
            Tendsto (fun k => (δ k)⁻¹ •
              (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
                allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)))
              atTop (𝓝 (V m))) := by
  let b : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hb : ∀ k, 0 < b k := by intro k; dsimp [b]; positivity
  have hb0 : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose δ hδ hδb hlate using
    (fun k => finite_closed_sample_control P a p u0 hu0 V hclosed k (b k) (hb k))
  choose Ncone hN using (fun k => eventually_atTop.mp (hlate k))
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun k => (hδ k).le))
      (Eventually.of_forall (fun k => (hδb k).le)) hb0
  refine ⟨δ,Ncone,hδ,hδb,hδ0,?_⟩
  intro B
  let stage : ℕ → ℕ := fun k => max (max k (Ncone k)) (B k)
  have hk : ∀ k, k ≤ stage k := fun k =>
    (le_max_left k (Ncone k)).trans (le_max_left _ _)
  have hB : ∀ k, max k (B k) ≤ stage k := fun k =>
    max_le (hk k) (le_max_right _ _)
  have hcontrol : ∀ k, ∀ m : Fin (k+1),
      ∃ i j : C2KerrNativeSampling.PatchSample P a p u0 (stage k),
        @LE.le _ (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE i j ∧
        ‖allChart P a p (C2KerrNativeSampling.site P (stage k) i.val)-u0‖ < 2*b k ∧
        ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) j.val)-
          allChart P a p (C2KerrNativeSampling.site P (stage k) i.val))-V m.val‖ <
            b k*(1+‖timeCoordinates P a p u0‖) := by
    intro k
    exact hN k (stage k) ((le_max_right k (Ncone k)).trans (le_max_left _ _))
  choose ii jj hij hstart herror using hcontrol
  let I : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k) :=
    fun k m => if h : m ≤ k then ii k ⟨m,Nat.lt_succ_iff.mpr h⟩ else ii k 0
  let J : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k) :=
    fun k m => if h : m ≤ k then jj k ⟨m,Nat.lt_succ_iff.mpr h⟩ else ii k 0
  have hactive (k m : ℕ) (h : m ≤ k) :
      ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (I k m).val)-u0‖ < 2*b k ∧
      ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) (J k m).val)-
        allChart P a p (C2KerrNativeSampling.site P (stage k) (I k m).val))-V m‖ <
          b k*(1+‖timeCoordinates P a p u0‖) := by
    simp (config := {congrConsts := false}) only [I,J,dif_pos h]
    exact ⟨hstart k ⟨m,Nat.lt_succ_iff.mpr h⟩,herror k ⟨m,Nat.lt_succ_iff.mpr h⟩⟩
  refine ⟨stage,I,J,(fun _ => rfl),hB,tendsto_atTop_mono hk tendsto_id,?_,hactive,?_⟩
  · intro k m
    by_cases h : m ≤ k
    · simp (config := {congrConsts := false}) only [I,J,dif_pos h]
      exact hij k ⟨m,Nat.lt_succ_iff.mpr h⟩
    · simp (config := {congrConsts := false}) only [I,J,dif_neg h]
      apply (C2KerrNativeSampling.patch_order_return P a p u0 (stage k) _ _).mpr
      exact Relation.ReflTransGen.refl
  · intro m
    have hact : ∀ᶠ k in atTop, m ≤ k := eventually_ge_atTop m
    have hstart0 : Tendsto (fun k => 2*b k) atTop (𝓝 0) := by
      simpa (config := {congrConsts := false}) only [mul_zero] using tendsto_const_nhds.mul hb0
    have herr0 : Tendsto (fun k => b k*(1+‖timeCoordinates P a p u0‖)) atTop (𝓝 0) := by
      simpa (config := {congrConsts := false}) only [zero_mul] using hb0.mul tendsto_const_nhds
    constructor
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (hact.mono (fun k hk => (hactive k m hk).1.le)) hstart0
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (hact.mono (fun k hk => (hactive k m hk).2.le)) herr0

/-- Actual common geometry witness. The pointwise density cutoffs are EARNED
by P5771, then inserted into the flexible cone theorem as B. All normalized
shrinking-region masses and ordered secants use LITERALLY stage(k). -/
theorem common_geometry_density_witness
    (hu0 : u0 ∈ (allChart P a p).target) (V : ℕ → Coord)
    (hclosed : ∀ m, coordinateNorm P a p u0 (V m) ≤ 0 ∧
      coordinateOrientation P a p u0 (V m) ≤ 0) :
    ∃ (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (Ndensity Ncone stage : ℕ → ℕ)
      (δ : ℕ → ℝ)
      (i j : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k)),
      (∀ k, stage k = max (max k (Ncone k)) (Ndensity k)) ∧
      (∀ k, max k (Ndensity k) ≤ stage k) ∧ Tendsto stage atTop atTop ∧
      (∀ k, 0 < δ k) ∧ (∀ k, δ k < 1/((k : ℝ)+1)) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k,
        (allChart P a p).symm u0 ∈ A k ∧ IsOpen (A k) ∧ MeasurableSet (A k) ∧
        IsCompact (closure (A k)) ∧ nativeVolume P (frontier (A k)) = 0 ∧
        A k ⊆ (allChart P a p).source ∧
        coordinateSet P a p (A k) ⊆ ball u0 (1/((k : ℝ)+1)) ∧
        d k = (volume (coordinateSet P a p (A k))).toReal ∧ 0 < d k ∧
        volume (coordinateSet P a p (A k)) < ∞ ∧
        (nativeVolume P (A k)).toReal = ∫ u in coordinateSet P a p (A k),
          C2KerrNativeDensityTransport.density P a p u ∧
        (∀ u ∈ coordinateSet P a p (A k),
          |C2KerrNativeDensityTransport.density P a p u-
            C2KerrNativeDensityTransport.density P a p u0| < 1/((k : ℝ)+1)) ∧
        |(nativeVolume P (A k)).toReal/d k-
          C2KerrNativeDensityTransport.density P a p u0| ≤ 1/((k : ℝ)+1)) ∧
      (∀ k m, @LE.le _
        (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE
          (i k m) (j k m)) ∧
      (∀ k m, m ≤ k →
        ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)-u0‖ <
          2*(1/((k : ℝ)+1)) ∧
        ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
          allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val))-V m‖ <
            (1/((k : ℝ)+1))*(1+‖timeCoordinates P a p u0‖)) ∧
      (∀ m,
        Tendsto (fun k => allChart P a p
          (C2KerrNativeSampling.site P (stage k) (i k m).val)) atTop (𝓝 u0) ∧
        Tendsto (fun k => (δ k)⁻¹ •
          (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
            allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)))
          atTop (𝓝 (V m))) ∧
      (∀ k, |selectedMass P (stage k) (A k)-(nativeVolume P (A k)).toReal| <
        d k/((k : ℝ)+1)) ∧
      Tendsto (fun k => selectedMass P (stage k) (A k)/d k) atTop
        (𝓝 (C2KerrNativeDensityTransport.density P a p u0)) := by
  obtain ⟨A,d,Ndensity,hregions,_,hcutoff,hreadout⟩ :=
    C2KerrNativePointwiseDensityReadout.pointwise_density_from_original_selected_masses
      P a p u0 hu0
  obtain ⟨δ,Ncone,hδ,hδb,hδ0,hflex⟩ :=
    countable_cone_realization_with_extra_cutoff P a p u0 hu0 V hclosed
  obtain ⟨stage,i,j,hformula,hbound,hcofinal,horder,hactive,hlim⟩ := hflex Ndensity
  refine ⟨A,d,Ndensity,Ncone,stage,δ,i,j,hformula,hbound,hcofinal,hδ,hδb,hδ0,
    hregions,horder,hactive,hlim,?_,hreadout stage hbound⟩
  intro k
  exact hcutoff k (stage k) ((le_max_right k (Ndensity k)).trans (hbound k))

variable (Mat : Type) [Fintype Mat] [DecidableEq Mat]

/-- Same literal stage as the cone/density witness, now with ORIGINAL finite
mixed source matrices and their genuine full-K lifts. The ensemble cutoff is
also stage(k). Bulk support of EVERY arbitrary entangled BulkField ensemble
is earned by the accepted native theorem, not supplied as a new premise. -/
theorem common_native_mixed_measurement_witness
    (hu0 : u0 ∈ (allChart P a p).target) (V : ℕ → Coord)
    (hclosed : ∀ m, coordinateNorm P a p u0 (V m) ≤ 0 ∧
      coordinateOrientation P a p u0 (V m) ≤ 0)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P)) :
    let e := bulkFieldEnsemble P Mat v
    ∃ (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (Ndensity Ncone stage : ℕ → ℕ)
      (δ : ℕ → ℝ)
      (i j : (k : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u0 (stage k)),
      (∀ k, stage k = max (max k (Ncone k)) (Ndensity k)) ∧
      (∀ k, max k (Ndensity k) ≤ stage k) ∧ Tendsto stage atTop atTop ∧
      (∀ k, 0 < δ k) ∧ (∀ k, δ k < 1/((k : ℝ)+1)) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ k,
        (allChart P a p).symm u0 ∈ A k ∧ IsOpen (A k) ∧ MeasurableSet (A k) ∧
        IsCompact (closure (A k)) ∧ nativeVolume P (frontier (A k)) = 0 ∧
        A k ⊆ (allChart P a p).source ∧
        coordinateSet P a p (A k) ⊆ ball u0 (1/((k : ℝ)+1)) ∧
        d k = (volume (coordinateSet P a p (A k))).toReal ∧ 0 < d k ∧
        volume (coordinateSet P a p (A k)) < ∞ ∧
        (nativeVolume P (A k)).toReal = ∫ u in coordinateSet P a p (A k),
          C2KerrNativeDensityTransport.density P a p u ∧
        (∀ u ∈ coordinateSet P a p (A k),
          |C2KerrNativeDensityTransport.density P a p u-
            C2KerrNativeDensityTransport.density P a p u0| < 1/((k : ℝ)+1)) ∧
        |(nativeVolume P (A k)).toReal/d k-
          C2KerrNativeDensityTransport.density P a p u0| ≤ 1/((k : ℝ)+1)) ∧
      (∀ k m, @LE.le _
        (C2KerrNativeSampling.patchSampleOrder P a p u0 (stage k)).toPreorder.toLE
          (i k m) (j k m)) ∧
      (∀ k m, m ≤ k →
        ‖allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)-u0‖ <
          2*(1/((k : ℝ)+1)) ∧
        ‖(δ k)⁻¹ • (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
          allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val))-V m‖ <
            (1/((k : ℝ)+1))*(1+‖timeCoordinates P a p u0‖)) ∧
      (∀ m,
        Tendsto (fun k => allChart P a p
          (C2KerrNativeSampling.site P (stage k) (i k m).val)) atTop (𝓝 u0) ∧
        Tendsto (fun k => (δ k)⁻¹ •
          (allChart P a p (C2KerrNativeSampling.site P (stage k) (j k m).val)-
            allChart P a p (C2KerrNativeSampling.site P (stage k) (i k m).val)))
          atTop (𝓝 (V m))) ∧
      (∀ k, |selectedMass P (stage k) (A k)-(nativeVolume P (A k)).toReal| <
        d k/((k : ℝ)+1)) ∧
      Tendsto (fun k => selectedMass P (stage k) (A k)/d k) atTop
        (𝓝 (C2KerrNativeDensityTransport.density P a p u0)) ∧
      (∀ k, outcomeMatrix P Mat e.amplitude w (stage k) (stage k) =
        sourceWordMatrix P Mat (stage k) w *
          normalizedSourceMatrix P Mat e.amplitude (stage k) (stage k) *
            (sourceWordMatrix P Mat (stage k) w).conjTranspose) ∧
      (∀ᶠ k in atTop, 0 < sourceMass P Mat e.amplitude (stage k) (stage k) ∧
        probability P Mat e.amplitude w (stage k) (stage k) ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun k => FiniteOperator.lift (fieldIsometry P Mat (stage k))
        (outcomeMatrix P Mat e.amplitude w (stage k) (stage k))) atTop
          (𝓝 (density (targetAmplitude P Mat e.amplitude w))) ∧
      (∀ R : K P Mat →L[ℂ] K P Mat, Tendsto (fun k =>
        FiniteOperator.readout (fieldIsometry P Mat (stage k)) R
          (outcomeMatrix P Mat e.amplitude w (stage k) (stage k))) atTop
            (𝓝 (born (targetAmplitude P Mat e.amplitude w) R))) ∧
      Tendsto (fun k => probability P Mat e.amplitude w (stage k) (stage k)) atTop
        (𝓝 (mass (targetAmplitude P Mat e.amplitude w))) := by
  dsimp only
  obtain ⟨A,d,Ndensity,Ncone,stage,δ,i,j,hformula,hbound,hcofinal,hδ,hδb,hδ0,
    hregions,horder,hactive,hlim,herror,hdensity⟩ :=
      common_geometry_density_witness P a p u0 hu0 V hclosed
  have hq := native_bulk_mixed_measurement_return P Mat v w (fun n => n) tendsto_id
  have hm := hcofinal.eventually
    (sourceMass_eventually_positive P Mat (bulkFieldEnsemble P Mat v)
      (bulkFieldEnsemble_supported P Mat v) (fun n => n) tendsto_id)
  refine ⟨A,d,Ndensity,Ncone,stage,δ,i,j,hformula,hbound,hcofinal,hδ,hδb,hδ0,
    hregions,horder,hactive,hlim,herror,hdensity,?_,?_,?_,?_,?_⟩
  · intro k
    exact outcomeMatrix_actual_update P Mat (bulkFieldEnsemble P Mat v).amplitude
      w (stage k) (stage k)
  · filter_upwards [hm] with k hk
    exact ⟨hk,probability_mem_Icc P Mat (bulkFieldEnsemble P Mat v).amplitude
      w (stage k) (stage k) hk⟩
  · exact hq.1.comp hcofinal
  · intro R
    exact (hq.2.1 R).comp hcofinal
  · exact hq.2.2.comp hcofinal

/-- A positive-probability posterior on THE SUPPLIED SAME common stage.
There is no second schedule. For any stage returned above, pass its earned
hcofinal. Early zero masses are permitted; trace-one posterior interpretation
is earned only on the displayed eventual positive tail. -/
theorem same_stage_positive_posterior_return
    (stage : ℕ → ℕ) (hcofinal : Tendsto stage atTop atTop)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (hp : 0 < mass (targetAmplitude P Mat (bulkFieldEnsemble P Mat v).amplitude w)) :
    let e := bulkFieldEnsemble P Mat v
    (∀ᶠ k in atTop,
      0 < sourceMass P Mat e.amplitude (stage k) (stage k) ∧
      0 < postMass P Mat e.amplitude w (stage k) (stage k)) ∧
    Tendsto (fun k => FiniteOperator.lift (fieldIsometry P Mat (stage k))
      (normalizedSourceMatrix P Mat (postInput P Mat e.amplitude w (stage k))
        (stage k) (stage k))) atTop
      (𝓝 (((mass (targetAmplitude P Mat e.amplitude w))⁻¹ : ℂ) •
        density (targetAmplitude P Mat e.amplitude w))) ∧
    ∀ R : K P Mat →L[ℂ] K P Mat, Tendsto (fun k =>
      FiniteOperator.readout (fieldIsometry P Mat (stage k)) R
        (normalizedSourceMatrix P Mat (postInput P Mat e.amplitude w (stage k))
          (stage k) (stage k))) atTop
      (𝓝 (((mass (targetAmplitude P Mat e.amplitude w))⁻¹ : ℂ) *
        born (targetAmplitude P Mat e.amplitude w) R)) := by
  dsimp only
  have h := native_bulk_positive_posterior_return P Mat v w (fun n => n) tendsto_id hp
  refine ⟨hcofinal.eventually h.1,h.2.1.comp hcofinal,?_⟩
  intro R
  exact (h.2.2 R).comp hcofinal

/-- Zero limiting probability on THE SAME stage gives vanishing outcome
operators, all fixed bounded COMPLEX readouts and probability. It gives no
normalized posterior limit and assumes no positive early finite masses. -/
theorem same_stage_zero_probability_return
    (stage : ℕ → ℕ) (hcofinal : Tendsto stage atTop atTop)
    (v : Ensemble (BulkField P Mat)) (w : List (Letter P))
    (hp : mass (targetAmplitude P Mat (bulkFieldEnsemble P Mat v).amplitude w) = 0) :
    let e := bulkFieldEnsemble P Mat v
    Tendsto (fun k => FiniteOperator.lift (fieldIsometry P Mat (stage k))
      (outcomeMatrix P Mat e.amplitude w (stage k) (stage k))) atTop (𝓝 0) ∧
    (∀ R : K P Mat →L[ℂ] K P Mat, Tendsto (fun k =>
      FiniteOperator.readout (fieldIsometry P Mat (stage k)) R
        (outcomeMatrix P Mat e.amplitude w (stage k) (stage k))) atTop (𝓝 0)) ∧
    Tendsto (fun k => probability P Mat e.amplitude w (stage k) (stage k)) atTop (𝓝 0) := by
  dsimp only
  have h := zero_probability_return P Mat (bulkFieldEnsemble P Mat v) w
    (bulkFieldEnsemble_supported P Mat v) (fun n => n) tendsto_id hp
  refine ⟨h.1.comp hcofinal,?_,h.2.2.comp hcofinal⟩
  intro R
  exact (h.2.1 R).comp hcofinal

end SixBirdsQGGR.Continuum.C2KerrNativeCommonWitness
end
