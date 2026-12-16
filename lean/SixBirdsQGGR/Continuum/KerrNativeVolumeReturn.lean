import SixBirdsQGGR.Continuum.KerrNativeGlobalMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
P5588, V2.C2.FAMILY. ACTUAL UNCOMPILED SOURCE / ZERO CHECKED CREDIT.
Stable module SixBirdsQGGR.Continuum.KerrNativeVolumeReturn.
Concrete E4/E2 product Haar normalization and every signed-EF whole-sphere
source/native return on the SAME full Attached P/nativeVolume.
The separate two-root collar block-determinant specialization is not claimed.
Parent owns compiler/repairs/import/axiom qualification. Prior packets frozen.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory
open scoped Classical Topology BigOperators ENNReal Manifold

namespace SixBirdsQGGR.Continuum.C2KerrNativeVolumeReturn
open C2GlobalSphere C2GlobalSphereVolume C2KerrVaidya
open C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas C2KerrAttachedMetric
open C2KerrAllChartLocalConnection C2CarterRegularEF.Patches
open C2KerrNativeDensityTransport
  (Coord coefficientMatrix density densityWeight densityWeight_of_mem)
open C2KerrNativeGlobalMeasure
  (ChartTarget sourceMeasure localMeasure parameterMap parameterMap_native
   nativeVolume nativeVolume_restrict chart_source_of_parameter)

variable (P : C2KerrCornerAttachment.Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- The normalization is PROVED by concrete coordinate measure equivalences,
not inferred from the existence of a continuous linear equivalence. -/
theorem splitEquiv_volume_preserving :
    MeasurePreserving splitEquiv (volume : Measure Coord)
      ((volume : Measure E2).prod (volume : Measure E2)) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ)
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  have h1 : MeasurePreserving e.symm (volume : Measure Coord)
      (volume : Measure ((Fin 2 ⊕ Fin 2) → ℝ)) :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ)
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin 2 ⊕ Fin 2 => ℝ)
  have h3 := (PiLp.volume_preserving_toLp (Fin 2)).prod
    (PiLp.volume_preserving_toLp (Fin 2))
  convert h3.comp (h2.comp h1) using 1
  funext u
  apply Prod.ext <;> ext i <;> fin_cases i <;> rfl

theorem splitEquiv_volume_map :
    Measure.map splitEquiv (volume : Measure Coord) =
      (volume : Measure E2).prod (volume : Measure E2) :=
  splitEquiv_volume_preserving.map_eq

abbrev RP := C2KerrPuncturedCollarEmbeddings.regularParameters

/-- The true signed EF matrix, using the regular rhoSq>0 null return. -/
theorem ef_coefficientMatrix (c : Chart) (p : Sphere) (u : Coord)
    (hu : u ∈ (allChart P (.ef c) p).target) :
    coefficientMatrix P (.ef c) p u =
      Null.stereoMetricMatrix p (splitEquiv u).2
        (twist P.a (spacetimeStereo p (splitEquiv u)))
        (kerrH P.M P.a (spacetimeStereo p (splitEquiv u)))
        (rho P.a (spacetimeStereo p (splitEquiv u))) (chartSign c) := by
  have hx : spacetimeStereo p (splitEquiv u) ∈ C2CarterRegularEF.regularSet (RP P) :=
    (allChart_target_iff P (.ef c) p u).mp hu
  rw [C2KerrNativeDensityTransport.coefficientMatrix_nativeEntry]
  ext i j
  rw [nativeEntry_return P (.ef c) p (splitEquiv u) hx i j]
  change C2KerrHorizonTransition.signedKerr (chartSign c) P.M P.a
      (spacetimeStereo p (splitEquiv u)) (Null.stereoBasis p (splitEquiv u).2 i)
      (Null.stereoBasis p (splitEquiv u).2 j) = _
  exact C2CarterRegularEF.signed_null_return_regular (RP P) (chartSign c)
    (spacetimeStereo p (splitEquiv u)) hx
    (Null.stereoBasis p (splitEquiv u).2 i) (Null.stereoBasis p (splitEquiv u).2 j)

/-- Every signed regular radius, including off-ring zero and both roots.
No positive-r or equatorial determinant theorem is substituted. -/
theorem ef_density (c : Chart) (p : Sphere) (u : Coord)
    (hu : u ∈ (allChart P (.ef c) p).target) :
    density P (.ef c) p u =
      rhoSq P.a (spacetimeStereo p (splitEquiv u)) * lambda (splitEquiv u).2 := by
  unfold density
  rw [ef_coefficientMatrix P c p u hu,
    Null.stereo_metric_volume_density _ _ _ _ _ _ (chartSign_square c), rho_square_all]

/-- Whole-sphere signed-EF source density, zero only outside its actual
regular domain. This does not use P5044's positive-r kerrWeight. -/
def efWeight : Space → ℝ≥0∞ :=
  (C2CarterRegularEF.regularSet (RP P)).indicator (fun x => ENNReal.ofReal (rhoSq P.a x))

theorem efWeight_measurable : Measurable (efWeight P) :=
  ((rhoSq_continuous P.a).measurable.ennreal_ofReal).indicator
    (C2CarterRegularEF.regularSet_open (RP P)).measurableSet

def efSourceMeasure : Measure Space := C2KerrVaidya.nativeMeasure (efWeight P)
def efStereoWeight (p : Sphere) (z : StereoCoordinates) : ℝ≥0∞ :=
  efWeight P (spacetimeStereo p z) * lambdaE z.2
def efStereoMeasure (p : Sphere) : Measure StereoCoordinates :=
  C2KerrVaidya.coordinateMeasure p (efWeight P)

theorem efStereoWeight_measurable (p : Sphere) : Measurable (efStereoWeight P p) := by
  have hF : Measurable (spacetimeStereo p) :=
    measurable_id.prodMap (stereo_continuous p).measurable
  exact ((efWeight_measurable P).comp hF).mul (lambdaE_measurable.comp measurable_snd)

theorem ef_densityWeight (c : Chart) (p : Sphere) :
    densityWeight P (.ef c) p = efStereoWeight P p ∘ splitEquiv := by
  funext u
  by_cases hu : u ∈ (allChart P (.ef c) p).target
  · have hx : spacetimeStereo p (splitEquiv u) ∈ C2CarterRegularEF.regularSet (RP P) :=
      (allChart_target_iff P (.ef c) p u).mp hu
    rw [densityWeight_of_mem P (.ef c) p u hu, ef_density P c p u hu]
    change ENNReal.ofReal (_ * _) = efWeight P _ * lambdaE _
    rw [ENNReal.ofReal_mul (show 0 ≤ rhoSq P.a (spacetimeStereo p (splitEquiv u)) from
      (show 0 < rhoSq P.a (spacetimeStereo p (splitEquiv u)) from hx).le)]
    simp (config := {congrConsts := false}) [efWeight, hx, lambdaE]
  · have hx : spacetimeStereo p (splitEquiv u) ∉ C2CarterRegularEF.regularSet (RP P) := by
      intro hx
      exact hu ((allChart_target_iff P (.ef c) p u).mpr hx)
    simp (config := {congrConsts := false})
      [C2KerrNativeDensityTransport.densityWeight, hu, efStereoWeight, efWeight, hx]

/-- Actual normalized E4 density pushes to the actual E2-product density. -/
theorem ef_split_measure (c : Chart) (p : Sphere) :
    Measure.map splitEquiv (C2KerrNativeDensityTransport.coordinateMeasure P (.ef c) p) =
      efStereoMeasure P p := by
  unfold C2KerrNativeDensityTransport.coordinateMeasure
  rw [ef_densityWeight P c p]
  exact C2GlobalSphereVolume.map_weight splitEquiv.continuous.measurable
    splitEquiv_volume_map (efStereoWeight_measurable P p)

def normalizedStereo (p : Sphere) : Coord → Space := spacetimeStereo p ∘ splitEquiv

theorem normalizedStereo_measurable (p : Sphere) : Measurable (normalizedStereo p) :=
  (measurable_id.prodMap (stereo_continuous p).measurable).comp splitEquiv.continuous.measurable

/-- The stereo Jacobian is the EXISTING round surface measure normalization,
including its null omitted pole, rather than an assumed angular convention. -/
theorem ef_normalizedStereo_map (c : Chart) (p : Sphere) :
    Measure.map (normalizedStereo p)
      (C2KerrNativeDensityTransport.coordinateMeasure P (.ef c) p) = efSourceMeasure P := by
  change Measure.map (Prod.map id (stereo p) ∘ splitEquiv)
    (C2KerrNativeDensityTransport.coordinateMeasure P (.ef c) p) = _
  rw [← Measure.map_map
    (measurable_id.prodMap (stereo_continuous p).measurable) splitEquiv.continuous.measurable,
    ef_split_measure P c p]
  exact (weightedStereo_measurePreserving p (efWeight P) (efWeight_measurable P)).map_eq

private theorem e4_coordinate_support (a : Piece) (p : Sphere) :
    (C2KerrNativeDensityTransport.coordinateMeasure P a p).restrict (allChart P a p).target =
      C2KerrNativeDensityTransport.coordinateMeasure P a p := by
  have hT := (allChart P a p).open_target.measurableSet
  have hw : C2KerrNativeDensityTransport.coordinateMeasure P a p =
      ((volume : Measure Coord).restrict (allChart P a p).target).withDensity
        (fun u => ENNReal.ofReal (density P a p u)) := by
    change (volume : Measure Coord).withDensity
      ((allChart P a p).target.indicator (fun u => ENNReal.ofReal (density P a p u))) = _
    exact withDensity_indicator hT _
  rw [hw, restrict_withDensity hT, Measure.restrict_restrict hT, Set.inter_self]

theorem efSourceMeasure_support :
    (efSourceMeasure P).restrict (C2CarterRegularEF.regularSet (RP P)) = efSourceMeasure P := by
  have hD := (C2CarterRegularEF.regularSet_open (RP P)).measurableSet
  have hw : efSourceMeasure P =
      (((volume : Measure E2).prod surface).restrict
        (C2CarterRegularEF.regularSet (RP P))).withDensity
          (fun x => ENNReal.ofReal (rhoSq P.a x)) := by
    exact withDensity_indicator hD _
  rw [hw, restrict_withDensity hD, Measure.restrict_restrict hD, Set.inter_self]

/-- Normalized source subtype maps to the SAME full regular EF source. -/
def efStereoLift (c : Chart) (p : Sphere) : ChartTarget P (.ef c) p → Domain P (.ef c) :=
  fun u => ⟨normalizedStereo p u.val, (allChart_target_iff P (.ef c) p u.val).mp u.property⟩

theorem efStereoLift_measurable (c : Chart) (p : Sphere) : Measurable (efStereoLift P c p) :=
  ((normalizedStereo_measurable p).comp measurable_subtype_coe).subtype_mk

theorem ef_target_source_map (c : Chart) (p : Sphere) :
    (sourceMeasure P (.ef c) p).map
      (fun u : ChartTarget P (.ef c) p => normalizedStereo p u.val) = efSourceMeasure P := by
  change Measure.map (normalizedStereo p ∘ (Subtype.val : ChartTarget P (.ef c) p → Coord))
    (sourceMeasure P (.ef c) p) = _
  rw [← Measure.map_map (normalizedStereo_measurable p) measurable_subtype_coe,
    sourceMeasure, _root_.map_comap_subtype_coe (allChart P (.ef c) p).open_target.measurableSet,
    e4_coordinate_support P (.ef c) p]
  exact ef_normalizedStereo_map P c p

def efDomainMeasure (c : Chart) : Measure (Domain P (.ef c)) :=
  (efSourceMeasure P).comap (Subtype.val : Domain P (.ef c) → Space)

theorem efStereoLift_map (c : Chart) (p : Sphere) :
    (sourceMeasure P (.ef c) p).map (efStereoLift P c p) = efDomainMeasure P c := by
  apply (MeasurableEmbedding.subtype_coe (domain_open P (.ef c)).measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe (efStereoLift_measurable P c p),
    efDomainMeasure, _root_.map_comap_subtype_coe (domain_open P (.ef c)).measurableSet]
  change (sourceMeasure P (.ef c) p).map
      (fun u : ChartTarget P (.ef c) p => normalizedStereo p u.val) =
    (efSourceMeasure P).restrict (C2CarterRegularEF.regularSet (RP P))
  rw [efSourceMeasure_support P]
  exact ef_target_source_map P c p

def efNativeMeasure (c : Chart) : Measure (Attached P) :=
  (efDomainMeasure P c).map (embedding P (.ef c))

/-- The actual whole-sphere source pushforward equals the actual native local
measure for ANY genuine stereo center. No pole is discarded from the carrier. -/
theorem ef_localMeasure_return (c : Chart) (p : Sphere) :
    localMeasure P (.ef c) p = efNativeMeasure P c := by
  have hE : Measurable (embedding P (.ef c)) := (embedding_open P (.ef c)).continuous.measurable
  have he : parameterMap P (.ef c) p = embedding P (.ef c) ∘ efStereoLift P c p := by
    funext u
    rw [parameterMap_native]
    change parameter P (.ef c) (normalizedStereo p u.val) = embedding P (.ef c) _
    exact parameter_apply P (.ef c) (efStereoLift P c p u)
  rw [localMeasure, he, ← Measure.map_map hE (efStereoLift_measurable P c p), efStereoLift_map]
  rfl

theorem chart_source_subset_parameter_target (a : Piece) (p : Sphere) :
    (allChart P a p).source ⊆ (parameter P a).target := by
  intro z hz
  exact hz.1.1

theorem ef_two_chart_union (c : Chart) :
    (allChart P (.ef c) north).source ∪ (allChart P (.ef c) south).source =
      (parameter P (.ef c)).target := by
  ext z
  constructor
  · rintro (hn | hs)
    · exact chart_source_subset_parameter_target P (.ef c) north hn
    · exact chart_source_subset_parameter_target P (.ef c) south hs
  · intro hz
    rcases two_chart_cover ((parameter P (.ef c)).symm z).2 with hn | hs
    · exact Or.inl (chart_source_of_parameter P (.ef c) north z hz
        (by simpa (config := {congrConsts := false}) only [northChart] using hn))
    · exact Or.inr (chart_source_of_parameter P (.ef c) south z hz
        (by simpa (config := {congrConsts := false}) only [southChart] using hs))

theorem efNativeMeasure_chart_support (c : Chart) (p : Sphere) :
    (efNativeMeasure P c).restrict (allChart P (.ef c) p).source = efNativeMeasure P c := by
  rw [← ef_localMeasure_return P c p]
  exact C2KerrNativeGlobalMeasure.localMeasure_support P (.ef c) p

theorem efNativeMeasure_piece_support (c : Chart) :
    (efNativeMeasure P c).restrict (parameter P (.ef c)).target = efNativeMeasure P c := by
  calc
    (efNativeMeasure P c).restrict (parameter P (.ef c)).target =
        ((efNativeMeasure P c).restrict (allChart P (.ef c) north).source).restrict
          (parameter P (.ef c)).target := by rw [efNativeMeasure_chart_support]
    _ = ((efNativeMeasure P c).restrict (parameter P (.ef c)).target).restrict
        (allChart P (.ef c) north).source :=
      Measure.restrict_comm (parameter P (.ef c)).open_target.measurableSet
    _ = (efNativeMeasure P c).restrict (allChart P (.ef c) north).source :=
      Measure.restrict_restrict_of_subset (chart_source_subset_parameter_target P (.ef c) north)
    _ = efNativeMeasure P c := efNativeMeasure_chart_support P c north

/-- Full signed-EF whole-sphere normalization of the SAME nativeVolume. -/
theorem ef_nativeVolume_return (c : Chart) :
    (nativeVolume P).restrict (parameter P (.ef c)).target = efNativeMeasure P c := by
  have hn := (nativeVolume_restrict P (.ef c) north).trans (ef_localMeasure_return P c north)
  have hs := (nativeVolume_restrict P (.ef c) south).trans (ef_localMeasure_return P c south)
  have h : (nativeVolume P).restrict
      ((allChart P (.ef c) north).source ∪ (allChart P (.ef c) south).source) =
      (efNativeMeasure P c).restrict
      ((allChart P (.ef c) north).source ∪ (allChart P (.ef c) south).source) := by
    apply Measure.restrict_union_congr.mpr
    exact ⟨hn.trans (efNativeMeasure_chart_support P c north).symm,
      hs.trans (efNativeMeasure_chart_support P c south).symm⟩
  rw [ef_two_chart_union P c, efNativeMeasure_piece_support P c] at h
  exact h

theorem ef_nativeVolume_pushforward (c : Chart) :
    (efDomainMeasure P c).map (embedding P (.ef c)) =
      (nativeVolume P).restrict (parameter P (.ef c)).target :=
  (ef_nativeVolume_return P c).symm

theorem ef_nativeVolume_pullback (c : Chart) :
    ((nativeVolume P).restrict (parameter P (.ef c)).target).comap (embedding P (.ef c)) =
      efDomainMeasure P c := by
  rw [ef_nativeVolume_return, efNativeMeasure]
  exact (embedding_open P (.ef c)).measurableEmbedding.comap_map (efDomainMeasure P c)

end SixBirdsQGGR.Continuum.C2KerrNativeVolumeReturn
end
