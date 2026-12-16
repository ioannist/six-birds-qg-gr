import SixBirdsQGGR.Substrate.Inputs.MeasureReadout
import SixBirdsQGGR.Substrate.Inputs.NotchReadouts
import SixBirdsQGGR.Substrate.Inputs.InputControls
import SixBirdsQGGR.Substrate.Inputs.KernelInputs
import SixBirdsQGGR.Substrate.Inputs.Fidelity
import SixBirdsQGGR.Substrate.Inputs.NotchWindow

/-! Actual retained finite input endpoint. Every K is the literal decoded native
matrix and every frame/label is the retained source census constant. New Plot/
Notch constructors are separately declared. No census split/factor verdict or
infinite geometric coherence conclusion is asserted by this input theorem. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.RetainedInputLanding
open InputCode Retained

/-- Actual data, not an assumed kernel-bearing target record. -/
theorem full_retained_kernel_family (a : Fin 2122) :
    (∀ i j,0 ≤ retainedK a i j) ∧ (∀ i,0 < rows (retainedK a) i) ∧
    GeoSBT.IsStochastic (proxy (retainedK a)) :=
  ⟨retained_nonnegative a,retained_rows_positive a,all_plot_notch_proxies_stochastic a⟩

theorem all_preparations_all_original_powers (a : Fin 2122) (m : ℕ) (p : BornCalculus.Simplex32) :
    (∀ j,0 ≤ BornCalculus.normalizedKernel32 ((retainedK a)^m) p j) ∧
    (∑ j,BornCalculus.normalizedKernel32 ((retainedK a)^m) p j)=1 :=
  all_original_power_updates_total a m p

theorem actual_proxy_error_return (a : Fin 2122) (p : BornCalculus.Simplex32) :
    (∑ j,|normalized (retainedK a) p.val j-raw (proxy (retainedK a)) p.val j|) ≤
      2*rowDefect (retainedK a) :=
  actual_proxy_fidelity _ (retained_nonnegative a) (retained_rows_positive a) p

/-- Every original preparation is in the same domain for Born, metric-measure,
join and complete causal window readouts. No preparation is sampled/conditioned. -/
theorem same_simplex_readout_returns (a : Fin 2122) (p : InputFamily.Preparation) :
    BornCalculus.GIsDensity 32 (InputFamily.frame a).s (InputFamily.qQ a p) ∧
    GeoSBT.IsDistribution (InputFamily.qG retainedK a p).2 ∧
    GeoSBT.IsDistribution (InputFamily.window retainedK a p) ∧
    InputFamily.join a p=p :=
  ⟨InputFamily.retained_frame_domain a p,InputFamily.measure_distribution p,
    InputFamily.complete_window_law retainedK retained_nonnegative retained_rows_positive a p,rfl⟩

theorem actual_metric_prerequisites (a : Fin 2122) (x y z : Fin 4) :
    GeoSBT.IsStochastic (InputFamily.macroKernel retainedK a) ∧
    (0 ≤ InputFamily.symmetrized retainedK a x y ∧ InputFamily.symmetrized retainedK a x y ≤ 1) ∧
    0 ≤ GeoSBT.flooredLikelihoodCost (InputFamily.symmetrized retainedK a x y) InputFamily.floor ∧
    InputFamily.distance retainedK a x x=0 ∧
    InputFamily.distance retainedK a x y=InputFamily.distance retainedK a y x ∧
    InputFamily.distance retainedK a x z ≤ InputFamily.distance retainedK a x y+InputFamily.distance retainedK a y z :=
  ⟨InputFamily.macro_stochastic retainedK retained_nonnegative retained_rows_positive a,
    InputFamily.symmetrized_bounds retainedK retained_nonnegative retained_rows_positive a x y,
    InputFamily.literal_cost_nonnegative retainedK retained_nonnegative retained_rows_positive a x y,
    InputFamily.distance_laws retainedK a x y z⟩

theorem actual_protocol_normal_forms (a : Fin 2122) (u : Fin 3) (z : Fin 32) :
    InputFamily.retainedLabels a u (InputFamily.normalForm a u z)=InputFamily.retainedLabels a u z ∧
    InputFamily.normalForm a u (InputFamily.normalForm a u z)=InputFamily.normalForm a u z :=
  ⟨InputFamily.normal_form_label a u z,InputFamily.normal_form_idempotent a u z⟩

theorem actual_kernel_only_control {Y : Type*} (a : Fin 2122) (parent : InputFamily.Preparation → Y) :
    ∃ f : Set.range parent → (Fin 4 → Fin 4 → ℝ≥0∞),
      ∀ p : InputFamily.Preparation,InputFamily.distance retainedK a=f ⟨parent p,⟨p,rfl⟩⟩ :=
  InputFamily.kernel_only_metric_factors_any_parent retainedK a parent

theorem actual_probability_measure_return (a : Fin 2122) (p : InputFamily.Preparation) (x : Fin 4) :
    MeasureTheory.IsProbabilityMeasure (InputFamily.macroMeasure p) ∧
    InputFamily.macroMeasure p {x}=ENNReal.ofReal ((InputFamily.qG retainedK a p).2 x) :=
  ⟨InputFamily.macro_measure_probability p,InputFamily.macro_measure_singleton p x⟩

/-- The actual input endpoint, with every preparation quantified on its original
whole simplex. Finite metric certificates and archival-source correspondence
are separately graded exact Python evidence; no L1 split/census result follows. -/
theorem original_INPUTS_constructed_returns (a : Fin 2122) (m : ℕ) (p : InputFamily.Preparation) :
    ((∀ j,0 ≤ BornCalculus.normalizedKernel32 ((retainedK a)^m) p j) ∧
      (∑ j,BornCalculus.normalizedKernel32 ((retainedK a)^m) p j)=1) ∧
    BornCalculus.GIsDensity 32 (InputFamily.frame a).s (InputFamily.qQ a p) ∧
    GeoSBT.IsDistribution (InputFamily.qG retainedK a p).2 ∧
    GeoSBT.IsDistribution (RetainedNotch.qC a p).2.2 ∧
    (∀ j,(∑ i,stationaryReference a i*proxy (retainedK a) i j)=stationaryReference a j) ∧
    0 ≤ RetainedNotch.stationaryArrow a ∧
    (∀ x y z,InputFamily.distance retainedK a x x=0 ∧
      InputFamily.distance retainedK a x y=InputFamily.distance retainedK a y x ∧
      InputFamily.distance retainedK a x z ≤ InputFamily.distance retainedK a x y+InputFamily.distance retainedK a y z) ∧
    InputFamily.join a p=p :=
  ⟨all_preparations_all_original_powers a m p,InputFamily.retained_frame_domain a p,
   InputFamily.measure_distribution p,RetainedNotch.actual_qC_complete a p,
   stationary_reference_return a,RetainedNotch.actual_arrow_nonnegative a,
   InputFamily.distance_laws retainedK a,rfl⟩

end SixBirdsQGGR.Substrate.RetainedInputLanding
