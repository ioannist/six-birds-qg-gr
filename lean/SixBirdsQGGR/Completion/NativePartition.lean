import SixBirdsQGGR.Continuum.C2GlobalNativeSampling
import SixBirdsQGGR.Continuum.EvaporatingNativeSampling

/-!
Native finite quantization with no choice of metric target built in.
These are the common inputs of the two independently constructed samplers.
The definitions of a site and its mass specialize definitionally to both.
The cell API follows Continuum/KerrNativeSampling.
-/
set_option autoImplicit false
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped Classical Topology BigOperators ENNReal NNReal CompactlySupported
namespace SixBirdsQGGR.Continuum.C2Sampler

structure Parameters where
  X : Type
  [metric : MetricSpace X]
  [meas : MeasurableSpace X]
  [borelSpace : BorelSpace X]
  [loc : LocallyCompactSpace X]
  [sigmaCompact : SigmaCompactSpace X]
  ν : Measure X
  [localMass : IsFiniteMeasureOnCompacts ν]
  K : ℕ → Set X
  compact : ∀ n, IsCompact (K n)
  increasing : Monotone K
  inhabited : ∀ n, Nonempty ↥(K n)
  cofinal : ∀ {s : Set X}, IsCompact s → ∃ n, s ⊆ K n
  ε : ℕ → ℝ
  positive : ∀ n, 0 < ε n
  small : Tendsto ε atTop (𝓝 0)
  smallMass : Tendsto (fun n => ε n * (ν (K n)).toReal) atTop (𝓝 0)
  q : ∀ n, SimpleFunc ↥(K n) ↥(K n)
  close : ∀ n (x : ↥(K n)), dist x (q n x) < ε n / 2

attribute [instance] Parameters.metric Parameters.meas Parameters.borelSpace
  Parameters.loc Parameters.sigmaCompact Parameters.localMass
variable (P : Parameters)

abbrev Attached := P.X
abbrev Target := Attached P
abbrev nativeVolume := P.ν
abbrev targetStage := P.K
abbrev Carrier (n : ℕ) := ↥(targetStage P n)

theorem targetStage_measurable (n : ℕ) : MeasurableSet (targetStage P n) :=
  (P.compact n).measurableSet

theorem targetStage_monotone : Monotone (targetStage P) := P.increasing

theorem targetStage_cofinal {K : Set (Target P)} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ targetStage P n := P.cofinal hK

theorem eventually_mem_targetStage (x : Target P) :
    ∀ᶠ n in atTop, x ∈ targetStage P n := by
  obtain ⟨n, hn⟩ := targetStage_cofinal P (isCompact_singleton (x := x))
  exact (eventually_ge_atTop n).mono fun _ h => P.increasing h (hn (mem_singleton x))

theorem stage_mass_lt_top (n : ℕ) : nativeVolume P (targetStage P n) < ∞ :=
  (P.compact n).measure_lt_top

theorem compact_test_integrable (f : C_c(Target P, ℝ)) : Integrable f (nativeVolume P) :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

def mass (n : ℕ) : ℝ := ((nativeVolume P) (targetStage P n)).toReal

theorem mass_actual (n : ℕ) :
    mass P n = ((nativeVolume P) (targetStage P n)).toReal := rfl

abbrev mesh := P.ε
theorem mesh_pos (n : ℕ) : 0 < mesh P n := P.positive n
theorem mesh_tendsto_zero : Tendsto (mesh P) atTop (𝓝 0) := P.small
theorem mesh_mass_tendsto_zero :
    Tendsto (fun n : ℕ => mesh P n * mass P n) atTop (𝓝 0) := P.smallMass

abbrev raw (n : ℕ) : SimpleFunc (Carrier P n) (Carrier P n) := P.q n
abbrev Sample (n : ℕ) := ↥(raw P n).range

def label (n : ℕ) (x : Carrier P n) : Sample P n :=
  ⟨raw P n x, (raw P n).mem_range_self x⟩

instance sample_nonempty (n : ℕ) : Nonempty (Sample P n) :=
  ⟨label P n (Classical.choice (P.inhabited n))⟩

def cell (n : ℕ) (i : Sample P n) : Set (Carrier P n) :=
  (raw P n) ⁻¹' {i.val}

theorem cells_disjoint (n : ℕ) :
    Pairwise (fun i j : Sample P n => Disjoint (cell P n i) (cell P n j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact hij (Subtype.ext (hi.symm.trans hj))

def site (n : ℕ) (i : Sample P n) : Target P := i.val.val

def quantizedPoint (n : ℕ) (x : Carrier P n) : Target P := site P n (label P n x)

theorem quantizedPoint_close (n : ℕ) (x : Carrier P n) :
    dist x.val (quantizedPoint P n x) < mesh P n / 2 := P.close n x

def weight (n : ℕ) (i : Sample P n) : ℝ≥0∞ :=
  ((nativeVolume P).comap Subtype.val) (cell P n i)

theorem weight_actual (n : ℕ) (i : Sample P n) :
    weight P n i = (nativeVolume P) (Subtype.val '' cell P n i : Set (Target P)) := by
  rw [weight, comap_subtype_coe_apply (targetStage_measurable P n)]

theorem native_cell_measurable (n : ℕ) (i : Sample P n) :
    MeasurableSet (Subtype.val '' cell P n i : Set (Target P)) :=
  (MeasurableEmbedding.subtype_coe (targetStage_measurable P n)).measurableSet_image.mpr
    ((raw P n).measurableSet_fiber i.val)

theorem weight_lt_top (n : ℕ) (i : Sample P n) : weight P n i < ∞ := by
  rw [weight_actual]
  exact (measure_mono (image_subset_iff.mpr fun x _ => x.property)).trans_lt
    (stage_mass_lt_top P n)

end SixBirdsQGGR.Continuum.C2Sampler
end
