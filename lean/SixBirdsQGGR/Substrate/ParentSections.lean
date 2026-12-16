import Lean.Util.CollectAxioms
import SixBirdsQGGR.Substrate.Inputs.FamilyReadouts
import SixBirdsQGGR.Substrate.Inputs.KernelInputs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! SOURCE ONLY: explicit sections of the actual reached Track A parent maps.
The Born matrix is the source's real G-density, not an ordinary complex density.
No dynamic parent autonomy, F51 route/status law, or owning completion follows.
The only choices are fixed least-index frame extrema, independent of a reached
value. No section returns an arbitrarily selected preimage of that value. -/
noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsQGGR.Substrate.ParentSections
open BornCalculus

/-! Geometry: the actual eight-per-bin prototype. -/
theorem uniform_bin_sum (μ : Fin 4 → ℝ) :
    (∑ i : Fin 32, μ (InputFamily.primaryLens i) / 8) = ∑ x : Fin 4, μ x := by
  norm_num [InputFamily.primaryLens, Fin.sum_univ_succ] <;> (ring_nf <;> rfl)

def uniformBin (μ : Fin 4 → ℝ) (hμ : GeoSBT.IsDistribution μ) : Simplex32 :=
  ⟨fun i => μ (InputFamily.primaryLens i) / 8,
    ⟨fun i => div_nonneg (hμ.1 _) (by norm_num), (uniform_bin_sum μ).trans hμ.2⟩⟩

theorem uniform_bin_prototype (μ : Fin 4 → ℝ) (hμ : GeoSBT.IsDistribution μ) (i : Fin 32) :
    (uniformBin μ hμ).val i = ∑ x : Fin 4, μ x * InputFamily.prototype x i := by
  simp [uniformBin, InputFamily.prototype, mul_ite, eq_comm, div_eq_mul_inv]

theorem measure_uniform_bin (μ : Fin 4 → ℝ) (hμ : GeoSBT.IsDistribution μ) :
    InputFamily.measure (uniformBin μ hμ) = μ := by
  funext x
  fin_cases x <;>
    norm_num [InputFamily.measure, uniformBin, InputFamily.primaryLens,
      Fin.sum_univ_succ] <;> ring

theorem reached_geometry_distribution (K : Fin 2122 → Retained.Kernel) (a : Fin 2122)
    (g : Set.range (InputFamily.qG K a)) : GeoSBT.IsDistribution g.val.2 := by
  obtain ⟨p, hp⟩ := g.property
  rw [← hp]
  exact InputFamily.measure_distribution p

def geometrySection (K : Fin 2122 → Retained.Kernel) (a : Fin 2122)
    (g : Set.range (InputFamily.qG K a)) : Simplex32 :=
  uniformBin g.val.2 (reached_geometry_distribution K a g)

theorem geometry_section_value (K : Fin 2122 → Retained.Kernel) (a : Fin 2122)
    (g : Set.range (InputFamily.qG K a)) (i : Fin 32) :
    (geometrySection K a g).val i = g.val.2 (InputFamily.primaryLens i) / 8 := rfl

theorem geometry_section (K : Fin 2122 → Retained.Kernel) (a : Fin 2122)
    (g : Set.range (InputFamily.qG K a)) : InputFamily.qG K a (geometrySection K a g) = g.val := by
  apply Prod.ext
  · change InputFamily.distance K a = g.val.1
    obtain ⟨p, hp⟩ := g.property
    have he := congrArg Prod.fst hp
    exact he
  · exact measure_uniform_bin g.val.2 (reached_geometry_distribution K a g)

def geometryReset (p : Simplex32) : Simplex32 :=
  uniformBin (InputFamily.measure p) (InputFamily.measure_distribution p)

theorem geometry_reset_is_section (K : Fin 2122 → Retained.Kernel) (a : Fin 2122) (p : Simplex32) :
    geometryReset p = geometrySection K a ⟨InputFamily.qG K a p, p, rfl⟩ := rfl

theorem geometry_reset_readout (K : Fin 2122 → Retained.Kernel) (a : Fin 2122) (p : Simplex32) :
    InputFamily.qG K a (geometryReset p) = InputFamily.qG K a p := by
  apply Prod.ext
  · rfl
  · exact measure_uniform_bin (InputFamily.measure p) (InputFamily.measure_distribution p)

theorem geometry_reset_uniform (μ : Fin 4 → ℝ) (hμ : GeoSBT.IsDistribution μ) :
    geometryReset (uniformBin μ hμ) = uniformBin μ hμ := by
  apply Subtype.ext
  funext i
  change InputFamily.measure (uniformBin μ hμ) (InputFamily.primaryLens i) / 8 = _
  rw [measure_uniform_bin]
  rfl

theorem geometry_reset_idempotent (p : Simplex32) : geometryReset (geometryReset p) = geometryReset p :=
  geometry_reset_uniform (InputFamily.measure p) (InputFamily.measure_distribution p)

def geometryFormed : Set Simplex32 :=
  {p | ∃ (μ : Fin 4 → ℝ) (hμ : GeoSBT.IsDistribution μ), p = uniformBin μ hμ}

theorem geometry_formed_fixed (p : Simplex32) (hp : p ∈ geometryFormed) : geometryReset p = p := by
  obtain ⟨μ, hμ, rfl⟩ := hp
  exact geometry_reset_uniform μ hμ

theorem geometry_reset_formed (p : Simplex32) : geometryReset p ∈ geometryFormed :=
  ⟨InputFamily.measure p, InputFamily.measure_distribution p, rfl⟩

theorem geometry_zero_bin (μ : Fin 4 → ℝ) (hμ : GeoSBT.IsDistribution μ)
    (i : Fin 32) (hz : μ (InputFamily.primaryLens i) = 0) : (uniformBin μ hμ).val i = 0 := by
  simp [uniformBin, hz]

theorem bin_distribution (x : Fin 4) :
    GeoSBT.IsDistribution (fun y : Fin 4 => if y = x then 1 else 0) := by
  constructor
  · intro y
    change 0 ≤ (if y = x then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · simp

def binPreparation (x : Fin 4) : Simplex32 :=
  uniformBin (fun y => if y = x then 1 else 0) (bin_distribution x)

theorem bin_preparation_readout (x : Fin 4) :
    InputFamily.measure (binPreparation x) = fun y => if y = x then 1 else 0 :=
  measure_uniform_bin (fun y => if y = x then 1 else 0) (bin_distribution x)

/-! Fixed canonical extrema: least index among all global minimizers/maximizers. -/
def lowerCandidates (F : CenteredFrame32) : Finset (Fin 32) := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, F.w i ≤ F.w j)

def upperCandidates (F : CenteredFrame32) : Finset (Fin 32) := by
  classical
  exact Finset.univ.filter (fun i => ∀ j, F.w j ≤ F.w i)

theorem lower_candidates_nonempty (F : CenteredFrame32) : (lowerCandidates F).Nonempty := by
  classical
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Finset.univ F.w (Finset.univ_nonempty)
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, fun j => hmin j (Finset.mem_univ j)⟩⟩

theorem upper_candidates_nonempty (F : CenteredFrame32) : (upperCandidates F).Nonempty := by
  classical
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ F.w (Finset.univ_nonempty)
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, fun j => hmax j (Finset.mem_univ j)⟩⟩

def lowerIndex (F : CenteredFrame32) : Fin 32 := (lowerCandidates F).min' (lower_candidates_nonempty F)
def upperIndex (F : CenteredFrame32) : Fin 32 := (upperCandidates F).min' (upper_candidates_nonempty F)

theorem lower_bound (F : CenteredFrame32) (i : Fin 32) : F.w (lowerIndex F) ≤ F.w i := by
  classical
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (lowerCandidates F) (lower_candidates_nonempty F))).2 i

theorem upper_bound (F : CenteredFrame32) (i : Fin 32) : F.w i ≤ F.w (upperIndex F) := by
  classical
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (upperCandidates F) (upper_candidates_nonempty F))).2 i

theorem lower_le_every_minimizer (F : CenteredFrame32) (i : Fin 32)
    (hi : ∀ j, F.w i ≤ F.w j) : lowerIndex F ≤ i := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

theorem upper_le_every_maximizer (F : CenteredFrame32) (i : Fin 32)
    (hi : ∀ j, F.w j ≤ F.w i) : upperIndex F ≤ i := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

theorem extrema_strict (F : CenteredFrame32) : F.w (lowerIndex F) < F.w (upperIndex F) := by
  by_contra hn
  have he : F.w (lowerIndex F) = F.w (upperIndex F) :=
    le_antisymm (lower_bound F (upperIndex F)) (le_of_not_gt hn)
  have hw (i : Fin 32) : F.w i = F.w (lowerIndex F) := by
    apply le_antisymm
    · rw [he]; exact upper_bound F i
    · exact lower_bound F i
  have hz := F.centered
  simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
  norm_num at hz
  have hc : F.w (lowerIndex F) = 0 := by nlinarith [hz]
  have hs := F.squared
  simp [hw, hc] at hs
  linarith [F.positive]

theorem extrema_indices_ne (F : CenteredFrame32) : lowerIndex F ≠ upperIndex F := by
  intro he
  have h := extrema_strict F
  rw [he] at h
  exact (lt_irrefl _) h

theorem extrema_contain_zero (F : CenteredFrame32) : F.w (lowerIndex F) ≤ 0 ∧ 0 ≤ F.w (upperIndex F) := by
  have hl := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => lower_bound F i)
  have hu := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => upper_bound F i)
  rw [F.centered] at hl hu
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl hu
  norm_num at hl hu
  constructor <;> nlinarith

/-- The root chart is a positive-root-weighted mean, with its actual scale. -/
theorem root_chart_interval (F : CenteredFrame32) (p : Simplex32) :
    F.w (lowerIndex F) ≤ F.s * rootChart F.w F.s p.val / 32 ∧
      F.s * rootChart F.w F.s p.val / 32 ≤ F.w (upperIndex F) := by
  have hS := frame_sqrt_sum_positive p
  have hl : F.w (lowerIndex F) * (∑ i, Real.sqrt (p.val i)) ≤
      ∑ i, F.w i * Real.sqrt (p.val i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (lower_bound F i) (Real.sqrt_nonneg _))
  have hu : (∑ i, F.w i * Real.sqrt (p.val i)) ≤
      F.w (upperIndex F) * (∑ i, Real.sqrt (p.val i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (upper_bound F i) (Real.sqrt_nonneg _))
  have he : F.s * rootChart F.w F.s p.val / 32 =
      (∑ i, F.w i * Real.sqrt (p.val i)) / (∑ i, Real.sqrt (p.val i)) := by
    unfold rootChart
    field_simp [F.positive.ne', hS.ne'] <;> ring
  rw [he]
  exact ⟨(le_div_iff₀ hS).mpr hl, (div_le_iff₀ hS).mpr hu⟩

/-! Squared two-point ray. Normalization is valid even outside the chart interval;
nonnegative root coefficients, used below, require 0<=lambda<=1. -/
def rayDen (theta : ℝ) : ℝ := (1 - theta)^2 + theta^2

theorem ray_den_positive (theta : ℝ) : 0 < rayDen theta := by
  unfold rayDen
  nlinarith [sq_nonneg (theta - 1/2)]

def rayVal (F : CenteredFrame32) (theta : ℝ) (i : Fin 32) : ℝ :=
  ((if i = lowerIndex F then (1 - theta)^2 else 0) +
    (if i = upperIndex F then theta^2 else 0)) / rayDen theta

def rayPrep (F : CenteredFrame32) (theta : ℝ) : Simplex32 :=
  ⟨rayVal F theta, ⟨by
    intro i
    apply div_nonneg _ (ray_den_positive theta).le
    exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity), by
    calc
      (∑ i, rayVal F theta i) = ((1-theta)^2 + theta^2) / rayDen theta := by
        simp [rayVal, ← Finset.sum_div, Finset.sum_add_distrib]
      _ = 1 := div_self (ray_den_positive theta).ne'⟩⟩

def rayRoot (F : CenteredFrame32) (theta : ℝ) (i : Fin 32) : ℝ :=
  (if i = lowerIndex F then 1 - theta else 0) + (if i = upperIndex F then theta else 0)

theorem ray_root_nonnegative (F : CenteredFrame32) (theta : ℝ) (h0 : 0 ≤ theta) (h1 : theta ≤ 1) (i : Fin 32) :
    0 ≤ rayRoot F theta i := by
  unfold rayRoot
  split_ifs <;> linarith

theorem ray_root_square (F : CenteredFrame32) (theta : ℝ) (i : Fin 32) :
    (rayRoot F theta i)^2 = rayVal F theta i * rayDen theta := by
  unfold rayRoot rayVal
  by_cases hl : i = lowerIndex F <;> by_cases hu : i = upperIndex F
  · exact False.elim (extrema_indices_ne F (hl.symm.trans hu))
  · simp only [if_pos hl, if_neg hu, add_zero]
    field_simp [(ray_den_positive theta).ne'] <;> ring
  · simp only [if_neg hl, if_pos hu, zero_add]
    field_simp [(ray_den_positive theta).ne'] <;> ring
  · simp [hl, hu]

theorem ray_root_sum (F : CenteredFrame32) (theta : ℝ) : (∑ i, rayRoot F theta i) = 1 := by
  simp [rayRoot, Finset.sum_add_distrib]

theorem ray_root_weighted (F : CenteredFrame32) (theta : ℝ) :
    (∑ i, F.w i * rayRoot F theta i) = F.w (lowerIndex F) * (1-theta) + F.w (upperIndex F) * theta := by
  simp [rayRoot, mul_add, mul_ite, Finset.sum_add_distrib]

theorem ray_chart (F : CenteredFrame32) (theta : ℝ) (h0 : 0 ≤ theta) (h1 : theta ≤ 1) :
    rootChart F.w F.s (rayPrep F theta).val =
      (32/F.s) * (F.w (lowerIndex F) * (1-theta) + F.w (upperIndex F) * theta) := by
  have hr (i : Fin 32) : 0 ≤ rayRoot F theta i ∧
      (rayRoot F theta i)^2 = (rayPrep F theta).val i / (rayDen theta)⁻¹ := by
    refine ⟨ray_root_nonnegative F theta h0 h1 i, ?_⟩
    simpa only [rayPrep, div_eq_mul_inv, inv_inv] using ray_root_square F theta i
  calc
    _ = (32/F.s) * (∑ i, F.w i * rayRoot F theta i) / (∑ i, rayRoot F theta i) :=
      rootChart_of_relative_roots F.w (rayRoot F theta) (rayPrep F theta).val F.s
        (rayDen theta)⁻¹ (inv_pos.mpr (ray_den_positive theta)) hr (by rw [ray_root_sum]; norm_num)
    _ = _ := by rw [ray_root_weighted, ray_root_sum, div_one]

/-- Coordinate recovered from the ACTUAL reached matrix, not a chosen preimage. -/
def chartCoordinate (R : M2) : ℝ := R 1 0 / R 0 0

theorem chart_coordinate_encoding (F : CenteredFrame32) (p : Simplex32) :
    chartCoordinate (frameEncoding F p) = rootChart F.w F.s p.val :=
  chartDensity_recover F.s (rootChart F.w F.s p.val) F.positive

def mixCoordinate (F : CenteredFrame32) (t : ℝ) : ℝ :=
  (F.s * t / 32 - F.w (lowerIndex F)) / (F.w (upperIndex F) - F.w (lowerIndex F))

theorem mix_coordinate_bounds (F : CenteredFrame32) (t : ℝ)
    (hl : F.w (lowerIndex F) ≤ F.s*t/32) (hu : F.s*t/32 ≤ F.w (upperIndex F)) :
    0 ≤ mixCoordinate F t ∧ mixCoordinate F t ≤ 1 := by
  have hg := sub_pos.mpr (extrema_strict F)
  constructor
  · exact div_nonneg (sub_nonneg.mpr hl) hg.le
  · apply (div_le_one hg).mpr
    linarith

theorem mix_weighted (F : CenteredFrame32) (t : ℝ) :
    F.w (lowerIndex F) * (1 - mixCoordinate F t) +
      F.w (upperIndex F) * mixCoordinate F t = F.s*t/32 := by
  unfold mixCoordinate
  field_simp [(sub_pos.mpr (extrema_strict F)).ne'] <;> ring

theorem chart_of_mix (F : CenteredFrame32) (t : ℝ)
    (hl : F.w (lowerIndex F) ≤ F.s*t/32) (hu : F.s*t/32 ≤ F.w (upperIndex F)) :
    rootChart F.w F.s (rayPrep F (mixCoordinate F t)).val = t := by
  obtain ⟨h0,h1⟩ := mix_coordinate_bounds F t hl hu
  rw [ray_chart F _ h0 h1, mix_weighted]
  field_simp [F.positive.ne'] <;> ring

theorem reached_coordinate_bounds (F : CenteredFrame32) (R : Set.range (frameEncoding F)) :
    F.w (lowerIndex F) ≤ F.s * chartCoordinate R.val / 32 ∧
      F.s * chartCoordinate R.val / 32 ≤ F.w (upperIndex F) := by
  obtain ⟨p,hp⟩ := R.property
  rw [← hp]
  simpa only [chart_coordinate_encoding] using root_chart_interval F p

def frameSection (F : CenteredFrame32) (R : Set.range (frameEncoding F)) : Simplex32 :=
  rayPrep F (mixCoordinate F (chartCoordinate R.val))

theorem frame_section_value (F : CenteredFrame32) (R : Set.range (frameEncoding F)) (i : Fin 32) :
    (frameSection F R).val i = rayVal F (mixCoordinate F (R.val 1 0 / R.val 0 0)) i := rfl

theorem frame_section_depends_only_on_matrix (F : CenteredFrame32)
    (R S : Set.range (frameEncoding F)) (h : R.val = S.val) : frameSection F R = frameSection F S := by
  unfold frameSection
  rw [h]

theorem chart_density_of_reached (F : CenteredFrame32) (R : Set.range (frameEncoding F)) :
    chartDensity F.s (chartCoordinate R.val) = R.val := by
  obtain ⟨p,hp⟩ := R.property
  rw [← hp]
  calc
    chartDensity F.s (chartCoordinate (frameEncoding F p)) =
        chartDensity F.s (rootChart F.w F.s p.val) :=
      congrArg (chartDensity F.s) (chart_coordinate_encoding F p)
    _ = frameEncoding F p := rfl

theorem frame_section (F : CenteredFrame32) (R : Set.range (frameEncoding F)) :
    frameEncoding F (frameSection F R) = R.val := by
  obtain ⟨hl,hu⟩ := reached_coordinate_bounds F R
  calc
    frameEncoding F (frameSection F R) = chartDensity F.s (chartCoordinate R.val) := by
      change chartDensity F.s
        (rootChart F.w F.s (rayPrep F (mixCoordinate F (chartCoordinate R.val))).val) = _
      rw [chart_of_mix F _ hl hu]
    _ = R.val := chart_density_of_reached F R

def frameReset (F : CenteredFrame32) (p : Simplex32) : Simplex32 :=
  frameSection F ⟨frameEncoding F p, p, rfl⟩

theorem frame_reset_readout (F : CenteredFrame32) (p : Simplex32) :
    frameEncoding F (frameReset F p) = frameEncoding F p :=
  frame_section F ⟨frameEncoding F p, p, rfl⟩

/-- A canonical ray's parameter is recovered exactly from its Born density. -/
theorem recover_ray_parameter (F : CenteredFrame32) (theta : ℝ)
    (h0 : 0 ≤ theta) (h1 : theta ≤ 1) :
    mixCoordinate F (chartCoordinate (frameEncoding F (rayPrep F theta))) = theta := by
  change mixCoordinate F
    ((chartDensity F.s (rootChart F.w F.s (rayPrep F theta).val)) 1 0 /
      (chartDensity F.s (rootChart F.w F.s (rayPrep F theta).val)) 0 0) = theta
  rw [chartDensity_recover F.s _ F.positive, ray_chart F theta h0 h1]
  unfold mixCoordinate
  field_simp [F.positive.ne', (sub_pos.mpr (extrema_strict F)).ne'] <;> ring

theorem frame_reset_ray (F : CenteredFrame32) (theta : ℝ) (h0 : 0 ≤ theta) (h1 : theta ≤ 1) :
    frameReset F (rayPrep F theta) = rayPrep F theta := by
  change rayPrep F (mixCoordinate F (chartCoordinate (frameEncoding F (rayPrep F theta)))) = _
  rw [recover_ray_parameter F theta h0 h1]

def frameFormed (F : CenteredFrame32) : Set Simplex32 :=
  {p | ∃ theta : ℝ, 0 ≤ theta ∧ theta ≤ 1 ∧ p = rayPrep F theta}

theorem frame_formed_fixed (F : CenteredFrame32) (p : Simplex32) (hp : p ∈ frameFormed F) :
    frameReset F p = p := by
  obtain ⟨theta,h0,h1,rfl⟩ := hp
  exact frame_reset_ray F theta h0 h1

theorem frame_reset_formed (F : CenteredFrame32) (p : Simplex32) : frameReset F p ∈ frameFormed F := by
  have hb := reached_coordinate_bounds F ⟨frameEncoding F p, p, rfl⟩
  have hm := mix_coordinate_bounds F (chartCoordinate (frameEncoding F p)) hb.1 hb.2
  exact ⟨mixCoordinate F (chartCoordinate (frameEncoding F p)),hm.1,hm.2,rfl⟩

theorem frame_reset_idempotent (F : CenteredFrame32) (p : Simplex32) :
    frameReset F (frameReset F p) = frameReset F p :=
  frame_formed_fixed F (frameReset F p) (frame_reset_formed F p)

theorem ray_zero (F : CenteredFrame32) : rayPrep F 0 = simplexPoint (lowerIndex F) := by
  apply Subtype.ext
  funext i
  simp [rayPrep, rayVal, rayDen, simplexPoint]

theorem ray_one (F : CenteredFrame32) : rayPrep F 1 = simplexPoint (upperIndex F) := by
  apply Subtype.ext
  funext i
  simp [rayPrep, rayVal, rayDen, simplexPoint]

theorem lower_endpoint_fixed (F : CenteredFrame32) :
    frameReset F (simplexPoint (lowerIndex F)) = simplexPoint (lowerIndex F) := by
  simpa only [ray_zero] using frame_reset_ray F 0 (by norm_num) (by norm_num)

theorem upper_endpoint_fixed (F : CenteredFrame32) :
    frameReset F (simplexPoint (upperIndex F)) = simplexPoint (upperIndex F) := by
  simpa only [ray_one] using frame_reset_ray F 1 (by norm_num) (by norm_num)

theorem root_zero_control (F : CenteredFrame32) :
    frameEncoding F (rayPrep F (mixCoordinate F 0)) = chartDensity F.s 0 := by
  have hz := extrema_contain_zero F
  change chartDensity F.s (rootChart F.w F.s (rayPrep F (mixCoordinate F 0)).val) = _
  rw [chart_of_mix F 0 (by simpa using hz.1) (by simpa using hz.2)]

theorem ray_supported (F : CenteredFrame32) (theta : ℝ) (i : Fin 32)
    (hl : i ≠ lowerIndex F) (hu : i ≠ upperIndex F) : (rayPrep F theta).val i = 0 := by
  simp [rayPrep, rayVal, hl, hu]

/-! Instantiate the actual retained frame maps, for every one of the 2122 cases. -/
def quantumSection (a : Fin 2122) (R : Set.range (InputFamily.qQ a)) : Simplex32 :=
  frameSection (InputFamily.frame a) R

theorem quantum_section (a : Fin 2122) (R : Set.range (InputFamily.qQ a)) :
    InputFamily.qQ a (quantumSection a R) = R.val := frame_section (InputFamily.frame a) R

def quantumReset (a : Fin 2122) (p : Simplex32) : Simplex32 := frameReset (InputFamily.frame a) p

theorem quantum_reset_is_section (a : Fin 2122) (p : Simplex32) :
    quantumReset a p = quantumSection a ⟨InputFamily.qQ a p, p, rfl⟩ := rfl

def quantumFormed (a : Fin 2122) : Set Simplex32 := frameFormed (InputFamily.frame a)

theorem quantum_reset_readout (a : Fin 2122) (p : Simplex32) :
    InputFamily.qQ a (quantumReset a p) = InputFamily.qQ a p :=
  frame_reset_readout (InputFamily.frame a) p

theorem quantum_reset_idempotent (a : Fin 2122) (p : Simplex32) :
    quantumReset a (quantumReset a p) = quantumReset a p :=
  frame_reset_idempotent (InputFamily.frame a) p

theorem quantum_formed_fixed (a : Fin 2122) (p : Simplex32) (hp : p ∈ quantumFormed a) :
    quantumReset a p = p := frame_formed_fixed (InputFamily.frame a) p hp

theorem quantum_reset_formed (a : Fin 2122) (p : Simplex32) : quantumReset a p ∈ quantumFormed a :=
  frame_reset_formed (InputFamily.frame a) p

theorem quantum_pairing_return (a : Fin 2122) (R : Set.range (InputFamily.qQ a))
    (f : Fin 3) (x : Fin 4) :
    pairing (InputFamily.qQ a (quantumSection a R))
        (frameLens (InputFamily.frame a) (InputFamily.retainedLabels a f) x) =
      pairing R.val (frameLens (InputFamily.frame a) (InputFamily.retainedLabels a f) x) := by
  rw [quantum_section]

/-- The geometry section is instantiated with the ORIGINAL retained source K,
not with powers of its separately declared Plot proxy. -/
def retainedGeometrySection (a : Fin 2122)
    (g : Set.range (InputFamily.qG InputCode.retainedK a)) : Simplex32 :=
  geometrySection InputCode.retainedK a g

theorem retained_geometry_section (a : Fin 2122)
    (g : Set.range (InputFamily.qG InputCode.retainedK a)) :
    InputFamily.qG InputCode.retainedK a (retainedGeometrySection a g) = g.val :=
  geometry_section InputCode.retainedK a g

theorem retained_geometry_reset_readout (a : Fin 2122) (p : Simplex32) :
    InputFamily.qG InputCode.retainedK a (geometryReset p) =
      InputFamily.qG InputCode.retainedK a p := geometry_reset_readout InputCode.retainedK a p

theorem original_kernel_laws (a : Fin 2122) :
    (∀ i j, 0 ≤ InputCode.retainedK a i j) ∧
      (∀ i, 0 < Retained.rows (InputCode.retainedK a) i) :=
  ⟨InputCode.retained_nonnegative a, InputCode.retained_rows_positive a⟩

/-! Actual identity join, its canonical whole-simplex formed family and squares. -/
def joinSection (a : Fin 2122) (R : Set.range (InputFamily.join a)) : Simplex32 := R.val

def joinReset (a : Fin 2122) (p : Simplex32) : Simplex32 :=
  joinSection a ⟨InputFamily.join a p, p, rfl⟩

theorem join_section (a : Fin 2122) (R : Set.range (InputFamily.join a)) :
    InputFamily.join a (joinSection a R) = R.val := rfl

theorem join_reset_identity (a : Fin 2122) (p : Simplex32) : joinReset a p = p := rfl

theorem join_reset_idempotent (a : Fin 2122) (p : Simplex32) :
    joinReset a (joinReset a p) = joinReset a p := rfl

def joinFormed : Set Simplex32 := Set.univ

theorem join_formed_fixed (a : Fin 2122) (p : Simplex32) (_hp : p ∈ joinFormed) : joinReset a p = p := rfl

def joinQuantumProjection (a : Fin 2122) (R : Set.range (InputFamily.join a)) := InputFamily.qQ a R.val

def joinGeometryProjection (a : Fin 2122) (R : Set.range (InputFamily.join a)) :=
  InputFamily.qG InputCode.retainedK a R.val

theorem join_observation_squares (a : Fin 2122) (p : Simplex32) :
    joinQuantumProjection a ⟨InputFamily.join a p, p, rfl⟩ = InputFamily.qQ a p ∧
      joinGeometryProjection a ⟨InputFamily.join a p, p, rfl⟩ =
        InputFamily.qG InputCode.retainedK a p := ⟨rfl,rfl⟩

theorem join_retains_both (a : Fin 2122) (p : Simplex32) :
    InputFamily.qQ a (joinReset a p) = InputFamily.qQ a p ∧
      InputFamily.qG InputCode.retainedK a (joinReset a p) =
        InputFamily.qG InputCode.retainedK a p := ⟨rfl,rfl⟩

theorem parent_resets_after_join (a : Fin 2122) (p : Simplex32) :
    quantumReset a (joinReset a p) = quantumReset a p ∧
      geometryReset (joinReset a p) = geometryReset p := ⟨rfl,rfl⟩

/-- Main actual-family return: every retained case has both explicit sections
and both proved reconstruction idempotences on the WHOLE original simplex. -/
theorem all_retained_parent_sections (a : Fin 2122) :
    (∀ R : Set.range (InputFamily.qQ a), InputFamily.qQ a (quantumSection a R) = R.val) ∧
      (∀ g : Set.range (InputFamily.qG InputCode.retainedK a),
        InputFamily.qG InputCode.retainedK a (retainedGeometrySection a g) = g.val) ∧
      (∀ p : Simplex32, quantumReset a (quantumReset a p) = quantumReset a p) ∧
      (∀ p : Simplex32, geometryReset (geometryReset p) = geometryReset p) :=
  ⟨quantum_section a, retained_geometry_section a, quantum_reset_idempotent a, geometry_reset_idempotent⟩

def kernelMetricOnly (a : Fin 2122) (_p : Simplex32) := InputFamily.distance InputCode.retainedK a

/-- Removing the preparation-dependent measure destroys the geometry sibling
candidate: its kernel-only metric factors through ANY parent on this domain. -/
theorem kernel_only_metric_factors_quantum (a : Fin 2122) :
    ∃ f : Set.range (InputFamily.qQ a) → (Fin 4 → Fin 4 → ℝ≥0∞),
      ∀ p : Simplex32, kernelMetricOnly a p =
        f ⟨InputFamily.qQ a p, p, rfl⟩ :=
  InputFamily.kernel_only_metric_factors_any_parent InputCode.retainedK a (InputFamily.qQ a)

theorem kernel_only_metric_no_split (a : Fin 2122) :
    ¬ ∃ p q : Simplex32, InputFamily.qQ a p = InputFamily.qQ a q ∧
      kernelMetricOnly a p ≠ kernelMetricOnly a q := by
  rintro ⟨p,q,_he,hne⟩
  exact hne rfl

end SixBirdsQGGR.Substrate.ParentSections

#print axioms SixBirdsQGGR.Substrate.ParentSections.extrema_strict
#print axioms SixBirdsQGGR.Substrate.ParentSections.root_chart_interval
#print axioms SixBirdsQGGR.Substrate.ParentSections.ray_chart
#print axioms SixBirdsQGGR.Substrate.ParentSections.frame_section
#print axioms SixBirdsQGGR.Substrate.ParentSections.frame_reset_ray
#print axioms SixBirdsQGGR.Substrate.ParentSections.quantum_section
#print axioms SixBirdsQGGR.Substrate.ParentSections.retained_geometry_section
#print axioms SixBirdsQGGR.Substrate.ParentSections.join_retains_both
#print axioms SixBirdsQGGR.Substrate.ParentSections.all_retained_parent_sections
#print axioms SixBirdsQGGR.Substrate.ParentSections.kernel_only_metric_factors_quantum

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Substrate.ParentSections do throwError "P835 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Substrate.ParentSections.uniform_bin_sum, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.uniformBin, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.uniform_bin_prototype, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.measure_uniform_bin, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.reached_geometry_distribution, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometrySection, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometry_section_value, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometry_section, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometryReset, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometry_reset_is_section, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometry_reset_readout, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometry_reset_uniform, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometry_reset_idempotent, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometryFormed, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometry_formed_fixed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometry_reset_formed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.geometry_zero_bin, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.bin_distribution, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.binPreparation, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.bin_preparation_readout, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.lowerCandidates, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.upperCandidates, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.lower_candidates_nonempty, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.upper_candidates_nonempty, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.lowerIndex, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.upperIndex, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.lower_bound, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.upper_bound, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.lower_le_every_minimizer, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.upper_le_every_maximizer, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.extrema_strict, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.extrema_indices_ne, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.extrema_contain_zero, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.root_chart_interval, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.rayDen, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.ray_den_positive, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.rayVal, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.rayPrep, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.rayRoot, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.ray_root_nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.ray_root_square, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.ray_root_sum, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.ray_root_weighted, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.ray_chart, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.chartCoordinate, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.chart_coordinate_encoding, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.mixCoordinate, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.mix_coordinate_bounds, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.mix_weighted, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.chart_of_mix, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.reached_coordinate_bounds, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.frameSection, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.frame_section_value, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.frame_section_depends_only_on_matrix, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.chart_density_of_reached, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.frame_section, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.frameReset, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.frame_reset_readout, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.recover_ray_parameter, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.frame_reset_ray, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.frameFormed, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.frame_formed_fixed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.frame_reset_formed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.frame_reset_idempotent, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.ray_zero, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.ray_one, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.lower_endpoint_fixed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.upper_endpoint_fixed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.root_zero_control, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.ray_supported, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantumSection, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantum_section, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantumReset, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantum_reset_is_section, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantumFormed, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantum_reset_readout, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantum_reset_idempotent, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantum_formed_fixed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantum_reset_formed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.quantum_pairing_return, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.retainedGeometrySection, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.retained_geometry_section, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.retained_geometry_reset_readout, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.original_kernel_laws, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.joinSection, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.joinReset, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.join_section, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.join_reset_identity, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.join_reset_idempotent, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.joinFormed, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.join_formed_fixed, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.joinQuantumProjection, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.joinGeometryProjection, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.join_observation_squares, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.join_retains_both, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.parent_resets_after_join, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.all_retained_parent_sections, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.kernelMetricOnly, "DEFINITION"),
    (`SixBirdsQGGR.Substrate.ParentSections.kernel_only_metric_factors_quantum, "THEOREM"),
    (`SixBirdsQGGR.Substrate.ParentSections.kernel_only_metric_no_split, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P835 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P835 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P835 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P835 unsafe/partial {n}"
    logInfo m!"P835_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P835 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P835 unexpected axiom {n}"
  logInfo m!"P835_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P835_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P835_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

