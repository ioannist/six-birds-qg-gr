import Lean.Util.CollectAxioms
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
P6611 SOURCE ONLY. No compiler or axiom qualification has been run.

The real 4x4 law consumed by P6609 section4: six signed null-root pairs of
the ACTUAL quadratic form, plus its positive determinant volume density,
recover the entire raw metric, including every cross term. The final theorem
is conditional on convergence of observed roots and densities. It does not
derive those convergence premises from native finite causal/order data.

Coordinates: index0 is time, indices1/2/3 are the fixed spatial coordinates.
Units: root slopes and matrix entries use the same declared coordinate units;
density is sqrt(abs(det g)) in those coordinates. No extra calibration enters.
-/

set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
set_option autoImplicit false

noncomputable section

open Filter Matrix
open scoped Topology BigOperators

namespace SixBirdsQGGR.Continuum.C4NativeMetricReconstruction

abbrev Metric := Matrix (Fin 4) (Fin 4) ℝ

/-- Six observed pairs, ordered as `(negative root, positive root)`.
This is data only: there are no reconstruction or metric-equality fields. -/
abbrev RootData := Fin 6 → ℝ × ℝ

/-- e1,e2,e3,e1+e2,e1+e3,e2+e3, in that fixed order. -/
def direction (k : Fin 6) : Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]] k

/-- The actual four-vector (1,r*w), without a surrogate quadratic model. -/
def ray (k : Fin 6) (r : ℝ) : Fin 4 → ℝ :=
  ![1, r * direction k 0, r * direction k 1, r * direction k 2]

/-- Actual raw-matrix evaluation v^T g v. -/
def quadratic (g : Metric) (v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, v i * g i j * v j

def rootQ (R : RootData) (k : Fin 6) : ℝ :=
  -1 / ((R k).1 * (R k).2)

def rootA (R : RootData) (k : Fin 6) : ℝ :=
  ((R k).1 + (R k).2) / (2 * ((R k).1 * (R k).2))

/-- Entire normalized matrix; the spatial off-diagonals use pair sums. -/
def normalized (R : RootData) : Metric :=
  ![![-1, rootA R 0, rootA R 1, rootA R 2],
    ![rootA R 0, rootQ R 0,
      (rootQ R 3 - rootQ R 0 - rootQ R 1) / 2,
      (rootQ R 4 - rootQ R 0 - rootQ R 2) / 2],
    ![rootA R 1, (rootQ R 3 - rootQ R 0 - rootQ R 1) / 2,
      rootQ R 1, (rootQ R 5 - rootQ R 1 - rootQ R 2) / 2],
    ![rootA R 2, (rootQ R 4 - rootQ R 0 - rootQ R 2) / 2,
      (rootQ R 5 - rootQ R 1 - rootQ R 2) / 2, rootQ R 2]]

def volumeDensity (g : Metric) : ℝ := Real.sqrt |g.det|

/-- Totalized decoder. Real division/sqrt give a value on EVERY early input.
Only the limiting data need the nonzero margins proved below. -/
def decode (R : RootData) (rho : ℝ) : Metric :=
  Real.sqrt (rho / volumeDensity (normalized R)) • normalized R

private def spatialCoeff (g : Metric) (k : Fin 6) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    direction k i * g i.succ j.succ * direction k j

private def mixedCoeff (g : Metric) (k : Fin 6) : ℝ :=
  ∑ i : Fin 3, g 0 i.succ * direction k i

private theorem quadratic_ray (g : Metric)
    (hsym : ∀ i j, g i j = g j i) (k : Fin 6) (r : ℝ) :
    quadratic g (ray k r) =
      g 0 0 + 2 * r * mixedCoeff g k + r ^ 2 * spatialCoeff g k := by
  have h10 := hsym (1 : Fin 4) 0
  have h20 := hsym (2 : Fin 4) 0
  have h30 := hsym (3 : Fin 4) 0
  have h21 := hsym (2 : Fin 4) 1
  have h31 := hsym (3 : Fin 4) 1
  have h32 := hsym (3 : Fin 4) 2
  fin_cases k <;>
    simp [quadratic, ray, direction, mixedCoeff, spatialCoeff,
      Fin.sum_univ_succ, h10, h20, h30, h21, h31, h32] <;> ring

/-- Algebra is derived from actual two-root equations, with no normalized
entry hypothesis. The negative constant prevents a degenerate polynomial. -/
private theorem two_roots (c B A rm rp : ℝ)
    (hc : c < 0) (hm : rm < 0) (hp : 0 < rp)
    (hminus : c + 2 * rm * B + rm ^ 2 * A = 0)
    (hplus : c + 2 * rp * B + rp ^ 2 * A = 0) :
    -1 / (rm * rp) = A / (-c) ∧
      (rm + rp) / (2 * (rm * rp)) = B / (-c) := by
  have hdiff : rp - rm ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans hm hp))
  have hprodne : rm * rp ≠ 0 := mul_ne_zero (ne_of_lt hm) (ne_of_gt hp)
  have hcne : -c ≠ 0 := neg_ne_zero.mpr (ne_of_lt hc)
  have hfactor : (rp - rm) * (A * (rp + rm) + 2 * B) = 0 := by
    nlinarith only [hminus, hplus]
  have hsum : A * (rp + rm) + 2 * B = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hdiff
  have hsumrm := congrArg (fun x : ℝ => x * rm) hsum
  have hproduct : A * (rm * rp) = c := by
    nlinarith only [hminus, hsumrm]
  constructor
  · apply (div_eq_div_iff hprodne hcne).2
    nlinarith only [hproduct]
  · apply (div_eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hprodne)
      hcne).2
    have hsumprod := congrArg (fun x : ℝ => x * (rm * rp)) hsum
    have hprod_sum := congrArg (fun x : ℝ => x * (rm + rp)) hproduct
    nlinarith only [hsumprod, hprod_sum]

private theorem normalized_eq (g : Metric)
    (hsym : ∀ i j, g i j = g j i) (htime : g 0 0 < 0)
    (R : RootData)
    (hneg : ∀ k, (R k).1 < 0) (hpos : ∀ k, 0 < (R k).2)
    (hnullNeg : ∀ k, quadratic g (ray k (R k).1) = 0)
    (hnullPos : ∀ k, quadratic g (ray k (R k).2) = 0) :
    normalized R = (1 / (-g 0 0)) • g := by
  have hroot : ∀ k,
      rootQ R k = spatialCoeff g k / (-g 0 0) ∧
        rootA R k = mixedCoeff g k / (-g 0 0) := by
    intro k
    have hm := hnullNeg k
    have hp := hnullPos k
    rw [quadratic_ray g hsym k (R k).1] at hm
    rw [quadratic_ray g hsym k (R k).2] at hp
    exact two_roots (g 0 0) (mixedCoeff g k) (spatialCoeff g k)
      (R k).1 (R k).2 htime (hneg k) (hpos k) hm hp
  have hq : ∀ k, rootQ R k = spatialCoeff g k / (-g 0 0) :=
    fun k => (hroot k).1
  have ha : ∀ k, rootA R k = mixedCoeff g k / (-g 0 0) :=
    fun k => (hroot k).2
  have hc : g 0 0 ≠ 0 := ne_of_lt htime
  have hsc : -g 0 0 ≠ 0 := neg_ne_zero.mpr hc
  have h10 := hsym (1 : Fin 4) 0
  have h20 := hsym (2 : Fin 4) 0
  have h30 := hsym (3 : Fin 4) 0
  have h21 := hsym (2 : Fin 4) 1
  have h31 := hsym (3 : Fin 4) 1
  have h32 := hsym (3 : Fin 4) 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [normalized, hq, ha, mixedCoeff, spatialCoeff, direction,
      Fin.sum_univ_succ, h10, h20, h30, h21, h31, h32, smul_eq_mul] <;>
    field_simp [hc, hsc] <;> ring

private theorem scale_data (g : Metric)
    (hsym : ∀ i j, g i j = g j i) (htime : g 0 0 < 0)
    (hdet : g.det < 0) (R : RootData)
    (hneg : ∀ k, (R k).1 < 0) (hpos : ∀ k, 0 < (R k).2)
    (hnullNeg : ∀ k, quadratic g (ray k (R k).1) = 0)
    (hnullPos : ∀ k, quadratic g (ray k (R k).2) = 0) :
    volumeDensity (normalized R) ≠ 0 ∧
      Real.sqrt (volumeDensity g / volumeDensity (normalized R)) = -g 0 0 := by
  let s : ℝ := -g 0 0
  let N : Metric := normalized R
  have hs : 0 < s := neg_pos.mpr htime
  have hN : N = (1 / s) • g :=
    normalized_eq g hsym htime R hneg hpos hnullNeg hnullPos
  have hscale : s • N = g := by
    rw [hN, smul_smul, one_div, mul_inv_cancel₀ hs.ne', one_smul]
  have hdetScale : g.det = s ^ 4 * N.det := by
    calc
      g.det = (s • N).det := congrArg Matrix.det hscale.symm
      _ = s ^ 4 * N.det := by
        simpa only [Fintype.card_fin] using Matrix.det_smul N s
  have hNdet : N.det < 0 := by
    by_contra hn
    have hnon := mul_nonneg (pow_nonneg hs.le 4) (le_of_not_gt hn)
    rw [← hdetScale] at hnon
    exact (not_le_of_gt hdet) hnon
  have hV : volumeDensity N ≠ 0 := by
    exact Real.sqrt_ne_zero'.2 (abs_pos.mpr (ne_of_lt hNdet))
  have hvolume : volumeDensity g = s ^ 2 * volumeDensity N := by
    unfold volumeDensity
    rw [hdetScale, abs_mul, abs_of_nonneg (pow_nonneg hs.le 4),
      Real.sqrt_mul (pow_nonneg hs.le 4)]
    have hpow : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [hpow, Real.sqrt_sq (sq_nonneg s)]
  refine ⟨hV, ?_⟩
  change Real.sqrt (volumeDensity g / volumeDensity N) = s
  rw [hvolume, mul_div_cancel_right₀ (s ^ 2) hV, Real.sqrt_sq hs.le]

/-- CENTRAL EXACT LAW. Six signed ACTUAL null-root pairs and the actual
coordinate determinant density reconstruct every entry of the real 4x4
metric. No equation in the hypotheses states the normalized or final return. -/
theorem decode_exact (g : Metric)
    (hsym : ∀ i j, g i j = g j i) (htime : g 0 0 < 0)
    (hdet : g.det < 0) (R : RootData)
    (hneg : ∀ k, (R k).1 < 0) (hpos : ∀ k, 0 < (R k).2)
    (hnullNeg : ∀ k, quadratic g (ray k (R k).1) = 0)
    (hnullPos : ∀ k, quadratic g (ray k (R k).2) = 0) :
    decode R (volumeDensity g) = g := by
  have hscale :=
    (scale_data g hsym htime hdet R hneg hpos hnullNeg hnullPos).2
  unfold decode
  rw [hscale, normalized_eq g hsym htime R hneg hpos hnullNeg hnullPos,
    smul_smul, one_div,
    mul_inv_cancel₀ (neg_ne_zero.mpr (ne_of_lt htime)), one_smul]

private theorem normalized_tendsto (R : RootData) (Rn : ℕ → RootData)
    (hneg : ∀ k, (R k).1 < 0) (hpos : ∀ k, 0 < (R k).2)
    (hminus : ∀ k, Tendsto (fun n => (Rn n k).1) atTop (𝓝 (R k).1))
    (hplus : ∀ k, Tendsto (fun n => (Rn n k).2) atTop (𝓝 (R k).2)) :
    Tendsto (fun n => normalized (Rn n)) atTop (𝓝 (normalized R)) := by
  have hq : ∀ k, Tendsto (fun n => rootQ (Rn n) k) atTop (𝓝 (rootQ R k)) := by
    intro k
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (-1))).div
      ((hminus k).mul (hplus k))
      (mul_ne_zero (ne_of_lt (hneg k)) (ne_of_gt (hpos k)))
  have ha : ∀ k, Tendsto (fun n => rootA (Rn n) k) atTop (𝓝 (rootA R k)) := by
    intro k
    exact ((hminus k).add (hplus k)).div
      ((tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul
          ((hminus k).mul (hplus k)))
      (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
        (mul_ne_zero (ne_of_lt (hneg k)) (ne_of_gt (hpos k))))
  have h01 := (((hq 3).sub (hq 0)).sub (hq 1)).div_const 2
  have h02 := (((hq 4).sub (hq 0)).sub (hq 2)).div_const 2
  have h12 := (((hq 5).sub (hq 1)).sub (hq 2)).div_const 2
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  fin_cases i <;> fin_cases j
  · simpa [normalized] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (-1)))
  · simpa [normalized] using ha 0
  · simpa [normalized] using ha 1
  · simpa [normalized] using ha 2
  · simpa [normalized] using ha 0
  · simpa [normalized] using hq 0
  · simpa [normalized] using h01
  · simpa [normalized] using h02
  · simpa [normalized] using ha 1
  · simpa [normalized] using h01
  · simpa [normalized] using hq 1
  · simpa [normalized] using h12
  · simpa [normalized] using ha 2
  · simpa [normalized] using h02
  · simpa [normalized] using h12
  · simpa [normalized] using hq 2

/-- FINITE-DATA RETURN. Root/density convergence are explicit conditional
application inputs. Observations may be zero, unordered, or otherwise bad
at arbitrarily many early stages; no eventual admissibility is assumed.
The standard limit margins are DERIVED from the actual null-root/sign and
metric determinant hypotheses, so the totalized decoder tends to raw g. -/
theorem decode_observations_tendsto (g : Metric)
    (hsym : ∀ i j, g i j = g j i) (htime : g 0 0 < 0)
    (hdet : g.det < 0) (R : RootData)
    (hneg : ∀ k, (R k).1 < 0) (hpos : ∀ k, 0 < (R k).2)
    (hnullNeg : ∀ k, quadratic g (ray k (R k).1) = 0)
    (hnullPos : ∀ k, quadratic g (ray k (R k).2) = 0)
    (Rn : ℕ → RootData) (rhoN : ℕ → ℝ)
    (hminus : ∀ k, Tendsto (fun n => (Rn n k).1) atTop (𝓝 (R k).1))
    (hplus : ∀ k, Tendsto (fun n => (Rn n k).2) atTop (𝓝 (R k).2))
    (hdensity : Tendsto rhoN atTop (𝓝 (volumeDensity g))) :
    Tendsto (fun n => decode (Rn n) (rhoN n)) atTop (𝓝 g) := by
  have hN := normalized_tendsto R Rn hneg hpos hminus hplus
  have hdetN : Tendsto (fun n => (normalized (Rn n)).det) atTop
      (𝓝 (normalized R).det) :=
    (((continuous_id : Continuous (fun A : Metric => A)).matrix_det).tendsto
      (normalized R)).comp hN
  have hvol : Tendsto (fun n => volumeDensity (normalized (Rn n))) atTop
      (𝓝 (volumeDensity (normalized R))) := hdetN.abs.sqrt
  have hmargin : volumeDensity (normalized R) ≠ 0 :=
    (scale_data g hsym htime hdet R hneg hpos hnullNeg hnullPos).1
  have hscale := (hdensity.div hvol hmargin).sqrt
  have hdecoded := hscale.smul hN
  have hexact := decode_exact g hsym htime hdet R hneg hpos hnullNeg hnullPos
  change Tendsto (fun n => decode (Rn n) (rhoN n)) atTop
    (𝓝 (decode R (volumeDensity g))) at hdecoded
  simpa only [hexact] using hdecoded

end SixBirdsQGGR.Continuum.C4NativeMetricReconstruction

end
