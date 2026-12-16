import Mathlib

namespace SixBirdsQGGR

/-- The half-gap bound holds for an arbitrary pseudometric target space. -/
theorem predictor_half_gap_dist {S Q Y : Type*} [PseudoMetricSpace Y]
    (q : S → Q) (F : S → Y) (x y : S) (hxy : q x = q y) (predictor : Q → Y) :
    dist (F x) (F y) / 2 ≤
      max (dist (F x) (predictor (q x))) (dist (F y) (predictor (q y))) := by
  rw [← hxy]
  have ht := dist_triangle (F x) (predictor (q x)) (F y)
  rw [dist_comm (predictor (q x)) (F y)] at ht
  have h1 := le_max_left (dist (F x) (predictor (q x))) (dist (F y) (predictor (q x)))
  have h2 := le_max_right (dist (F x) (predictor (q x))) (dist (F y) (predictor (q x)))
  linarith

/-- A same-readout pair forces the half-gap lower bound for every predictor.
No future-observability or linear-residual premise is used. -/
theorem predictor_half_gap {S Q : Type*} (q : S → Q) (F : S → ℝ)
    (x y : S) (hxy : q x = q y) (predictor : Q → ℝ) :
    |F x - F y| / 2 ≤ max |F x - predictor (q x)| |F y - predictor (q y)| := by
  rw [← hxy]
  have ht : |F x - F y| ≤ |F x - predictor (q x)| + |F y - predictor (q x)| := by
    calc
      |F x - F y| = |(F x - predictor (q x)) + (predictor (q x) - F y)| := by congr 1; ring
      _ ≤ |F x - predictor (q x)| + |predictor (q x) - F y| := abs_add_le _ _
      _ = |F x - predictor (q x)| + |F y - predictor (q x)| := by rw [abs_sub_comm (predictor (q x)) (F y)]
  have h1 := le_max_left |F x - predictor (q x)| |F y - predictor (q x)|
  have h2 := le_max_right |F x - predictor (q x)| |F y - predictor (q x)|
  linarith

end SixBirdsQGGR
