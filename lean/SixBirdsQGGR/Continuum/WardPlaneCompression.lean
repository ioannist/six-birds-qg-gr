import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two-dimensional exact algebra used in the spectator compression
of a positive symmetric tensor-wave first-order coefficient. -/

namespace SixBirdsQGGR.Continuum.WardPlaneCompression

abbrev PlaneRows := Fin 3 → Fin 2 → ℝ

def affine (a : Fin 3 → ℝ) (x y : ℝ) : ℝ :=
  a 0 + x * a 1 + y * a 2

def row (A : PlaneRows) (j : Fin 2) (x y : ℝ) : ℝ :=
  affine (fun i => A i j) x y

def spatialRay (A : PlaneRows) (rotation : Fin 3 → ℝ) (x y : ℝ) : ℝ × ℝ :=
  (-row A 0 x y - y * affine rotation x y,
   -row A 1 x y + x * affine rotation x y)

def temporalRay (B : PlaneRows) (x y : ℝ) : ℝ :=
  x * row B 0 x y + y * row B 1 x y

def perpendicular (x y : ℝ) (ray : ℝ × ℝ) : ℝ :=
  -y * ray.1 + x * ray.2

private theorem spatial_diagonal_eq (A : PlaneRows) (rotation : Fin 3 → ℝ)
    (screen : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      perpendicular x y (spatialRay A rotation x y) = 0) :
    A 1 0 = A 2 1 := by
  have p1 := screen 1 0 (by norm_num)
  have m1 := screen (-1) 0 (by norm_num)
  have p2 := screen 0 1 (by norm_num)
  have m2 := screen 0 (-1) (by norm_num)
  have oblique := screen (3 / 5) (4 / 5) (by norm_num)
  have reverse := screen (-3 / 5) (-4 / 5) (by norm_num)
  norm_num [perpendicular, spatialRay, row, affine] at p1 m1 p2 m2 oblique reverse
  linarith

/-- A positive compressed connection preserving all null-transverse
columns forces the two spatial normal diagonal entries to agree. -/
theorem full_transverse_diagonal_eq (A B : PlaneRows) (rotation : Fin 3 → ℝ)
    (w₁ w₂ : ℝ)
    (compatible₁ : A 1 0 + B 1 0 = -2 * w₁)
    (compatible₂ : A 2 1 + B 2 1 = -2 * w₂)
    (preserve : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      (spatialRay A rotation x y).1 + x * temporalRay B x y = 0 ∧
      (spatialRay A rotation x y).2 + y * temporalRay B x y = 0) :
    w₁ = w₂ := by
  have p1 := (preserve 1 0 (by norm_num)).1
  have m1 := (preserve (-1) 0 (by norm_num)).1
  have p2 := (preserve 0 1 (by norm_num)).2
  have m2 := (preserve 0 (-1) (by norm_num)).2
  norm_num [spatialRay, temporalRay, row, affine] at p1 m1 p2 m2
  have diag := spatial_diagonal_eq A rotation (by
    intro x y unit
    obtain ⟨hx, hy⟩ := preserve x y unit
    unfold perpendicular
    linear_combination -y * hx + x * hy)
  linarith

private theorem affine_diagonal_eq (M : PlaneRows)
    (screen : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      perpendicular x y (row M 0 x y, row M 1 x y) = 0) :
    M 1 0 = M 2 1 := by
  have p1 := screen 1 0 (by norm_num)
  have m1 := screen (-1) 0 (by norm_num)
  have p2 := screen 0 1 (by norm_num)
  have m2 := screen 0 (-1) (by norm_num)
  have oblique := screen (3 / 5) (4 / 5) (by norm_num)
  have reverse := screen (-3 / 5) (-4 / 5) (by norm_num)
  norm_num [perpendicular, row, affine] at p1 m1 p2 m2 oblique reverse
  linarith

/-- Transporting both physical screen constraints in the pencil forces
the same equality, even without testing the temporal output row. -/
theorem both_screen_constraints_diagonal_eq (W A : PlaneRows) (rotation : Fin 3 → ℝ)
    (preserve : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      perpendicular x y (spatialRay A rotation x y) = 0 ∧
      perpendicular x y (row (W + A) 0 x y, row (W + A) 1 x y) = 0) :
    W 1 0 = W 2 1 := by
  have diagA := spatial_diagonal_eq A rotation (fun x y h => (preserve x y h).1)
  have diagSum := affine_diagonal_eq (W + A) (fun x y h => (preserve x y h).2)
  change W 1 0 + A 1 0 = W 2 1 + A 2 1 at diagSum
  linarith

end SixBirdsQGGR.Continuum.WardPlaneCompression
