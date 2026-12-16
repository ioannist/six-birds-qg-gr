import SixBirdsQGGR.Process.Choi
import SixBirdsQGGR.Process.SectorReadouts

/-! A fixed tomographically complete family on a grouped pair of qubit wires.
The sixteen settings are four diagonal, six real-plus and six imaginary-plus
projectors. All matrix entries are rational real/imaginary numbers. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalFrame
abbrev Local := Qubit × Qubit
abbrev Setting := Fin 16

def coordinate (p : Local) : ℕ := 2*p.1.val + p.2.val

def edgeLo : ℕ → ℕ
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 2

def edgeHi : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 3 | _ => 3

def vector (r : Setting) (p : Local) : ℂ :=
  if r.val < 4 then if coordinate p = r.val then 1 else 0
  else
    let k := if r.val < 10 then r.val-4 else r.val-10
    if coordinate p = edgeLo k then 1
    else if coordinate p = edgeHi k then if r.val < 10 then 1 else Complex.I
    else 0

def weight (r : Setting) : ℂ := if r.val < 4 then 1 else 1/2

def projector (r : Setting) : Choi :=
  weight r • Matrix.vecMulVec (vector r) (star (vector r))

/-- Trace-dual matrix for the fixed local projector frame. -/
def dual (r : Setting) : Choi := fun i j =>
  if r.val < 4 then
    if i=j then if coordinate i=r.val then 1 else 0
    else if coordinate i=r.val ∨ coordinate j=r.val then
      if coordinate i < coordinate j then -(1/2)+Complex.I/2 else -(1/2)-Complex.I/2
    else 0
  else
    let k := if r.val < 10 then r.val-4 else r.val-10
    if coordinate i=edgeLo k ∧ coordinate j=edgeHi k then
      if r.val < 10 then 1 else -Complex.I
    else if coordinate i=edgeHi k ∧ coordinate j=edgeLo k then
      if r.val < 10 then 1 else Complex.I
    else 0

set_option maxHeartbeats 0

theorem weight_nonneg (r : Setting) : 0 ≤ weight r := by
  unfold weight
  split_ifs <;> norm_num [Complex.nonneg_iff]

theorem projector_positive (r : Setting) : (projector r).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star (vector r)).smul (weight_nonneg r)

theorem weighted_norm (r : Setting) :
    weight r * (∑ p : Local, star (vector r p) * vector r p) = 1 := by
  fin_cases r <;> norm_num [weight, vector, coordinate, edgeLo, edgeHi,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.ext_iff]

theorem projector_square (r : Setting) : projector r * projector r = projector r := by
  ext i j
  change (∑ k, (weight r * (vector r i * star (vector r k))) *
    (weight r * (vector r k * star (vector r j)))) = weight r * (vector r i * star (vector r j))
  calc
    _ = (weight r * (vector r i * star (vector r j))) *
        (weight r * ∑ k, star (vector r k) * vector r k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [weighted_norm]; ring

theorem complement_positive (r : Setting) : (1-projector r).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-projector r)
  have he : (1-projector r).conjTranspose * (1-projector r) = 1-projector r := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (projector_positive r).isHermitian.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, projector_square]
    abel
  rwa [he] at h


end SixBirdsQGGR.Process.LocalFrame
