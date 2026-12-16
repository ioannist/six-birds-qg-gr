import SixBirdsQGGR.Mediation.ProcessEmbedding
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! A rank-one phase can carry a vector to any other vector of equal norm.
The direction is their difference. Thus it is orthogonal to every previously
fixed column orthogonal to both vectors. The zero direction acts trivially. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity

variable {ι : Type} [Fintype ι]

def mass (v : ι → ℂ) : ℂ := star v ⬝ᵥ v

theorem star_mass (v : ι → ℂ) : star (mass v) = mass v :=
  (Matrix.star_dotProduct v v).symm

theorem mass_ne {v : ι → ℂ} (hv : v ≠ 0) : mass v ≠ 0 :=
  mt dotProduct_star_self_eq_zero.mp hv

def proj (v : ι → ℂ) : Matrix ι ι ℂ :=
  (mass v)⁻¹ • vecMulVec v (star v)

theorem proj_adj (v : ι → ℂ) : (proj v)ᴴ = proj v := by
  rw [proj, conjTranspose_smul, conjTranspose_vecMulVec, star_star,
    star_inv₀, star_mass]

theorem proj_mul (v : ι → ℂ) : proj v * proj v = proj v := by
  by_cases hv : v = 0
  · simp [hv, proj]
  unfold proj
  rw [smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec,
    vecMulVec_smul, smul_smul, smul_smul]
  change ((mass v)⁻¹ * (mass v)⁻¹ * mass v) • vecMulVec v (star v) = _
  rw [mul_assoc, inv_mul_cancel₀ (mass_ne hv), mul_one]

variable [DecidableEq ι]

def rot (v : ι → ℂ) (z : ℂ) : Matrix ι ι ℂ := 1 + (z - 1) • proj v

theorem rot_adj (v : ι → ℂ) (z : ℂ) : (rot v z)ᴴ = rot v (star z) := by
  rw [rot, rot, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    star_sub, star_one, proj_adj]

theorem rot_mul (v : ι → ℂ) (z w : ℂ) : rot v z * rot v w = rot v (z*w) := by
  unfold rot
  rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, proj_mul,
    smul_smul, add_assoc, ← add_smul, ← add_smul]
  congr 2
  ring

theorem rot_unit (v : ι → ℂ) {z : ℂ} (h : star z * z = 1) :
    (rot v z)ᴴ * rot v z = 1 := by
  rw [rot_adj, rot_mul, h]
  simp [rot]

theorem rot_act (v x : ι → ℂ) (z : ℂ) :
    rot v z *ᵥ x = x + ((z-1) * (mass v)⁻¹ * (star v ⬝ᵥ x)) • v := by
  rw [rot, proj, add_mulVec, one_mulVec, smul_smul, smul_mulVec, vecMulVec_mulVec]
  have h : MulOpposite.op (star v ⬝ᵥ x) • v = (star v ⬝ᵥ x) • v := by
    funext j
    exact mul_comm _ _
  rw [h, smul_smul]

theorem rot_fix {v x : ι → ℂ} (z : ℂ) (h : star v ⬝ᵥ x = 0) : rot v z *ᵥ x = x := by
  simp [rot_act,h]

theorem align (x y : ι → ℂ) (h : mass x = mass y) :
    ∃ z : ℂ, star z * z = 1 ∧ rot (x-y) z *ᵥ x = y := by
  by_cases hxy : x-y = 0
  · exact ⟨1,by simp, by simp [rot, sub_eq_zero.mp hxy]⟩
  let v := x - y
  let a := star v ⬝ᵥ x
  have hv : mass v ≠ 0 := mass_ne hxy
  have ha : a + star a = mass v := by
    unfold mass at h
    dsimp only [mass, a, v]
    rw [← Matrix.star_dotProduct x (x-y)]
    simp only [star_sub, sub_dotProduct, dotProduct_sub, h]
    ring
  have hn : a ≠ 0 := by
    intro hz
    exact hv (by rw [← ha,hz]; simp)
  have hc : star a ≠ 0 := by simpa using hn
  have hz : star (1 - mass v/a) * (1 - mass v/a) = 1 := by
    rw [star_sub,star_one,star_div₀,star_mass,← ha]
    field_simp
    ring
  refine ⟨1 - mass v/a,hz,?_⟩
  rw [rot_act]
  have mul : (1 - mass v/a - 1) * (mass v)⁻¹ * a = -1 := by
    field_simp
    ring
  change x + ((1 - mass v/a - 1) * (mass v)⁻¹ * a) • v = y
  rw [mul, neg_one_smul]
  dsimp only [v]
  abel

end SixBirdsQGGR.Completion.Gravity
