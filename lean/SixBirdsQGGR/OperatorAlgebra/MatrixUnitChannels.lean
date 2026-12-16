import SixBirdsQGGR.Foundation.KrausAmplification
import SixBirdsQGGR.Foundation.PartialTrace
import SixBirdsQGGR.OperatorAlgebra.FactorCommutants

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.MatrixUnitChannels

def coefficient (d : ℕ) : ℂ := (Real.sqrt (1/(d : ℝ)) : ℂ)

theorem coefficient_norm (d : ℕ) : star (coefficient d)*coefficient d=(d : ℂ)⁻¹ := by
  have hs : (coefficient d)^2=(d : ℂ)⁻¹ := by
    dsimp only [coefficient]
    have hsR : (Real.sqrt (1/(d : ℝ)))^2=(d : ℝ)⁻¹ := by
      simpa only [one_div] using Real.sq_sqrt (show (0 : ℝ) ≤ 1/(d : ℝ) by positivity)
    simpa only [Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]
      using congrArg Complex.ofReal hsR
  simpa only [coefficient,Complex.star_def,Complex.conj_ofReal,pow_two] using hs

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def operator (r : ℂ) (p : ι × ι) : CMatrix ι ι := Matrix.single p.1 p.2 r

theorem complete [Nonempty ι] (r : ℂ) (hr : star r*r=(Fintype.card ι : ℂ)⁻¹) :
    ∑ p : ι × ι, (operator r p)ᴴ*operator r p=1 := by
  have hrC : (starRingEnd ℂ) r*r=(Fintype.card ι : ℂ)⁻¹ := hr
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := ι)
  ext i j
  by_cases h : i=j
  · subst j
    simp [operator,Fintype.sum_prod_type,Matrix.conjTranspose_single,
      Matrix.single_mul_single_same,Matrix.sum_apply,Matrix.single_apply,hrC,hc,nsmul_eq_mul]
  · simp [operator,Fintype.sum_prod_type,Matrix.conjTranspose_single,
      Matrix.single_mul_single_same,Matrix.sum_apply,Matrix.single_apply,hr,h,Ne.symm h,ite_and]

theorem formula (r : ℂ) (hr : star r*r=(Fintype.card ι : ℂ)⁻¹) (M : CMatrix ι ι) :
    krausMap (operator r) M=(Fintype.card ι : ℂ)⁻¹ • (Matrix.trace M • (1 : CMatrix ι ι)) := by
  have hr' : r*star r=(Fintype.card ι : ℂ)⁻¹ := by rw [mul_comm,hr]
  have hs (v : ι) : r*M v v*star r=(Fintype.card ι : ℂ)⁻¹*M v v := by
    calc
      _ = (r*star r)*M v v := by ring
      _ = _ := by rw [hr']
  simp only [krausMap,Fintype.sum_prod_type,operator,Matrix.conjTranspose_single,
    Matrix.single_mul_mul_single,hs]
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.sum_apply,Matrix.single_apply,Matrix.trace,Finset.mul_sum]
  · simp [Matrix.sum_apply,Matrix.single_apply,h,Ne.symm h,ite_and]

def discardRight (r : ℂ) (p : κ × κ) : CMatrix (ι × κ) (ι × κ) :=
  (1 : CMatrix ι ι) ⊗ₖ operator r p

def discardLeft (r : ℂ) (p : ι × ι) : CMatrix (ι × κ) (ι × κ) :=
  operator r p ⊗ₖ (1 : CMatrix κ κ)

theorem discardRight_complete [Nonempty κ] (r : ℂ)
    (hr : star r*r=(Fintype.card κ : ℂ)⁻¹) :
    ∑ p : κ × κ, (discardRight (ι := ι) r p)ᴴ*discardRight r p=1 := by
  simp only [discardRight,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hs : (∑ p : κ × κ, (1 : CMatrix ι ι) ⊗ₖ ((operator r p)ᴴ*operator r p))=
      (1 : CMatrix ι ι) ⊗ₖ (∑ p : κ × κ, (operator r p)ᴴ*operator r p) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [Matrix.sum_apply,Finset.mul_sum]
  rw [hs,complete r hr,Matrix.one_kronecker_one]

theorem discardLeft_complete [Nonempty ι] (r : ℂ)
    (hr : star r*r=(Fintype.card ι : ℂ)⁻¹) :
    ∑ p : ι × ι, (discardLeft (κ := κ) r p)ᴴ*discardLeft r p=1 := by
  simp only [discardLeft,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hs : (∑ p : ι × ι, ((operator r p)ᴴ*operator r p) ⊗ₖ (1 : CMatrix κ κ))=
      (∑ p : ι × ι, (operator r p)ᴴ*operator r p) ⊗ₖ (1 : CMatrix κ κ) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [Matrix.sum_apply,Finset.sum_mul]
  rw [hs,complete r hr,Matrix.one_kronecker_one]

end SixBirdsQGGR.MatrixUnitChannels
