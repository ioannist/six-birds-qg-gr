import SixBirdsQGGR.OperatorAlgebra.MatrixUnitChannels

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.MatrixUnitChannels

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem discardRight_sandwich (r : ℂ) (u v y y' : κ) (x x' : ι)
    (M : CMatrix (ι × κ) (ι × κ)) :
    (discardRight (ι := ι) r (u,v)*M*(discardRight r (u,v))ᴴ : CMatrix (ι × κ) (ι × κ)) (x,y) (x',y')=
      if y=u ∧ y'=u then (r*star r)*M (x,v) (x',v) else 0 := by
  simp only [discardRight,operator,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_single]
  by_cases hy : y=u <;> by_cases hy' : y'=u <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
      Matrix.single_apply,Matrix.one_apply,ite_and,ite_mul,mul_ite,hy,hy',eq_comm] <;> try ring <;> aesop

theorem discardLeft_sandwich (r : ℂ) (u v x x' : ι) (y y' : κ)
    (M : CMatrix (ι × κ) (ι × κ)) :
    (discardLeft (κ := κ) r (u,v)*M*(discardLeft r (u,v))ᴴ : CMatrix (ι × κ) (ι × κ)) (x,y) (x',y')=
      if x=u ∧ x'=u then (r*star r)*M (v,y) (v,y') else 0 := by
  simp only [discardLeft,operator,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_single]
  by_cases hx : x=u <;> by_cases hx' : x'=u <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
      Matrix.single_apply,Matrix.one_apply,ite_and,ite_mul,mul_ite,hx,hx',eq_comm] <;> try ring <;> aesop

theorem discardRight_formula (r : ℂ)
    (hr : star r*r=(Fintype.card κ : ℂ)⁻¹) (M : CMatrix (ι × κ) (ι × κ)) :
    krausMap (discardRight r) M=
      ((Fintype.card κ : ℂ)⁻¹ • partialTraceRight M) ⊗ₖ (1 : CMatrix κ κ) := by
  have hr' : r*star r=(Fintype.card κ : ℂ)⁻¹ := by rw [mul_comm,hr]
  have hrC : r*(starRingEnd ℂ) r=(Fintype.card κ : ℂ)⁻¹ := hr'
  ext ⟨x,y⟩ ⟨x',y'⟩
  by_cases h : y=y'
  · subst y'
    simp [krausMap,Fintype.sum_prod_type,Matrix.sum_apply,discardRight_sandwich,
      hrC,partialTraceRight,Finset.mul_sum,eq_comm]
  · simp [krausMap,Fintype.sum_prod_type,Matrix.sum_apply,discardRight_sandwich,
      hr',partialTraceRight,h,Ne.symm h,ite_and]

theorem discardLeft_formula (r : ℂ)
    (hr : star r*r=(Fintype.card ι : ℂ)⁻¹) (M : CMatrix (ι × κ) (ι × κ)) :
    krausMap (discardLeft r) M=(1 : CMatrix ι ι) ⊗ₖ
      ((Fintype.card ι : ℂ)⁻¹ • (fun y y' => ∑ x, M (x,y) (x,y'))) := by
  have hr' : r*star r=(Fintype.card ι : ℂ)⁻¹ := by rw [mul_comm,hr]
  have hrC : r*(starRingEnd ℂ) r=(Fintype.card ι : ℂ)⁻¹ := hr'
  ext ⟨x,y⟩ ⟨x',y'⟩
  by_cases h : x=x'
  · subst x'
    simp [krausMap,Fintype.sum_prod_type,Matrix.sum_apply,discardLeft_sandwich,
      hrC,Finset.mul_sum,eq_comm]
  · simp [krausMap,Fintype.sum_prod_type,Matrix.sum_apply,discardLeft_sandwich,
      hr',h,Ne.symm h,ite_and]

end SixBirdsQGGR.MatrixUnitChannels
