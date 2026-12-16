import SixBirdsQGGR.Foundation.PositiveGramFactor

/-! A finite deterministic-comb step constructed from its marginal equation.
Reduced spectral support supplies the required right inverse. Equal-Gram
extraction constructs the isometry; no unit-norm Kraus hypothesis is assumed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.CombStep
variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]
  [DecidableEq I] [DecidableEq J] [DecidableEq O]
variable (M : CMatrix I I) (hM : M.PosSemidef)
  (N : CMatrix (I×J×O) (I×J×O)) (hN : N.PosSemidef)

abbrev Memory := PositiveGramFactor.Support M hM
abbrev NextMemory := PositiveGramFactor.Support N hN

def model : CMatrix (J×Memory M hM) (I×J) := fun p q =>
  if p.1=q.2 then star (PositiveGramFactor.factor M hM p.2 q.1) else 0

def modelRight : CMatrix (I×J) (J×Memory M hM) := fun q p =>
  if p.1=q.2 then star (PositiveGramFactor.rightInverse M hM q.1 p.2) else 0

def target : CMatrix (O×NextMemory N hN) (I×J) := fun p q =>
  star (PositiveGramFactor.factor N hN p.2 (q.1,q.2,p.1))

theorem conjugate_right (e f : Memory M hM) :
    (∑ i, star (PositiveGramFactor.factor M hM e i)*
      star (PositiveGramFactor.rightInverse M hM i f))=if e=f then 1 else 0 := by
  have h := congrArg (fun X : CMatrix (Memory M hM) (Memory M hM) => star (X e f))
    (PositiveGramFactor.factor_rightInverse M hM)
  simpa [Matrix.mul_apply,Matrix.one_apply,star_sum,star_mul,mul_comm] using h

theorem model_right : model (J:=J) M hM*modelRight (J:=J) M hM=1 := by
  ext ⟨j,e⟩ ⟨k,f⟩
  by_cases he : j=k
  · subst k
    simpa [model,modelRight,Matrix.mul_apply,Fintype.sum_prod_type,
      mul_ite,ite_mul,Matrix.one_apply] using conjugate_right M hM e f
  · simp [model,modelRight,Matrix.mul_apply,Fintype.sum_prod_type,
      mul_ite,ite_mul,he,Matrix.one_apply,Prod.ext_iff]

theorem factor_conjugate_gram (i k : I) :
    (∑ e, PositiveGramFactor.factor M hM e i*star (PositiveGramFactor.factor M hM e k))=M k i := by
  have h := congrArg (fun X : CMatrix I I => X k i) (PositiveGramFactor.factor_gram M hM)
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm] using h

theorem model_gram (p q : I×J) :
    ((model (J:=J) M hM).conjTranspose*model (J:=J) M hM) p q=if p.2=q.2 then M q.1 p.1 else 0 := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  by_cases he : j=l
  · subst l
    simpa [model,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      ite_mul,mul_ite] using factor_conjugate_gram M hM i k
  · simp [model,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      he,Ne.symm he,ite_mul,mul_ite]

variable (hm : ∀ i k j l, (∑ o, N (i,j,o) (k,l,o))=if j=l then M i k else 0)

include hm

theorem target_gram (p q : I×J) :
    ((target N hN).conjTranspose*target N hN) p q=if p.2=q.2 then M q.1 p.1 else 0 := by
  simp only [target,Matrix.mul_apply,Matrix.conjTranspose_apply,star_star,Fintype.sum_prod_type]
  simp_rw [factor_conjugate_gram N hN]
  simpa only [eq_comm] using hm q.1 p.1 q.2 p.2

theorem same_gram : (target N hN).conjTranspose*target N hN=
    (model (J:=J) M hM).conjTranspose*model (J:=J) M hM := by
  ext p q
  rw [target_gram M N hN hm,model_gram]

def operator : CMatrix (O×NextMemory N hN) (J×Memory M hM) := target N hN*modelRight (J:=J) M hM

theorem operator_isometry : IsEncoding (operator M hM N hN) :=
  (GramExtraction.isometry_of_sameGram (target N hN) (model (J:=J) M hM) (modelRight (J:=J) M hM)
    (same_gram M hM N hN hm) (model_right M hM)).1

theorem target_return : target N hN=operator M hM N hN*model (J:=J) M hM :=
  (GramExtraction.isometry_of_sameGram (target N hN) (model (J:=J) M hM) (modelRight (J:=J) M hM)
    (same_gram M hM N hN hm) (model_right M hM)).2

theorem amplitude_return (i : I) (j : J) (o : O) (k : NextMemory N hN) :
    (∑ e, star (PositiveGramFactor.factor M hM e i)*operator M hM N hN (o,k) (j,e))=
      star (PositiveGramFactor.factor N hN k (i,j,o)) := by
  have h := congrArg (fun X : CMatrix (O×NextMemory N hN) (I×J) => X (o,k) (i,j))
    (target_return M hM N hN hm)
  simpa [target,Matrix.mul_apply,model,Fintype.sum_prod_type,mul_ite,mul_comm] using h.symm

def kraus (k : NextMemory N hN) : CMatrix O (J×Memory M hM) :=
  fun o p => operator M hM N hN (o,k) p

theorem kraus_complete : (∑ k, (kraus M hM N hN k).conjTranspose*kraus M hM N hN k)=1 := by
  have hi := operator_isometry M hM N hN hm
  ext p q
  have h := congrArg (fun X : CMatrix (J×Memory M hM) (J×Memory M hM) => X p q) hi
  simp only [IsEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] at h
  simp only [kraus,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact h

end SixBirdsQGGR.CombStep
