import SixBirdsQGGR.Foundation.DependentMemory

/-! Complete control on finite dependent public fibres. The controller sums
classical branches incoherently; the selected-fibre law holds for every
complex matrix, with no positivity or normalization premise. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.DependentMemory
open Process Process.LocalOperation
variable {R I O : Type} [Fintype R] [DecidableEq R]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  (E : R → Type) [∀ r,Fintype (E r)] [∀ r,DecidableEq (E r)]

def retain (g : (r:R) → History I (E r)) : History I (Sigma E) :=
  forget (fun r => compose (tagged E r) (g r))

theorem retain_effect (g : (r:R) → History I (E r)) :
    (retain E g).effect=∑ r,(g r).effect := by
  rw [retain,forget_effect]
  simp only [compose_effect _ _ (tagged_complete _ _)]

theorem retain_complete (g : (r:R) → History I (E r)) (hc:(∑ r,(g r).effect)=1) :
    (retain E g).complete := (retain_effect E g).trans hc

theorem retain_output (g : (r:R) → History I (E r)) (X:CMatrix I I) :
    (retain E g).output X=∑ r,embed E r ((g r).output X) := by
  simp only [retain,forget_output,compose_output,tagged_output]

def controlled (g : (r:R) → History (E r) O) : History (Sigma E) O :=
  ofFamily (fun p : (r:R) × Fin (g r).count => (g p.1).operator p.2*(tag E p.1).conjTranspose)

theorem controlled_complete (g : (r:R) → History (E r) O) (hc:∀ r,(g r).complete) :
    (controlled E g).complete := by
  change (controlled E g).effect=1
  rw [controlled,ofFamily_effect]
  simp only [Fintype.sum_sigma,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  calc
    _ = ∑ r,tag E r*(g r).effect*(tag E r).conjTranspose := by
      simp only [History.effect,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = 1 := by
      have he (r:R) : (g r).effect=1 := hc r
      simp_rw [he,Matrix.mul_one]
      exact tag_resolution E

theorem controlled_embed (g : (r:R) → History (E r) O) (r:R) (X:CMatrix (E r) (E r)) :
    (controlled E g).output (embed E r X)=(g r).output X := by
  rw [controlled,ofFamily_output]
  simp only [krausMap,Fintype.sum_sigma]
  have term (s:R) (j:Fin (g s).count) :
      ((g s).operator j*(tag E s).conjTranspose)*embed E r X*
        ((g s).operator j*(tag E s).conjTranspose).conjTranspose=
      (g s).operator j*((tag E s).conjTranspose*tag E r)*X*
        ((tag E r).conjTranspose*tag E s)*((g s).operator j).conjTranspose := by
    simp only [embed,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  simp_rw [term]
  rw [Finset.sum_eq_single r]
  · simp only [tag_left,Matrix.mul_one,Matrix.one_mul]
    rfl
  · intro s _ hs
    simp only [tag_orthogonal E s r hs,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero]
  · simp

theorem controlled_retain (g : (r:R) → History I (E r))
    (f : (r:R) → History (E r) O) (X:CMatrix I I) :
    (controlled E f).output ((retain E g).output X)=∑ r,(f r).output ((g r).output X) := by
  rw [retain_output,PublicRecord.output_sum]
  simp only [controlled_embed]

end SixBirdsQGGR.DependentMemory
