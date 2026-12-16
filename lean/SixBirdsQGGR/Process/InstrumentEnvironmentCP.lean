import SixBirdsQGGR.Process.InstrumentEnvironment
import SixBirdsQGGR.Process.OperationHistories

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Kronecker
namespace SixBirdsQGGR.InstrumentEnvironment
open Process
variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
 [DecidableEq I] [DecidableEq O] [DecidableEq A]

def unvec {R : Type*} (F : CMatrix R (I×O)) (r : R) : CMatrix O I :=
 fun x i => F r (i,x)

theorem unvec_choi {R : Type*} [Fintype R] (F : CMatrix R (I×O)) :
 sourceChoi (unvec F) = Fᴴ * F := by
 ext ⟨i,x⟩ ⟨j,y⟩
 simp [sourceChoi_entry, unvec, Matrix.mul_apply, Matrix.conjTranspose_apply]

variable (J : A → CMatrix (I×O) (I×O)) (hJ : ∀ a, (J a).PosSemidef)

/-- Canonical total-channel environment has the fixed carrier I×O. -/
def totalKraus (r : I×O) : CMatrix O I := unvec (totalRoot J) r

def environmentRoot (fallback a : A) : CMatrix (I×O) (I×O) :=
 CFC.sqrt (effect J hJ fallback a)

def conditionalKraus (fallback a : A) (t : I×O) : CMatrix O I :=
 unvec (environmentRoot J hJ fallback a * totalRoot J) t

include hJ in
theorem totalKraus_choi : sourceChoi (totalKraus J) = ∑ a, J a := by
 change sourceChoi (unvec (totalRoot J)) = _
 rw [unvec_choi, totalRoot_gram J hJ]
 rfl

theorem environmentRoot_complete (fallback : A) :
 (∑ a, (environmentRoot J hJ fallback a)ᴴ * environmentRoot J hJ fallback a) = 1 := by
 have he : ∀ a, (environmentRoot J hJ fallback a)ᴴ * environmentRoot J hJ fallback a =
    effect J hJ fallback a := fun a => root_gram _ (effect_positive J hJ fallback a)
 simp only [he]
 exact effect_complete J hJ fallback

theorem conditionalKraus_choi (fallback a : A) :
 sourceChoi (conditionalKraus J hJ fallback a) = J a := by
 change sourceChoi (unvec (environmentRoot J hJ fallback a * totalRoot J)) = _
 rw [unvec_choi]
 calc
  _ = (totalRoot J)ᴴ *
      ((environmentRoot J hJ fallback a)ᴴ * environmentRoot J hJ fallback a) * totalRoot J := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  _ = (totalRoot J)ᴴ * effect J hJ fallback a * totalRoot J := by
    rw [environmentRoot, root_gram _ (effect_positive J hJ fallback a)]
  _ = J a := effect_return J hJ fallback a

/-- This compares every entry of the selected CP output for arbitrary complex input. -/
theorem conditional_output_return (fallback a : A) (X : CMatrix I I) :
 krausMap (conditionalKraus J hJ fallback a) X = LocalOperation.action (J a) X := by
 rw [← LocalOperation.action_return, conditionalKraus_choi]

/-- Actual total-channel Stinespring matrix, with environment I×O. -/
def dilation : CMatrix (O×(I×O)) I := fun p i => totalKraus J p.2 p.1 i

/-- Apply the environment instrument while leaving the output subsystem intact. -/
def environmentOperator (fallback a : A) : CMatrix (O×(I×O)) (O×(I×O)) :=
 (1:CMatrix O O) ⊗ₖ environmentRoot J hJ fallback a

theorem dilation_selected_entry (fallback a : A) (x : O) (t : I×O) (i : I) :
 (environmentOperator J hJ fallback a * dilation J) (x,t) i =
 conditionalKraus J hJ fallback a t x i := by
 simp [environmentOperator, dilation, conditionalKraus, totalKraus, unvec,
   Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
   Matrix.one_apply, ite_mul]

/-- Erasing the post-instrument environment retains the complete output matrix. -/
def eraseEnvironment (Y : CMatrix (O×(I×O)) (O×(I×O))) : CMatrix O O :=
 fun x y => ∑ t, Y (x,t) (y,t)

theorem dilation_conditional_return (fallback a : A) (X : CMatrix I I) :
 eraseEnvironment ( (environmentOperator J hJ fallback a * dilation J) * X *
   (environmentOperator J hJ fallback a * dilation J)ᴴ ) =
 LocalOperation.action (J a) X := by
 rw [← conditional_output_return J hJ fallback a X]
 have hd : environmentOperator J hJ fallback a * dilation J =
    (fun p i => conditionalKraus J hJ fallback a p.2 p.1 i) := by
   funext p i
   exact dilation_selected_entry J hJ fallback a p.1 p.2 i
 rw [hd]
 ext x y
 simp only [eraseEnvironment, krausMap, Matrix.sum_apply, Matrix.mul_apply,
   Matrix.conjTranspose_apply, dilation_selected_entry]

theorem dilation_gram :
 (dilation J)ᴴ * dilation J = ∑ r, (totalKraus J r)ᴴ * totalKraus J r := by
 ext i j
 simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dilation,
    Fintype.sum_prod_type, Matrix.sum_apply]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro r _
 rw [Finset.sum_comm]

include hJ in
theorem totalKraus_complete
 (htp : ∀ i j, (∑ x, (∑ a, J a) (i,x) (j,x)) = if i=j then 1 else 0) :
 (∑ r, (totalKraus J r)ᴴ * totalKraus J r) = 1 := by
 apply ChoiRealization.complete_of_tp
 simpa only [totalKraus_choi J hJ] using htp

include hJ in
theorem dilation_isometry
 (htp : ∀ i j, (∑ x, (∑ a, J a) (i,x) (j,x)) = if i=j then 1 else 0) :
 IsEncoding (dilation J) := by
 rw [IsEncoding, dilation_gram]
 exact totalKraus_complete J hJ htp

theorem environmentOperator_effect (fallback a : A) :
 (environmentOperator J hJ fallback a)ᴴ * environmentOperator J hJ fallback a =
 (1:CMatrix O O) ⊗ₖ effect J hJ fallback a := by
 simp only [environmentOperator, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
   ← Matrix.mul_kronecker_mul, Matrix.one_mul]
 rw [environmentRoot, root_gram _ (effect_positive J hJ fallback a)]

theorem environmentOperator_complete (fallback : A) :
 (∑ a, (environmentOperator J hJ fallback a)ᴴ * environmentOperator J hJ fallback a) = 1 := by
 simp only [environmentOperator_effect]
 have he := effect_complete J hJ fallback
 calc
  _ = (1:CMatrix O O) ⊗ₖ (∑ a, effect J hJ fallback a) := by
   ext ⟨x,r⟩ ⟨y,t⟩
   simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  _ = 1 := by rw [he, Matrix.one_kronecker_one]

theorem zero_original_report_return (fallback a : A) (hz : J a = 0) (X : CMatrix I I) :
 eraseEnvironment ( (environmentOperator J hJ fallback a * dilation J) * X *
   (environmentOperator J hJ fallback a * dilation J)ᴴ ) = 0 := by
 rw [dilation_conditional_return, hz]
 ext x y
 simp [LocalOperation.action]

theorem qubit_environment_card : Fintype.card (Qubit×Qubit) = 4 := by decide

theorem original_history_output_return (h : A → LocalOperation.History I O)
 (fallback a : A) (X : CMatrix I I) :
 eraseEnvironment
   ((environmentOperator (fun b => (h b).signature.val) (fun b => (h b).signature.property)
       fallback a * dilation (fun b => (h b).signature.val)) * X *
    (environmentOperator (fun b => (h b).signature.val) (fun b => (h b).signature.property)
       fallback a * dilation (fun b => (h b).signature.val))ᴴ) =
 (h a).output X := by
 rw [dilation_conditional_return, LocalOperation.output_return]

end SixBirdsQGGR.InstrumentEnvironment
