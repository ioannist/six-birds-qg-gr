import SixBirdsQGGR.Process.Choi
import SixBirdsQGGR.Foundation.PositiveGramFactor

/-! Constructive finite rectangular Kraus realization of every complex PSD
source-convention Choi matrix, including singular and zero matrices. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ChoiRealization
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Labels (M : CMatrix (ι×κ) (ι×κ)) (hM : M.PosSemidef) :=
  PositiveGramFactor.Support M hM

def operators (M : CMatrix (ι×κ) (ι×κ)) (hM : M.PosSemidef)
    (r : Labels M hM) : CMatrix κ ι := fun x a => PositiveGramFactor.factor M hM r (a,x)

theorem choi_return (M : CMatrix (ι×κ) (ι×κ)) (hM : M.PosSemidef) :
    sourceChoi (operators M hM) = M := by
  ext ⟨a,x⟩ ⟨b,y⟩
  have h := congrArg (fun X : CMatrix (ι×κ) (ι×κ) => X (a,x) (b,y))
    (PositiveGramFactor.factor_gram M hM)
  simpa [sourceChoi_entry,operators,Matrix.mul_apply,Matrix.conjTranspose_apply] using h

theorem complete_of_tp {S : Type*} [Fintype S] (K : S → CMatrix κ ι)
    (h : ∀ a b, (∑ x, sourceChoi K (a,x) (b,x)) = if a=b then 1 else 0) :
    (∑ r, (K r).conjTranspose*K r) = 1 := by
  ext a b
  rw [← sourceChoi_partialTrace]
  simpa only [Matrix.one_apply] using h a b

theorem operators_complete (M : CMatrix (ι×κ) (ι×κ)) (hM : M.PosSemidef)
    (htp : ∀ a b, (∑ x, M (a,x) (b,x)) = if a=b then 1 else 0) :
    (∑ r, (operators M hM r).conjTranspose*operators M hM r) = 1 := by
  apply complete_of_tp
  simpa only [choi_return] using htp

variable {O : Type*} [Fintype O]
def family (M : O → CMatrix (ι×κ) (ι×κ)) (hM : ∀ o, (M o).PosSemidef)
    (r : (o : O) × Labels (M o) (hM o)) : CMatrix κ ι := operators (M r.1) (hM r.1) r.2

theorem family_choi (M : O → CMatrix (ι×κ) (ι×κ)) (hM : ∀ o, (M o).PosSemidef) :
    sourceChoi (family M hM) = ∑ o, M o := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [sourceChoi_entry,family,Fintype.sum_sigma,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro o _
  have h := congrArg (fun X : CMatrix (ι×κ) (ι×κ) => X (a,x) (b,y)) (choi_return (M o) (hM o))
  simpa only [sourceChoi_entry] using h

theorem family_complete (M : O → CMatrix (ι×κ) (ι×κ)) (hM : ∀ o, (M o).PosSemidef)
    (htp : ∀ a b, (∑ x, (∑ o, M o) (a,x) (b,x)) = if a=b then 1 else 0) :
    (∑ r, (family M hM r).conjTranspose*family M hM r) = 1 := by
  apply complete_of_tp
  simpa only [family_choi] using htp

end SixBirdsQGGR.Process.ChoiRealization
