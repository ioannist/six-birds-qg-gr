import SixBirdsQGGR.Foundation.PurificationBranch
import SixBirdsQGGR.Process.FinalInstruments

/-! Complete any finite sub-TP final branch to an actual two-report instrument.
The complement uses a constructed square Gram factor, valid at singular and
zero defect. Extra hidden operators are zero padding, not coherent sums. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.FinalOperations.BranchCompletion

def squareFactor (E : CMatrix Final Final) (hE : E.PosSemidef) : CMatrix Final Final :=
  PositiveGramFactor.columns E hE * PositiveGramFactor.factor E hE

theorem squareFactor_gram (E : CMatrix Final Final) (hE : E.PosSemidef) :
    (squareFactor E hE)ᴴ*squareFactor E hE=E := by
  have hu := PositiveGramFactor.columns_isometry E hE
  change (PositiveGramFactor.columns E hE)ᴴ*PositiveGramFactor.columns E hE=1 at hu
  simp only [squareFactor,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (PositiveGramFactor.columns E hE)ᴴ,hu,Matrix.one_mul]
  exact PositiveGramFactor.factor_gram E hE

variable {n : ℕ} (K : Fin n → CMatrix Final Final)
  (hK : ((1 : CMatrix Final Final)-∑ g, (K g)ᴴ*K g).PosSemidef)

def complement : CMatrix Final Final := squareFactor _ hK

def padded (o : Fin 2) : Option (Fin n) → CMatrix Final Final
  | none => if o=0 then 0 else complement K hK
  | some g => if o=0 then K g else 0

theorem padded_complete :
    (∑ o : Fin 2, ∑ r : Option (Fin n), (padded K hK o r)ᴴ*padded K hK o r)=1 := by
  have hs := squareFactor_gram _ hK
  change (complement K hK)ᴴ*complement K hK=1-∑ g, (K g)ᴴ*K g at hs
  simp [Fin.sum_univ_two,Fintype.sum_option,padded,hs]

def instrument : Instrument where
  reports := 2
  noise := Fintype.card (Option (Fin n))
  operator o r := padded K hK o ((Fintype.equivFin (Option (Fin n))).symm r)
  complete := by
    have he (o : Fin 2) :
        (∑ r, (padded K hK o ((Fintype.equivFin (Option (Fin n))).symm r))ᴴ*
          padded K hK o ((Fintype.equivFin (Option (Fin n))).symm r))=
        ∑ r, (padded K hK o r)ᴴ*padded K hK o r :=
      Equiv.sum_comp _ (fun r => (padded K hK o r)ᴴ*padded K hK o r)
    simp_rw [he]
    exact padded_complete K hK

theorem selected_return (W : CMatrix Wire Wire) :
    (instrument K hK).branch (0 : Fin 2) W = apply K W := by
  ext i j
  simp only [Instrument.branch,apply,krausMap,Matrix.sum_apply,instrument]
  rw [Equiv.sum_comp (Fintype.equivFin (Option (Fin n))).symm
    (fun r => (padded K hK 0 r * block W (labIndex i) (labIndex j) *
      (padded K hK 0 r)ᴴ) (finalIndex i) (finalIndex j))]
  simp [Fintype.sum_option,padded]

end SixBirdsQGGR.Process.FinalOperations.BranchCompletion
