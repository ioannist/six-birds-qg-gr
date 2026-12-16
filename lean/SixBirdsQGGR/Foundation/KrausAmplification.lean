import SixBirdsQGGR.Foundation.Channel

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR

variable {ι κ γ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
  [DecidableEq ι] [DecidableEq κ]

/-- Apply the system map to each ancillary matrix block, retaining both ancilla indices. -/
def matrixAmplification (Φ : CMatrix ι ι → CMatrix ι ι)
    (M : CMatrix (ι × κ) (ι × κ)) : CMatrix (ι × κ) (ι × κ) :=
  fun i j => Φ (fun p q => M (p,i.2) (q,j.2)) i.1 j.1

theorem matrixAmplification_kraus (K : γ → CMatrix ι ι)
    (M : CMatrix (ι × κ) (ι × κ)) :
    matrixAmplification (krausMap K) M=
      krausMap (fun r => K r ⊗ₖ (1 : CMatrix κ κ)) M := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [matrixAmplification, krausMap, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, Finset.sum_mul]

/-- Complete positivity quantifies over every finite ancillary carrier. -/
theorem matrixAmplification_kraus_positive (K : γ → CMatrix ι ι)
    (M : CMatrix (ι × κ) (ι × κ)) (hM : M.PosSemidef) :
    (matrixAmplification (krausMap K) M).PosSemidef := by
  rw [matrixAmplification_kraus]
  exact krausMap_positive _ M hM

namespace KrausChannel

/-- Convert an arbitrary finite Kraus index type into the channel's Fin indexing. -/
def ofFamily (K : γ → CMatrix ι ι) (hK : ∑ r, (K r)ᴴ*K r=1) : KrausChannel ι where
  count := Fintype.card γ
  operator r := K ((Fintype.equivFin γ).symm r)
  complete := by
    rw [← hK]
    exact (Fintype.equivFin γ).symm.sum_comp (fun r => (K r)ᴴ*K r)

theorem ofFamily_krausMap (K : γ → CMatrix ι ι) (hK : ∑ r, (K r)ᴴ*K r=1)
    (M : CMatrix ι ι) :
    krausMap (ofFamily K hK).operator M=krausMap K M := by
  exact (Fintype.equivFin γ).symm.sum_comp (fun r => K r*M*(K r)ᴴ)

theorem completely_positive (C : KrausChannel ι)
    (M : CMatrix (ι × κ) (ι × κ)) (hM : M.PosSemidef) :
    (matrixAmplification (krausMap C.operator) M).PosSemidef :=
  matrixAmplification_kraus_positive C.operator M hM

end KrausChannel
end SixBirdsQGGR
