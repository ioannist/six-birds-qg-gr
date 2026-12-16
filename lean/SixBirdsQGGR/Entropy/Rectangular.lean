import SixBirdsQGGR.Entropy.VonNeumann

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Cardinality comparison comes from the linear isometry, not from an injection
between the infinite underlying sets of complex vectors. -/
theorem encoding_card_le (V : CMatrix κ ι) (hV : IsEncoding V) :
    Fintype.card ι ≤ Fintype.card κ := by
  change V.conjTranspose*V=1 at hV
  have hl : Function.LeftInverse V.conjTranspose.mulVec V.mulVec := by
    intro v
    simp only [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hi : Function.Injective V.mulVecLin := hl.injective
  simpa using LinearMap.finrank_le_finrank_of_injective hi

/-- The complete rectangular spectrum includes precisely the added zero roots. -/
theorem charpoly_encoding (V : CMatrix κ ι) (hV : IsEncoding V) (A : CMatrix ι ι) :
    (V*A*V.conjTranspose).charpoly=
      Polynomial.X^(Fintype.card κ-Fintype.card ι)*A.charpoly := by
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm_of_le V (A*V.conjTranspose)
    (encoding_card_le V hV), Matrix.mul_assoc, hV, Matrix.mul_one]

theorem vonNeumannEntropy_roots (A : CMatrix ι ι) (hA : A.IsHermitian) :
    vonNeumannEntropy A=
      -((A.charpoly.roots.map (fun z : ℂ => z.re*Real.log z.re)).sum) := by
  rw [hA.roots_charpoly_eq_eigenvalues, vonNeumannEntropy_hermitian A hA]
  simp [Multiset.map_map, Function.comp_def]

/-- Rectangular isometric embeddings preserve intrinsic entropy, including all
zero eigenvalues. Hermiticity is sufficient; no normalization is assumed. -/
theorem vonNeumannEntropy_isometry (V : CMatrix κ ι) (hV : IsEncoding V)
    (A : CMatrix ι ι) (hA : A.IsHermitian) :
    vonNeumannEntropy (V*A*V.conjTranspose)=vonNeumannEntropy A := by
  rw [vonNeumannEntropy_roots _ (Matrix.isHermitian_mul_mul_conjTranspose V hA),
    vonNeumannEntropy_roots A hA, charpoly_encoding V hV]
  rw [Polynomial.roots_mul (mul_ne_zero
    (pow_ne_zero _ Polynomial.X_ne_zero) A.charpoly_monic.ne_zero), Polynomial.roots_X_pow]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul]

theorem density_entropy_encode (ρ : Density ι) (V : CMatrix κ ι) (hV : IsEncoding V) :
    vonNeumannEntropy (ρ.encode V hV).matrix=vonNeumannEntropy ρ.matrix :=
  vonNeumannEntropy_isometry V hV ρ.matrix ρ.positive.isHermitian

end SixBirdsQGGR
