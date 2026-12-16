import SixBirdsQGGR.Tensors.CutReduction
import SixBirdsQGGR.Entropy.TensorLog
import SixBirdsQGGR.Entropy.Renyi

/-! Pointwise in every declared region: actual cut factorization and both
wedge isometries return complete product spectra, all positive-order Renyi
entropies and the supported modular observable to the actual reduced state. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsQGGR.FiniteTensor
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {δ : E → Type*} [∀ e, Fintype (δ e)] [∀ e, DecidableEq (δ e)]

theorem renyiEntropy_density (n : ℝ) (hn : 0 < n) (ρ : ∀ e, Density (δ e))
    (hρ : ∀ e, (ρ e).matrix.PosDef) :
    renyiEntropy n (density ρ).matrix=∑ e, renyiEntropy n (ρ e).matrix := by
  by_cases h : n=1
  · subst n
    simp only [renyiEntropy_one]
    exact density_entropy ρ hρ
  · exact renyiEntropy_density_ne_one n h ρ

end SixBirdsQGGR.FiniteTensor

namespace SixBirdsQGGR.IsometricCut
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {δ η : E → Type*} [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
  [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem cut_gram (L : CMatrix α (∀ e, δ e)) (R : CMatrix β (∀ e, η e))
    (hR : IsEncoding R) (bond : ∀ e, CMatrix (δ e) (η e))
    (τ : ∀ e, Density (δ e)) (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) :
    partialTraceRight (pureMatrix (L*FiniteTensor.matrix bond*R.transpose))=
      L*(FiniteTensor.density τ).matrix*Lᴴ := by
  rw [two_wedge_reduction L R hR,← FiniteTensor.matrix_conjTranspose,← FiniteTensor.matrix_mul]
  congr 2
  exact congrArg FiniteTensor.matrix (funext fun e => (hτ e).symm)

/-- Construct a lawful actual boundary density from normalized bond Gram
matrices and both genuine wedges; no density/factorization assumption needed. -/
def boundaryDensity (L : CMatrix α (∀ e, δ e)) (hL : IsEncoding L)
    (R : CMatrix β (∀ e, η e)) (hR : IsEncoding R)
    (bond : ∀ e, CMatrix (δ e) (η e)) (τ : ∀ e, Density (δ e))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) : Density (α × β) where
  matrix := pureMatrix (L*FiniteTensor.matrix bond*R.transpose)
  positive := Matrix.posSemidef_vecMulVec_self_star _
  trace_one := by
    rw [← trace_partialTraceRight,cut_gram L R hR bond τ hτ,encoding_trace L hL]
    exact (FiniteTensor.density τ).trace_one

theorem reduced_matrix (L : CMatrix α (∀ e, δ e)) (hL : IsEncoding L)
    (R : CMatrix β (∀ e, η e)) (hR : IsEncoding R)
    (bond : ∀ e, CMatrix (δ e) (η e)) (τ : ∀ e, Density (δ e))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) (ρ : Density (α × β))
    (hfactor : ρ.matrix=pureMatrix (L*FiniteTensor.matrix bond*R.transpose)) :
    ρ.marginalRight.matrix=((FiniteTensor.density τ).encode L hL).matrix := by
  change partialTraceRight ρ.matrix=_
  rw [hfactor,cut_gram L R hR bond τ hτ]
  rfl

/-- All products with multiplicity, and precisely the ambient extra zeros. -/
theorem reduced_charpoly (L : CMatrix α (∀ e, δ e)) (hL : IsEncoding L)
    (R : CMatrix β (∀ e, η e)) (hR : IsEncoding R)
    (bond : ∀ e, CMatrix (δ e) (η e)) (τ : ∀ e, Density (δ e))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) (ρ : Density (α × β))
    (hfactor : ρ.matrix=pureMatrix (L*FiniteTensor.matrix bond*R.transpose)) :
    ρ.marginalRight.matrix.charpoly=
      Polynomial.X^(Fintype.card α-Fintype.card (∀ e, δ e))*
        ∏ p : ∀ e, δ e, (Polynomial.X-Polynomial.C
          ((∏ e, (τ e).positive.isHermitian.eigenvalues (p e) : ℝ) : ℂ)) := by
  rw [reduced_matrix L hL R hR bond τ hτ ρ hfactor]
  change (L*FiniteTensor.matrix (fun e => (τ e).matrix)*Lᴴ).charpoly=_
  rw [charpoly_encoding L hL,FiniteTensor.charpoly _ (fun e => (τ e).positive.isHermitian)]

theorem reduced_renyi (L : CMatrix α (∀ e, δ e)) (hL : IsEncoding L)
    (R : CMatrix β (∀ e, η e)) (hR : IsEncoding R)
    (bond : ∀ e, CMatrix (δ e) (η e)) (τ : ∀ e, Density (δ e))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) (hpos : ∀ e, (τ e).matrix.PosDef)
    (ρ : Density (α × β))
    (hfactor : ρ.matrix=pureMatrix (L*FiniteTensor.matrix bond*R.transpose))
    (n : ℝ) (hn : 0 < n) :
    renyiEntropy n ρ.marginalRight.matrix=∑ e, renyiEntropy n (τ e).matrix := by
  rw [reduced_matrix L hL R hR bond τ hτ ρ hfactor]
  change renyiEntropy n (L*(FiniteTensor.density τ).matrix*Lᴴ)=_
  rw [renyiEntropy_isometry n hn L hL _ (FiniteTensor.density τ).positive.isHermitian]
  exact FiniteTensor.renyiEntropy_density n hn τ hpos

/-- The actual supported logarithm, extended by zero outside the fixed wedge
support. Factor inputs are positive on their declared support carriers. -/
theorem reduced_supportedLog (L : CMatrix α (∀ e, δ e)) (hL : IsEncoding L)
    (R : CMatrix β (∀ e, η e)) (hR : IsEncoding R)
    (bond : ∀ e, CMatrix (δ e) (η e)) (τ : ∀ e, Density (δ e))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) (hpos : ∀ e, (τ e).matrix.PosDef)
    (ρ : Density (α × β))
    (hfactor : ρ.matrix=pureMatrix (L*FiniteTensor.matrix bond*R.transpose)) :
    supportedLog ρ.marginalRight.matrix=
      L*(∑ e, FiniteTensor.place e (supportedLog (τ e).matrix))*Lᴴ := by
  rw [reduced_matrix L hL R hR bond τ hτ ρ hfactor]
  change supportedLog (L*(FiniteTensor.density τ).matrix*Lᴴ)=_
  rw [supportedLog_isometry L hL _ (FiniteTensor.density τ).positive.isHermitian]
  exact congrArg (fun A => L*A*Lᴴ) (FiniteTensor.supportedLog_matrix _ hpos)

/-- Minus the supported logarithm has the actual placed bond modular sum. -/
theorem reduced_modular (L : CMatrix α (∀ e, δ e)) (hL : IsEncoding L)
    (R : CMatrix β (∀ e, η e)) (hR : IsEncoding R)
    (bond : ∀ e, CMatrix (δ e) (η e)) (τ : ∀ e, Density (δ e))
    (hτ : ∀ e, (τ e).matrix=bond e*(bond e)ᴴ) (hpos : ∀ e, (τ e).matrix.PosDef)
    (ρ : Density (α × β))
    (hfactor : ρ.matrix=pureMatrix (L*FiniteTensor.matrix bond*R.transpose)) :
    -supportedLog ρ.marginalRight.matrix=
      L*(∑ e, FiniteTensor.place e (-supportedLog (τ e).matrix))*Lᴴ := by
  rw [reduced_supportedLog L hL R hR bond τ hτ hpos ρ hfactor]
  simp only [FiniteTensor.place_neg,Finset.sum_neg_distrib,Matrix.mul_neg,Matrix.neg_mul]

end SixBirdsQGGR.IsometricCut
