import SixBirdsQGGR.Tensors.IsometrySpectrum
import SixBirdsQGGR.Entropy.SupportedTensorLog

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.IsometricCut

/-- Compose actual rectangular support and wedge isometries. -/
theorem isometry_mul {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] (L : CMatrix α κ) (J : CMatrix κ ι)
    (hL : IsEncoding L) (hJ : IsEncoding J) : IsEncoding (L*J) := by
  change (L*J)ᴴ*(L*J)=1
  rw [Matrix.conjTranspose_mul]
  calc
    Jᴴ*Lᴴ*(L*J)=Jᴴ*(Lᴴ*L)*J := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hL,Matrix.mul_one,hJ]

variable {E : Type*} [Fintype E] [DecidableEq E]
variable {δ η μ ν : E → Type*} [∀ e, Fintype (δ e)] [∀ e, Fintype (η e)]
  [∀ e, Fintype (μ e)] [∀ e, Fintype (ν e)]
  [∀ e, DecidableEq (δ e)] [∀ e, DecidableEq (η e)]
  [∀ e, DecidableEq (μ e)] [∀ e, DecidableEq (ν e)]
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The original full bond ket is factored through its explicitly supplied
fixed support embeddings on both legs. This is an equality of actual kets. -/
theorem support_ket (L : CMatrix α (∀ e, μ e)) (R : CMatrix β (∀ e, ν e))
    (J : ∀ e, CMatrix (μ e) (δ e)) (K : ∀ e, CMatrix (ν e) (η e))
    (small : ∀ e, CMatrix (δ e) (η e)) (bond : ∀ e, CMatrix (μ e) (ν e))
    (hbond : ∀ e, bond e=J e*small e*(K e).transpose) :
    L*FiniteTensor.matrix bond*R.transpose=
      (L*FiniteTensor.matrix J)*FiniteTensor.matrix small*(R*FiniteTensor.matrix K).transpose := by
  have hb : bond=fun e => J e*small e*(K e).transpose := funext hbond
  rw [hb,FiniteTensor.matrix_mul,FiniteTensor.matrix_mul,FiniteTensor.matrix_transpose,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Return from the original full cut state, including bond kernels, to the
positive source support density through the composed genuine wedge. -/
theorem support_reduced_matrix (L : CMatrix α (∀ e, μ e)) (hL : IsEncoding L)
    (R : CMatrix β (∀ e, ν e)) (hR : IsEncoding R)
    (J : ∀ e, CMatrix (μ e) (δ e)) (hJ : ∀ e, IsEncoding (J e))
    (K : ∀ e, CMatrix (ν e) (η e)) (hK : ∀ e, IsEncoding (K e))
    (small : ∀ e, CMatrix (δ e) (η e)) (bond : ∀ e, CMatrix (μ e) (ν e))
    (hbond : ∀ e, bond e=J e*small e*(K e).transpose)
    (τ : ∀ e, Density (δ e)) (hτ : ∀ e, (τ e).matrix=small e*(small e)ᴴ)
    (ρ : Density (α × β))
    (hfactor : ρ.matrix=pureMatrix (L*FiniteTensor.matrix bond*R.transpose)) :
    ρ.marginalRight.matrix=((FiniteTensor.density τ).encode
      (L*FiniteTensor.matrix J) (isometry_mul L _ hL (FiniteTensor.matrix_isometry J hJ))).matrix := by
  have hf : ρ.matrix=pureMatrix ((L*FiniteTensor.matrix J)*FiniteTensor.matrix small*
      (R*FiniteTensor.matrix K).transpose) := by
    rw [hfactor,support_ket L R J K small bond hbond]
  exact reduced_matrix _ (isometry_mul L _ hL (FiniteTensor.matrix_isometry J hJ))
    _ (isometry_mul R _ hR (FiniteTensor.matrix_isometry K hK)) small τ hτ ρ hf

/-- Actual original bond reduced matrix after transport on both support legs. -/
theorem bond_support_gram {ι κ μ ν : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [Fintype ν] [DecidableEq ι] [DecidableEq κ]
    (J : CMatrix μ ι) (K : CMatrix ν κ) (hK : IsEncoding K)
    (small : CMatrix ι κ) (bond : CMatrix μ ν)
    (hbond : bond=J*small*K.transpose) :
    bond*bondᴴ=J*(small*smallᴴ)*Jᴴ := by
  rw [← partialTrace_pureMatrix,hbond,two_wedge_reduction J K hK]

/-- Every positive order returns to the original full bond Schmidt densities,
including their kernels, not only to an auxiliary support-space entropy. -/
theorem support_reduced_renyi (L : CMatrix α (∀ e, μ e)) (hL : IsEncoding L)
    (R : CMatrix β (∀ e, ν e)) (hR : IsEncoding R)
    (J : ∀ e, CMatrix (μ e) (δ e)) (hJ : ∀ e, IsEncoding (J e))
    (K : ∀ e, CMatrix (ν e) (η e)) (hK : ∀ e, IsEncoding (K e))
    (small : ∀ e, CMatrix (δ e) (η e)) (bond : ∀ e, CMatrix (μ e) (ν e))
    (hbond : ∀ e, bond e=J e*small e*(K e).transpose)
    (τ : ∀ e, Density (δ e)) (hτ : ∀ e, (τ e).matrix=small e*(small e)ᴴ)
    (hpos : ∀ e, (τ e).matrix.PosDef) (ρ : Density (α × β))
    (hfactor : ρ.matrix=pureMatrix (L*FiniteTensor.matrix bond*R.transpose))
    (n : ℝ) (hn : 0 < n) :
    renyiEntropy n ρ.marginalRight.matrix=∑ e, renyiEntropy n (bond e*(bond e)ᴴ) := by
  rw [support_reduced_matrix L hL R hR J hJ K hK small bond hbond τ hτ ρ hfactor]
  change renyiEntropy n ((L*FiniteTensor.matrix J)*(FiniteTensor.density τ).matrix*
    (L*FiniteTensor.matrix J)ᴴ)=_
  rw [renyiEntropy_isometry n hn _ (isometry_mul L _ hL (FiniteTensor.matrix_isometry J hJ))
    _ (FiniteTensor.density τ).positive.isHermitian,FiniteTensor.renyiEntropy_density n hn τ hpos]
  apply Finset.sum_congr rfl
  intro e _
  rw [bond_support_gram (J e) (K e) (hK e) (small e) (bond e) (hbond e),← hτ e,
    renyiEntropy_isometry n hn (J e) (hJ e) _ (τ e).positive.isHermitian]

/-- Full original-space modular return: each other bond carries its support
projector, and the original wedge still acts on the full cut-bond carrier. -/
theorem support_reduced_modular (L : CMatrix α (∀ e, μ e)) (hL : IsEncoding L)
    (R : CMatrix β (∀ e, ν e)) (hR : IsEncoding R)
    (J : ∀ e, CMatrix (μ e) (δ e)) (hJ : ∀ e, IsEncoding (J e))
    (K : ∀ e, CMatrix (ν e) (η e)) (hK : ∀ e, IsEncoding (K e))
    (small : ∀ e, CMatrix (δ e) (η e)) (bond : ∀ e, CMatrix (μ e) (ν e))
    (hbond : ∀ e, bond e=J e*small e*(K e).transpose)
    (τ : ∀ e, Density (δ e)) (hτ : ∀ e, (τ e).matrix=small e*(small e)ᴴ)
    (hpos : ∀ e, (τ e).matrix.PosDef) (ρ : Density (α × β))
    (hfactor : ρ.matrix=pureMatrix (L*FiniteTensor.matrix bond*R.transpose)) :
    -supportedLog ρ.marginalRight.matrix=
      L*(∑ e, FiniteTensor.matrix (Function.update (fun k => J k*(J k)ᴴ) e
        (-supportedLog (bond e*(bond e)ᴴ))))*Lᴴ := by
  have hf : ρ.matrix=pureMatrix ((L*FiniteTensor.matrix J)*FiniteTensor.matrix small*
      (R*FiniteTensor.matrix K).transpose) := by
    rw [hfactor,support_ket L R J K small bond hbond]
  have hd := reduced_modular _ (isometry_mul L _ hL (FiniteTensor.matrix_isometry J hJ))
    _ (isometry_mul R _ hR (FiniteTensor.matrix_isometry K hK)) small τ hτ hpos ρ hf
  calc
    -supportedLog ρ.marginalRight.matrix=
      (L*FiniteTensor.matrix J)*(∑ e, FiniteTensor.place e (-supportedLog (τ e).matrix))*
        (L*FiniteTensor.matrix J)ᴴ := hd
    _ = L*(∑ e, FiniteTensor.matrix J*FiniteTensor.place e (-supportedLog (τ e).matrix)*
        (FiniteTensor.matrix J)ᴴ)*Lᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = _ := by
      apply congrArg (fun D => L*D*Lᴴ)
      apply Finset.sum_congr rfl
      intro e _
      rw [FiniteTensor.encoded_place,bond_support_gram (J e) (K e) (hK e) (small e) (bond e) (hbond e),
        ← hτ e,supportedLog_isometry (J e) (hJ e) _ (τ e).positive.isHermitian]
      simp only [Matrix.mul_neg,Matrix.neg_mul]

end SixBirdsQGGR.IsometricCut
