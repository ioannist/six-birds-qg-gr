import SixBirdsQGGR.Foundation.Quantum
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Star.Subalgebra

/-! P3044 UNEXECUTED SOURCE. A common ONB is constructed from the actual
joint-eigenspace decomposition, for arbitrary commuting symmetric families.
All self-adjoint members of a commutative represented star algebra are used;
their common matrix basis diagonalizes every algebra member. No common-basis
witness, chosen spectral resolution, finite family or simple spectrum is an
input. Native primitive/readout basis transport is a separate next bridge. -/
noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsQGGR.Mediation.CommonMediatorBasis

universe u v w

/-- The arbitrary-family joint eigenspaces actually construct a subordinate
ONB. Repeated eigenvalues and all eigenspace multiplicities are retained. -/
theorem exists_common_orthonormalBasis
    {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {I : Type w} (T : I → Module.End 𝕜 E)
    (hT : ∀ i, (T i).IsSymmetric) (hcomm : ∀ i j, Commute (T i) (T j))
    {n : ℕ} (hn : Module.finrank 𝕜 E=n) :
    ∃ b : OrthonormalBasis (Fin n) 𝕜 E,
      ∀ i j, ∃ μ : 𝕜, T i (b j)=μ • b j := by
  classical
  let W : (I → 𝕜) → Submodule 𝕜 E :=
    fun χ => ⨅ i, Module.End.eigenspace (T i) (χ i)
  have ho : OrthogonalFamily 𝕜 (fun χ => W χ) (fun χ => (W χ).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  have htop : (⨆ χ, W χ)=⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT (fun i j _ => hcomm i j)
  have hi : DirectSum.IsInternal W := ho.isInternal_iff.mpr (by
    rw [htop]
    exact Submodule.top_orthogonal_eq_bot)
  let β := fun χ : I → 𝕜 => (stdOrthonormalBasis 𝕜 (W χ)).toBasis
  let B := hi.collectedBasis β
  letI : Fintype (Σ χ : I → 𝕜, Fin (Module.finrank 𝕜 (W χ))) :=
    FiniteDimensional.fintypeBasisIndex B
  have hB : Orthonormal 𝕜 B :=
    DirectSum.IsInternal.collectedBasis_orthonormal ho hi
      (fun χ => by simpa only [OrthonormalBasis.coe_toBasis] using
        (stdOrthonormalBasis 𝕜 (W χ)).orthonormal)
  let b := B.toOrthonormalBasis hB
  let e : (Σ χ : I → 𝕜, Fin (Module.finrank 𝕜 (W χ))) ≃ Fin n :=
    Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis B).symm.trans hn)
  refine ⟨b.reindex e,?_⟩
  intro i j
  rw [OrthonormalBasis.reindex_apply]
  have heq : b (e.symm j)=B (e.symm j) :=
    congrFun (Module.Basis.coe_toOrthonormalBasis B hB) (e.symm j)
  rw [heq]
  have hb : B (e.symm j) ∈ W (e.symm j).1 := hi.collectedBasis_mem β (e.symm j)
  have he : B (e.symm j) ∈ Module.End.eigenspace (T i) ((e.symm j).1 i) :=
    (Submodule.mem_iInf (fun k => Module.End.eigenspace (T k) ((e.symm j).1 k))).mp hb i
  exact ⟨(e.symm j).1 i,Module.End.mem_eigenspace_iff.mp he⟩

section Matrices
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- The actual matrix-to-Euclidean operator algebra equivalence, with the
standard orthonormal coordinate basis and the usual column orientation. -/
def matrixOperator : CMatrix M M ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ M) :=
  Matrix.toLinAlgEquiv (EuclideanSpace.basisFun M ℂ).toBasis

theorem matrixOperator_eq (T : CMatrix M M) :
    matrixOperator T=Matrix.toEuclideanLin T := rfl

theorem matrixOperator_symmetric (T : CMatrix M M) (hT : T.IsHermitian) :
    (matrixOperator T).IsSymmetric := by
  rw [matrixOperator_eq]
  exact Matrix.isHermitian_iff_isSymmetric.mp hT

theorem matrixOperator_commute (T S : CMatrix M M) (h : T*S=S*T) :
    Commute (matrixOperator T) (matrixOperator S) := by
  change matrixOperator T * matrixOperator S=matrixOperator S * matrixOperator T
  rw [← map_mul,← map_mul,h]

/-- All columns of one ONB diagonalize an arbitrarily indexed commuting
Hermitian matrix family, on the original M rather than a new register. -/
theorem exists_common_matrix_basis {I : Type v} (H : I → CMatrix M M)
    (hH : ∀ i, (H i).IsHermitian) (hcomm : ∀ i j, H i * H j=H j * H i) :
    ∃ b : OrthonormalBasis M ℂ (EuclideanSpace ℂ M),
      ∀ i j, ∃ μ : ℂ, matrixOperator (H i) (b j)=μ • b j := by
  classical
  obtain ⟨b,hb⟩ := exists_common_orthonormalBasis (fun i => matrixOperator (H i))
    (fun i => matrixOperator_symmetric (H i) (hH i))
    (fun i j => matrixOperator_commute (H i) (H j) (hcomm i j))
    (n := Fintype.card M) finrank_euclideanSpace
  let e : Fin (Fintype.card M) ≃ M := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨b.reindex e,?_⟩
  intro i j
  rw [OrthonormalBasis.reindex_apply]
  exact hb i (e.symm j)

/-- Actual columns of the ONB in the original matrix coordinates. -/
def basisMatrix (b : OrthonormalBasis M ℂ (EuclideanSpace ℂ M)) : CMatrix M M :=
  (EuclideanSpace.basisFun M ℂ).toBasis.toMatrix b.toBasis

theorem basisMatrix_apply (b : OrthonormalBasis M ℂ (EuclideanSpace ℂ M)) (i j : M) :
    basisMatrix b i j=b j i := rfl

theorem basisMatrix_unitary (b : OrthonormalBasis M ℂ (EuclideanSpace ℂ M)) :
    IsEncoding (basisMatrix b) ∧ basisMatrix b * (basisMatrix b)ᴴ=1 :=
  ⟨(EuclideanSpace.basisFun M ℂ).toMatrix_orthonormalBasis_conjTranspose_mul_self b,
    (EuclideanSpace.basisFun M ℂ).toMatrix_orthonormalBasis_self_mul_conjTranspose b⟩

theorem basisMatrix_eigen_diagonal (b : OrthonormalBasis M ℂ (EuclideanSpace ℂ M))
    (T : CMatrix M M) (μ : M → ℂ)
    (hμ : ∀ j, matrixOperator T (b j)=μ j • b j) :
    T * basisMatrix b=basisMatrix b * Matrix.diagonal μ := by
  ext i j
  rw [Matrix.mul_diagonal]
  change (T *ᵥ ⇑(b j)) i=b j i*μ j
  have he := congrArg (fun v : EuclideanSpace ℂ M => v i) (hμ j)
  rw [matrixOperator_eq] at he
  change (T *ᵥ ⇑(b j)) i=μ j*b j i at he
  exact he.trans (mul_comm _ _)

theorem basisMatrix_spectral_return (b : OrthonormalBasis M ℂ (EuclideanSpace ℂ M))
    (T : CMatrix M M) (μ : M → ℂ)
    (hμ : ∀ j, matrixOperator T (b j)=μ j • b j) :
    T=basisMatrix b * Matrix.diagonal μ * (basisMatrix b)ᴴ := by
  have hv := (basisMatrix_unitary b).2
  calc
    T=T*(basisMatrix b*(basisMatrix b)ᴴ) := by rw [hv,Matrix.mul_one]
    _ = (T*basisMatrix b)*(basisMatrix b)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = basisMatrix b * Matrix.diagonal μ * (basisMatrix b)ᴴ :=
      congrArg (fun X => X*(basisMatrix b)ᴴ) (basisMatrix_eigen_diagonal b T μ hμ)

/-- One constructed unitary simultaneously diagonalizes every member of the
arbitrarily indexed actual Hermitian family. No simplicity/nonempty premise. -/
theorem exists_common_unitary {I : Type v} (H : I → CMatrix M M)
    (hH : ∀ i, (H i).IsHermitian) (hcomm : ∀ i j, H i * H j=H j * H i) :
    ∃ V : CMatrix M M, IsEncoding V ∧ V*Vᴴ=1 ∧
      ∀ i, ∃ μ : M → ℂ, H i=V*Matrix.diagonal μ*Vᴴ := by
  classical
  obtain ⟨b,hb⟩ := exists_common_matrix_basis H hH hcomm
  refine ⟨basisMatrix b,(basisMatrix_unitary b).1,(basisMatrix_unitary b).2,?_⟩
  intro i
  choose μ hμ using hb i
  exact ⟨μ,basisMatrix_spectral_return b (H i) μ hμ⟩

/-- ALL self-adjoint members of the actual represented star algebra are used,
including an infinite family of members on the same finite carrier. -/
theorem exists_starAlgebra_common_unitary
    (A : StarSubalgebra ℂ (CMatrix M M)) (hcomm : ∀ a b : A, a*b=b*a) :
    ∃ V : CMatrix M M, IsEncoding V ∧ V*Vᴴ=1 ∧
      ∀ a ∈ A, ∃ μ : M → ℂ, a=V*Matrix.diagonal μ*Vᴴ := by
  classical
  let H : selfAdjoint A → CMatrix M M := fun h => ((h : A) : CMatrix M M)
  have hH : ∀ h, (H h).IsHermitian := by
    intro h
    have he := congrArg (fun a : A => (a : CMatrix M M)) h.property.star_eq
    exact (show IsSelfAdjoint (H h) from he).isHermitian
  have hc : ∀ h k, H h*H k=H k*H h := by
    intro h k
    exact congrArg (fun a : A => (a : CMatrix M M)) (hcomm (h : A) (k : A))
  obtain ⟨V,hV,hVr,hdiag⟩ := exists_common_unitary H hH hc
  refine ⟨V,hV,hVr,?_⟩
  intro a ha
  let x : A := ⟨a,ha⟩
  obtain ⟨realDiag,hRealDiag⟩ := hdiag (realPart x)
  obtain ⟨μ,hμ⟩ := hdiag (imaginaryPart x)
  refine ⟨fun j => realDiag j+Complex.I*μ j,?_⟩
  have hd : Matrix.diagonal realDiag+Complex.I • Matrix.diagonal μ=
      Matrix.diagonal (fun j => realDiag j+Complex.I*μ j) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    · simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hij]
  calc
    a=H (realPart x)+Complex.I • H (imaginaryPart x) :=
      (congrArg (fun y : A => (y : CMatrix M M))
        (realPart_add_I_smul_imaginaryPart x)).symm
    _ = V*Matrix.diagonal realDiag*Vᴴ+Complex.I • (V*Matrix.diagonal μ*Vᴴ) := by rw [hRealDiag,hμ]
    _ = V*(Matrix.diagonal realDiag+Complex.I • Matrix.diagonal μ)*Vᴴ := by
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    _ = V*Matrix.diagonal (fun j => realDiag j+Complex.I*μ j)*Vᴴ :=
      congrArg (fun D => V*D*Vᴴ) hd

/-- The same witness also returns the familiar Vᴴ a V diagonal form. -/
theorem exists_starAlgebra_diagonal_conjugation
    (A : StarSubalgebra ℂ (CMatrix M M)) (hcomm : ∀ a b : A, a*b=b*a) :
    ∃ V : CMatrix M M, IsEncoding V ∧ V*Vᴴ=1 ∧
      ∀ a ∈ A, ∃ μ : M → ℂ, Vᴴ*a*V=Matrix.diagonal μ := by
  obtain ⟨V,hV,hVr,hdiag⟩ := exists_starAlgebra_common_unitary A hcomm
  refine ⟨V,hV,hVr,?_⟩
  intro a ha
  obtain ⟨μ,hμ⟩ := hdiag a ha
  refine ⟨μ,?_⟩
  rw [hμ]
  change Vᴴ*(V*Matrix.diagonal μ*Vᴴ)*V=Matrix.diagonal μ
  calc
    Vᴴ*(V*Matrix.diagonal μ*Vᴴ)*V=(Vᴴ*V)*Matrix.diagonal μ*(Vᴴ*V) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal μ := by rw [show Vᴴ*V=1 from hV,Matrix.one_mul,Matrix.mul_one]

end Matrices
end SixBirdsQGGR.Mediation.CommonMediatorBasis

#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.exists_common_orthonormalBasis
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.matrixOperator_eq
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.matrixOperator_symmetric
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.matrixOperator_commute
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.exists_common_matrix_basis
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.basisMatrix_apply
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.basisMatrix_unitary
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.basisMatrix_eigen_diagonal
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.basisMatrix_spectral_return
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.exists_common_unitary
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.exists_starAlgebra_common_unitary
#print axioms SixBirdsQGGR.Mediation.CommonMediatorBasis.exists_starAlgebra_diagonal_conjugation
end
