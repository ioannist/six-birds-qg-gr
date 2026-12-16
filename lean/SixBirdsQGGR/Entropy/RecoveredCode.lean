import SixBirdsQGGR.Codes.RecoveredNormalForm
import SixBirdsQGGR.Entropy.OAQECAmbient

/-! Return the recognized physical encoder to the original arbitrary-code
mixed-state reduction and Harlow entropy readout. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator
namespace SixBirdsQGGR.AbstractRecovery
variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]
  [DecidableEq S] [DecidableEq P] [DecidableEq Q]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

theorem recovered_eq_ambient (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    W=OAQEC.ambientEncoding (recoveredEdge W) (recoveryEmbedding W) (rightRecoveryEmbedding W) :=
  recovered_normal_form W hL hR

/-- Every original complex logical matrix is covered, including all coherences. -/
theorem recovered_matrix_reduction (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hW : IsEncoding W) (hL : LeftAlgebra W) (hR : RightAlgebra W)
    (N : CMatrix (OAQEC.Logical A B) (OAQEC.Logical A B)) :
    partialTraceRight (W*N*Wᴴ)=recoveryEmbedding W *
      Matrix.blockDiagonal' (fun a => OAQEC.logicalMarginal N a ⊗ₖ
        (OAQEC.edgeDensity (recoveredEdge W) (recoveredEdge_normalized W hW hL hR) a).matrix)*
      (recoveryEmbedding W)ᴴ := by
  have he := OAQEC.ambient_reduction (recoveredEdge W) (recoveredEdge_normalized W hW hL hR)
    (recoveryEmbedding W) (rightRecoveryEmbedding W) (rightRecoveryEmbedding_isometry W hR) N
  rw [← recovered_eq_ambient W hL hR] at he
  exact he

/-- Actual arbitrary-code density entropy, with area constructed from its
recovery-derived shared edge ket and the original logical algebra entropy. -/
theorem recovered_harlow (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hW : IsEncoding W) (hL : LeftAlgebra W) (hR : RightAlgebra W)
    (ρ : Density (OAQEC.Logical A B)) :
    vonNeumannEntropy (ρ.encode W hW).marginalRight.matrix=
      (Matrix.trace (ρ.matrix*OAQEC.area (recoveredEdge W) (recoveredEdge_normalized W hW hL hR))).re+
        OAQEC.algebraEntropy ρ := by
  have he := OAQEC.ambient_harlow (recoveredEdge W) (recoveredEdge_normalized W hW hL hR)
    (recoveryEmbedding W) (rightRecoveryEmbedding W) (recoveryEmbedding_isometry W hL)
    (rightRecoveryEmbedding_isometry W hR) ρ
  change vonNeumannEntropy (partialTraceRight
    (OAQEC.ambientEncoding (recoveredEdge W) (recoveryEmbedding W) (rightRecoveryEmbedding W)*
      ρ.matrix*(OAQEC.ambientEncoding (recoveredEdge W) (recoveryEmbedding W) (rightRecoveryEmbedding W))ᴴ))=_ at he
  rw [← recovered_eq_ambient W hL hR] at he
  exact he

theorem recovered_area_central (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hW : IsEncoding W) (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    OAQEC.area (recoveredEdge W) (recoveredEdge_normalized W hW hL hR) (A := A) (B := B) ∈
      NormalForm.ambientCenter (NormalForm.leftAlgebra A B) :=
  OAQEC.area_central (recoveredEdge W) (recoveredEdge_normalized W hW hL hR)

end SixBirdsQGGR.AbstractRecovery
