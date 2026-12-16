import SixBirdsQGGR.Codes.JointRecovery
import SixBirdsQGGR.Codes.EncodingNormalization

/-! Normalized two-sided physical encoder recognition from arbitrary strong
complementary recovery of the supplied logical sector algebra. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.AbstractRecovery
variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]
  [DecidableEq S] [DecidableEq P] [DecidableEq Q]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

theorem recoveredEdge_normalized (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    ∀ a, ∑ x, recoveredEdge W a x*star (recoveredEdge W a x)=1 := by
  apply OAQEC.edge_normalized_of_encoding (A := A) (B := B)
  rw [← joint_eq_encoding W hL hR]
  exact joint_isometry W hW hL hR

theorem recoveredLeftSupport_nonempty (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W) (a : S) : Nonempty (RecoverySupport W a) := by
  by_contra hn
  haveI := not_nonempty_iff.mp hn
  have he := recoveredEdge_normalized W hW hL hR a
  simp at he

theorem recoveredRightSupport_nonempty (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W) (a : S) : Nonempty (RightRecoverySupport W a) := by
  by_contra hn
  haveI := not_nonempty_iff.mp hn
  have he := recoveredEdge_normalized W hW hL hR a
  simp at he

/-- Both original physical embeddings, the normalized shared ket and the
original encoder identity are conclusions of complementary recovery. -/
theorem normalized_recovered_normal_form (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hW : IsEncoding W) (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    IsEncoding (recoveryEmbedding W) ∧ IsEncoding (rightRecoveryEmbedding W) ∧
    (∀ a, ∑ x, recoveredEdge W a x*star (recoveredEdge W a x)=1) ∧
    W=(recoveryEmbedding W ⊗ₖ rightRecoveryEmbedding W)*
      OAQEC.encoding (recoveredEdge W) (A := A) (B := B) :=
  ⟨recoveryEmbedding_isometry W hL,rightRecoveryEmbedding_isometry W hR,
    recoveredEdge_normalized W hW hL hR,recovered_normal_form W hL hR⟩

end SixBirdsQGGR.AbstractRecovery
