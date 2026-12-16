import SixBirdsQGGR.Codes.RecoveredNormalForm
import SixBirdsQGGR.Foundation.RowSynthesis
import SixBirdsQGGR.Entropy.OAQECLocal

/-! The actual recovery factor reverse Gram equals the logical multiplicity
 times the actual recovered edge matrix. All identities retain complex phases. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.AbstractRecovery
variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]
  [DecidableEq S] [DecidableEq P] [DecidableEq Q]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

/-- One partial contraction can be reconstructed from the joint compression,
using the actual original W return and the derived left isometry. -/
theorem leftContract_from_joint (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    leftContract W=((1 : CMatrix (RecoveryLeft W) (RecoveryLeft W)) ⊗ₖ rightRecoveryEmbedding W)*
      jointCompression W := by
  have he := congrArg (fun Z : CMatrix (P × Q) (OAQEC.Logical A B) =>
    ((recoveryEmbedding W)ᴴ ⊗ₖ (1 : CMatrix Q Q))*Z) (joint_reconstruct W hL hR)
  dsimp only at he
  rw [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,recoveryEmbedding_isometry W hL,Matrix.one_mul] at he
  exact he

theorem recoveryFactor_shared (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W)
    (a : S) (e : RecoverySupport W a) (j : B a) (q : Q) :
    recoveryFactor W a e (j,q)=
      ∑ f, rightRecoveryEmbedding W q ⟨a,(j,f)⟩*recoveredEdge W a (e,f) := by
  let i : A a := Classical.choice (inferInstance : Nonempty (A a))
  have he := congrArg (fun M : CMatrix (RecoveryLeft W × Q) (OAQEC.Logical A B) =>
    M (⟨a,(i,e)⟩,q) ⟨a,(i,j)⟩) (leftContract_from_joint W hL hR)
  dsimp only at he
  rw [leftContract_same W hL,right_local_entry,joint_eq_encoding W hL hR] at he
  simp only [if_pos rfl] at he
  rw [Fintype.sum_sigma] at he
  have hr : (∑ b, ∑ z : B b × RightRecoverySupport W b,
      rightRecoveryEmbedding W q ⟨b,z⟩*
        OAQEC.encoding (recoveredEdge W) (⟨a,(i,e)⟩,⟨b,z⟩) ⟨a,(i,j)⟩)=
      ∑ z : B a × RightRecoverySupport W a, rightRecoveryEmbedding W q ⟨a,z⟩*
        OAQEC.encoding (recoveredEdge W) (⟨a,(i,e)⟩,⟨a,z⟩) ⟨a,(i,j)⟩ := by
    apply Fintype.sum_eq_single a
    intro b hb
    apply Finset.sum_eq_zero
    rintro ⟨k,f⟩ _
    rw [OAQEC.encoding_cross _ a b (Ne.symm hb),mul_zero]
  rw [hr,Fintype.sum_prod_type] at he
  simpa [OAQEC.encoding_same,Sigma.mk.inj_iff,Prod.mk.injEq,mul_ite,ite_and,eq_comm] using he

/-- Each fixed logical-B column slice of the full right embedding is isometric. -/
theorem rightEmbedding_slice_isometry (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hR : RightAlgebra W) (a : S) (j : B a) :
    IsEncoding (fun q : Q => fun f : RightRecoverySupport W a =>
      rightRecoveryEmbedding W q ⟨a,(j,f)⟩) := by
  ext f g
  have he := congrArg (fun M : CMatrix (RecoveryRight W) (RecoveryRight W) =>
    M ⟨a,(j,f)⟩ ⟨a,(j,g)⟩) (rightRecoveryEmbedding_isometry W hR)
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using he

theorem recoveryFactor_slice_gram (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W) (a : S) (j : B a)
    (e k : RecoverySupport W a) :
    (∑ q, recoveryFactor W a e (j,q)*star (recoveryFactor W a k (j,q)))=
      OAQEC.edgeMatrix (recoveredEdge W) a e k := by
  let χ : CMatrix (RecoverySupport W a) (RightRecoverySupport W a) := fun e f => recoveredEdge W a (e,f)
  let V : CMatrix Q (RightRecoverySupport W a) := fun q f => rightRecoveryEmbedding W q ⟨a,(j,f)⟩
  have hf : (fun e : RecoverySupport W a => fun q : Q => recoveryFactor W a e (j,q))=χ*Vᵀ := by
    ext e q
    rw [recoveryFactor_shared W hL hR]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,χ,V,mul_comm]
  have he := congrArg (fun M : CMatrix (RecoverySupport W a) (RecoverySupport W a) => M e k)
    (row_synthesis_gram χ V (rightEmbedding_slice_isometry W hR a j))
  rw [← hf] at he
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,OAQEC.edgeMatrix,
    partialTraceRight,Matrix.vecMulVec_apply,Pi.star_apply,χ] using he

/-- The logical multiplicity is essential in ordinary-trace normalization. -/
theorem recoveryFactor_reverse_gram (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W) (a : S) :
    recoveryFactor W a*(recoveryFactor W a)ᴴ=
      (Fintype.card (B a) : ℝ) • OAQEC.edgeMatrix (recoveredEdge W) a := by
  ext e k
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type]
  simp_rw [recoveryFactor_slice_gram W hL hR]
  simp [Matrix.smul_apply,Complex.real_smul]

end SixBirdsQGGR.AbstractRecovery
