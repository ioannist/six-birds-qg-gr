import SixBirdsQGGR.Codes.RecoverySwap
import SixBirdsQGGR.Foundation.LocalContraction

/-! Both actual partial contractions of an arbitrary recovered encoder, with
range reconstruction through the derived physical embeddings. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.AbstractRecovery
variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]
  [DecidableEq S] [DecidableEq P] [DecidableEq Q]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)] [∀ a, Nonempty (A a)]

def leftContract (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    CMatrix (RecoveryLeft W × Q) (OAQEC.Logical A B) :=
  ((recoveryEmbedding W)ᴴ ⊗ₖ (1 : CMatrix Q Q))*W

theorem recovery_contract_model (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W) :
    (recoveryEmbedding W)ᴴ*referenceMap W=recoveryModel W := by
  rw [recoveryEmbedding_reconstruct W h,← Matrix.mul_assoc,
    recoveryEmbedding_isometry W h,Matrix.one_mul]

theorem leftContract_model (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W)
    (z : RecoveryLeft W) (q : Q) (a : S) (i : A a) (j : B a) :
    leftContract W (z,q) ⟨a,(i,j)⟩=recoveryModel W z ⟨a,(i,(j,q))⟩ := by
  have he := congrArg (fun M : CMatrix (RecoveryLeft W) (Reference A B Q) => M z ⟨a,(i,(j,q))⟩)
    (recovery_contract_model W h)
  rw [leftContract,left_local_entry]
  simpa only [Matrix.mul_apply,referenceMap] using he

theorem leftContract_same (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W)
    (a : S) (i k : A a) (e : RecoverySupport W a) (j : B a) (q : Q) :
    leftContract W (⟨a,(i,e)⟩,q) ⟨a,(k,j)⟩=
      if i=k then recoveryFactor W a e (j,q) else 0 := by
  rw [leftContract_model W h]
  simp only [recoveryModel,Matrix.blockDiagonal'_apply_eq,Matrix.kroneckerMap_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul]

theorem leftContract_cross (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W)
    (a b : S) (hab : a≠b) (i : A a) (e : RecoverySupport W a) (k : A b) (j : B b) (q : Q) :
    leftContract W (⟨a,(i,e)⟩,q) ⟨b,(k,j)⟩=0 := by
  rw [leftContract_model W h,recoveryModel,Matrix.blockDiagonal'_apply_ne _ _ _ hab]

theorem leftContract_reconstruct (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W) :
    (recoveryEmbedding W ⊗ₖ (1 : CMatrix Q Q))*leftContract W=W := by
  ext ⟨p,q⟩ ⟨a,i,j⟩
  rw [left_local_entry]
  simp_rw [leftContract_model W h]
  exact (congrArg (fun M : CMatrix P (Reference A B Q) => M p ⟨a,(i,(j,q))⟩)
    (recoveryEmbedding_reconstruct W h)).symm

theorem left_range (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W) :
    ((recoveryEmbedding W*(recoveryEmbedding W)ᴴ) ⊗ₖ (1 : CMatrix Q Q))*W=W := by
  have he := leftContract_reconstruct W h
  unfold leftContract at he
  simpa only [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul] using he

variable [∀ a, Nonempty (B a)]

def rightContract (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    CMatrix (P × RecoveryRight W) (OAQEC.Logical A B) :=
  ((1 : CMatrix P P) ⊗ₖ (rightRecoveryEmbedding W)ᴴ)*W

theorem rightContract_model (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W)
    (z : RecoveryRight W) (p : P) (a : S) (i : A a) (j : B a) :
    rightContract W (p,z) ⟨a,(i,j)⟩=recoveryModel (swapped W) z ⟨a,(j,(i,p))⟩ := by
  have he := leftContract_model (swapped W) (swapped_leftAlgebra W h) z p a j i
  simpa only [leftContract,rightContract,right_local_entry,left_local_entry,
    rightRecoveryEmbedding,Matrix.conjTranspose_apply,swapped,Matrix.submatrix_apply,
    logicalSwap,Equiv.sigmaCongrRight_apply,Equiv.prodComm_apply] using he

theorem rightContract_same (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W)
    (a : S) (j l : B a) (f : RightRecoverySupport W a) (i : A a) (p : P) :
    rightContract W (p,⟨a,(j,f)⟩) ⟨a,(i,l)⟩=
      if j=l then rightRecoveryFactor W a f (i,p) else 0 := by
  rw [rightContract_model W h]
  simp only [recoveryModel,Matrix.blockDiagonal'_apply_eq,Matrix.kroneckerMap_apply,
    Matrix.one_apply,ite_mul,one_mul,zero_mul,rightRecoveryFactor]

theorem rightContract_cross (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W)
    (a b : S) (hab : a≠b) (j : B a) (f : RightRecoverySupport W a) (i : A b) (l : B b) (p : P) :
    rightContract W (p,⟨a,(j,f)⟩) ⟨b,(i,l)⟩=0 := by
  rw [rightContract_model W h,recoveryModel,Matrix.blockDiagonal'_apply_ne _ _ _ hab]

theorem rightContract_reconstruct (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W) :
    ((1 : CMatrix P P) ⊗ₖ rightRecoveryEmbedding W)*rightContract W=W := by
  ext ⟨p,q⟩ ⟨a,i,j⟩
  rw [right_local_entry]
  simp_rw [rightContract_model W h]
  exact (congrArg (fun M : CMatrix Q (Reference B A P) => M q ⟨a,(j,(i,p))⟩)
    (recoveryEmbedding_reconstruct (swapped W) (swapped_leftAlgebra W h))).symm

theorem right_range (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W) :
    ((1 : CMatrix P P) ⊗ₖ (rightRecoveryEmbedding W*(rightRecoveryEmbedding W)ᴴ))*W=W := by
  have he := rightContract_reconstruct W h
  unfold rightContract at he
  simpa only [← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul] using he

/-- The compressed code is defined from the original W and both embeddings
constructed from its actual Grams. No edge ket is supplied. -/
def jointCompression (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    CMatrix (RecoveryLeft W × RecoveryRight W) (OAQEC.Logical A B) :=
  ((recoveryEmbedding W)ᴴ ⊗ₖ (rightRecoveryEmbedding W)ᴴ)*W

theorem joint_reconstruct (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (hL : LeftAlgebra W) (hR : RightAlgebra W) :
    W=(recoveryEmbedding W ⊗ₖ rightRecoveryEmbedding W)*jointCompression W :=
  product_reconstruction _ _ W (left_range W hL) (right_range W hR)

theorem joint_isometry (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W)
    (hL : LeftAlgebra W) (hR : RightAlgebra W) : IsEncoding (jointCompression W) :=
  product_compression_isometry _ _ (recoveryEmbedding_isometry W hL)
    (rightRecoveryEmbedding_isometry W hR) W hW (joint_reconstruct W hL hR)

end SixBirdsQGGR.AbstractRecovery
