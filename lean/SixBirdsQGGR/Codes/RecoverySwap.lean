import SixBirdsQGGR.Codes.OneSidedRecovery

/-! Actual physical/logical swaps transport right strong recovery to the proved
left extraction. Both intertwining equations use the same original recovery. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.AbstractRecovery
variable {S P Q : Type*} [Fintype S] [Fintype P] [Fintype Q]
  [DecidableEq S] [DecidableEq P] [DecidableEq Q]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

def logicalSwap : OAQEC.Logical B A ≃ OAQEC.Logical A B :=
  Equiv.sigmaCongrRight (fun a => Equiv.prodComm (B a) (A a))

def swapped (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    CMatrix (Q × P) (OAQEC.Logical B A) :=
  W.submatrix (Equiv.prodComm Q P) logicalSwap

theorem swapped_apply (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (p : P) (q : Q) (a : S) (i : A a) (j : B a) :
    swapped W (q,p) ⟨a,(j,i)⟩=W (p,q) ⟨a,(i,j)⟩ := rfl

theorem swapped_isometry (W : CMatrix (P × Q) (OAQEC.Logical A B)) (hW : IsEncoding W) :
    IsEncoding (swapped W) := by
  change (swapped W)ᴴ*swapped W=1
  rw [swapped,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,hW,
    Matrix.submatrix_one_equiv]

theorem swapped_rightHom (O : ∀ a, CMatrix (B a) (B a)) :
    (NormalForm.rightHom A B O).submatrix logicalSwap logicalSwap=NormalForm.leftHom B A O := by
  ext ⟨a,j,i⟩ ⟨b,l,k⟩
  by_cases hab : a=b
  · subst b
    simp [Matrix.submatrix_apply,logicalSwap,NormalForm.rightHom_entry,NormalForm.leftHom_entry]
  · simp [Matrix.submatrix_apply,logicalSwap,NormalForm.rightHom_apply,NormalForm.leftHom_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ hab]

theorem swapped_physical (R : CMatrix Q Q) :
    ((1 : CMatrix P P) ⊗ₖ R).submatrix (Equiv.prodComm Q P) (Equiv.prodComm Q P)=
      R ⊗ₖ (1 : CMatrix P P) := by
  ext ⟨q,p⟩ ⟨r,s⟩
  simp [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,mul_comm]

theorem swapped_leftAlgebra (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (h : RightAlgebra W) : LeftAlgebra (swapped W) := by
  intro O
  obtain ⟨R,hR⟩ := h O
  refine ⟨R,?_,?_⟩
  · have he := congrArg (fun M : CMatrix (P × Q) (OAQEC.Logical A B) =>
        M.submatrix (Equiv.prodComm Q P) logicalSwap) hR.1
    dsimp only at he
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm Q P),
      ← Matrix.submatrix_mul_equiv _ _ _ logicalSwap,swapped_physical,swapped_rightHom] at he
    exact he
  · have he := congrArg (fun M : CMatrix (P × Q) (OAQEC.Logical A B) =>
        M.submatrix (Equiv.prodComm Q P) logicalSwap) hR.2
    dsimp only at he
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm Q P),
      ← Matrix.submatrix_mul_equiv _ _ _ logicalSwap,← Matrix.conjTranspose_submatrix,
      ← Matrix.conjTranspose_submatrix,swapped_physical,swapped_rightHom] at he
    exact he

variable [∀ a, Nonempty (B a)]

abbrev RightRecoverySupport (W : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) :=
  RecoverySupport (swapped W) a

abbrev RecoveryRight (W : CMatrix (P × Q) (OAQEC.Logical A B)) :=
  RecoveryLeft (swapped W)

def rightRecoveryEmbedding (W : CMatrix (P × Q) (OAQEC.Logical A B)) :
    CMatrix Q (RecoveryRight W) := recoveryEmbedding (swapped W)

def rightRecoveryFactor (W : CMatrix (P × Q) (OAQEC.Logical A B)) (a : S) :
    CMatrix (RightRecoverySupport W a) (A a × P) := recoveryFactor (swapped W) a

theorem rightRecoveryEmbedding_isometry (W : CMatrix (P × Q) (OAQEC.Logical A B))
    (h : RightAlgebra W) : IsEncoding (rightRecoveryEmbedding W) :=
  recoveryEmbedding_isometry (swapped W) (swapped_leftAlgebra W h)

theorem rightRecovery_entry (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W)
    (p : P) (q : Q) (a : S) (i : A a) (j : B a) :
    W (p,q) ⟨a,(i,j)⟩=∑ f, rightRecoveryEmbedding W q ⟨a,(j,f)⟩*rightRecoveryFactor W a f (i,p) :=
  recovery_entry (swapped W) (swapped_leftAlgebra W h) q p a j i

theorem right_recovery_capacity (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W) :
    ∑ a, Fintype.card (B a)*Fintype.card (RightRecoverySupport W a) ≤ Fintype.card Q :=
  recovery_capacity (swapped W) (swapped_leftAlgebra W h)

end SixBirdsQGGR.AbstractRecovery
