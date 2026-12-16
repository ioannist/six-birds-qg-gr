import SixBirdsQGGR.OperatorAlgebra.WedgeProjections
import SixBirdsQGGR.Codes.OAQECRecovery

/-! Harlow's strong-recovery premise for an arbitrary physical encoding.
The same physical operator must intertwine both O and its adjoint. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.AbstractRecovery
variable {I P Q : Type*} [Fintype I] [Fintype P] [Fintype Q]
  [DecidableEq I] [DecidableEq P] [DecidableEq Q]

def StrongIntertwines (W : CMatrix P I) (R : CMatrix P P) (O : CMatrix I I) : Prop :=
  R*W=W*O ∧ Rᴴ*W=W*Oᴴ

theorem StrongIntertwines.adjoint_left (W : CMatrix P I) (R : CMatrix P P) (O : CMatrix I I)
    (h : StrongIntertwines W R O) : O*Wᴴ=Wᴴ*R := by
  have he := congrArg Matrix.conjTranspose h.2
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using he.symm

theorem StrongIntertwines.compression_commutes (W : CMatrix P I)
    (R X : CMatrix P P) (O : CMatrix I I) (h : StrongIntertwines W R O)
    (hRX : R*X=X*R) : O*(Wᴴ*X*W)=(Wᴴ*X*W)*O := by
  calc
    _ = (O*Wᴴ)*X*W := by simp only [Matrix.mul_assoc]
    _ = (Wᴴ*R)*X*W := by rw [h.adjoint_left W R O]
    _ = Wᴴ*(R*X)*W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ*(X*R)*W := by rw [hRX]
    _ = Wᴴ*X*(R*W) := by simp only [Matrix.mul_assoc]
    _ = Wᴴ*X*(W*O) := by rw [h.1]
    _ = _ := by simp only [Matrix.mul_assoc]

def Left (W : CMatrix (P × Q) I) (O : CMatrix I I) : Prop :=
  ∃ R : CMatrix P P, StrongIntertwines W (R ⊗ₖ (1 : CMatrix Q Q)) O

def Right (W : CMatrix (P × Q) I) (O : CMatrix I I) : Prop :=
  ∃ R : CMatrix Q Q, StrongIntertwines W ((1 : CMatrix P P) ⊗ₖ R) O

theorem physical_sides_commute (X : CMatrix P P) (Y : CMatrix Q Q) :
    (X ⊗ₖ (1 : CMatrix Q Q))*((1 : CMatrix P P) ⊗ₖ Y)=
      ((1 : CMatrix P P) ⊗ₖ Y)*(X ⊗ₖ (1 : CMatrix Q Q)) := by
  simp only [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

def LeftAlgebra (W : CMatrix (P × Q) (OAQEC.Logical A B)) : Prop :=
  ∀ O : ∀ a, CMatrix (A a) (A a), Left W (NormalForm.leftHom A B O)

def RightAlgebra (W : CMatrix (P × Q) (OAQEC.Logical A B)) : Prop :=
  ∀ O : ∀ a, CMatrix (B a) (B a), Right W (NormalForm.rightHom A B O)

/-- Arbitrary opposite-side operators compress into the original logical
commutant, derived from strong recovery without a physical normal-form premise. -/
theorem right_compression_mem [∀ a, Nonempty (A a)]
    (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : LeftAlgebra W) (Y : CMatrix Q Q) :
    Wᴴ*((1 : CMatrix P P) ⊗ₖ Y)*W ∈ NormalForm.rightAlgebra A B := by
  apply (NormalForm.commutant_leftHom_iff A B _).mp
  intro O
  obtain ⟨R,hR⟩ := h O
  exact hR.compression_commutes W _ _ _ (physical_sides_commute R Y)

theorem left_compression_mem [∀ a, Nonempty (B a)]
    (W : CMatrix (P × Q) (OAQEC.Logical A B)) (h : RightAlgebra W) (X : CMatrix P P) :
    Wᴴ*(X ⊗ₖ (1 : CMatrix Q Q))*W ∈ NormalForm.leftAlgebra A B := by
  apply (NormalForm.commutant_rightHom_iff A B _).mp
  intro O
  obtain ⟨R,hR⟩ := h O
  exact hR.compression_commutes W _ _ _ (physical_sides_commute X R).symm

variable {E F : S → Type*} [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

/-- The existing constructed code inhabits the exact adjoint-compatible premise;
the extraction theorems above do not assume this constructed representation. -/
theorem constructed_left (χ : ∀ a, E a × F a → ℂ) :
    LeftAlgebra (OAQEC.encoding χ (A := A) (B := B)) := by
  intro O
  refine ⟨NormalForm.leftHom A E O,OAQEC.left_strong_recovery χ O,?_⟩
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    NormalForm.leftHom_conjTranspose,NormalForm.leftHom_conjTranspose]
  exact OAQEC.left_strong_recovery χ (fun a => (O a)ᴴ)

theorem constructed_right (χ : ∀ a, E a × F a → ℂ) :
    RightAlgebra (OAQEC.encoding χ (A := A) (B := B)) := by
  intro O
  refine ⟨NormalForm.leftHom B F O,OAQEC.right_strong_recovery χ O,?_⟩
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    NormalForm.leftHom_conjTranspose,NormalForm.rightHom_conjTranspose]
  exact OAQEC.right_strong_recovery χ (fun a => (O a)ᴴ)

end SixBirdsQGGR.AbstractRecovery
