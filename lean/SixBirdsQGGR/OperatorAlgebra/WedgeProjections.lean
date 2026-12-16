import SixBirdsQGGR.OperatorAlgebra.WedgeCommutants

noncomputable section
open scoped BigOperators Kronecker Matrix
namespace SixBirdsQGGR.NormalForm

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

theorem nativeHom_conjTranspose (N : Blocks A B) :
    (nativeHom A B N)ᴴ=nativeHom A B (fun a => (N a)ᴴ) := by
  simp only [nativeHom_apply, Matrix.blockDiagonal'_conjTranspose]

theorem leftHom_conjTranspose (O : ∀ a, CMatrix (A a) (A a)) :
    (leftHom A B O)ᴴ=leftHom A B (fun a => (O a)ᴴ) := by
  simp only [leftHom_apply, Matrix.blockDiagonal'_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem rightHom_conjTranspose (O : ∀ a, CMatrix (B a) (B a)) :
    (rightHom A B O)ᴴ=rightHom A B (fun a => (O a)ᴴ) := by
  simp only [rightHom_apply, Matrix.blockDiagonal'_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

def nativeStarAlgebra : StarSubalgebra ℂ (CMatrix (Carrier A B) (Carrier A B)) where
  toSubalgebra := (nativeHom A B).range
  star_mem' := by
    rintro _ ⟨N,rfl⟩
    exact ⟨fun a => (N a)ᴴ, (nativeHom_conjTranspose A B N).symm⟩

def leftStarAlgebra : StarSubalgebra ℂ (CMatrix (Carrier A B) (Carrier A B)) where
  toSubalgebra := leftAlgebra A B
  star_mem' := by
    rintro _ ⟨O,rfl⟩
    exact ⟨fun a => (O a)ᴴ, (leftHom_conjTranspose A B O).symm⟩

def rightStarAlgebra : StarSubalgebra ℂ (CMatrix (Carrier A B) (Carrier A B)) where
  toSubalgebra := rightAlgebra A B
  star_mem' := by
    rintro _ ⟨O,rfl⟩
    exact ⟨fun a => (O a)ᴴ, (rightHom_conjTranspose A B O).symm⟩

theorem sectorProjector_hermitian (a : α) : (sectorProjector A B a).IsHermitian := by
  rw [Matrix.IsHermitian, sectorProjector, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  split_ifs <;> simp_all

theorem sectorProjector_mul (a b : α) :
    sectorProjector A B a*sectorProjector A B b=
      if a=b then sectorProjector A B a else 0 := by
  ext i j
  rw [sectorProjector, sectorProjector, Matrix.diagonal_mul]
  by_cases hab : a=b
  · subst b
    by_cases hi : i.1=a <;> by_cases hij : i=j <;> simp [sectorProjector,hi,hij]
  · by_cases hi : i.1=a <;> by_cases hj : j.1=b <;> by_cases hij : i=j <;>
      simp_all [sectorProjector]

theorem sectorProjector_sum : ∑ a, sectorProjector A B a=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [sectorProjector, Matrix.sum_apply]
  · simp [sectorProjector, Matrix.sum_apply, h]

/-- Sector projection sandwiches give exactly the original pinching readout. -/
theorem sectorProjector_pinching (M : CMatrix (Carrier A B) (Carrier A B)) :
    ∑ a, sectorProjector A B a*M*sectorProjector A B a=pinching Sigma.fst M := by
  ext i j
  simp only [Matrix.sum_apply, sectorProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change (∑ a, ((if i.1=a then (1 : ℂ) else 0)*M i j)*
    (if j.1=a then 1 else 0))=if i.1=j.1 then M i j else 0
  by_cases h : i.1=j.1
  · simp [h, ite_mul, mul_ite]
  · simp [ite_mul, mul_ite, h, Ne.symm h, eq_comm]

end SixBirdsQGGR.NormalForm
