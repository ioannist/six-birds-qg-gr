import SixBirdsQGGR.Foundation.Quantum

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.TwoQubit

def first (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩
def second (i : Fin 4) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
def index (i j : Fin 2) : Fin 4 := finProdFinEquiv (i, j)

theorem index_first_second (i : Fin 4) : index (first i) (second i) = i := by
  fin_cases i <;> rfl

/-- Transpose the second mass register, retaining first-register row and column roles. -/
def partialTranspose (A : CMatrix (Fin 4) (Fin 4)) : CMatrix (Fin 4) (Fin 4) :=
  fun i j => A (index (first i) (second j)) (index (first j) (second i))

theorem partialTranspose_hermitian (A : CMatrix (Fin 4) (Fin 4)) (hA : A.IsHermitian) :
    (partialTranspose A).IsHermitian := by
  ext i j
  exact congrArg (fun M : CMatrix (Fin 4) (Fin 4) =>
    M (index (first i) (second j)) (index (first j) (second i))) hA

theorem trace_partialTranspose (A : CMatrix (Fin 4) (Fin 4)) :
    Matrix.trace (partialTranspose A) = Matrix.trace A := by
  apply Finset.sum_congr rfl
  intro i _
  change A (index (first i) (second i)) (index (first i) (second i)) = A i i
  rw [index_first_second]

end SixBirdsQGGR.TwoQubit
