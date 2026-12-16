import SixBirdsQGGR.Process.Choi

/-! Rectangular chronological Kraus composition and actual terminal memory
 discard. Input/output types may differ. Hidden labels are summed as CP maps;
 no coherent sum of discarded memory is used. No region/tangent family. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.RectangularKraus

variable {ι κ ν α β : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [Fintype α] [Fintype β]

def compose (K : α → CMatrix κ ι) (L : β → CMatrix ν κ)
    (p : α × β) : CMatrix ν ι := L p.2 * K p.1

theorem compose_map (K : α → CMatrix κ ι) (L : β → CMatrix ν κ)
    (X : CMatrix ι ι) :
    krausMap (compose K L) X = krausMap L (krausMap K X) := by
  simp only [compose,krausMap,Fintype.sum_prod_type,Matrix.conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

theorem compose_complete [DecidableEq κ] [DecidableEq ι]
    (K : α → CMatrix κ ι) (L : β → CMatrix ν κ)
    (hK : ∑ a, (K a).conjTranspose * K a = 1)
    (hL : ∑ b, (L b).conjTranspose * L b = 1) :
    (∑ p, (compose K L p).conjTranspose * compose K L p) = 1 := by
  simp only [compose,Fintype.sum_prod_type,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  calc
    _ = ∑ a, (K a).conjTranspose * (∑ b, (L b).conjTranspose * L b) * K a := by
      simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    _ = 1 := by simp_rw [hL,Matrix.mul_one]; exact hK

/-- Memory-basis bra tensored with qubit identity. -/
def discard {μ : Type*} (m : μ) : CMatrix Process.Qubit (μ × Process.Qubit) := by
  classical
  exact fun x p => if p = (m,x) then 1 else 0

theorem discard_complete {μ : Type*} [Fintype μ] [DecidableEq μ] :
    (∑ m : μ, (discard m).conjTranspose * discard m) = 1 := by
  ext ⟨a,x⟩ ⟨b,y⟩
  fin_cases x <;> fin_cases y <;> by_cases hab : a = b <;>
    simp [discard,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,Prod.ext_iff,ite_and,hab]

theorem discard_map {μ : Type*} [Fintype μ]
    (X : CMatrix (μ × Process.Qubit) (μ × Process.Qubit)) (x y : Process.Qubit) :
    krausMap (discard (μ := μ)) X x y = ∑ m, X (m,x) (m,y) := by
  classical
  fin_cases x <;> fin_cases y <;>
    simp [krausMap,discard,Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Prod.ext_iff,ite_and]

end SixBirdsQGGR.RectangularKraus
