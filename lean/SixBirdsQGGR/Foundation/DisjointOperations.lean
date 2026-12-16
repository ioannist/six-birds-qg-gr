import SixBirdsQGGR.Process.DependentCutControls

/-! Interchange is derived from actual disjoint tensor factors, for arbitrary
rectangular CP histories and arbitrary complex (possibly entangled) inputs.
No projectivity, effect commutation, TP or separable-input premise is used. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.DisjointOperations
open Process Process.LocalOperation
variable {I J O P : Type} [Fintype I] [Fintype J] [Fintype O] [Fintype P]
  [DecidableEq I] [DecidableEq J] [DecidableEq O] [DecidableEq P]

def left (h:History I O) : History (I×J) (O×J) := AssignedPorts.withMemory h
def right (k:History J P) : History (I×J) (I×P) :=
  ofFamily (fun j => (1:CMatrix I I) ⊗ₖ k.operator j)
def parallel (h:History I O) (k:History J P) : History (I×J) (O×P) :=
  ofFamily (fun p:Fin h.count×Fin k.count => h.operator p.1 ⊗ₖ k.operator p.2)

theorem right_after_left (h:History I O) (k:History J P) (X:CMatrix (I×J) (I×J)) :
    (right (I:=O) k).output ((left (J:=J) h).output X)=(parallel h k).output X := by
  rw [right,ofFamily_output,left,AssignedPorts.withMemory,ofFamily_output,parallel,ofFamily_output]
  simp only [krausMap,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (((1:CMatrix O O) ⊗ₖ k.operator b)*(h.operator a ⊗ₖ (1:CMatrix J J)))*X*
        ((h.operator a ⊗ₖ (1:CMatrix J J)).conjTranspose*
          ((1:CMatrix O O) ⊗ₖ k.operator b).conjTranspose) := by
      simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.mul_assoc]
    _ = _ := by simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem left_after_right (h:History I O) (k:History J P) (X:CMatrix (I×J) (I×J)) :
    (left (J:=P) h).output ((right (I:=I) k).output X)=(parallel h k).output X := by
  rw [left,AssignedPorts.withMemory,ofFamily_output,right,ofFamily_output,parallel,ofFamily_output]
  simp only [krausMap,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ((h.operator a ⊗ₖ (1:CMatrix P P))*((1:CMatrix I I) ⊗ₖ k.operator b))*X*
        (((1:CMatrix I I) ⊗ₖ k.operator b).conjTranspose*
          (h.operator a ⊗ₖ (1:CMatrix P P)).conjTranspose) := by
      simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.mul_assoc]
    _ = _ := by simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

theorem interchange (h:History I O) (k:History J P) (X:CMatrix (I×J) (I×J)) :
    (right (I:=O) k).output ((left (J:=J) h).output X)=
      (left (J:=P) h).output ((right (I:=I) k).output X) := by
  rw [right_after_left,left_after_right]

theorem parallel_effect (h:History I O) (k:History J P) :
    (parallel h k).effect=h.effect ⊗ₖ k.effect := by
  rw [parallel,ofFamily_effect]
  simp only [Fintype.sum_prod_type,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  ext ⟨i,j⟩ ⟨o,p⟩
  simp only [History.effect,Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem parallel_complete (h:History I O) (k:History J P) (hh:h.complete) (hk:k.complete) :
    (parallel h k).complete := by
  change (parallel h k).effect=1
  rw [parallel_effect,hh,hk,Matrix.one_kronecker_one]

theorem right_complete (k:History J P) (hk:k.complete) : (right (I:=I) k).complete := by
  change (right k).effect=1
  rw [right,ofFamily_effect]
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  calc
    _ = (1:CMatrix I I) ⊗ₖ k.effect := by
      ext ⟨i,j⟩ ⟨o,p⟩
      simp only [History.effect,Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]
    _ = 1 := by rw [hk,Matrix.one_kronecker_one]

theorem framed_interchange {H:Type} [Fintype H] [DecidableEq H]
    (U:Process.UnitaryPorts.Frame H (I×J)) (h:History I I) (k:History J J)
    (g f:History H H)
    (hg:∀ X,U.action (g.output X)=(left (J:=J) h).output (U.action X))
    (hf:∀ X,U.action (f.output X)=(right (I:=I) k).output (U.action X)) (X:CMatrix H H) :
    f.output (g.output X)=g.output (f.output X) := by
  apply Process.UnitaryPorts.action_injective U
  rw [hf,hg,hg,hf,interchange]

end SixBirdsQGGR.DisjointOperations
