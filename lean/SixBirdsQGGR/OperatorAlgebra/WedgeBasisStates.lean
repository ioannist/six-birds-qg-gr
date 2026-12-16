import SixBirdsQGGR.OperatorAlgebra.Expectations
import SixBirdsQGGR.Foundation.BasisStates

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Expectations

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

theorem leftMarginal_basis (a : α) (x : A a) (y : B a) :
    WedgeReadouts.leftMarginal A B (Density.basis (⟨a,(x,y)⟩ : Space A B)).matrix=
      Pi.single a (Matrix.single x x 1) := by
  rw [Density.basis_matrix]
  funext g
  by_cases hg : g=a
  · subst g
    ext u v
    by_cases hu : u=x <;> by_cases hv : v=x <;>
      simp [WedgeReadouts.leftMarginal,Matrix.single_apply,Sigma.mk.inj_iff,
        Pi.single_apply,hu,hv,eq_comm,ite_and] <;> aesop
  · ext u v
    simp [WedgeReadouts.leftMarginal,Matrix.single_apply,Pi.single_apply,
      Sigma.mk.inj_iff,hg,Ne.symm hg]

theorem rightMarginal_basis (a : α) (x : A a) (y : B a) :
    WedgeReadouts.rightMarginal A B (Density.basis (⟨a,(x,y)⟩ : Space A B)).matrix=
      Pi.single a (Matrix.single y y 1) := by
  rw [Density.basis_matrix]
  funext g
  by_cases hg : g=a
  · subst g
    ext u v
    by_cases hu : u=y <;> by_cases hv : v=y <;>
      simp [WedgeReadouts.rightMarginal,Matrix.single_apply,Sigma.mk.inj_iff,
        Pi.single_apply,hu,hv,eq_comm,ite_and] <;> aesop
  · ext u v
    simp [WedgeReadouts.rightMarginal,Matrix.single_apply,Pi.single_apply,
      Sigma.mk.inj_iff,hg,Ne.symm hg]

variable [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

/-- Varying only the discarded right basis point gives lawful left fibers. -/
theorem left_basis_eq (a : α) (x : A a) (y z : B a) :
    (leftChannel A B).apply (Density.basis (⟨a,(x,y)⟩ : Space A B))=
      (leftChannel A B).apply (Density.basis (⟨a,(x,z)⟩ : Space A B)) := by
  apply density_eq_of_matrix_eq
  change krausMap (leftChannel A B).operator _=krausMap (leftChannel A B).operator _
  simp only [leftChannel_formula,left,leftMarginal_basis]

theorem right_basis_eq (a : α) (x z : A a) (y : B a) :
    (rightChannel A B).apply (Density.basis (⟨a,(x,y)⟩ : Space A B))=
      (rightChannel A B).apply (Density.basis (⟨a,(z,y)⟩ : Space A B)) := by
  apply density_eq_of_matrix_eq
  change krausMap (rightChannel A B).operator _=krausMap (rightChannel A B).operator _
  simp only [rightChannel_formula,right,rightMarginal_basis]

theorem right_basis_ne (a : α) (x : A a) (y z : B a) (hyz : y ≠ z) :
    (rightChannel A B).apply (Density.basis (⟨a,(x,y)⟩ : Space A B)) ≠
      (rightChannel A B).apply (Density.basis (⟨a,(x,z)⟩ : Space A B)) := by
  intro h
  have he := congrArg (fun ρ : Density (Space A B) => WedgeReadouts.rightMarginal A B ρ.matrix) h
  change WedgeReadouts.rightMarginal A B (krausMap (rightChannel A B).operator _)=
    WedgeReadouts.rightMarginal A B (krausMap (rightChannel A B).operator _) at he
  simp only [rightChannel_formula,right,right_section,rightMarginal_basis] at he
  have hf := congrArg (fun O => O a y y) he
  norm_num [Pi.single_apply,Matrix.single_apply,hyz,Ne.symm hyz] at hf

theorem left_basis_ne (a : α) (x z : A a) (y : B a) (hxz : x ≠ z) :
    (leftChannel A B).apply (Density.basis (⟨a,(x,y)⟩ : Space A B)) ≠
      (leftChannel A B).apply (Density.basis (⟨a,(z,y)⟩ : Space A B)) := by
  intro h
  have he := congrArg (fun ρ : Density (Space A B) => WedgeReadouts.leftMarginal A B ρ.matrix) h
  change WedgeReadouts.leftMarginal A B (krausMap (leftChannel A B).operator _)=
    WedgeReadouts.leftMarginal A B (krausMap (leftChannel A B).operator _) at he
  simp only [leftChannel_formula,left,left_section,leftMarginal_basis] at he
  have hf := congrArg (fun O => O a x x) he
  norm_num [Pi.single_apply,Matrix.single_apply,hxz,Ne.symm hxz] at hf

end SixBirdsQGGR.Expectations
