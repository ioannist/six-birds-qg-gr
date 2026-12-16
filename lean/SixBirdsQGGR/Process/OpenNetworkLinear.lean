import SixBirdsQGGR.Process.OpenNetwork

/-! The actual density/Choi contraction is linear in either controller map.
This is used to forget complete public instruments without normalizing any
selected history. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.OpenNetwork
variable {E D : Type*} [Fintype E] [Fintype D]

def linkLinear (ρ : CMatrix (Qubit×E) (Qubit×E))
    (L : CMatrix ((Qubit×D)×Final) ((Qubit×D)×Final)) :
    CMatrix ((Qubit×E)×(Qubit×D)) ((Qubit×E)×(Qubit×D)) →ₗ[ℂ] CMatrix Wire Wire where
  toFun M := contraction ρ M L
  map_add' M N := by
    ext i j
    simp [contraction,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c M := by
    ext i j
    simp only [contraction,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro h _
    ring

def lastLinear (ρ : CMatrix (Qubit×E) (Qubit×E))
    (M : CMatrix ((Qubit×E)×(Qubit×D)) ((Qubit×E)×(Qubit×D))) :
    CMatrix ((Qubit×D)×Final) ((Qubit×D)×Final) →ₗ[ℂ] CMatrix Wire Wire where
  toFun L := contraction ρ M L
  map_add' L N := by
    ext i j
    simp [contraction,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' c L := by
    ext i j
    simp only [contraction,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro h _
    ring

theorem contraction_sum_link {A : Type*} [Fintype A]
    (ρ : CMatrix (Qubit×E) (Qubit×E))
    (M : A → CMatrix ((Qubit×E)×(Qubit×D)) ((Qubit×E)×(Qubit×D)))
    (L : CMatrix ((Qubit×D)×Final) ((Qubit×D)×Final)) :
    contraction ρ (∑ a,M a) L=∑ a,contraction ρ (M a) L := map_sum (linkLinear ρ L) _ _

theorem contraction_sum_last {A : Type*} [Fintype A]
    (ρ : CMatrix (Qubit×E) (Qubit×E))
    (M : CMatrix ((Qubit×E)×(Qubit×D)) ((Qubit×E)×(Qubit×D)))
    (L : A → CMatrix ((Qubit×D)×Final) ((Qubit×D)×Final)) :
    contraction ρ M (∑ a,L a)=∑ a,contraction ρ M (L a) := map_sum (lastLinear ρ M) _ _

end SixBirdsQGGR.Process.OpenNetwork
