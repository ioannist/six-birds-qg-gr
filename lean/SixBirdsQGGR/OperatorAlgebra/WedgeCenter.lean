import SixBirdsQGGR.OperatorAlgebra.WedgeCommutants
import SixBirdsQGGR.OperatorAlgebra.WedgeGeneration

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.NormalForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual algebraic center, embedded into its represented ambient algebra. -/
def ambientCenter (S : Subalgebra ℂ (CMatrix ι ι)) : Subalgebra ℂ (CMatrix ι ι) :=
  (Subalgebra.center ℂ S).map S.val

theorem ambientCenter_eq_inf (S : Subalgebra ℂ (CMatrix ι ι)) :
    ambientCenter S=S ⊓ Subalgebra.centralizer ℂ (S : Set _) := by
  ext M
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z ∈ Subalgebra.center ℂ S at hz
    refine ⟨z.property, ?_⟩
    change (z : CMatrix ι ι) ∈ Subalgebra.centralizer ℂ (S : Set _)
    rw [Subalgebra.mem_centralizer_iff]
    intro N hN
    exact congrArg (fun x : S => (x : CMatrix ι ι))
      ((Subalgebra.mem_center_iff.mp hz) ⟨N,hN⟩)
  · rintro ⟨hS,hC⟩
    refine ⟨⟨M,hS⟩, ?_, rfl⟩
    change (⟨M,hS⟩ : S) ∈ Subalgebra.center ℂ S
    rw [Subalgebra.mem_center_iff]
    intro N
    apply Subtype.ext
    exact hC N N.property

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

theorem left_center_eq_intersection :
    ambientCenter (leftAlgebra A B)=leftAlgebra A B ⊓ rightAlgebra A B := by
  rw [ambientCenter_eq_inf, centralizer_left]

theorem right_center_eq_intersection :
    ambientCenter (rightAlgebra A B)=leftAlgebra A B ⊓ rightAlgebra A B := by
  rw [ambientCenter_eq_inf, centralizer_right, inf_comm]

/-- The geometric wedge center equals the actual native-block center in the ambient matrices. -/
theorem left_center_eq_native_center :
    ambientCenter (leftAlgebra A B)=ambientCenter ((nativeHom A B).range) := by
  rw [left_center_eq_intersection, ambientCenter_eq_inf, ← left_sup_right,
    Subalgebra.centralizer_coe_sup, centralizer_left, centralizer_right]
  apply le_antisymm
  · intro M hM
    exact ⟨(show leftAlgebra A B ≤ leftAlgebra A B ⊔ rightAlgebra A B from le_sup_left) hM.1, hM.2, hM.1⟩
  · intro M hM
    exact ⟨hM.2.2, hM.2.1⟩

theorem left_center_eq_block_center :
    ambientCenter (leftAlgebra A B)=
      ambientCenter (BlockCenter.blockAlgebra (Sigma.fst : Carrier A B → α)) := by
  rw [left_center_eq_native_center, native_range_eq_blockAlgebra]

theorem right_center_eq_native_center :
    ambientCenter (rightAlgebra A B)=ambientCenter ((nativeHom A B).range) := by
  rw [right_center_eq_intersection, ← left_center_eq_intersection, left_center_eq_native_center]

theorem sectorProjector_mem_geometric_center (a : α) :
    sectorProjector A B a ∈ ambientCenter (leftAlgebra A B) := by
  rw [left_center_eq_intersection]
  exact ⟨⟨_,leftHom_sector A B a⟩,⟨_,rightHom_sector A B a⟩⟩

/-- Commuting with the geometric center is exactly preserving every sector. -/
theorem centralizer_geometric_center :
    Subalgebra.centralizer ℂ (ambientCenter (leftAlgebra A B) : Set _)=
      (nativeHom A B).range := by
  ext H
  constructor
  · intro hc
    apply (mem_native_range A B H).mpr
    apply blockDiagonal_of_commutes_sectors A B H
    intro a
    exact hc _ (sectorProjector_mem_geometric_center A B a)
  · intro hH
    change ∀ Z ∈ ambientCenter (leftAlgebra A B), Z*H=H*Z
    intro Z hZ
    rw [left_center_eq_native_center, ambientCenter_eq_inf] at hZ
    exact (hZ.2 H hH).symm

theorem left_sup_right_eq_center_commutant :
    leftAlgebra A B ⊔ rightAlgebra A B=
      Subalgebra.centralizer ℂ (ambientCenter (leftAlgebra A B) : Set _) := by
  rw [centralizer_geometric_center, left_sup_right]

end SixBirdsQGGR.NormalForm
