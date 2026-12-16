import SixBirdsQGGR.OperatorAlgebra.WedgeCenter

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.NormalForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def centerToAmbient (S : Subalgebra ℂ (CMatrix ι ι)) :
    Subalgebra.center ℂ S →ₗ[ℂ] ambientCenter S where
  toFun z := ⟨(z.val : CMatrix ι ι), ⟨z.val,z.property,rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem centerToAmbient_bijective (S : Subalgebra ℂ (CMatrix ι ι)) :
    Function.Bijective (centerToAmbient S) := by
  constructor
  · intro z w h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : ambientCenter S => (x : CMatrix ι ι)) h
  · rintro ⟨M,z,hz,hM⟩
    refine ⟨⟨z,hz⟩, ?_⟩
    exact Subtype.ext hM

theorem finrank_center_eq_ambient (S : Subalgebra ℂ (CMatrix ι ι)) :
    Module.finrank ℂ (Subalgebra.center ℂ S)=Module.finrank ℂ (ambientCenter S) :=
  (LinearEquiv.ofBijective (centerToAmbient S) (centerToAmbient_bijective S)).finrank_eq

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

theorem finrank_native : Module.finrank ℂ ((nativeHom A B).range)=
    ∑ a, (Fintype.card (A a)*Fintype.card (B a))^2 := by
  rw [← (AlgEquiv.ofInjective (nativeHom A B) (nativeHom_injective A B)).toLinearEquiv.finrank_eq]
  simp [Blocks, Module.finrank_pi_fintype, Module.finrank_matrix, pow_two]

theorem finrank_left [∀ a, Nonempty (B a)] : Module.finrank ℂ (leftAlgebra A B)=
    ∑ a, (Fintype.card (A a))^2 := by
  change Module.finrank ℂ ((leftHom A B).range)=_
  rw [← (AlgEquiv.ofInjective (leftHom A B) (leftHom_injective A B)).toLinearEquiv.finrank_eq]
  simp [Module.finrank_pi_fintype, Module.finrank_matrix, pow_two]

theorem finrank_right [∀ a, Nonempty (A a)] : Module.finrank ℂ (rightAlgebra A B)=
    ∑ a, (Fintype.card (B a))^2 := by
  change Module.finrank ℂ ((rightHom A B).range)=_
  rw [← (AlgEquiv.ofInjective (rightHom A B) (rightHom_injective A B)).toLinearEquiv.finrank_eq]
  simp [Module.finrank_pi_fintype, Module.finrank_matrix, pow_two]

variable [∀ a, Nonempty (A a)] [∀ a, Nonempty (B a)]

theorem occupied_all : Set.range (Sigma.fst : Carrier A B → α)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro a
  exact ⟨⟨a,(Classical.choice inferInstance,Classical.choice inferInstance)⟩,rfl⟩

theorem finrank_left_center : Module.finrank ℂ (Subalgebra.center ℂ (leftAlgebra A B))=
    Fintype.card α := by
  rw [finrank_center_eq_ambient, left_center_eq_block_center, ← finrank_center_eq_ambient]
  change Module.finrank ℂ (BlockCenter.Center (Sigma.fst : Carrier A B → α))=_
  rw [BlockCenter.finrank_center, occupied_all]
  simp

theorem finrank_right_center : Module.finrank ℂ (Subalgebra.center ℂ (rightAlgebra A B))=
    Fintype.card α := by
  rw [finrank_center_eq_ambient, right_center_eq_native_center,
    ← left_center_eq_native_center, ← finrank_center_eq_ambient, finrank_left_center]

/-- Geometric-center strictness for the actual represented wedge algebra. -/
theorem nontrivial_geometric_center_iff_strict :
    1 < Module.finrank ℂ (Subalgebra.center ℂ (leftAlgebra A B)) ↔
      ∃ H : CMatrix (Carrier A B) (Carrier A B),
        H.IsHermitian ∧ ¬ Strictness.Factors Sigma.fst H := by
  rw [finrank_center_eq_ambient, left_center_eq_block_center, ← finrank_center_eq_ambient]
  exact BlockCenter.nontrivial_center_iff_strict_observable Sigma.fst

end SixBirdsQGGR.NormalForm
