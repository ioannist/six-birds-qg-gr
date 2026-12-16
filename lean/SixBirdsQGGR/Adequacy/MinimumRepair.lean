import SixBirdsQGGR.Adequacy.XiImports

noncomputable section
namespace SixBirdsQGGR.MinimumRepair

variable {E F G W : Type*}
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]
  [AddCommGroup W] [Module ℝ W]

/-- The target restricted to genuinely native-hidden directions. -/
def hiddenMap (L : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G) : L.ker →ₗ[ℝ] G :=
  D.comp L.ker.subtype

def hiddenRank (L : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G) : ℕ :=
  Module.finrank ℝ (LinearMap.range (hiddenMap L D))

def hiddenKernelEquiv (L : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G) :
    (hiddenMap L D).ker ≃ₗ[ℝ] ↥(L.ker ⊓ D.ker) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hidden_rank_add_kernel (L : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G) :
    hiddenRank L D + Module.finrank ℝ ↥(L.ker ⊓ D.ker) = Module.finrank ℝ L.ker := by
  have h := (hiddenMap L D).finrank_range_add_finrank_ker
  rw [(hiddenKernelEquiv L D).finrank_eq] at h
  exact h

/-- No surjectivity or nonsingularity of the native observation is required. -/
theorem joint_rank (L : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G) :
    Module.finrank ℝ (LinearMap.range (L.prod D)) =
      Module.finrank ℝ (LinearMap.range L) + hiddenRank L D := by
  have hL := L.finrank_range_add_finrank_ker
  have hLD := (L.prod D).finrank_range_add_finrank_ker
  have hD := hidden_rank_add_kernel L D
  rw [LinearMap.ker_prod] at hLD
  omega

theorem hidden_rank_eq_rank_difference (L : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G) :
    hiddenRank L D = Module.finrank ℝ (LinearMap.range (L.prod D)) -
      Module.finrank ℝ (LinearMap.range L) := by
  rw [joint_rank]
  omega

/-- Every exact linear repair must carry at least the target's hidden rank. -/
theorem hidden_rank_le_repair_rank (L : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G)
    (M : E →ₗ[ℝ] W) (h : (L.prod M).ker ≤ D.ker) :
    hiddenRank L D ≤ hiddenRank L M := by
  rw [LinearMap.ker_prod] at h
  have hi : L.ker ⊓ M.ker ≤ L.ker ⊓ D.ker := fun x hx => ⟨hx.1, h hx⟩
  have hd := Submodule.finrank_mono hi
  have hD := hidden_rank_add_kernel L D
  have hM := hidden_rank_add_kernel L M
  omega

theorem repair_dimension_lower_bound [FiniteDimensional ℝ W]
    (L : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G) (M : E →ₗ[ℝ] W)
    (h : (L.prod M).ker ≤ D.ker) : hiddenRank L D ≤ Module.finrank ℝ W :=
  (hidden_rank_le_repair_rank L D M h).trans (LinearMap.range (hiddenMap L M)).finrank_le

/-- The bound quantifies over arbitrary added scalar linear measurements. -/
theorem minimum_scalar_measurements {m : ℕ} (L : E →ₗ[ℝ] F) (D : E →ₗ[ℝ] G)
    (M : E →ₗ[ℝ] (Fin m → ℝ)) (h : (L.prod M).ker ≤ D.ker) :
    hiddenRank L D ≤ m := by
  simpa using repair_dimension_lower_bound L D M h

end SixBirdsQGGR.MinimumRepair
