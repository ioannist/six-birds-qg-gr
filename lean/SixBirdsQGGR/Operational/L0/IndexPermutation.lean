import SixBirdsQGGR.Operational.L0.ExportedMemory

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Operational.History.ExportedMemory

variable {A B C F U L : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype F] [Fintype U] [Fintype L]

def indexPermutation :
    ((((A × B) × C) × F) × U × U × L × L) ≃
      (((U × L) × (U × L)) × (A × B) × C × F) where
  toFun x := (((x.2.2.1,x.2.2.2.2),(x.2.1,x.2.2.2.1)),x.1.1.1,x.1.1.2,x.1.2)
  invFun y := (((y.2.1,y.2.2.1),y.2.2.2),y.1.2.1,y.1.1.1,y.1.2.2,y.1.1.2)
  left_inv := by rintro ⟨⟨⟨⟨a,b⟩,g⟩,f⟩,u,v,i,j⟩; rfl
  right_inv := by rintro ⟨⟨⟨v,j⟩,u,i⟩,⟨a,b⟩,g,f⟩; rfl

theorem trace_reorder (f : (((A × B) × C) × F) → U → U → L → L → ℂ) :
    (∑ p, ∑ u, ∑ v, ∑ i, ∑ j, f p u v i j) =
      ∑ x : U × L, ∑ y : U × L, ∑ a, ∑ b, ∑ c, ∑ z,
        f (((a,b),c),z) y.1 x.1 y.2 x.2 := by
  let g := fun p : ((((A × B) × C) × F) × U × U × L × L) =>
    f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have h := (indexPermutation (A := A) (B := B) (C := C) (F := F) (U := U) (L := L)).symm.sum_comp g
  simpa only [indexPermutation,Equiv.coe_fn_symm_mk,Equiv.coe_fn_mk,
    g,Fintype.sum_prod_type] using h.symm

end SixBirdsQGGR.Operational.History.ExportedMemory
