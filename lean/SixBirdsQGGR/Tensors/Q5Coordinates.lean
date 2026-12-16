import SixBirdsQGGR.Tensors.Q5Regions

/-! Labelled physical coordinates and the exact base-three serialization used
by the Q5 Python input. No physical coordinate or unused row is discarded. -/
noncomputable section
namespace SixBirdsQGGR.Q5

def physicalCoordinates (b : HalfBoundary × HalfBoundary) : Fin 8 → Fin 3 :=
  ![b.1.1 0,b.1.1 1,b.1.1 2,b.1.2,b.2.1 0,b.2.1 1,b.2.1 2,b.2.2]

def physicalEquiv : (HalfBoundary × HalfBoundary) ≃ (Fin 8 → Fin 3) where
  toFun := physicalCoordinates
  invFun x := ((![x 0,x 1,x 2],x 3),(![x 4,x 5,x 6],x 7))
  left_inv b := by
    rcases b with ⟨⟨u,p⟩,v,q⟩
    change ((![u 0,u 1,u 2],p),(![v 0,v 1,v 2],q))=((u,p),(v,q))
    apply Prod.ext
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
    · apply Prod.ext
      · funext i; fin_cases i <;> rfl
      · rfl
  right_inv x := by funext i; fin_cases i <;> rfl

theorem named_physical_projections (b : HalfBoundary × HalfBoundary) :
    (regionL0 b).1=physicalCoordinates b 0 ∧
    (regionL01 b).1=(physicalCoordinates b 0,physicalCoordinates b 1) ∧
    (regionL0R0 b).1=(physicalCoordinates b 0,physicalCoordinates b 4) := ⟨rfl,rfl,rfl⟩

def bridgeFlat : Bridge ≃ Fin 27 :=
  tripleEquiv.trans ((Equiv.prodCongr (Equiv.refl (Fin 3)) finProdFinEquiv).trans finProdFinEquiv)

def halfFlat : HalfBoundary ≃ Fin 81 :=
  (Equiv.prodCongr bridgeFlat (Equiv.refl (Fin 3))).trans finProdFinEquiv

theorem bridgeFlat_val (u : Bridge) : (bridgeFlat u).val=9*(u 0).val+3*(u 1).val+(u 2).val := by
  simp [bridgeFlat,tripleEquiv,finProdFinEquiv,Nat.mul_add,Nat.add_assoc]
  omega

theorem halfFlat_val (b : HalfBoundary) :
    (halfFlat b).val=3*(9*(b.1 0).val+3*(b.1 1).val+(b.1 2).val)+b.2.val := by
  simp [halfFlat,finProdFinEquiv,bridgeFlat_val]
  omega

def flatRow (j : Fin 27) : Fin 81 := halfFlat (placement (bridgeFlat.symm j))
def flatWedge : CMatrix (Fin 81) (Fin 27) := wedge.submatrix halfFlat.symm bridgeFlat.symm

theorem flatRow_injective : Function.Injective flatRow :=
  halfFlat.injective.comp (placement_injective.comp bridgeFlat.symm.injective)

theorem flatWedge_eq : flatWedge=basisEncoding flatRow := by
  ext p j
  simp [flatWedge,wedge,basisEncoding,flatRow,Equiv.symm_apply_eq]

theorem flatWedge_isometry : IsEncoding flatWedge := by
  rw [flatWedge_eq]
  exact basisEncoding_isometry _ flatRow_injective

end SixBirdsQGGR.Q5
