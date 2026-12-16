import SixBirdsQGGR.Tensors.Q5PhysicalWedges

/-! Both actual bridge regions on their literal generic physical-mask
carriers. The original dressed bulk tensors supply the two nonflat-cut
isometries, with all 81 physical rows retained. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def bridgeTerminals (opposite : Bool) : Finset (Fin 8) :=
  if opposite then Graph.rightBridge else Graph.leftBridge

def bridgeLabel (opposite : Bool) (k : Fin 4) : Fin 8 :=
  if opposite then ⟨4+k.val,by omega⟩ else ⟨k.val,by omega⟩

theorem bridgeLabel_mem (opposite : Bool) (k : Fin 4) :
    bridgeLabel opposite k∈bridgeTerminals opposite := by
  have hc : ∀ (b : Bool) (k : Fin 4),bridgeLabel b k∈bridgeTerminals b := by decide
  exact hc opposite k

def bridgeLabelMap (opposite : Bool) (k : Fin 4) : MaskIndex (bridgeTerminals opposite) :=
  ⟨bridgeLabel opposite k,bridgeLabel_mem opposite k⟩

theorem bridgeLabel_bijective (opposite : Bool) : Function.Bijective (bridgeLabelMap opposite) := by
  have hc : ∀ b : Bool,Function.Bijective (bridgeLabelMap b) := by decide
  exact hc opposite

def bridgeLabelEquiv (opposite : Bool) : Fin 4 ≃ MaskIndex (bridgeTerminals opposite) :=
  Equiv.ofBijective (bridgeLabelMap opposite) (bridgeLabel_bijective opposite)

def fourHalfEquiv : (Fin 4 → Fin 3) ≃ HalfBoundary where
  toFun x := (![x 0,x 1,x 2],x 3)
  invFun x := ![x.1 0,x.1 1,x.1 2,x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by
    apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl

def bridgeMaskCoordinates (opposite : Bool) : MaskCoordinates (bridgeTerminals opposite) ≃ HalfBoundary :=
  (Equiv.arrowCongr (bridgeLabelEquiv opposite).symm (Equiv.refl (Fin 3))).trans fourHalfEquiv

theorem bridgeTerminals_compl (opposite : Bool) :
    (bridgeTerminals opposite)ᶜ=bridgeTerminals (!opposite) := by cases opposite <;> decide

def bridgeComplementCoordinates (opposite : Bool) : MaskCoordinates (bridgeTerminals opposite)ᶜ ≃ HalfBoundary :=
  (maskCoordinateCast (bridgeTerminals_compl opposite)).trans (bridgeMaskCoordinates (!opposite))

def bridgeRegion (opposite : Bool) : (HalfBoundary × HalfBoundary) ≃ HalfBoundary × HalfBoundary :=
  if opposite then Equiv.prodComm _ _ else Equiv.refl _

theorem bridge_mask_selected_coordinates (opposite : Bool) (b : HalfBoundary × HalfBoundary) :
    bridgeMaskCoordinates opposite ((maskRegion (bridgeTerminals opposite) b).1)=(bridgeRegion opposite b).1 := by
  cases opposite
  · apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl
  · apply Prod.ext
    · funext i; fin_cases i <;> rfl
    · rfl

theorem bridge_mask_complement_coordinates (opposite : Bool) (b : HalfBoundary × HalfBoundary) :
    bridgeComplementCoordinates opposite ((maskRegion (bridgeTerminals opposite) b).2)=(bridgeRegion opposite b).2 := by
  change bridgeMaskCoordinates (!opposite)
    (maskCoordinateCast (bridgeTerminals_compl opposite) (fun i => physicalCoordinates b i.val))=_
  rw [maskCoordinateCast_restriction]
  change bridgeMaskCoordinates (!opposite) ((maskRegion (bridgeTerminals (!opposite)) b).1)=_
  rw [bridge_mask_selected_coordinates]
  cases opposite <;> rfl

theorem bridge_mask_region_return (opposite : Bool) :
    (maskRegion (bridgeTerminals opposite)).trans
      (Equiv.prodCongr (bridgeMaskCoordinates opposite) (bridgeComplementCoordinates opposite))=bridgeRegion opposite := by
  apply Equiv.ext
  intro b
  exact Prod.ext (bridge_mask_selected_coordinates opposite b) (bridge_mask_complement_coordinates opposite b)

theorem diagonal_ket_transpose (lam : Fin 3 → Fin 3 → ℂ) :
    (ket (diagonalBonds lam))ᵀ=ket (diagonalBonds lam) := by
  change (wedge*FiniteTensor.matrix (fun e => Matrix.diagonal (lam e))*wedgeᵀ)ᵀ=
    wedge*FiniteTensor.matrix (fun e => Matrix.diagonal (lam e))*wedgeᵀ
  simp only [FiniteTensor.matrix_diagonal,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.diagonal_transpose,Matrix.mul_assoc]

theorem bridge_region_ket (opposite : Bool) (lam : Fin 3 → Fin 3 → ℂ) :
    regionalKet (bridgeRegion opposite) lam=ket (diagonalBonds lam) := by
  cases opposite
  · rfl
  · exact diagonal_ket_transpose lam

def bridgeInternalTransfer : CMatrix Bridge Bridge :=
  FiniteTensor.matrix (fun _ : Fin 3 => middle*flatHalf)

theorem bridgeInternalTransfer_eq : bridgeInternalTransfer=1 := by
  simp only [bridgeInternalTransfer,middle_flat,FiniteTensor.matrix_one]

def bridgeLeftWedge (opposite : Bool) : CMatrix (MaskCoordinates (bridgeTerminals opposite)) Bridge :=
  (if opposite then dressedBulk*bridgeInternalTransferᵀ else dressedBulk).submatrix
    (bridgeMaskCoordinates opposite) id

def bridgeRightWedge (opposite : Bool) : CMatrix (MaskCoordinates (bridgeTerminals opposite)ᶜ) Bridge :=
  (if opposite then dressedBulk else dressedBulk*bridgeInternalTransferᵀ).submatrix
    (bridgeComplementCoordinates opposite) id

theorem bridgeLeftWedge_return (opposite : Bool) :
    bridgeLeftWedge opposite=wedge.submatrix (bridgeMaskCoordinates opposite) id := by
  simp [bridgeLeftWedge,bridgeInternalTransfer_eq,dressedBulk_return]

theorem bridgeRightWedge_return (opposite : Bool) :
    bridgeRightWedge opposite=wedge.submatrix (bridgeComplementCoordinates opposite) id := by
  simp [bridgeRightWedge,bridgeInternalTransfer_eq,dressedBulk_return]

theorem bridgeLeftWedge_isometry (opposite : Bool) : IsEncoding (bridgeLeftWedge opposite) := by
  rw [bridgeLeftWedge_return]
  change (wedge.submatrix (bridgeMaskCoordinates opposite) id)ᴴ*wedge.submatrix (bridgeMaskCoordinates opposite) id=1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  exact wedge_isometry

theorem bridgeRightWedge_isometry (opposite : Bool) : IsEncoding (bridgeRightWedge opposite) := by
  rw [bridgeRightWedge_return]
  change (wedge.submatrix (bridgeComplementCoordinates opposite) id)ᴴ*
    wedge.submatrix (bridgeComplementCoordinates opposite) id=1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  exact wedge_isometry

theorem bridge_original_mask_factorization (opposite : Bool) (lam : Fin 3 → Fin 3 → ℂ) :
    bridgeLeftWedge opposite*FiniteTensor.matrix (diagonalBonds lam)*(bridgeRightWedge opposite)ᵀ=
      regionalKet (maskRegion (bridgeTerminals opposite)) lam := by
  have hc :
      (regionalKet (bridgeRegion opposite) lam).submatrix (bridgeMaskCoordinates opposite)
        (bridgeComplementCoordinates opposite)=regionalKet (maskRegion (bridgeTerminals opposite)) lam := by
    rw [← bridge_mask_region_return]
    ext a b
    simp [regionalKet]
  rw [← hc,bridge_region_ket]
  simp only [bridgeLeftWedge_return,bridgeRightWedge_return,Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv,ket]
  rfl

theorem bridge_left_defect_zero (opposite : Bool) :
    frobeniusSq ((bridgeLeftWedge opposite)ᴴ*bridgeLeftWedge opposite-1)=0 :=
  (gram_defect_zero_iff _).mpr (bridgeLeftWedge_isometry opposite)

theorem bridge_right_defect_zero (opposite : Bool) :
    frobeniusSq ((bridgeRightWedge opposite)ᴴ*bridgeRightWedge opposite-1)=0 :=
  (gram_defect_zero_iff _).mpr (bridgeRightWedge_isometry opposite)

end SixBirdsQGGR.Q5
