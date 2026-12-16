import SixBirdsQGGR.Tensors.Q5FlatProducts

/-! The actual remaining local tensor contraction after removing selected
flat boundary legs. Its open coefficient matrix is derived from the original
bare bulk and all remaining original boundary transfers. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5

abbrev PhysicalLabels := Fin 8 → Fin 3

def remainingBoundaryTransfer (T : Finset (Fin 8)) : CMatrix PhysicalLabels PhysicalLabels :=
  FiniteTensor.matrix (fun i : Fin 8 => if i∈T then 1 else flatHalf)

theorem remainingBoundaryTransfer_eq (T : Finset (Fin 8)) :
    remainingBoundaryTransfer T=(cutScale Tᶜ)⁻¹ • (1 : CMatrix PhysicalLabels PhysicalLabels) := by
  have he : (fun i : Fin 8 => if i∈T then (1 : CMatrix (Fin 3) (Fin 3)) else flatHalf)=
      fun i => (if i∈T then (1 : ℝ) else (Real.sqrt 3)⁻¹) • (1 : CMatrix (Fin 3) (Fin 3)) := by
    funext i
    by_cases hi : i∈T <;> simp [hi,flatHalf]
  rw [remainingBoundaryTransfer,he,FiniteTensor.matrix_real_smul,FiniteTensor.matrix_one]
  congr 1
  rw [Finset.prod_ite]
  have hc : Finset.univ.filter (fun i : Fin 8 => i∉T)=Tᶜ := by ext i; simp
  simp only [Finset.prod_const_one,one_mul,Finset.prod_const,hc]
  simp [cutScale,inv_pow]

def bareBulkKet (lam : Fin 3 → Fin 3 → ℂ) : CMatrix HalfBoundary HalfBoundary :=
  ((9 : ℝ) • wedge)*FiniteTensor.matrix (fun e => expandedBond (diagonalBonds lam e))*((9 : ℝ) • wedge)ᵀ

theorem bareBulkKet_return (lam : Fin 3 → Fin 3 → ℂ) :
    bareBulkKet lam=(81 : ℝ) • ket (diagonalBonds lam) := by
  unfold bareBulkKet
  simp_rw [expandedBond_return]
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  norm_num [ket]

def bareBoundaryVector (lam : Fin 3 → Fin 3 → ℂ) (x : PhysicalLabels) : ℂ :=
  bareBulkKet lam (physicalEquiv.symm x).1 (physicalEquiv.symm x).2

def openBoundaryVector (T : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) : PhysicalLabels → ℂ :=
  remainingBoundaryTransfer T *ᵥ bareBoundaryVector lam

def openTerminalWedge (T : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) :
    CMatrix (MaskCoordinates Tᶜ) (MaskCoordinates T) :=
  fun b a => openBoundaryVector T lam ((coordinateSplit T).symm (a,b))

theorem openTerminalWedge_return (T : Finset (Fin 8)) (lam : Fin 3 → Fin 3 → ℂ) :
    openTerminalWedge T lam=cutScale T • (regionalKet (maskRegion T) lam)ᵀ := by
  ext b a
  unfold openTerminalWedge openBoundaryVector
  rw [remainingBoundaryTransfer_eq]
  simp only [Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,bareBoundaryVector,bareBulkKet_return,
    Matrix.smul_apply,smul_smul,Matrix.transpose_apply]
  rw [complement_transfer_scale]
  rfl

end SixBirdsQGGR.Q5
