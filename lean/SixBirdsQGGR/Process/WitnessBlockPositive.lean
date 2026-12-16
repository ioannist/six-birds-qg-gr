import SixBirdsQGGR.Process.WitnessBlocks

noncomputable section
open scoped ComplexOrder
namespace SixBirdsQGGR.Process.WitnessBlocks
open WitnessBlockData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem scalarAB_nonneg : ∀ b : Fin 51, 0 ≤ scalarAB b.val := by decide +kernel
theorem scalarBA_nonneg : ∀ b : Fin 51, 0 ≤ scalarBA b.val := by decide +kernel

theorem matrixAB_positive (b : Fin 51) : (RationalProcess.cast (matrixAB b)).PosSemidef := by
  by_cases h0 : b.val = 0
  · let f : Fin (size b) → Fin 9 := fun i => ⟨i.val, by simpa [size, h0] using i.isLt⟩
    convert bigAB_positive.submatrix f using 1
    ext i j
    simp [RationalProcess.cast, matrixAB, h0, Matrix.submatrix_apply, f]
  · by_cases h6 : b.val < 6
    · let f : Fin (size b) → Fin 2 := fun i => ⟨i.val, by simpa [size, h0, h6] using i.isLt⟩
      convert small_positive.submatrix f using 1
      ext i j
      simp [RationalProcess.cast, matrixAB, h0, h6, Matrix.submatrix_apply, f]
    · have he : RationalProcess.cast (matrixAB b) =
          Matrix.diagonal (fun _ : Fin (size b) => (scalarAB b.val : ℂ)) := by
        ext i j
        by_cases hij : i = j <;> simp [RationalProcess.cast, matrixAB, h0, h6, hij]
      rw [he]
      apply Matrix.PosSemidef.diagonal
      intro i
      have hr : 0 ≤ (scalarAB b.val : ℝ) := by exact_mod_cast scalarAB_nonneg b
      exact Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

theorem matrixBA_positive (b : Fin 51) : (RationalProcess.cast (matrixBA b)).PosSemidef := by
  by_cases h0 : b.val = 0
  · let f : Fin (size b) → Fin 9 := fun i => ⟨i.val, by simpa [size, h0] using i.isLt⟩
    convert bigBA_positive.submatrix f using 1
    ext i j
    simp [RationalProcess.cast, matrixBA, h0, Matrix.submatrix_apply, f]
  · by_cases h6 : b.val < 6
    · let f : Fin (size b) → Fin 2 := fun i => ⟨i.val, by simpa [size, h0, h6] using i.isLt⟩
      convert small_positive.submatrix f using 1
      ext i j
      simp [RationalProcess.cast, matrixBA, h0, h6, Matrix.submatrix_apply, f]
    · have he : RationalProcess.cast (matrixBA b) =
          Matrix.diagonal (fun _ : Fin (size b) => (scalarBA b.val : ℂ)) := by
        ext i j
        by_cases hij : i = j <;> simp [RationalProcess.cast, matrixBA, h0, h6, hij]
      rw [he]
      apply Matrix.PosSemidef.diagonal
      intro i
      have hr : 0 ≤ (scalarBA b.val : ℝ) := by exact_mod_cast scalarBA_nonneg b
      exact Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

theorem cast_blocksAB : RationalProcess.cast (Matrix.blockDiagonal' matrixAB) =
    Matrix.blockDiagonal' (fun b => RationalProcess.cast (matrixAB b)) :=
  Matrix.blockDiagonal'_map _ (fun q : ℚ => (q : ℂ)) (by simp)

theorem cast_blocksBA : RationalProcess.cast (Matrix.blockDiagonal' matrixBA) =
    Matrix.blockDiagonal' (fun b => RationalProcess.cast (matrixBA b)) :=
  Matrix.blockDiagonal'_map _ (fun q : ℚ => (q : ℂ)) (by simp)

theorem blocksAB_positive : (RationalProcess.cast (Matrix.blockDiagonal' matrixAB)).PosSemidef := by
  rw [cast_blocksAB]
  exact blockDiagonal_positive _ matrixAB_positive

theorem blocksBA_positive : (RationalProcess.cast (Matrix.blockDiagonal' matrixBA)).PosSemidef := by
  rw [cast_blocksBA]
  exact blockDiagonal_positive _ matrixBA_positive

end SixBirdsQGGR.Process.WitnessBlocks
