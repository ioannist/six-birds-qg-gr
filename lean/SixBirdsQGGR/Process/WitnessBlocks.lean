import SixBirdsQGGR.Process.WitnessBlockData
import SixBirdsQGGR.Process.BlockPositivity

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.WitnessBlocks
open WitnessBlockData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Only exact rational equalities/nonnegativity are inputs to this generic
LDL return. Concrete closed certificates below are kernel checked. -/
theorem cast_ldl_positive {I : Type*} [Fintype I] [DecidableEq I]
    (H L : Matrix I I ℚ) (d : I → ℚ) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i j, H i j = ∑ k, L i k * d k * L j k) :
    (RationalProcess.cast H).PosSemidef := by
  have hf : H = L * Matrix.diagonal d * L.transpose := by
    ext i j
    change H i j = ∑ k, (L * Matrix.diagonal d) i k * L j k
    simpa only [Matrix.mul_diagonal] using he i j
  rw [hf, RationalProcess.cast_mul, RationalProcess.cast_mul,
    RationalProcess.cast_diagonal, RationalProcess.cast_transpose]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  have hr : 0 ≤ (d i : ℝ) := by exact_mod_cast hd i
  exact Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

theorem bigAB_factor : ∀ i j : Fin 9, bigAB i.val j.val =
    ∑ k : Fin 9, lowerAB i.val k.val * pivotAB k.val * lowerAB j.val k.val := by
  decide +kernel

theorem bigBA_factor : ∀ i j : Fin 9, bigBA i.val j.val =
    ∑ k : Fin 9, lowerBA i.val k.val * pivotBA k.val * lowerBA j.val k.val := by
  decide +kernel

theorem bigAB_pivots : ∀ i : Fin 9, 0 ≤ pivotAB i.val := by decide +kernel
theorem bigBA_pivots : ∀ i : Fin 9, 0 ≤ pivotBA i.val := by decide +kernel

theorem small_factor : ∀ i j : Fin 2, small i.val j.val =
    ∑ k : Fin 2, smallLower i.val k.val * smallPivot k.val * smallLower j.val k.val := by
  decide +kernel

theorem small_pivots : ∀ i : Fin 2, 0 ≤ smallPivot i.val := by decide +kernel

theorem bigAB_positive :
    (RationalProcess.cast (fun i j : Fin 9 => bigAB i.val j.val)).PosSemidef :=
  cast_ldl_positive _ _ _ bigAB_pivots bigAB_factor

theorem bigBA_positive :
    (RationalProcess.cast (fun i j : Fin 9 => bigBA i.val j.val)).PosSemidef :=
  cast_ldl_positive _ _ _ bigBA_pivots bigBA_factor

theorem small_positive :
    (RationalProcess.cast (fun i j : Fin 2 => small i.val j.val)).PosSemidef :=
  cast_ldl_positive _ _ _ small_pivots small_factor

end SixBirdsQGGR.Process.WitnessBlocks
