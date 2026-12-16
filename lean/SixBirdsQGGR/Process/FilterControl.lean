import SixBirdsQGGR.Process.Choi
import SixBirdsQGGR.Process.WitnessModel

/-! A represented legal selective tester excludes the finite-positive L0
countermatrix. This is not an independent operational carrier or preparation
theorem: the unknown register is represented by a matrix for this calculation. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.FilterControl

def filterK (r : Qubit) : CMatrix Qubit Qubit := Matrix.diagonal
  (fun a => if r = 0 then (if a = 0 then 5/13 else -1) else (if a = 0 then 12/13 else 0))

theorem filter_complete : ∑ r, (filterK r).conjTranspose * filterK r = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [filterK, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, map_ofNat]

def filterChoi (r : Qubit) : Choi := sourceChoi (fun _ : Unit => filterK r)

theorem filter_outcome_positive (r : Qubit) : (filterChoi r).PosSemidef := sourceChoi_positive _

theorem filter_total_tp : ChoiTP (∑ r, filterChoi r) := by
  have he : (∑ r, filterChoi r) = sourceChoi filterK := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp [filterChoi, sourceChoi_entry, Matrix.sum_apply]
  rw [he]
  exact sourceChoi_qubit_tp _ filter_complete

def flip : CMatrix Qubit Qubit := fun a b => if a = b then 0 else 1
def flipChoi : Choi := sourceChoi (fun _ : Unit => flip)

theorem flip_complete : flip.conjTranspose * flip = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [flip, Matrix.mul_apply, Fin.sum_univ_two]

theorem flip_positive : flipChoi.PosSemidef := sourceChoi_positive _

theorem flip_tp : ChoiTP flipChoi := sourceChoi_qubit_tp _ (by simpa using flip_complete)

def minusKet : Qubit → ℂ := fun a => if a = 0 then 1 else -1
def minusDensity : CMatrix Qubit Qubit := (1/2 : ℝ) • Matrix.vecMulVec minusKet (star minusKet)

theorem minus_positive : minusDensity.PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star minusKet).smul (by norm_num)

def selectedEffect : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  (sectorDensity 1).matrix ⊗ₖ WitnessModel.control.matrix

def complementaryEffect : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  (sectorDensity 0).matrix ⊗ₖ (1 : CMatrix Qubit Qubit) +
    (sectorDensity 1).matrix ⊗ₖ minusDensity

theorem selected_effect_positive : selectedEffect.PosSemidef :=
  (sectorDensity 1).positive.kronecker WitnessModel.control.positive

theorem complementary_effect_positive : complementaryEffect.PosSemidef :=
  ((sectorDensity 0).positive.kronecker Matrix.PosSemidef.one).add
    ((sectorDensity 1).positive.kronecker minus_positive)

theorem final_effects_complete : selectedEffect + complementaryEffect = 1 := by
  ext ⟨t,c⟩ ⟨u,d⟩
  fin_cases t <;> fin_cases c <;> fin_cases u <;> fin_cases d <;>
    norm_num [selectedEffect, complementaryEffect, Matrix.kroneckerMap_apply,
      sectorDensity, Matrix.diagonal_apply, WitnessModel.control_entry,
      minusDensity, minusKet, Matrix.vecMulVec, Complex.real_smul]

def indefiniteControl : CMatrix Qubit Qubit := fun a b =>
  if a = 0 ∧ b = 0 then 1 else if a = b then 0 else 1/4

theorem indefinite_trace_one : Matrix.trace indefiniteControl = 1 := by
  norm_num [Matrix.trace, Fin.sum_univ_two, indefiniteControl]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem negative_filter_event :
    bornFinal (filterChoi 0) flipChoi selectedEffect
      (switch WitnessModel.target indefiniteControl) = -(15/676 : ℂ) := by
  norm_num [bornFinal, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, labTest, filterChoi, flipChoi, sourceChoi_entry,
    filterK, flip, selectedEffect, Matrix.kroneckerMap_apply, sectorDensity,
    Matrix.diagonal_apply, WitnessModel.control_entry, switch_entry,
    amplitude, gamma, WitnessModel.target, indefiniteControl, splitWire, attach,
    Matrix.submatrix_apply, map_ofNat]

end SixBirdsQGGR.Process.FilterControl
