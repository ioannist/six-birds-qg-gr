import SixBirdsQGGR.Process.LocalFrame
import SixBirdsQGGR.Foundation.KrausAmplification

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.LocalFrame

/-- Two copies of each row give an exact rational Kraus factor, with the
input-before-output source Choi convention. -/
def rowKraus (Q : Choi) : (Local × Qubit) → CMatrix Qubit Qubit :=
  fun r x a => Q r.1 (a,x) / 2

 theorem sourceChoi_rowKraus (Q : Choi) :
    sourceChoi (rowKraus Q) = (1/2 : ℂ) • (Q.conjTranspose * Q) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [sourceChoi_entry, rowKraus, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [star_div₀, star_ofNat]
  ring

 def branch (r : Setting) (o : Qubit) : Choi := if o=0 then projector r else 1-projector r
 def instrument (r : Setting) (o : Qubit) : Choi := (1/2 : ℂ) • branch r o
 def instrumentKraus (r : Setting) (o : Qubit) := rowKraus (branch r o)
 def finalEffect (r : Setting) (o : Qubit) : Choi :=
  if o=0 then (1/2 : ℂ) • projector r else 1-(1/2 : ℂ) • projector r

 theorem branch_positive (r : Setting) (o : Qubit) : (branch r o).PosSemidef := by
  by_cases h : o=0
  · simpa [branch,h] using projector_positive r
  · simpa [branch,h] using complement_positive r

 theorem branch_square (r : Setting) (o : Qubit) : branch r o * branch r o = branch r o := by
  by_cases h : o=0
  · simpa [branch,h] using projector_square r
  · simp only [branch,h,ite_false]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,projector_square]
    abel

 theorem instrument_kraus_return (r : Setting) (o : Qubit) :
    sourceChoi (instrumentKraus r o) = instrument r o := by
  rw [instrumentKraus,sourceChoi_rowKraus,(branch_positive r o).isHermitian.eq,branch_square]
  rfl

 theorem instrument_positive (r : Setting) (o : Qubit) : (instrument r o).PosSemidef := by
  rw [← instrument_kraus_return]
  exact sourceChoi_positive _

 theorem instrument_total (r : Setting) : ∑ o : Qubit, instrument r o = (1/2 : ℂ) • (1 : Choi) := by
  rw [Fin.sum_univ_two]
  simp only [instrument,branch,ite_true,show (1 : Qubit) ≠ 0 by decide,ite_false]
  module

 theorem instrument_total_tp (r : Setting) : ChoiTP (∑ o : Qubit, instrument r o) := by
  rw [instrument_total]
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_two,Matrix.one_apply]

/-- Completeness of the actual Kraus operators, not just a PSD Choi assertion. -/
 theorem instrument_kraus_complete (r : Setting) :
    (∑ o : Qubit, ∑ k : Local × Qubit,
      (instrumentKraus r o k).conjTranspose * instrumentKraus r o k) = 1 := by
  ext a b
  have h := instrument_total_tp r a b
  simp only [Matrix.sum_apply] at h
  rw [Finset.sum_comm] at h
  simp only [← instrument_kraus_return,sourceChoi_partialTrace] at h
  simpa only [Matrix.sum_apply,Matrix.one_apply] using h

/-- The implemented outcome map on the declared qubit, with its actual finite Kraus family. -/
def operation (r : Setting) (o : Qubit) := krausMap (instrumentKraus r o)

theorem operation_choi (r : Setting) (o : Qubit) :
    choiFromMap (operation r o) = instrument r o := by
  rw [operation, ← sourceChoi_krausMap, instrument_kraus_return]

/-- Complete positivity includes every finite ancillary carrier. -/
theorem operation_completely_positive {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : Setting) (o : Qubit) (M : CMatrix (Qubit × κ) (Qubit × κ))
    (hM : M.PosSemidef) : (matrixAmplification (operation r o) M).PosSemidef :=
  matrixAmplification_kraus_positive _ M hM

theorem operation_total_trace (r : Setting) (M : CMatrix Qubit Qubit) :
    Matrix.trace (∑ o : Qubit, operation r o M) = Matrix.trace M := by
  have hK : (∑ k : Qubit × (Local × Qubit),
      (instrumentKraus r k.1 k.2).conjTranspose * instrumentKraus r k.1 k.2) = 1 := by
    rw [Fintype.sum_prod_type]
    exact instrument_kraus_complete r
  simpa only [operation, krausMap, Fintype.sum_prod_type] using
    trace_krausMap (fun k : Qubit × (Local × Qubit) => instrumentKraus r k.1 k.2) hK M

 theorem final_positive (r : Setting) (o : Qubit) : (finalEffect r o).PosSemidef := by
  by_cases h : o=0
  · simp only [finalEffect,h,ite_true]
    exact (projector_positive r).smul (by norm_num [Complex.nonneg_iff])
  · have he : 1-(1/2 : ℂ) • projector r =
        (1-projector r) + (1/2 : ℂ) • projector r := by module
    rw [finalEffect,if_neg h,he]
    exact (complement_positive r).add ((projector_positive r).smul (by norm_num [Complex.nonneg_iff]))

 theorem final_complete (r : Setting) : ∑ o : Qubit, finalEffect r o = 1 := by
  rw [Fin.sum_univ_two]
  simp only [finalEffect,ite_true,show (1 : Qubit) ≠ 0 by decide,ite_false]
  abel

end SixBirdsQGGR.Process.LocalFrame
