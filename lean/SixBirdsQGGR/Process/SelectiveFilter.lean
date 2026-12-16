import SixBirdsQGGR.Process.FilterControl
import SixBirdsQGGR.Foundation.KrausAmplification

/-! Universal represented diagonal filters on the trusted lab qubit.
Admissibility bounds lab amplitudes; it postulates no geometry state cone.
Operational availability/return for an independent behaviour carrier remains a
separate L0 obligation. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Kronecker
namespace SixBirdsQGGR.Process.SelectiveFilter

abbrev Amplitudes := Qubit → ℂ

def Admissible (a : Amplitudes) : Prop := ∀ i, Complex.normSq (a i) ≤ 1

def complementAmplitude (a : Amplitudes) (i : Qubit) : ℂ :=
  (Real.sqrt (1-Complex.normSq (a i)) : ℂ)

def operator (a : Amplitudes) (o : Qubit) : CMatrix Qubit Qubit :=
  Matrix.diagonal (if o=0 then a else complementAmplitude a)

def outcome (a : Amplitudes) (o : Qubit) : Choi :=
  sourceChoi (fun _ : Unit => operator a o)

def selectedChoi (a : Amplitudes) : Choi :=
  sourceChoi (fun _ : Unit => Matrix.diagonal a)

theorem selected_outcome (a : Amplitudes) : outcome a 0 = selectedChoi a := by
  simp only [outcome,operator,ite_true,selectedChoi]

theorem amplitude_balance (a : Amplitudes) (ha : Admissible a) (i : Qubit) :
    star (a i) * a i + star (complementAmplitude a i) * complementAmplitude a i = 1 := by
  have hc : star (a i) * a i = (Complex.normSq (a i) : ℂ) := by
    simpa only [Complex.star_def,mul_comm] using Complex.mul_conj (a i)
  have hs := congrArg Complex.ofReal (Real.mul_self_sqrt (sub_nonneg.mpr (ha i)))
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one] at hs
  rw [hc]
  simp only [complementAmplitude,Complex.star_def,Complex.conj_ofReal]
  rw [hs]
  ring

theorem complete (a : Amplitudes) (ha : Admissible a) :
    (∑ o : Qubit, (operator a o).conjTranspose * operator a o) = 1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simpa [operator,Fin.sum_univ_two,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply] using amplitude_balance a ha i
  · simp [operator,Fin.sum_univ_two,h]

theorem outcome_positive (a : Amplitudes) (o : Qubit) : (outcome a o).PosSemidef :=
  sourceChoi_positive _

theorem total_choi (a : Amplitudes) : (∑ o : Qubit, outcome a o) = sourceChoi (operator a) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [outcome,sourceChoi_entry,Matrix.sum_apply]

theorem total_tp (a : Amplitudes) (ha : Admissible a) : ChoiTP (∑ o : Qubit, outcome a o) := by
  rw [total_choi]
  exact sourceChoi_qubit_tp _ (complete a ha)

def operation (a : Amplitudes) (o : Qubit) := krausMap (fun _ : Unit => operator a o)

theorem operation_choi (a : Amplitudes) (o : Qubit) :
    choiFromMap (operation a o) = outcome a o := by
  exact (sourceChoi_krausMap _).symm

theorem operation_completely_positive {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : Amplitudes) (o : Qubit) (M : CMatrix (Qubit × κ) (Qubit × κ)) (hM : M.PosSemidef) :
    (matrixAmplification (operation a o) M).PosSemidef :=
  matrixAmplification_kraus_positive _ M hM

theorem operation_total_trace (a : Amplitudes) (ha : Admissible a) (M : CMatrix Qubit Qubit) :
    Matrix.trace (∑ o : Qubit, operation a o M) = Matrix.trace M := by
  simpa only [operation,krausMap,Fintype.sum_unique] using trace_krausMap (operator a) (complete a ha) M

end SixBirdsQGGR.Process.SelectiveFilter
