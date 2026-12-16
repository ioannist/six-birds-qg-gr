import SixBirdsQGGR.Entropy.DiagonalCurve
import SixBirdsQGGR.Tensors.Q5Curve

/-! The original exponential flat-spectrum control. Its three probabilities
move with the original rates, while the actual normalized density's intrinsic
entropy derivative is exactly zero. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5.Control

def flatWeight (t : ℝ) (i : Fin 3) : ℝ := Real.exp (2*Curve.rate i*t)
def flatPartition (t : ℝ) : ℝ := ∑ i,flatWeight t i
def flatProbability (t : ℝ) (i : Fin 3) : ℝ := flatWeight t i/flatPartition t

theorem flatPartition_pos (t : ℝ) : 0<flatPartition t :=
  Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem flatProbability_pos (t : ℝ) (i : Fin 3) : 0<flatProbability t i :=
  div_pos (Real.exp_pos _) (flatPartition_pos t)

theorem flatProbability_sum (t : ℝ) : ∑ i,flatProbability t i=1 := by
  unfold flatProbability
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (flatPartition_pos t))

def flatState (t : ℝ) : Density (Fin 3) :=
  Density.diagonal (flatProbability t) (fun i => (flatProbability_pos t i).le) (flatProbability_sum t)

theorem flatProbability_zero (i : Fin 3) : flatProbability 0 i=1/3 := by
  norm_num [flatProbability,flatWeight,flatPartition,Fin.sum_univ_succ]

theorem flatWeight_hasDerivAt_zero (i : Fin 3) :
    HasDerivAt (fun t => flatWeight t i) (2*Curve.rate i) 0 := by
  simpa only [flatWeight,id_eq,mul_zero,Real.exp_zero,one_mul,mul_one] using
    ((hasDerivAt_id (0:ℝ)).const_mul (2*Curve.rate i)).exp

theorem flatPartition_hasDerivAt_zero : HasDerivAt flatPartition (7/200) 0 := by
  have h := HasDerivAt.fun_sum (fun i (_ : i∈(Finset.univ : Finset (Fin 3))) => flatWeight_hasDerivAt_zero i)
  convert h using 1
  norm_num [Curve.rate,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

def flatTangent : Fin 3 → ℝ := ![11/1800,-19/1800,8/1800]

theorem flatProbability_hasDerivAt_zero (i : Fin 3) :
    HasDerivAt (fun t => flatProbability t i) (flatTangent i) 0 := by
  have h := (flatWeight_hasDerivAt_zero i).div flatPartition_hasDerivAt_zero
    (ne_of_gt (flatPartition_pos 0))
  convert h using 1
  fin_cases i <;> norm_num [flatTangent,flatWeight,flatPartition,Curve.rate,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

theorem flatTangent_sum : ∑ i,flatTangent i=0 := by
  norm_num [flatTangent,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

theorem flatTangent_nonzero : flatTangent≠0 := by
  intro h
  have hh := congrFun h 0
  norm_num [flatTangent] at hh

theorem flatState_posDef (t : ℝ) : (flatState t).matrix.PosDef :=
  Matrix.posDef_diagonal_iff.mpr (fun i => Complex.zero_lt_real.mpr (flatProbability_pos t i))

theorem flatState_entropy_hasDerivAt_zero :
    HasDerivAt (fun t => vonNeumannEntropy (flatState t).matrix) 0 0 := by
  have h := diagonal_entropy_hasDerivAt flatProbability flatTangent 0 flatProbability_hasDerivAt_zero
    (fun i => ne_of_gt (flatProbability_pos 0 i)) (Filter.Eventually.of_forall flatProbability_sum)
  have hs : (-∑ i,flatTangent i*Real.log (flatProbability 0 i))=0 := by
    simp only [flatProbability_zero,← Finset.sum_mul,flatTangent_sum,zero_mul,neg_zero]
  rw [hs] at h
  exact h

theorem flatState_probability_motion :
    deriv (fun t => flatProbability t 0) 0=11/1800 ∧
      deriv (fun t => vonNeumannEntropy (flatState t).matrix) 0=0 := by
  exact ⟨(flatProbability_hasDerivAt_zero 0).deriv,flatState_entropy_hasDerivAt_zero.deriv⟩

end SixBirdsQGGR.Q5.Control
