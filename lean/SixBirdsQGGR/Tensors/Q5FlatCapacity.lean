import SixBirdsQGGR.Tensors.Q5Readouts
import SixBirdsQGGR.Tensors.Q5FourLegs

/-! Every graph capacity is the actual normalized local edge-ket entropy.
The eleven flat bonds are derived from their matrices as well. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

def flatBondState : Density (Fin 3) where
  matrix := Matrix.diagonal (fun _ => ((1/3 : ℝ) : ℂ))
  positive := Matrix.posSemidef_diagonal_iff.mpr (fun _ => Complex.zero_le_real.mpr (by norm_num))
  trace_one := by norm_num [Matrix.trace_diagonal,Fin.sum_univ_succ]

theorem flatHalf_gram : flatHalf*flatHalfᴴ=flatBondState.matrix := by
  have hc : ((Real.sqrt (3 : ℝ))⁻¹)^2=(1/3 : ℝ) := by
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤3)]
    norm_num
  ext i j
  by_cases hij : i=j
  · subst j
    simpa [flatHalf,flatBondState,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.smul_apply,Matrix.one_apply,Complex.real_smul,Complex.star_def,pow_two] using
      congrArg (fun x : ℝ => (x : ℂ)) hc
  · simp [flatHalf,flatBondState,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.smul_apply,Matrix.one_apply,hij,Ne.symm hij]

theorem flatBondState_entropy : vonNeumannEntropy flatBondState.matrix=Real.log 3 := by
  rw [flatBondState,vonNeumannEntropy_diagonal]
  norm_num [Fin.sum_univ_succ,Real.log_div]
  ring

def edgeBond (t : ℝ) : Graph.Edge → CMatrix (Fin 3) (Fin 3) :=
  ![flatHalf,flatHalf,flatHalf,flatHalf,Curve.bond t 0,Curve.bond t 1,Curve.bond t 2,
    flatHalf,flatHalf,flatHalf,flatHalf,flatHalf,flatHalf,flatHalf]

theorem quantumCapacity_actual_edge_entropy (t : ℝ) (e : Graph.Edge) :
    quantumCapacity t e=vonNeumannEntropy (edgeBond t e*(edgeBond t e)ᴴ) := by
  fin_cases e <;>
    simp [quantumCapacity,Graph.capacity,edgeBond,Matrix.cons_val_two,Matrix.tail_cons,
      Matrix.head_cons,flatHalf_gram,flatBondState_entropy,← Curve.state_gram]

end SixBirdsQGGR.Q5
