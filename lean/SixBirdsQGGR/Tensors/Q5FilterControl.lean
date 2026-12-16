import SixBirdsQGGR.Entropy.DiagonalCurve
import SixBirdsQGGR.Entropy.Scaling

/-! The original interior filter on diag(3/4,1/4), including its actual
normalized matrix and intrinsic entropy response. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5.Control

def referenceProbability : Fin 2 → ℝ := ![3/4,1/4]

def referenceState : Density (Fin 2) := Density.diagonal referenceProbability
  (by intro i; fin_cases i <;> norm_num [referenceProbability])
  (by norm_num [referenceProbability,Fin.sum_univ_succ])

def filterWeight (t : ℝ) : Fin 2 → ℝ := ![3/4,(1/4)*(1+t)^2]
def filterPartition (t : ℝ) : ℝ := 3/4+(1/4)*(1+t)^2
def filterProbability (t : ℝ) (i : Fin 2) : ℝ := filterWeight t i/filterPartition t

theorem filterPartition_pos (t : ℝ) : 0<filterPartition t := by
  unfold filterPartition
  positivity

theorem filterWeight_nonneg (t : ℝ) (i : Fin 2) : 0≤filterWeight t i := by
  fin_cases i
  · norm_num [filterWeight]
  · change 0≤(1/4:ℝ)*(1+t)^2
    positivity

theorem filterProbability_nonneg (t : ℝ) (i : Fin 2) : 0≤filterProbability t i :=
  div_nonneg (filterWeight_nonneg t i) (filterPartition_pos t).le

theorem filterProbability_sum (t : ℝ) : ∑ i,filterProbability t i=1 := by
  unfold filterProbability
  rw [← Finset.sum_div]
  have hs : ∑ i,filterWeight t i=filterPartition t := by
    simp [filterWeight,filterPartition,Fin.sum_univ_succ]
  rw [hs,div_self (ne_of_gt (filterPartition_pos t))]

def filterState (t : ℝ) : Density (Fin 2) := Density.diagonal (filterProbability t)
  (filterProbability_nonneg t) (filterProbability_sum t)

def filterOperator (t : ℝ) : CMatrix (Fin 2) (Fin 2) :=
  Matrix.diagonal ![1,((1+t:ℝ):ℂ)]

def filterRaw (t : ℝ) : CMatrix (Fin 2) (Fin 2) :=
  filterOperator t*referenceState.matrix*(filterOperator t)ᴴ

theorem filterRaw_diagonal (t : ℝ) :
    filterRaw t=Matrix.diagonal (fun i => (filterWeight t i:ℂ)) := by
  change Matrix.diagonal ![1,((1+t:ℝ):ℂ)] *
    Matrix.diagonal (fun i => (referenceProbability i:ℂ)) *
    (Matrix.diagonal ![1,((1+t:ℝ):ℂ)])ᴴ = _
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  fin_cases i <;> norm_num [referenceProbability,filterWeight,Complex.conj_ofReal] <;> push_cast <;> ring

theorem filterRaw_positive (t : ℝ) : (filterRaw t).PosSemidef :=
  referenceState.positive.mul_mul_conjTranspose_same (filterOperator t)

theorem filterRaw_trace (t : ℝ) : Matrix.trace (filterRaw t)=(filterPartition t:ℂ) := by
  rw [filterRaw_diagonal,Matrix.trace_diagonal,← Complex.ofReal_sum]
  congr 1
  simp [filterWeight,filterPartition,Fin.sum_univ_succ]

theorem filterRaw_trace_pos (t : ℝ) : 0<(Matrix.trace (filterRaw t)).re := by
  simpa only [filterRaw_trace,Complex.ofReal_re] using filterPartition_pos t

theorem filterState_normalized (t : ℝ) :
    (Density.normalize (filterRaw t) (filterRaw_positive t) (filterRaw_trace_pos t)).matrix=
      (filterState t).matrix := by
  change (Matrix.trace (filterRaw t)).re⁻¹ • filterRaw t =
    Matrix.diagonal (fun i => (filterProbability t i:ℂ))
  rw [filterRaw_trace,Complex.ofReal_re,filterRaw_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.diagonal_apply,filterProbability,Complex.real_smul,div_eq_mul_inv,mul_comm]
  · simp [Matrix.diagonal_apply,h]

theorem filterProbability_zero (i : Fin 2) : filterProbability 0 i=referenceProbability i := by
  fin_cases i <;> norm_num [filterProbability,filterWeight,filterPartition,referenceProbability]

theorem filterPartition_hasDerivAt_zero : HasDerivAt filterPartition (1/2) 0 := by
  have h := (((hasDerivAt_id (0:ℝ)).const_add 1).pow 2).const_mul (1/4)
  convert h.const_add (3/4) using 1 <;> norm_num [filterPartition]

def filterTangent : Fin 2 → ℝ := ![-3/8,3/8]

theorem filterProbability_hasDerivAt_zero (i : Fin 2) :
    HasDerivAt (fun t => filterProbability t i) (filterTangent i) 0 := by
  have hw : HasDerivAt (fun t => filterWeight t i) (if i=0 then 0 else 1/2) 0 := by
    fin_cases i
    · simpa [filterWeight] using hasDerivAt_const (0:ℝ) (3/4:ℝ)
    · have h := (((hasDerivAt_id (0:ℝ)).const_add 1).pow 2).const_mul (1/4)
      convert h using 1 <;> norm_num [filterWeight]
  have h := hw.div filterPartition_hasDerivAt_zero (ne_of_gt (filterPartition_pos 0))
  convert h using 1
  fin_cases i <;> norm_num [filterTangent,filterWeight,filterPartition]

theorem filterState_entropy_hasDerivAt_zero :
    HasDerivAt (fun t => vonNeumannEntropy (filterState t).matrix) (3*Real.log 3/8) 0 := by
  have h := diagonal_entropy_hasDerivAt filterProbability filterTangent 0
    filterProbability_hasDerivAt_zero
    (by intro i; rw [filterProbability_zero]; fin_cases i <;> norm_num [referenceProbability])
    (Filter.Eventually.of_forall filterProbability_sum)
  have hl : Real.log (3/4:ℝ)-Real.log (1/4:ℝ)=Real.log 3 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have he : (-∑ i,filterTangent i*Real.log (filterProbability 0 i))=3*Real.log 3/8 := by
    simp only [filterProbability_zero]
    norm_num [filterTangent,referenceProbability,Fin.sum_univ_succ]
    nlinarith [hl]
  rw [he] at h
  exact h

end SixBirdsQGGR.Q5.Control
