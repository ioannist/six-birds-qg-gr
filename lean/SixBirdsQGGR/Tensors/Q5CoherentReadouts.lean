import SixBirdsQGGR.Tensors.Q5CoherentRegions
import SixBirdsQGGR.Tensors.Q5Convolution
import SixBirdsQGGR.Tensors.Q5FlatCapacity

/-! Original physical density/entropy returns for all six coherent Q5 masks,
including proper 81-dimensional supports and the actual rational curve. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open Filter Topology
namespace SixBirdsQGGR.Q5

def coherentA (s : Equiv.Perm (Fin 3)) (t : ℝ) : CMatrix PairCopy (Fin 3) :=
  pairColumns (fun e => complexAmplitude t (s e))

def coherentC (s : Equiv.Perm (Fin 3)) (t : ℝ) : CMatrix PairCopy (Fin 3) :=
  parityColumns (fun e => complexAmplitude t (s e))

theorem coherentC_isometry (s : Equiv.Perm (Fin 3)) (t : ℝ) : IsEncoding (coherentC s t) :=
  parityColumns_isometry _ (complexAmplitude_normalized t (s 2))

theorem pairGramWeight_curve (s : Equiv.Perm (Fin 3)) (t : ℝ) (h : Fin 3) :
    pairGramWeight (fun e => complexAmplitude t (s e)) h=
      (Curve.convolution (s 0) (s 1) t h : ℂ) := by
  simp [pairGramWeight,Curve.convolution,complexAmplitude,Curve.probability,
    Complex.ofReal_sum,Complex.star_def,pow_two]

theorem coherentA_gram (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    (coherentA s t)ᴴ*coherentA s t=
      Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ)) := by
  rw [coherentA,pairColumns_gram]
  congr 1
  funext h
  exact pairGramWeight_curve s t h

theorem coherent_curve_reduction (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    (regionalState (coherentRegion s) t).marginalRight.matrix=coherentA s t*(coherentA s t)ᴴ := by
  rw [regionalState_reduction,coherent_reduction _ _ (complexAmplitude_normalized t)]
  rfl

theorem coherentComplement_curve_reduction (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    (regionalState (coherentComplement s) t).marginalRight.matrix=
      coherentC s t*Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ))*(coherentC s t)ᴴ := by
  rw [regionalState_reduction,coherentComplement_reduction]
  have hg : pairGramWeight (fun e => complexAmplitude t (s e))=
      fun h => (Curve.convolution (s 0) (s 1) t h : ℂ) := funext (pairGramWeight_curve s t)
  rw [hg]
  rfl

theorem coherent_curve_entropy (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    vonNeumannEntropy (regionalState (coherentRegion s) t).marginalRight.matrix=
      ∑ h,Real.negMulLog (Curve.convolution (s 0) (s 1) t h) := by
  rw [coherent_curve_reduction]
  exact orthogonal_block_entropy _ _ (coherentA_gram s t)

theorem coherentComplement_curve_entropy (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    vonNeumannEntropy (regionalState (coherentComplement s) t).marginalRight.matrix=
      ∑ h,Real.negMulLog (Curve.convolution (s 0) (s 1) t h) := by
  rw [coherentComplement_curve_reduction,vonNeumannEntropy_isometry _ (coherentC_isometry s t) _
    (by simp [Matrix.IsHermitian,Complex.star_def]),vonNeumannEntropy_diagonal]
  simp [Real.negMulLog,Finset.sum_neg_distrib]

theorem sixCoherent_curve_entropy (j : Fin 3) (opposite : Bool) (t : ℝ) :
    vonNeumannEntropy (regionalState (sixCoherentRegion j opposite) t).marginalRight.matrix=
      ∑ h,Real.negMulLog (Curve.convolution ((pairPermutation j) 0) ((pairPermutation j) 1) t h) := by
  cases opposite
  · exact coherent_curve_entropy _ t
  · exact coherentComplement_curve_entropy _ t

theorem sixCoherent_curve_charpoly (j : Fin 3) (opposite : Bool) (t : ℝ) :
    (regionalState (sixCoherentRegion j opposite) t).marginalRight.matrix.charpoly=
      Polynomial.X^78*∏ h,(Polynomial.X-Polynomial.C
        (Curve.convolution ((pairPermutation j) 0) ((pairPermutation j) 1) t h : ℂ)) := by
  rw [regionalState_reduction]
  cases opposite
  · rw [show sixCoherentRegion j false=coherentRegion (pairPermutation j) from rfl,
      coherent_charpoly _ _ (complexAmplitude_normalized t)]
    simp only [pairGramWeight_curve]
  · rw [show sixCoherentRegion j true=coherentComplement (pairPermutation j) from rfl,
      coherentComplement_charpoly _ _ (complexAmplitude_normalized t)]
    simp only [pairGramWeight_curve]

theorem sixCoherent_entropy_hasDerivAt_unit (j : Fin 3) (opposite : Bool) (t : ℝ) (ht : |t|<1) :
    HasDerivAt (fun u => vonNeumannEntropy (regionalState (sixCoherentRegion j opposite) u).marginalRight.matrix)
      (Curve.convolutionEntropySlope ((pairPermutation j) 0) ((pairPermutation j) 1) t) t := by
  apply (Curve.convolution_entropy_hasDerivAt_unit _ _ t ht).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (sixCoherent_curve_entropy j opposite)

/-- Calculated values, subsequently proved equal to the actual curve below. -/
def coherentProbabilityZero : Fin 3 → Fin 3 → ℝ :=
  ![![3741264/8934121,3070729/8934121,2122128/8934121],
    ![17346249/49098049,1410236/4463459,16239204/49098049],
    ![28057329/76090729,24271204/76090729,23762196/76090729]]

def coherentProbabilityDotZero : Fin 3 → Fin 3 → ℝ :=
  ![![-1503792/223353025,62208/223353025,1441584/223353025],
    ![-336933/50100050,371304/49098049,-2055483/2454902450],
    ![-32082669/3804536450,169128/76090729,23626269/3804536450]]

theorem coherentProbabilityZero_eq (j h : Fin 3) :
    Curve.convolution ((pairPermutation j) 0) ((pairPermutation j) 1) 0 h=coherentProbabilityZero j h := by
  fin_cases j <;> fin_cases h <;>
    norm_num [Curve.convolution,Curve.probability,Curve.amplitude_zero,Curve.initial,
      pairPermutation,Equiv.swap_apply_def,coherentProbabilityZero,Fin.sum_univ_succ,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Fin.sub_def,Fin.neg_def,Fin.ext_iff]

theorem coherentProbabilityDotZero_eq (j h : Fin 3) :
    Curve.convolutionDot ((pairPermutation j) 0) ((pairPermutation j) 1) 0 h=coherentProbabilityDotZero j h := by
  rw [Curve.convolutionDot_zero]
  fin_cases j <;> fin_cases h <;>
    norm_num [Curve.probabilityDot,Curve.amplitudeDot,Curve.initial,Curve.rate,
      pairPermutation,Equiv.swap_apply_def,coherentProbabilityDotZero,Fin.sum_univ_succ,
      Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Fin.sub_def,Fin.neg_def,Fin.ext_iff]

theorem entropySlope_positive_donor (q0 q1 q2 d0 d1 d2 : ℝ)
    (h1 : 0<q1) (h2 : 0<q2) (h01 : q1<q0) (h02 : q2<q0)
    (hd1 : 0<d1) (hd2 : 0<d2) (hn : d0+d1+d2=0) :
    0 < -(d0*Real.log q0+d1*Real.log q1+d2*Real.log q2) := by
  have h := add_pos (mul_pos hd1 (sub_pos.mpr (Real.log_lt_log h1 h01)))
    (mul_pos hd2 (sub_pos.mpr (Real.log_lt_log h2 h02)))
  have he : d0= -d1-d2 := by linarith
  rw [he]
  nlinarith only [h]

theorem entropySlope_positive_receiver (q0 q1 q2 d0 d1 d2 : ℝ)
    (h1 : 0<q1) (h10 : q1<q0) (h12 : q1<q2)
    (hd0 : d0<0) (hd2 : d2<0) (hn : d0+d1+d2=0) :
    0 < -(d0*Real.log q0+d1*Real.log q1+d2*Real.log q2) := by
  have h := add_pos (mul_pos (neg_pos.mpr hd0) (sub_pos.mpr (Real.log_lt_log h1 h10)))
    (mul_pos (neg_pos.mpr hd2) (sub_pos.mpr (Real.log_lt_log h1 h12)))
  have he : d1= -d0-d2 := by linarith
  rw [he]
  nlinarith only [h]

theorem coherent_entropySlope_pos (j : Fin 3) :
    0 < Curve.convolutionEntropySlope ((pairPermutation j) 0) ((pairPermutation j) 1) 0 := by
  simp only [Curve.convolutionEntropySlope,coherentProbabilityZero_eq,coherentProbabilityDotZero_eq]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← add_assoc]
  fin_cases j
  · apply entropySlope_positive_donor <;>
      norm_num [coherentProbabilityZero,coherentProbabilityDotZero,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  · apply entropySlope_positive_receiver <;>
      norm_num [coherentProbabilityZero,coherentProbabilityDotZero,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
  · apply entropySlope_positive_donor <;>
      norm_num [coherentProbabilityZero,coherentProbabilityDotZero,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

theorem sixCoherent_actual_response_pos (j : Fin 3) (opposite : Bool) :
    0 < deriv (fun t => vonNeumannEntropy (regionalState (sixCoherentRegion j opposite) t).marginalRight.matrix) 0 := by
  rw [(sixCoherent_entropy_hasDerivAt_unit j opposite 0 (by norm_num)).deriv]
  exact coherent_entropySlope_pos j

end SixBirdsQGGR.Q5
