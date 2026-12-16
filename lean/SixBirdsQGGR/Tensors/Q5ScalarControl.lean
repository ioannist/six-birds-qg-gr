import SixBirdsQGGR.Tensors.Q5FilterControl
import SixBirdsQGGR.Tensors.Q5Controls
import SixBirdsQGGR.Foundation.Frobenius

/-! The original scalar wedge curve. Ordinary-trace normalization cancels
its changing Gram. The source value 2 concerns the unsquared coefficient;
the full squared Frobenius defect has derivative zero at the identity. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5.Control

def scalarWedge (t : ℝ) : CMatrix (Fin 2) (Fin 2) := (1+t) • 1
def scalarRaw (t : ℝ) : CMatrix (Fin 2) (Fin 2) :=
  scalarWedge t*referenceState.matrix*(scalarWedge t)ᴴ
def scalarNormalized (t : ℝ) : CMatrix (Fin 2) (Fin 2) :=
  (Matrix.trace (scalarRaw t)).re⁻¹ • scalarRaw t
def scalarDefectCoefficient (t : ℝ) : ℝ := (1+t)^2-1

theorem scalarWedge_gram (t : ℝ) :
    (scalarWedge t)ᴴ*scalarWedge t=(1+t)^2 • (1 : CMatrix (Fin 2) (Fin 2)) := by
  simpa only [scalarWedge,pow_two] using
    rescaled_wedge_gram (1 : CMatrix (Fin 2) (Fin 2)) (by simp [IsEncoding]) (1+t)

theorem scalarRaw_eq (t : ℝ) : scalarRaw t=(1+t)^2 • referenceState.matrix := by
  simp [scalarRaw,scalarWedge,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,pow_two]

theorem scalarRaw_positive (t : ℝ) : (scalarRaw t).PosSemidef :=
  referenceState.positive.mul_mul_conjTranspose_same (scalarWedge t)

theorem scalarRaw_trace (t : ℝ) : Matrix.trace (scalarRaw t)=((1+t)^2:ℝ) := by
  simp [scalarRaw_eq,Matrix.trace_smul,referenceState.trace_one,Complex.real_smul]

theorem scalarRaw_trace_pos (t : ℝ) (ht : t≠-1) : 0<(Matrix.trace (scalarRaw t)).re := by
  rw [scalarRaw_trace,Complex.ofReal_re]
  exact sq_pos_of_ne_zero (by intro h; apply ht; linarith)

theorem scalarNormalized_eq (t : ℝ) (ht : t≠-1) : scalarNormalized t=referenceState.matrix := by
  unfold scalarNormalized
  rw [scalarRaw_trace,Complex.ofReal_re,scalarRaw_eq,smul_smul]
  have hn : (1+t)^2≠0 := pow_ne_zero _ (by intro h; apply ht; linarith)
  rw [inv_mul_cancel₀ hn,one_smul]

theorem scalar_normalized_density_return (t : ℝ) (ht : t≠-1) :
    (Density.normalize (scalarRaw t) (scalarRaw_positive t) (scalarRaw_trace_pos t ht)).matrix=
      referenceState.matrix := scalarNormalized_eq t ht

theorem scalarNormalized_eventually : scalarNormalized =ᶠ[𝓝 0] fun _ => referenceState.matrix := by
  have h : ∀ᶠ t : ℝ in 𝓝 0,t≠-1 := IsOpen.mem_nhds isOpen_ne (by norm_num)
  filter_upwards [h] with t ht using scalarNormalized_eq t ht

theorem scalarNormalized_hasDerivAt_zero : HasDerivAt scalarNormalized 0 0 :=
  (hasDerivAt_const (0:ℝ) referenceState.matrix).congr_of_eventuallyEq scalarNormalized_eventually

theorem scalarNormalized_entropy_hasDerivAt_zero :
    HasDerivAt (fun t => vonNeumannEntropy (scalarNormalized t)) 0 0 := by
  apply (hasDerivAt_const (0:ℝ) (vonNeumannEntropy referenceState.matrix)).congr_of_eventuallyEq
  exact scalarNormalized_eventually.fun_comp vonNeumannEntropy

theorem scalarDefectCoefficient_hasDerivAt_zero : HasDerivAt scalarDefectCoefficient 2 0 := by
  have h := (((hasDerivAt_id (0:ℝ)).const_add 1).pow 2).sub_const 1
  convert h using 1 <;> norm_num [scalarDefectCoefficient]

theorem scalarWedge_gram_entry_derivative :
    HasDerivAt (fun t => (((scalarWedge t)ᴴ*scalarWedge t) 0 0).re) 2 0 := by
  have h := (((hasDerivAt_id (0:ℝ)).const_add 1).pow 2)
  simpa [scalarWedge_gram,Matrix.smul_apply,Complex.smul_re,pow_two,
    Complex.mul_re,Complex.add_re,Complex.add_im] using h

theorem scalarWedge_defect_frobenius (t : ℝ) :
    frobeniusSq ((scalarWedge t)ᴴ*scalarWedge t-1)=2*(scalarDefectCoefficient t)^2 := by
  rw [scalarWedge_gram]
  norm_num [frobeniusSq,scalarDefectCoefficient,Fin.sum_univ_succ,Matrix.sub_apply,
    Matrix.smul_apply,Complex.normSq_apply,Complex.smul_re,Complex.smul_im,pow_two,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem scalarWedge_defect_frobenius_hasDerivAt_zero :
    HasDerivAt (fun t => frobeniusSq ((scalarWedge t)ᴴ*scalarWedge t-1)) 0 0 := by
  have h := (scalarDefectCoefficient_hasDerivAt_zero.pow 2).const_mul 2
  simpa [scalarWedge_defect_frobenius,scalarDefectCoefficient] using h

end SixBirdsQGGR.Q5.Control
