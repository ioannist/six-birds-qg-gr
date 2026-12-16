import SixBirdsQGGR.Entropy.Klein
import SixBirdsQGGR.Entropy.LogContinuity

/-! First variation of the actual CFC von Neumann entropy. The finite
Klein inequalities and operator-variable log continuity give a full Fréchet
derivative on self-adjoint matrices, with no eigenbasis differentiation. -/

noncomputable section
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology Asymptotics

namespace SixBirdsQGGR.EntropyVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def matrixRealTrace : CMatrix ι ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (Matrix.trace A).re
    map_add' := by intro A B; simp
    map_smul' := by intro c A; simp }

def selfAdjointCoe : SelfAdjointMatrix ι →L[ℝ] CMatrix ι ι :=
  LinearMap.mkContinuous {
    toFun := Subtype.val
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } 1 (by intro A; simp)

def entropySlope (A : CMatrix ι ι) : SelfAdjointMatrix ι →L[ℝ] ℝ :=
  -((matrixRealTrace (ι := ι)).comp
      (((ContinuousLinearMap.mul ℝ (CMatrix ι ι)).flip (supportedLog A)).comp selfAdjointCoe)) -
    (matrixRealTrace (ι := ι)).comp selfAdjointCoe

theorem entropySlope_apply (A : CMatrix ι ι) (H : SelfAdjointMatrix ι) :
    entropySlope A H = -(Matrix.trace ((H : CMatrix ι ι)*supportedLog A)).re-
      (Matrix.trace (H : CMatrix ι ι)).re := rfl

theorem trace_pair_bound (X Y : CMatrix ι ι) :
    |(Matrix.trace (X*Y)).re| ≤ ‖matrixRealTrace (ι := ι)‖*‖X‖*‖Y‖ := by
  change ‖matrixRealTrace (X*Y)‖ ≤ _
  exact ((matrixRealTrace (ι := ι)).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (norm_mul_le X Y) (norm_nonneg (matrixRealTrace (ι := ι)))).trans_eq
      (mul_assoc _ _ _).symm)

/-- An actual finite increment estimate, before taking any derivative. -/
theorem entropy_remainder_bound (A B : CMatrix ι ι) (hA : A.PosDef) (hB : B.PosDef) :
    |vonNeumannEntropy B-vonNeumannEntropy A+
      (Matrix.trace ((B-A)*supportedLog A)).re+(Matrix.trace (B-A)).re| ≤
        |(Matrix.trace ((B-A)*(supportedLog B-supportedLog A))).re| := by
  have hBA := klein B A hB.posSemidef hA
  have hAB := klein A B hA.posSemidef hB
  rw [vonNeumannEntropy_supportedLog B hB.1,vonNeumannEntropy_supportedLog A hA.1]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hn : -(Matrix.trace (B*supportedLog B)).re+
      (Matrix.trace (A*supportedLog A)).re+
      ((Matrix.trace (B*supportedLog A)).re-(Matrix.trace (A*supportedLog A)).re)+
      ((Matrix.trace B).re-(Matrix.trace A).re) ≤ 0 := by linarith
  rw [abs_of_nonpos (by linarith [hn])]
  exact le_trans (by linarith [hAB]) (le_abs_self _)

/-- Full Fréchet differentiation on the real space of all self-adjoint matrices.
The `-Tr H` term is retained until a normalized tangent is supplied. -/
theorem entropy_hasFDerivAt (A : SelfAdjointMatrix ι)
    (hA : (A : CMatrix ι ι).PosDef) :
    HasFDerivAt (fun B : SelfAdjointMatrix ι => vonNeumannEntropy (B : CMatrix ι ι))
      (entropySlope (A : CMatrix ι ι)) A := by
  rw [HasFDerivAt,hasFDerivAtFilter_iff_isLittleO]
  apply IsLittleO.of_bound
  intro ε hε
  let C := ‖matrixRealTrace (ι := ι)‖
  have hC : 0 ≤ C := norm_nonneg (matrixRealTrace (ι := ι))
  have hδ : 0 < ε/(C+1) := div_pos hε (by positivity)
  have hc := (supportedLog_continuousAt A hA).sub_const (supportedLog (A : CMatrix ι ι))
  have he : ∀ᶠ B : SelfAdjointMatrix ι in 𝓝 A,
      ‖supportedLog (B : CMatrix ι ι)-supportedLog (A : CMatrix ι ι)‖ < ε/(C+1) := by
    exact hc.norm.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [he,positiveCone_open.mem_nhds hA] with B hB hpos
  have hr := entropy_remainder_bound (A : CMatrix ι ι) (B : CMatrix ι ι) hA hpos
  have ht := trace_pair_bound ((B : CMatrix ι ι)-(A : CMatrix ι ι))
    (supportedLog (B : CMatrix ι ι)-supportedLog (A : CMatrix ι ι))
  have heC : C*‖supportedLog (B : CMatrix ι ι)-supportedLog (A : CMatrix ι ι)‖ ≤ ε := by
    have h := (lt_div_iff₀ (show 0 < C+1 by positivity)).mp hB
    nlinarith [norm_nonneg
      (supportedLog (B : CMatrix ι ι)-supportedLog (A : CMatrix ι ι))]
  have hsub := (selfAdjointCoe (ι := ι)).map_sub B A
  change ((B-A : SelfAdjointMatrix ι) : CMatrix ι ι)=
    (B : CMatrix ι ι)-(A : CMatrix ι ι) at hsub
  change |vonNeumannEntropy (B : CMatrix ι ι)-vonNeumannEntropy (A : CMatrix ι ι)-
    entropySlope (A : CMatrix ι ι) (B-A)| ≤ ε*‖B-A‖
  rw [entropySlope_apply]
  have hr' : |vonNeumannEntropy (B : CMatrix ι ι)-vonNeumannEntropy (A : CMatrix ι ι)-
      (-(Matrix.trace (((B-A : SelfAdjointMatrix ι) : CMatrix ι ι)*
        supportedLog (A : CMatrix ι ι))).re-
          (Matrix.trace ((B-A : SelfAdjointMatrix ι) : CMatrix ι ι)).re)| ≤
      |(Matrix.trace (((B : CMatrix ι ι)-(A : CMatrix ι ι))*
        (supportedLog (B : CMatrix ι ι)-supportedLog (A : CMatrix ι ι)))).re| := by
    rw [hsub]
    convert hr using 1 <;> congr 1 <;> ring
  rw [← hsub] at ht
  exact hr'.trans (ht.trans (by
    change C*‖B-A‖*‖supportedLog (B : CMatrix ι ι)-supportedLog (A : CMatrix ι ι)‖ ≤ _
    nlinarith [norm_nonneg (B-A)]))

/-- Every differentiable self-adjoint family has the unnormalized trace derivative. -/
theorem entropy_hasDerivAt (ρ : ℝ → SelfAdjointMatrix ι) (H : SelfAdjointMatrix ι)
    (t : ℝ) (hρ : HasDerivAt ρ H t) (hpos : (ρ t : CMatrix ι ι).PosDef) :
    HasDerivAt (fun s => vonNeumannEntropy (ρ s : CMatrix ι ι))
      (-(Matrix.trace ((H : CMatrix ι ι)*supportedLog (ρ t : CMatrix ι ι))).re-
        (Matrix.trace (H : CMatrix ι ι)).re) t := by
  simpa only [entropySlope_apply,Function.comp_def] using
    (entropy_hasFDerivAt (ρ t) hpos).comp_hasDerivAt t hρ

theorem entropy_hasDerivAt_trace_zero (ρ : ℝ → SelfAdjointMatrix ι)
    (H : SelfAdjointMatrix ι) (t : ℝ) (hρ : HasDerivAt ρ H t)
    (hpos : (ρ t : CMatrix ι ι).PosDef) (htr : Matrix.trace (H : CMatrix ι ι)=0) :
    HasDerivAt (fun s => vonNeumannEntropy (ρ s : CMatrix ι ι))
      (-(Matrix.trace ((H : CMatrix ι ι)*supportedLog (ρ t : CMatrix ι ι))).re) t := by
  simpa [htr] using entropy_hasDerivAt ρ H t hρ hpos

end SixBirdsQGGR.EntropyVariation
