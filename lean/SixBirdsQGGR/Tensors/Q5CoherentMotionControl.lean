import SixBirdsQGGR.Tensors.Q5CoherentModular

/-! A discriminating matrix control: actual support motion is nonzero even
though its modular pairing cancels. An entropy derivative cannot replace the
full original physical density tangent. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
namespace SixBirdsQGGR.Q5

def coherentSupportMotion (s : Equiv.Perm (Fin 3)) (t : ℝ) : CMatrix PairCopy PairCopy :=
  coherentCDot s t*Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ))*(coherentC s t)ᴴ+
    coherentC s t*Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ))*(coherentCDot s t)ᴴ

theorem amplitudeSlope_zero (e i : Fin 3) : amplitudeSlope e 0 i=Curve.amplitudeDot e i :=
  (Curve.amplitude_hasDerivAt_zero e i).deriv

theorem coherentC_apply (s : Equiv.Perm (Fin 3)) (t : ℝ) (b : PairCopy) (h : Fin 3) :
    coherentC s t b h=if b.1=b.2 ∧ b.1.2=h+b.1.1 then (Curve.amplitude (s 2) t b.1.1 : ℂ) else 0 := rfl

theorem coherentCDot_apply (s : Equiv.Perm (Fin 3)) (t : ℝ) (b : PairCopy) (h : Fin 3) :
    coherentCDot s t b h=if b.1=b.2 ∧ b.1.2=h+b.1.1 then (amplitudeSlope (s 2) t b.1.1 : ℂ) else 0 := rfl

theorem coherentC_zero_row (s : Equiv.Perm (Fin 3)) (t : ℝ) (h : Fin 3) :
    coherentC s t ((0,0),(0,0)) h=if h=0 then (Curve.amplitude (s 2) t 0 : ℂ) else 0 := by
  simp [coherentC_apply,eq_comm]

theorem coherentCDot_zero_row (s : Equiv.Perm (Fin 3)) (t : ℝ) (h : Fin 3) :
    coherentCDot s t ((0,0),(0,0)) h=if h=0 then (amplitudeSlope (s 2) t 0 : ℂ) else 0 := by
  simp [coherentCDot_apply,eq_comm]

theorem coherentSupportMotion_entry (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    coherentSupportMotion s t ((0,0),(0,0)) ((0,0),(0,0))=
      (2*Curve.amplitude (s 2) t 0*amplitudeSlope (s 2) t 0*Curve.convolution (s 0) (s 1) t 0 : ℝ) := by
  simp [coherentSupportMotion,coherentC_zero_row,coherentCDot_zero_row,
    Matrix.mul_apply,Matrix.add_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,
    ite_mul,mul_ite,ite_and,eq_comm,Complex.star_def]
  push_cast
  ring

theorem coherentSupportMotion_nonzero (j : Fin 3) : coherentSupportMotion (pairPermutation j) 0≠0 := by
  intro he
  have hh := congrFun (congrFun he ((0,0),(0,0))) ((0,0),(0,0))
  rw [coherentSupportMotion_entry,amplitudeSlope_zero,Curve.amplitude_zero,coherentProbabilityZero_eq] at hh
  fin_cases j <;>
    norm_num [pairPermutation,Equiv.swap_apply_def,Curve.amplitudeDot,Curve.initial,Curve.rate,
      coherentProbabilityZero,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,Fin.ext_iff] at hh

theorem coherentSupportMotion_modular_pair_zero (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    Matrix.trace (coherentSupportMotion s t*
      (-supportedLog (regionalState (coherentComplement s) t).marginalRight.matrix))=0 :=
  coherentComplement_supportMotion_zero s t

theorem coherentComplementTangent_ne_bulk_only (j : Fin 3) :
    coherentComplementTangent (pairPermutation j) 0≠
      coherentC (pairPermutation j) 0*
        Matrix.diagonal (fun h => (Curve.convolutionDot ((pairPermutation j) 0) ((pairPermutation j) 1) 0 h : ℂ))*
          (coherentC (pairPermutation j) 0)ᴴ := by
  intro he
  apply coherentSupportMotion_nonzero j
  have hd : coherentSupportMotion (pairPermutation j) 0=
      coherentComplementTangent (pairPermutation j) 0-
        (coherentC (pairPermutation j) 0*
          Matrix.diagonal (fun h => (Curve.convolutionDot ((pairPermutation j) 0) ((pairPermutation j) 1) 0 h : ℂ))*
            (coherentC (pairPermutation j) 0)ᴴ) := by
    dsimp only [coherentSupportMotion,coherentComplementTangent]
    abel
  rw [he,sub_self] at hd
  exact hd

end SixBirdsQGGR.Q5
