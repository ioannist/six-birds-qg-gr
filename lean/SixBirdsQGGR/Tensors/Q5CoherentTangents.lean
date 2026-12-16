import SixBirdsQGGR.Tensors.Q5CoherentReadouts

/-! Matrix derivatives of the original physical coherent reductions.
Primitive rational amplitude derivatives construct every tangent, retaining
both A-motion terms and both complementary support-motion terms. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5

def pairSynthesis : (Fin 3 × Fin 3 → ℝ) →L[ℝ] CMatrix PairCopy (Fin 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x a h => if a.1=a.2 ∧ a.1.1+a.1.2=h then (x a.1 : ℂ) else 0
    map_add' := by intro x y; ext a h; by_cases ha : a.1=a.2 <;> by_cases hb : a.1.1+a.1.2=h <;> simp_all
    map_smul' := by intro r x; ext a h; by_cases hc : a.1=a.2 ∧ a.1.1+a.1.2=h <;> simp [hc,Complex.real_smul] }

def paritySynthesis : (Fin 3 → ℝ) →L[ℝ] CMatrix PairCopy (Fin 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x b h => if b.1=b.2 ∧ b.1.2=h+b.1.1 then (x b.1.1 : ℂ) else 0
    map_add' := by intro x y; ext b h; by_cases ha : b.1=b.2 <;> by_cases hb : b.1.2=h+b.1.1 <;> simp_all
    map_smul' := by intro r x; ext b h; by_cases hc : b.1=b.2 ∧ b.1.2=h+b.1.1 <;> simp [hc,Complex.real_smul] }

def convolutionDiagonal : (Fin 3 → ℝ) →L[ℝ] EntropyVariation.SelfAdjointMatrix (Fin 3) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ⟨Matrix.diagonal (fun h => (x h : ℂ)),by
      change (Matrix.diagonal (fun h => (x h : ℂ))).IsHermitian
      simp [Matrix.IsHermitian]⟩
    map_add' := by intro x y; apply Subtype.ext; ext i k; by_cases h : i=k <;> simp [Matrix.diagonal_apply,h]
    map_smul' := by intro r x; apply Subtype.ext; ext i k; by_cases h : i=k <;> simp [Matrix.diagonal_apply,h] }

def amplitudeSlope (e : Fin 3) (t : ℝ) (i : Fin 3) : ℝ := deriv (fun u => Curve.amplitude e u i) t

def coherentADot (s : Equiv.Perm (Fin 3)) (t : ℝ) : CMatrix PairCopy (Fin 3) :=
  pairSynthesis (fun a => amplitudeSlope (s 0) t a.1*Curve.amplitude (s 1) t a.2+
    Curve.amplitude (s 0) t a.1*amplitudeSlope (s 1) t a.2)

def coherentCDot (s : Equiv.Perm (Fin 3)) (t : ℝ) : CMatrix PairCopy (Fin 3) :=
  paritySynthesis (amplitudeSlope (s 2) t)

theorem coherentA_hasDerivAt (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    HasDerivAt (coherentA s) (coherentADot s t) t := by
  have hs : HasDerivAt (fun (u : ℝ) (a : Fin 3 × Fin 3) =>
      Curve.amplitude (s 0) u a.1*Curve.amplitude (s 1) u a.2)
      (fun a => amplitudeSlope (s 0) t a.1*Curve.amplitude (s 1) t a.2+
        Curve.amplitude (s 0) t a.1*amplitudeSlope (s 1) t a.2) t := by
    apply hasDerivAt_pi.mpr
    intro a
    exact (Curve.amplitude_differentiableAt (s 0) a.1 t).hasDerivAt.mul
      (Curve.amplitude_differentiableAt (s 1) a.2 t).hasDerivAt
  apply (pairSynthesis.hasFDerivAt.comp_hasDerivAt t hs).congr_of_eventuallyEq
  filter_upwards [] with u
  ext a h
  simp [coherentA,pairColumns,pairSynthesis,complexAmplitude,Complex.ofReal_mul]

theorem coherentC_hasDerivAt (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    HasDerivAt (coherentC s) (coherentCDot s t) t := by
  have hs : HasDerivAt (fun u i => Curve.amplitude (s 2) u i) (amplitudeSlope (s 2) t) t :=
    hasDerivAt_pi.mpr (fun i => (Curve.amplitude_differentiableAt (s 2) i t).hasDerivAt)
  apply (paritySynthesis.hasFDerivAt.comp_hasDerivAt t hs).congr_of_eventuallyEq
  filter_upwards [] with u
  rfl

theorem convolutionDiagonal_hasDerivAt (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    HasDerivAt (fun u => convolutionDiagonal (Curve.convolution (s 0) (s 1) u))
      (convolutionDiagonal (Curve.convolutionDot (s 0) (s 1) t)) t :=
  convolutionDiagonal.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr (fun h => Curve.convolution_hasDerivAt (s 0) (s 1) h t))

theorem convolutionMatrix_hasDerivAt (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    HasDerivAt (fun u => Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) u h : ℂ)))
      (Matrix.diagonal (fun h => (Curve.convolutionDot (s 0) (s 1) t h : ℂ))) t :=
  (EntropyVariation.selfAdjointCoe (ι := Fin 3)).hasFDerivAt.comp_hasDerivAt t
    (convolutionDiagonal_hasDerivAt s t)

theorem coherent_original_density_hasDerivAt (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    HasDerivAt (fun u => (regionalState (coherentRegion s) u).marginalRight.matrix)
      (coherentADot s t*(coherentA s t)ᴴ+coherentA s t*(coherentADot s t)ᴴ) t := by
  apply (MatrixCalculus.hasDerivAt_mul (coherentA s) (fun u => (coherentA s u)ᴴ) _ _ t
    (coherentA_hasDerivAt s t) (MatrixCalculus.hasDerivAt_adjoint _ _ _ (coherentA_hasDerivAt s t))).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (coherent_curve_reduction s)

theorem coherent_actual_gram_tangent (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    (coherentADot s t)ᴴ*coherentA s t+(coherentA s t)ᴴ*coherentADot s t=
      Matrix.diagonal (fun h => (Curve.convolutionDot (s 0) (s 1) t h : ℂ)) := by
  have hg := MatrixCalculus.hasDerivAt_mul (fun u => (coherentA s u)ᴴ) (coherentA s) _ _ t
    (MatrixCalculus.hasDerivAt_adjoint _ _ _ (coherentA_hasDerivAt s t)) (coherentA_hasDerivAt s t)
  exact hg.unique ((convolutionMatrix_hasDerivAt s t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => coherentA_gram s u))

def coherentComplementTangent (s : Equiv.Perm (Fin 3)) (t : ℝ) : CMatrix PairCopy PairCopy :=
  let C := coherentC s t
  let W := coherentCDot s t
  let D := Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ))
  let H := Matrix.diagonal (fun h => (Curve.convolutionDot (s 0) (s 1) t h : ℂ))
  W*D*Cᴴ+C*H*Cᴴ+C*D*Wᴴ

theorem coherentComplement_original_density_hasDerivAt (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    HasDerivAt (fun u => (regionalState (coherentComplement s) u).marginalRight.matrix)
      (coherentComplementTangent s t) t := by
  have hp := MatrixCalculus.hasDerivAt_mul (coherentC s)
    (fun u => Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) u h : ℂ))) _ _ t
    (coherentC_hasDerivAt s t) (convolutionMatrix_hasDerivAt s t)
  have hd := MatrixCalculus.hasDerivAt_mul _ (fun u => (coherentC s u)ᴴ) _ _ t hp
    (MatrixCalculus.hasDerivAt_adjoint _ _ _ (coherentC_hasDerivAt s t))
  have he : (coherentCDot s t*Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ))+
        coherentC s t*Matrix.diagonal (fun h => (Curve.convolutionDot (s 0) (s 1) t h : ℂ)))*(coherentC s t)ᴴ+
      (coherentC s t*Matrix.diagonal (fun h => (Curve.convolution (s 0) (s 1) t h : ℂ)))*(coherentCDot s t)ᴴ=
        coherentComplementTangent s t := by
    simp [coherentComplementTangent,Matrix.add_mul]
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (coherentComplement_curve_reduction s)

theorem coherent_gram_modular_pair (s : Equiv.Perm (Fin 3)) (t : ℝ) :
    (Matrix.trace (((coherentADot s t)ᴴ*coherentA s t+(coherentA s t)ᴴ*coherentADot s t)*
      (-supportedLog ((coherentA s t)ᴴ*coherentA s t)))).re=
        Curve.convolutionEntropySlope (s 0) (s 1) t := by
  rw [coherent_actual_gram_tangent,coherentA_gram,supportedLog,cfc_real_diagonal]
  rw [Matrix.mul_neg,Matrix.diagonal_mul_diagonal,Matrix.trace_neg,Matrix.trace_diagonal]
  simp [Curve.convolutionEntropySlope,
    Matrix.trace_diagonal,Complex.re_sum,Finset.sum_neg_distrib]

end SixBirdsQGGR.Q5
