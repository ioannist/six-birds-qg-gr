import SixBirdsQGGR.Entropy.PositiveGramEntropy
import SixBirdsQGGR.Entropy.MatrixCalculus
import SixBirdsQGGR.Entropy.RelativeEntropy

/-! Intrinsic entropy agrees for both Gram products of any rectangular matrix.
The physical isometry is constructed from the owned reduced spectral factor,
including arbitrary kernels; no rectangular SVD is supplied as a premise. -/
noncomputable section
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR
variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

theorem vonNeumannEntropy_gram_products (A : CMatrix P I) :
    vonNeumannEntropy (A*Aᴴ)=vonNeumannEntropy (Aᴴ*A) := by
  let H := Aᴴ*A
  have hp : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  let F := PositiveGramFactor.factor H hp
  let R := PositiveGramFactor.rightInverse H hp
  have he : Aᴴ*A=Fᴴ*F := (PositiveGramFactor.factor_gram H hp).symm
  have hu := GramExtraction.isometry_of_sameGram A F R he (PositiveGramFactor.factor_rightInverse H hp)
  have hr : A*Aᴴ=(A*R)*(F*Fᴴ)*(A*R)ᴴ := by
    calc
      _ = ((A*R)*F)*((A*R)*F)ᴴ := congrArg (fun Z : CMatrix P I => Z*Zᴴ) hu.2
      _ = _ := by simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hr,vonNeumannEntropy_isometry (A*R) hu.1 _ (Matrix.posSemidef_self_mul_conjTranspose F).isHermitian]
  exact (PositiveGramFactor.entropy_reverse_gram H hp).symm

/-- A positive fixed smaller Gram carrier gives the derivative of the actual
larger reduction, retaining both terms of the original rectangular tangent. -/
theorem gram_entropy_hasDerivAt (A : ℝ → CMatrix P I) (Z : CMatrix P I)
    (ρ : ℝ → EntropyVariation.SelfAdjointMatrix I) (H : EntropyVariation.SelfAdjointMatrix I)
    (t : ℝ) (hA : HasDerivAt A Z t) (hρ : HasDerivAt ρ H t)
    (hp : (ρ t : CMatrix I I).PosDef)
    (hn : ∀ᶠ s in 𝓝 t, Matrix.trace (ρ s : CMatrix I I)=1)
    (he : ∀ᶠ s in 𝓝 t, (ρ s : CMatrix I I)=(A s)ᴴ*A s) :
    HasDerivAt (fun s => vonNeumannEntropy (A s*(A s)ᴴ))
      (Matrix.trace ((Zᴴ*A t+(A t)ᴴ*Z)*(-supportedLog ((A t)ᴴ*A t)))).re t := by
  have hg := MatrixCalculus.hasDerivAt_mul _ _ _ _ t
    (MatrixCalculus.hasDerivAt_adjoint A Z t hA) hA
  have hd : HasDerivAt (fun s => (ρ s : CMatrix I I)) (H : CMatrix I I) t :=
    (EntropyVariation.selfAdjointCoe (ι := I)).hasFDerivAt.comp_hasDerivAt t hρ
  have hH := hd.unique (hg.congr_of_eventuallyEq he)
  have hs := EntropyVariation.normalized_entropy_hasDerivAt ρ H t hρ hp hn
  rw [hH,he.self_of_nhds] at hs
  apply hs.congr_of_eventuallyEq
  filter_upwards [he] with s hse
  rw [vonNeumannEntropy_gram_products,← hse]

end SixBirdsQGGR
