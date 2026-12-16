import SixBirdsQGGR.Codes.OAQECRecovery
import SixBirdsQGGR.Entropy.OAQECSectorEntropy
import SixBirdsQGGR.Entropy.OAQECVariation
import SixBirdsQGGR.Entropy.Rectangular
import SixBirdsQGGR.Foundation.PartialTraceTransport

/-! Actual recovery and entropy through both physical rectangular embeddings.
Unused ambient complements remain in the physical matrix carriers. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B E F : S → Type*}
  [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def ambientEncoding (χ : ∀ a, E a × F a → ℂ)
    (U : CMatrix P (Left A E)) (V : CMatrix Q (Right B F)) : CMatrix (P × Q) (Logical A B) :=
  (U ⊗ₖ V)*encoding χ (A := A) (B := B)

theorem ambientEncoding_isometry (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (U : CMatrix P (Left A E)) (V : CMatrix Q (Right B F))
    (hU : IsEncoding U) (hV : IsEncoding V) : IsEncoding (ambientEncoding χ U V) := by
  have hUV := local_product_isometry U V hU hV
  change (ambientEncoding χ U V)ᴴ*ambientEncoding χ U V=1
  calc
    _ = (encoding χ (A := A) (B := B))ᴴ*((U ⊗ₖ V)ᴴ*(U ⊗ₖ V))*encoding χ (A := A) (B := B) := by
      simp [ambientEncoding,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = (encoding χ (A := A) (B := B))ᴴ*encoding χ (A := A) (B := B) := by rw [hUV,Matrix.mul_one]
    _ = 1 := encoding_isometry χ hχ

def ambientEncode (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (U : CMatrix P (Left A E)) (V : CMatrix Q (Right B F))
    (hU : IsEncoding U) (hV : IsEncoding V) (ρ : Density (Logical A B)) : Density (P × Q) :=
  ρ.encode (ambientEncoding χ U V) (ambientEncoding_isometry χ hχ U V hU hV)

theorem ambient_matrix_reduction (χ : ∀ a, E a × F a → ℂ)
    (U : CMatrix P (Left A E)) (V : CMatrix Q (Right B F)) (hV : IsEncoding V)
    (N : CMatrix (Logical A B) (Logical A B)) :
    partialTraceRight (ambientEncoding χ U V*N*(ambientEncoding χ U V)ᴴ)=
      U*partialTraceRight (encoding χ (A := A) (B := B)*N*(encoding χ (A := A) (B := B))ᴴ)*Uᴴ := by
  have hs : ambientEncoding χ U V*N*(ambientEncoding χ U V)ᴴ=
      (U ⊗ₖ V)*(encoding χ (A := A) (B := B)*N*(encoding χ (A := A) (B := B))ᴴ)*(U ⊗ₖ V)ᴴ := by
    simp [ambientEncoding,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hs,partialTraceRight_local_isometry U V hV]

/-- Original block reduction on the whole ambient physical carrier. -/
theorem ambient_reduction (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (U : CMatrix P (Left A E)) (V : CMatrix Q (Right B F)) (hV : IsEncoding V)
    (N : CMatrix (Logical A B) (Logical A B)) :
    partialTraceRight (ambientEncoding χ U V*N*(ambientEncoding χ U V)ᴴ)=
      U*Matrix.blockDiagonal' (fun a => logicalMarginal N a ⊗ₖ (edgeDensity χ hχ a).matrix)*Uᴴ := by
  rw [ambient_matrix_reduction χ U V hV,reduction χ hχ N]

theorem ambient_left_strong_recovery (χ : ∀ a, E a × F a → ℂ)
    (U : CMatrix P (Left A E)) (V : CMatrix Q (Right B F)) (hU : IsEncoding U)
    (O : ∀ a, CMatrix (A a) (A a)) :
    ((U*NormalForm.leftHom A E O*Uᴴ) ⊗ₖ (1 : CMatrix Q Q))*ambientEncoding χ U V=
      ambientEncoding χ U V*NormalForm.leftHom A B O := by
  have hl : ((U*NormalForm.leftHom A E O*Uᴴ) ⊗ₖ (1 : CMatrix Q Q))*(U ⊗ₖ V)=
      (U ⊗ₖ V)*(NormalForm.leftHom A E O ⊗ₖ (1 : CMatrix (Right B F) (Right B F))) := by
    simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    rw [Matrix.mul_assoc,hU,Matrix.mul_one]
  unfold ambientEncoding
  rw [← Matrix.mul_assoc,hl,Matrix.mul_assoc,left_strong_recovery,← Matrix.mul_assoc]

theorem ambient_right_strong_recovery (χ : ∀ a, E a × F a → ℂ)
    (U : CMatrix P (Left A E)) (V : CMatrix Q (Right B F)) (hV : IsEncoding V)
    (O : ∀ a, CMatrix (B a) (B a)) :
    ((1 : CMatrix P P) ⊗ₖ (V*NormalForm.leftHom B F O*Vᴴ))*ambientEncoding χ U V=
      ambientEncoding χ U V*NormalForm.rightHom A B O := by
  have hr : ((1 : CMatrix P P) ⊗ₖ (V*NormalForm.leftHom B F O*Vᴴ))*(U ⊗ₖ V)=
      (U ⊗ₖ V)*((1 : CMatrix (Left A E) (Left A E)) ⊗ₖ NormalForm.leftHom B F O) := by
    simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    rw [Matrix.mul_assoc,hV,Matrix.mul_one]
  unfold ambientEncoding
  rw [← Matrix.mul_assoc,hr,Matrix.mul_assoc,right_strong_recovery,← Matrix.mul_assoc]

theorem ambient_entropy (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (U : CMatrix P (Left A E)) (V : CMatrix Q (Right B F))
    (hU : IsEncoding U) (hV : IsEncoding V) (ρ : Density (Logical A B)) :
    vonNeumannEntropy (ambientEncode χ hχ U V hU hV ρ).marginalRight.matrix=
      vonNeumannEntropy (encode χ hχ ρ).marginalRight.matrix := by
  change vonNeumannEntropy (partialTraceRight
    (ambientEncoding χ U V*ρ.matrix*(ambientEncoding χ U V)ᴴ))=_
  rw [ambient_matrix_reduction χ U V hV]
  exact vonNeumannEntropy_isometry U hU _ (encode χ hχ ρ).marginalRight.positive.isHermitian

theorem ambient_harlow (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1)
    (U : CMatrix P (Left A E)) (V : CMatrix Q (Right B F))
    (hU : IsEncoding U) (hV : IsEncoding V) (ρ : Density (Logical A B)) :
    vonNeumannEntropy (ambientEncode χ hχ U V hU hV ρ).marginalRight.matrix=
      (Matrix.trace (ρ.matrix*area χ hχ)).re+algebraEntropy ρ := by
  rw [ambient_entropy,harlow]

/-- Physical ambient entropy has the same three-term derivative. Local
isometries may move; the scalar entropy identity is pointwise, so this transfer
does not itself require their matrix differentiability. The positive-carrier
logical/edge derivative hypotheses remain those of the existing core. -/
theorem ambient_harlow_hasDerivAt (χ : ℝ → ∀ a, E a × F a → ℂ)
    (hχ : ∀ s a, ∑ x, χ s a x*star (χ s a x)=1)
    (U : ℝ → CMatrix P (Left A E)) (V : ℝ → CMatrix Q (Right B F))
    (hU : ∀ s, IsEncoding (U s)) (hV : ∀ s, IsEncoding (V s))
    (ρ : ℝ → Density (Logical A B)) (H : EntropyVariation.SelfAdjointMatrix (Logical A B))
    (d : S → ℝ) (t : ℝ)
    (hρ : HasDerivAt (fun s => ModularCut.densitySelfAdjoint (ρ s)) H t)
    (hpos : ∀ a, (logicalMarginal (ρ t).matrix a).PosDef)
    (hd : ∀ a, HasDerivAt (fun s => vonNeumannEntropy (edgeDensity (χ s) (hχ s) a).matrix) (d a) t) :
    HasDerivAt (fun s => vonNeumannEntropy
      (ambientEncode (χ s) (hχ s) (U s) (V s) (hU s) (hV s) (ρ s)).marginalRight.matrix)
      ((Matrix.trace ((H : CMatrix (Logical A B) (Logical A B))*area (χ t) (hχ t))).re+
        (Matrix.trace ((ρ t).matrix*centralDiagonal d)).re+bulkSlope (ρ t) H) t := by
  simpa only [ambient_entropy] using harlow_hasDerivAt χ hχ ρ H d t hρ hpos hd

/-- The ambient physical first law with every edge entropy derivative derived
from its actual density-matrix tangent. No entropy-derivative premise remains. -/
theorem ambient_harlow_firstLaw (χ : ℝ → ∀ a, E a × F a → ℂ)
    (hχ : ∀ s a, ∑ x, χ s a x*star (χ s a x)=1)
    (U : ℝ → CMatrix P (Left A E)) (V : ℝ → CMatrix Q (Right B F))
    (hU : ∀ s, IsEncoding (U s)) (hV : ∀ s, IsEncoding (V s))
    (ρ : ℝ → Density (Logical A B)) (H : EntropyVariation.SelfAdjointMatrix (Logical A B))
    (edgeH : ∀ a, EntropyVariation.SelfAdjointMatrix (E a)) (t : ℝ)
    (hρ : HasDerivAt (fun s => ModularCut.densitySelfAdjoint (ρ s)) H t)
    (hpos : ∀ a, (logicalMarginal (ρ t).matrix a).PosDef)
    (hτ : ∀ a, HasDerivAt (fun s => ModularCut.densitySelfAdjoint (edgeDensity (χ s) (hχ s) a))
      (edgeH a) t) (hτpos : ∀ a, (edgeDensity (χ t) (hχ t) a).matrix.PosDef) :
    let d : S → ℝ := fun a =>
      (Matrix.trace ((edgeH a : CMatrix (E a) (E a))*
        (-supportedLog (edgeDensity (χ t) (hχ t) a).matrix))).re
    HasDerivAt (fun s => vonNeumannEntropy
      (ambientEncode (χ s) (hχ s) (U s) (V s) (hU s) (hV s) (ρ s)).marginalRight.matrix)
      ((Matrix.trace ((H : CMatrix (Logical A B) (Logical A B))*area (χ t) (hχ t))).re+
        (Matrix.trace ((ρ t).matrix*centralDiagonal d)).re+bulkSlope (ρ t) H) t := by
  simpa only [ambient_entropy] using harlow_firstLaw χ hχ ρ H edgeH t hρ hpos hτ hτpos

end SixBirdsQGGR.OAQEC
