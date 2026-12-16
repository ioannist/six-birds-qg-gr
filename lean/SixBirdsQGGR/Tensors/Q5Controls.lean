import SixBirdsQGGR.Tensors.Q5
import SixBirdsQGGR.Entropy.Scaling

/-! Exact flat-spectrum and scalar-normalization controls. A scalar changes
the wedge Gram while cancelling from the normalized physical density. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.Q5
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem flat_entropy_hasDerivAt (ρ : ℝ → EntropyVariation.SelfAdjointMatrix I)
    (H : EntropyVariation.SelfAdjointMatrix I) (t c : ℝ)
    (hd : HasDerivAt ρ H t) (hp : (ρ t : CMatrix I I).PosDef)
    (hn : ∀ᶠ s in 𝓝 t, Matrix.trace (ρ s : CMatrix I I)=1)
    (hf : (ρ t : CMatrix I I)=Matrix.diagonal (fun _ : I => (c : ℂ))) :
    HasDerivAt (fun s => vonNeumannEntropy (ρ s : CMatrix I I)) 0 t := by
  have hz := EntropyVariation.normalized_tangent_real_trace ρ H t hd hn
  have htr : Matrix.trace (H : CMatrix I I)=0 := by
    rw [hermitian_trace_real _ (EntropyVariation.selfAdjoint_isHermitian H)]
    simp [hz]
  have hm : Matrix.trace ((H : CMatrix I I)*
      Matrix.diagonal (fun _ : I => (Real.log c : ℂ)))=0 := by
    change (∑ i, ((H : CMatrix I I)*Matrix.diagonal (fun _ : I => (Real.log c : ℂ))) i i)=0
    simp only [Matrix.mul_diagonal]
    rw [← Finset.sum_mul]
    change Matrix.trace (H : CMatrix I I)*(Real.log c : ℂ)=0
    rw [htr,zero_mul]
  have hs := EntropyVariation.normalized_entropy_hasDerivAt ρ H t hd hp hn
  simpa only [hf,supportedLog,cfc_real_diagonal,Matrix.mul_neg,Matrix.trace_neg,hm,
    neg_zero,Complex.zero_re] using hs

theorem normalized_scalar_density (ρ : Density I) (c : ℝ) (hc : c≠0)
    (hpos : (c • ρ.matrix).PosSemidef) (htrace : 0 < (Matrix.trace (c • ρ.matrix)).re) :
    (Density.normalize (c • ρ.matrix) hpos htrace).matrix=ρ.matrix := by
  change ((Matrix.trace (c • ρ.matrix)).re)⁻¹ • (c • ρ.matrix)=ρ.matrix
  simp [Matrix.trace_smul,ρ.trace_one,Complex.real_smul,smul_smul,hc]

theorem rescaled_wedge_gram (V : CMatrix J I) (hV : IsEncoding V) (c : ℝ) :
    (c • V)ᴴ*(c • V)=(c*c) • (1 : CMatrix I I) := by
  change Vᴴ*V=1 at hV
  simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,hV,smul_smul]

end SixBirdsQGGR.Q5
