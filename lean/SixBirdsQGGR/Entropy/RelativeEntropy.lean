import SixBirdsQGGR.Entropy.FirstVariation

/-! The finite relative-entropy identity and its zero first variation on a
normalized fixed positive support. Positivity claims retain the support premise. -/

noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology Asymptotics

namespace SixBirdsQGGR.EntropyVariation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite trace formula. Its relative-entropy interpretation requires the
first state to be supported in the positive support of the reference. -/
def relativeEntropy (ρ σ : CMatrix ι ι) : ℝ :=
  (Matrix.trace (ρ*(supportedLog ρ-supportedLog σ))).re

theorem relativeEntropy_self (A : CMatrix ι ι) : relativeEntropy A A=0 := by
  simp [relativeEntropy]

theorem relativeEntropy_identity (ρ σ : CMatrix ι ι) (hρ : ρ.IsHermitian) :
    relativeEntropy ρ σ= -vonNeumannEntropy ρ-(Matrix.trace (ρ*supportedLog σ)).re := by
  rw [vonNeumannEntropy_supportedLog ρ hρ]
  simp [relativeEntropy,Matrix.mul_sub]

theorem entropy_increment_identity (ρ σ : CMatrix ι ι)
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    vonNeumannEntropy ρ-vonNeumannEntropy σ=
      -(Matrix.trace ((ρ-σ)*supportedLog σ)).re-relativeEntropy ρ σ := by
  rw [relativeEntropy_identity ρ σ hρ,vonNeumannEntropy_supportedLog σ hσ]
  simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  ring

theorem relativeEntropy_nonneg (ρ σ : Density ι) (hσ : σ.matrix.PosDef) :
    0 ≤ relativeEntropy ρ.matrix σ.matrix := by
  have h := klein ρ.matrix σ.matrix ρ.positive hσ
  simp only [ρ.trace_one,σ.trace_one,Complex.one_re,add_sub_cancel_right] at h
  simp only [relativeEntropy,Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re]
  linarith

/-- Normalization of an actual differentiable self-adjoint family implies the
trace condition on its tangent; it is not a freely supplied replacement state. -/
theorem normalized_tangent_real_trace (ρ : ℝ → SelfAdjointMatrix ι)
    (H : SelfAdjointMatrix ι) (t : ℝ) (hρ : HasDerivAt ρ H t)
    (hnorm : ∀ᶠ s in 𝓝 t, Matrix.trace (ρ s : CMatrix ι ι)=1) :
    (Matrix.trace (H : CMatrix ι ι)).re=0 := by
  let T := (matrixRealTrace (ι := ι)).comp selfAdjointCoe
  have hd := T.hasFDerivAt.comp_hasDerivAt t hρ
  have hc : HasDerivAt (fun s => T (ρ s)) 0 t := by
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hnorm] with s hs
    change (Matrix.trace (ρ s : CMatrix ι ι)).re=1
    simp [hs]
  exact hd.unique hc

theorem normalized_entropy_hasDerivAt (ρ : ℝ → SelfAdjointMatrix ι)
    (H : SelfAdjointMatrix ι) (t : ℝ) (hρ : HasDerivAt ρ H t)
    (hpos : (ρ t : CMatrix ι ι).PosDef)
    (hnorm : ∀ᶠ s in 𝓝 t, Matrix.trace (ρ s : CMatrix ι ι)=1) :
    HasDerivAt (fun s => vonNeumannEntropy (ρ s : CMatrix ι ι))
      (Matrix.trace ((H : CMatrix ι ι)*(-supportedLog (ρ t : CMatrix ι ι)))).re t := by
  have ht := normalized_tangent_real_trace ρ H t hρ hnorm
  simpa [ht] using entropy_hasDerivAt ρ H t hρ hpos

theorem relativeEntropy_hasDerivAt_zero (ρ : ℝ → SelfAdjointMatrix ι)
    (H : SelfAdjointMatrix ι) (t : ℝ) (hρ : HasDerivAt ρ H t)
    (hpos : (ρ t : CMatrix ι ι).PosDef)
    (htr : (Matrix.trace (H : CMatrix ι ι)).re=0) :
    HasDerivAt (fun s => relativeEntropy (ρ s : CMatrix ι ι) (ρ t : CMatrix ι ι)) 0 t := by
  let L := (matrixRealTrace (ι := ι)).comp
    (((ContinuousLinearMap.mul ℝ (CMatrix ι ι)).flip
      (supportedLog (ρ t : CMatrix ι ι))).comp selfAdjointCoe)
  have hL := L.hasFDerivAt.comp_hasDerivAt t hρ
  have hS := entropy_hasDerivAt ρ H t hρ hpos
  have hd := hS.neg.sub hL
  have he : (fun s => -vonNeumannEntropy (ρ s : CMatrix ι ι)-L (ρ s))=
      (fun s => relativeEntropy (ρ s : CMatrix ι ι) (ρ t : CMatrix ι ι)) := by
    funext s
    exact (relativeEntropy_identity _ _ (selfAdjoint_isHermitian (ρ s))).symm
  change HasDerivAt (fun s => -vonNeumannEntropy (ρ s : CMatrix ι ι)-L (ρ s)) _ t at hd
  rw [he] at hd
  simpa [L,matrixRealTrace,selfAdjointCoe,htr] using hd

theorem relativeEntropy_remainder (ρ : ℝ → SelfAdjointMatrix ι)
    (H : SelfAdjointMatrix ι) (t : ℝ) (hρ : HasDerivAt ρ H t)
    (hpos : (ρ t : CMatrix ι ι).PosDef)
    (htr : (Matrix.trace (H : CMatrix ι ι)).re=0) :
    (fun s => relativeEntropy (ρ s : CMatrix ι ι) (ρ t : CMatrix ι ι)) =o[𝓝 t]
      (fun s => s-t) := by
  have h := (hasDerivAt_iff_isLittleO.mp
    (relativeEntropy_hasDerivAt_zero ρ H t hρ hpos htr))
  simpa [relativeEntropy_self] using h

theorem affine_hasDerivAt (A H : SelfAdjointMatrix ι) :
    HasDerivAt (fun s : ℝ => A+s • H) H 0 := by
  simpa only [Pi.add_apply,zero_add,one_smul] using
    (hasDerivAt_const (0 : ℝ) A).add ((hasDerivAt_id (0 : ℝ)).smul_const H)

theorem affine_trace_one (A H : SelfAdjointMatrix ι)
    (hA : Matrix.trace (A : CMatrix ι ι)=1) (hH : Matrix.trace (H : CMatrix ι ι)=0)
    (s : ℝ) : Matrix.trace ((A+s • H : SelfAdjointMatrix ι) : CMatrix ι ι)=1 := by
  change Matrix.trace ((selfAdjointCoe (ι := ι)) (A+s • H))=1
  rw [map_add,map_smul]
  change Matrix.trace ((A : CMatrix ι ι)+s • (H : CMatrix ι ι))=1
  simp [hA,hH]

/-- Every normalized support-preserving Hermitian tangent is realized locally
by actual positive trace-one densities. -/
theorem affine_admissible (A H : SelfAdjointMatrix ι)
    (hpos : (A : CMatrix ι ι).PosDef) (hA : Matrix.trace (A : CMatrix ι ι)=1)
    (hH : Matrix.trace (H : CMatrix ι ι)=0) :
    ∀ᶠ s : ℝ in 𝓝 0, ∃ ρ : Density ι,
      ρ.matrix=((A+s • H : SelfAdjointMatrix ι) : CMatrix ι ι) ∧ ρ.matrix.PosDef := by
  have hc := (affine_hasDerivAt A H).continuousAt
  have he : ∀ᶠ s : ℝ in 𝓝 0, A+s • H ∈ positiveCone :=
    hc.eventually (by simpa using positiveCone_open.mem_nhds hpos)
  filter_upwards [he] with s hs
  exact ⟨⟨_,hs.posSemidef,affine_trace_one A H hA hH s⟩,rfl,hs⟩

theorem affine_entropy_hasDerivAt (A H : SelfAdjointMatrix ι)
    (hpos : (A : CMatrix ι ι).PosDef) (hA : Matrix.trace (A : CMatrix ι ι)=1)
    (hH : Matrix.trace (H : CMatrix ι ι)=0) :
    HasDerivAt (fun s : ℝ => vonNeumannEntropy
      ((A+s • H : SelfAdjointMatrix ι) : CMatrix ι ι))
      (Matrix.trace ((H : CMatrix ι ι)*(-supportedLog (A : CMatrix ι ι)))).re 0 := by
  simpa using normalized_entropy_hasDerivAt (fun s : ℝ => A+s • H) H 0
    (affine_hasDerivAt A H) (by simpa using hpos)
    (Filter.Eventually.of_forall (affine_trace_one A H hA hH))

end SixBirdsQGGR.EntropyVariation
