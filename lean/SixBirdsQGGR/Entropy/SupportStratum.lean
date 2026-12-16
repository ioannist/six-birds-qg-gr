import SixBirdsQGGR.Entropy.MovingIsometry

/-! First variation on a fixed support carrier whose embedding may move.
The carrier may be empty, so a fixed zero block requires no normalization. -/
noncomputable section
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Filter Topology
namespace SixBirdsQGGR.EntropyVariation
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {t : ℝ}

theorem moving_trace (V W : CMatrix κ ι) (hV : IsEncoding V)
    (hW : Wᴴ*V+Vᴴ*W=0) (A H : CMatrix ι ι) :
    Matrix.trace (movingTangent V W A H)=Matrix.trace H := by
  have hr : Matrix.trace (W*A*Vᴴ+V*A*Wᴴ)=0 := by
    rw [Matrix.trace_add,Matrix.trace_mul_cycle W A Vᴴ,Matrix.trace_mul_cycle V A Wᴴ,
      ← Matrix.trace_add,← Matrix.add_mul,add_comm (Vᴴ*W),hW,Matrix.zero_mul,Matrix.trace_zero]
  rw [movingTangent,Matrix.trace_add,hr,zero_add,encoding_trace V hV]

/-- The full ambient tangent includes both support-motion terms. Unnormalized
logical sector blocks retain their actual trace derivative correction. -/
theorem moving_unnormalized_entropy_hasDerivAt (J : ℝ → CMatrix κ ι) (W : CMatrix κ ι)
    (x : ℝ → SelfAdjointMatrix ι) (H : SelfAdjointMatrix ι) (t : ℝ)
    (hJ : HasDerivAt J W t) (hIso : ∀ᶠ s in 𝓝 t, IsEncoding (J s))
    (hx : HasDerivAt x H t) (hpos : (x t : CMatrix ι ι).PosDef) :
    HasDerivAt (fun s => vonNeumannEntropy (J s*(x s : CMatrix ι ι)*(J s)ᴴ))
      ((Matrix.trace (movingTangent (J t) W (x t : CMatrix ι ι) (H : CMatrix ι ι)*
        (-supportedLog (J t*(x t : CMatrix ι ι)*(J t)ᴴ)))).re-
        (Matrix.trace (movingTangent (J t) W (x t : CMatrix ι ι) (H : CMatrix ι ι))).re) t := by
  have hi := hIso.self_of_nhds
  have hw := moving_isometry_tangent J W t hJ hIso
  rw [moving_modular_pair (J t) W hi hw _ _ (selfAdjoint_isHermitian (x t)),
    moving_trace (J t) W hi hw]
  have hd := entropy_hasDerivAt x H t hx hpos
  have hd' : HasDerivAt (fun s => vonNeumannEntropy (x s : CMatrix ι ι))
      ((Matrix.trace ((H : CMatrix ι ι)*(-supportedLog (x t : CMatrix ι ι)))).re-
        (Matrix.trace (H : CMatrix ι ι)).re) t := by
    simpa only [Matrix.mul_neg,Matrix.trace_neg,Complex.neg_re] using hd
  apply hd'.congr_of_eventuallyEq
  filter_upwards [hIso] with s hs
  exact vonNeumannEntropy_isometry (J s) hs _ (selfAdjoint_isHermitian (x s))

/-- Return to the derivative of the actual ambient matrix curve X. The support
factorization holds only in a neighborhood, and its coordinates need not be
normalized. Empty support carriers are admitted. -/
theorem support_stratum_entropy_hasDerivAt (X : ℝ → CMatrix κ κ) (D : CMatrix κ κ)
    (hX : HasDerivAt X D t) (J : ℝ → CMatrix κ ι) (W : CMatrix κ ι)
    (x : ℝ → SelfAdjointMatrix ι) (H : SelfAdjointMatrix ι)
    (hJ : HasDerivAt J W t) (hx : HasDerivAt x H t)
    (hpos : (x t : CMatrix ι ι).PosDef)
    (hdata : ∀ᶠ s in 𝓝 t, IsEncoding (J s) ∧ X s=J s*(x s : CMatrix ι ι)*(J s)ᴴ) :
    HasDerivAt (fun s => vonNeumannEntropy (X s))
      ((Matrix.trace (D*(-supportedLog (X t)))).re-(Matrix.trace D).re) t := by
  have hi := hdata.mono fun _ hs => hs.1
  have he := hdata.mono fun _ hs => hs.2
  have hxm : HasDerivAt (fun s => (x s : CMatrix ι ι)) (H : CMatrix ι ι) t := by
    simpa only [Function.comp_def] using (selfAdjointCoe (ι := ι)).hasFDerivAt.comp_hasDerivAt t hx
  have hm := moving_encoding_hasDerivAt J W (fun s => (x s : CMatrix ι ι))
    (H : CMatrix ι ι) t hJ hxm
  have hD := hX.unique (hm.congr_of_eventuallyEq he)
  have hd := moving_unnormalized_entropy_hasDerivAt J W x H t hJ hi hx hpos
  rw [← he.self_of_nhds,← hD] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with s hs
  rw [hs]

/-- Local ordinary trace-one removes the trace correction for an actual edge
density curve, even when it has a proper or moving ambient support. -/
theorem support_stratum_normalized_entropy_hasDerivAt (X : ℝ → CMatrix κ κ) (D : CMatrix κ κ)
    (hX : HasDerivAt X D t) (J : ℝ → CMatrix κ ι) (W : CMatrix κ ι)
    (x : ℝ → SelfAdjointMatrix ι) (H : SelfAdjointMatrix ι)
    (hJ : HasDerivAt J W t) (hx : HasDerivAt x H t)
    (hpos : (x t : CMatrix ι ι).PosDef)
    (hdata : ∀ᶠ s in 𝓝 t, IsEncoding (J s) ∧ X s=J s*(x s : CMatrix ι ι)*(J s)ᴴ)
    (hnorm : ∀ᶠ s in 𝓝 t, Matrix.trace (X s)=1) :
    HasDerivAt (fun s => vonNeumannEntropy (X s))
      (Matrix.trace (D*(-supportedLog (X t)))).re t := by
  have ht := (matrixRealTrace (ι := κ)).hasFDerivAt.comp_hasDerivAt t hX
  have hc : HasDerivAt (fun s => (Matrix.trace (X s)).re) 0 t := by
    apply (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hnorm] with s hs
    simp [hs]
  have hz : (Matrix.trace D).re=0 := ht.unique hc
  simpa only [hz,sub_zero] using support_stratum_entropy_hasDerivAt X D hX J W x H hJ hx hpos hdata

end SixBirdsQGGR.EntropyVariation
