import SixBirdsQGGR.Completion.NullPreparations
import SixBirdsQGGR.Verdict.OriginalNoiseAlternative

/-! The two noise spectra are independent of the input preparation.
Both are actual other-noise sources and both have compatible mass and
length. They carry no identification with a named gravitational hybrid. -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Reasons
open Verdict Process Mediation Packages Verdict.ConcreteSemantics


open OriginalNullWitness OriginalNoiseAlternative.Noise

def noiseFor : Tri → SpectralSource
  | .pos => OriginalNoiseAlternative.Noise.spectral
  | _ => OriginalNullWitness.spectral

def witness (r : Row) : Model := alternative r.mechanism r.gie (noiseFor r.hybrid)

theorem noise_law (r : Row) :
    SpectralLaw (witness r).spectral ∧ HybridCouplingLaw (witness r) := by
  rcases r with ⟨med,a,o,t,c,k⟩
  cases c with
  | pos => exact ⟨OriginalNoiseAlternative.Noise.actual_spectral_law,rfl,rfl,trivial⟩
  | neg | unknown => exact ⟨OriginalNullWitness.actual_spectral_law,rfl,rfl,trivial⟩

theorem noise_signal (o : Tri) :
    thresholdCompatible o (predictedPSD (noiseFor o) HybridSpectralTest.testedFrequency)
      HybridSpectralTest.psdThreshold (HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold) := by
  cases o with
  | pos => exact actual_CQ_positive
  | neg => exact (actual_observation .gpt).2.2.2
  | unknown => trivial

theorem null_witness (r : Row) (hf : r.med ≠ .pos) (ho : r.order ≠ .pos)
    (hp : r.gie ≠ .pos ∨ (r.order = .unknown ∧ r.mechanism ≠ .seqAGBG)) :
    witness r ∈ B r ∧ NullDescription (witness r) := by
  have hr : r.gie = .pos → r.order = .unknown ∧ r.mechanism ≠ .seqAGBG := by
    intro he
    exact hp.resolve_left (fun hn => hn he)
  have hforce : thresholdCompatible r.med (forceSignal (witness r)) (1/40) (1/1000) := by
    cases hm : r.med with
    | pos => exact (hf hm).elim
    | neg => exact (actual_observation .gpt).1
    | unknown => trivial
  have hsource : SourceHypotheses r (witness r) :=
    ⟨⟨mechanism r.mechanism, fun hs =>
        alt_separable r.mechanism r.gie (noiseFor r.hybrid) (fun he => (hr he).2 hs)⟩,
      actual_newton_law,actual_generator_law,
      fun hk => ⟨actual_zych_law,shared_temporal_attachment,
        alt_separable r.mechanism r.gie (noiseFor r.hybrid) (fun he => hk (hr he).1)⟩,
      fun _ => noise_law r⟩
  exact ⟨⟨alt_admitted r (noiseFor r.hybrid),hsource,hforce,alt_gie r.mechanism r.gie (noiseFor r.hybrid),
    alt_temporal r.mechanism r.gie (noiseFor r.hybrid) r.order ho (fun he => (hr he).1),noise_signal r.hybrid⟩,
    alt_null r.mechanism r.gie (noiseFor r.hybrid)⟩

end SixBirdsQGGR.Completion.Reasons
