import SixBirdsQGGR.Completion.NullSpectra

/-! Exact finite-row criteria, independent of any label on the alternative. -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Reasons
open Verdict Process Mediation Packages Verdict.ConcreteSemantics


/-- The historical and extra-test domains retain identical sensitivity,
noise and comparator tests. The two existential statements differ exactly
in the conditions shown. -/
theorem null_characterization (r : Row) :
    (semantics.NullCompatible r ↔ r.med ≠ .pos ∧ r.order ≠ .pos ∧
      (r.gie ≠ .pos ∨ (r.order = .unknown ∧ r.mechanism ≠ .seqAGBG))) ∧
    (Earned.audited.NullCompatible r ↔ r.med ≠ .pos ∧ r.order ≠ .pos ∧
      r.gie ≠ .pos ∧ r.mechanism ≠ .direct) := by
  refine ⟨⟨necessary r,?_⟩,⟨necessary_audited r,?_⟩⟩
  · rintro ⟨hf,ho,hp⟩
    exact ⟨trivial,witness r,null_witness r hf ho hp⟩
  · rintro ⟨hf,ho,hg,hd⟩
    obtain ⟨hc,hn⟩ := null_witness r hf ho (Or.inl hg)
    exact ⟨trivial,witness r,(Earned.passes r (witness r)).mpr
      ⟨hc,alt_separable r.mechanism r.gie (noiseFor r.hybrid) hg,fun he => (hd he).elim⟩,hn⟩

end SixBirdsQGGR.Completion.Reasons
