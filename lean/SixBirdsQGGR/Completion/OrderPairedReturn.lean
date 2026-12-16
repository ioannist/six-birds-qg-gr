import SixBirdsQGGR.Completion.OrderPairedTrials

/-! Decode one acquired record twice using the same Stage 4 classifier.
The first experiment admits a join. The second lacks a matching package
at every decoded row. Both meet the maintained conditions. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay.Capability
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

open Process Mediation Packages Mediation.FixedMediatorWords RowWitnesses RowTransports
open Earned


open Adequacy

private theorem tested_at_decoded {r q : Row} {m : Model} (hm : Earned.tests r m)
    (he : q.mechanism = r.mechanism) (hb : m ∈ B q) :
    Earned.audited.Compatible q m :=
  (Earned.passes q m).mpr ⟨hb, hm.1, fun h => hm.2 (he.symm.trans h)⟩

theorem same_record :
    ∀ r : Row, ∃ m : Model, Pair r m ∧
      (protocol r m).raw = (protocol r (fixed m)).raw ∧ law m = law (fixed m) ∧
      (∀ f : Measure Data → ℝ, 1/2 ≤ max (1 - f (law m)) (f (law (fixed m)))) ∧
      ENNReal.ofReal (19/20) ≤ (protocol r m).law ((protocol r m).Acquired r uniformResolution) ∧
      ∀ ω ∈ ((protocol r m).Acquired r uniformResolution),
        MaintainedAudit ((protocol r m).raw ω) r m ∧
        MaintainedAudit ((protocol r m).raw ω) r (fixed m) ∧
        ∃ q, Records.classify ((protocol r m).raw ω) = .valid q ∧
          Earned.audited.Compatible q m ∧ Earned.audited.Compatible q (fixed m) ∧
          q.comparator = r.comparator ∧ q.mechanism = r.mechanism ∧
          (r.med ≠ .unknown → q.med = r.med) ∧ (r.gie ≠ .unknown → q.gie = r.gie) ∧
          (r.order ≠ .unknown → q.order = r.order) ∧
          (r.hybrid ≠ .unknown → q.hybrid = r.hybrid) ∧
          certificate q .join m ∧
          (∀ ell, certificate q ell (fixed m) ↔ ell = .foreclosure ∧ q.mechanism = .direct) := by
  intro r
  obtain ⟨m,hp,hj,_,he,hf⟩ := prepared_split r
  obtain ⟨hm,ht,bound⟩ := joint_acquisition.1 r m hp.first
  obtain ⟨hm',ht',_⟩ := joint_acquisition.1 r (fixed m) hp.second
  refine ⟨m,hp,hp.raw,he,hf,bound,?_⟩
  intro ω hω
  obtain ⟨maint,q,decoded,hb,_⟩ :=
    SixBirdsQGGR.Integration.Stage4Argument.assay_return
      (protocol r m) r uniformResolution ht hm ω hω
  have hω' : ω ∈ ((protocol r (fixed m)).Acquired r uniformResolution) := hp.acquired ▸ hω
  obtain ⟨maint',q',decoded',hb',_⟩ :=
    SixBirdsQGGR.Integration.Stage4Argument.assay_return
      (protocol r (fixed m)) r uniformResolution ht' hm' ω hω'
  rw [← hp.raw,decoded] at decoded'
  injection decoded' with eq
  subst q'
  obtain ⟨k,a⟩ := metadata r m hp.first ω q decoded
  obtain ⟨_,measuredTests,enclosed⟩ := hω
  obtain ⟨f,g,t,s⟩ := signs r m hp.separated _ measuredTests enclosed q decoded
  exact ⟨maint,maint',q,decoded,tested_at_decoded hp.first.inspection a hb,
    tested_at_decoded hp.second.inspection a hb',k,a,f,g,t,s,hj,
    fixed_labels r q m hp.first.admission hp.coherent⟩

#print axioms same_record

end SixBirdsQGGR.Completion.Assay.Capability
