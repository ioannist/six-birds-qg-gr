import SixBirdsQGGR.Completion.CheckedAssayRealizations
import SixBirdsQGGR.Verdict.Positive.Rows

/-! Return the actual decoded observation to the original argument. The
intended row determines the tests to be requested. Nothing in the signs
proof selects a record after looking at its outcome. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Completion.Assay
open Verdict Verdict.ConcreteSemantics Integration.Stage4Argument

open Adequacy

private theorem tested_at_decoded {r q : Row} {m : Model} (hm : Earned.tests r m)
    (he : q.mechanism = r.mechanism) (hb : m ∈ B q) :
    Earned.audited.Compatible q m :=
  (Earned.passes q m).mpr ⟨hb, hm.1, fun h => hm.2 (he.symm.trans h)⟩

theorem classified_acquisition :
    ∀ r : Row, ∃ m : Model, Eligible r m ∧ Earned.audited.Compatible r m ∧
      ENNReal.ofReal (19/20) ≤ (protocol r m).law ((protocol r m).Acquired r uniformResolution) ∧
      ∀ ω ∈ ((protocol r m).Acquired r uniformResolution),
        MaintainedAudit ((protocol r m).raw ω) r m ∧
        ∃ q, Records.classify ((protocol r m).raw ω) = .valid q ∧
          Earned.audited.Compatible q m ∧ q.comparator = r.comparator ∧
          q.mechanism = r.mechanism ∧ (r.med ≠ .unknown → q.med = r.med) ∧
          (r.gie ≠ .unknown → q.gie = r.gie) ∧ (r.order ≠ .unknown → q.order = r.order) ∧
          (r.hybrid ≠ .unknown → q.hybrid = r.hybrid) ∧
          ∀ ell, semantics.report q = .conclusive ell →
            certificate q ell m ∧ GuardLaw q m ∧ ConsumedCertificate q ell m := by
  intro r
  obtain ⟨m, hm, hc, sep⟩ := joint_acquisition.2 r
  obtain ⟨hp, ht, bound⟩ := joint_acquisition.1 r m hm
  refine ⟨m,hm,hc,bound,?_⟩
  intro ω hω
  obtain ⟨maint,q,decoded,hb,cert⟩ :=
    SixBirdsQGGR.Integration.Stage4Argument.assay_return
      (protocol r m) r uniformResolution ht hp ω hω
  obtain ⟨k,a⟩ := metadata r m hm ω q decoded
  obtain ⟨_,measuredTests,enclosed⟩ := hω
  obtain ⟨f,g,t,s⟩ := signs r m sep _ measuredTests enclosed q decoded
  exact ⟨maint,q,decoded,tested_at_decoded hm.inspection a hb,k,a,f,g,t,s,cert⟩

abbrev Experiment := {x : Row × Model // Eligible x.1 x.2}

def registered (i : Experiment) := protocol i.val.1 i.val.2

theorem coverage :
    AdequacyProtocolCoverage registered (fun _ _ => uniformResolution) := by
  intro _ r _
  obtain ⟨m,hm,_⟩ := joint_acquisition.2 r
  exact Or.inr ⟨⟨(r,m),hm⟩,(joint_acquisition.1 r m hm).2.1⟩

/-- Feed the five target families to the original Stage 4 delivery. The
table and its reasons remain those of the original frozen semantics. -/
def joint_delivery :=
  argument_delivery_with_assays Positive.allRowsEvidence_unconditional registered
    (fun _ _ => uniformResolution) coverage
    (fun i => (joint_acquisition.1 _ _ i.property).1)

#print axioms classified_acquisition
#print axioms coverage
#print axioms joint_delivery


end SixBirdsQGGR.Completion.Assay
