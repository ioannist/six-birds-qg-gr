import SixBirdsQGGR.Verdict.Positive.Observations
import SixBirdsQGGR.Verdict.Positive.Lawful
import SixBirdsQGGR.Verdict.Instances

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Integration.Stage4Argument

/-- All three positive observations, with the original temporal source and
quantum background, and descent on the same candidate. The comparator
is the name of a test. No GPT-classicality assumption is made. -/
theorem headline_witness (κ : Comparator) :
    candidate ∈ B (OriginalDisjointControl.row κ) ∧ ShadowGPredicate candidate :=
  ⟨in_B κ,shadow⟩

theorem headline_supported (κ : Comparator) :
    Label.shadowG ∈ V (OriginalDisjointControl.row κ) := ⟨candidate,headline_witness κ⟩

def headlineShadowG : Membership (OriginalDisjointControl.row .gpt) .shadowG :=
  .supported candidate (in_B .gpt) shadow

/-- The original table at every row. This supplies a compatible model
for one more label and does not assert uniqueness of any label. -/
def allRowsEvidence_unconditional (r : Row) : RowEvidence r :=
  Instances.allRowsEvidence headlineShadowG r

theorem rows_return : ∀ r : Row, Nonempty (RowEvidence r) :=
  fun r => ⟨allRowsEvidence_unconditional r⟩


/-- The full existential label census, including the 45 entries previously
conditional on one membership. Semantic coverage is independent of this
equality, and fails on every non-direct row. -/
theorem supported_exact (r : Row) :
    V r = if r.mechanism = .direct then
      {Label.join, Label.shadowQ, Label.shadowG, Label.foreclosure}
    else {Label.join, Label.shadowQ, Label.shadowG} := by
  by_cases h : r.mechanism = .seqAGBG ∧ r.gie = .pos ∧ r.order = .pos
  · have hn : r.mechanism ≠ .direct := by rw [h.1]; decide
    rw [if_neg hn,← (allRowsEvidence_unconditional r).labels_exact]
    ext ell
    cases ell <;>
      simp [RowEvidence.labels,allRowsEvidence_unconditional,Instances.allRowsEvidence,h,
        Instances.headlineShadowGMembership,headlineShadowG,Instances.foreclosureMembership]
  · exact Instances.nonHeadline_supported_exact r h

theorem row_consequences (r : Row) :
    semantics.RowNonempty r ∧ (semantics.Covered r ↔ r.mechanism = .direct) ∧
    ∀ ell, semantics.report r ≠ .conclusive ell :=
  ⟨Instances.every_row_inhabited r, Instances.covered_iff_direct r,Instances.no_row_conclusive r⟩

