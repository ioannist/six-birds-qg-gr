import SixBirdsQGGR.Completion.NullCharacterization

/-! Primary reasons for the represented table and its additionally
tested comparison. Membership, nonemptiness, null alternatives and
coverage enter the ordered rule separately. -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Reasons
open Verdict Process Mediation Packages Verdict.ConcreteSemantics


def historical (r : Row) : Report :=
  if r.med ≠ .pos ∧ r.order ≠ .pos ∧
      (r.gie ≠ .pos ∨ (r.order = .unknown ∧ r.mechanism ≠ .seqAGBG)) then
    .undetermined .noContact
  else if r.mechanism = .direct then .undetermined .multipleLabels
  else .undetermined .unclassifiedModel

def additional (r : Row) : Report :=
  if r.med ≠ .pos ∧ r.order ≠ .pos ∧ r.gie ≠ .pos ∧ r.mechanism ≠ .direct then
    .undetermined .noContact
  else if r.mechanism = .direct then .undetermined .multipleLabels
  else .undetermined .unclassifiedModel

private theorem priority (S : Semantics Row Model) (r : Row) (P : Prop) [Decidable P]
    (hn : S.NullCompatible r ↔ P)
    (hi : S.RowNonempty r) (hc : S.Covered r ↔ r.mechanism = .direct)
    (hj : S.Supported r .join) (hq : S.Supported r .shadowQ) :
    S.report r = if P then .undetermined .noContact
      else if r.mechanism = .direct then .undetermined .multipleLabels
      else .undetermined .unclassifiedModel := by
  apply (S.report_eq_iff _ _).mpr
  split_ifs with h d
  · exact ⟨hi,hn.mpr h⟩
  · refine ⟨hi,mt hn.mp h,hc.mpr d,?_⟩
    rintro ⟨ell,he⟩
    exact (by decide : Label.join ≠ Label.shadowQ) (((he _).mp hj).trans ((he _).mp hq).symm)
  · exact ⟨hi,mt hn.mp h,mt hc.mp d⟩

private theorem pointwise (r : Row) :
    semantics.report r = historical r ∧ Earned.audited.report r = additional r := by
  obtain ⟨hn,ha⟩ := null_characterization r
  obtain ⟨hi,hc,_⟩ := Positive.row_consequences r
  obtain ⟨hs,hi',hc',_⟩ := Earned.full_row_return r
  constructor
  · apply priority semantics r _ hn hi hc
    · change Label.join ∈ V r
      rw [Positive.supported_exact]
      split <;> simp
    · change Label.shadowQ ∈ V r
      rw [Positive.supported_exact]
      split <;> simp
  · apply priority Earned.audited r _ ha hi' hc'
    · change Label.join ∈ {ell | Earned.audited.Supported r ell}
      rw [hs]
      split <;> simp
    · change Label.shadowQ ∈ {ell | Earned.audited.Supported r ell}
      rw [hs]
      split <;> simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem counts :
    (allRows.map historical).count (.undetermined .noContact) = 420 ∧
    (allRows.map historical).count (.undetermined .multipleLabels) = 255 ∧
    (allRows.map historical).count (.undetermined .unclassifiedModel) = 540 ∧
    (allRows.map additional).count (.undetermined .noContact) = 240 ∧
    (allRows.map additional).count (.undetermined .multipleLabels) = 405 ∧
    (allRows.map additional).count (.undetermined .unclassifiedModel) = 570 := by
  decide +kernel

theorem ordered_census :
    (∀ r : Row, semantics.report r = (if r.med ≠ .pos ∧ r.order ≠ .pos ∧ (r.gie ≠ .pos ∨ (r.order = .unknown ∧ r.mechanism ≠ .seqAGBG)) then
        .undetermined .noContact else if r.mechanism = .direct then
        .undetermined .multipleLabels else .undetermined .unclassifiedModel) ∧
      Earned.audited.report r = (if r.med ≠ .pos ∧ r.order ≠ .pos ∧ r.gie ≠ .pos ∧ r.mechanism ≠ .direct then
        .undetermined .noContact else if r.mechanism = .direct then
        .undetermined .multipleLabels else .undetermined .unclassifiedModel)) ∧
    (allRows.map semantics.report).count (.undetermined .noContact) = 420 ∧
    (allRows.map semantics.report).count (.undetermined .multipleLabels) = 255 ∧
    (allRows.map semantics.report).count (.undetermined .unclassifiedModel) = 540 ∧
    (allRows.map Earned.audited.report).count (.undetermined .noContact) = 240 ∧
    (allRows.map Earned.audited.report).count (.undetermined .multipleLabels) = 405 ∧
    (allRows.map Earned.audited.report).count (.undetermined .unclassifiedModel) = 570 := by
  refine ⟨pointwise,?_⟩
  rw [show semantics.report = historical from funext (fun r => (pointwise r).1),
    show Earned.audited.report = additional from funext (fun r => (pointwise r).2)]
  exact counts

end SixBirdsQGGR.Completion.Reasons
