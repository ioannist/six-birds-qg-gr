import SixBirdsQGGR.Completion.TransportSource
import SixBirdsQGGR.Verdict.Positive.Rows

/-! The 48-level mediator itself carries the order bit. Supply the
original supported constructor with the delayed model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process
open Integration.Stage4Argument
set_option maxRecDepth 4000
set_option smartUnfolding false

theorem buffered_headline :
    (∀ κ : Comparator, Buffered (delayed Positive.candidate) ∧
      delayed Positive.candidate ∈ B (OriginalDisjointControl.row κ) ∧
      ShadowGPredicate (delayed Positive.candidate) ∧
      Label.shadowG ∈ V (OriginalDisjointControl.row κ) ∧
      (delayed Positive.candidate).core.direct = none ∧
      Classification.SeparableMatrix (delayed Positive.candidate).point.matter.matrix ∧
      forceSignal (delayed Positive.candidate) = 1 ∧
      (527/5000 : ℝ) ≤ entanglementSignal (delayed Positive.candidate) ∧
      temporalCompatible .pos (delayed Positive.candidate) ∧
      (∀ z : Fin 2, bellMass (delayed Positive.candidate) (delayed Positive.candidate).point z =
        1/2 ∧ bellScore (delayed Positive.candidate) (delayed Positive.candidate).point z =
          Positive.sign z * (2 * Real.sqrt 2))) ∧
    (∀ r : Row, Nonempty (RowEvidence r)) := by
  have witnesses (κ : Comparator) :
      Buffered (delayed Positive.candidate) ∧
      delayed Positive.candidate ∈ B (OriginalDisjointControl.row κ) ∧
      ShadowGPredicate (delayed Positive.candidate) := by
    obtain ⟨h,hb,hc,_⟩ := buffered_return _ _ (Positive.in_B κ)
      candidate_source Positive.timing_law Positive.temporal_attachment
    exact ⟨h,hb,(hc .shadowG).2 Positive.shadow⟩
  constructor
  · intro κ
    obtain ⟨h,hb,hg⟩ := witnesses κ
    refine ⟨h,hb,hg,⟨_,hb,hg⟩,rfl,Positive.matter_sep,PositivePackage.Physics.actual_force_signal,
      ?_,Positive.temporal_positive,?_⟩
    · change (527 / 5000 : ℝ) ≤ entanglementSignal Positive.candidate
      rw [entanglementSignal,Positive.emission]
      exact Positive.result_negativity
    · intro z
      change bellMass Positive.candidate Positive.candidate.point z = _ ∧
        bellScore Positive.candidate Positive.candidate.point z = _
      rw [bellMass,bellScore,Positive.measured_selected]
      exact ⟨Positive.selected_mass z,Positive.selected_score z⟩
  · intro r
    obtain ⟨_,hb,hg⟩ := witnesses .gpt
    exact ⟨Instances.allRowsEvidence (.supported (delayed Positive.candidate) hb hg) r⟩

end SixBirdsQGGR.Completion.Gravity
