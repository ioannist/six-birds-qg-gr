import SixBirdsQGGR.Verdict.SharedShadowQGenerators
import SixBirdsQGGR.Verdict.SharedShadowQSignals
import SixBirdsQGGR.Verdict.OriginalDisjointCoverage

/-! The constructed shadow belongs to the original headline row for every
comparator, with the original source and observation hypotheses. -/
noncomputable section
set_option autoImplicit false
open scoped Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.SharedShadowQHeadline
open ConcreteSemantics Mediation Process SharedShadowQNative
open SharedShadowQCertificate (actual_admitted actual_shadowQ)
open SharedShadowQGenerators (actual_generator_law)
open SharedShadowQSignals (actual_force_signal actual_entanglement_signal actual_bell_mass actual_bell_score)

private theorem point_separable : Classification.SeparableMatrix rawPoint.matter.matrix := by
  have eq : matter.matrix = ((Density.basis (0 : Process.Qubit)).tensor (Density.basis (0 : Process.Qubit))).matrix := by
    change (Density.basis ((0, 0) : Classification.Path)).matrix = _
    rw [Density.basis_matrix]
    simp only [Density.tensor, Density.basis_matrix]
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Matrix.single_apply, Matrix.kroneckerMap_apply]
  change Classification.SeparableMatrix matter.matrix
  rw [eq]
  exact Classification.product_density_separable _ _

theorem actual_source_hypotheses (kappa : Comparator) :
    SourceHypotheses (OriginalDisjointControl.row kappa) model := by
  refine ⟨⟨rfl, fun _ => point_separable⟩, PositivePackage.Physics.actual_newton,
    actual_generator_law, fun _ => ⟨actual_zych_law, actual_shared_word, point_separable⟩, ?_⟩
  intro h
  exact (h rfl).elim

theorem actual_temporal_positive : temporalCompatible .pos model := by
  refine ⟨0, ?_, ?_⟩
  · rw [actual_bell_mass]
    norm_num [TemporalTest.branchSensitivity]
  · rw [actual_bell_score]
    change 2 + (1/100 : ℝ) < |-1681 * Real.sqrt 2 / 841|
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hp := Real.sqrt_nonneg (2 : ℝ)
    have h : (7/5 : ℝ) < Real.sqrt 2 := by nlinarith
    rw [abs_of_nonpos (by linarith : -1681 * Real.sqrt 2 / 841 ≤ 0)]
    linarith

theorem actual_observations (kappa : Comparator) :
    ObsCompatible model (OriginalDisjointControl.row kappa) := by
  refine ⟨?_, ?_, actual_temporal_positive, trivial⟩
  · change (1/40 : ℝ) + 1/1000 < forceSignal model
    rw [actual_force_signal]
    norm_num
  · change (1/100 : ℝ) + 1/1000 < entanglementSignal model
    rw [actual_entanglement_signal]
    norm_num

theorem actual_compatible (kappa : Comparator) : model ∈ B (OriginalDisjointControl.row kappa) :=
  ⟨actual_admitted (OriginalDisjointControl.row kappa), actual_source_hypotheses kappa,
    actual_observations kappa⟩

theorem shadowQ_member (kappa : Comparator) : Label.shadowQ ∈ V (OriginalDisjointControl.row kappa) :=
  ⟨model, actual_compatible kappa, actual_shadowQ⟩

theorem join_member (kappa : Comparator) : Label.join ∈ V (OriginalDisjointControl.row kappa) :=
  ⟨OriginalTOPlusCore.model, OriginalTOPlusCore.actual_compatible,
    OriginalTOPlusCore.JoinReturn.actual_JoinPredicate⟩

theorem foreclosure_absent (kappa : Comparator) :
    Label.foreclosure ∉ V (OriginalDisjointControl.row kappa) := by
  rintro ⟨_, _, h⟩
  exact OriginalDisjointCoverage.no_foreclosure kappa h

end SixBirdsQGGR.Verdict.SharedShadowQHeadline
