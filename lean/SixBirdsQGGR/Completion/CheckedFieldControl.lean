import SixBirdsQGGR.Completion.CheckedFieldCircuit
import SixBirdsQGGR.Verdict.Positive.Output
import SixBirdsQGGR.Verdict.Positive.Settlement

/-!
Stage 4, proposal §6.2(v). The positive observation and both classicality
tests use the same Stage 2 field. This is a finite model control. It makes
no inference from the word to a measured gravitational interaction.
-/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Completion.CheckedField
open Verdict Verdict.ConcreteSemantics Mediation Mediation.FixedMediatorWords
open Mediation.NativeFullPreparationRecord Mediation.D2ActualAdapters

theorem signal_bound : (1 / 8 : ℝ) ≤ entanglementSignal model := by
  unfold entanglementSignal
  rw [field_marginal, QFT.actual_output_return]
  have hp : (Classification.partialTranspose Classification.onePairOutput.matrix).IsHermitian := by
    have hh : Classification.onePairOutput.matrixᴴ = Classification.onePairOutput.matrix :=
      Classification.onePairOutput.positive.isHermitian
    ext a b
    exact congrFun (congrFun hh (a.1,b.2)) (b.1,a.2)
  have ht : (Classification.partialTranspose Classification.onePairOutput.matrix).trace = 1 :=
    Classification.onePairOutput.trace_one
  have hw : (∑ i : Path, Complex.normSq (Classification.onePairNegativeVector i)) = 4 := by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Classification.onePairNegativeVector]
  have he := Positive.neg_rayleigh_le_negativity _ hp ht Classification.onePairNegativeVector
    (by rw [hw]; norm_num)
  rw [Classification.onePair_negative_quadratic, hw] at he
  norm_num at he ⊢
  exact he

theorem margin : 1 / 100 + 1 / 1000 < entanglementSignal model :=
  lt_of_lt_of_le (by norm_num) signal_bound

theorem member : model ∈ B row := by
  refine ⟨model_admitted, model_hypotheses, ?_, margin, trivial, trivial⟩
  change (1 / 40 : ℝ) + 1 / 1000 < forceSignal model
  rw [force_one]
  norm_num

/-- All the source data, the two distinct tests and the readout belong to
one experiment. In particular the field marginal is the physical projection
of this very D2 input and circuit. -/
def Control : Prop :=
  model ∈ B row ∧ classicality .qft model ∧ ¬ classicality .gpt model ∧
  QFT.ClQFT QFT.actual ∧ QFT.Med QFT.actual ∧ QFT.Ent QFT.actual ∧
  model.point.matter = QFT.actual.matter ∧ model.point.mediator = QFT.actual.field ∧
  model.core.word = QFT.actual.word.map code ∧
  (∀ i : Instruction, model.core.alphabet.lab (code i) = alphabet.lab i ∧
    ProcessEmbedding.globalOperation model.core.alphabet (code i) =
      ProcessEmbedding.globalOperation alphabet i) ∧
  FrozenCarrier.nativeOutput model.core model.point = QFT.nativeOutput QFT.actual ∧
  (FrozenCarrier.nativeOutput model.core model.point).marginalRight.matrix =
    QFT.quantumOutput QFT.actual ∧
  1 / 100 + 1 / 1000 < entanglementSignal model

theorem qft_control : Control :=
  ⟨member, rfl, full_field_not_gpt, QFT.gravity_classification QFT.actual,
    QFT.actual_mediated, QFT.actual_entangled, rfl, rfl, rfl, letter_return,
    full_output, field_marginal, margin⟩

/-- Keep the exact proposition proved by an existing delivery. -/
def content {p : Prop} (_h : p) : Prop := p

/-- Append the missing control to each original result. All hypotheses and
limitations of both assays are retained, including the physical guards. -/
theorem both_deliveries :
    (content Positive.calibrated_return.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0} ∧ Control) ∧
    (content Positive.empirical_return.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0} ∧ Control) :=
  ⟨⟨Positive.calibrated_return.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}, qft_control⟩,
   ⟨Positive.empirical_return.{0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0}, qft_control⟩⟩

end SixBirdsQGGR.Completion.CheckedField
