import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.D2FinalApplication
import SixBirdsQGGR.Mediation.SectorNative

/-! P6081 SOURCE ONLY / UNCOMPILED / UNACCEPTED.
Actual original D2.ADAPTERS returns for NC, sector and the adopted QFT
gravity-observation comparator. Full observable/dynamical Cl_alg is NOT
identified with the accepted narrower commuting-coupling-coefficient law.
No all-comparator completion assertion is made.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped Classical BigOperators Matrix Kronecker ComplexOrder InnerProductSpace

namespace SixBirdsQGGR.Mediation.D2ActualAdapters
open ProcessEmbedding FixedMediatorWords Tier3AdmissionAdapter FullTier3RecordTransport
open SixBirdsQGGR.Continuum C2KerrNativeCellQuantum
open OriginalNCQFTApplicability

namespace QFT

/-! Actual original-M model data, fixed before all classifications. The
complete mediator is singleton classical gravity PLUS the quantum occupation
field. Every bounded field observation remains available. Primitive word and
preparations, rather than any Ent/Cl/return equation, are stored here. -/
structure Model where
  matter : Density Path
  field : Density Qubit
  word : List NativeFullPreparationRecord.Instruction

def initial (W : Model) : Density (Whole Qubit) := W.matter.tensor W.field
def nativeOutput (W : Model) : Density (Whole Qubit) :=
  nativeState NativeFullPreparationRecord.alphabet W.word (initial W)
def physicalOutput (W : Model) : JointField →L[ℂ] JointField :=
  D2FinalApplication.physicalState NativeFullPreparationRecord.alphabet W.word (initial W)
def quantumOutput (W : Model) : CMatrix Path Path :=
  D2FinalApplication.quantumProjection (M := Qubit) (physicalOutput W)

/-- The adopted comparator observes the WHOLE independently specified gravity
subtheory of this FULL model. Its quantum field is not declared classical.
All gravity effects are legal, all actual Born returns match that subtheory,
its full observable algebra is central, and each primitive leaves it unchanged. -/
def ClQFT (W : Model) : Prop :=
  (∀ e : FiniteGPTMediation.ClassicalEffect PUnit.{1},
    (D2FinalApplication.gravityEffect e).IsPositive ∧
      (1-D2FinalApplication.gravityEffect e).IsPositive) ∧
  (∀ e : FiniteGPTMediation.ClassicalEffect PUnit.{1},
    FiniteOperator.readout (jointCode (M := Qubit)) (D2FinalApplication.gravityEffect e)
      (nativeOutput W).matrix =
      (FiniteGPTMediation.effectEvaluation e (D2FinalApplication.gravityProjection.{0} (physicalOutput W)) : ℂ)) ∧
  (∀ (e : FiniteGPTMediation.ClassicalEffect PUnit.{1}) (T : JointField →L[ℂ] JointField),
    (D2FinalApplication.gravityEffect e).comp T = T.comp (D2FinalApplication.gravityEffect e)) ∧
  (∀ c ∈ W.word,
    D2FinalApplication.gravityProjection.{0}
      (D2FinalApplication.physicalState NativeFullPreparationRecord.alphabet [c] (initial W)) =
        D2FinalApplication.gravityProjection.{0}
          (FiniteOperator.lift (jointCode (M := Qubit)) (initial W).matrix))

def Med (W : Model) : Prop :=
  Classification.SeparableMatrix W.matter.matrix ∧
    ScheduledAdmission NativeFullPreparationRecord.alphabet W.word W.word.toFinset
      DeclaredQuantumMediator.declaredQuantumPermitted

def Ent (W : Model) : Prop := ¬ Classification.SeparableMatrix (quantumOutput W)

theorem gravity_classification (W : Model) : ClQFT W := by
  refine ⟨D2FinalApplication.gravity_effect_legal,?_,D2FinalApplication.gravity_effect_central,?_⟩
  · intro e
    exact D2FinalApplication.gravity_parent_born NativeFullPreparationRecord.alphabet W.word (initial W) e
  · intro c _
    rfl

/-- SAME actual AB readout, not a Gram flag or a native state unrelated to
the full field. This consumes the checked full-field parent map. -/
theorem physical_quantum_return (W : Model) :
    (quantumOutput W) = ((nativeOutput W).marginalRight).matrix :=
  D2FinalApplication.actual_quantum_parent NativeFullPreparationRecord.alphabet W.word (initial W)

def actual : Model :=
  ⟨Classification.productInput,Classification.onePairEnvironment,NativeFullPreparationRecord.fullSchedule⟩

theorem actual_mediated : Med actual := by
  constructor
  · exact Classification.productInput_separable
  · constructor
    · intro c hc
      exact List.mem_toFinset.mpr hc
    · intro c _
      exact NativeFullPreparationRecord.alphabet.unitary c

theorem actual_output_return : (quantumOutput actual) = Classification.onePairOutput.matrix := by
  rw [physical_quantum_return]
  exact NativeFullPreparationRecord.native_density_return _ _

/-- Actual physical AB/mediator product, over EVERY occupation pair. Its
normal finite-ensemble interpretation is the checked product_ensemble_return;
the source input is already a Density and actual_mediated retains AB SEP. -/
theorem actual_initial_product (x y : Path) (n m : QFTHilbertReturn.Occupation) :
    QFTProductReturn.kernel (FiniteOperator.lift (jointCode (M := Qubit)) (initial actual).matrix)
      (x,n) (y,m) = actual.matter.matrix x y *
        QFTProductReturn.kernel
          (FiniteOperator.lift (mediatorCode (M := Qubit)) actual.field.matrix) n m :=
  QFTProductReturn.product_kernel_return actual.matter actual.field x y n m

theorem actual_entangled : Ent actual := by
  change ¬ Classification.SeparableMatrix (quantumOutput actual)
  rw [actual_output_return]
  exact Classification.onePairOutput_not_separable

theorem actual_negative_PPT :
    star Classification.onePairNegativeVector ⬝ᵥ
      (Classification.partialTranspose (quantumOutput actual) *ᵥ Classification.onePairNegativeVector) =
        (-1/2 : ℂ) := by
  rw [actual_output_return]
  exact Classification.onePair_negative_quadratic

/-- Incompatible classification under the adopted comparator on this actual
full-field model, not under Cl_GPT(full M) or class_full_M. -/
theorem actual_Cl_Med_Ent : ClQFT actual ∧ Med actual ∧ Ent actual :=
  ⟨gravity_classification actual,actual_mediated,actual_entangled⟩

theorem gravity_comparator_does_not_transfer_GGS :
    ¬ ∀ W : Model, ClQFT W → Med W → ¬ Ent W := by
  intro h
  exact h actual actual_Cl_Med_Ent.1 actual_Cl_Med_Ent.2.1 actual_Cl_Med_Ent.2.2

/-- Actual valid carrier/dilation accompanies the incompatible classification.
The original word, SAME M, initial product, full-H unitary, entire actual
field density and EVERY original Convention are retained. No favorable
readout is used to assert validity. Source-specific field dynamics are not
identified with this declared operational word. -/
theorem valid_dilation_counterinstance :
    (ClQFT actual ∧ Med actual ∧ Ent actual) ∧
    ((fieldWord NativeFullPreparationRecord.alphabet actual.word).adjoint.comp
      (fieldWord NativeFullPreparationRecord.alphabet actual.word) = 1 ∧
      (fieldWord NativeFullPreparationRecord.alphabet actual.word).comp
        (fieldWord NativeFullPreparationRecord.alphabet actual.word).adjoint = 1) ∧
    (physicalOutput actual) = FiniteOperator.lift (jointCode (M := Qubit)) (nativeOutput actual).matrix ∧
    (∀ (x y : Path) (n m : QFTHilbertReturn.Occupation),
      QFTProductReturn.kernel (FiniteOperator.lift (jointCode (M := Qubit)) (initial actual).matrix)
        (x,n) (y,m) = actual.matter.matrix x y *
          QFTProductReturn.kernel
            (FiniteOperator.lift (mediatorCode (M := Qubit)) actual.field.matrix) n m) ∧
    ∀ {K : Type} [Fintype K] [DecidableEq K]
      {F : K → Type} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
      {O : Type} [Fintype O] (C : Convention Qubit F O),
      Returns NativeFullPreparationRecord.alphabet actual.word Classification.onePairBranch
        Classification.onePairBranch_isometry C ∧
      ∀ σ : Density Qubit,
        physicalObservations C Classification.onePairBranch σ =
          observations C.readouts C.future
            (nativeBlocks NativeFullPreparationRecord.alphabet actual.word σ) := by
  refine ⟨actual_Cl_Med_Ent,actual_fieldWord_unitary _ _,actual_joint_density_return _ _ _,
    actual_initial_product,?_⟩
  intro K _ _ F _ _ O _ C
  exact ⟨Stage0DilationInstances.full_preparation_returns C,
    (source_application NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule
      Classification.onePairBranch Classification.onePairBranch_isometry
      NativeFullPreparationRecord.circuit_dictionary C).2.2⟩

end QFT

/-! Existing NC and sector alternatives are consumed, not rederived. These
two endpoints append their actual hypothesis-carrying original Convention
returns to the already checked comparator conclusions. -/
section NC
variable {G K : Type} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]
  {F : K → Type} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
  {O : Type} [Fintype O]

theorem NC_actual_direct_exclusion (D : NewtonCartanSourceDictionary.SourceTable G)
    (hD : NewtonCartanSourceDictionary.Regular D) (R : NCReadouts G K F O)
    (ρ : Density Path) (hρ : Classification.SeparableMatrix ρ.matrix)
    (p : FiniteGPTMediation.ClassicalState G) :
    Returns (NewtonCartanSourceDictionary.alphabet D) NewtonCartanSourceDictionary.schedule
      (NewtonCartanSourceDictionary.totalTable D) (NewtonCartanSourceDictionary.totalTable_valid D)
        R.convention ∧
    Classification.SeparableMatrix
      ((nativeState (NewtonCartanSourceDictionary.alphabet D) NewtonCartanSourceDictionary.schedule
        (ρ.tensor (FixedBackgroundNewtonCartan.backgroundDensity p))).marginalRight).matrix :=
  ⟨(actual_NC_physical_application D hD R).1,
    NewtonCartanSourceDictionary.actual_output_separable D ρ hρ p⟩
end NC

section Sector
variable {K : Type} [Fintype K] [DecidableEq K]
  {F : K → Type} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
  {O : Type} [Fintype O]

theorem sector_actual_counterinstance (C : Convention Qubit F O) :
    Returns SectorNative.alphabet SectorNative.schedule Classification.onePairBranch
      Classification.onePairBranch_isometry C ∧
    SectorNative.SectorDiagonal Classification.onePairRecordLabel
      (ControlledSchur.gram Classification.onePairEnvironment.matrix Classification.onePairBranch) ∧
    ¬ Classification.SeparableMatrix SectorNative.output.matrix ∧
    ¬ SectorNative.CommutativeCoupling SectorNative.alphabet SectorNative.schedule :=
  ⟨Stage0DilationInstances.full_preparation_returns C,
    SectorNative.sector_comparator_counterinstance⟩
end Sector

/-! No full Cl_alg theorem is exported. See DERIVATION.md: actual CP maps on
B(lab) tensor the complete commuting observable algebra require a faithful
state/effect/composite and classical-indexed-instrument dictionary. The
accepted coupling-membership sufficient condition is carried unchanged and
is not renamed to that broader classicality predicate. -/
end SixBirdsQGGR.Mediation.D2ActualAdapters

end
