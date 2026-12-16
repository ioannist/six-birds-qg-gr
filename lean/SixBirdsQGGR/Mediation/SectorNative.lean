import SixBirdsQGGR.Mediation.NativeFullPreparationRecord
import SixBirdsQGGR.Mediation.NativeMediatorBasisTransport

/-! Constructed comparison on the original three-qubit carrier.
The sector map is the existing physical computational-record label, fixed
before evaluation. Its Gram has two nonempty blocks. The seventeen accepted
AG/BG operations implement the original I,X,X,-X branch model on the SAME
mediator. No circuit return, entanglement, or classicality verdict is an input.
Source construction; kernel and exact-model checks remain due.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Mediation.SectorNative
open FixedMediatorWords ProcessEmbedding
open Classification hiding Path

/-- The card's sector-Gram comparator, with its declared partition explicit. -/
def SectorDiagonal {S : Type*} (sector : Path → S) (G : CMatrix Path Path) : Prop :=
  ∀ x y, sector x ≠ sector y → G x y = 0

/-- Full scheduled coupling-algebra condition, independently of the Gram. -/
def CommutativeCoupling {C : Type*} (A : NativeAlphabet C Qubit) (s : List C) : Prop :=
  ∃ D : StarSubalgebra ℂ (CMatrix Qubit Qubit),
    (∀ a b : D, a*b=b*a) ∧
    ∀ c ∈ s, ∀ a b : Qubit,
      NativeMediatorBasisTransport.coefficient (A.operation c) a b ∈ D

abbrev alphabet := NativeFullPreparationRecord.alphabet
abbrev schedule := NativeFullPreparationRecord.fullSchedule

theorem schedule_length : schedule.length = 17 :=
  NativeFullPreparationRecord.fullSchedule_length

theorem primitive_local (c : NativeFullPreparationRecord.Instruction) :
    globalOperation alphabet c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ alphabet.operation c).submatrix agLayout agLayout ∨
    globalOperation alphabet c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ alphabet.operation c).submatrix bgLayout bgLayout :=
  globalOperation_local alphabet c

theorem primitive_valid (c : NativeFullPreparationRecord.Instruction) :
    IsEncoding (globalOperation alphabet c) := globalOperation_valid alphabet c

theorem circuit_return : circuit alphabet schedule = ControlledSchur.controlled onePairBranch :=
  NativeFullPreparationRecord.circuit_dictionary

theorem all_complex_joint_return (T : CMatrix (Whole Qubit) (Whole Qubit)) :
    circuit alphabet schedule * T * (circuit alphabet schedule)ᴴ =
      ControlledSchur.controlled onePairBranch * T *
        (ControlledSchur.controlled onePairBranch)ᴴ := by rw [circuit_return]

theorem all_complex_channel_return (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    partialTraceRight (circuit alphabet schedule * (R ⊗ₖ S) *
      (circuit alphabet schedule)ᴴ) =
    ControlledSchur.schur (ControlledSchur.gram S onePairBranch) R := by
  rw [circuit_return]
  exact ControlledSchur.partial_trace_schur onePairBranch R S

def output : Density Path :=
  (nativeState alphabet schedule (productInput.tensor onePairEnvironment)).marginalRight

theorem original_output_return : output.matrix = onePairOutput.matrix :=
  NativeFullPreparationRecord.native_density_return productInput onePairEnvironment

theorem sector_diagonal : SectorDiagonal onePairRecordLabel
    (ControlledSchur.gram onePairEnvironment.matrix onePairBranch) := by
  rw [onePair_gram]
  intro x y h
  exact if_neg h

theorem sector_nontrivial : onePairRecordLabel (0,0) ≠ onePairRecordLabel (1,1) := by
  norm_num [onePairRecordLabel]

theorem output_entangled : ¬ SeparableMatrix output.matrix := by
  rw [original_output_return]
  exact onePairOutput_not_separable

theorem actual_PPT_witness :
    star onePairNegativeVector ⬝ᵥ
      (partialTranspose output.matrix *ᵥ onePairNegativeVector) = (-1/2 : ℂ) := by
  rw [original_output_return]
  exact onePair_negative_quadratic

/-- A perfect physical record of the declared sector distinguishes 00 and11.
This does not assert perfect recovery of all four original path labels. -/
theorem original_binary_record :
    HasBinaryRecord
      (NativeFullPreparationRecord.conditionalState onePairEnvironment (0,0))
      (NativeFullPreparationRecord.conditionalState onePairEnvironment (1,1)) 0 :=
  NativeFullPreparationRecord.original_perfect_record

theorem full_coupling_not_commutative : ¬ CommutativeCoupling alphabet schedule := by
  rintro ⟨D,hD,hcoeff⟩
  have hsep := NativeMediatorBasisTransport.native_separable_of_commutative_couplingAlgebra
    alphabet D hD {c | c ∈ schedule} (fun c hc a b => hcoeff c hc a b)
    schedule (fun _ hc => hc) productInput productInput_separable onePairEnvironment
  exact output_entangled hsep

/-- The declared sector-Gram mediator comparison has a genuine full
local dilation: sector-diagonal Gram and an actual sector record coexist with
entanglement, while full coupling-algebra classicality fails. -/
theorem sector_comparator_counterinstance :
    SectorDiagonal onePairRecordLabel
      (ControlledSchur.gram onePairEnvironment.matrix onePairBranch) ∧
    ¬ SeparableMatrix output.matrix ∧ ¬ CommutativeCoupling alphabet schedule :=
  ⟨sector_diagonal,output_entangled,full_coupling_not_commutative⟩

end SixBirdsQGGR.Mediation.SectorNative

#print axioms SixBirdsQGGR.Mediation.SectorNative.schedule_length
#print axioms SixBirdsQGGR.Mediation.SectorNative.primitive_local
#print axioms SixBirdsQGGR.Mediation.SectorNative.primitive_valid
#print axioms SixBirdsQGGR.Mediation.SectorNative.circuit_return
#print axioms SixBirdsQGGR.Mediation.SectorNative.all_complex_joint_return
#print axioms SixBirdsQGGR.Mediation.SectorNative.all_complex_channel_return
#print axioms SixBirdsQGGR.Mediation.SectorNative.original_output_return
#print axioms SixBirdsQGGR.Mediation.SectorNative.sector_diagonal
#print axioms SixBirdsQGGR.Mediation.SectorNative.sector_nontrivial
#print axioms SixBirdsQGGR.Mediation.SectorNative.output_entangled
#print axioms SixBirdsQGGR.Mediation.SectorNative.actual_PPT_witness
#print axioms SixBirdsQGGR.Mediation.SectorNative.original_binary_record
#print axioms SixBirdsQGGR.Mediation.SectorNative.full_coupling_not_commutative
#print axioms SixBirdsQGGR.Mediation.SectorNative.sector_comparator_counterinstance
