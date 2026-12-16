import SixBirdsQGGR.Mediation.Tier3AdmissionAdapter
import SixBirdsQGGR.Mediation.ConcreteTier3Records

/-! P4635 SOURCE ONLY: actual Stage-0 consumers of the accepted external
Tier-3 return interface. No circuit, conditional-state or recovery conclusion
is a model input. The first model is the actual two-copy dim16 circuit, with
all nonempty subsets, uniform four-label loss, tolerance zero and identity
access/future. The second is the actual 17-gate original-qubit model, for any
supplied fragment/task/time convention. Physical admission and persistence for
that second model remain explicit hypotheses. These instances do not replace
the full Tier-3 family or discharge D2.ADAPTERS/D2.SEPARATE. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.Stage0DilationInstances
open FixedMediatorWords ProcessEmbedding FullTier3RecordTransport Tier3AdmissionAdapter

namespace Copy
abbrev M := ConcreteTier3Records.M
abbrev Factors := ConcreteTier3Records.Factors

/-- The already-declared physical factorization and task, unchanged. Times
are arbitrary finite sets; future is identity at every natural-number time.
Domain=True is appropriate because score stationarity holds for all matrices. -/
def copyConvention (times : Finset ℕ) : Convention M Factors Path where
  layout := ConcreteTier3Records.coordinates
  access := fun _ s => ConcreteTier3Records.identityChannel
    (ConcreteTier3Records.SubsetCarrier s)
  effect := fun _ s => ConcreteTier3Records.effect s
  legal := fun _ s => ConcreteTier3Records.effect_legal s
  future := ConcreteTier3Records.future
  loss := ConcreteTier3Records.loss
  eligible := ConcreteTier3Records.eligible
  tolerance := 0
  times := times
  domain := fun _ => True

theorem copyConvention_readouts (times : Finset ℕ) :
    (copyConvention times).readouts = ConcreteTier3Records.readouts := rfl

/-- Actual four branch unitaries on the original M=Path×Path. -/
theorem copyBranch_valid (x : Path) : IsEncoding (P2606.branchOperator x) :=
  P2606.permutationOperator_valid (P2606.duplicateShift x)

/-- The chronological A-copy/B-copy schedule gives the whole controlled
operator, independently of mediator preparation and of all readout choices. -/
theorem copy_circuit_dictionary :
    circuit ConcreteTier3Records.alphabet ConcreteTier3Records.schedule =
      ControlledSchur.controlled P2606.branchOperator := by
  rw [ConcreteTier3Records.circuit_word, word_dictionary, P2606.copyWord_table]

/-- Constructed output from the actual circuit dictionary, never an input
record assuming the desired Stage-0 operator or conditional states. -/
theorem copy_returns (times : Finset ℕ) :
    Returns ConcreteTier3Records.alphabet ConcreteTier3Records.schedule
      P2606.branchOperator copyBranch_valid (copyConvention times) :=
  returns_of_circuit _ _ _ _ _ copy_circuit_dictionary

/-- Precisely two declared copy opcodes. -/
def copyDeclared : Finset (Fin 2) := {0,1}

/-- Restricted physical model stated directly on lab and local matrix;
there is no premise admitting every local unitary. -/
def copyAdmitted (l : Lab) (T : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  (l = .a ∧ T = ControlledSchur.controlled P2606.aControl) ∨
  (l = .b ∧ T = ControlledSchur.controlled P2606.bControl)

/-- Admission is exactly realization by one of the concrete two opcodes. -/
theorem copy_admitted_iff_opcode (l : Lab)
    (T : CMatrix (Qubit × M) (Qubit × M)) :
    copyAdmitted l T ↔ ∃ c : Fin 2,
      l = ConcreteTier3Records.lab c ∧ T = ConcreteTier3Records.operation c := by
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨0, h.1, h.2⟩
    · exact ⟨1, h.1, h.2⟩
  · rintro ⟨c,rfl,rfl⟩
    fin_cases c
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem copy_scheduled_admission :
    ScheduledAdmission ConcreteTier3Records.alphabet ConcreteTier3Records.schedule
      copyDeclared copyAdmitted := by
  constructor
  · intro c _hc
    fin_cases c <;> simp [copyDeclared]
  · intro c _hc
    apply (copy_admitted_iff_opcode _ _).mpr
    exact ⟨c,rfl,rfl⟩

/-- Every actual scheduled primitive has its declared admission, full
isometry law and spectator-identity AG/BG representation. -/
theorem copy_admitted_local_primitives :
    ∀ c ∈ ConcreteTier3Records.schedule,
      c ∈ copyDeclared ∧
      copyAdmitted (ConcreteTier3Records.alphabet.lab c)
        (ConcreteTier3Records.alphabet.operation c) ∧
      IsEncoding (globalOperation ConcreteTier3Records.alphabet c) ∧
      (globalOperation ConcreteTier3Records.alphabet c =
        ((1 : CMatrix Qubit Qubit) ⊗ₖ ConcreteTier3Records.alphabet.operation c).submatrix
          agLayout agLayout ∨
       globalOperation ConcreteTier3Records.alphabet c =
        ((1 : CMatrix Qubit Qubit) ⊗ₖ ConcreteTier3Records.alphabet.operation c).submatrix
          bgLayout bgLayout) :=
  scheduled_local_unitary_admitted _ _ _ _ copy_scheduled_admission

/-- This equality fixes the preparation used for the nontrivial records:
the original blank pure product environment, not every preparation. -/
theorem copy_stage0_states :
    (fun x => (stage0Conditional P2606.branchOperator copyBranch_valid
      P2606.environment x).matrix) = ConcreteTier3Records.recordStates := by
  funext x
  exact ((copy_returns ∅).conditional P2606.environment x).symm

theorem copy_stage0_basis (x : Path) :
    (stage0Conditional P2606.branchOperator copyBranch_valid P2606.environment x).matrix =
      (Density.basis (x,x)).matrix := by
  have hs := congrFun copy_stage0_states x
  exact hs.trans (ConcreteTier3Records.native_basis x)

/-- Actual ordinary-trace Stage-0 Gram; no rational surrogate is used. -/
theorem copy_stage0_gram :
    ControlledSchur.gram P2606.environment.matrix P2606.branchOperator = 1 := by
  have h := P2606.actual_gram_identity
  rw [P2606.copyWord_table] at h
  exact h

/-- Full complex matrix Schur/dephasing return on this actual preparation. -/
theorem copy_stage0_dephasing (times : Finset ℕ) (R : CMatrix Path Path) :
    partialTraceRight (circuit ConcreteTier3Records.alphabet ConcreteTier3Records.schedule *
      (R ⊗ₖ P2606.environment.matrix) *
      (circuit ConcreteTier3Records.alphabet ConcreteTier3Records.schedule)ᴴ) =
      Classification.dephase R := by
  rw [(copy_returns times).all_schur R P2606.environment.matrix,
    copy_stage0_gram, Classification.schur_identity_dephase]

/-- All eligible subsets use the SAME convention, task and label. -/
theorem copy_stage0_loss_zero (times : Finset ℕ) (n : ℕ)
    (s : Finset (Fin 2)) (hs : s ∈ (copyConvention times).eligible) :
    (copyConvention times).loss n s
      (observations (copyConvention times).readouts (copyConvention times).future
        (fun x => (stage0Conditional P2606.branchOperator copyBranch_valid
          P2606.environment x).matrix) n s) = 0 := by
  change ConcreteTier3Records.loss n s
    (observations ConcreteTier3Records.readouts ConcreteTier3Records.future
      (fun x => (stage0Conditional P2606.branchOperator copyBranch_valid
        P2606.environment x).matrix) n s) = 0
  rw [copy_stage0_states]
  exact ConcreteTier3Records.full_subset_loss_zero n s
    ((ConcreteTier3Records.eligible_coverage s).mp hs)

theorem copy_stage0_redundancy_two (times : Finset ℕ) (n : ℕ) :
    redundancy (copyConvention times).eligible
      (Recoverable ((copyConvention times).loss n)
        (observations (copyConvention times).readouts (copyConvention times).future
          (fun x => (stage0Conditional P2606.branchOperator copyBranch_valid
            P2606.environment x).matrix) n) (copyConvention times).tolerance) = 2 := by
  change redundancy ConcreteTier3Records.eligible
    (Recoverable (ConcreteTier3Records.loss n)
      (observations ConcreteTier3Records.readouts ConcreteTier3Records.future
        (fun x => (stage0Conditional P2606.branchOperator copyBranch_valid
          P2606.environment x).matrix) n) 0) = 2
  rw [copy_stage0_states]
  exact ConcreteTier3Records.redundancy_two n

/-- Persistence is derived for this model on independent arbitrary matrices.
Its proof does not assume the desired record score or just the blank state. -/
theorem copy_score_persistence (times : Finset ℕ) :
    ScorePersists (copyConvention times).readouts (copyConvention times).future
      (copyConvention times).loss (copyConvention times).eligible
      (copyConvention times).domain (copyConvention times).times :=
  ConcreteTier3Records.identity_score_persistence times

theorem copy_persistence_return (times : Finset ℕ) (sigma : Density M)
    (n : ℕ) (hn : n ∈ times) :
    redundancy (copyConvention times).eligible
      (Recoverable ((copyConvention times).loss n)
        (observations (copyConvention times).readouts (copyConvention times).future
          (nativeBlocks ConcreteTier3Records.alphabet ConcreteTier3Records.schedule sigma) n)
        (copyConvention times).tolerance) =
    redundancy (copyConvention times).eligible
      (Recoverable ((copyConvention times).loss 0)
        (baselineObservations (copyConvention times).readouts
          (fun x => (stage0Conditional P2606.branchOperator copyBranch_valid sigma x).matrix))
        (copyConvention times).tolerance) :=
  (copy_returns times).persistence (copy_score_persistence times)
    sigma (fun _ => True.intro) n hn

/-- One inhabited actual Stage-0 copy instance and all of its same-convention
returns. The nontrivial redundancy clause names its preparation explicitly. -/
theorem copy_stage0_instance (times : Finset ℕ) :
    ScheduledAdmission ConcreteTier3Records.alphabet ConcreteTier3Records.schedule
      copyDeclared copyAdmitted ∧
    Returns ConcreteTier3Records.alphabet ConcreteTier3Records.schedule
      P2606.branchOperator copyBranch_valid (copyConvention times) ∧
    ScorePersists (copyConvention times).readouts (copyConvention times).future
      (copyConvention times).loss (copyConvention times).eligible
      (copyConvention times).domain (copyConvention times).times ∧
    ∀ n, redundancy (copyConvention times).eligible
      (Recoverable ((copyConvention times).loss n)
        (observations (copyConvention times).readouts (copyConvention times).future
          (fun x => (stage0Conditional P2606.branchOperator copyBranch_valid
            P2606.environment x).matrix) n) (copyConvention times).tolerance) = 2 :=
  ⟨copy_scheduled_admission, copy_returns times, copy_score_persistence times,
    copy_stage0_redundancy_two times⟩
end Copy

section FullPreparation
universe v w z
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
variable {O : Type z} [Fintype O]

/-- Actual 17-gate operator table I,X,X,-X on the SAME original qubit M,
for every supplied physical fragment/task/time convention and every mediator
preparation. The borrowed-bit AB comparison is not a primitive instruction. -/
theorem full_preparation_returns (C : Convention Qubit F O) :
    Returns NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule
      Classification.onePairBranch Classification.onePairBranch_isometry C :=
  returns_of_circuit _ _ _ _ _ NativeFullPreparationRecord.circuit_dictionary

/-- External physical availability is checked on the actual scheduled
lab/matrix. No universal availability of local unitaries is required. -/
theorem full_preparation_admitted_adapter (C : Convention Qubit F O)
    (declared : Finset NativeFullPreparationRecord.Instruction)
    (admitted : Lab → CMatrix (Qubit × Qubit) (Qubit × Qubit) → Prop)
    (ha : ScheduledAdmission NativeFullPreparationRecord.alphabet
      NativeFullPreparationRecord.fullSchedule declared admitted) :
    (∀ c ∈ NativeFullPreparationRecord.fullSchedule,
      c ∈ declared ∧
      admitted (NativeFullPreparationRecord.alphabet.lab c)
        (NativeFullPreparationRecord.alphabet.operation c) ∧
      IsEncoding (globalOperation NativeFullPreparationRecord.alphabet c) ∧
      (globalOperation NativeFullPreparationRecord.alphabet c =
        ((1 : CMatrix Qubit Qubit) ⊗ₖ NativeFullPreparationRecord.alphabet.operation c).submatrix
          agLayout agLayout ∨
       globalOperation NativeFullPreparationRecord.alphabet c =
        ((1 : CMatrix Qubit Qubit) ⊗ₖ NativeFullPreparationRecord.alphabet.operation c).submatrix
          bgLayout bgLayout)) ∧
    Returns NativeFullPreparationRecord.alphabet NativeFullPreparationRecord.fullSchedule
      Classification.onePairBranch Classification.onePairBranch_isometry C :=
  ⟨scheduled_local_unitary_admitted _ _ _ _ ha, full_preparation_returns C⟩
end FullPreparation

end SixBirdsQGGR.Mediation.Stage0DilationInstances
end

#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copyConvention_readouts
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copyBranch_valid
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_returns
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_admitted_iff_opcode
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_scheduled_admission
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_admitted_local_primitives
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_stage0_states
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_stage0_basis
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_stage0_gram
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_stage0_dephasing
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_stage0_loss_zero
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_stage0_redundancy_two
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_score_persistence
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_persistence_return
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.Copy.copy_stage0_instance
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.full_preparation_returns
#print axioms SixBirdsQGGR.Mediation.Stage0DilationInstances.full_preparation_admitted_adapter
