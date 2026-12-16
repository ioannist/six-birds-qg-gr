import SixBirdsQGGR.Mediation.RetainedQubitFamilies
import SixBirdsQGGR.Mediation.FixedMediatorLocalRecordWord

/-!
P2634 UNEXECUTED SOURCE. Native primitive-matrix/schedule adapter and actual
applicability on three retained qubit families. No locality, table equality,
Gram, channel return or full dilation is an input field. Arbitrary local
path-mixing matrices remain in the native layer; only the proved controlled
opcode instances receive the word-core branch/Schur return. No direct AB
instruction, arbitrary external-U synthesis, official R_delta or full D2 claim.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.ProcessEmbedding
open FixedMediatorWords

inductive Lab where
  | a | b

/-- Actual local operation data. Primitive isometry is legitimate input;
global locality and process/channel identities are derived below. -/
structure NativeAlphabet (Code M : Type*) [Fintype M] [DecidableEq M] where
  lab : Code → Lab
  operation : Code → CMatrix (Qubit × M) (Qubit × M)
  unitary : ∀ c, IsEncoding (operation c)

section Native
variable {Code M : Type*} [Fintype M] [DecidableEq M]

def globalOperation (A : NativeAlphabet Code M) (c : Code) : CMatrix (Whole M) (Whole M) :=
  match A.lab c with
  | .a => ((1 : CMatrix Qubit Qubit) ⊗ₖ A.operation c).submatrix agLayout agLayout
  | .b => ((1 : CMatrix Qubit Qubit) ⊗ₖ A.operation c).submatrix bgLayout bgLayout

theorem globalOperation_local (A : NativeAlphabet Code M) (c : Code) :
    globalOperation A c = ((1 : CMatrix Qubit Qubit) ⊗ₖ A.operation c).submatrix agLayout agLayout ∨
    globalOperation A c = ((1 : CMatrix Qubit Qubit) ⊗ₖ A.operation c).submatrix bgLayout bgLayout := by
  unfold globalOperation
  cases A.lab c
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem reindexed_local_valid (T : CMatrix (Qubit × M) (Qubit × M))
    (hT : IsEncoding T) (e : Whole M ≃ Qubit × (Qubit × M)) :
    IsEncoding (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix e e) := by
  change (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix e e)ᴴ *
    (((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix e e) = 1
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  have ht : ((1 : CMatrix Qubit Qubit) ⊗ₖ T)ᴴ *
      ((1 : CMatrix Qubit Qubit) ⊗ₖ T) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, show Tᴴ * T = 1 from hT,
      Matrix.one_kronecker_one]
  rw [ht, Matrix.submatrix_one_equiv]

theorem globalOperation_valid (A : NativeAlphabet Code M) (c : Code) :
    IsEncoding (globalOperation A c) := by
  unfold globalOperation
  cases A.lab c
  · exact reindexed_local_valid _ (A.unitary c) agLayout
  · exact reindexed_local_valid _ (A.unitary c) bgLayout

/-- Chronological schedule: its first primitive is the rightmost factor. -/
noncomputable def circuit (A : NativeAlphabet Code M) : List Code → CMatrix (Whole M) (Whole M)
  | [] => 1
  | c :: s => circuit A s * globalOperation A c

theorem circuit_valid (A : NativeAlphabet Code M) (s : List Code) : IsEncoding (circuit A s) := by
  induction s with
  | nil =>
    change (1 : CMatrix (Whole M) (Whole M))ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  | cons c s ih => exact encoding_mul _ _ ih (globalOperation_valid A c)

def nativeState (A : NativeAlphabet Code M) (s : List Code) (τ : Density (Whole M)) :
    Density (Whole M) := τ.encode (circuit A s) (circuit_valid A s)

theorem nativeState_nil (A : NativeAlphabet Code M) (τ : Density (Whole M)) :
    (nativeState A [] τ).matrix = τ.matrix := by
  change (1 : CMatrix (Whole M) (Whole M)) * τ.matrix * 1ᴴ = τ.matrix
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The constructed composite density has the actual chronological step law. -/
theorem nativeState_step (A : NativeAlphabet Code M) (c : Code) (s : List Code)
    (τ : Density (Whole M)) :
    (nativeState A (c :: s) τ).matrix =
      (nativeState A s (τ.encode (globalOperation A c) (globalOperation_valid A c))).matrix := by
  change (circuit A s * globalOperation A c) * τ.matrix *
      (circuit A s * globalOperation A c)ᴴ =
    circuit A s * (globalOperation A c * τ.matrix * (globalOperation A c)ᴴ) * (circuit A s)ᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem initial_product (α β : Density Qubit) (σ : Density M) :
    Classification.SeparableMatrix (α.tensor β).matrix ∧
      ((α.tensor β).tensor σ).matrix = (α.tensor β).matrix ⊗ₖ σ.matrix :=
  ⟨Classification.product_density_separable α β, rfl⟩
end Native

/-- Explicit mediated instructions; there is no direct AB instruction. -/
inductive Opcode where
  | ax | az | ah | bx | bz | bh
  deriving DecidableEq

def qubitLetter : Opcode → Letter Qubit
  | .ax => .ag RetainedQubitFamilies.xSwitch
  | .az => .ag RetainedQubitFamilies.zSwitch
  | .ah => .ag SixBirdsQGGR.P2574.hSwitch
  | .bx => .bg RetainedQubitFamilies.xSwitch
  | .bz => .bg RetainedQubitFamilies.zSwitch
  | .bh => .bg SixBirdsQGGR.P2574.hSwitch

def qubitLab : Opcode → Lab
  | .ax | .az | .ah => .a
  | .bx | .bz | .bh => .b

def qubitLocalOperation : Opcode → CMatrix (Qubit × Qubit) (Qubit × Qubit)
  | .ax | .bx => ControlledSchur.controlled RetainedQubitFamilies.xSwitch
  | .az | .bz => ControlledSchur.controlled RetainedQubitFamilies.zSwitch
  | .ah | .bh => ControlledSchur.controlled SixBirdsQGGR.P2574.hSwitch

theorem qubitLocalOperation_valid (c : Opcode) : IsEncoding (qubitLocalOperation c) := by
  cases c
  · exact ControlledSchur.controlled_isometry _ RetainedQubitFamilies.xSwitch_valid
  · exact ControlledSchur.controlled_isometry _ RetainedQubitFamilies.zSwitch_valid
  · exact ControlledSchur.controlled_isometry _ SixBirdsQGGR.P2574.hSwitch_valid
  · exact ControlledSchur.controlled_isometry _ RetainedQubitFamilies.xSwitch_valid
  · exact ControlledSchur.controlled_isometry _ RetainedQubitFamilies.zSwitch_valid
  · exact ControlledSchur.controlled_isometry _ SixBirdsQGGR.P2574.hSwitch_valid

def qubitAlphabet : NativeAlphabet Opcode Qubit :=
  ⟨qubitLab, qubitLocalOperation, qubitLocalOperation_valid⟩

/-- Applicability is proved from the actual native matrices, not a field. -/
theorem qubit_operation_dictionary (c : Opcode) :
    globalOperation qubitAlphabet c = gate (qubitLetter c) := by
  cases c <;> rfl

theorem qubitLetter_valid (c : Opcode) : LegalLetter (qubitLetter c) := by
  cases c
  · exact RetainedQubitFamilies.xSwitch_valid
  · exact RetainedQubitFamilies.zSwitch_valid
  · exact SixBirdsQGGR.P2574.hSwitch_valid
  · exact RetainedQubitFamilies.xSwitch_valid
  · exact RetainedQubitFamilies.zSwitch_valid
  · exact SixBirdsQGGR.P2574.hSwitch_valid

def compile (s : List Opcode) : List (Letter Qubit) := s.map qubitLetter

theorem compile_legal (s : List Opcode) : LegalWord (compile s) := by
  intro l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  exact qubitLetter_valid c

theorem circuit_word_dictionary (s : List Opcode) :
    circuit qubitAlphabet s = wordMatrix (compile s) := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    change circuit qubitAlphabet s * globalOperation qubitAlphabet c =
      wordMatrix (compile s) * gate (qubitLetter c)
    rw [ih, qubit_operation_dictionary]

def processBranch (s : List Opcode) : Path → CMatrix Qubit Qubit := wordBranch (compile s)
def processGram (s : List Opcode) (σ : Density Qubit) : CMatrix Path Path :=
  ControlledSchur.gram σ.matrix (processBranch s)

theorem processBranch_valid (s : List Opcode) (x : Path) : IsEncoding (processBranch s x) :=
  word_branch_valid (compile s) (compile_legal s) x

theorem process_full_return (s : List Opcode) (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    circuit qubitAlphabet s * (R ⊗ₖ S) * (circuit qubitAlphabet s)ᴴ =
      ControlledSchur.controlled (processBranch s) * (R ⊗ₖ S) *
        (ControlledSchur.controlled (processBranch s))ᴴ := by
  rw [circuit_word_dictionary]
  exact full_return (compile s) R S

theorem process_all_complex_return (s : List Opcode) (R : CMatrix Path Path)
    (S : CMatrix Qubit Qubit) :
    partialTraceRight (circuit qubitAlphabet s * (R ⊗ₖ S) * (circuit qubitAlphabet s)ᴴ) =
      ControlledSchur.schur (ControlledSchur.gram S (processBranch s)) R := by
  rw [circuit_word_dictionary]
  exact schur_return (compile s) R S

theorem processGram_entry (s : List Opcode) (σ : Density Qubit) (x y : Path) :
    processGram s σ x y = Matrix.trace (σ.matrix * (processBranch s y)ᴴ * processBranch s x) := rfl

theorem process_all_matrix_return (s : List Opcode) (R : CMatrix Path Path) (σ : Density Qubit) :
    partialTraceRight (circuit qubitAlphabet s * (R ⊗ₖ σ.matrix) * (circuit qubitAlphabet s)ᴴ) =
      ControlledSchur.schur (processGram s σ) R := by
  rw [circuit_word_dictionary]
  exact schur_return (compile s) R σ.matrix

theorem native_word_return (s : List Opcode) (τ : Density (Whole Qubit)) :
    (nativeState qubitAlphabet s τ).matrix = (runDensity (compile s) (compile_legal s) τ).matrix := by
  change circuit qubitAlphabet s * τ.matrix * (circuit qubitAlphabet s)ᴴ = _
  rw [run_matrix, circuit_word_dictionary]

theorem native_reduced_return (s : List Opcode) (ρ : Density Path) (σ : Density Qubit) :
    ((nativeState qubitAlphabet s (ρ.tensor σ)).marginalRight).matrix =
      ControlledSchur.schur (processGram s σ) ρ.matrix := by
  change partialTraceRight (circuit qubitAlphabet s * (ρ.matrix ⊗ₖ σ.matrix) *
    (circuit qubitAlphabet s)ᴴ) = _
  exact process_all_matrix_return s ρ.matrix σ

def processConditional (s : List Opcode) (σ : Density Qubit) (x : Path) : Density Qubit :=
  conditional (compile s) (compile_legal s) σ x

/-- Same-circuit prepared path block, before any fragment/readout is applied. -/
theorem native_conditional_return (s : List Opcode) (σ : Density Qubit) (x : Path) :
    pathBlock (nativeState qubitAlphabet s ((pathDensity x).tensor σ)).matrix x =
      (processConditional s σ x).matrix := by
  rw [native_word_return]
  exact conditional_return (compile s) (compile_legal s) σ x

def Available (declared : Finset Opcode) (s : List Opcode) : Prop := ∀ c ∈ s, c ∈ declared

/-- External primitive availability is a separate hypothesis. Locality is
already proved for the actual matrix; it is not hidden in this predicate. -/
theorem external_primitive_admission (declared : Finset Opcode) (s : List Opcode)
    (admitted : CMatrix (Whole Qubit) (Whole Qubit) → Prop)
    (hdeclared : ∀ c ∈ declared, admitted (globalOperation qubitAlphabet c))
    (hs : Available declared s) : ∀ c ∈ s, admitted (globalOperation qubitAlphabet c) := by
  intro c hc
  exact hdeclared c (hs c hc)

def xzAlphabet : Finset Opcode := {.az, .bx}
def recordAlphabet : Finset Opcode := {.bx, .ax, .bh, .az}
def pauliSchedule : List Opcode := [.az, .bx]
def phaseSchedule : List Opcode := [.az, .bx, .az, .bx]
def recordSchedule : List Opcode := [.bx, .ax, .bh, .az, .bh, .az]

theorem pauli_available : Available xzAlphabet pauliSchedule := by
  intro c hc
  simp only [pauliSchedule, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [xzAlphabet]

theorem phase_available : Available xzAlphabet phaseSchedule := by
  intro c hc
  simp only [phaseSchedule, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp [xzAlphabet]

theorem record_available : Available recordAlphabet recordSchedule := by
  intro c hc
  simp only [recordSchedule, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [recordAlphabet]

theorem pauli_compiles : compile pauliSchedule = RetainedQubitFamilies.pauliWord := rfl
theorem phase_compiles : compile phaseSchedule = RetainedQubitFamilies.phaseWord := rfl
theorem record_compiles : compile recordSchedule = SixBirdsQGGR.P2574.recordWord := rfl

theorem pauli_branch : processBranch pauliSchedule = Classification.pauliBranch := RetainedQubitFamilies.pauliWord_table
theorem phase_branch : processBranch phaseSchedule = RetainedQubitFamilies.phaseBranch := RetainedQubitFamilies.phaseWord_table

theorem pauli_model_full (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    circuit qubitAlphabet pauliSchedule * (R ⊗ₖ S) * (circuit qubitAlphabet pauliSchedule)ᴴ =
      ControlledSchur.controlled Classification.pauliBranch * (R ⊗ₖ S) *
        (ControlledSchur.controlled Classification.pauliBranch)ᴴ := by
  rw [process_full_return, pauli_branch]

theorem phase_model_full (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    circuit qubitAlphabet phaseSchedule * (R ⊗ₖ S) * (circuit qubitAlphabet phaseSchedule)ᴴ =
      ControlledSchur.controlled RetainedQubitFamilies.phaseBranch * (R ⊗ₖ S) *
        (ControlledSchur.controlled RetainedQubitFamilies.phaseBranch)ᴴ := by
  rw [process_full_return, phase_branch]

theorem pauli_model_native (ρ : Density Path) :
    ((nativeState qubitAlphabet pauliSchedule (ρ.tensor Classification.mixedEnvironment)).marginalRight).matrix =
      (ControlledSchur.dilationDensity Classification.mixedEnvironment Classification.pauliBranch
        Classification.pauliBranch_isometry ρ).matrix :=
  congrArg partialTraceRight (pauli_model_full ρ.matrix Classification.mixedEnvironment.matrix)

theorem phase_model_native (ρ : Density Path) (σ : Density Qubit) :
    ((nativeState qubitAlphabet phaseSchedule (ρ.tensor σ)).marginalRight).matrix =
      (ControlledSchur.dilationDensity σ RetainedQubitFamilies.phaseBranch RetainedQubitFamilies.phaseBranch_valid ρ).matrix :=
  congrArg partialTraceRight (phase_model_full ρ.matrix σ.matrix)

theorem record_model_full (R : CMatrix Path Path) :
    circuit qubitAlphabet recordSchedule * (R ⊗ₖ Classification.onePairEnvironment.matrix) *
      (circuit qubitAlphabet recordSchedule)ᴴ =
    ControlledSchur.controlled Classification.onePairBranch *
      (R ⊗ₖ Classification.onePairEnvironment.matrix) *
        (ControlledSchur.controlled Classification.onePairBranch)ᴴ := by
  rw [circuit_word_dictionary]
  exact SixBirdsQGGR.P2574.fixed_preparation_full_return R

theorem record_model_native (ρ : Density Path) :
    ((nativeState qubitAlphabet recordSchedule (ρ.tensor Classification.onePairEnvironment)).marginalRight).matrix =
      (ControlledSchur.dilationDensity Classification.onePairEnvironment Classification.onePairBranch
        Classification.onePairBranch_isometry ρ).matrix :=
  congrArg partialTraceRight (record_model_full ρ.matrix)

theorem pauli_same_effect (x : Path) (E : CMatrix Qubit Qubit) :
    Classification.born (processConditional pauliSchedule Classification.mixedEnvironment x) E =
      Classification.born (Classification.pauliConditional x) E := RetainedQubitFamilies.pauli_every_original_effect x E

theorem phase_same_conditional (σ : Density Qubit) (x : Path) :
    (processConditional phaseSchedule σ x).matrix = σ.matrix := RetainedQubitFamilies.phase_conditional_unchanged σ x

theorem record_same_effect (x : Path) (E : CMatrix Qubit Qubit) :
    Classification.born (processConditional recordSchedule Classification.onePairEnvironment x) E =
      Classification.born (Classification.onePairConditional x) E := SixBirdsQGGR.P2574.every_original_effect x E

theorem record_perfect_binary : Classification.HasBinaryRecord
    (processConditional recordSchedule Classification.onePairEnvironment (0,0))
    (processConditional recordSchedule Classification.onePairEnvironment (1,1)) 0 :=
  SixBirdsQGGR.P2574.retained_perfect_binary_record

theorem pauli_no_binary_record (x y : Path) (δ : ℝ) (hδ : δ < 1/2) :
    ¬ Classification.HasBinaryRecord
      (processConditional pauliSchedule Classification.mixedEnvironment x)
      (processConditional pauliSchedule Classification.mixedEnvironment y) δ :=
  RetainedQubitFamilies.pauli_actual_no_binary_record x y δ hδ

theorem phase_native_entangles (σ : Density Qubit) :
    ¬ Classification.SeparableMatrix
      ((nativeState qubitAlphabet phaseSchedule (Classification.productInput.tensor σ)).marginalRight).matrix := by
  change ¬ Classification.SeparableMatrix (partialTraceRight
    (nativeState qubitAlphabet phaseSchedule (Classification.productInput.tensor σ)).matrix)
  rw [native_word_return]
  exact RetainedQubitFamilies.phase_output_not_separable σ

theorem record_native_entangles :
    ¬ Classification.SeparableMatrix
      ((nativeState qubitAlphabet recordSchedule
        (Classification.productInput.tensor Classification.onePairEnvironment)).marginalRight).matrix := by
  change ¬ Classification.SeparableMatrix (partialTraceRight
    (nativeState qubitAlphabet recordSchedule
      (Classification.productInput.tensor Classification.onePairEnvironment)).matrix)
  rw [native_word_return]
  exact SixBirdsQGGR.P2574.retained_entangled_output

theorem record_other_preparation_mismatch :
    ControlledSchur.gram (Density.basis (1 : Qubit)).matrix (processBranch recordSchedule) (1,1) (0,1) ≠
      ControlledSchur.gram (Density.basis (1 : Qubit)).matrix Classification.onePairBranch (1,1) (0,1) :=
  SixBirdsQGGR.P2574.other_preparation_gram_mismatch

/-! External Tier3 slots. Fragment access uses an explicit physical tensor
factorization, ordinary trace of its complement, then a declared fragment
Kraus channel and legal POVM. Recovery/persistence are conditional premises
on these outputs, never locality/process/channel premises. -/
structure FragmentReadout (M F E O : Type*) [Fintype M] [DecidableEq M]
    [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E] [Fintype O] where
  layout : M ≃ F × E
  count : ℕ
  access : Fin count → CMatrix F F
  complete : ∑ a, (access a)ᴴ * access a = 1
  effect : O → CMatrix F F
  legal : Classification.LegalPOVM effect

section Readouts
variable {M : Type*} [Fintype M] [DecidableEq M]
variable {F E O : Type*} [Fintype F] [DecidableEq F] [Fintype E] [DecidableEq E] [Fintype O]

def FragmentReadout.fragmentMatrix (D : FragmentReadout M F E O)
    (S : CMatrix M M) : CMatrix F F :=
  partialTraceRight (S.submatrix D.layout.symm D.layout.symm)

def FragmentReadout.accessState (D : FragmentReadout M F E O) (τ : Density M) : Density F :=
  ({ count := D.count, operator := D.access, complete := D.complete } : KrausChannel F).apply
    ((τ.reindex D.layout).marginalRight)

def FragmentReadout.probability (D : FragmentReadout M F E O) (S : CMatrix M M) (o : O) : ℝ :=
  (Matrix.trace (D.effect o * krausMap D.access (D.fragmentMatrix S))).re

theorem fragment_native_readout (D : FragmentReadout Qubit F E O) (s : List Opcode)
    (σ : Density Qubit) (x : Path) (o : O) :
    D.probability (pathBlock (nativeState qubitAlphabet s ((pathDensity x).tensor σ)).matrix x) o =
      Classification.born (D.accessState (processConditional s σ x)) (D.effect o) :=
  congrArg (fun S : CMatrix Qubit Qubit => D.probability S o) (native_conditional_return s σ x)

/-- Declared fixed-readout persistence on a specified domain/time window.
This is an external physical premise; rotating-sector claims require their
own transported readout convention. -/
def Persists (D : FragmentReadout M F E O) (future : KrausChannel M)
    (domain : CMatrix M M → Prop) (times : Finset ℕ) : Prop :=
  ∀ n ∈ times, ∀ S, domain S → ∀ o,
    D.probability ((krausMap future.operator)^[n] S) o = D.probability S o

theorem same_circuit_persistent_recovery (D : FragmentReadout Qubit F E O)
    (future : KrausChannel Qubit) (domain : CMatrix Qubit Qubit → Prop) (times : Finset ℕ)
    (s : List Opcode) (σ : Density Qubit) (label : Path → O) (δ : ℝ)
    (hin : ∀ x, domain (processConditional s σ x).matrix)
    (hp : Persists D future domain times)
    (hrecover : ∀ x, 1 - D.probability (processConditional s σ x).matrix (label x) ≤ δ)
    (n : ℕ) (hn : n ∈ times) (x : Path) :
    1 - D.probability ((krausMap future.operator)^[n]
      (pathBlock (nativeState qubitAlphabet s ((pathDensity x).tensor σ)).matrix x)) (label x) ≤ δ := by
  rw [native_conditional_return, hp n hn _ (hin x) (label x)]
  exact hrecover x

theorem record_access_same_state (D : FragmentReadout Qubit F E O) (x : Path) :
    (D.accessState (processConditional recordSchedule Classification.onePairEnvironment x)).matrix =
      (D.accessState (Classification.onePairConditional x)).matrix :=
  congrArg (fun S : CMatrix Qubit Qubit => krausMap D.access (D.fragmentMatrix S))
    (show (processConditional recordSchedule Classification.onePairEnvironment x).matrix =
      (Classification.onePairConditional x).matrix from SixBirdsQGGR.P2574.fixed_preparation_conditional_return x)

/-- A Tier3 recovery premise can be stated on the independently retained
original conditional states; the scheduled native circuit inherits it. -/
theorem record_external_recovery (D : FragmentReadout Qubit F E O)
    (future : KrausChannel Qubit) (domain : CMatrix Qubit Qubit → Prop) (times : Finset ℕ)
    (label : Path → O) (δ : ℝ)
    (hin : ∀ x, domain (Classification.onePairConditional x).matrix)
    (hp : Persists D future domain times)
    (hrecover : ∀ x, 1 - D.probability (Classification.onePairConditional x).matrix (label x) ≤ δ)
    (n : ℕ) (hn : n ∈ times) (x : Path) :
    1 - D.probability ((krausMap future.operator)^[n]
      (pathBlock (nativeState qubitAlphabet recordSchedule
        ((pathDensity x).tensor Classification.onePairEnvironment)).matrix x)) (label x) ≤ δ := by
  rw [native_conditional_return]
  have hs : (processConditional recordSchedule Classification.onePairEnvironment x).matrix =
      (Classification.onePairConditional x).matrix := SixBirdsQGGR.P2574.fixed_preparation_conditional_return x
  rw [hs, hp n hn _ (hin x) (label x)]
  exact hrecover x
end Readouts

end SixBirdsQGGR.Mediation.ProcessEmbedding
end

#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.globalOperation_local
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.globalOperation_valid
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.circuit_valid
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.nativeState_step
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.qubit_operation_dictionary
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.circuit_word_dictionary
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.process_all_complex_return
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.native_conditional_return
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.pauli_available
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.phase_available
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.record_available
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.pauli_model_full
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.phase_model_full
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.record_model_full
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.record_perfect_binary
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.fragment_native_readout
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.record_external_recovery
#print axioms SixBirdsQGGR.Mediation.ProcessEmbedding.record_other_preparation_mismatch
