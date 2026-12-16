import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.FiniteAlgebraLocalBasisReturn
import SixBirdsQGGR.Mediation.D2ActualAdapters

/-! P6112 SOURCE ONLY. Original D2.SEPARATE, with the same native circuit,
input and physical partial trace for both comparator tests. The full algebra
test is local WHOLE B(lab) tensor D Heisenberg closure. Its native-unitary
specialization and actual-word return are derived here; neither separability
nor a desired circuit/output equation is stored in the model/test.
The sector test is the original all-complex Schur applicability plus the
declared PATH-sector Gram test. No global comparator collapse is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped Classical BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.ComparatorInstances
open FixedMediatorWords ProcessEmbedding
open FiniteAlgebraLocalBasisReturn FiniteAlgebraRestriction

universe u v w

section NativeAlgebraBridge
variable {M : Type u} [Fintype M] [DecidableEq M]

/-- This is the complete local observable composite from the frozen algebra
comparator, tested on all complex observables, not coupling coefficients. -/
def NativeLocalClosure (D : StarSubalgebra ℂ (CMatrix M M))
    (U : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ∀ O, InStandardObservableComposite D O →
    InStandardObservableComposite D (Uᴴ * O * U)

/-- Full operation alphabet, full local composite, and whole commutative D.
The operation set is fixed by A before this test is evaluated. -/
def ClAlg {Code : Type v} (D : StarSubalgebra ℂ (CMatrix M M))
    (A : NativeAlphabet Code M) : Prop :=
  (∀ a b : D, a*b=b*a) ∧ ∀ c, NativeLocalClosure D (A.operation c)

/-- Expansion matches the frozen full-access comparator on a native model:
its access is D, and its permitted primitive set is exactly A's alphabet. -/
theorem ClAlg_iff_frozen_composite {Code : Type v}
    (D : StarSubalgebra ℂ (CMatrix M M)) (A : NativeAlphabet Code M) :
    ClAlg D A ↔ (∀ a b : D, a*b=b*a) ∧
      ∀ c O, (∀ a b, O.submatrix (fun m => (a,m)) (fun m => (b,m)) ∈ D) →
        ∀ a b, ((A.operation c)ᴴ*O*A.operation c).submatrix
          (fun m => (a,m)) (fun m => (b,m)) ∈ D := Iff.rfl

theorem nativeLocalClosure_iff (D : StarSubalgebra ℂ (CMatrix M M))
    (U : CMatrix (Qubit × M) (Qubit × M)) :
    NativeLocalClosure D U ↔
      ∀ O, InStandardObservableComposite D O →
        InStandardObservableComposite D (matrixConjugation Uᴴ O) := by
  simp only [NativeLocalClosure, matrixConjugation, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.conjTranspose_conjTranspose]

/-- Every ordinary unitary primitive satisfying the declared local composite
rule is an AlgebraChannel. Positivity, TP, star and trace adjoint are earned
from its actual U; none is a target-storing assumption. -/
def unitaryAlgebraChannel (D : StarSubalgebra ℂ (CMatrix M M))
    (U : CMatrix (Qubit × M) (Qubit × M)) (hU : IsEncoding U)
    (hclosed : NativeLocalClosure D U) : AlgebraChannel D where
  operation := matrixConjugation U
  adjoint := matrixConjugation Uᴴ
  operation_star := matrixConjugation_star U
  adjoint_star := matrixConjugation_star Uᴴ
  positive := by
    intro h hh
    exact hh.mul_mul_conjTranspose_same U
  discard := by
    intro h
    exact congrArg Complex.re (encoding_trace U hU (NativeClassicalWire.matrix h))
  trace_adjoint := by
    intro O X
    simpa only [matrixConjugation, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.conjTranspose_conjTranspose] using trace_encoded_pairing U X O
  local_observable_closed := (nativeLocalClosure_iff D U).mp hclosed

/-- Explicit standard extension agrees with the native spectator unitary on
EVERY complex whole matrix, including offdiagonal spectator blocks. -/
theorem extend_matrixConjugation
    {J : Type v} {S : Type w} {K : Type*}
    [Fintype J] [DecidableEq J] [Fintype S] [DecidableEq S]
    [Fintype K] [DecidableEq K]
    (e : K ≃ S × J) (U : CMatrix J J) (X : CMatrix K K) :
    extend e (matrixConjugation U) X =
      ((1 : CMatrix S S) ⊗ₖ U).submatrix e e * X *
        (((1 : CMatrix S S) ⊗ₖ U).submatrix e e)ᴴ := by
  have hX : (X.submatrix e.symm e.symm).submatrix e e = X := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hm :
      ((1 : CMatrix S S) ⊗ₖ U).submatrix e e * X *
        (((1 : CMatrix S S) ⊗ₖ U).submatrix e e)ᴴ =
      (((1 : CMatrix S S) ⊗ₖ U) * X.submatrix e.symm e.symm *
        ((1 : CMatrix S S) ⊗ₖ U)ᴴ).submatrix e e := by
    rw [Matrix.conjTranspose_submatrix]
    calc
      _ = ((1 : CMatrix S S) ⊗ₖ U).submatrix e e *
          (X.submatrix e.symm e.symm).submatrix e e *
          (((1 : CMatrix S S) ⊗ₖ U)ᴴ).submatrix e e := by rw [hX]
      _ = _ := by rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hm]
  ext i j
  rcases hei : e i with ⟨s,a⟩
  rcases hej : e j with ⟨t,b⟩
  simp [extend, spectatorBlock, matrixConjugation, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite, apply_ite, hei, hej]

def nativeAlgebraLetter {Code : Type v} (A : NativeAlphabet Code M)
    (D : StarSubalgebra ℂ (CMatrix M M))
    (hclosed : ∀ c, NativeLocalClosure D (A.operation c)) (c : Code) : AlgebraLetter D :=
  match A.lab c with
  | .a => .ag (unitaryAlgebraChannel D (A.operation c) (A.unitary c) (hclosed c))
  | .b => .bg (unitaryAlgebraChannel D (A.operation c) (A.unitary c) (hclosed c))

theorem nativeAlgebraLetter_matrix {Code : Type v} (A : NativeAlphabet Code M)
    (D : StarSubalgebra ℂ (CMatrix M M))
    (hclosed : ∀ c, NativeLocalClosure D (A.operation c)) (c : Code)
    (h : NativeClassicalWire.Hermitian (Whole M)) :
    NativeClassicalWire.matrix
      (algebraPhysical D (nativeAlgebraLetter A D hclosed c) h) =
      globalOperation A c * NativeClassicalWire.matrix h * (globalOperation A c)ᴴ := by
  unfold nativeAlgebraLetter globalOperation
  cases A.lab c
  · exact extend_matrixConjugation agLayout (A.operation c) (NativeClassicalWire.matrix h)
  · exact extend_matrixConjugation bgLayout (A.operation c) (NativeClassicalWire.matrix h)

/-- Actual chronological native circuit return, on all original Hermitian
inputs, with no canonical-section replacement at intermediate stages. -/
theorem nativeAlgebraWord_matrix {Code : Type v} (A : NativeAlphabet Code M)
    (D : StarSubalgebra ℂ (CMatrix M M))
    (hclosed : ∀ c, NativeLocalClosure D (A.operation c)) :
    ∀ (word : List Code) (h : NativeClassicalWire.Hermitian (Whole M)),
    NativeClassicalWire.matrix (physicalRun (algebraPhysical D)
      (word.map (nativeAlgebraLetter A D hclosed)) h) =
      circuit A word * NativeClassicalWire.matrix h * (circuit A word)ᴴ := by
  intro word
  induction word with
  | nil =>
    intro h
    change NativeClassicalWire.matrix h =
      (1 : CMatrix (Whole M) (Whole M)) * NativeClassicalWire.matrix h *
        (1 : CMatrix (Whole M) (Whole M))ᴴ
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | cons c word ih =>
    intro h
    change NativeClassicalWire.matrix (physicalRun (algebraPhysical D)
      (word.map (nativeAlgebraLetter A D hclosed))
      (algebraPhysical D (nativeAlgebraLetter A D hclosed c) h)) = _
    rw [ih, nativeAlgebraLetter_matrix]
    change circuit A word *
        (globalOperation A c * NativeClassicalWire.matrix h * (globalOperation A c)ᴴ) *
        (circuit A word)ᴴ =
      (circuit A word * globalOperation A c) * NativeClassicalWire.matrix h *
        (circuit A word * globalOperation A c)ᴴ
    rw [Matrix.conjTranspose_mul]
    repeat rw [Matrix.mul_assoc]

/-- The full operational algebra comparator excludes entanglement on the
SAME native AB output, for every legal word and arbitrary product-M input. -/
theorem native_separable_of_ClAlg {Code : Type v} (D : StarSubalgebra ℂ (CMatrix M M))
    (A : NativeAlphabet Code M) (hA : ClAlg D A) (word : List Code) (rho : Density Path)
    (hrho : Classification.SeparableMatrix rho.matrix) (sigma : Density M) :
    Classification.SeparableMatrix
      ((nativeState A word (rho.tensor sigma)).marginalRight).matrix := by
  obtain ⟨hcomm,hclosed⟩ := hA
  have hs := original_commuting_algebra_exclusion D hcomm
    (word.map (nativeAlgebraLetter A D hclosed)) rho hrho sigma
  rw [nativeAlgebraWord_matrix] at hs
  exact hs

theorem not_ClAlg_of_native_entangles {Code : Type v}
    (D : StarSubalgebra ℂ (CMatrix M M)) (A : NativeAlphabet Code M)
    (word : List Code) (rho : Density Path)
    (hrho : Classification.SeparableMatrix rho.matrix) (sigma : Density M)
    (hent : ¬ Classification.SeparableMatrix
      ((nativeState A word (rho.tensor sigma)).marginalRight).matrix) : ¬ ClAlg D A := by
  intro hA
  exact hent (native_separable_of_ClAlg D A hA word rho hrho sigma)
end NativeAlgebraBridge

section OriginalSectorTest
variable {M : Type u} [Fintype M] [DecidableEq M]

def nativeChannel (U : CMatrix (Path × M) (Path × M)) (sigma : Density M)
    (R : CMatrix Path Path) : CMatrix Path Path :=
  partialTraceRight (U*(R ⊗ₖ sigma.matrix)*Uᴴ)

def actualGram (U : CMatrix (Path × M) (Path × M)) (sigma : Density M) :
    CMatrix Path Path :=
  fun x y => nativeChannel U sigma (Matrix.single x y (1 : ℂ)) x y

/-- Literal same test as P6102 corrected SectorGramComparator.Test; no
SemanticAssembly or target verdict is imported to make it true. -/
def ClSec {S : Type v} (sector : Path → S)
    (U : CMatrix (Path × M) (Path × M)) (sigma : Density M) : Prop :=
  (∀ R, nativeChannel U sigma R = ControlledSchur.schur (actualGram U sigma) R) ∧
    SectorNative.SectorDiagonal sector (actualGram U sigma)

theorem actualGram_eq_of_channel (U : CMatrix (Path × M) (Path × M))
    (sigma : Density M) (G : CMatrix Path Path)
    (h : ∀ R, nativeChannel U sigma R = ControlledSchur.schur G R) :
    actualGram U sigma = G := by
  ext x y
  change nativeChannel U sigma (Matrix.single x y (1 : ℂ)) x y = G x y
  rw [h]
  simp [ControlledSchur.schur, Matrix.single_apply]

/-- Equivalence to the original existential Gram formulation, with its
essential ALL-COMPLEX actual-channel applicability retained in both directions. -/
theorem ClSec_iff_actual_schur {S : Type v} (sector : Path → S)
    (U : CMatrix (Path × M) (Path × M)) (sigma : Density M) :
    ClSec sector U sigma ↔ ∃ G : CMatrix Path Path,
      (∀ R, nativeChannel U sigma R = ControlledSchur.schur G R) ∧
        SectorNative.SectorDiagonal sector G := by
  constructor
  · intro h
    exact ⟨actualGram U sigma,h⟩
  · rintro ⟨G,hchannel,hsector⟩
    have hg := actualGram_eq_of_channel U sigma G hchannel
    constructor
    · intro R
      rw [hg]
      exact hchannel R
    · rw [hg]
      exact hsector
end OriginalSectorTest

/-- ORIGINAL separating full dilation: SAME actual 17-step three-qubit
carrier passes sec but fails the full operational commuting-algebra test.
Both classifications concern its declared native operation alphabet.
No conclusion is drawn from gate noncommutativity alone. -/
theorem original_sector_alg_separation (D : StarSubalgebra ℂ (CMatrix Qubit Qubit)) :
    ClSec Classification.onePairRecordLabel
      (circuit SectorNative.alphabet SectorNative.schedule)
      Classification.onePairEnvironment ∧ ¬ ClAlg D SectorNative.alphabet := by
  constructor
  · apply (ClSec_iff_actual_schur _ _ _).mpr
    exact ⟨ControlledSchur.gram Classification.onePairEnvironment.matrix
      Classification.onePairBranch,
      (fun R => SectorNative.all_complex_channel_return R
        Classification.onePairEnvironment.matrix),SectorNative.sector_diagonal⟩
  · exact not_ClAlg_of_native_entangles D SectorNative.alphabet SectorNative.schedule
      Classification.productInput Classification.productInput_separable
      Classification.onePairEnvironment SectorNative.output_entangled

/-- The witness with its independently fixed FULL quantum mediator access.
The preceding theorem also excludes every attempted commutative whole-access
replacement satisfying the same native operational composite rule. -/
theorem original_fixed_access_separation :
    ClSec Classification.onePairRecordLabel
      (circuit SectorNative.alphabet SectorNative.schedule)
      Classification.onePairEnvironment ∧
    ¬ ClAlg (⊤ : StarSubalgebra ℂ (CMatrix Qubit Qubit)) SectorNative.alphabet :=
  original_sector_alg_separation ⊤

theorem original_separation_validity :
    SectorNative.schedule.length = 17 ∧
    (∀ c, IsEncoding (globalOperation SectorNative.alphabet c)) ∧
    Classification.SeparableMatrix Classification.productInput.matrix ∧
    (Classification.productInput.tensor Classification.onePairEnvironment).matrix =
      Classification.productInput.matrix ⊗ₖ Classification.onePairEnvironment.matrix ∧
    ¬ Classification.SeparableMatrix SectorNative.output.matrix :=
  ⟨SectorNative.schedule_length,SectorNative.primitive_valid,
    Classification.productInput_separable,rfl,SectorNative.output_entangled⟩

/-- The original Tier-3 hypothesis-carrying Convention return is retained,
separately from comparator truth. Locality is already structural in the native
alphabet and the product/separable input is supplied above. -/
theorem original_separation_Convention_return
    {K : Type} [Fintype K] [DecidableEq K]
    {F : K → Type} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    {O : Type} [Fintype O] (C : Tier3AdmissionAdapter.Convention Qubit F O) :
    Tier3AdmissionAdapter.Returns SectorNative.alphabet SectorNative.schedule
      Classification.onePairBranch Classification.onePairBranch_isometry C :=
  (D2ActualAdapters.sector_actual_counterinstance C).1

/-! Original named controls. They retain the independently accepted native
two-step and four-step schedules and SAME mediator. Their endpoints are different:
Pauli: G=I4, no binary record and separable displayed output;
phase: a single mediator ray, no binary record and entangled displayed output.
Conditioned-instrument LOCC evidence is NOT asserted by these state facts.
-/
open FixedMediatorWords.RetainedQubitFamilies

theorem pauli_actual_gram_identity :
    actualGram (circuit qubitAlphabet pauliSchedule) Classification.mixedEnvironment =
      (1 : CMatrix Path Path) := by
  apply actualGram_eq_of_channel
  intro R
  change partialTraceRight (circuit qubitAlphabet pauliSchedule *
    (R ⊗ₖ Classification.mixedEnvironment.matrix) *
    (circuit qubitAlphabet pauliSchedule)ᴴ) = _
  rw [process_all_complex_return, pauli_branch, Classification.pauli_gram]

theorem pauli_passes_sector :
    ClSec Classification.onePairRecordLabel
      (circuit qubitAlphabet pauliSchedule) Classification.mixedEnvironment := by
  apply (ClSec_iff_actual_schur _ _ _).mpr
  refine ⟨1,?_,?_⟩
  · intro R
    change partialTraceRight (circuit qubitAlphabet pauliSchedule *
      (R ⊗ₖ Classification.mixedEnvironment.matrix) *
      (circuit qubitAlphabet pauliSchedule)ᴴ) = _
    rw [process_all_complex_return, pauli_branch, Classification.pauli_gram]
  · intro x y hxy
    have hne : x ≠ y := fun h => hxy (congrArg Classification.onePairRecordLabel h)
    exact Matrix.one_apply_ne hne

theorem pauli_indistinguishable_original_effects (x y : Path) (E : CMatrix Qubit Qubit) :
    Classification.born (processConditional pauliSchedule Classification.mixedEnvironment x) E =
      Classification.born (processConditional pauliSchedule Classification.mixedEnvironment y) E := by
  rw [pauli_same_effect, pauli_same_effect]
  exact congrArg (fun S : CMatrix Qubit Qubit => (Matrix.trace (E*S)).re)
    ((Classification.pauliConditional_matrix x).trans
      (Classification.pauliConditional_matrix y).symm)

theorem pauli_no_records (x y : Path) (delta : ℝ) (hd : delta < 1/2) :
    ¬ Classification.HasBinaryRecord
      (processConditional pauliSchedule Classification.mixedEnvironment x)
      (processConditional pauliSchedule Classification.mixedEnvironment y) delta :=
  ProcessEmbedding.pauli_no_binary_record x y delta hd

theorem pauli_control_output_separable : Classification.SeparableMatrix
    ((nativeState qubitAlphabet pauliSchedule
      (Classification.productInput.tensor Classification.mixedEnvironment)).marginalRight).matrix := by
  change Classification.SeparableMatrix (partialTraceRight
    (nativeState qubitAlphabet pauliSchedule
      (Classification.productInput.tensor Classification.mixedEnvironment)).matrix)
  rw [native_word_return]
  exact pauli_product_output_separable

theorem pauli_native_prepared_state (x : Path) :
    pathBlock (nativeState qubitAlphabet pauliSchedule
      ((pathDensity x).tensor Classification.mixedEnvironment)).matrix x =
        Classification.mixedEnvironment.matrix := by
  rw [native_conditional_return]
  change (conditional pauliWord pauliWord_legal Classification.mixedEnvironment x).matrix = _
  rw [pauli_conditional_return,Classification.pauliConditional_matrix]

theorem phase_actual_gram (sigma : Density Qubit) :
    actualGram (circuit qubitAlphabet phaseSchedule) sigma =
      fun x y => phaseSign x * star (phaseSign y) := by
  apply actualGram_eq_of_channel
  intro R
  change partialTraceRight (circuit qubitAlphabet phaseSchedule * (R ⊗ₖ sigma.matrix) *
    (circuit qubitAlphabet phaseSchedule)ᴴ) = _
  rw [process_all_complex_return, phase_branch]
  have hg : ControlledSchur.gram sigma.matrix phaseBranch =
      fun x y => phaseSign x * star (phaseSign y) := by
    ext x y
    exact phase_gram sigma x y
  rw [hg]

/-- Keep the original declared nontrivial partition; replacing it by a
one-sector partition merely to make the phase example pass is forbidden. -/
theorem phase_fails_same_sector (sigma : Density Qubit) :
    ¬ ClSec Classification.onePairRecordLabel (circuit qubitAlphabet phaseSchedule) sigma := by
  intro h
  have hz := h.2 (0,0) (1,1) SectorNative.sector_nontrivial
  rw [phase_actual_gram] at hz
  norm_num [phaseSign] at hz

theorem phase_native_output_return (sigma : Density Qubit) :
    ((nativeState qubitAlphabet phaseSchedule
      (Classification.productInput.tensor sigma)).marginalRight).matrix =
        (phaseOutput sigma).matrix := by
  change partialTraceRight (nativeState qubitAlphabet phaseSchedule
    (Classification.productInput.tensor sigma)).matrix =
      partialTraceRight (runDensity phaseWord phaseWord_legal
        (Classification.productInput.tensor sigma)).matrix
  rw [native_word_return]
  rfl

theorem phase_control_entangled (sigma : Density Qubit) :
    ¬ Classification.SeparableMatrix
      ((nativeState qubitAlphabet phaseSchedule
        (Classification.productInput.tensor sigma)).marginalRight).matrix := by
  rw [phase_native_output_return]
  exact phase_output_not_separable sigma

/-- A complete primitive-algebra classification for the declared six-opcode
native framework: its accepted four-step local word refutes Cl_alg. This
also classifies the full operation set used by the two-step mixed control. -/
theorem qubit_operation_framework_not_ClAlg
    (D : StarSubalgebra ℂ (CMatrix Qubit Qubit)) : ¬ ClAlg D qubitAlphabet :=
  not_ClAlg_of_native_entangles D qubitAlphabet phaseSchedule Classification.productInput
    Classification.productInput_separable Classification.onePairEnvironment
    (phase_control_entangled Classification.onePairEnvironment)

theorem pauli_full_framework_separation (D : StarSubalgebra ℂ (CMatrix Qubit Qubit)) :
    ClSec Classification.onePairRecordLabel
      (circuit qubitAlphabet pauliSchedule) Classification.mixedEnvironment ∧
    ¬ ClAlg D qubitAlphabet := ⟨pauli_passes_sector,qubit_operation_framework_not_ClAlg D⟩

/-- The phase control literally keeps the prepared pure mediator on ONE ray
at the endpoint. Intermediate operations still belong to the full native
operation set, whose nonclassicality has been proved independently above. -/
theorem phase_single_ray_and_no_records (x y : Path) (delta : ℝ) (hd : delta < 1/2) :
    (processConditional phaseSchedule Classification.onePairEnvironment x).matrix =
      Classification.onePairEnvironment.matrix ∧
    ¬ Classification.HasBinaryRecord
      (processConditional phaseSchedule Classification.onePairEnvironment x)
      (processConditional phaseSchedule Classification.onePairEnvironment y) delta := by
  refine ⟨phase_same_conditional _ x,?_⟩
  apply Classification.equal_density_no_binary_record _ _ _ delta hd
  rw [phase_same_conditional,phase_same_conditional]

theorem phase_native_prepared_single_ray (x : Path) :
    pathBlock (nativeState qubitAlphabet phaseSchedule
      ((pathDensity x).tensor Classification.onePairEnvironment)).matrix x =
        (Density.basis (0 : Qubit)).matrix := by
  rw [native_conditional_return,phase_same_conditional]
  rfl

theorem pauli_native_full_return (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    circuit qubitAlphabet pauliSchedule * (R ⊗ₖ S) *
      (circuit qubitAlphabet pauliSchedule)ᴴ =
      ControlledSchur.controlled Classification.pauliBranch * (R ⊗ₖ S) *
        (ControlledSchur.controlled Classification.pauliBranch)ᴴ := pauli_model_full R S

theorem phase_native_full_return (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    circuit qubitAlphabet phaseSchedule * (R ⊗ₖ S) *
      (circuit qubitAlphabet phaseSchedule)ᴴ =
      ControlledSchur.controlled phaseBranch * (R ⊗ₖ S) *
        (ControlledSchur.controlled phaseBranch)ᴴ := phase_model_full R S

/-- Whole endpoint factorization, not merely equality of conditioned states:
the SAME original M is exactly returned as a tensor factor for every complex
input. For basis(0), its support is therefore literally a single ray. -/
theorem phase_native_endpoint_product (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    circuit qubitAlphabet phaseSchedule * (R ⊗ₖ S) *
      (circuit qubitAlphabet phaseSchedule)ᴴ =
      (fun x y => phaseSign x * star (phaseSign y) * R x y) ⊗ₖ S := by
  rw [phase_model_full]
  ext ⟨x,m⟩ ⟨y,n⟩
  rw [ControlledSchur.controlled_conjugation_entry]
  simp only [phaseBranch, ControlledSchur.phased, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    Matrix.kroneckerMap_apply]
  ring

theorem named_control_noncommuting_primitives :
    Classification.pauliX * Classification.pauliZ ≠
      Classification.pauliZ * Classification.pauliX := pauli_X_Z_noncommute

end SixBirdsQGGR.Mediation.ComparatorInstances

end

/-! ROOT owns execution and the complete TYPE+VALUE/axiom audit. These
print requests are source instructions, not evidence of a compiler run. -/
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.NativeLocalClosure
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.ClAlg
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.unitaryAlgebraChannel
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.nativeAlgebraLetter
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.nativeChannel
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.actualGram
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.ClSec
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.ClAlg_iff_frozen_composite
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.nativeLocalClosure_iff
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.extend_matrixConjugation
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.nativeAlgebraLetter_matrix
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.nativeAlgebraWord_matrix
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.native_separable_of_ClAlg
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.not_ClAlg_of_native_entangles
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.actualGram_eq_of_channel
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.ClSec_iff_actual_schur
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.original_sector_alg_separation
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.original_fixed_access_separation
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.original_separation_validity
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.original_separation_Convention_return
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.pauli_actual_gram_identity
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.pauli_passes_sector
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.pauli_indistinguishable_original_effects
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.pauli_no_records
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.pauli_control_output_separable
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.pauli_native_prepared_state
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.phase_actual_gram
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.phase_fails_same_sector
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.phase_native_output_return
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.phase_control_entangled
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.qubit_operation_framework_not_ClAlg
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.pauli_full_framework_separation
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.phase_single_ray_and_no_records
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.phase_native_prepared_single_ray
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.pauli_native_full_return
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.phase_native_full_return
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.phase_native_endpoint_product
#print axioms SixBirdsQGGR.Mediation.ComparatorInstances.named_control_noncommuting_primitives
