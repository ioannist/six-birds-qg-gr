import SixBirdsQGGR.Mediation.ScalarMediatorObstruction
import SixBirdsQGGR.Mediation.ProcessEmbedding

/-! P2708 UNEXECUTED SOURCE. Return the original scalar-mediator
obstruction to EVERY actual NativeAlphabet schedule on SAME M=Fin1.
The local matrices are unrestricted two-by-two matter/scalar operations,
including path-mixing gates. Primitive unitarity is inherited from the native
alphabet; no locality, word dictionary or channel conclusion is an input.
No all-M, CP-instrument, external-alphabet or full-D2 no-go is claimed. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.NativeScalarObstruction
open FixedMediatorWords FixedMediatorWords.ScalarMediatorObstruction ProcessEmbedding

variable {Code : Type*}

def compressedOperation (A : NativeAlphabet Code (Fin 1)) (c : Code) : CMatrix Qubit Qubit :=
  (A.operation c).submatrix singleLayout.symm singleLayout.symm

def compressedLetter (A : NativeAlphabet Code (Fin 1)) (c : Code) : ScalarLetter :=
  match A.lab c with
  | .a => .ag (compressedOperation A c)
  | .b => .bg (compressedOperation A c)

def compressedSchedule (A : NativeAlphabet Code (Fin 1)) (s : List Code) : List ScalarLetter :=
  s.map (compressedLetter A)

theorem compressedOperation_valid (A : NativeAlphabet Code (Fin 1)) (c : Code) :
    IsEncoding (compressedOperation A c) := compress_valid (A.operation c) (A.unitary c)

theorem compressedLetter_legal (A : NativeAlphabet Code (Fin 1)) (c : Code) :
    ScalarLegal (compressedLetter A c) := by
  unfold compressedLetter
  cases A.lab c <;> exact compressedOperation_valid A c

theorem compressedSchedule_legal (A : NativeAlphabet Code (Fin 1)) (s : List Code) :
    ∀ l ∈ compressedSchedule A s, ScalarLegal l := by
  intro l hl
  change l ∈ s.map (compressedLetter A) at hl
  obtain ⟨c, _hc, rfl⟩ := List.mem_map.mp hl
  exact compressedLetter_legal A c

theorem primitive_dictionary (A : NativeAlphabet Code (Fin 1)) (c : Code) :
    globalOperation A c = lift (scalarGate (compressedLetter A c)) := by
  delta ProcessEmbedding.globalOperation
  unfold compressedLetter
  cases A.lab c
  · exact full_AG_dictionary (A.operation c)
  · exact full_BG_dictionary (A.operation c)

/-- Same chronological list and same original scalar carrier. -/
theorem circuit_dictionary (A : NativeAlphabet Code (Fin 1)) (s : List Code) :
    circuit A s = lift (scalarMatrix (compressedSchedule A s)) := by
  induction s with
  | nil =>
    change (1 : CMatrix (Whole (Fin 1)) (Whole (Fin 1))) =
      (1 : CMatrix Path Path).submatrix wholeLayout wholeLayout
    exact (Matrix.submatrix_one_equiv wholeLayout).symm
  | cons c s ih =>
    change circuit A s * globalOperation A c =
      lift (scalarMatrix (compressedSchedule A s) * scalarGate (compressedLetter A c))
    rw [ih, primitive_dictionary, lift_mul]

theorem circuit_product (A : NativeAlphabet Code (Fin 1)) (s : List Code) :
    ∃ (V W : CMatrix Qubit Qubit), IsEncoding V ∧ IsEncoding W ∧
      circuit A s = lift (V ⊗ₖ W) := by
  obtain ⟨V,W,hV,hW,hprod⟩ :=
    scalar_word_product (compressedSchedule A s) (compressedSchedule_legal A s)
  refine ⟨V,W,hV,hW,?_⟩
  rw [circuit_dictionary, hprod]

/-- Exact right partial trace for the original input density and scalar
preparation, not an enlarged or compressed preparation surrogate. -/
theorem original_preparation_return (A : NativeAlphabet Code (Fin 1)) (s : List Code)
    (ρ : Density Path) (σ₀ : Density (Fin 1)) :
    partialTraceRight (circuit A s * (ρ.matrix ⊗ₖ σ₀.matrix) * (circuit A s)ᴴ) =
      scalarMatrix (compressedSchedule A s) * ρ.matrix *
        (scalarMatrix (compressedSchedule A s))ᴴ := by
  have hinit : ρ.matrix ⊗ₖ σ₀.matrix = lift ρ.matrix := scalar_initial ρ σ₀
  rw [circuit_dictionary, hinit, lift_adjoint, ← lift_mul, ← lift_mul, trace_lift]

theorem native_density_return (A : NativeAlphabet Code (Fin 1)) (s : List Code)
    (ρ : Density Path) (σ₀ : Density (Fin 1)) :
    ((nativeState A s (ρ.tensor σ₀)).marginalRight).matrix =
      scalarMatrix (compressedSchedule A s) * ρ.matrix *
        (scalarMatrix (compressedSchedule A s))ᴴ :=
  original_preparation_return A s ρ σ₀

theorem native_product_output (A : NativeAlphabet Code (Fin 1)) (s : List Code)
    (α β : Density Qubit) (σ₀ : Density (Fin 1)) :
    ∃ γ δ : Density Qubit,
      ((nativeState A s ((α.tensor β).tensor σ₀)).marginalRight).matrix =
        (γ.tensor δ).matrix := by
  rw [native_density_return]
  exact scalar_product_output (compressedSchedule A s) (compressedSchedule_legal A s) α β

/-- Failure already on the original plus-product input; no operator-equality
or global-phase convention is assumed in the obstruction. -/
theorem native_cannot_make_CZ_state (A : NativeAlphabet Code (Fin 1)) (s : List Code)
    (σ₀ : Density (Fin 1)) (σ : Density Qubit) :
    ((nativeState A s (Classification.productInput.tensor σ₀)).marginalRight).matrix ≠
      (RetainedQubitFamilies.phaseOutput σ).matrix := by
  change partialTraceRight (circuit A s *
    (Classification.productInput.matrix ⊗ₖ σ₀.matrix) * (circuit A s)ᴴ) ≠ _
  rw [circuit_dictionary]
  exact no_scalar_original_channel_return (compressedSchedule A s)
    (compressedSchedule_legal A s) σ₀ σ

theorem native_no_original_scalar_CZ (A : NativeAlphabet Code (Fin 1)) (s : List Code)
    (σ₀ : Density (Fin 1)) :
    ((nativeState A s (Classification.productInput.tensor σ₀)).marginalRight).matrix ≠
      (ControlledSchur.dilationDensity σ₀ scalarPhase scalarPhase_valid
        Classification.productInput).matrix := by
  change partialTraceRight (circuit A s *
    (Classification.productInput.matrix ⊗ₖ σ₀.matrix) * (circuit A s)ᴴ) ≠ _
  rw [circuit_dictionary]
  exact no_scalar_exact_original_dilation (compressedSchedule A s)
    (compressedSchedule_legal A s) σ₀

theorem no_all_input_scalar_CZ (A : NativeAlphabet Code (Fin 1)) (s : List Code)
    (σ₀ : Density (Fin 1)) :
    ¬ ∀ ρ : Density Path,
      ((nativeState A s (ρ.tensor σ₀)).marginalRight).matrix =
        (ControlledSchur.dilationDensity σ₀ scalarPhase scalarPhase_valid ρ).matrix := by
  intro h
  exact native_no_original_scalar_CZ A s σ₀ (h Classification.productInput)

end SixBirdsQGGR.Mediation.NativeScalarObstruction

#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.compressedOperation_valid
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.compressedLetter_legal
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.compressedSchedule_legal
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.primitive_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.circuit_product
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.original_preparation_return
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.native_density_return
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.native_product_output
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.native_cannot_make_CZ_state
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.native_no_original_scalar_CZ
#print axioms SixBirdsQGGR.Mediation.NativeScalarObstruction.no_all_input_scalar_CZ
end
