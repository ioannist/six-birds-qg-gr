import SixBirdsQGGR.Mediation.FixedMediatorWords
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
P2606 UNEXECUTED SOURCE. Literal same-Gram/different-records construction.
Path=Fin2×Fin2; two declared fragments each have carrier Path; M=Path×Path.
The initial M is the pure product |00><00| tensor |00><00|. Chronological
local letters AG(first-bit flips on BOTH fragments), BG(second-bit flips on
BOTH fragments) duplicate the actual system label into the two fragments.
Every complex path input gives the same I4-Gram/dephasing channel as the
authentic mixed-Pauli Stage0 model. Each fragment's actual marginal supports
a legal four-label basis POVM with the exact zero-error recovery table.
The two fragment addresses are disjoint. No official R_delta is asserted.
Primitive/endpoint operations commute, but an actual record effect fails to
commute with a primitive. No full kappa_alg, GPT-classicality, admissibility,
Tier3 recovery/persistence, direct-AB or original D2 completion is claimed.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.P2606
open Mediation Mediation.FixedMediatorWords

section Permutations
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Column-oriented permutation operator: e_a is sent to e_(e a). -/
def permutationOperator (e : Equiv.Perm A) : CMatrix A A := Equiv.Perm.permMatrix ℂ (e⁻¹)

theorem permutationOperator_entry (e : Equiv.Perm A) (i j : A) :
    permutationOperator e i j = if i = e j then 1 else 0 := by
  change (e.symm.toPEquiv.toMatrix : CMatrix A A) i j = _
  rw [PEquiv.toMatrix_toPEquiv_eq]
  change (if e.symm i = j then (1 : ℂ) else 0) = _
  simp only [e.symm_apply_eq]

theorem permutationOperator_valid (e : Equiv.Perm A) : IsEncoding (permutationOperator e) := by
  change (permutationOperator e)ᴴ * permutationOperator e = 1
  delta permutationOperator
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp only [mul_inv_cancel, Matrix.permMatrix_one]

theorem permutationOperator_mul (e f : Equiv.Perm A) :
    permutationOperator e * permutationOperator f = permutationOperator (e * f) := by
  exact ((Matrix.permMatrixHom (n := A) (R := ℂ)).map_mul e f).symm

theorem permutationOperator_basisKet (e : Equiv.Perm A) (a : A) :
    permutationOperator e *ᵥ Pi.single a 1 = Pi.single (e a) 1 := by
  rw [Matrix.mulVec_single_one]
  ext i
  change permutationOperator e i a = (Pi.single (e a) (1 : ℂ) : A → ℂ) i
  rw [permutationOperator_entry]
  by_cases hi : i = e a <;> simp [Pi.single_apply, hi, eq_comm]

theorem permutationOperator_basisDensity (e : Equiv.Perm A) (a : A) :
    permutationOperator e * (Density.basis a).matrix * (permutationOperator e)ᴴ =
      (Density.basis (e a)).matrix := by
  change permutationOperator e * Matrix.vecMulVec (Pi.single a 1) (star (Pi.single a 1)) *
      (permutationOperator e)ᴴ = Matrix.vecMulVec (Pi.single (e a) 1) (star (Pi.single (e a) 1))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  simp only [permutationOperator_basisKet]
end Permutations

abbrev Fragment := Path
abbrev Mediator := Fragment × Fragment

def bitShift (a : Qubit) : Equiv.Perm Qubit :=
  if a = 0 then Equiv.refl Qubit else Equiv.swap 0 1

theorem bitShift_zero (a : Qubit) : bitShift a 0 = a := by
  fin_cases a <;> rfl

theorem bitShift_commute (a c q : Qubit) : bitShift a (bitShift c q) = bitShift c (bitShift a q) := by
  fin_cases a <;> fin_cases c <;> rfl

def fragmentShift (x : Path) : Equiv.Perm Fragment :=
  Equiv.prodCongr (bitShift x.1) (bitShift x.2)

def duplicateShift (x : Path) : Equiv.Perm Mediator :=
  Equiv.prodCongr (fragmentShift x) (fragmentShift x)

def branchOperator (x : Path) : CMatrix Mediator Mediator := permutationOperator (duplicateShift x)
def aControl (a : Qubit) : CMatrix Mediator Mediator := branchOperator (a,0)
def bControl (b : Qubit) : CMatrix Mediator Mediator := branchOperator (0,b)

theorem duplicateShift_factorization (a b : Qubit) :
    duplicateShift (0,b) * duplicateShift (a,0) = duplicateShift (a,b) := by
  apply Equiv.ext
  rintro ⟨⟨u,v⟩,⟨s,t⟩⟩
  rfl

theorem duplicateShift_commute (x y : Path) : duplicateShift x * duplicateShift y =
    duplicateShift y * duplicateShift x := by
  apply Equiv.ext
  rintro ⟨⟨u,v⟩,⟨s,t⟩⟩
  exact Prod.ext
    (Prod.ext (bitShift_commute x.1 y.1 u) (bitShift_commute x.2 y.2 v))
    (Prod.ext (bitShift_commute x.1 y.1 s) (bitShift_commute x.2 y.2 t))

theorem branchOperator_commute (x y : Path) : branchOperator x * branchOperator y =
    branchOperator y * branchOperator x := by
  change permutationOperator (duplicateShift x) * permutationOperator (duplicateShift y) =
    permutationOperator (duplicateShift y) * permutationOperator (duplicateShift x)
  rw [permutationOperator_mul, permutationOperator_mul, duplicateShift_commute]

theorem aControl_valid (a : Qubit) : IsEncoding (aControl a) := by
  change IsEncoding (permutationOperator (duplicateShift (a,0)))
  exact permutationOperator_valid (duplicateShift (a,0))
theorem bControl_valid (b : Qubit) : IsEncoding (bControl b) := by
  change IsEncoding (permutationOperator (duplicateShift (0,b)))
  exact permutationOperator_valid (duplicateShift (0,b))

def copyWord : List (Letter Mediator) := [.ag aControl, .bg bControl]

theorem copyWord_legal : LegalWord copyWord := by
  intro l hl
  simp only [copyWord, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact aControl_valid
  · exact bControl_valid

theorem copyWord_table : wordBranch copyWord = branchOperator := by
  apply factors_give_fixed_M branchOperator aControl bControl
  intro a b
  change permutationOperator (duplicateShift (a,b)) =
    permutationOperator (duplicateShift (0,b)) * permutationOperator (duplicateShift (a,0))
  rw [permutationOperator_mul, duplicateShift_factorization]

/-- Every primitive in the actual two-letter word is spectator-identity local. -/
theorem copyWord_gate_local (l : Letter Mediator) (_hl : l ∈ copyWord) :
    (∃ T : CMatrix (Qubit × Mediator) (Qubit × Mediator),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix agLayout agLayout) ∨
    (∃ T : CMatrix (Qubit × Mediator) (Qubit × Mediator),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix bgLayout bgLayout) := gate_local l

/-- Commutation concerns the actual primitive controlled mediator operators. -/
theorem primitive_operations_commute (a c b d : Qubit) :
    aControl a * aControl c = aControl c * aControl a ∧
    bControl b * bControl d = bControl d * bControl b ∧
    aControl a * bControl b = bControl b * aControl a :=
  ⟨branchOperator_commute (a,0) (c,0), branchOperator_commute (0,b) (0,d),
    branchOperator_commute (a,0) (0,b)⟩

def blank : Mediator := ((0,0),(0,0))
def environment : Density Mediator :=
  (Density.basis (0,0) : Density Fragment).tensor (Density.basis (0,0))

theorem basis_product (p q : Fragment) :
    (Density.basis (p,q)).matrix = (Density.basis p).matrix ⊗ₖ (Density.basis q).matrix := by
  rw [Density.basis_matrix, Density.basis_matrix, Density.basis_matrix,
    Matrix.single_kronecker_single, one_mul]

theorem environment_basis : environment.matrix = (Density.basis blank).matrix :=
  (basis_product (0,0) (0,0)).symm

theorem duplicateShift_blank (x : Path) : duplicateShift x blank = (x,x) := by
  rcases x with ⟨a,b⟩
  change ((bitShift a 0, bitShift b 0), (bitShift a 0, bitShift b 0)) = ((a,b),(a,b))
  rw [bitShift_zero, bitShift_zero]

theorem copyWord_conditional_ket (x : Path) :
    wordBranch copyWord x *ᵥ Pi.single blank 1 = Pi.single (x,x) 1 := by
  rw [copyWord_table]
  change permutationOperator (duplicateShift x) *ᵥ Pi.single blank 1 = _
  rw [permutationOperator_basisKet, duplicateShift_blank]

def conditionalState (x : Path) : Density Mediator := conditional copyWord copyWord_legal environment x

/-- Derived actual encoded state on the full, original two-fragment mediator. -/
theorem conditionalState_basis (x : Path) :
    (conditionalState x).matrix = (Density.basis (x,x)).matrix := by
  change wordBranch copyWord x * environment.matrix * (wordBranch copyWord x)ᴴ = _
  rw [copyWord_table, environment_basis]
  change permutationOperator (duplicateShift x) * (Density.basis blank).matrix *
    (permutationOperator (duplicateShift x))ᴴ = _
  rw [permutationOperator_basisDensity, duplicateShift_blank]

theorem conditionalState_product (x : Path) :
    (conditionalState x).matrix = (Density.basis x).matrix ⊗ₖ (Density.basis x).matrix := by
  rw [conditionalState_basis, basis_product]

/-- The actual ordinary-trace Gram is I4, including all offdiagonal entries. -/
theorem actual_gram_identity : ControlledSchur.gram environment.matrix (wordBranch copyWord) = 1 := by
  have he : environment.matrix = Matrix.vecMulVec (Pi.single blank 1) (star (Pi.single blank 1)) := by
    rw [environment_basis]
    rfl
  ext x y
  rw [← ControlledSchur.trace_dressed_eq_gram, he, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, ← Matrix.star_mulVec, copyWord_conditional_ket,
    copyWord_conditional_ket, Matrix.trace_vecMulVec, single_dotProduct]
  by_cases hxy : x = y
  · subst y
    simp [Pi.star_apply, Pi.single_apply, Matrix.one_apply]
  · have hpair : (x,x) ≠ (y,y) := fun h => hxy (congrArg Prod.fst h)
    simp [Pi.star_apply, Pi.single_apply, Matrix.one_apply, hxy, hpair, Ne.symm hpair]

theorem all_matrix_dephasing (R : CMatrix Path Path) :
    partialTraceRight (evolved copyWord R environment.matrix) = Classification.dephase R := by
  rw [schur_return, actual_gram_identity, Classification.schur_identity_dephase]

theorem native_density_dephasing (ρ : Density Path) :
    ((runDensity copyWord copyWord_legal (ρ.tensor environment)).marginalRight).matrix =
      Classification.dephase ρ.matrix := by
  rw [native_return, Classification.physical_output_schur, actual_gram_identity,
    Classification.schur_identity_dephase]

/-- Exact common Gram with the authentic retained mixed-Pauli Stage0 model. -/
theorem same_gram_as_mixed_pauli :
    ControlledSchur.gram environment.matrix (wordBranch copyWord) =
      ControlledSchur.gram Classification.mixedEnvironment.matrix Classification.pauliBranch := by
  rw [actual_gram_identity, Classification.pauli_gram]

theorem same_all_matrix_channel_as_mixed_pauli (R : CMatrix Path Path) :
    partialTraceRight (evolved copyWord R environment.matrix) =
      partialTraceRight (ControlledSchur.controlled Classification.pauliBranch *
        (R ⊗ₖ Classification.mixedEnvironment.matrix) *
          (ControlledSchur.controlled Classification.pauliBranch)ᴴ) := by
  rw [all_matrix_dephasing, Classification.pauli_physical_complete_dephasing]

/-- Actual second-fragment marginal: trace out the first factor. -/
def traceFirst (T : CMatrix Mediator Mediator) : CMatrix Fragment Fragment :=
  fun p q => ∑ k, T (k,p) (k,q)

def firstFragment (x : Path) : CMatrix Fragment Fragment := partialTraceRight (conditionalState x).matrix
def secondFragment (x : Path) : CMatrix Fragment Fragment := traceFirst (conditionalState x).matrix

theorem partialTraceRight_tensor (A B : CMatrix Fragment Fragment) :
    partialTraceRight (A ⊗ₖ B) = Matrix.trace B • A := by
  ext i j
  change (∑ b, A i j * B b b) = Matrix.trace B * A i j
  rw [← Finset.mul_sum]
  exact mul_comm _ _

theorem traceFirst_tensor (A B : CMatrix Fragment Fragment) :
    traceFirst (A ⊗ₖ B) = Matrix.trace A • B := by
  ext i j
  change (∑ b, A b b * B i j) = Matrix.trace A * B i j
  exact (Finset.sum_mul _ _ _).symm

theorem firstFragment_basis (x : Path) : firstFragment x = (Density.basis x).matrix := by
  delta firstFragment
  rw [conditionalState_product, partialTraceRight_tensor, Density.trace_one, one_smul]

theorem secondFragment_basis (x : Path) : secondFragment x = (Density.basis x).matrix := by
  delta secondFragment
  rw [conditionalState_product, traceFirst_tensor, Density.trace_one, one_smul]

def basisEffect (o : Path) : CMatrix Fragment Fragment := (Density.basis o).matrix

theorem basisPOVM_legal : Classification.LegalPOVM basisEffect := by
  refine ⟨fun o => (Density.basis o).positive, ?_⟩
  change (∑ o : Path, (Density.basis o).matrix) = 1
  simp only [Density.basis_matrix]
  exact Matrix.sum_single_one

theorem basis_born_table (o x : Path) :
    (Matrix.trace (basisEffect o * (Density.basis x).matrix)).re = if o = x then 1 else 0 := by
  delta basisEffect
  rw [Density.basis_matrix, Density.basis_matrix, Matrix.trace_single_mul]
  by_cases h : o = x
  · subst x
    simp [Matrix.single_apply]
  · simp [Matrix.single_apply, h, Ne.symm h]

/-- Complete four-label recovery on the actual FIRST fragment, same label x. -/
theorem firstFragment_readout (o x : Path) :
    (Matrix.trace (basisEffect o * firstFragment x)).re = if o = x then 1 else 0 := by
  rw [firstFragment_basis]
  exact basis_born_table o x

/-- Complete four-label recovery on the actual SECOND fragment, same label x. -/
theorem secondFragment_readout (o x : Path) :
    (Matrix.trace (basisEffect o * secondFragment x)).re = if o = x then 1 else 0 := by
  rw [secondFragment_basis]
  exact basis_born_table o x

theorem firstFragment_zero_error (x : Path) :
    (∑ o ∈ Finset.univ.erase x, (Matrix.trace (basisEffect o * firstFragment x)).re) = 0 := by
  apply Finset.sum_eq_zero
  intro o ho
  rw [firstFragment_readout, if_neg (Finset.mem_erase.mp ho).1]

theorem secondFragment_zero_error (x : Path) :
    (∑ o ∈ Finset.univ.erase x, (Matrix.trace (basisEffect o * secondFragment x)).re) = 0 := by
  apply Finset.sum_eq_zero
  intro o ho
  rw [secondFragment_readout, if_neg (Finset.mem_erase.mp ho).1]

theorem fragment_addresses_disjoint : Disjoint ({0} : Finset (Fin 2)) {1} := by decide

/-- Lift the FIRST fragment's actual record projector, leaving F2 untouched. -/
def firstEffect (o : Path) : CMatrix Mediator Mediator := basisEffect o ⊗ₖ 1

theorem firstEffect_diagonal (o : Path) :
    firstEffect o = Matrix.diagonal (fun m : Mediator => if m.1 = o then (1 : ℂ) else 0) := by
  delta firstEffect basisEffect
  rw [Density.basis_matrix]
  ext ⟨p,q⟩ ⟨r,s⟩
  by_cases hpr : p = r <;> by_cases hqs : q = s <;> by_cases hpo : p = o <;>
    simp_all [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Prod.mk.injEq, eq_comm]

/-- The readout effect and flip do NOT commute. Thus the operation-only
commutation theorem does not establish a commuting state/effect algebra. -/
theorem record_effect_flip_noncommute :
    firstEffect (0,0) * aControl 1 ≠ aControl 1 * firstEffect (0,0) := by
  intro h
  have hp : aControl 1 ((1,0),(1,0)) blank = 1 := by
    change permutationOperator (duplicateShift (1,0)) ((1,0),(1,0)) blank = 1
    rw [permutationOperator_entry, duplicateShift_blank]
    rfl
  have he := congrArg (fun T : CMatrix Mediator Mediator => T ((1,0),(1,0)) blank) h
  change (firstEffect (0,0) * aControl 1) ((1,0),(1,0)) blank =
    (aControl 1 * firstEffect (0,0)) ((1,0),(1,0)) blank at he
  rw [firstEffect_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, hp] at he
  norm_num [blank] at he

/-- The authentic Pauli realization has no binary records at delta<1/2,
despite its exact equality to this model's full system Gram/channel. -/
theorem mixed_pauli_no_records (x y : Path) (δ : ℝ) (hδ : δ < 1 / 2) :
    ¬ Classification.HasBinaryRecord (Classification.pauliConditional x)
      (Classification.pauliConditional y) δ :=
  Classification.pauli_no_binary_records x y δ hδ

end SixBirdsQGGR.P2606

#print axioms SixBirdsQGGR.P2606.copyWord_legal
#print axioms SixBirdsQGGR.P2606.copyWord_gate_local
#print axioms SixBirdsQGGR.P2606.copyWord_table
#print axioms SixBirdsQGGR.P2606.primitive_operations_commute
#print axioms SixBirdsQGGR.P2606.conditionalState_basis
#print axioms SixBirdsQGGR.P2606.actual_gram_identity
#print axioms SixBirdsQGGR.P2606.all_matrix_dephasing
#print axioms SixBirdsQGGR.P2606.native_density_dephasing
#print axioms SixBirdsQGGR.P2606.same_gram_as_mixed_pauli
#print axioms SixBirdsQGGR.P2606.same_all_matrix_channel_as_mixed_pauli
#print axioms SixBirdsQGGR.P2606.basisPOVM_legal
#print axioms SixBirdsQGGR.P2606.firstFragment_readout
#print axioms SixBirdsQGGR.P2606.secondFragment_readout
#print axioms SixBirdsQGGR.P2606.firstFragment_zero_error
#print axioms SixBirdsQGGR.P2606.secondFragment_zero_error
#print axioms SixBirdsQGGR.P2606.fragment_addresses_disjoint
#print axioms SixBirdsQGGR.P2606.record_effect_flip_noncommute
#print axioms SixBirdsQGGR.P2606.mixed_pauli_no_records

end
