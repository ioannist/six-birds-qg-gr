import SixBirdsQGGR.Mediation.ProcessEmbedding
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! P2663 UNEXECUTED SOURCE. Seventeen actual local AG/BG gates on the
original qubit M synthesize the full I,X,X,-X operator table, for EVERY
mediator preparation. The AB-CNOT below is a DERIVED four-gate borrowed-bit
subcircuit, never an admitted direct-AB instruction. No extra register,
fixed-sigma premise, arbitrary-U synthesis or full D2 claim is introduced. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.NativeFullPreparationRecord
open FixedMediatorWords ProcessEmbedding

def sqrtX : CMatrix Qubit Qubit := fun i j =>
  if i=j then (1+Complex.I)/2 else (1-Complex.I)/2

theorem sqrtX_valid : IsEncoding sqrtX := by
  change sqrtXᴴ * sqrtX = 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [sqrtX, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem sqrtX_sq : sqrtX * sqrtX = Classification.pauliX := by
  delta Classification.pauliX
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [sqrtX, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem sqrtX_right : sqrtX * sqrtXᴴ = 1 := mul_eq_one_comm.mp sqrtX_valid

def vSwitch (b : Qubit) : CMatrix Qubit Qubit := if b=0 then 1 else sqrtX
def vdSwitch (b : Qubit) : CMatrix Qubit Qubit := if b=0 then 1 else sqrtXᴴ

theorem vSwitch_valid (b : Qubit) : IsEncoding (vSwitch b) := by
  fin_cases b
  · change (1 : CMatrix Qubit Qubit)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact sqrtX_valid

theorem vdSwitch_valid (b : Qubit) : IsEncoding (vdSwitch b) := by
  fin_cases b
  · change (1 : CMatrix Qubit Qubit)ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  · exact encoding_adjoint _ sqrtX_valid

section Permutations
variable {A : Type*} [Fintype A] [DecidableEq A]

def perm (e : Equiv.Perm A) : CMatrix A A := Equiv.Perm.permMatrix ℂ (e⁻¹)

theorem perm_entry (e : Equiv.Perm A) (i j : A) :
    perm e i j = if i=e j then 1 else 0 := by
  change (e.symm.toPEquiv.toMatrix : CMatrix A A) i j = _
  rw [PEquiv.toMatrix_toPEquiv_eq]
  change (if e.symm i=j then (1 : ℂ) else 0) = _
  simp only [e.symm_apply_eq]

theorem perm_valid (e : Equiv.Perm A) : IsEncoding (perm e) := by
  change (perm e)ᴴ * perm e = 1
  delta perm
  rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp only [mul_inv_cancel, Matrix.permMatrix_one]

theorem perm_mul (e f : Equiv.Perm A) : perm e * perm f = perm (e*f) :=
  ((Matrix.permMatrixHom (n := A) (R := ℂ)).map_mul e f).symm

theorem perm_adjoint (e : Equiv.Perm A) : (perm e)ᴴ = perm e.symm := by
  delta perm
  rw [Matrix.conjTranspose_permMatrix]
  simp only [Equiv.Perm.inv_def]

theorem perm_left (e : Equiv.Perm A) (T : CMatrix A A) :
    perm e * T = T.submatrix e.symm id :=
  PEquiv.toMatrix_toPEquiv_mul e.symm T

theorem perm_right (e : Equiv.Perm A) (T : CMatrix A A) :
    T * perm e = T.submatrix id e := by
  simpa only [Equiv.symm_symm] using PEquiv.mul_toMatrix_toPEquiv T e.symm

theorem perm_conjugation (e : Equiv.Perm A) (T : CMatrix A A) :
    perm e * T * (perm e)ᴴ = T.submatrix e.symm e.symm := by
  calc
    _ = (T.submatrix e.symm id) * perm e.symm := by rw [perm_left, perm_adjoint]
    _ = (T.submatrix e.symm id).submatrix id e.symm := perm_right e.symm _
    _ = _ := rfl
end Permutations

def xor (a b : Qubit) : Qubit := if a=b then 0 else 1

def reverseCnot : Equiv.Perm (Qubit × Qubit) where
  toFun p := (xor p.2 p.1, p.2)
  invFun p := (xor p.2 p.1, p.2)
  left_inv := by rintro ⟨b,m⟩; fin_cases b <;> fin_cases m <;> rfl
  right_inv := by rintro ⟨b,m⟩; fin_cases b <;> fin_cases m <;> rfl

def amPermutation : Equiv.Perm (Whole Qubit) where
  toFun p := (p.1, xor p.1.1 p.2)
  invFun p := (p.1, xor p.1.1 p.2)
  left_inv := by rintro ⟨⟨a,b⟩,m⟩; fin_cases a <;> fin_cases m <;> rfl
  right_inv := by rintro ⟨⟨a,b⟩,m⟩; fin_cases a <;> fin_cases m <;> rfl

def mbPermutation : Equiv.Perm (Whole Qubit) where
  toFun p := ((p.1.1, xor p.2 p.1.2), p.2)
  invFun p := ((p.1.1, xor p.2 p.1.2), p.2)
  left_inv := by rintro ⟨⟨a,b⟩,m⟩; fin_cases b <;> fin_cases m <;> rfl
  right_inv := by rintro ⟨⟨a,b⟩,m⟩; fin_cases b <;> fin_cases m <;> rfl

def pathCnot : Equiv.Perm Path where
  toFun x := (x.1, xor x.1 x.2)
  invFun x := (x.1, xor x.1 x.2)
  left_inv := by rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv := by rintro ⟨a,b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Comparison operator only: it is implemented by the borrowed-bit bridge. -/
def abPermutation : Equiv.Perm (Whole Qubit) := Equiv.prodCongr pathCnot (Equiv.refl Qubit)

inductive Instruction where
  | am | bm | mb | av | bv | bvd | az
  deriving DecidableEq

def lab : Instruction → Lab
  | .am | .av | .az => .a
  | .bm | .mb | .bv | .bvd => .b

def localOperation : Instruction → CMatrix (Qubit × Qubit) (Qubit × Qubit)
  | .am | .bm => ControlledSchur.controlled RetainedQubitFamilies.xSwitch
  | .mb => perm reverseCnot
  | .av | .bv => ControlledSchur.controlled vSwitch
  | .bvd => ControlledSchur.controlled vdSwitch
  | .az => ControlledSchur.controlled RetainedQubitFamilies.zSwitch

theorem localOperation_valid (i : Instruction) : IsEncoding (localOperation i) := by
  cases i
  · exact ControlledSchur.controlled_isometry _ RetainedQubitFamilies.xSwitch_valid
  · exact ControlledSchur.controlled_isometry _ RetainedQubitFamilies.xSwitch_valid
  · exact perm_valid reverseCnot
  · exact ControlledSchur.controlled_isometry _ vSwitch_valid
  · exact ControlledSchur.controlled_isometry _ vSwitch_valid
  · exact ControlledSchur.controlled_isometry _ vdSwitch_valid
  · exact ControlledSchur.controlled_isometry _ RetainedQubitFamilies.zSwitch_valid

def alphabet : NativeAlphabet Instruction Qubit := ⟨lab, localOperation, localOperation_valid⟩

theorem primitive_local (i : Instruction) :
    globalOperation alphabet i = ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation i).submatrix agLayout agLayout ∨
    globalOperation alphabet i = ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation i).submatrix bgLayout bgLayout :=
  globalOperation_local alphabet i

theorem primitive_valid (i : Instruction) : IsEncoding (globalOperation alphabet i) :=
  globalOperation_valid alphabet i

theorem am_dictionary : globalOperation alphabet .am =
    ControlledSchur.controlled (fun x : Path => RetainedQubitFamilies.xSwitch x.1) :=
  ag_dictionary RetainedQubitFamilies.xSwitch

theorem bm_dictionary : globalOperation alphabet .bm =
    ControlledSchur.controlled (fun x : Path => RetainedQubitFamilies.xSwitch x.2) :=
  bg_dictionary RetainedQubitFamilies.xSwitch

theorem av_dictionary : globalOperation alphabet .av =
    ControlledSchur.controlled (fun x : Path => vSwitch x.1) := ag_dictionary vSwitch

theorem bv_dictionary : globalOperation alphabet .bv =
    ControlledSchur.controlled (fun x : Path => vSwitch x.2) := bg_dictionary vSwitch

theorem bvd_dictionary : globalOperation alphabet .bvd =
    ControlledSchur.controlled (fun x : Path => vdSwitch x.2) := bg_dictionary vdSwitch

theorem am_permutation : globalOperation alphabet .am = perm amPermutation := by
  rw [am_dictionary]
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  rw [perm_entry]
  change (if (a,b)=(c,d) then RetainedQubitFamilies.xSwitch a m n else 0) =
    (if ((a,b),m)=((c,d),xor c n) then (1 : ℂ) else 0)
  delta RetainedQubitFamilies.xSwitch Classification.pauliX
  fin_cases a <;> fin_cases b <;> fin_cases m <;>
    fin_cases c <;> fin_cases d <;> fin_cases n <;>
    norm_num [xor, Matrix.one_apply, Prod.mk.injEq]

theorem mb_permutation : globalOperation alphabet .mb = perm mbPermutation := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  change (if a=c then (1 : ℂ) else 0) * perm reverseCnot (b,m) (d,n) =
    perm mbPermutation ((a,b),m) ((c,d),n)
  rw [perm_entry, perm_entry]
  change (if a=c then (1 : ℂ) else 0) *
      (if (b,m)=(xor n d,n) then 1 else 0) =
    (if ((a,b),m)=((c,xor n d),n) then 1 else 0)
  fin_cases a <;> fin_cases b <;> fin_cases m <;>
    fin_cases c <;> fin_cases d <;> fin_cases n <;> norm_num [xor, Prod.mk.injEq]

theorem circuit_append (s t : List Instruction) :
    circuit alphabet (s ++ t) = circuit alphabet t * circuit alphabet s := by
  induction s with
  | nil =>
    change circuit alphabet t = circuit alphabet t * 1
    exact (Matrix.mul_one _).symm
  | cons i s ih =>
    change circuit alphabet (s ++ t) * globalOperation alphabet i =
      circuit alphabet t * (circuit alphabet s * globalOperation alphabet i)
    rw [ih, Matrix.mul_assoc]

theorem circuit_single (i : Instruction) : circuit alphabet [i] = globalOperation alphabet i := by
  change (1 : CMatrix (Whole Qubit) (Whole Qubit)) * globalOperation alphabet i = _
  exact Matrix.one_mul _

def bridgeSchedule : List Instruction := [.am, .mb, .am, .mb]

theorem bridge_permutation : mbPermutation * amPermutation * mbPermutation * amPermutation = abPermutation := by
  apply Equiv.ext
  rintro ⟨⟨a,b⟩,m⟩
  fin_cases a <;> fin_cases b <;> fin_cases m <;> rfl

/-- Borrowed mediator bit is restored as an operator identity, not a state test. -/
theorem bridge_dictionary : circuit alphabet bridgeSchedule = perm abPermutation := by
  change (((1 * globalOperation alphabet .mb) * globalOperation alphabet .am) *
    globalOperation alphabet .mb) * globalOperation alphabet .am = _
  rw [Matrix.one_mul, am_permutation, mb_permutation,
    perm_mul, perm_mul, perm_mul, bridge_permutation]

theorem ab_self_adjoint : (perm abPermutation)ᴴ = perm abPermutation := by
  rw [perm_adjoint]
  apply congrArg perm
  apply Equiv.ext
  rintro ⟨⟨a,b⟩,m⟩
  rfl

theorem ab_controlled_conjugation (U : Path → CMatrix Qubit Qubit) :
    perm abPermutation * ControlledSchur.controlled U * perm abPermutation =
      ControlledSchur.controlled (fun x => U (pathCnot x)) := by
  calc
    _ = perm abPermutation * ControlledSchur.controlled U * (perm abPermutation)ᴴ := by
      rw [ab_self_adjoint]
    _ = _ := by
      rw [perm_conjugation]
      ext ⟨x,m⟩ ⟨y,n⟩
      change (if pathCnot x=pathCnot y then U (pathCnot x) m n else 0) =
        (if x=y then U (pathCnot x) m n else 0)
      by_cases h : x=y
      · subst y
        simp only [if_pos rfl]
      · have hp : pathCnot x ≠ pathCnot y := fun hp => h (pathCnot.injective hp)
        simp only [if_neg hp, if_neg h]

def andBranch (x : Path) : CMatrix Qubit Qubit :=
  if x=(1,1) then Classification.pauliX else 1

theorem toffoli_branch (a b : Qubit) :
    vSwitch a * vdSwitch (xor a b) * vSwitch b = andBranch (a,b) := by
  have hv : sqrtXᴴ * sqrtX = 1 := sqrtX_valid
  fin_cases a <;> fin_cases b <;>
    norm_num [xor, vSwitch, vdSwitch, andBranch, hv, sqrtX_right, sqrtX_sq]

def toffoliSchedule : List Instruction :=
  [.bv] ++ bridgeSchedule ++ [.bvd] ++ bridgeSchedule ++ [.av]

theorem toffoli_native_product : circuit alphabet toffoliSchedule =
    globalOperation alphabet .av * circuit alphabet bridgeSchedule *
      globalOperation alphabet .bvd * circuit alphabet bridgeSchedule * globalOperation alphabet .bv := by
  simp only [toffoliSchedule, circuit_append, circuit_single, Matrix.mul_assoc]

theorem toffoli_dictionary : circuit alphabet toffoliSchedule = ControlledSchur.controlled andBranch := by
  rw [toffoli_native_product, av_dictionary, bvd_dictionary, bv_dictionary, bridge_dictionary]
  calc
    _ = ControlledSchur.controlled (fun x : Path => vSwitch x.1) *
        (perm abPermutation * ControlledSchur.controlled (fun x : Path => vdSwitch x.2) *
          perm abPermutation) * ControlledSchur.controlled (fun x : Path => vSwitch x.2) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [ab_controlled_conjugation, ControlledSchur.controlled_mul, ControlledSchur.controlled_mul]
      apply congrArg ControlledSchur.controlled
      funext x
      rcases x with ⟨a,b⟩
      exact toffoli_branch a b

def prefixSchedule : List Instruction := [.am, .bm]
def prefixBranch (x : Path) : CMatrix Qubit Qubit :=
  RetainedQubitFamilies.xSwitch x.2 * RetainedQubitFamilies.xSwitch x.1

theorem prefix_dictionary : circuit alphabet prefixSchedule = ControlledSchur.controlled prefixBranch := by
  change (1 * globalOperation alphabet .bm) * globalOperation alphabet .am = _
  rw [Matrix.one_mul, am_dictionary, bm_dictionary]
  exact ControlledSchur.controlled_mul _ _

def phaseSchedule : List Instruction := [.az, .bm, .az, .bm]

theorem phase_dictionary : circuit alphabet phaseSchedule =
    ControlledSchur.controlled RetainedQubitFamilies.phaseBranch := by
  change wordMatrix RetainedQubitFamilies.phaseWord = _
  exact (word_dictionary _).trans (congrArg ControlledSchur.controlled RetainedQubitFamilies.phaseWord_table)

def fullSchedule : List Instruction := prefixSchedule ++ toffoliSchedule ++ phaseSchedule

theorem fullSchedule_length : fullSchedule.length = 17 := rfl

theorem target_branch (x : Path) :
    RetainedQubitFamilies.phaseBranch x * andBranch x * prefixBranch x = Classification.onePairBranch x := by
  rcases x with ⟨a,b⟩
  change (RetainedQubitFamilies.phaseSign (a,b) • (1 : CMatrix Qubit Qubit)) *
    andBranch (a,b) * prefixBranch (a,b) = Classification.onePairBranch (a,b)
  delta andBranch prefixBranch
  delta RetainedQubitFamilies.phaseSign RetainedQubitFamilies.xSwitch Classification.onePairBranch
  fin_cases a <;> fin_cases b <;> norm_num [SixBirdsQGGR.P2574.pauliX_sq]

/-- Full operator table, including both mediator basis directions and phases. -/
theorem circuit_dictionary : circuit alphabet fullSchedule =
    ControlledSchur.controlled Classification.onePairBranch := by
  rw [fullSchedule, circuit_append, circuit_append, phase_dictionary, toffoli_dictionary, prefix_dictionary,
    ControlledSchur.controlled_mul, ControlledSchur.controlled_mul]
  apply congrArg ControlledSchur.controlled
  funext x
  simpa only [Matrix.mul_assoc] using target_branch x

theorem all_matrix_full_return (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    circuit alphabet fullSchedule * (R ⊗ₖ S) * (circuit alphabet fullSchedule)ᴴ =
      ControlledSchur.controlled Classification.onePairBranch * (R ⊗ₖ S) *
        (ControlledSchur.controlled Classification.onePairBranch)ᴴ := by
  rw [circuit_dictionary]

theorem all_matrix_schur_return (R : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    partialTraceRight (circuit alphabet fullSchedule * (R ⊗ₖ S) * (circuit alphabet fullSchedule)ᴴ) =
      ControlledSchur.schur (ControlledSchur.gram S Classification.onePairBranch) R := by
  rw [circuit_dictionary]
  exact ControlledSchur.partial_trace_schur _ _ _

theorem native_density_return (ρ : Density Path) (σ : Density Qubit) :
    ((nativeState alphabet fullSchedule (ρ.tensor σ)).marginalRight).matrix =
      (ControlledSchur.dilationDensity σ Classification.onePairBranch Classification.onePairBranch_isometry ρ).matrix :=
  congrArg partialTraceRight (all_matrix_full_return ρ.matrix σ.matrix)

def conditionalState (σ : Density Qubit) (x : Path) : Density Qubit :=
  σ.encode (Classification.onePairBranch x) (Classification.onePairBranch_isometry x)

theorem native_conditional_return (σ : Density Qubit) (x : Path) :
    pathBlock (nativeState alphabet fullSchedule ((pathDensity x).tensor σ)).matrix x =
      (conditionalState σ x).matrix := by
  change pathBlock (circuit alphabet fullSchedule * ((pathDensity x).matrix ⊗ₖ σ.matrix) *
    (circuit alphabet fullSchedule)ᴴ) x = _
  rw [circuit_dictionary]
  ext m n
  change (ControlledSchur.controlled Classification.onePairBranch *
    ((pathDensity x).matrix ⊗ₖ σ.matrix) * (ControlledSchur.controlled Classification.onePairBranch)ᴴ)
      (x,m) (x,n) = _
  rw [ControlledSchur.controlled_conjugation_entry]
  change ((if x=x then (1 : ℂ) else 0) * star (if x=x then (1 : ℂ) else 0)) *
    (Classification.onePairBranch x * σ.matrix * (Classification.onePairBranch x)ᴴ) m n =
      (Classification.onePairBranch x * σ.matrix * (Classification.onePairBranch x)ᴴ) m n
  simp only [if_pos rfl, ite_true, star_one, one_mul]

theorem every_original_effect (σ : Density Qubit) (x : Path) (E : CMatrix Qubit Qubit) :
    (Matrix.trace (E * pathBlock (nativeState alphabet fullSchedule ((pathDensity x).tensor σ)).matrix x)).re =
      Classification.born (conditionalState σ x) E :=
  congrArg (fun S : CMatrix Qubit Qubit => (Matrix.trace (E*S)).re) (native_conditional_return σ x)

theorem same_original_POVM {O : Type*} [Fintype O] (σ : Density Qubit)
    (E : O → CMatrix Qubit Qubit) (hE : Classification.LegalPOVM E) :
    Classification.LegalPOVM E ∧ ∀ x o,
      (Matrix.trace (E o * pathBlock (nativeState alphabet fullSchedule ((pathDensity x).tensor σ)).matrix x)).re =
        Classification.born (conditionalState σ x) (E o) :=
  ⟨hE, fun x o => every_original_effect σ x (E o)⟩

theorem original_perfect_record : Classification.HasBinaryRecord
    (conditionalState Classification.onePairEnvironment (0,0))
    (conditionalState Classification.onePairEnvironment (1,1)) 0 :=
  Classification.onePair_perfect_binary_record

theorem original_entangled_output : ¬ Classification.SeparableMatrix
    ((nativeState alphabet fullSchedule
      (Classification.productInput.tensor Classification.onePairEnvironment)).marginalRight).matrix := by
  rw [native_density_return]
  exact Classification.onePairOutput_not_separable

/-- Both old six-gate limitations remain valid statements about THAT circuit. -/
theorem old_six_gate_ket_mismatch :
    wordBranch SixBirdsQGGR.P2574.recordWord (1,1) *ᵥ SixBirdsQGGR.P2574.basisKet 1 ≠
      Classification.onePairBranch (1,1) *ᵥ SixBirdsQGGR.P2574.basisKet 1 :=
  SixBirdsQGGR.P2574.other_basis_ket_mismatch

theorem old_six_gate_gram_mismatch :
    ControlledSchur.gram (Density.basis (1 : Qubit)).matrix
      (wordBranch SixBirdsQGGR.P2574.recordWord) (1,1) (0,1) ≠
    ControlledSchur.gram (Density.basis (1 : Qubit)).matrix Classification.onePairBranch (1,1) (0,1) :=
  SixBirdsQGGR.P2574.other_preparation_gram_mismatch

end SixBirdsQGGR.Mediation.NativeFullPreparationRecord
end

#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.sqrtX_valid
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.sqrtX_sq
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.localOperation_valid
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.primitive_local
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.bridge_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.ab_controlled_conjugation
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.toffoli_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.fullSchedule_length
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.all_matrix_full_return
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.all_matrix_schur_return
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.native_density_return
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.native_conditional_return
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.every_original_effect
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.original_perfect_record
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.original_entangled_output
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.old_six_gate_ket_mismatch
#print axioms SixBirdsQGGR.Mediation.NativeFullPreparationRecord.old_six_gate_gram_mismatch
