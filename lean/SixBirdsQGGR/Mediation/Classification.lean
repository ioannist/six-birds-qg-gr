import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Foundation.BasisStates
import SixBirdsQGGR.Foundation.TwoQubit

/-! P1045 SOURCE ONLY, original T9.COUNTER. Finite complex physical
counterexamples with actual controlled unitaries, trace-one mediator densities,
partial traces, conditional states and native Born measurement tasks.

SeparableMatrix is a finite convex combination of products of local densities.
Its partial-transpose positivity is PROVED below. No PPT sufficiency theorem,
separable-operation characterization, physical-correctness field or external
target axiom is assumed. The original single-pair witness and its real-sqrt
negative eigenvalue are retained, rather than replaced by a rational surrogate.
-/
noncomputable section
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical
open Matrix
namespace SixBirdsQGGR.Mediation.Classification

section Separability
variable {A B : Type*} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

/-- Transpose the B register, retaining both A row/column roles. -/
def partialTranspose (R : CMatrix (A × B) (A × B)) : CMatrix (A × B) (A × B) :=
  fun i j => R (i.1,j.2) (j.1,i.2)

theorem partialTranspose_twice (R : CMatrix (A × B) (A × B)) :
    partialTranspose (partialTranspose R) = R := by
  ext i j
  rfl

theorem partialTranspose_kronecker (R : CMatrix A A) (S : CMatrix B B) :
    partialTranspose (R ⊗ₖ S) = R ⊗ₖ S.transpose := by
  ext i j
  rfl

theorem partialTranspose_smul (p : ℝ) (R : CMatrix (A × B) (A × B)) :
    partialTranspose (p • R) = p • partialTranspose R := by
  ext i j
  rfl

theorem partialTranspose_sum {I : Type*} [Fintype I]
    (R : I → CMatrix (A × B) (A × B)) :
    partialTranspose (∑ i, R i) = ∑ i, partialTranspose (R i) := by
  ext i j
  simp [partialTranspose, Matrix.sum_apply]

/-- Ordinary finite convex density separability, with arbitrary finite length,
zero weights admitted, nonnegative real weights summing to one, and normalized
positive local factors. This is a state predicate, not an SEP/LOCC assertion. -/
def SeparableMatrix (R : CMatrix (A × B) (A × B)) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (α : Fin n → Density A) (β : Fin n → Density B),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    R = ∑ i, p i • ((α i).matrix ⊗ₖ (β i).matrix)

/-- Primitive pure preparation semantics matching P523's ProductEnsemble,
generalized only in its local carriers. Neither the target nor its correctness
is a field. This new declaration does not import the unknown LMM target. -/
structure PureProductEnsemble (A B I : Type*) [Fintype A] [Fintype B] [Fintype I] where
  weight : I → ℝ
  left : I → A → ℂ
  right : I → B → ℂ
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  left_unit : ∀ i, ∑ a, left i a * star (left i a) = 1
  right_unit : ∀ i, ∑ b, right i b * star (right i b) = 1

def PureProductEnsemble.matrix {I : Type*} [Fintype I]
    (E : PureProductEnsemble A B I) : CMatrix (A × B) (A × B) :=
  ∑ i, E.weight i • (Matrix.vecMulVec (E.left i) (star (E.left i)) ⊗ₖ
    Matrix.vecMulVec (E.right i) (star (E.right i)))

def PureFiniteSeparable (R : CMatrix (A × B) (A × B)) : Prop :=
  ∃ n : ℕ, ∃ E : PureProductEnsemble A B (Fin n), E.matrix = R

/-- Required right-direction compatibility: every normalized finite PURE
product ensemble belongs to the convex MIXED-density class. Each local density
is constructed with Density.pure from its actual normalized ket. -/
theorem pureFiniteSeparable_separable (R : CMatrix (A × B) (A × B))
    (hR : PureFiniteSeparable R) : SeparableMatrix R := by
  obtain ⟨n,E,hreturn⟩ := hR
  refine ⟨n, E.weight, (fun i => Density.pure (E.left i) (E.left_unit i)),
    (fun i => Density.pure (E.right i) (E.right_unit i)),
    E.weight_nonneg, E.weight_sum, ?_⟩
  rw [← hreturn]
  rfl

theorem product_density_separable (α : Density A) (β : Density B) :
    SeparableMatrix (α.tensor β).matrix := by
  refine ⟨1, fun _ => 1, fun _ => α, fun _ => β, ?_, ?_, ?_⟩
  · intro i
    norm_num
  · simp
  · simp [Density.tensor]

/-- Elementary necessity only. Each transposed product is positive because
ordinary transpose preserves positivity; real nonnegative sums preserve it. -/
theorem separable_partialTranspose_positive (R : CMatrix (A × B) (A × B))
    (hR : SeparableMatrix R) : (partialTranspose R).PosSemidef := by
  obtain ⟨n,p,α,β,hp,_hone,hreturn⟩ := hR
  rw [hreturn, partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro i _
  rw [partialTranspose_smul, partialTranspose_kronecker]
  exact ((α i).positive.kronecker (β i).positive.transpose).smul (hp i)

theorem negative_partialTranspose_not_separable
    (R : CMatrix (A × B) (A × B)) (v : A × B → ℂ)
    (hnegative : (star v ⬝ᵥ (partialTranspose R *ᵥ v)).re < 0) :
    ¬ SeparableMatrix R := by
  intro hR
  have hn := (separable_partialTranspose_positive R hR).dotProduct_mulVec_nonneg v
  have hr := (Complex.nonneg_iff.mp hn).1
  exact (not_lt_of_ge hr) hnegative

end Separability

section Measurement
variable {M O : Type*} [Fintype M] [DecidableEq M] [Fintype O]

/-- A finite POVM on the declared accessible mediator; no hidden purifier. -/
def LegalPOVM (E : O → CMatrix M M) : Prop :=
  (∀ o, (E o).PosSemidef) ∧ (∑ o, E o) = 1

/-- Ordinary Born trace probability, in real coordinates. -/
def born (σ : Density M) (E : CMatrix M M) : ℝ :=
  (Matrix.trace (E * σ.matrix)).re

/-- Same factor proof as the accepted pure-binary positive trace pairing,
now written for arbitrary mixed Density inputs without a pure-state premise. -/
theorem born_nonnegative (σ : Density M) (E : CMatrix M M)
    (hE : E.PosSemidef) : 0 ≤ born σ E := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have he : E = Rᴴ * R := by
    simpa only [Matrix.star_eq_conjTranspose] using hR
  have hn := (σ.positive.mul_mul_conjTranspose_same R).trace_nonneg
  have ht : Matrix.trace (R * σ.matrix * Rᴴ) = Matrix.trace (E * σ.matrix) := by
    rw [Matrix.trace_mul_cycle, ← he]
  rw [ht] at hn
  exact (Complex.nonneg_iff.mp hn).1

theorem born_total (σ : Density M) (E : O → CMatrix M M)
    (hE : LegalPOVM E) : (∑ o, born σ (E o)) = 1 := by
  calc
    _ = (Matrix.trace ((∑ o, E o) * σ.matrix)).re := by
      simp [born, Finset.sum_mul, Matrix.trace_sum]
    _ = 1 := by rw [hE.2, Matrix.one_mul, σ.trace_one]; rfl

theorem same_density_same_measurement (σ τ : Density M)
    (h : σ.matrix = τ.matrix) (E : O → CMatrix M M) (o : O) :
    born σ (E o) = born τ (E o) := by
  unfold born
  rw [h]

/-- Equal prior binary task: label 0 means σ, label 1 means τ. This is
actual error of a supplied two-outcome POVM, not a scalar overlap proxy. -/
def binaryError (σ τ : Density M) (E : Fin 2 → CMatrix M M) : ℝ :=
  (born σ (E 1) + born τ (E 0)) / 2

def HasBinaryRecord (σ τ : Density M) (δ : ℝ) : Prop :=
  ∃ E : Fin 2 → CMatrix M M, LegalPOVM E ∧ binaryError σ τ E ≤ δ

theorem equal_density_binary_error (σ τ : Density M)
    (h : σ.matrix = τ.matrix) (E : Fin 2 → CMatrix M M)
    (hE : LegalPOVM E) : binaryError σ τ E = 1 / 2 := by
  have hs := born_total σ E hE
  have hb := same_density_same_measurement σ τ h E 0
  simp only [Fin.sum_univ_two] at hs
  unfold binaryError
  rw [← hb]
  linarith

theorem equal_density_no_binary_record (σ τ : Density M)
    (h : σ.matrix = τ.matrix) (δ : ℝ) (hδ : δ < 1 / 2) :
    ¬ HasBinaryRecord σ τ δ := by
  rintro ⟨E,hE,herr⟩
  rw [equal_density_binary_error σ τ h E hE] at herr
  exact (not_le_of_gt hδ) herr

end Measurement

abbrev Q := Fin 2
abbrev Path := Q × Q

/-- Agreement with the project's older flattened 00,01,10,11 PT convention. -/
theorem partialTranspose_flat (R : CMatrix (Fin 4) (Fin 4)) :
    partialTranspose (R.submatrix (finProdFinEquiv : Path ≃ Fin 4)
      (finProdFinEquiv : Path ≃ Fin 4)) =
      (TwoQubit.partialTranspose R).submatrix (finProdFinEquiv : Path ≃ Fin 4)
        (finProdFinEquiv : Path ≃ Fin 4) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

def pauliX : CMatrix Q Q := fun i j => if i = j then 0 else 1
def pauliZ : CMatrix Q Q := fun i j => if i = j then (if i = 0 then 1 else -1) else 0

/-- Exactly |+><+| in the computational basis. Its tensor square is the
actual product preparation used in the first counterexample. -/
def plusDensity : Density Q where
  matrix := fun _ _ => 1 / 2
  positive := by
    have h := (Matrix.posSemidef_vecMulVec_self_star (fun _ : Q => (1 : ℂ))).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have he : ((1/2 : ℝ) • Matrix.vecMulVec (fun _ : Q => (1 : ℂ))
        (star (fun _ : Q => (1 : ℂ)))) = (fun _ _ : Q => (1/2 : ℂ)) := by
      ext i j
      norm_num [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    rw [he] at h
    exact h
  trace_one := by norm_num [Matrix.trace, Fin.sum_univ_two]

def plusKet : Q → ℂ := fun _ => (Real.sqrt 2 : ℂ) / 2

theorem plusDensity_pure_matrix :
    plusDensity.matrix = Matrix.vecMulVec plusKet (star plusKet) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext i j
  norm_num [plusDensity, Matrix.vecMulVec_apply, plusKet, Complex.star_def] <;>
    linear_combination (-1 / 4 : ℂ) * hs

theorem plusKet_normalized : (∑ i, plusKet i * star (plusKet i)) = 1 := by
  have h := congrArg Matrix.trace plusDensity_pure_matrix
  rw [plusDensity.trace_one, Matrix.trace_vecMulVec] at h
  simpa only [dotProduct] using h.symm

def productInput : Density Path := plusDensity.tensor plusDensity

theorem productInput_matrix : productInput.matrix = fun _ _ => (1 / 4 : ℂ) := by
  ext x y
  norm_num [productInput, Density.tensor, plusDensity, Matrix.kroneckerMap_apply]

theorem productInput_separable : SeparableMatrix productInput.matrix :=
  product_density_separable plusDensity plusDensity

/-- The actual physical output is derived from tensor/encode/partial trace. -/
theorem physical_output_schur {X M : Type*}
    [Fintype X] [DecidableEq X] [Fintype M] [DecidableEq M]
    (σ : Density M) (U : X → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (ρ : Density X) :
    (ControlledSchur.dilationDensity σ U hU ρ).matrix =
      ControlledSchur.schur (ControlledSchur.gram σ.matrix U) ρ.matrix := by
  change partialTraceRight (ControlledSchur.controlled U * (ρ.matrix ⊗ₖ σ.matrix) *
    (ControlledSchur.controlled U)ᴴ) = _
  exact ControlledSchur.partial_trace_schur U ρ.matrix σ.matrix

def computationalPOVM (o : Q) : CMatrix Q Q := (Density.basis o).matrix

theorem computationalPOVM_legal : LegalPOVM computationalPOVM := by
  refine ⟨fun o => (Density.basis o).positive, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [computationalPOVM, Density.basis_matrix, Fin.sum_univ_two,
      Matrix.single_apply, Matrix.one_apply, Matrix.sum_apply]

/-! First original witness: one physical pure mediator; branches I,X,X,−X.
The minus sign is the original phase pi on 11. -/
def onePairEnvironment : Density Q := Density.basis 0

def onePairBranch (x : Path) : CMatrix Q Q :=
  if x = (0,0) then 1 else if x = (1,1) then -pauliX else pauliX

theorem onePairBranch_isometry (x : Path) : IsEncoding (onePairBranch x) := by
  change (onePairBranch x)ᴴ * onePairBranch x = 1
  rcases x with ⟨a,b⟩
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [onePairBranch, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply]

theorem onePairBranch_coisometry (x : Path) :
    onePairBranch x * (onePairBranch x)ᴴ = 1 := by
  rcases x with ⟨a,b⟩
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [onePairBranch, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply]

def onePairConditional (x : Path) : Density Q :=
  onePairEnvironment.encode (onePairBranch x) (onePairBranch_isometry x)

theorem onePairConditional_matrix (x : Path) :
    (onePairConditional x).matrix =
      if x = (0,0) then (Density.basis (0 : Q)).matrix else (Density.basis (1 : Q)).matrix := by
  rcases x with ⟨a,b⟩
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [onePairConditional, onePairEnvironment, Density.encode,
      Density.basis_matrix, onePairBranch, pauliX, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.one_apply]

def onePairRecordLabel (x : Path) : Q := if x = (0,0) then 0 else 1
def onePairPhase (x : Path) : ℂ := if x = (1,1) then -1 else 1

/-- Matrix in order 00,01,10,11:
[[1,0,0,0],[0,1,1,−1],[0,1,1,−1],[0,−1,−1,1]]. -/
def onePairGram : CMatrix Path Path := fun x y =>
  if onePairRecordLabel x = onePairRecordLabel y then onePairPhase x * onePairPhase y else 0

theorem onePair_gram :
    ControlledSchur.gram onePairEnvironment.matrix onePairBranch = onePairGram := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [ControlledSchur.gram, onePairEnvironment, Density.basis_matrix, onePairBranch, pauliX,
      onePairGram, onePairRecordLabel, onePairPhase, Matrix.trace, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.one_apply]

theorem onePair_pair_overlap_zero :
    ControlledSchur.gram onePairEnvironment.matrix onePairBranch (0,0) (1,1) = 0 := by
  rw [onePair_gram]
  norm_num [onePairGram, onePairRecordLabel, onePairPhase]

theorem onePair_binary_readout (o : Q) :
    born (onePairConditional (0,0)) (computationalPOVM o) = (if o = 0 then 1 else 0) ∧
    born (onePairConditional (1,1)) (computationalPOVM o) = (if o = 1 then 1 else 0) := by
  unfold born
  rw [onePairConditional_matrix, onePairConditional_matrix]
  fin_cases o <;>
    norm_num [computationalPOVM, Density.basis_matrix, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single_apply]

theorem onePair_perfect_binary_error :
    binaryError (onePairConditional (0,0)) (onePairConditional (1,1)) computationalPOVM = 0 := by
  unfold binaryError
  rw [(onePair_binary_readout 1).1, (onePair_binary_readout 0).2]
  norm_num

theorem onePair_perfect_binary_record :
    HasBinaryRecord (onePairConditional (0,0)) (onePairConditional (1,1)) 0 :=
  ⟨computationalPOVM, computationalPOVM_legal, onePair_perfect_binary_error.le⟩

def onePairOutput : Density Path :=
  ControlledSchur.dilationDensity onePairEnvironment onePairBranch onePairBranch_isometry productInput

theorem onePairOutput_matrix : onePairOutput.matrix = (1 / 4 : ℝ) • onePairGram := by
  change (ControlledSchur.dilationDensity _ _ _ _).matrix = _
  rw [physical_output_schur, onePair_gram, productInput_matrix]
  ext x y
  norm_num [ControlledSchur.schur, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Rational negative quadratic witness; proves actual density entanglement. -/
def onePairNegativeVector (x : Path) : ℂ := if x = (0,0) then -1 else 1

theorem onePair_negative_quadratic :
    star onePairNegativeVector ⬝ᵥ
      (partialTranspose onePairOutput.matrix *ᵥ onePairNegativeVector) = (-1 / 2 : ℂ) := by
  rw [onePairOutput_matrix]
  norm_num [partialTranspose, onePairGram, onePairRecordLabel, onePairPhase,
    onePairNegativeVector, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]

theorem onePairOutput_not_separable : ¬ SeparableMatrix onePairOutput.matrix := by
  apply negative_partialTranspose_not_separable _ onePairNegativeVector
  rw [onePair_negative_quadratic]
  norm_num

theorem onePairOutput_not_pureFiniteSeparable : ¬ PureFiniteSeparable onePairOutput.matrix := by
  intro h
  exact onePairOutput_not_separable (pureFiniteSeparable_separable _ h)

theorem onePair_channel_entangles_product :
    ∃ ρ : Density Path, SeparableMatrix ρ.matrix ∧
      ¬ SeparableMatrix (ControlledSchur.dilationDensity onePairEnvironment onePairBranch
        onePairBranch_isometry ρ).matrix :=
  ⟨productInput, productInput_separable, onePairOutput_not_separable⟩

/-- The exact original analytic eigenvalue, not a rational replacement. -/
def onePairNegativeEigenvalue : ℝ := (1 - Real.sqrt 3) / 4

def onePairEigenvector (x : Path) : ℂ :=
  if x = (0,0) then 1 else if x = (1,1) then -(Real.sqrt 3 : ℂ) else -1

theorem onePairEigenvector_nonzero : onePairEigenvector ≠ 0 := by
  intro h
  have he := congrFun h (0,0)
  norm_num [onePairEigenvector] at he

theorem onePairNegativeEigenvalue_negative : onePairNegativeEigenvalue < 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  unfold onePairNegativeEigenvalue
  nlinarith

theorem onePair_exact_negative_eigenpair :
    partialTranspose onePairOutput.matrix *ᵥ onePairEigenvector =
      (onePairNegativeEigenvalue : ℂ) • onePairEigenvector := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [onePairOutput_matrix]
  ext ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [partialTranspose, onePairGram, onePairRecordLabel, onePairPhase,
      onePairEigenvector, onePairNegativeEigenvalue, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_sub] <;> ring_nf <;> simp [hs] <;> ring

/-- First original counterexample on the SAME actual controlled family. -/
theorem perfect_one_pair_record_with_entanglement :
    HasBinaryRecord (onePairConditional (0,0)) (onePairConditional (1,1)) 0 ∧
    ¬ SeparableMatrix onePairOutput.matrix ∧
    onePairNegativeEigenvalue < 0 ∧ onePairEigenvector ≠ 0 ∧
    partialTranspose onePairOutput.matrix *ᵥ onePairEigenvector =
      (onePairNegativeEigenvalue : ℂ) • onePairEigenvector :=
  ⟨onePair_perfect_binary_record, onePairOutput_not_separable,
    onePairNegativeEigenvalue_negative, onePairEigenvector_nonzero,
    onePair_exact_negative_eigenpair⟩

/-! Second original witness: actual mixed qubit mediator I/2, with Pauli
branches I,X,Z,XZ. All four conditional physical mediator states are I/2. -/
def mixedEnvironment : Density Q where
  matrix := (1 / 2 : ℝ) • (1 : CMatrix Q Q)
  positive := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
  trace_one := by norm_num [Matrix.trace, Fin.sum_univ_two]

theorem mixedEnvironment_purity :
    Matrix.trace (mixedEnvironment.matrix * mixedEnvironment.matrix) = (1 / 2 : ℂ) := by
  norm_num [mixedEnvironment, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]

def pauliBranch (x : Path) : CMatrix Q Q :=
  if x.1 = 0 then (if x.2 = 0 then 1 else pauliX)
  else if x.2 = 0 then pauliZ else pauliX * pauliZ

theorem pauliBranch_isometry (x : Path) : IsEncoding (pauliBranch x) := by
  change (pauliBranch x)ᴴ * pauliBranch x = 1
  rcases x with ⟨a,b⟩
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliBranch, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply]

theorem pauliBranch_coisometry (x : Path) : pauliBranch x * (pauliBranch x)ᴴ = 1 := by
  rcases x with ⟨a,b⟩
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliBranch, pauliX, pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.one_apply]

def pauliConditional (x : Path) : Density Q :=
  mixedEnvironment.encode (pauliBranch x) (pauliBranch_isometry x)

theorem pauliConditional_matrix (x : Path) :
    (pauliConditional x).matrix = mixedEnvironment.matrix := by
  change pauliBranch x * ((1 / 2 : ℝ) • 1) * (pauliBranch x)ᴴ = (1 / 2 : ℝ) • 1
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, pauliBranch_coisometry]

theorem pauli_gram : ControlledSchur.gram mixedEnvironment.matrix pauliBranch = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [ControlledSchur.gram, mixedEnvironment, pauliBranch, pauliX, pauliZ, Matrix.trace,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.ext_iff]

def dephase (R : CMatrix Path Path) : CMatrix Path Path :=
  fun x y => if x = y then R x y else 0

theorem schur_identity_dephase (R : CMatrix Path Path) : ControlledSchur.schur 1 R = dephase R := by
  ext x y
  by_cases h : x = y <;> simp [ControlledSchur.schur, dephase, Matrix.one_apply, h]

/-- Complete dephasing on ALL complex system matrices, not only |++>. -/
theorem pauli_physical_complete_dephasing (R : CMatrix Path Path) :
    partialTraceRight (ControlledSchur.controlled pauliBranch * (R ⊗ₖ mixedEnvironment.matrix) *
      (ControlledSchur.controlled pauliBranch)ᴴ) = dephase R := by
  rw [ControlledSchur.partial_trace_schur, pauli_gram, schur_identity_dephase]

theorem pauli_channel_complete_dephasing (R : CMatrix Path Path) :
    krausMap (ControlledSchur.channel mixedEnvironment pauliBranch pauliBranch_isometry).operator R =
      dephase R := by
  rw [ControlledSchur.channel_on_all_matrices, pauli_gram, schur_identity_dephase]

theorem pauli_density_complete_dephasing (ρ : Density Path) :
    (ControlledSchur.dilationDensity mixedEnvironment pauliBranch pauliBranch_isometry ρ).matrix =
      dephase ρ.matrix := by
  rw [physical_output_schur, pauli_gram, schur_identity_dephase]

/-- Any finite measurement has identical actual probabilities for all paths.
The equality even holds for arbitrary effects, so every legal POVM is covered. -/
theorem pauli_all_measurements_identical {O : Type*} [Fintype O]
    (E : O → CMatrix Q Q) (x y : Path) (o : O) :
    born (pauliConditional x) (E o) = born (pauliConditional y) (E o) := by
  apply same_density_same_measurement
  rw [pauliConditional_matrix, pauliConditional_matrix]

theorem pauli_binary_error_half (x y : Path) (E : Fin 2 → CMatrix Q Q)
    (hE : LegalPOVM E) : binaryError (pauliConditional x) (pauliConditional y) E = 1 / 2 := by
  apply equal_density_binary_error _ _ _ E hE
  rw [pauliConditional_matrix, pauliConditional_matrix]

theorem pauli_no_binary_records (x y : Path) (δ : ℝ) (hδ : δ < 1 / 2) :
    ¬ HasBinaryRecord (pauliConditional x) (pauliConditional y) δ := by
  apply equal_density_no_binary_record _ _ _ δ hδ
  rw [pauliConditional_matrix, pauliConditional_matrix]

/-- The second counterexample's explicitly declared original binary task. -/
theorem mixed_dephasing_without_records (δ : ℝ) (hδ : δ < 1 / 2) :
    (∀ R : CMatrix Path Path,
      partialTraceRight (ControlledSchur.controlled pauliBranch * (R ⊗ₖ mixedEnvironment.matrix) *
        (ControlledSchur.controlled pauliBranch)ᴴ) = dephase R) ∧
    (pauliConditional (0,0)).matrix = (pauliConditional (1,1)).matrix ∧
    ¬ HasBinaryRecord (pauliConditional (0,0)) (pauliConditional (1,1)) δ := by
  refine ⟨pauli_physical_complete_dephasing, ?_, pauli_no_binary_records _ _ δ hδ⟩
  rw [pauliConditional_matrix, pauliConditional_matrix]

/-- Both original physical counterexamples, with concrete laws and their
binary tasks on the same declared accessible mediator carrier. -/
theorem original_T9_COUNTER (δ : ℝ) (hδ : δ < 1 / 2) :
    (∀ x, IsEncoding (onePairBranch x)) ∧
    SeparableMatrix productInput.matrix ∧
    HasBinaryRecord (onePairConditional (0,0)) (onePairConditional (1,1)) 0 ∧
    ¬ SeparableMatrix onePairOutput.matrix ∧
    (∀ x, IsEncoding (pauliBranch x)) ∧
    (∀ R : CMatrix Path Path,
      partialTraceRight (ControlledSchur.controlled pauliBranch * (R ⊗ₖ mixedEnvironment.matrix) *
        (ControlledSchur.controlled pauliBranch)ᴴ) = dephase R) ∧
    (∀ x y : Path, ¬ HasBinaryRecord (pauliConditional x) (pauliConditional y) δ) :=
  ⟨onePairBranch_isometry, productInput_separable, onePair_perfect_binary_record,
    onePairOutput_not_separable, pauliBranch_isometry,
    pauli_physical_complete_dephasing, fun x y => pauli_no_binary_records x y δ hδ⟩

end SixBirdsQGGR.Mediation.Classification

/- Critical exports for the future Root-owned check. No source-only typing or
axiom result is claimed by this author packet. -/
#print axioms SixBirdsQGGR.Mediation.Classification.separable_partialTranspose_positive
#print axioms SixBirdsQGGR.Mediation.Classification.pureFiniteSeparable_separable
#print axioms SixBirdsQGGR.Mediation.Classification.negative_partialTranspose_not_separable
#print axioms SixBirdsQGGR.Mediation.Classification.born_nonnegative
#print axioms SixBirdsQGGR.Mediation.Classification.born_total
#print axioms SixBirdsQGGR.Mediation.Classification.equal_density_binary_error
#print axioms SixBirdsQGGR.Mediation.Classification.equal_density_no_binary_record
#print axioms SixBirdsQGGR.Mediation.Classification.partialTranspose_flat
#print axioms SixBirdsQGGR.Mediation.Classification.plusDensity_pure_matrix
#print axioms SixBirdsQGGR.Mediation.Classification.plusKet_normalized
#print axioms SixBirdsQGGR.Mediation.Classification.productInput_separable
#print axioms SixBirdsQGGR.Mediation.Classification.physical_output_schur
#print axioms SixBirdsQGGR.Mediation.Classification.computationalPOVM_legal
#print axioms SixBirdsQGGR.Mediation.Classification.onePairBranch_isometry
#print axioms SixBirdsQGGR.Mediation.Classification.onePairBranch_coisometry
#print axioms SixBirdsQGGR.Mediation.Classification.onePairConditional_matrix
#print axioms SixBirdsQGGR.Mediation.Classification.onePair_gram
#print axioms SixBirdsQGGR.Mediation.Classification.onePair_binary_readout
#print axioms SixBirdsQGGR.Mediation.Classification.onePair_perfect_binary_record
#print axioms SixBirdsQGGR.Mediation.Classification.onePairOutput_matrix
#print axioms SixBirdsQGGR.Mediation.Classification.onePair_negative_quadratic
#print axioms SixBirdsQGGR.Mediation.Classification.onePairOutput_not_separable
#print axioms SixBirdsQGGR.Mediation.Classification.onePairOutput_not_pureFiniteSeparable
#print axioms SixBirdsQGGR.Mediation.Classification.onePair_channel_entangles_product
#print axioms SixBirdsQGGR.Mediation.Classification.onePair_exact_negative_eigenpair
#print axioms SixBirdsQGGR.Mediation.Classification.perfect_one_pair_record_with_entanglement
#print axioms SixBirdsQGGR.Mediation.Classification.mixedEnvironment_purity
#print axioms SixBirdsQGGR.Mediation.Classification.pauliBranch_isometry
#print axioms SixBirdsQGGR.Mediation.Classification.pauliBranch_coisometry
#print axioms SixBirdsQGGR.Mediation.Classification.pauliConditional_matrix
#print axioms SixBirdsQGGR.Mediation.Classification.pauli_gram
#print axioms SixBirdsQGGR.Mediation.Classification.pauli_physical_complete_dephasing
#print axioms SixBirdsQGGR.Mediation.Classification.pauli_channel_complete_dephasing
#print axioms SixBirdsQGGR.Mediation.Classification.pauli_density_complete_dephasing
#print axioms SixBirdsQGGR.Mediation.Classification.pauli_all_measurements_identical
#print axioms SixBirdsQGGR.Mediation.Classification.pauli_binary_error_half
#print axioms SixBirdsQGGR.Mediation.Classification.pauli_no_binary_records
#print axioms SixBirdsQGGR.Mediation.Classification.mixed_dephasing_without_records
#print axioms SixBirdsQGGR.Mediation.Classification.original_T9_COUNTER

-- Instrumentation only. The preceding entire 559-line science is literal.
set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Mediation.Classification do
    throwError "P1049 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Mediation.Classification.partialTranspose, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.partialTranspose_twice, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.partialTranspose_kronecker, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.partialTranspose_smul, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.partialTranspose_sum, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.SeparableMatrix, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.PureProductEnsemble, "INDUCTIVE"),
    (`SixBirdsQGGR.Mediation.Classification.PureProductEnsemble.matrix, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.PureFiniteSeparable, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.pureFiniteSeparable_separable, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.product_density_separable, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.separable_partialTranspose_positive, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.negative_partialTranspose_not_separable, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.LegalPOVM, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.born, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.born_nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.born_total, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.same_density_same_measurement, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.binaryError, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.HasBinaryRecord, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.equal_density_binary_error, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.equal_density_no_binary_record, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.Q, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.Path, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.partialTranspose_flat, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauliX, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.pauliZ, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.plusDensity, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.plusKet, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.plusDensity_pure_matrix, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.plusKet_normalized, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.productInput, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.productInput_matrix, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.productInput_separable, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.physical_output_schur, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.computationalPOVM, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.computationalPOVM_legal, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairEnvironment, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePairBranch, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePairBranch_isometry, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairBranch_coisometry, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairConditional, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePairConditional_matrix, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairRecordLabel, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePairPhase, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePairGram, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePair_gram, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePair_pair_overlap_zero, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePair_binary_readout, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePair_perfect_binary_error, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePair_perfect_binary_record, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairOutput, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePairOutput_matrix, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairNegativeVector, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePair_negative_quadratic, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairOutput_not_separable, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairOutput_not_pureFiniteSeparable, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePair_channel_entangles_product, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairNegativeEigenvalue, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePairEigenvector, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.onePairEigenvector_nonzero, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePairNegativeEigenvalue_negative, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.onePair_exact_negative_eigenpair, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.perfect_one_pair_record_with_entanglement, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.mixedEnvironment, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.mixedEnvironment_purity, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauliBranch, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.pauliBranch_isometry, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauliBranch_coisometry, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauliConditional, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.pauliConditional_matrix, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauli_gram, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.dephase, "DEFINITION"),
    (`SixBirdsQGGR.Mediation.Classification.schur_identity_dephase, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauli_physical_complete_dephasing, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauli_channel_complete_dephasing, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauli_density_complete_dephasing, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauli_all_measurements_identical, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauli_binary_error_half, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.pauli_no_binary_records, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.mixed_dephasing_without_records, "THEOREM"),
    (`SixBirdsQGGR.Mediation.Classification.original_T9_COUNTER, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM"
    | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE"
    | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR"
    | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE"
    | .quotInfo _ => "QUOTIENT"
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P1049 missing explicit {n}"
    unless kindOf info == wanted do throwError "P1049 wrong explicit kind {n}: {kindOf info}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P1049 explicit declaration imported {n}"
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.toString.startsWith "SixBirdsQGGR.Mediation.Classification." && (env.getModuleIdxFor? n).isNone then
      let some info := env.checked.get.find? n | throwError "P1049 unchecked local export {n}"
      if info.isUnsafe || info.isPartial then throwError "P1049 unsafe/partial export {n}"
      let fullType ← Lean.Elab.Command.liftTermElabM do
        let f ← Lean.Meta.ppExpr info.type
        pure f.pretty
      roots := roots.push n
      logInfo m!"P1049_EXPORT:{(Json.mkObj [
        ("name",toJson n.toString),("kind",toJson (kindOf info)),
        ("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("full_type",toJson fullType),("module_idx_none",toJson true),
        ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]).compress}"
  for (n, _) in inventory do
    unless roots.contains n do throwError "P1049 missing explicit declaration in export enumeration {n}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P1049 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P1049 unexpected axiom {n}"
  logInfo m!"P1049_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1049_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1049_AUDIT:{(Json.mkObj [
    ("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"
