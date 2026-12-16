import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Tensors.FiniteProduct
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import SixBirdsQGGR.Foundation.BasisStates
import SixBirdsQGGR.Foundation.PositiveGramFactor
import SixBirdsQGGR.Foundation.MatrixRank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import SixBirdsQGGR.Mediation.UniformPhase
import SixBirdsQGGR.Mediation.CHSH
import SixBirdsQGGR.Mediation.PartialTranspose
import SixBirdsQGGR.Records.XIVAdapter
import SixBirdsQGGR.Mediation.Classification
import SixBirdsQGGR.Foundation.PartialTrace

/-! P3382 fresh unexecuted Source proof port of canonical IndexedFragments
15336b7bec41f1ab7e954b43b3678c9fc32d6016a29bc22a1f23dd8f51e4daeb.
Only this provenance comment and the namespace are changed. The full indexed
tensor/phase/ordinary-trace/CPTP/native mathematics is preserved. No old indexed
object is imported, copied, rekeyed or rebuilt; fresh checking and parent
qualification remain Root's responsibility. No original completion claim. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.UniformIndexedWitnesses

universe u v w z
variable {X : Type u} [Fintype X] [DecidableEq X]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {M : K → Type w} [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]

/-- The actual exponential phase, with the same real angle convention as T9. -/
def phase (r : ℝ) : ℂ := Complex.exp ((r : ℂ) * Complex.I)

theorem phase_star (r : ℝ) : star (phase r) = phase (-r) := by
  change (starRingEnd ℂ) (Complex.exp ((r : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj]
  apply congrArg Complex.exp
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem phase_relative (a b : ℝ) : phase a * star (phase b) = phase (a - b) := by
  rw [phase_star]
  unfold phase
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [Complex.ofReal_neg, Complex.ofReal_sub]
  ring

theorem phase_unit (r : ℝ) : star (phase r) * phase r = 1 := by
  calc
    _ = phase r * star (phase r) := mul_comm _ _
    _ = phase (r - r) := phase_relative r r
    _ = 1 := by simp [phase]

theorem phase_zero : phase 0 = 1 := by simp [phase]

/-- The environment is the actual indexed product density, including K empty. -/
def mediator (σ : ∀ k, Density (M k)) : Density (∀ k, M k) :=
  FiniteTensor.density σ

theorem mediator_matrix (σ : ∀ k, Density (M k)) :
    (mediator σ).matrix = FiniteTensor.matrix (fun k => (σ k).matrix) := rfl

theorem mediator_positive (σ : ∀ k, Density (M k)) :
    (mediator σ).matrix.PosSemidef := (mediator σ).positive

theorem mediator_trace_one (σ : ∀ k, Density (M k)) :
    Matrix.trace (mediator σ).matrix = 1 := (mediator σ).trace_one

def bareBranch (U : ∀ k, X → CMatrix (M k) (M k)) :
    X → CMatrix (∀ k, M k) (∀ k, M k) :=
  fun x => FiniteTensor.matrix (fun k => U k x)

/-- exp(i θx) times the actual indexed tensor operator, not a Gram definition. -/
def branch (θ : X → ℝ) (U : ∀ k, X → CMatrix (M k) (M k)) :
    X → CMatrix (∀ k, M k) (∀ k, M k) :=
  ControlledSchur.phased (fun x => phase (θ x)) (bareBranch U)

theorem bareBranch_isometry (U : ∀ k, X → CMatrix (M k) (M k))
    (hU : ∀ k x, IsEncoding (U k x)) (x : X) : IsEncoding (bareBranch U x) :=
  FiniteTensor.matrix_isometry (fun k => U k x) (fun k => hU k x)

theorem branch_isometry (θ : X → ℝ) (U : ∀ k, X → CMatrix (M k) (M k))
    (hU : ∀ k x, IsEncoding (U k x)) : ∀ x, IsEncoding (branch θ U x) :=
  ControlledSchur.phased_isometry (fun x => phase (θ x)) (bareBranch U)
    (fun x => phase_unit (θ x)) (bareBranch_isometry U hU)

theorem controlled_isometry (θ : X → ℝ) (U : ∀ k, X → CMatrix (M k) (M k))
    (hU : ∀ k x, IsEncoding (U k x)) :
    IsEncoding (ControlledSchur.controlled (branch θ U)) :=
  ControlledSchur.controlled_isometry (branch θ U) (branch_isometry θ U hU)

def fragmentGram (σ : ∀ k, Density (M k))
    (U : ∀ k, X → CMatrix (M k) (M k)) (k : K) : CMatrix X X :=
  ControlledSchur.gram (σ k).matrix (U k)

/-- Defined by the actual total mediator trace, not by the desired product. -/
def kernel (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) : CMatrix X X :=
  ControlledSchur.gram (mediator σ).matrix (branch θ U)

/-- All indexed products are actual product-basis matrices. This identity even
allows arbitrary complex S, and needs no local positivity or isometry. -/
theorem gram_product (S : ∀ k, CMatrix (M k) (M k))
    (U : ∀ k, X → CMatrix (M k) (M k)) (x y : X) :
    ControlledSchur.gram (FiniteTensor.matrix S) (bareBranch U) x y =
      ∏ k, Matrix.trace (S k * (U k y)ᴴ * U k x) := by
  unfold ControlledSchur.gram bareBranch
  rw [← FiniteTensor.matrix_conjTranspose, ← FiniteTensor.matrix_mul,
    ← FiniteTensor.matrix_mul, FiniteTensor.trace_matrix]

theorem kernel_product (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (x y : X) :
    kernel σ θ U x y =
      phase (θ x - θ y) * ∏ k, fragmentGram σ U k x y := by
  change ControlledSchur.gram (FiniteTensor.matrix (fun k => (σ k).matrix))
    (ControlledSchur.phased (fun x => phase (θ x)) (bareBranch U)) x y = _
  rw [ControlledSchur.gram_phased, phase_relative, gram_product]
  rfl

theorem kernel_positive (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) : (kernel σ θ U).PosSemidef :=
  ControlledSchur.gram_positive (mediator σ) (branch θ U)

theorem kernel_diagonal (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (hU : ∀ k x, IsEncoding (U k x))
    (x : X) : kernel σ θ U x x = 1 :=
  ControlledSchur.gram_diagonal (mediator σ) (branch θ U) (branch_isometry θ U hU) x

/-- Entry dictionary on EVERY complex input, not only a density or diagonal. -/
theorem dilation_entry (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (A : CMatrix X X) (x y : X) :
    partialTraceRight (ControlledSchur.controlled (branch θ U) *
      (A ⊗ₖ (mediator σ).matrix) * (ControlledSchur.controlled (branch θ U))ᴴ) x y =
      (phase (θ x - θ y) * ∏ k, fragmentGram σ U k x y) * A x y := by
  rw [ControlledSchur.partial_trace_schur]
  change kernel σ θ U x y * A x y = _
  rw [kernel_product]

/-- P475 supplies the actual finite diagonal Kraus construction from the
positive total density. Completeness is derived from local branch isometries. -/
def channel (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (hU : ∀ k x, IsEncoding (U k x)) :
    KrausChannel X :=
  ControlledSchur.channel (mediator σ) (branch θ U) (branch_isometry θ U hU)

theorem channel_action (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (hU : ∀ k x, IsEncoding (U k x))
    (A : CMatrix X X) :
    krausMap (channel σ θ U hU).operator A = ControlledSchur.schur (kernel σ θ U) A :=
  ControlledSchur.channel_on_all_matrices (mediator σ) (branch θ U)
    (branch_isometry θ U hU) A

theorem channel_trace_preserving (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (hU : ∀ k x, IsEncoding (U k x))
    (A : CMatrix X X) :
    Matrix.trace (ControlledSchur.schur (kernel σ θ U) A) = Matrix.trace A :=
  ControlledSchur.schur_trace_preserving (mediator σ) (branch θ U)
    (branch_isometry θ U hU) A

theorem channel_completely_positive {C : Type z} [Fintype C] [DecidableEq C]
    (σ : ∀ k, Density (M k)) (θ : X → ℝ) (U : ∀ k, X → CMatrix (M k) (M k))
    (hU : ∀ k x, IsEncoding (U k x))
    (A : CMatrix (X × C) (X × C)) (hA : A.PosSemidef) :
    (matrixAmplification (ControlledSchur.schur (kernel σ θ U)) A).PosSemidef :=
  ControlledSchur.schur_completely_positive (mediator σ) (branch θ U) A hA

/-- Native tensor/encode/discard circuit with precisely the indexed mediator. -/
def nativeOutput (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (hU : ∀ k x, IsEncoding (U k x))
    (ρ : Density X) : Density X :=
  ControlledSchur.dilationDensity (mediator σ) (branch θ U)
    (branch_isometry θ U hU) ρ

theorem native_density_return (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (hU : ∀ k x, IsEncoding (U k x))
    (ρ : Density X) :
    ((channel σ θ U hU).apply ρ).matrix = (nativeOutput σ θ U hU ρ).matrix :=
  ControlledSchur.channel_density_matrix (mediator σ) (branch θ U)
    (branch_isometry θ U hU) ρ

theorem native_density_entry (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (hU : ∀ k x, IsEncoding (U k x))
    (ρ : Density X) (x y : X) :
    (nativeOutput σ θ U hU ρ).matrix x y =
      (phase (θ x - θ y) * ∏ k, fragmentGram σ U k x y) * ρ.matrix x y :=
  dilation_entry σ θ U ρ.matrix x y

/-- Literal original four-path / n-fragment carrier return, including n=0.
The right side uses the exponential and each original fragment trace. -/
theorem original_two_path_density_return {n : ℕ} {F : Fin n → Type w}
    [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]
    (σ : ∀ k, Density (F k)) (θ : (Fin 2 × Fin 2) → ℝ)
    (U : ∀ k, (Fin 2 × Fin 2) → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) (ρ : Density (Fin 2 × Fin 2))
    (x y : Fin 2 × Fin 2) :
    (nativeOutput σ θ U hU ρ).matrix x y =
      (Complex.exp (((θ x - θ y : ℝ) : ℂ) * Complex.I) *
        ∏ k : Fin n, Matrix.trace ((σ k).matrix * (U k y)ᴴ * U k x)) * ρ.matrix x y := by
  simpa only [phase, fragmentGram, ControlledSchur.gram] using
    native_density_entry σ θ U hU ρ x y

section IndexReindex
variable {L : Type z} [Fintype L] [DecidableEq L]

/-- Actual dependent basis equivalence for renumbering fragment indices. -/
def reindexTuple (e : K ≃ L) : (∀ k, M k) ≃ (∀ l, M (e.symm l)) :=
  Equiv.piCongrLeft' M e

theorem reindexTuple_apply (e : K ≃ L) (p : ∀ k, M k) (l : L) :
    reindexTuple e p l = p (e.symm l) := rfl

theorem matrix_reindex_indices (e : K ≃ L) (A : ∀ k, CMatrix (M k) (M k)) :
    Matrix.reindex (reindexTuple e) (reindexTuple e) (FiniteTensor.matrix A) =
      FiniteTensor.matrix (fun l => A (e.symm l)) := by
  ext p q
  change (∏ k, A k ((reindexTuple e).symm p k) ((reindexTuple e).symm q k)) = _
  calc
    _ = ∏ l, A (e.symm l) ((reindexTuple e).symm p (e.symm l))
        ((reindexTuple e).symm q (e.symm l)) := (e.symm.prod_comp _).symm
    _ = ∏ l, A (e.symm l) (p l) (q l) := by
      apply Finset.prod_congr rfl
      intro l _
      simp only [reindexTuple, Equiv.piCongrLeft'_symm_apply_apply]

theorem mediator_reindex_indices (e : K ≃ L) (σ : ∀ k, Density (M k)) :
    (mediator (fun l => σ (e.symm l))).matrix =
      Matrix.reindex (reindexTuple e) (reindexTuple e) (mediator σ).matrix :=
  (matrix_reindex_indices e (fun k => (σ k).matrix)).symm

theorem branch_reindex_indices (e : K ≃ L) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (x : X) :
    branch θ (fun l => U (e.symm l)) x =
      Matrix.reindex (reindexTuple e) (reindexTuple e) (branch θ U x) := by
  change phase (θ x) • FiniteTensor.matrix (fun l => U (e.symm l) x) = _
  rw [← matrix_reindex_indices e (fun k => U k x)]
  rfl
end IndexReindex

section FiberReindex
variable {N : K → Type z} [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)]

theorem matrix_reindex_fibers (d : ∀ k, M k ≃ N k)
    (A : ∀ k, CMatrix (M k) (M k)) :
    Matrix.reindex (Equiv.piCongrRight d) (Equiv.piCongrRight d) (FiniteTensor.matrix A) =
      FiniteTensor.matrix (fun k => Matrix.reindex (d k) (d k) (A k)) := by
  ext p q
  rfl

theorem mediator_reindex_fibers (d : ∀ k, M k ≃ N k) (σ : ∀ k, Density (M k)) :
    (mediator (fun k => (σ k).reindex (d k))).matrix =
      Matrix.reindex (Equiv.piCongrRight d) (Equiv.piCongrRight d) (mediator σ).matrix :=
  (matrix_reindex_fibers d (fun k => (σ k).matrix)).symm

theorem branch_reindex_fibers (d : ∀ k, M k ≃ N k) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (x : X) :
    branch θ (fun k x => Matrix.reindex (d k) (d k) (U k x)) x =
      Matrix.reindex (Equiv.piCongrRight d) (Equiv.piCongrRight d) (branch θ U x) := by
  ext p q
  rfl
end FiberReindex

/-- Native ordinary-trace Gram is invariant under a genuine mediator basis
equivalence; no supplied Gram equality or target-return record is used. -/
theorem gram_basis_reindex {P : Type v} {Q : Type w}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
    (e : P ≃ Q) (S : CMatrix P P) (U : X → CMatrix P P) :
    ControlledSchur.gram (Matrix.reindex e e S)
      (fun x => Matrix.reindex e e (U x)) = ControlledSchur.gram S U := by
  ext x y
  have hadj : (Matrix.reindex e e (U y))ᴴ = Matrix.reindex e e (U y)ᴴ := by
    ext i j
    rfl
  have hmul (A B : CMatrix P P) :
      Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) :=
    (Matrix.reindexAlgEquiv_mul ℂ ℂ e A B).symm
  unfold ControlledSchur.gram
  rw [hadj, hmul, hmul]
  change (∑ i : Q, (S * (U y)ᴴ * U x) (e.symm i) (e.symm i)) =
    ∑ j : P, (S * (U y)ᴴ * U x) j j
  exact e.symm.sum_comp (fun j : P => (S * (U y)ᴴ * U x) j j)

theorem kernel_reindex_indices {L : Type z} [Fintype L] [DecidableEq L]
    (e : K ≃ L) (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) :
    kernel (fun l => σ (e.symm l)) θ (fun l => U (e.symm l)) = kernel σ θ U := by
  unfold kernel
  rw [mediator_reindex_indices]
  have hbranch : branch θ (fun l => U (e.symm l)) =
      fun x => Matrix.reindex (reindexTuple e) (reindexTuple e) (branch θ U x) := by
    funext x
    exact branch_reindex_indices e θ U x
  rw [hbranch]
  exact gram_basis_reindex (reindexTuple e) (mediator σ).matrix (branch θ U)

theorem kernel_reindex_fibers {N : K → Type z}
    [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)] (d : ∀ k, M k ≃ N k)
    (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) :
    kernel (fun k => (σ k).reindex (d k)) θ
      (fun k x => Matrix.reindex (d k) (d k) (U k x)) = kernel σ θ U := by
  unfold kernel
  rw [mediator_reindex_fibers]
  have hbranch : branch θ (fun k x => Matrix.reindex (d k) (d k) (U k x)) =
      fun x => Matrix.reindex (Equiv.piCongrRight d) (Equiv.piCongrRight d) (branch θ U x) := by
    funext x
    exact branch_reindex_fibers d θ U x
  rw [hbranch]
  exact gram_basis_reindex (Equiv.piCongrRight d) (mediator σ).matrix (branch θ U)

section EmptyFamily
variable [IsEmpty K]

theorem mediator_empty_entry (σ : ∀ k, Density (M k)) (p q : ∀ k, M k) :
    (mediator σ).matrix p q = 1 := by
  change (∏ k, (σ k).matrix (p k) (q k)) = 1
  simp

theorem branch_empty_entry (θ : X → ℝ) (U : ∀ k, X → CMatrix (M k) (M k))
    (x : X) (p q : ∀ k, M k) : branch θ U x p q = phase (θ x) := by
  simp [branch, ControlledSchur.phased, bareBranch, FiniteTensor.matrix]

theorem kernel_empty (σ : ∀ k, Density (M k)) (θ : X → ℝ)
    (U : ∀ k, X → CMatrix (M k) (M k)) (x y : X) :
    kernel σ θ U x y = phase (θ x - θ y) := by
  rw [kernel_product]
  simp

theorem empty_zero_phase_identity (σ : ∀ k, Density (M k))
    (U : ∀ k, X → CMatrix (M k) (M k)) (A : CMatrix X X) :
    partialTraceRight (ControlledSchur.controlled (branch (fun _ => 0) U) *
      (A ⊗ₖ (mediator σ).matrix) * (ControlledSchur.controlled (branch (fun _ => 0) U))ᴴ) = A := by
  ext x y
  rw [dilation_entry]
  simp [phase]
end EmptyFamily

theorem phase_pi_div_two : phase (Real.pi / 2) = Complex.I := by
  simpa [phase] using Complex.exp_pi_div_two_mul_I

theorem phase_neg_pi_div_two : phase (-(Real.pi / 2)) = -Complex.I := by
  simpa [phase, neg_div] using Complex.exp_neg_pi_div_two_mul_I

/-- A reversed/conjugated phase dictionary is a false target. In particular,
even the empty fragment family retains the relative coherent branch phase. -/
theorem phase_orientation_control :
    phase (Real.pi / 2) * star (phase 0) ≠ phase 0 * star (phase (Real.pi / 2)) := by
  rw [phase_relative, phase_relative]
  simp only [sub_zero, zero_sub, phase_pi_div_two, phase_neg_pi_div_two]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

end SixBirdsQGGR.Mediation.UniformIndexedWitnesses


/-! P3367 UNEXECUTED Source proof port of retained SchurDual BBB.
Fresh owner/namespace; imports, mathematical statements and proof bodies are
preserved. No old binary is imported, copied, rebuilt or rekeyed. Fresh kernel
checking and complete owner/dependency audits remain required.
Original P517 mathematics: complex Hilbert--Schmidt dual and genuine finite pure
preparations of correlation matrices. All vector and matrix coordinates remain
complex; the HS carrier is not restricted to Hermitian matrices. A normalized
column is extended to an orthonormal basis, then to an actual square unitary.
No target realization, Gram positivity or unitary extension is an input field.
The original uniform family is (1-r)I+r vv-adjoint, with r in [0,1]. -/
noncomputable section
open scoped BigOperators InnerProductSpace Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.UniformSchurWitnesses

universe u v
variable {X : Type u} [Fintype X] [DecidableEq X]
variable {M : Type v} [Fintype M] [DecidableEq M]

abbrev ComplexHS (X : Type u) : Type u := EuclideanSpace ℂ (X × X)

def hsMatrix (A : ComplexHS X) : CMatrix X X := fun x y => A (x,y)

def hsVector (A : CMatrix X X) : ComplexHS X := WithLp.toLp 2 (fun p => A p.1 p.2)

theorem hsMatrix_hsVector (A : CMatrix X X) : hsMatrix (hsVector A) = A := rfl

theorem complex_HS_trace_pairing (A B : CMatrix X X) :
    inner ℂ (hsVector A) (hsVector B) = Matrix.trace (Aᴴ * B) := by
  simpa [hsVector, PiLp.inner_apply, Complex.inner, Matrix.trace,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_comm] using
    (Finset.sum_comm : (∑ i : X, ∑ j : X, B i j * star (A i j)) =
      ∑ j : X, ∑ i : X, B i j * star (A i j))

def conjugateKernel (G : CMatrix X X) : CMatrix X X := fun x y => star (G x y)

theorem conjugateKernel_twice (G : CMatrix X X) :
    conjugateKernel (conjugateKernel G) = G := by
  ext x y
  simp [conjugateKernel]

def schurLinear (G : CMatrix X X) : ComplexHS X →ₗ[ℂ] ComplexHS X where
  toFun A := WithLp.toLp 2 (fun p => G p.1 p.2 * A p)
  map_add' (A B : ComplexHS X) := by
    apply PiLp.ext
    intro p
    simp only [WithLp.ofLp_toLp, PiLp.add_apply]
    ring
  map_smul' (c : ℂ) (A : ComplexHS X) := by
    apply PiLp.ext
    intro p
    simp only [WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

def schurHS (G : CMatrix X X) : ComplexHS X →L[ℂ] ComplexHS X :=
  (schurLinear G).toContinuousLinearMap

theorem hsMatrix_schurHS (G A : CMatrix X X) :
    hsMatrix (schurHS G (hsVector A)) = ControlledSchur.schur G A := rfl

theorem inner_schur (G : CMatrix X X) (A B : ComplexHS X) :
    inner ℂ (schurHS G A) B = inner ℂ A (schurHS (conjugateKernel G) B) := by
  simp [schurHS, schurLinear, conjugateKernel, PiLp.inner_apply, Complex.inner,
    mul_comm, mul_left_comm, mul_assoc]

theorem schurHS_adjoint (G : CMatrix X X) :
    (schurHS G).adjoint = schurHS (conjugateKernel G) := by
  have h : schurHS (conjugateKernel G) = (schurHS G).adjoint := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro A B
    simpa only [conjugateKernel_twice] using inner_schur (conjugateKernel G) A B
  exact h.symm

def matrixUnit (x y : X) : ComplexHS X := hsVector (Matrix.single x y 1)

theorem matrixUnit_ne_zero (x y : X) : matrixUnit x y ≠ 0 := by
  intro h
  have hxy := congrArg (fun A : ComplexHS X => A (x,y)) h
  simpa [matrixUnit, hsVector, Matrix.single_apply] using hxy

theorem schurHS_matrixUnit (G : CMatrix X X) (x y : X) :
    schurHS G (matrixUnit x y) = G x y • matrixUnit x y := by
  ext p
  rcases p with ⟨a,b⟩
  by_cases hx : x = a
  · subst a
    by_cases hy : y = b
    · subst b
      simp [schurHS, schurLinear, matrixUnit, hsVector, Matrix.single_apply]
    · simp [schurHS, schurLinear, matrixUnit, hsVector, Matrix.single_apply, hy]
  · simp [schurHS, schurLinear, matrixUnit, hsVector, Matrix.single_apply, hx]

theorem adjoint_matrixUnit (G : CMatrix X X) (x y : X) :
    (schurHS G).adjoint (matrixUnit x y) = star (G x y) • matrixUnit x y := by
  rw [schurHS_adjoint, schurHS_matrixUnit]
  rfl

theorem matrixUnit_eigenvalue_iff (G : CMatrix X X) (x y : X) (μ : ℂ) :
    (schurHS G).adjoint (matrixUnit x y) = μ • matrixUnit x y ↔ μ = star (G x y) := by
  rw [adjoint_matrixUnit]
  constructor
  · intro h
    have hxy := congrArg (fun A : ComplexHS X => A (x,y)) h
    simpa [matrixUnit, hsVector, Matrix.single_apply] using hxy.symm
  · intro h
    rw [h]

theorem adjoint_eigenmatrix_iff (G A : CMatrix X X) (μ : ℂ) :
    (schurHS G).adjoint (hsVector A) = μ • hsVector A ↔
      ∀ x y, A x y = 0 ∨ star (G x y) = μ := by
  rw [schurHS_adjoint]
  constructor
  · intro h x y
    have hc := congrArg (fun B : ComplexHS X => B (x,y)) h
    change star (G x y) * A x y = μ * A x y at hc
    have hz : (star (G x y)-μ) * A x y = 0 := by rw [sub_mul, hc, sub_self]
    rcases mul_eq_zero.mp hz with hg | ha
    · exact Or.inr (sub_eq_zero.mp hg)
    · exact Or.inl ha
  · intro h
    ext p
    rcases p with ⟨x,y⟩
    change star (G x y) * A x y = μ * A x y
    rcases h x y with ha | hg
    · rw [ha]; simp
    · rw [hg]

theorem matrixUnit_fixed_iff (G : CMatrix X X) (x y : X) :
    (schurHS G).adjoint (matrixUnit x y) = matrixUnit x y ↔ G x y = 1 := by
  constructor
  · intro h
    have hc := (matrixUnit_eigenvalue_iff G x y 1).mp (by simpa using h)
    have hs := congrArg star hc
    simpa using hs.symm
  · intro h
    rw [adjoint_matrixUnit, h, star_one, one_smul]

theorem matrixUnit_peripheral_iff (G : CMatrix X X) (x y : X) :
    (∃ μ : ℂ, ‖μ‖ = 1 ∧ (schurHS G).adjoint (matrixUnit x y) = μ • matrixUnit x y) ↔
      ‖G x y‖ = 1 := by
  constructor
  · rintro ⟨μ,hμ,h⟩
    rw [(matrixUnit_eigenvalue_iff G x y μ).mp h, norm_star] at hμ
    exact hμ
  · intro h
    exact ⟨star (G x y), by simpa using h, adjoint_matrixUnit G x y⟩

theorem controlled_channel_HS_dictionary (σ : Density M) (U : X → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (A : CMatrix X X) :
    hsMatrix (schurHS (ControlledSchur.gram σ.matrix U) (hsVector A)) =
      krausMap (ControlledSchur.channel σ U hU).operator A := by
  rw [hsMatrix_schurHS, ControlledSchur.channel_on_all_matrices]

theorem controlled_adjoint_matrixUnit (σ : Density M) (U : X → CMatrix M M) (x y : X) :
    (schurHS (ControlledSchur.gram σ.matrix U)).adjoint (matrixUnit x y) =
      star (Matrix.trace (σ.matrix * (U y)ᴴ * U x)) • matrixUnit x y :=
  adjoint_matrixUnit _ x y

/-- Unit length is data about a column, not a supplied unitary completion. -/
theorem exists_unitary_preparation (m0 : M) (ψ : M → ℂ)
    (hψ : ∑ i, ψ i * star (ψ i) = 1) :
    ∃ U : CMatrix M M, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ i, U i m0 = ψ i := by
  let v : EuclideanSpace ℂ M := WithLp.toLp 2 ψ
  have hv : Orthonormal ℂ (({m0} : Set M).restrict (fun _ : M => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = m0 := Set.mem_singleton_iff.mp i.property
    have hj : j.val = m0 := Set.mem_singleton_iff.mp j.property
    have he : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    simp only [ite_true]
    change inner ℂ v v = 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, ψ i * star (ψ i)) = 1
    exact hψ
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℂ) (E := EuclideanSpace ℂ M) (ι := M) (by simp) hv
  let a := EuclideanSpace.basisFun M ℂ
  let U : CMatrix M M := a.toBasis.toMatrix b
  refine ⟨U, a.toMatrix_orthonormalBasis_conjTranspose_mul_self b,
    a.toMatrix_orthonormalBasis_self_mul_conjTranspose b, ?_⟩
  intro i
  change (a.toBasis.repr (b m0)) i = ψ i
  rw [hb m0 (by simp)]
  rfl

theorem unit_norm_forces_nonempty (ψ : M → ℂ) (hψ : ∑ i, ψ i * star (ψ i) = 1) :
    Nonempty M := by
  by_contra h
  letI : IsEmpty M := ⟨fun m => h ⟨m⟩⟩
  have hz : (0 : ℂ) = 1 := by simpa using hψ
  exact zero_ne_one hz

def preparedRows (m0 : M) (U : X → CMatrix M M) : CMatrix X M := fun x a => U x a m0

theorem pure_basis_gram (m0 : M) (U : X → CMatrix M M) :
    ControlledSchur.gram (Density.basis m0).matrix U = preparedRows m0 U * (preparedRows m0 U)ᴴ := by
  ext x y
  simp [ControlledSchur.gram, Density.basis_matrix, Matrix.mul_assoc,
    Matrix.trace_single_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    preparedRows, mul_comm]

theorem pure_mediator_dimension_bound (m0 : M) (U : X → CMatrix M M) :
    (ControlledSchur.gram (Density.basis m0).matrix U).rank ≤ Fintype.card M := by
  rw [pure_basis_gram]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

/-- Actual branch vectors from an arbitrary normalized pure input. This
prevents the minimum-dimension statement from silently assuming a basis input. -/
def purePreparedRows (v : M → ℂ) (U : X → CMatrix M M) : CMatrix X M :=
  fun x a => (U x *ᵥ v) a

theorem pure_state_gram (v : M → ℂ) (hv : ∑ a, v a * star (v a) = 1)
    (U : X → CMatrix M M) :
    ControlledSchur.gram (Density.pure v hv).matrix U = purePreparedRows v U * (purePreparedRows v U)ᴴ := by
  ext x y
  rw [← ControlledSchur.trace_dressed_eq_gram]
  change Matrix.trace (U x * Matrix.vecMulVec v (star v) * (U y)ᴴ) = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, ← Matrix.star_mulVec]
  rfl

theorem pure_state_branch_unit (v : M → ℂ) (hv : ∑ a, v a * star (v a) = 1)
    (U : X → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (x : X) :
    ∑ a, purePreparedRows v U x a * star (purePreparedRows v U x a) = 1 := by
  have h := ControlledSchur.gram_diagonal (Density.pure v hv) U hU x
  rw [pure_state_gram] at h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h

theorem pure_state_dimension_bound (v : M → ℂ) (hv : ∑ a, v a * star (v a) = 1)
    (U : X → CMatrix M M) :
    (ControlledSchur.gram (Density.pure v hv).matrix U).rank ≤ Fintype.card M := by
  rw [pure_state_gram]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

def factorRows (G : CMatrix X X) (hG : G.PosSemidef) :
    CMatrix X (PositiveGramFactor.Support G hG) := (PositiveGramFactor.factor G hG)ᴴ

theorem factorRows_gram (G : CMatrix X X) (hG : G.PosSemidef) :
    factorRows G hG * (factorRows G hG)ᴴ = G := by
  simpa only [factorRows, Matrix.conjTranspose_conjTranspose] using PositiveGramFactor.factor_gram G hG

theorem factorRows_unit (G : CMatrix X X) (hG : G.PosSemidef) (hd : ∀ x, G x x = 1) (x : X) :
    ∑ a, factorRows G hG x a * star (factorRows G hG x a) = 1 := by
  have h := congrArg (fun B : CMatrix X X => B x x) (factorRows_gram G hG)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h.trans (hd x)

theorem positive_support_nonempty [Nonempty X] (G : CMatrix X X) (hG : G.PosSemidef)
    (hd : ∀ x, G x x = 1) : Nonempty (PositiveGramFactor.Support G hG) :=
  unit_norm_forces_nonempty _ (factorRows_unit G hG hd (Classical.choice inferInstance))

theorem correlation_rank_pos [Nonempty X] (G : CMatrix X X) (hG : G.PosSemidef)
    (hd : ∀ x, G x x = 1) : 0 < G.rank := by
  letI := positive_support_nonempty G hG hd
  have h : 0 < Fintype.card (PositiveGramFactor.Support G hG) := Fintype.card_pos
  rw [PositiveGramFactor.support_card_eq_rank] at h
  exact h

/-- Actual pure preparation on exactly rank(G) coordinates, with both unitary
identities derived from orthonormal extension. No minimal-rank premise. -/
theorem pure_unitary_realization [Nonempty X] (G : CMatrix X X) (hG : G.PosSemidef)
    (hd : ∀ x, G x x = 1) :
    ∃ m0 : PositiveGramFactor.Support G hG,
      ∃ U : X → CMatrix (PositiveGramFactor.Support G hG) (PositiveGramFactor.Support G hG),
        (∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1) ∧
        ControlledSchur.gram (Density.basis m0).matrix U = G ∧
        Fintype.card (PositiveGramFactor.Support G hG) = G.rank := by
  letI := positive_support_nonempty G hG hd
  let m0 : PositiveGramFactor.Support G hG := Classical.choice inferInstance
  have hp (x : X) := exists_unitary_preparation m0 (factorRows G hG x) (factorRows_unit G hG hd x)
  choose U hU using hp
  refine ⟨m0,U,fun x => ⟨(hU x).1,(hU x).2.1⟩,?_,PositiveGramFactor.support_card_eq_rank G hG⟩
  rw [pure_basis_gram]
  have hr : preparedRows m0 U = factorRows G hG := by
    ext x a
    exact (hU x).2.2 a
  rw [hr, factorRows_gram]

/-- The constructed pure realization returns to the original all-matrix
controlled dilation and the actual complete Kraus channel. -/
theorem pure_realization_native_channel [Nonempty X] (G : CMatrix X X) (hG : G.PosSemidef)
    (hd : ∀ x, G x x = 1) :
    ∃ m0 : PositiveGramFactor.Support G hG,
      ∃ U : X → CMatrix (PositiveGramFactor.Support G hG) (PositiveGramFactor.Support G hG),
        ∃ hU : ∀ x, IsEncoding (U x),
          ControlledSchur.gram (Density.basis m0).matrix U = G ∧
          Fintype.card (PositiveGramFactor.Support G hG) = G.rank ∧
          ∀ A : CMatrix X X,
            krausMap (ControlledSchur.channel (Density.basis m0) U hU).operator A = ControlledSchur.schur G A ∧
            partialTraceRight (ControlledSchur.controlled U *
              (A ⊗ₖ (Density.basis m0).matrix) * (ControlledSchur.controlled U)ᴴ) = ControlledSchur.schur G A := by
  obtain ⟨m0,U,hunit,hGram,hcard⟩ := pure_unitary_realization G hG hd
  let hU : ∀ x, IsEncoding (U x) := fun x => (hunit x).1
  refine ⟨m0,U,hU,hGram,hcard,?_⟩
  intro A
  constructor
  · rw [ControlledSchur.channel_on_all_matrices, hGram]
  · rw [ControlledSchur.partial_trace_schur, hGram]

end SixBirdsQGGR.Mediation.UniformSchurWitnesses

namespace SixBirdsQGGR.Mediation.UniformSchurWitnesses
open scoped BigOperators InnerProductSpace Matrix Kronecker ComplexOrder Classical
universe u v
variable {X : Type u} [Fintype X] [DecidableEq X]
variable {M : Type v} [Fintype M] [DecidableEq M]

def uniformGram (r : ℝ) (z : X → ℂ) : CMatrix X X :=
  (1-r) • (1 : CMatrix X X) + r • Matrix.vecMulVec z (star z)

theorem uniformGram_positive (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (z : X → ℂ) :
    (uniformGram r z).PosSemidef :=
  ((Matrix.PosSemidef.one : (1 : CMatrix X X).PosSemidef).smul (sub_nonneg.mpr h1)).add
    ((Matrix.posSemidef_vecMulVec_self_star z).smul h0)

theorem uniformGram_diagonal (r : ℝ) (z : X → ℂ) (hz : ∀ x, z x * star (z x) = 1) (x : X) :
    uniformGram r z x x = 1 := by
  simp only [uniformGram, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, if_pos rfl, ite_true, Matrix.vecMulVec_apply, Pi.star_apply, hz x,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem uniformGram_zero (z : X → ℂ) : uniformGram 0 z = 1 := by simp [uniformGram]

theorem uniformGram_one (z : X → ℂ) :
    uniformGram 1 z = Matrix.vecMulVec z (star z) := by simp [uniformGram]

theorem uniformGram_posDef (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (z : X → ℂ) :
    (uniformGram r z).PosDef :=
  ((Matrix.PosDef.one : (1 : CMatrix X X).PosDef).smul (sub_pos.mpr h1)).add_posSemidef
    ((Matrix.posSemidef_vecMulVec_self_star z).smul h0)

theorem uniformGram_rank (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (z : X → ℂ) :
    (uniformGram r z).rank = Fintype.card X :=
  Matrix.rank_of_isUnit _ (uniformGram_posDef r h0 h1 z).isUnit

theorem uniformGram_one_rank [Nonempty X] (z : X → ℂ) (hz : ∀ x, z x * star (z x) = 1) :
    (uniformGram 1 z).rank = 1 := by
  have hlo := correlation_rank_pos (uniformGram 1 z) (uniformGram_positive 1 zero_le_one le_rfl z)
    (uniformGram_diagonal 1 z hz)
  have hup : (uniformGram 1 z).rank ≤ 1 := by
    rw [uniformGram_one]
    exact Matrix.rank_vecMulVec_le _ _
  omega

theorem uniformGram_unphased_entry (r : ℝ) (x y : X) :
    uniformGram r (fun _ => 1) x y = if x = y then 1 else (r : ℂ) := by
  by_cases h : x = y
  · subst y
    rw [uniformGram_diagonal r _ (by intro i; simp)]
    simp
  · simp only [uniformGram, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, if_neg h, Matrix.vecMulVec_apply, Pi.star_apply,
      star_one, mul_one, Complex.real_smul, mul_zero, zero_add]

theorem uniformGram_phase_dictionary (r : ℝ) (z : X → ℂ)
    (hz : ∀ x, z x * star (z x) = 1) (x y : X) :
    uniformGram r z x y = z x * star (z y) * uniformGram r (fun _ => 1) x y := by
  by_cases h : x = y
  · subst y
    rw [uniformGram_diagonal r z hz, uniformGram_diagonal r _ (by intro i; simp), hz x]
    simp
  · simp only [uniformGram, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, if_neg h, Matrix.vecMulVec_apply, Pi.star_apply,
      star_one, mul_one, Complex.real_smul, mul_zero, zero_add]
    ring

theorem uniform_pure_mediator_minimum (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (z : X → ℂ)
    (m0 : M) (U : X → CMatrix M M)
    (hGram : ControlledSchur.gram (Density.basis m0).matrix U = uniformGram r z) :
    Fintype.card X ≤ Fintype.card M := by
  have h := pure_mediator_dimension_bound m0 U
  rw [hGram, uniformGram_rank r h0 h1 z] at h
  exact h

theorem uniform_one_pure_mediator_minimum [Nonempty X] (z : X → ℂ)
    (hz : ∀ x, z x * star (z x) = 1) (m0 : M) (U : X → CMatrix M M)
    (hGram : ControlledSchur.gram (Density.basis m0).matrix U = uniformGram 1 z) :
    1 ≤ Fintype.card M := by
  have h := pure_mediator_dimension_bound m0 U
  rw [hGram, uniformGram_one_rank z hz] at h
  exact h

theorem uniform_arbitrary_pure_state_minimum [Nonempty X] (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (z : X → ℂ) (hz : ∀ x, z x * star (z x) = 1)
    (v : M → ℂ) (hv : ∑ a, v a * star (v a) = 1) (U : X → CMatrix M M)
    (hGram : ControlledSchur.gram (Density.pure v hv).matrix U = uniformGram r z) :
    (if r < 1 then Fintype.card X else 1) ≤ Fintype.card M := by
  have h := pure_state_dimension_bound v hv U
  rw [hGram] at h
  by_cases hr : r < 1
  · rw [if_pos hr]
    simpa only [uniformGram_rank r h0 hr z] using h
  · have he : r = 1 := le_antisymm h1 (le_of_not_gt hr)
    subst r
    rw [if_neg (lt_irrefl 1)]
    simpa only [uniformGram_one_rank z hz] using h

/-- The exact four-path family in the proposal, not an assumed list of
preparations. The arbitrary real phase includes both 0 and pi endpoints. -/
def fourPhase (φ : ℝ) : Fin 4 → ℂ := ![1,1,1,UniformIndexedWitnesses.phase φ]

theorem fourPhase_unit (φ : ℝ) (x : Fin 4) : fourPhase φ x * star (fourPhase φ x) = 1 := by
  fin_cases x
  · simp [fourPhase]
  · simp [fourPhase]
  · simp [fourPhase]
  · change UniformIndexedWitnesses.phase φ * star (UniformIndexedWitnesses.phase φ) = 1
    calc
      _ = star (UniformIndexedWitnesses.phase φ) * UniformIndexedWitnesses.phase φ := mul_comm _ _
      _ = 1 := UniformIndexedWitnesses.phase_unit φ

theorem fourPhase_zero : fourPhase 0 = fun _ => 1 := by
  ext x
  fin_cases x <;> simp [fourPhase, UniformIndexedWitnesses.phase_zero]

theorem fourPhase_pi : fourPhase Real.pi = ![1,1,1,-1] := by
  ext x
  fin_cases x <;> simp [fourPhase, UniformIndexedWitnesses.phase, Complex.exp_pi_mul_I]

theorem uniform_four_rank_below_one (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (φ : ℝ) :
    (uniformGram r (fourPhase φ)).rank = 4 := by
  simpa using uniformGram_rank r h0 h1 (fourPhase φ)

theorem uniform_four_rank_at_one (φ : ℝ) : (uniformGram 1 (fourPhase φ)).rank = 1 :=
  uniformGram_one_rank _ (fourPhase_unit φ)

theorem uniform_four_rank_at_zero (φ : ℝ) : (uniformGram 0 (fourPhase φ)).rank = 4 :=
  uniform_four_rank_below_one 0 le_rfl zero_lt_one φ

theorem uniform_four_forbids_qubit_pure_fragment (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (φ : ℝ)
    (m0 : Fin 2) (U : Fin 4 → CMatrix (Fin 2) (Fin 2)) :
    ControlledSchur.gram (Density.basis m0).matrix U ≠ uniformGram r (fourPhase φ) := by
  intro h
  have hn := uniform_pure_mediator_minimum r h0 h1 (fourPhase φ) m0 U h
  norm_num at hn

/-- Every four-path uniform correlation matrix has a pure mediator on the
minimum possible dimension: four for r<1 (including r=0), one for r=1. -/
theorem uniform_four_minimal_realization (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (z : Fin 4 → ℂ) (hz : ∀ x, z x * star (z x) = 1) :
    let G := uniformGram r z
    let hG := uniformGram_positive r h0 h1 z
    ∃ m0 : PositiveGramFactor.Support G hG,
      ∃ U : Fin 4 → CMatrix (PositiveGramFactor.Support G hG) (PositiveGramFactor.Support G hG),
        (∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1) ∧
        ControlledSchur.gram (Density.basis m0).matrix U = G ∧
        Fintype.card (PositiveGramFactor.Support G hG) = if r < 1 then 4 else 1 := by
  obtain ⟨m0,U,hU,hGram,hcard⟩ := pure_unitary_realization (uniformGram r z)
    (uniformGram_positive r h0 h1 z) (uniformGram_diagonal r z hz)
  refine ⟨m0,U,hU,hGram,hcard.trans ?_⟩
  by_cases h : r < 1
  · rw [if_pos h]
    simpa using uniformGram_rank r h0 h z
  · have he : r = 1 := le_antisymm h1 (le_of_not_gt h)
    subst r
    rw [if_neg (lt_irrefl 1)]
    exact uniformGram_one_rank z hz

theorem uniform_four_phase_realization (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (φ : ℝ) :
    let G := uniformGram r (fourPhase φ)
    let hG := uniformGram_positive r h0 h1 (fourPhase φ)
    ∃ m0 : PositiveGramFactor.Support G hG,
      ∃ U : Fin 4 → CMatrix (PositiveGramFactor.Support G hG) (PositiveGramFactor.Support G hG),
        (∀ x, (U x)ᴴ * U x = 1 ∧ U x * (U x)ᴴ = 1) ∧
        ControlledSchur.gram (Density.basis m0).matrix U = G ∧
        Fintype.card (PositiveGramFactor.Support G hG) = if r < 1 then 4 else 1 :=
  uniform_four_minimal_realization r h0 h1 _ (fourPhase_unit φ)

section FragmentFamilies
variable {K : Type*} [Fintype K] [DecidableEq K]
variable {N : K → Type*} [∀ k, Fintype (N k)] [∀ k, DecidableEq (N k)]

theorem uniform_product_parameter (r : K → ℝ) (h0 : ∀ k, 0 ≤ r k) (h1 : ∀ k, r k ≤ 1) :
    0 ≤ (∏ k, r k) ∧ (∏ k, r k) ≤ 1 :=
  ⟨Finset.prod_nonneg (fun k _ => h0 k), Finset.prod_le_one (fun k _ => h0 k) (fun k _ => h1 k)⟩

/-- Same native indexed mediator and actual trace; local Gram equalities feed
an established tensor/product law, rather than assuming the total kernel. -/
theorem uniform_family_kernel (r : K → ℝ) (θ : X → ℝ) (σ : ∀ k, Density (N k))
    (U : ∀ k, X → CMatrix (N k) (N k))
    (hlocal : ∀ k, ControlledSchur.gram (σ k).matrix (U k) = uniformGram (r k) (fun _ => 1)) :
    UniformIndexedWitnesses.kernel σ θ U = uniformGram (∏ k, r k) (fun x => UniformIndexedWitnesses.phase (θ x)) := by
  ext x y
  rw [UniformIndexedWitnesses.kernel_product]
  simp only [UniformIndexedWitnesses.fragmentGram, hlocal]
  rw [uniformGram_phase_dictionary _ _ (fun x => by simpa [mul_comm] using UniformIndexedWitnesses.phase_unit (θ x))]
  simp only [uniformGram_unphased_entry]
  rw [UniformIndexedWitnesses.phase_relative]
  by_cases h : x = y
  · simp [h]
  · simp only [if_neg h, Complex.ofReal_prod]

/-- Arbitrarily many heterogeneous minimal pure fragments, including an empty
family. All local unitaries/reference states are actually constructed. -/
theorem pure_uniform_fragment_family (r : K → ℝ) (h0 : ∀ k, 0 ≤ r k) (h1 : ∀ k, r k ≤ 1)
    (θ : Fin 4 → ℝ) :
    let G := fun k => uniformGram (r k) (fun _ : Fin 4 => (1 : ℂ))
    let hG := fun k => uniformGram_positive (r k) (h0 k) (h1 k) (fun _ : Fin 4 => (1 : ℂ))
    let N := fun k => PositiveGramFactor.Support (G k) (hG k)
    ∃ m0 : ∀ k, N k, ∃ U : ∀ k, Fin 4 → CMatrix (N k) (N k),
      (∀ k x, (U k x)ᴴ * U k x = 1 ∧ U k x * (U k x)ᴴ = 1) ∧
      (∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) = G k) ∧
      (∀ k, Fintype.card (N k) = if r k < 1 then 4 else 1) ∧
      UniformIndexedWitnesses.kernel (fun k => Density.basis (m0 k)) θ U =
        uniformGram (∏ k, r k) (fun x => UniformIndexedWitnesses.phase (θ x)) := by
  have H (k : K) := uniform_four_minimal_realization (r k) (h0 k) (h1 k)
    (fun _ : Fin 4 => (1 : ℂ)) (by intro x; simp)
  choose m0 U h using H
  refine ⟨m0,U,fun k => (h k).1,fun k => (h k).2.1,fun k => (h k).2.2,?_⟩
  exact uniform_family_kernel r θ (fun k => Density.basis (m0 k)) U (fun k => (h k).2.1)

end FragmentFamilies

/-- A genuinely nonreal coefficient separates HS dual from the Schrödinger
multiplier. It is not a real/Hermitian-only convention check. -/
def nonrealKernel : CMatrix (Fin 2) (Fin 2) := !![1,Complex.I; -Complex.I,1]

theorem nonreal_dual_control :
    (schurHS nonrealKernel).adjoint (matrixUnit 0 1) = -Complex.I • matrixUnit 0 1 := by
  rw [adjoint_matrixUnit]
  simp [nonrealKernel]

theorem nonrealKernel_diagonal (x : Fin 2) : nonrealKernel x x = 1 := by
  fin_cases x <;> simp [nonrealKernel]

theorem nonrealKernel_outer : nonrealKernel = Matrix.vecMulVec ![1,-Complex.I] (star ![1,-Complex.I]) := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [nonrealKernel, Matrix.vecMulVec_apply]

theorem nonrealKernel_positive : nonrealKernel.PosSemidef := by
  rw [nonrealKernel_outer]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem unconjugated_dual_rejected :
    (schurHS nonrealKernel).adjoint (matrixUnit 0 1) ≠ Complex.I • matrixUnit 0 1 := by
  intro h
  have he := (matrixUnit_eigenvalue_iff nonrealKernel 0 1 Complex.I).mp h
  norm_num [nonrealKernel, Complex.ext_iff] at he

end SixBirdsQGGR.Mediation.UniformSchurWitnesses


/-!
P3349 mathematical SOURCE candidate. No compiler or axiom-audit claim.
The constructor below constructs primitive reference points and two-sided
unitaries using UniformSchurWitnesses.pure_uniform_fragment_family. All output, record,
PPT, SEP and spin statements are conclusions about those very witnesses.
The alphabet is the four pointer paths, with fixed binary record task 00/11.
There is one global controlled phase pi, not one phase per fragment.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.UniformFragmentClassification
open P751PureTensorBlocks P734LogarithmicBlocks
open Records.XIVFragmentApplication Records.FragmentPOVMEligibility

abbrev Basis := Fin 2 × Fin 2
def flat : Basis ≃ Fin 4 := finProdFinEquiv
def phaseTable : Fin 4 → ℝ := ![0,0,0,Real.pi]
def leftPath : Basis := (0,0)
def rightPath : Basis := (1,1)

/-- Owned endpoint equation: exposing the definition by `change` does not
request a lazy equation declaration in the imported UniformPhase namespace. -/
theorem original_phase_pi_value : UniformPhase.phase Real.pi = -1 := by
  change Complex.exp ((Real.pi : ℂ) * Complex.I) = -1
  exact Complex.exp_pi_mul_I

theorem phaseTable_dictionary :
    (fun x => UniformIndexedWitnesses.phase (phaseTable x)) =
      UniformPhase.phaseVector (UniformPhase.phase Real.pi) := by
  funext x
  fin_cases x
  · change UniformIndexedWitnesses.phase 0 = 1
    exact UniformIndexedWitnesses.phase_zero
  · change UniformIndexedWitnesses.phase 0 = 1
    exact UniformIndexedWitnesses.phase_zero
  · change UniformIndexedWitnesses.phase 0 = 1
    exact UniformIndexedWitnesses.phase_zero
  · rfl

theorem unphased_uniform_dictionary (r : ℝ) :
    UniformSchurWitnesses.uniformGram r (fun x => UniformIndexedWitnesses.phase (phaseTable x)) =
      UniformPhase.gram r (UniformPhase.phase Real.pi) := by
  rw [phaseTable_dictionary]
  rfl

theorem uniformGram_pullback (r : ℝ) :
    (UniformPhase.gram r (UniformPhase.phase Real.pi)).submatrix flat flat =
      CHSH.uniformGram r := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [flat, finProdFinEquiv, UniformPhase.gram, UniformPhase.phaseVector,
      original_phase_pi_value, CHSH.uniformGram, CHSH.czPhase,
      Matrix.one_apply, Matrix.vecMulVec_apply]

universe v
variable {n : ℕ} {F : Fin n → Type v}
variable [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

/-- Owned coordinate equation for the original imported selected ket. The
proof is definitional and creates no imported `fragmentKet.eq_1` helper. -/
theorem fragmentKet_coordinate (a : ∀ k, Basis → F k → ℂ)
    (x y : Basis) (S : Finset (Fin n)) (world : Bool) (p : (k : S) → F k.val) :
    fragmentKet a x y S world p =
      ∏ k : S, a k.val (pathLabel x y world) (p k) := rfl

/-- Actual columns of the source unitaries, with the declared pointer labels. -/
def conditionalKet (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) : ∀ k, Basis → F k → ℂ :=
  fun k x a => U k (flat x) a (m0 k)

def nativeGram (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) : CMatrix Basis Basis :=
  UniformIndexedWitnesses.kernel (fun k => Density.basis (m0 k))
    (fun x => phaseTable (flat x)) (fun k x => U k (flat x))

/-- Literal encode/tensor/discard matrix on the original two-qubit carrier. -/
def nativeOutput (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) : CMatrix Basis Basis :=
  let σ := UniformIndexedWitnesses.mediator (fun k => Density.basis (m0 k))
  let V := UniformIndexedWitnesses.branch (fun x => phaseTable (flat x))
    (fun k x => U k (flat x))
  partialTraceRight (ControlledSchur.controlled V *
    (CHSH.plusState ⊗ₖ σ.matrix) * (ControlledSchur.controlled V)ᴴ)

def flatOutput (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) : CMatrix (Fin 4) (Fin 4) :=
  (nativeOutput m0 U).submatrix flat.symm flat.symm

/-- Actual normalized spin Born traces; no formula for their maximum is built in. -/
def actualBornValues (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) : Set ℝ :=
  {s | ∃ a a' b b' : CHSH.Bloch,
    CHSH.UnitBloch a ∧ CHSH.UnitBloch a' ∧ CHSH.UnitBloch b ∧ CHSH.UnitBloch b' ∧
      s = |(Matrix.trace (nativeOutput m0 U * CHSH.chshOperator a a' b b')).re|}

/-- These columns are the actual post-control pure fragment densities. -/
theorem conditional_density (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) (k : Fin n) (x : Basis) :
    U k (flat x) * (Density.basis (m0 k)).matrix * (U k (flat x))ᴴ =
      Matrix.vecMulVec (conditionalKet m0 U k x) (star (conditionalKet m0 U k x)) := by
  rw [Density.basis_matrix]
  ext a b
  change (∑ j, (U k (flat x) * Matrix.single (m0 k) (m0 k) (1 : ℂ)) a j *
    star (U k (flat x) b j)) =
      U k (flat x) a (m0 k) * star (U k (flat x) b (m0 k))
  calc
    (∑ j, (U k (flat x) * Matrix.single (m0 k) (m0 k) (1 : ℂ)) a j *
      star (U k (flat x) b j)) =
        (U k (flat x) * Matrix.single (m0 k) (m0 k) (1 : ℂ)) a (m0 k) *
          star (U k (flat x) b (m0 k)) := by
      apply Finset.sum_eq_single (m0 k)
      · intro j _ hj
        have hz : (U k (flat x) * Matrix.single (m0 k) (m0 k) (1 : ℂ)) a j = 0 :=
          Matrix.mul_single_apply_of_ne (c := (1 : ℂ))
            (i := m0 k) (j := m0 k) (a := a) (b := j) (hbj := hj) (M := U k (flat x))
        rw [hz, zero_mul]
      · intro h
        exact (h (Finset.mem_univ (m0 k))).elim
    _ = _ := by rw [Matrix.mul_single_apply_same, mul_one]

/-- Each selected product ket is the conditional density produced by the
SAME source factors on precisely that subset's native product carrier. -/
theorem selected_conditional_density (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) (S : Finset (Fin n)) (world : Bool) :
    let V := FiniteTensor.matrix (fun k : S => U k.val (flat (pathLabel leftPath rightPath world)))
    let σ := FiniteTensor.matrix (fun k : S => (Density.basis (m0 k.val)).matrix)
    let a := fragmentKet (conditionalKet m0 U) leftPath rightPath S world
    V * σ * Vᴴ = Matrix.vecMulVec a (star a) := by
  dsimp only
  rw [← FiniteTensor.matrix_conjTranspose, ← FiniteTensor.matrix_mul,
    ← FiniteTensor.matrix_mul]
  have hd :
      (fun k : S => U k.val (flat (pathLabel leftPath rightPath world)) *
        (Density.basis (m0 k.val)).matrix *
        (U k.val (flat (pathLabel leftPath rightPath world)))ᴴ) =
      (fun k : S => Matrix.vecMulVec
        (conditionalKet m0 U k.val (pathLabel leftPath rightPath world))
        (star (conditionalKet m0 U k.val (pathLabel leftPath rightPath world)))) := by
    funext k
    exact conditional_density m0 U k.val (pathLabel leftPath rightPath world)
  rw [hd]
  ext p q
  change (∏ k : S,
      conditionalKet m0 U k.val (pathLabel leftPath rightPath world) (p k) *
        star (conditionalKet m0 U k.val (pathLabel leftPath rightPath world) (q k))) =
    fragmentKet (conditionalKet m0 U) leftPath rightPath S world p *
      star (fragmentKet (conditionalKet m0 U) leftPath rightPath S world q)
  have hp := fragmentKet_coordinate (conditionalKet m0 U) leftPath rightPath S world p
  have hq := fragmentKet_coordinate (conditionalKet m0 U) leftPath rightPath S world q
  rw [hp, hq, star_prod, Finset.prod_mul_distrib]

/-- Pairing is conjugate-linear FIRST, hence this is G(y,x), not G(x,y). -/
theorem column_pairing (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) (k : Fin n) (x y : Basis) :
    pairing (conditionalKet m0 U k x) (conditionalKet m0 U k y) =
      ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) (flat y) (flat x) := by
  rw [UniformSchurWitnesses.pure_basis_gram]
  simp [pairing, conditionalKet, UniformSchurWitnesses.preparedRows, Matrix.mul_apply,
    Matrix.conjTranspose_apply, mul_comm]

theorem conditional_normalized (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) (k : Fin n) (x : Basis) :
    normalized (conditionalKet m0 U k x) := by
  have h := ControlledSchur.gram_diagonal (Density.basis (m0 k)) (U k) (hU k) (flat x)
  rw [UniformSchurWitnesses.pure_basis_gram] at h
  simpa only [normalized, conditionalKet, UniformSchurWitnesses.preparedRows,
    Matrix.mul_apply, Matrix.conjTranspose_apply] using h

theorem binary_overlap (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) {r : ℝ} (hr0 : 0 ≤ r)
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) (k : Fin n) :
    ‖pairing (conditionalKet m0 U k leftPath) (conditionalKet m0 U k rightPath)‖ = r := by
  have hne : flat rightPath ≠ flat leftPath := by decide
  rw [column_pairing, hlocal k, UniformSchurWitnesses.uniformGram_unphased_entry, if_neg hne]
  exact Complex.norm_of_nonneg hr0

theorem flat_kernel (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) {r : ℝ}
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) :
    UniformIndexedWitnesses.kernel (fun k => Density.basis (m0 k)) phaseTable U =
      UniformPhase.gram (r ^ n) (UniformPhase.phase Real.pi) := by
  rw [UniformSchurWitnesses.uniform_family_kernel (fun _ : Fin n => r) phaseTable
    (fun k => Density.basis (m0 k)) U hlocal]
  simpa using unphased_uniform_dictionary (r ^ n)

theorem native_kernel (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) {r : ℝ}
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) :
    nativeGram m0 U = CHSH.uniformGram (r ^ n) := by
  rw [← uniformGram_pullback]
  ext x y
  have h := congrArg (fun A : CMatrix (Fin 4) (Fin 4) => A (flat x) (flat y))
    (flat_kernel m0 U hlocal)
  exact h

theorem native_kernel_flat (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) :
    (nativeGram m0 U).submatrix flat.symm flat.symm =
      UniformIndexedWitnesses.kernel (fun k => Density.basis (m0 k)) phaseTable U := by
  ext i j
  change UniformIndexedWitnesses.kernel (fun k => Density.basis (m0 k)) phaseTable U
    (flat (flat.symm i)) (flat (flat.symm j)) = _
  simp only [Equiv.apply_symm_apply]

theorem actual_output (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) {r : ℝ}
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) :
    nativeOutput m0 U = CHSH.rho (r ^ n) :=
  CHSH.actual_controlled_output (r ^ n)
    (UniformIndexedWitnesses.mediator (fun k => Density.basis (m0 k)))
    (UniformIndexedWitnesses.branch (fun x => phaseTable (flat x)) (fun k x => U k (flat x)))
    (UniformIndexedWitnesses.branch_isometry _ _ (fun k x => hU k (flat x)))
    (native_kernel m0 U hlocal)

theorem actual_flat_output (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) {r : ℝ}
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) :
    flatOutput m0 U = UniformPhase.state (r ^ n) (UniformPhase.phase Real.pi) := by
  have hk := flat_kernel m0 U hlocal
  ext i j
  change nativeOutput m0 U (flat.symm i) (flat.symm j) = _
  rw [nativeOutput, ControlledSchur.partial_trace_schur]
  change nativeGram m0 U (flat.symm i) (flat.symm j) *
    CHSH.plusState (flat.symm i) (flat.symm j) = _
  have he := congrArg (fun A : CMatrix (Fin 4) (Fin 4) => A i j)
    ((native_kernel_flat m0 U).trans hk)
  change nativeGram m0 U (flat.symm i) (flat.symm j) = _ at he
  rw [he]
  norm_num [CHSH.plusState, CHSH.plusKet, UniformPhase.state,
    Matrix.vecMulVec_apply, Matrix.smul_apply, Complex.real_smul] <;> ring

theorem actual_negativity (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) :
    negativity (TwoQubit.partialTranspose (flatOutput m0 U)) =
      max 0 ((3 * r ^ n - 1) / 4) := by
  rw [actual_flat_output m0 U hlocal]
  exact UniformPhase.phase_pi_negativity _ (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)

theorem actual_ppt (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) :
    (TwoQubit.partialTranspose (flatOutput m0 U)).PosSemidef ↔ r ^ n ≤ 1 / 3 := by
  rw [actual_flat_output m0 U hlocal]
  exact UniformPhase.phase_pi_threshold _ (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)

/-- The same native Gram, rather than an output-separability field, supplies
the genuine operation-level SEP classification. No LOCC conclusion follows. -/
theorem actual_separableOperation (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) :
    P598.SeparableOperation (nativeGram m0 U) ↔ r ^ n ≤ 1 / 3 := by
  have hp := UniformIndexedWitnesses.kernel_positive (fun k => Density.basis (m0 k))
    (fun x => phaseTable (flat x)) (fun k x => U k (flat x))
  have hd := UniformIndexedWitnesses.kernel_diagonal (fun k => Density.basis (m0 k))
    (fun x => phaseTable (flat x)) (fun k x => U k (flat x))
    (fun k x => hU k (flat x))
  change P598.SeparableOperation
    (UniformIndexedWitnesses.kernel (fun k => Density.basis (m0 k))
      (fun x => phaseTable (flat x)) (fun k x => U k (flat x))) ↔ r ^ n ≤ 1 / 3
  rw [P598.separableOperation_iff_ppt _ hp hd]
  change (P523.ptRight (nativeGram m0 U)).PosSemidef ↔ r ^ n ≤ 1 / 3
  have hscale : UniformPhase.pt (r ^ n) (UniformPhase.phase Real.pi) =
      (1 / 4 : ℝ) • (P523.ptRight (nativeGram m0 U)).submatrix flat.symm flat.symm := by
    have hpt :
        TwoQubit.partialTranspose ((nativeGram m0 U).submatrix flat.symm flat.symm) =
          (P523.ptRight (nativeGram m0 U)).submatrix flat.symm flat.symm :=
      P523.ptRight_flat (nativeGram m0 U)
    rw [← hpt, native_kernel_flat, flat_kernel m0 U hlocal]
    rfl
  have hback : (P523.ptRight (nativeGram m0 U)).submatrix flat.symm flat.symm =
      (4 : ℝ) • UniformPhase.pt (r ^ n) (UniformPhase.phase Real.pi) := by
    rw [hscale, smul_smul]
    norm_num
  have hiff : (P523.ptRight (nativeGram m0 U)).PosSemidef ↔
      (UniformPhase.pt (r ^ n) (UniformPhase.phase Real.pi)).PosSemidef := by
    constructor
    · intro h
      rw [hscale]
      exact (h.submatrix flat.symm).smul (by norm_num : (0 : ℝ) ≤ 1 / 4)
    · intro h
      apply (Matrix.posSemidef_submatrix_equiv flat.symm).mp
      rw [hback]
      exact h.smul (by norm_num : (0 : ℝ) ≤ 4)
  exact hiff.trans (UniformPhase.phase_pi_threshold _
    (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1))

theorem actual_spin_maximum (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) :
    IsGreatest (actualBornValues m0 U) (2 * Real.sqrt 2 * r ^ n) :=
  CHSH.maximum_actual_controlled_output _ (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)
    (UniformIndexedWitnesses.mediator (fun k => Density.basis (m0 k)))
    (UniformIndexedWitnesses.branch (fun x => phaseTable (flat x)) (fun k x => U k (flat x)))
    (UniformIndexedWitnesses.branch_isometry _ _ (fun k x => hU k (flat x)))
    (native_kernel m0 U hlocal)

theorem actual_measuredRedundancy (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) :
    measuredRedundancy (conditionalKet m0 U) leftPath rightPath δ =
      n / blockThreshold r δ :=
  measuredRedundancy_eq_div (conditionalKet m0 U)
    (conditional_normalized m0 U hU) leftPath rightPath
    (binary_overlap m0 U hr0.le hlocal) hr0 hr1 hδ0 hδhalf

/-- On every actual selected carrier, an explicitly named lawful effect attains
the displayed error, and every lawful effect has error at least this value. -/
theorem actual_selected_optimality (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) {r : ℝ} (hr0 : 0 ≤ r)
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) (S : Finset (Fin n)) :
    let u := fragmentKet (conditionalKet m0 U) leftPath rightPath S false
    let v := fragmentKet (conditionalKet m0 U) leftPath rightPath S true
    P579.LegalEffect (P579.optimalEffect u v) ∧
      effectError (P579.optimalEffect u v) u v = blockError r S.card ∧
      ∀ E, P579.LegalEffect E → blockError r S.card ≤ effectError E u v := by
  dsimp only
  have hu := fragmentKet_normalized (conditionalKet m0 U)
    (conditional_normalized m0 U hU) leftPath rightPath S false
  have hv := fragmentKet_normalized (conditionalKet m0 U)
    (conditional_normalized m0 U hU) leftPath rightPath S true
  have he := fragment_comparison (conditionalKet m0 U) leftPath rightPath S r
    (binary_overlap m0 U hr0 hlocal)
  have ho := optimal_effect_error _ _ hu hv
  refine ⟨ho.1,ho.2.trans he,?_⟩
  intro E hE
  rw [← he]
  exact every_effect_error_lower_bound E hE _ _ hu hv

theorem actual_global_feasible (m0 : ∀ k, F k)
    (U : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hlocal : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) (m : ℕ) :
    (∃ B : Fin m → Finset (Fin n),
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ i, povmEligible
        (fragmentKet (conditionalKet m0 U) leftPath rightPath (B i) false)
        (fragmentKet (conditionalKet m0 U) leftPath rightPath (B i) true) δ) ↔
      m ≤ measuredRedundancy (conditionalKet m0 U) leftPath rightPath δ :=
  measured_global_feasible_iff (conditionalKet m0 U)
    (conditional_normalized m0 U hU) leftPath rightPath
    (binary_overlap m0 U hr0.le hlocal) hr0 hr1 hδ0 hδhalf m

abbrev FragmentSpace (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :=
  PositiveGramFactor.Support (UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => (1 : ℂ)))
    (UniformSchurWitnesses.uniformGram_positive r hr0 hr1 (fun _ : Fin 4 => (1 : ℂ)))

/-- Constructed common source and all general readouts for each of the five
phase-pi uniform rows. This theorem assumes NO output/record/SEP/spin field. -/
theorem exists_same_object (n : ℕ) (r δ : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∃ m0 : Fin n → FragmentSpace r hr0.le hr1.le,
    ∃ U : Fin n → Fin 4 → CMatrix (FragmentSpace r hr0.le hr1.le)
      (FragmentSpace r hr0.le hr1.le),
      (∀ k x, (U k x)ᴴ * U k x = 1 ∧ U k x * (U k x)ᴴ = 1) ∧
      (∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (U k) =
        UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) ∧
      (∀ k x, normalized (conditionalKet m0 U k x)) ∧
      (∀ k, ‖pairing (conditionalKet m0 U k leftPath)
        (conditionalKet m0 U k rightPath)‖ = r) ∧
      nativeGram m0 U = CHSH.uniformGram (r ^ n) ∧
      nativeOutput m0 U = CHSH.rho (r ^ n) ∧
      flatOutput m0 U = UniformPhase.state (r ^ n) (UniformPhase.phase Real.pi) ∧
      negativity (TwoQubit.partialTranspose (flatOutput m0 U)) =
        max 0 ((3 * r ^ n - 1) / 4) ∧
      ((TwoQubit.partialTranspose (flatOutput m0 U)).PosSemidef ↔ r ^ n ≤ 1 / 3) ∧
      (P598.SeparableOperation (nativeGram m0 U) ↔ r ^ n ≤ 1 / 3) ∧
      IsGreatest (actualBornValues m0 U) (2 * Real.sqrt 2 * r ^ n) ∧
      measuredRedundancy (conditionalKet m0 U) leftPath rightPath δ =
        n / blockThreshold r δ := by
  obtain ⟨m0,U,hunit,hlocal,_hcard,_hkernel⟩ :=
    UniformSchurWitnesses.pure_uniform_fragment_family (fun _ : Fin n => r)
      (fun _ => hr0.le) (fun _ => hr1.le) phaseTable
  have hU : ∀ k x, IsEncoding (U k x) := fun k x => (hunit k x).1
  exact ⟨m0,U,hunit,hlocal,conditional_normalized m0 U hU,
    binary_overlap m0 U hr0.le hlocal,native_kernel m0 U hlocal,
    actual_output m0 U hU hlocal,actual_flat_output m0 U hlocal,
    actual_negativity m0 U hr0.le hr1.le hlocal,
    actual_ppt m0 U hr0.le hr1.le hlocal,
    actual_separableOperation m0 U hU hr0.le hr1.le hlocal,
    actual_spin_maximum m0 U hU hr0.le hr1.le hlocal,
    actual_measuredRedundancy m0 U hU hr0 hr1 hδ0 hδhalf hlocal⟩

/-- Exact finite fields. The two threshold imports retain their original
real-logarithmic-ceiling statements and exact rational-power proofs. -/
theorem threshold_twentieth : blockThreshold (9 / 10) (1 / 20) = 8 :=
  control_delta_twentieth_threshold8

theorem threshold_hundredth : blockThreshold (9 / 10) (1 / 100) = 16 :=
  control_delta_hundredth_threshold16

theorem frozen_record_counts :
    11 / blockThreshold (9 / 10) (1 / 100) = 0 ∧
    11 / blockThreshold (9 / 10) (1 / 20) = 1 ∧
    22 / blockThreshold (9 / 10) (1 / 20) = 2 := by
  rw [threshold_hundredth, threshold_twentieth]
  norm_num

theorem one_fragment_count_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hfail : tolerance (1 / 100) < r ^ 2) :
    1 / blockThreshold r (1 / 100) = 0 := by
  apply Nat.div_eq_of_lt
  have hnot : ¬ blockThreshold r (1 / 100) ≤ 1 := by
    intro h
    have hp := (power_le_iff_blockThreshold_le hr0 hr1
      (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num) 1).mpr h
    norm_num only [mul_one] at hp
    exact (not_le_of_gt hfail) hp
  omega

theorem frozen_one_fragment_counts :
    1 / blockThreshold (1 / 2) (1 / 100) = 0 ∧
    1 / blockThreshold (4 / 5) (1 / 100) = 0 := by
  constructor <;> apply one_fragment_count_zero <;> norm_num [tolerance]

theorem frozen_total_parameters :
    (9 / 10 : ℝ) ^ 11 = 31381059609 / 100000000000 ∧
    (9 / 10 : ℝ) ^ 22 = 984770902183611232881 / 10000000000000000000000 ∧
    (9 / 10 : ℝ) ^ 11 < 1 / 3 ∧ (9 / 10 : ℝ) ^ 22 < 1 / 3 := by
  norm_num

theorem spin_below_local_of_third {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 3) :
    2 * Real.sqrt 2 * t ≤ 2 := by
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  calc
    2 * Real.sqrt 2 * t ≤ 2 * 2 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) ht0
    _ ≤ 2 := by linarith

end SixBirdsQGGR.Mediation.UniformFragmentClassification


/-!
P3354 mathematical Source candidate, not compiler evidence. The imported
UniformFragmentClassification is the frozen P3349 Source candidate and requires
Root's eventual genuine provider qualification. No existing source is modified.
The first bridge explicitly traces the complement of the ORIGINAL full phased
conditional mediator; the remaining constructions use that observed density.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.SevenWitnesses
open P751PureTensorBlocks P734LogarithmicBlocks
open Records.XIVFragmentApplication Records.FragmentPOVMEligibility
open UniformFragmentClassification

abbrev Q := Fin 2
abbrev Path := Q × Q

universe v
section GlobalMarginal
variable {n : ℕ} {F : Fin n → Type v}
variable [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

abbrev Kept (S : Finset (Fin n)) := (k : S) → F k.val
abbrev Lost (S : Finset (Fin n)) := (k : {k : Fin n // k ∉ S}) → F k.val

/-- An actual basis equivalence of the ORIGINAL mediator, including S empty/full. -/
def splitSubsystem (S : Finset (Fin n)) : (∀ k, F k) ≃ (Kept (F := F) S × Lost (F := F) S) :=
  Equiv.piEquivPiSubtypeProd (fun k => k ∈ S) F

theorem splitSubsystem_symm_kept (S : Finset (Fin n))
    (p : Kept (F := F) S × Lost (F := F) S) (k : S) :
    (splitSubsystem (F := F) S).symm p k.val = p.1 k := by
  change (if h : k.val ∈ S then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val, h⟩) = p.1 k
  exact dif_pos k.property

theorem splitSubsystem_symm_lost (S : Finset (Fin n))
    (p : Kept (F := F) S × Lost (F := F) S) (k : {k : Fin n // k ∉ S}) :
    (splitSubsystem (F := F) S).symm p k.val = p.2 k := by
  change (if h : k.val ∈ S then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val, h⟩) = p.2 k
  exact dif_neg k.property

theorem tensor_split (A : ∀ k, CMatrix (F k) (F k)) (S : Finset (Fin n)) :
    (FiniteTensor.matrix A).submatrix (splitSubsystem (F := F) S).symm
      (splitSubsystem (F := F) S).symm =
      FiniteTensor.matrix (fun k : S => A k.val) ⊗ₖ
        FiniteTensor.matrix (fun k : {k : Fin n // k ∉ S} => A k.val) := by
  ext p q
  change (∏ k, A k ((splitSubsystem (F := F) S).symm p k)
    ((splitSubsystem (F := F) S).symm q k)) = _
  have hprod (f : Fin n → ℂ) :
      (∏ k : S, f k.val) * (∏ k : {k : Fin n // k ∉ S}, f k.val) = ∏ k, f k := by
    rw [← Finset.prod_subtype S (fun _ => Iff.rfl) f,
      ← Finset.prod_subtype Sᶜ (fun _ => by simp only [Finset.mem_compl]) f]
    exact Finset.prod_mul_prod_compl S f
  rw [← hprod]
  rw [Matrix.kroneckerMap_apply]
  change
    (∏ k : S, A k.val ((splitSubsystem (F := F) S).symm p k.val)
      ((splitSubsystem (F := F) S).symm q k.val)) *
    (∏ k : {k : Fin n // k ∉ S}, A k.val ((splitSubsystem (F := F) S).symm p k.val)
      ((splitSubsystem (F := F) S).symm q k.val)) =
    (∏ k : S, A k.val (p.1 k) (q.1 k)) *
      ∏ k : {k : Fin n // k ∉ S}, A k.val (p.2 k) (q.2 k)
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    rw [splitSubsystem_symm_kept, splitSubsystem_symm_kept]
  · apply Finset.prod_congr rfl
    intro k _
    rw [splitSubsystem_symm_lost, splitSubsystem_symm_lost]

/-- Discarded factors are eliminated by their ACTUAL ordinary trace one. -/
theorem tensor_marginal (A : ∀ k, CMatrix (F k) (F k))
    (htrace : ∀ k, Matrix.trace (A k) = 1) (S : Finset (Fin n)) :
    partialTraceRight ((FiniteTensor.matrix A).submatrix
      (splitSubsystem (F := F) S).symm (splitSubsystem (F := F) S).symm) =
      FiniteTensor.matrix (fun k : S => A k.val) := by
  rw [tensor_split]
  have ht : Matrix.trace
      (FiniteTensor.matrix (fun k : {k : Fin n // k ∉ S} => A k.val)) = 1 := by
    rw [FiniteTensor.trace_matrix]
    simp_rw [htrace]
    simp
  ext p q
  change (∑ b : Lost (F := F) S,
    FiniteTensor.matrix (fun k : S => A k.val) p q *
      FiniteTensor.matrix (fun k : {k : Fin n // k ∉ S} => A k.val) b b) = _
  rw [← Finset.mul_sum]
  change _ * Matrix.trace
    (FiniteTensor.matrix (fun k : {k : Fin n // k ∉ S} => A k.val)) = _
  rw [ht, mul_one]

/-- The actual full conditional mediator, retaining the ONE global branch phase. -/
def globalConditional (σ : ∀ k, Density (F k))
    (θ : Path → ℝ) (V : ∀ k, Path → CMatrix (F k) (F k)) (x : Path) :
    CMatrix (∀ k, F k) (∀ k, F k) :=
  UniformIndexedWitnesses.branch θ V x * (UniformIndexedWitnesses.mediator σ).matrix *
    (UniformIndexedWitnesses.branch θ V x)ᴴ

theorem globalConditional_product (σ : ∀ k, Density (F k))
    (θ : Path → ℝ) (V : ∀ k, Path → CMatrix (F k) (F k)) (x : Path) :
    globalConditional σ θ V x =
      FiniteTensor.matrix (fun k => V k x * (σ k).matrix * (V k x)ᴴ) := by
  unfold globalConditional UniformIndexedWitnesses.branch ControlledSchur.phased
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]
  have hz : UniformIndexedWitnesses.phase (θ x) * star (UniformIndexedWitnesses.phase (θ x)) = 1 := by
    rw [mul_comm]
    exact UniformIndexedWitnesses.phase_unit (θ x)
  rw [hz, one_smul]
  change FiniteTensor.matrix (fun k => V k x) *
    FiniteTensor.matrix (fun k => (σ k).matrix) *
      (FiniteTensor.matrix (fun k => V k x))ᴴ = _
  rw [← FiniteTensor.matrix_conjTranspose, ← FiniteTensor.matrix_mul,
    ← FiniteTensor.matrix_mul]

/-- Actual complement partial trace of W_x sigma_ALL W_x†, not a new
preparation on S. This theorem applies to mixed as well as pure source factors. -/
def observedDensityMatrix (σ : ∀ k, Density (F k))
    (θ : Path → ℝ) (V : ∀ k, Path → CMatrix (F k) (F k))
    (S : Finset (Fin n)) (x : Path) : CMatrix (Kept (F := F) S) (Kept (F := F) S) :=
  partialTraceRight ((globalConditional σ θ V x).submatrix
    (splitSubsystem (F := F) S).symm (splitSubsystem (F := F) S).symm)

theorem observedDensityMatrix_product (σ : ∀ k, Density (F k))
    (θ : Path → ℝ) (V : ∀ k, Path → CMatrix (F k) (F k))
    (hV : ∀ k x, IsEncoding (V k x)) (S : Finset (Fin n)) (x : Path) :
    observedDensityMatrix σ θ V S x =
      FiniteTensor.matrix (fun k : S => V k.val x * (σ k.val).matrix * (V k.val x)ᴴ) := by
  unfold observedDensityMatrix
  rw [globalConditional_product]
  apply tensor_marginal
  intro k
  exact ((σ k).encode (V k x) (hV k x)).trace_one

theorem observedDensityMatrix_trace_one (σ : ∀ k, Density (F k))
    (θ : Path → ℝ) (V : ∀ k, Path → CMatrix (F k) (F k))
    (hV : ∀ k x, IsEncoding (V k x)) (S : Finset (Fin n)) (x : Path) :
    Matrix.trace (observedDensityMatrix σ θ V S x) = 1 := by
  rw [observedDensityMatrix_product σ θ V hV S x, FiniteTensor.trace_matrix]
  have ht : ∀ k : S, Matrix.trace (V k.val x * (σ k.val).matrix * (V k.val x)ᴴ) = 1 :=
    fun k => ((σ k.val).encode (V k.val x) (hV k.val x)).trace_one
  simp_rw [ht]
  simp

def observedDensity (σ : ∀ k, Density (F k))
    (θ : Path → ℝ) (V : ∀ k, Path → CMatrix (F k) (F k))
    (hV : ∀ k x, IsEncoding (V k x)) (S : Finset (Fin n)) (x : Path) :
    Density (Kept (F := F) S) where
  matrix := observedDensityMatrix σ θ V S x
  positive := by
    apply partialTraceRight_positive
    exact ((UniformIndexedWitnesses.mediator σ).positive.mul_mul_conjTranspose_same
      (UniformIndexedWitnesses.branch θ V x)).submatrix _
  trace_one := observedDensityMatrix_trace_one σ θ V hV S x

/-- The missing P3349 bridge, now on the original full phased mediator and
EVERY subset. Its right side is exactly XIVAdapter's very same selected ket. -/
theorem observed_pure_fragmentKet (m0 : ∀ k, F k)
    (V : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hV : ∀ k x, IsEncoding (V k x)) (S : Finset (Fin n)) (world : Bool) :
    observedDensityMatrix (fun k => Density.basis (m0 k))
      (fun x => phaseTable (flat x)) (fun k x => V k (flat x))
      S (pathLabel leftPath rightPath world) =
      P579.pure (fragmentKet (conditionalKet m0 V) leftPath rightPath S world) := by
  rw [observedDensityMatrix_product _ _ _ (fun k x => hV k (flat x))]
  have hs :
      FiniteTensor.matrix (fun k : S => V k.val (flat (pathLabel leftPath rightPath world))) *
        FiniteTensor.matrix (fun k : S => (Density.basis (m0 k.val)).matrix) *
        (FiniteTensor.matrix (fun k : S => V k.val (flat (pathLabel leftPath rightPath world))))ᴴ =
      Matrix.vecMulVec
        (fragmentKet (conditionalKet m0 V) leftPath rightPath S world)
        (star (fragmentKet (conditionalKet m0 V) leftPath rightPath S world)) :=
    selected_conditional_density m0 V S world
  rw [← FiniteTensor.matrix_conjTranspose, ← FiniteTensor.matrix_mul,
    ← FiniteTensor.matrix_mul] at hs
  exact hs

def marginalEffectError {A : Type*} [Fintype A] [DecidableEq A]
    (E P Q : CMatrix A A) : ℝ :=
  ((Matrix.trace ((1 - E) * P)).re + (Matrix.trace (E * Q)).re) / 2

def globalEligible (m0 : ∀ k, F k)
    (V : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (S : Finset (Fin n)) (δ : ℝ) : Prop :=
  ∃ E : CMatrix (Kept (F := F) S) (Kept (F := F) S), P579.LegalEffect E ∧
    marginalEffectError E
      (observedDensityMatrix (fun k => Density.basis (m0 k))
        (fun x => phaseTable (flat x)) (fun k x => V k (flat x)) S leftPath)
      (observedDensityMatrix (fun k => Density.basis (m0 k))
        (fun x => phaseTable (flat x)) (fun k x => V k (flat x)) S rightPath) ≤ δ

theorem globalEligible_iff_ket (m0 : ∀ k, F k)
    (V : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hV : ∀ k x, IsEncoding (V k x)) (S : Finset (Fin n)) (δ : ℝ) :
    globalEligible m0 V S δ ↔ povmEligible
      (fragmentKet (conditionalKet m0 V) leftPath rightPath S false)
      (fragmentKet (conditionalKet m0 V) leftPath rightPath S true) δ := by
  unfold globalEligible
  have h0 := observed_pure_fragmentKet m0 V hV S false
  have h1 := observed_pure_fragmentKet m0 V hV S true
  change observedDensityMatrix _ _ _ S leftPath = _ at h0
  change observedDensityMatrix _ _ _ S rightPath = _ at h1
  delta povmEligible
  constructor
  · rintro ⟨E,hE,he⟩
    refine ⟨E,hE,?_⟩
    change marginalEffectError E
      (P579.pure (fragmentKet (conditionalKet m0 V) leftPath rightPath S false))
      (P579.pure (fragmentKet (conditionalKet m0 V) leftPath rightPath S true)) ≤ δ
    rw [h0, h1] at he
    exact he
  · rintro ⟨E,hE,he⟩
    refine ⟨E,hE,?_⟩
    change marginalEffectError E
      (P579.pure (fragmentKet (conditionalKet m0 V) leftPath rightPath S false))
      (P579.pure (fragmentKet (conditionalKet m0 V) leftPath rightPath S true)) ≤ δ at he
    rw [h0, h1]
    exact he

def globalFeasible (m0 : ∀ k, F k)
    (V : ∀ k, Fin 4 → CMatrix (F k) (F k)) (δ : ℝ) (m : ℕ) : Prop :=
  ∃ B : Fin m → Finset (Fin n), Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    ∀ i, globalEligible m0 V (B i) δ

theorem globalFeasible_iff_measured (m0 : ∀ k, F k)
    (V : ∀ k, Fin 4 → CMatrix (F k) (F k))
    (hV : ∀ k x, IsEncoding (V k x)) {r δ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hloc : ∀ k, ControlledSchur.gram (Density.basis (m0 k)).matrix (V k) =
      UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)) (m : ℕ) :
    globalFeasible m0 V δ m ↔
      m ≤ measuredRedundancy (conditionalKet m0 V) leftPath rightPath δ := by
  constructor
  · rintro ⟨B,hd,he⟩
    apply (actual_global_feasible m0 V hV hr0 hr1 hδ0 hδhalf hloc m).mp
    exact ⟨B,hd,fun i => (globalEligible_iff_ket m0 V hV (B i) δ).mp (he i)⟩
  · intro hm
    obtain ⟨B,hd,he⟩ := (actual_global_feasible m0 V hV hr0 hr1 hδ0 hδhalf hloc m).mpr hm
    exact ⟨B,hd,fun i => (globalEligible_iff_ket m0 V hV (B i) δ).mpr (he i)⟩
end GlobalMarginal

/-! These two protocols are fixed explicit local instructions, not a definition
of universal LOCC. Each party uses the listed local Kraus family independently,
and forgets its local outcome. No SEP-to-LOCC inference appears. -/
def localIdentity : Fin 1 → CMatrix Q Q := fun _ => 1
def localComputational (o : Q) : CMatrix Q Q := Matrix.single o o 1

def LocalComplete {O : Type*} [Fintype O] (K : O → CMatrix Q Q) : Prop :=
  ∑ o, (K o)ᴴ * K o = 1

theorem localIdentity_complete : LocalComplete localIdentity := by
  simp [LocalComplete, localIdentity]

theorem localComputational_complete : LocalComplete localComputational := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [LocalComplete, localComputational, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two,
      Matrix.sum_apply, Matrix.one_apply]

theorem localComputational_basis (o : Q) :
    localComputational o = (Density.basis o).matrix := (Density.basis_matrix o).symm

def twoPartyAction {O P : Type*} [Fintype O] [Fintype P]
    (L : O → CMatrix Q Q) (R : P → CMatrix Q Q) (A : CMatrix Path Path) :=
  krausMap (fun o : O × P => L o.1 ⊗ₖ R o.2) A

theorem identity_local_protocol (A : CMatrix Path Path) :
    twoPartyAction localIdentity localIdentity A = A := by
  simp [twoPartyAction, krausMap, localIdentity, Fintype.sum_prod_type,
    Matrix.one_kronecker_one]

theorem computational_local_protocol (A : CMatrix Path Path) :
    twoPartyAction localComputational localComputational A = Classification.dephase A := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [twoPartyAction, krausMap, localComputational, Classification.dephase,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply, Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Only metadata is asserted for unestablished. The two witnessed tags below
are used solely alongside proofs of these particular primitive local protocols. -/
inductive LOCCStatus
  | unestablished
  | identityLocalProtocol
  | computationalLocalProtocol
  deriving DecidableEq

def physicalSpinValues (A : CMatrix Path Path) : Set ℝ :=
  {s | ∃ a a' b b' : CHSH.Bloch, CHSH.UnitBloch a ∧ CHSH.UnitBloch a' ∧
    CHSH.UnitBloch b ∧ CHSH.UnitBloch b' ∧
    s = |(Matrix.trace (A * CHSH.chshOperator a a' b b')).re|}

/-- The coherent product input has rank-one XX correlation, not CZ correlation. -/
theorem product_correlation_trace (a b : CHSH.Bloch) :
    Matrix.trace (CHSH.plusState * (CHSH.spin a ⊗ₖ CHSH.spin b)) =
      ((a 0 * b 0 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [CHSH.plusState, CHSH.plusKet, CHSH.spin, Matrix.trace, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem product_chsh_trace (a a' b b' : CHSH.Bloch) :
    Matrix.trace (CHSH.plusState * CHSH.chshOperator a a' b b') =
      ((a 0 * (b 0 + b' 0) + a' 0 * (b 0 - b' 0) : ℝ) : ℂ) := by
  unfold CHSH.chshOperator
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    product_correlation_trace]
  push_cast
  ring

theorem unitBloch_coordinate_zero (a : CHSH.Bloch) (ha : CHSH.UnitBloch a) : |a 0| ≤ 1 := by
  change a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 at ha
  apply abs_le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]

theorem binary_sum_abs_bound {b c : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |b + c| + |b - c| ≤ 2 := by
  have hb' := abs_le.mp hb
  have hc' := abs_le.mp hc
  rcases le_total 0 (b + c) with hp | hp <;>
    rcases le_total 0 (b - c) with hm | hm
  · rw [abs_of_nonneg hp, abs_of_nonneg hm]
    linarith
  · rw [abs_of_nonneg hp, abs_of_nonpos hm]
    linarith
  · rw [abs_of_nonpos hp, abs_of_nonneg hm]
    linarith
  · rw [abs_of_nonpos hp, abs_of_nonpos hm]
    linarith

theorem product_spin_bound (a a' b b' : CHSH.Bloch)
    (ha : CHSH.UnitBloch a) (ha' : CHSH.UnitBloch a')
    (hb : CHSH.UnitBloch b) (hb' : CHSH.UnitBloch b') :
    |(Matrix.trace (CHSH.plusState * CHSH.chshOperator a a' b b')).re| ≤ 2 := by
  rw [product_chsh_trace, Complex.ofReal_re]
  calc
    |a 0 * (b 0 + b' 0) + a' 0 * (b 0 - b' 0)| ≤
        |a 0 * (b 0 + b' 0)| + |a' 0 * (b 0 - b' 0)| := abs_add_le _ _
    _ = |a 0| * |b 0 + b' 0| + |a' 0| * |b 0 - b' 0| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |b 0 + b' 0| + 1 * |b 0 - b' 0| :=
      add_le_add (mul_le_mul_of_nonneg_right (unitBloch_coordinate_zero a ha) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (unitBloch_coordinate_zero a' ha') (abs_nonneg _))
    _ ≤ 2 := by
      simpa using binary_sum_abs_bound (unitBloch_coordinate_zero b hb)
        (unitBloch_coordinate_zero b' hb')

theorem product_spin_maximum : IsGreatest (physicalSpinValues CHSH.plusState) 2 := by
  constructor
  · refine ⟨CHSH.ex,CHSH.ex,CHSH.ex,CHSH.ex,?_,?_,?_,?_,?_⟩
    · exact CHSH.attaining_unit.2.2.1
    · exact CHSH.attaining_unit.2.2.1
    · exact CHSH.attaining_unit.2.2.1
    · exact CHSH.attaining_unit.2.2.1
    · rw [product_chsh_trace]
      norm_num [CHSH.ex]
  · rintro s ⟨a,a',b,b',ha,ha',hb,hb',rfl⟩
    exact product_spin_bound a a' b b' ha ha' hb hb'

/-! One actual fragment: the nonempty subset has the original mediator carrier
M; the empty subset has the scalar trace carrier. These cases are not identified
with a four-label recovery problem or a common artificial dimension. -/
def scalarDiscard {M : Type*} [Fintype M] (σ : Density M) : CMatrix (Fin 1) (Fin 1) :=
  fun _ _ => Matrix.trace σ.matrix

theorem scalarDiscard_basis {M : Type*} [Fintype M] (σ : Density M) :
    scalarDiscard σ = (Density.basis (0 : Fin 1)).matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scalarDiscard, σ.trace_one, Density.basis_matrix, Matrix.single_apply]

def emptyObservation {M : Type*} [Fintype M] (σ : Density M) : Density (Fin 1) where
  matrix := scalarDiscard σ
  positive := by
    rw [scalarDiscard_basis]
    exact (Density.basis (0 : Fin 1)).positive
  trace_one := by
    rw [scalarDiscard_basis]
    exact (Density.basis (0 : Fin 1)).trace_one

def oneFragmentEligible {M : Type*} [Fintype M] [DecidableEq M]
    (σ τ : Density M) (δ : ℝ) (S : Finset (Fin 1)) : Prop :=
  if (0 : Fin 1) ∈ S then Classification.HasBinaryRecord σ τ δ
  else Classification.HasBinaryRecord (emptyObservation σ) (emptyObservation τ) δ

theorem oneFragment_subsets (S : Finset (Fin 1)) : S = ∅ ∨ S = Finset.univ := by
  by_cases h : (0 : Fin 1) ∈ S
  · right
    ext i
    fin_cases i
    simp [h]
  · left
    ext i
    fin_cases i
    simp [h]

def oneFragmentFeasible {M : Type*} [Fintype M] [DecidableEq M]
    (σ τ : Density M) (δ : ℝ) (m : ℕ) : Prop :=
  ∃ B : Fin m → Finset (Fin 1), Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    ∀ i, oneFragmentEligible σ τ δ (B i)

def oneFragmentRedundancy {M : Type*} [Fintype M] [DecidableEq M]
    (σ τ : Density M) (δ : ℝ) : ℕ := Nat.findGreatest (oneFragmentFeasible σ τ δ) 1

theorem equal_oneFragment_ineligible {M : Type*} [Fintype M] [DecidableEq M]
    (σ τ : Density M) (heq : σ.matrix = τ.matrix) {δ : ℝ} (hδ : δ < 1 / 2)
    (S : Finset (Fin 1)) : ¬ oneFragmentEligible σ τ δ S := by
  by_cases h : (0 : Fin 1) ∈ S
  · have hbranch : oneFragmentEligible σ τ δ S = Classification.HasBinaryRecord σ τ δ := by
      change (if (0 : Fin 1) ∈ S then Classification.HasBinaryRecord σ τ δ
        else Classification.HasBinaryRecord (emptyObservation σ) (emptyObservation τ) δ) = _
      exact if_pos h
    intro he
    exact Classification.equal_density_no_binary_record σ τ heq δ hδ (Eq.mp hbranch he)
  · have hbranch : oneFragmentEligible σ τ δ S =
        Classification.HasBinaryRecord (emptyObservation σ) (emptyObservation τ) δ := by
      change (if (0 : Fin 1) ∈ S then Classification.HasBinaryRecord σ τ δ
        else Classification.HasBinaryRecord (emptyObservation σ) (emptyObservation τ) δ) = _
      exact if_neg h
    have hempty : (emptyObservation σ).matrix = (emptyObservation τ).matrix := by
      change scalarDiscard σ = scalarDiscard τ
      rw [scalarDiscard_basis, scalarDiscard_basis]
    intro he
    exact Classification.equal_density_no_binary_record _ _ hempty δ hδ (Eq.mp hbranch he)

theorem equal_oneFragment_global_maximum {M : Type*} [Fintype M] [DecidableEq M]
    (σ τ : Density M) (heq : σ.matrix = τ.matrix) {δ : ℝ} (hδ : δ < 1 / 2) (m : ℕ) :
    oneFragmentFeasible σ τ δ m ↔ m ≤ 0 := by
  constructor
  · rintro ⟨B,_hd,he⟩
    by_contra hm
    have hm0 : 0 < m := by omega
    exact equal_oneFragment_ineligible σ τ heq hδ (B ⟨0,hm0⟩) (he ⟨0,hm0⟩)
  · intro hm
    have hm0 : m = 0 := by omega
    subst m
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem equal_oneFragment_redundancy {M : Type*} [Fintype M] [DecidableEq M]
    (σ τ : Density M) (heq : σ.matrix = τ.matrix) {δ : ℝ} (hδ : δ < 1 / 2) :
    oneFragmentRedundancy σ τ δ = 0 := by
  unfold oneFragmentRedundancy
  apply Nat.findGreatest_eq_zero_iff.mpr
  intro m hm _hbound hfeasible
  have h := (equal_oneFragment_global_maximum σ τ heq hδ m).mp hfeasible
  omega

inductive EntTag | sep | ent deriving DecidableEq
inductive SpinTag | localBound | violation deriving DecidableEq

def entSemantics (tag : EntTag) (G : CMatrix Path Path) : Prop :=
  match tag with
  | .sep => P598.SeparableOperation G
  | .ent => ¬ P598.SeparableOperation G

def scalarEnt (tag : EntTag) (t : ℝ) : Prop :=
  match tag with
  | .sep => t ≤ 1 / 3
  | .ent => ¬ t ≤ 1 / 3

def spinSemantics (tag : SpinTag) (values : Set ℝ) : Prop :=
  match tag with
  | .localBound => ∀ s ∈ values, s ≤ 2
  | .violation => ∃ s ∈ values, 2 < s

def scalarSpin (tag : SpinTag) (b : ℝ) : Prop :=
  match tag with
  | .localBound => b ≤ 2
  | .violation => 2 < b

/-- OUTPUT record. Every target field is populated below from constructed
source witnesses and independent theorems; no instance is a theorem hypothesis. -/
structure UniformRecord (n : ℕ) (r δ : ℝ) (R : ℕ) (ν β : ℝ)
    (entTag : EntTag) (spinTag : SpinTag) where
  r_pos : 0 < r
  r_lt_one : r < 1
  reference : Fin n → FragmentSpace r r_pos.le r_lt_one.le
  unitary : Fin n → Fin 4 → CMatrix (FragmentSpace r r_pos.le r_lt_one.le)
    (FragmentSpace r r_pos.le r_lt_one.le)
  twoSided : ∀ k x, (unitary k x)ᴴ * unitary k x = 1 ∧
    unitary k x * (unitary k x)ᴴ = 1
  localSource : ∀ k, ControlledSchur.gram (Density.basis (reference k)).matrix (unitary k) =
    UniformSchurWitnesses.uniformGram r (fun _ : Fin 4 => 1)
  normalizedBranches : ∀ k x, normalized (conditionalKet reference unitary k x)
  overlap : ∀ k, ‖pairing (conditionalKet reference unitary k leftPath)
    (conditionalKet reference unitary k rightPath)‖ = r
  gram : nativeGram reference unitary = CHSH.uniformGram (r ^ n)
  output : nativeOutput reference unitary = CHSH.rho (r ^ n)
  flatOutputReturn : flatOutput reference unitary =
    UniformPhase.state (r ^ n) (UniformPhase.phase Real.pi)
  observedReturn : ∀ S world,
    observedDensityMatrix (fun k => Density.basis (reference k))
      (fun x => phaseTable (flat x)) (fun k x => unitary k (flat x))
      S (pathLabel leftPath rightPath world) =
      P579.pure (fragmentKet (conditionalKet reference unitary) leftPath rightPath S world)
  negativityReturn : negativity (TwoQubit.partialTranspose (flatOutput reference unitary)) = ν
  entReturn : entSemantics entTag (nativeGram reference unitary)
  spinMaximum : IsGreatest (actualBornValues reference unitary) β
  spinReturn : spinSemantics spinTag (actualBornValues reference unitary)
  records : measuredRedundancy (conditionalKet reference unitary) leftPath rightPath δ = R
  globalMaximum : ∀ m, globalFeasible reference unitary δ m ↔ m ≤ R
  loccStatus : LOCCStatus
  loccUnestablished : loccStatus = .unestablished

/-- Scalar hypotheses here are arithmetic rewrite conditions only. Each
concrete row below discharges them. The physical data and every actual target
readout are derived, starting by constructing the witnesses with P3349. -/
theorem assemble_uniform {n R : ℕ} {r δ ν β : ℝ} {e : EntTag} {s : SpinTag}
    (hr0 : 0 < r) (hr1 : r < 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hR : n / blockThreshold r δ = R)
    (hν : max 0 ((3 * r ^ n - 1) / 4) = ν)
    (hβ : 2 * Real.sqrt 2 * r ^ n = β)
    (he : scalarEnt e (r ^ n)) (hs : scalarSpin s β) :
    Nonempty (UniformRecord n r δ R ν β e s) := by
  obtain ⟨m0,V,hunit,hloc,hnorm,hover,hgram,hout,hflat,hneg,_hppt,hsep,hspin,hcount⟩ :=
    exists_same_object n r δ hr0 hr1 hδ0 hδhalf
  have hV : ∀ k x, IsEncoding (V k x) := fun k x => (hunit k x).1
  have hm : IsGreatest (actualBornValues m0 V) β := by simpa only [hβ] using hspin
  have hrecords : measuredRedundancy (conditionalKet m0 V) leftPath rightPath δ = R :=
    hcount.trans hR
  refine ⟨{
    r_pos := hr0
    r_lt_one := hr1
    reference := m0
    unitary := V
    twoSided := hunit
    localSource := hloc
    normalizedBranches := hnorm
    overlap := hover
    gram := hgram
    output := hout
    flatOutputReturn := hflat
    observedReturn := observed_pure_fragmentKet m0 V hV
    negativityReturn := hneg.trans hν
    entReturn := ?_
    spinMaximum := hm
    spinReturn := ?_
    records := hrecords
    globalMaximum := ?_
    loccStatus := .unestablished
    loccUnestablished := rfl }⟩
  · cases e with
    | sep => exact hsep.mpr he
    | ent => exact fun h => he (hsep.mp h)
  · cases s with
    | localBound => exact fun x hx => (hm.2 hx).trans hs
    | violation => exact ⟨β,hm.1,hs⟩
  · intro m
    rw [globalFeasible_iff_measured m0 V hV hr0 hr1 hδ0 hδhalf hloc m, hrecords]

theorem row1_ent_no_spin_violation :
    Nonempty (UniformRecord 1 (1/2) (1/100) 0 (1/8) (Real.sqrt 2) .ent .localBound) := by
  apply assemble_uniform (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact frozen_one_fragment_counts.1
  · norm_num
  · ring
  · norm_num [scalarEnt]
  · exact CHSH.half_below_local_bound.le

theorem row2_ent_spin_violation :
    Nonempty (UniformRecord 1 (4/5) (1/100) 0 (7/20) (8*Real.sqrt 2/5) .ent .violation) := by
  apply assemble_uniform (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact frozen_one_fragment_counts.2
  · norm_num
  · ring
  · norm_num [scalarEnt]
  · exact CHSH.four_fifths_above_local_bound

theorem row5_sep_strict_no_record :
    Nonempty (UniformRecord 11 (9/10) (1/100) 0 0
      (2*Real.sqrt 2*(9/10)^11) .sep .localBound) := by
  apply assemble_uniform (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact frozen_record_counts.1
  · norm_num
  · rfl
  · norm_num [scalarEnt]
  · exact spin_below_local_of_third (by positivity) (by norm_num)

theorem row6_sep_single_record :
    Nonempty (UniformRecord 11 (9/10) (1/20) 1 0
      (2*Real.sqrt 2*(9/10)^11) .sep .localBound) := by
  apply assemble_uniform (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact frozen_record_counts.2.1
  · norm_num
  · rfl
  · norm_num [scalarEnt]
  · exact spin_below_local_of_third (by positivity) (by norm_num)

theorem row7_sep_redundant_record :
    Nonempty (UniformRecord 22 (9/10) (1/20) 2 0
      (2*Real.sqrt 2*(9/10)^22) .sep .localBound) := by
  apply assemble_uniform (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact frozen_record_counts.2.2
  · norm_num
  · rfl
  · norm_num [scalarEnt]
  · exact spin_below_local_of_third (by positivity) (by norm_num)

/-- Generic notation only for the literal controlled/tensor/discard circuit. -/
def controlledMatrixOutput {M : Type*} [Fintype M] [DecidableEq M]
    (σ : Density M) (V : Path → CMatrix M M) (A : CMatrix Path Path) : CMatrix Path Path :=
  partialTraceRight (ControlledSchur.controlled V * (A ⊗ₖ σ.matrix) *
    (ControlledSchur.controlled V)ᴴ)

def coherentEnvironment : Density (Fin 1) := Density.basis 0
def coherentBranch (_ : Path) : CMatrix (Fin 1) (Fin 1) := 1
def coherentGram : CMatrix Path Path := fun _ _ => 1
def coherentKet : Fin 1 → Path → Fin 1 → ℂ := fun _ _ _ => 1

theorem coherentBranch_twoSided (x : Path) :
    (coherentBranch x)ᴴ * coherentBranch x = 1 ∧
      coherentBranch x * (coherentBranch x)ᴴ = 1 := by simp [coherentBranch]

def coherentConditional (x : Path) : Density (Fin 1) :=
  coherentEnvironment.encode (coherentBranch x) (coherentBranch_twoSided x).1

theorem coherentConditional_matrix (x : Path) :
    (coherentConditional x).matrix = coherentEnvironment.matrix := by
  simp [coherentConditional, Density.encode, coherentBranch]

theorem coherentKet_actual (k : Fin 1) (x : Path) (a : Fin 1) :
    coherentKet k x a = coherentBranch x a 0 := by
  have ha : a = (0 : Fin 1) := Subsingleton.elim _ _
  subst a
  change (1 : ℂ) = (1 : CMatrix (Fin 1) (Fin 1)) 0 0
  simp only [Matrix.one_apply, if_pos rfl, ite_true]

theorem coherentKet_normalized (k : Fin 1) (x : Path) : normalized (coherentKet k x) := by
  simp [normalized, coherentKet]

theorem coherentKet_overlap : ‖pairing (coherentKet 0 leftPath) (coherentKet 0 rightPath)‖ = 1 := by
  simp [pairing, coherentKet]

theorem coherentKet_density (x : Path) :
    (coherentConditional x).matrix = P579.pure (coherentKet 0 x) := by
  rw [coherentConditional_matrix]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [coherentEnvironment, Density.basis_matrix, Matrix.single_apply,
      P579.pure, P579.cross, coherentKet, Matrix.vecMulVec_apply]

theorem coherent_gram :
    ControlledSchur.gram coherentEnvironment.matrix coherentBranch = coherentGram := by
  ext x y
  simp [ControlledSchur.gram, coherentBranch, coherentGram, coherentEnvironment,
    Density.basis_matrix, Matrix.trace, Fin.sum_univ_one, Matrix.single_apply]

theorem coherent_uniform_phase_zero :
    coherentGram = (UniformPhase.gram 1 (UniformPhase.phase 0)).submatrix flat flat := by
  delta UniformPhase.phase
  delta UniformPhase.gram
  delta UniformPhase.phaseVector
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [coherentGram, flat, finProdFinEquiv, Matrix.vecMulVec_apply]

theorem coherent_identity_all (A : CMatrix Path Path) :
    controlledMatrixOutput coherentEnvironment coherentBranch A = A := by
  unfold controlledMatrixOutput
  rw [ControlledSchur.partial_trace_schur, coherent_gram]
  ext x y
  change (1 : ℂ) * A x y = A x y
  exact one_mul _

theorem coherent_protocol_return (A : CMatrix Path Path) :
    controlledMatrixOutput coherentEnvironment coherentBranch A =
      twoPartyAction localIdentity localIdentity A := by
  rw [coherent_identity_all, identity_local_protocol]

def coherentOutput : CMatrix Path Path :=
  controlledMatrixOutput coherentEnvironment coherentBranch CHSH.plusState

theorem coherent_output : coherentOutput = CHSH.plusState := coherent_identity_all _

theorem plusState_productInput : CHSH.plusState = Classification.productInput.matrix := by
  rw [Classification.productInput_matrix]
  ext x y
  norm_num [CHSH.plusState, CHSH.plusKet, Matrix.vecMulVec_apply]

theorem coherent_output_product : coherentOutput =
    (Classification.plusDensity.tensor Classification.plusDensity).matrix := by
  rw [coherent_output, plusState_productInput]
  rfl

theorem coherent_output_separable : Classification.SeparableMatrix coherentOutput := by
  rw [coherent_output, plusState_productInput]
  exact Classification.productInput_separable

theorem coherent_operation_sep : P598.SeparableOperation
    (ControlledSchur.gram coherentEnvironment.matrix coherentBranch) := by
  rw [coherent_gram]
  have hp : coherentGram.PosSemidef := by
    convert Matrix.posSemidef_vecMulVec_self_star (fun _ : Path => (1 : ℂ)) using 1
    ext x y
    simp [coherentGram, Matrix.vecMulVec_apply]
  exact P598.ppt_separableOperation coherentGram hp (fun _ => rfl) hp

theorem coherent_spin_maximum : IsGreatest (physicalSpinValues coherentOutput) 2 := by
  rw [coherent_output]
  exact product_spin_maximum

theorem coherent_no_binary_record (δ : ℝ) (hδ : δ < 1 / 2) :
    ¬ Classification.HasBinaryRecord (coherentConditional leftPath)
      (coherentConditional rightPath) δ := by
  apply Classification.equal_density_no_binary_record _ _ _ δ hδ
  rw [coherentConditional_matrix, coherentConditional_matrix]

theorem coherent_record_count (δ : ℝ) (hδ : δ < 1 / 2) :
    oneFragmentRedundancy (coherentConditional leftPath) (coherentConditional rightPath) δ = 0 := by
  apply equal_oneFragment_redundancy _ _ _ hδ
  rw [coherentConditional_matrix, coherentConditional_matrix]

theorem coherent_global_maximum (δ : ℝ) (hδ : δ < 1 / 2) (m : ℕ) :
    oneFragmentFeasible (coherentConditional leftPath) (coherentConditional rightPath) δ m ↔
      m ≤ 0 := by
  apply equal_oneFragment_global_maximum _ _ _ hδ
  rw [coherentConditional_matrix, coherentConditional_matrix]

def mixedPauliOutput : CMatrix Path Path :=
  controlledMatrixOutput Classification.mixedEnvironment Classification.pauliBranch CHSH.plusState

theorem pauli_protocol_return (A : CMatrix Path Path) :
    controlledMatrixOutput Classification.mixedEnvironment Classification.pauliBranch A =
      twoPartyAction localComputational localComputational A := by
  unfold controlledMatrixOutput
  rw [Classification.pauli_physical_complete_dephasing, computational_local_protocol]

theorem mixedPauli_output : mixedPauliOutput = CHSH.rho 0 := by
  unfold mixedPauliOutput controlledMatrixOutput
  rw [Classification.pauli_physical_complete_dephasing, CHSH.rho_zero]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Classification.dephase, CHSH.plusState, CHSH.plusKet,
      Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply]

theorem mixedPauli_output_product : mixedPauliOutput =
    (Classification.mixedEnvironment.tensor Classification.mixedEnvironment).matrix := by
  rw [mixedPauli_output, CHSH.rho_zero]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Classification.mixedEnvironment, Density.tensor, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, Matrix.one_apply]

theorem mixedPauli_output_separable : Classification.SeparableMatrix mixedPauliOutput := by
  rw [mixedPauli_output_product]
  exact Classification.product_density_separable _ _

theorem identityGram_rightPT : P523.ptRight (1 : CMatrix Path Path) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [P523.ptRight, Matrix.one_apply]

theorem mixedPauli_operation_sep : P598.SeparableOperation
    (ControlledSchur.gram Classification.mixedEnvironment.matrix Classification.pauliBranch) := by
  rw [Classification.pauli_gram]
  apply P598.ppt_separableOperation _ Matrix.PosSemidef.one (fun _ => by simp)
  rw [identityGram_rightPT]
  exact Matrix.PosSemidef.one

theorem mixedPauli_spin_maximum : IsGreatest (physicalSpinValues mixedPauliOutput) 0 := by
  rw [mixedPauli_output]
  exact CHSH.maximum_at_zero

theorem mixedPauli_record_count (δ : ℝ) (hδ : δ < 1 / 2) :
    oneFragmentRedundancy (Classification.pauliConditional leftPath)
      (Classification.pauliConditional rightPath) δ = 0 := by
  apply equal_oneFragment_redundancy _ _ _ hδ
  rw [Classification.pauliConditional_matrix, Classification.pauliConditional_matrix]

theorem mixedPauli_global_maximum (δ : ℝ) (hδ : δ < 1 / 2) (m : ℕ) :
    oneFragmentFeasible (Classification.pauliConditional leftPath)
      (Classification.pauliConditional rightPath) δ m ↔ m ≤ 0 := by
  apply equal_oneFragment_global_maximum _ _ _ hδ
  rw [Classification.pauliConditional_matrix, Classification.pauliConditional_matrix]

structure CoherentRecord where
  sourcePure : coherentEnvironment = Density.basis (0 : Fin 1)
  unitary : ∀ x, (coherentBranch x)ᴴ * coherentBranch x = 1 ∧
    coherentBranch x * (coherentBranch x)ᴴ = 1
  actualKets : ∀ x, (coherentConditional x).matrix = P579.pure (coherentKet 0 x)
  normalizedKets : ∀ k x, normalized (coherentKet k x)
  overlap : ‖pairing (coherentKet 0 leftPath) (coherentKet 0 rightPath)‖ = 1
  gram : ControlledSchur.gram coherentEnvironment.matrix coherentBranch =
    (UniformPhase.gram 1 (UniformPhase.phase 0)).submatrix flat flat
  outputProduct : coherentOutput = (Classification.plusDensity.tensor Classification.plusDensity).matrix
  entReturn : P598.SeparableOperation (ControlledSchur.gram coherentEnvironment.matrix coherentBranch)
  spinMaximum : IsGreatest (physicalSpinValues coherentOutput) 2
  records : ∀ δ, δ < 1 / 2 →
    oneFragmentRedundancy (coherentConditional leftPath) (coherentConditional rightPath) δ = 0
  noBinaryRecord : ∀ δ, δ < 1 / 2 → ¬ Classification.HasBinaryRecord
    (coherentConditional leftPath) (coherentConditional rightPath) δ
  globalMaximum : ∀ δ, δ < 1 / 2 → ∀ m,
    oneFragmentFeasible (coherentConditional leftPath) (coherentConditional rightPath) δ m ↔ m ≤ 0
  leftProtocolComplete : LocalComplete localIdentity
  rightProtocolComplete : LocalComplete localIdentity
  protocolReturn : ∀ A : CMatrix Path Path,
    controlledMatrixOutput coherentEnvironment coherentBranch A =
      twoPartyAction localIdentity localIdentity A
  loccStatus : LOCCStatus
  loccIdentity : loccStatus = .identityLocalProtocol

theorem row3_coherent_identity : Nonempty CoherentRecord :=
  ⟨{ sourcePure := rfl
     unitary := coherentBranch_twoSided
     actualKets := coherentKet_density
     normalizedKets := coherentKet_normalized
     overlap := coherentKet_overlap
     gram := coherent_gram.trans coherent_uniform_phase_zero
     outputProduct := coherent_output_product
     entReturn := coherent_operation_sep
     spinMaximum := coherent_spin_maximum
     records := coherent_record_count
     noBinaryRecord := coherent_no_binary_record
     globalMaximum := coherent_global_maximum
     leftProtocolComplete := localIdentity_complete
     rightProtocolComplete := localIdentity_complete
     protocolReturn := coherent_protocol_return
     loccStatus := .identityLocalProtocol
     loccIdentity := rfl }⟩

structure MixedPauliRecord where
  sourceMixed : Matrix.trace (Classification.mixedEnvironment.matrix *
    Classification.mixedEnvironment.matrix) = (1 / 2 : ℂ)
  unitary : ∀ x, IsEncoding (Classification.pauliBranch x) ∧
    Classification.pauliBranch x * (Classification.pauliBranch x)ᴴ = 1
  gram : ControlledSchur.gram Classification.mixedEnvironment.matrix Classification.pauliBranch = 1
  allConditional : ∀ x, (Classification.pauliConditional x).matrix = Classification.mixedEnvironment.matrix
  output : mixedPauliOutput = (1 / 4 : ℝ) • (1 : CMatrix Path Path)
  entReturn : P598.SeparableOperation
    (ControlledSchur.gram Classification.mixedEnvironment.matrix Classification.pauliBranch)
  spinMaximum : IsGreatest (physicalSpinValues mixedPauliOutput) 0
  records : ∀ δ, δ < 1 / 2 → oneFragmentRedundancy
    (Classification.pauliConditional leftPath) (Classification.pauliConditional rightPath) δ = 0
  noBinaryRecord : ∀ δ, δ < 1 / 2 → ¬ Classification.HasBinaryRecord
    (Classification.pauliConditional leftPath) (Classification.pauliConditional rightPath) δ
  globalMaximum : ∀ δ, δ < 1 / 2 → ∀ m, oneFragmentFeasible
    (Classification.pauliConditional leftPath) (Classification.pauliConditional rightPath) δ m ↔ m ≤ 0
  leftProtocolComplete : LocalComplete localComputational
  rightProtocolComplete : LocalComplete localComputational
  protocolReturn : ∀ A : CMatrix Path Path,
    controlledMatrixOutput Classification.mixedEnvironment Classification.pauliBranch A =
      twoPartyAction localComputational localComputational A
  loccStatus : LOCCStatus
  loccComputational : loccStatus = .computationalLocalProtocol

theorem row4_mixed_pauli_dephasing : Nonempty MixedPauliRecord :=
  ⟨{ sourceMixed := Classification.mixedEnvironment_purity
     unitary := fun x => ⟨Classification.pauliBranch_isometry x,Classification.pauliBranch_coisometry x⟩
     gram := Classification.pauli_gram
     allConditional := Classification.pauliConditional_matrix
     output := mixedPauli_output.trans CHSH.rho_zero
     entReturn := mixedPauli_operation_sep
     spinMaximum := mixedPauli_spin_maximum
     records := mixedPauli_record_count
     noBinaryRecord := Classification.pauli_no_binary_records leftPath rightPath
     globalMaximum := mixedPauli_global_maximum
     leftProtocolComplete := localComputational_complete
     rightProtocolComplete := localComputational_complete
     protocolReturn := pauli_protocol_return
     loccStatus := .computationalLocalProtocol
     loccComputational := rfl }⟩

/-- Seven constructed OUTPUT objects at exactly the original frozen parameters.
This is Source only until Root checks this module, its bridges and all imports. -/
theorem seven_frozen_source_constructions :
    Nonempty (UniformRecord 1 (1/2) (1/100) 0 (1/8) (Real.sqrt 2) .ent .localBound) ∧
    Nonempty (UniformRecord 1 (4/5) (1/100) 0 (7/20) (8*Real.sqrt 2/5) .ent .violation) ∧
    Nonempty CoherentRecord ∧ Nonempty MixedPauliRecord ∧
    Nonempty (UniformRecord 11 (9/10) (1/100) 0 0 (2*Real.sqrt 2*(9/10)^11) .sep .localBound) ∧
    Nonempty (UniformRecord 11 (9/10) (1/20) 1 0 (2*Real.sqrt 2*(9/10)^11) .sep .localBound) ∧
    Nonempty (UniformRecord 22 (9/10) (1/20) 2 0 (2*Real.sqrt 2*(9/10)^22) .sep .localBound) :=
  ⟨row1_ent_no_spin_violation,row2_ent_spin_violation,row3_coherent_identity,
    row4_mixed_pauli_dephasing,row5_sep_strict_no_record,row6_sep_single_record,
    row7_sep_redundant_record⟩

end SixBirdsQGGR.Mediation.SevenWitnesses
