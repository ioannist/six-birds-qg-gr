import SixBirdsQGGR.Mediation.ControlledSchur
import SixBirdsQGGR.Tensors.FiniteProduct
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! SOURCE CANDIDATE ONLY. Arbitrary finite heterogeneous mediator fragments
in the actual dependent product basis. The mediator density, branch isometry,
ordinary trace/product Gram dictionary and CPTP action are constructed.
P475 ControlledSchur remains an UNCOMPILED source dependency. No new object,
import acceptance, PPT/SEP/Helstrom theorem or physical capacity claim. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.IndexedFragments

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
  simp [mediator, FiniteTensor.density, FiniteTensor.matrix]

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

end SixBirdsQGGR.Mediation.IndexedFragments
