import SixBirdsQGGR.Mediation.FixedMediatorWords
import SixBirdsQGGR.Tensors.FiniteProduct
import Mathlib.Analysis.Complex.Exponential

/-! P2643 UNEXECUTED SOURCE. New-owner reconstruction of the finite
heterogeneous indexed applicability family on the SAME original M=(∀ k,F k).
Arbitrary finite K, including empty; arbitrary real local phases, fragment
isometries and fragment densities. The chronological word is AG then BG.
All-complex R,S return and correlated whole-M density use the actual total
trace. A product-fragment preparation separately gives the product-of-traces
formula. No IndexedFragments import/object/ABI is used or restored. No claim
of import qualification, arbitrary global-branch synthesis, Tier3, R_delta,
comparator applicability or full original D2 completion is made. -/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.IndexedLocalProcess
open FixedMediatorWords

universe u v w
variable {X : Type u} [Fintype X] [DecidableEq X]
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

/-- Literal real-angle exponential, with the source phase convention. -/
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

theorem phase_add_reversed (a b : ℝ) : phase (a + b) = phase b * phase a := by
  unfold phase
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

def bareBranch (U : ∀ k, X → CMatrix (F k) (F k)) :
    X → CMatrix (∀ k, F k) (∀ k, F k) :=
  fun x => FiniteTensor.matrix (fun k => U k x)

/-- Actual indexed product operator multiplied by the literal phase. -/
def branch (θ : X → ℝ) (U : ∀ k, X → CMatrix (F k) (F k)) :
    X → CMatrix (∀ k, F k) (∀ k, F k) :=
  ControlledSchur.phased (fun x => phase (θ x)) (bareBranch U)

theorem branch_isometry (θ : X → ℝ) (U : ∀ k, X → CMatrix (F k) (F k))
    (hU : ∀ k x, IsEncoding (U k x)) : ∀ x, IsEncoding (branch θ U x) :=
  ControlledSchur.phased_isometry (fun x => phase (θ x)) (bareBranch U)
    (fun x => phase_unit (θ x))
    (fun x => FiniteTensor.matrix_isometry (fun k => U k x) (fun k => hU k x))

/-- Correlated or arbitrary S: no product-preparation premise is used. -/
theorem total_gram_formula (S : CMatrix (∀ k, F k) (∀ k, F k))
    (θ : X → ℝ) (U : ∀ k, X → CMatrix (F k) (F k)) (x y : X) :
    ControlledSchur.gram S (branch θ U) x y =
      Complex.exp (((θ x - θ y : ℝ) : ℂ) * Complex.I) *
        Matrix.trace (S * (FiniteTensor.matrix (fun k => U k y))ᴴ *
          FiniteTensor.matrix (fun k => U k x)) := by
  change ControlledSchur.gram S
    (ControlledSchur.phased (fun x => phase (θ x)) (bareBranch U)) x y = _
  rw [ControlledSchur.gram_phased, phase_relative]
  rfl

theorem bare_gram_product (S : ∀ k, CMatrix (F k) (F k))
    (U : ∀ k, X → CMatrix (F k) (F k)) (x y : X) :
    ControlledSchur.gram (FiniteTensor.matrix S) (bareBranch U) x y =
      ∏ k, Matrix.trace (S k * (U k y)ᴴ * U k x) := by
  unfold ControlledSchur.gram bareBranch
  rw [← FiniteTensor.matrix_conjTranspose, ← FiniteTensor.matrix_mul,
    ← FiniteTensor.matrix_mul, FiniteTensor.trace_matrix]

/-- Product formula is derived from total trace, even for complex S_k. -/
theorem product_gram_formula (S : ∀ k, CMatrix (F k) (F k))
    (θ : X → ℝ) (U : ∀ k, X → CMatrix (F k) (F k)) (x y : X) :
    ControlledSchur.gram (FiniteTensor.matrix S) (branch θ U) x y =
      Complex.exp (((θ x - θ y : ℝ) : ℂ) * Complex.I) *
        ∏ k, Matrix.trace (S k * (U k y)ᴴ * U k x) := by
  change ControlledSchur.gram (FiniteTensor.matrix S)
    (ControlledSchur.phased (fun x => phase (θ x)) (bareBranch U)) x y = _
  rw [ControlledSchur.gram_phased, phase_relative, bare_gram_product]
  rfl

def localPhase (θA θB : Qubit → ℝ) (x : Path) : ℝ := θA x.1 + θB x.2

def localTable (W V : ∀ k, Qubit → CMatrix (F k) (F k)) (k : K) (x : Path) :=
  V k x.2 * W k x.1

def fixedWord (θA θB : Qubit → ℝ) (W V : ∀ k, Qubit → CMatrix (F k) (F k)) :
    List (Letter (∀ k, F k)) :=
  [.ag (branch θA W), .bg (branch θB V)]

theorem original_branch_factorization (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k)) (a b : Qubit) :
    branch (localPhase θA θB) (localTable W V) (a,b) =
      branch θB V b * branch θA W a := by
  change phase (θA a + θB b) • FiniteTensor.matrix (fun k => V k b * W k a) =
    (phase (θB b) • FiniteTensor.matrix (fun k => V k b)) *
      (phase (θA a) • FiniteTensor.matrix (fun k => W k a))
  rw [FiniteTensor.matrix_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    phase_add_reversed]

theorem fixedWord_table (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k)) :
    wordBranch (fixedWord θA θB W V) = branch (localPhase θA θB) (localTable W V) :=
  factors_give_fixed_M _ _ _ (original_branch_factorization θA θB W V)

theorem fixedWord_legal (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b)) :
    LegalWord (fixedWord θA θB W V) := by
  intro l hl
  simp only [fixedWord, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact branch_isometry θA W hW
  · exact branch_isometry θB V hV

theorem localTable_valid (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))
    (k : K) (x : Path) : IsEncoding (localTable W V k x) :=
  encoding_mul _ _ (hV k x.2) (hW k x.1)

/-- Actual spectator-identity local gates, without an isLocal input field. -/
theorem fixedWord_gate_local (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (l : Letter (∀ k, F k)) (_hl : l ∈ fixedWord θA θB W V) :
    (∃ T : CMatrix (Qubit × (∀ k, F k)) (Qubit × (∀ k, F k)),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix agLayout agLayout) ∨
    (∃ T : CMatrix (Qubit × (∀ k, F k)) (Qubit × (∀ k, F k)),
      gate l = ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix bgLayout bgLayout) := gate_local l

/-- Full original-M state return for EVERY complex R,S, with no unitary premise. -/
theorem all_matrix_full_state (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k)) (R : CMatrix Path Path)
    (S : CMatrix (∀ k, F k) (∀ k, F k)) :
    evolved (fixedWord θA θB W V) R S =
      ControlledSchur.controlled (branch (localPhase θA θB) (localTable W V)) *
        (R ⊗ₖ S) *
      (ControlledSchur.controlled (branch (localPhase θA θB) (localTable W V)))ᴴ := by
  rw [full_return, fixedWord_table]

theorem all_matrix_schur_return (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k)) (R : CMatrix Path Path)
    (S : CMatrix (∀ k, F k) (∀ k, F k)) :
    partialTraceRight (evolved (fixedWord θA θB W V) R S) =
      ControlledSchur.schur
        (ControlledSchur.gram S (branch (localPhase θA θB) (localTable W V))) R := by
  rw [schur_return, fixedWord_table]

theorem all_matrix_total_trace_entry (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k)) (R : CMatrix Path Path)
    (S : CMatrix (∀ k, F k) (∀ k, F k)) (x y : Path) :
    partialTraceRight (evolved (fixedWord θA θB W V) R S) x y =
      (Complex.exp (((localPhase θA θB x - localPhase θA θB y : ℝ) : ℂ) * Complex.I) *
        Matrix.trace (S * (FiniteTensor.matrix (fun k => V k y.2 * W k y.1))ᴴ *
          FiniteTensor.matrix (fun k => V k x.2 * W k x.1))) * R x y := by
  rw [all_matrix_schur_return]
  change ControlledSchur.gram S (branch (localPhase θA θB) (localTable W V)) x y * R x y = _
  rw [total_gram_formula]
  rfl

/-- Arbitrary correlated whole-M density; the RHS retains its ACTUAL total trace. -/
theorem native_total_trace_entry (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))
    (σ : Density (∀ k, F k)) (ρ : Density Path) (x y : Path) :
    ((runDensity (fixedWord θA θB W V) (fixedWord_legal θA θB W V hW hV)
      (ρ.tensor σ)).marginalRight).matrix x y =
      (Complex.exp (((localPhase θA θB x - localPhase θA θB y : ℝ) : ℂ) * Complex.I) *
        Matrix.trace (σ.matrix * (FiniteTensor.matrix (fun k => V k y.2 * W k y.1))ᴴ *
          FiniteTensor.matrix (fun k => V k x.2 * W k x.1))) * ρ.matrix x y := by
  change partialTraceRight (runDensity (fixedWord θA θB W V)
    (fixedWord_legal θA θB W V hW hV) (ρ.tensor σ)).matrix x y = _
  rw [run_matrix]
  exact all_matrix_total_trace_entry θA θB W V ρ.matrix σ.matrix x y

/-- Actual finite Kraus data, constructed from the supplied whole-M density. -/
def channel (θA θB : Qubit → ℝ) (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))
    (σ : Density (∀ k, F k)) : KrausChannel Path :=
  ControlledSchur.channel σ (branch (localPhase θA θB) (localTable W V))
    (branch_isometry _ _ (localTable_valid W V hW hV))

theorem channel_all_matrix_return (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))
    (σ : Density (∀ k, F k)) (R : CMatrix Path Path) :
    krausMap (channel θA θB W V hW hV σ).operator R =
      partialTraceRight (evolved (fixedWord θA θB W V) R σ.matrix) := by
  rw [all_matrix_schur_return]
  exact ControlledSchur.channel_on_all_matrices σ _ _ R

theorem native_channel_return (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))
    (σ : Density (∀ k, F k)) (ρ : Density Path) :
    ((runDensity (fixedWord θA θB W V) (fixedWord_legal θA θB W V hW hV)
      (ρ.tensor σ)).marginalRight).matrix =
      ((channel θA θB W V hW hV σ).apply ρ).matrix := by
  change partialTraceRight (runDensity (fixedWord θA θB W V)
    (fixedWord_legal θA θB W V hW hV) (ρ.tensor σ)).matrix =
      krausMap (channel θA θB W V hW hV σ).operator ρ.matrix
  rw [run_matrix]
  exact (channel_all_matrix_return θA θB W V hW hV σ ρ.matrix).symm

/-- Product trace formula on all complex system/fragment matrices. -/
theorem product_all_matrix_entry (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k)) (R : CMatrix Path Path)
    (S : ∀ k, CMatrix (F k) (F k)) (x y : Path) :
    partialTraceRight (evolved (fixedWord θA θB W V) R (FiniteTensor.matrix S)) x y =
      (Complex.exp (((localPhase θA θB x - localPhase θA θB y : ℝ) : ℂ) * Complex.I) *
        ∏ k, Matrix.trace (S k * (V k y.2 * W k y.1)ᴴ *
          (V k x.2 * W k x.1))) * R x y := by
  rw [all_matrix_schur_return]
  change ControlledSchur.gram (FiniteTensor.matrix S)
    (branch (localPhase θA θB) (localTable W V)) x y * R x y = _
  rw [product_gram_formula]
  rfl

theorem product_kraus_entry (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))
    (σ : ∀ k, Density (F k)) (R : CMatrix Path Path) (x y : Path) :
    krausMap (channel θA θB W V hW hV (FiniteTensor.density σ)).operator R x y =
      (Complex.exp (((localPhase θA θB x - localPhase θA θB y : ℝ) : ℂ) * Complex.I) *
        ∏ k, Matrix.trace ((σ k).matrix * (V k y.2 * W k y.1)ᴴ *
          (V k x.2 * W k x.1))) * R x y := by
  rw [channel_all_matrix_return]
  exact product_all_matrix_entry θA θB W V R (fun k => (σ k).matrix) x y

theorem product_native_entry (θA θB : Qubit → ℝ)
    (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))
    (σ : ∀ k, Density (F k)) (ρ : Density Path) (x y : Path) :
    ((runDensity (fixedWord θA θB W V) (fixedWord_legal θA θB W V hW hV)
      (ρ.tensor (FiniteTensor.density σ))).marginalRight).matrix x y =
      (Complex.exp (((localPhase θA θB x - localPhase θA θB y : ℝ) : ℂ) * Complex.I) *
        ∏ k, Matrix.trace ((σ k).matrix * (V k y.2 * W k y.1)ᴴ *
          (V k x.2 * W k x.1))) * ρ.matrix x y := by
  rw [native_channel_return]
  exact product_kraus_entry θA θB W V hW hV σ ρ.matrix x y

/-- Same declared whole-M effects; no new record access is granted. -/
theorem whole_mediator_POVM_return {O : Type*} [Fintype O]
    (θA θB : Qubit → ℝ) (W V : ∀ k, Qubit → CMatrix (F k) (F k))
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))
    (σ : Density (∀ k, F k)) (E : O → CMatrix (∀ k, F k) (∀ k, F k))
    (hE : Classification.LegalPOVM E) :
    Classification.LegalPOVM E ∧ ∀ x o,
      Classification.born (conditional (fixedWord θA θB W V)
        (fixedWord_legal θA θB W V hW hV) σ x) (E o) =
      Classification.born (σ.encode (branch (localPhase θA θB) (localTable W V) x)
        (branch_isometry _ _ (localTable_valid W V hW hV) x)) (E o) :=
  same_original_POVM _ (fixedWord_legal θA θB W V hW hV) _
    (branch_isometry _ _ (localTable_valid W V hW hV))
    (fixedWord_table θA θB W V) σ E hE

end SixBirdsQGGR.Mediation.IndexedLocalProcess

#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.branch_isometry
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.total_gram_formula
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.product_gram_formula
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.original_branch_factorization
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.fixedWord_table
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.fixedWord_legal
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.fixedWord_gate_local
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.all_matrix_full_state
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.all_matrix_schur_return
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.all_matrix_total_trace_entry
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.native_total_trace_entry
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.channel_all_matrix_return
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.native_channel_return
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.product_all_matrix_entry
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.product_kraus_entry
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.product_native_entry
#print axioms SixBirdsQGGR.Mediation.IndexedLocalProcess.whole_mediator_POVM_return

end
