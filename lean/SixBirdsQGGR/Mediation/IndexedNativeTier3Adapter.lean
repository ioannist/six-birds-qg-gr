import SixBirdsQGGR.Mediation.ProcessEmbedding
import SixBirdsQGGR.Mediation.IndexedLocalProcess
import Mathlib.Logic.Equiv.Prod

/-! P2664 UNEXECUTED SOURCE. Model-facing native alphabet and physical
fragment-access applicability for the heterogeneous indexed local family.
The mediator remains M=(∀ k,F k), including empty K. Primitive operations,
their lab assignments and chronology are constructed from all-real local
phases and fragment isometries. No desired locality/branch/channel/dilation
field is assumed. Recovery/persistence are explicitly external premises on
independently computed Stage0 conditional states. No arbitrary-U synthesis,
official eligibility/R_delta, comparator, calibration or full-D2 claim.
Parent proof acceptance is separate from Root's pending object/import work.
-/

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter
open FixedMediatorWords IndexedLocalProcess ProcessEmbedding

universe v w z t
variable {K : Type v} [Fintype K] [DecidableEq K]
variable {F : K → Type w} [∀ k, Fintype (F k)] [∀ k, DecidableEq (F k)]

inductive Code where
  | a | b
  deriving DecidableEq

def schedule : List Code := [.a, .b]

def lab : Code → Lab
  | .a => .a
  | .b => .b

variable (θA θB : Qubit → ℝ) (W V : ∀ k, Qubit → CMatrix (F k) (F k))

/-- Literal local Qubit×M matrices; the untouched matter lab is not here. -/
def localOperation : Code → CMatrix (Qubit × (∀ k, F k)) (Qubit × (∀ k, F k))
  | .a => ControlledSchur.controlled (IndexedLocalProcess.branch θA W)
  | .b => ControlledSchur.controlled (IndexedLocalProcess.branch θB V)

theorem localOperation_valid
    (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))
    (c : Code) : IsEncoding (localOperation θA θB W V c) := by
  cases c
  · exact ControlledSchur.controlled_isometry _ (branch_isometry θA W hW)
  · exact ControlledSchur.controlled_isometry _ (branch_isometry θB V hV)

def alphabet (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b)) :
    NativeAlphabet Code (∀ k, F k) :=
  ⟨lab, localOperation θA θB W V, localOperation_valid θA θB W V hW hV⟩

def letter : Code → Letter (∀ k, F k)
  | .a => .ag (IndexedLocalProcess.branch θA W)
  | .b => .bg (IndexedLocalProcess.branch θB V)

variable (hW : ∀ k a, IsEncoding (W k a)) (hV : ∀ k b, IsEncoding (V k b))

theorem native_gate_dictionary (c : Code) :
    globalOperation (alphabet θA θB W V hW hV) c = gate (letter θA θB W V c) := by
  cases c <;> rfl

theorem native_gate_local (c : Code) :
    globalOperation (alphabet θA θB W V hW hV) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation θA θB W V c).submatrix agLayout agLayout ∨
    globalOperation (alphabet θA θB W V hW hV) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation θA θB W V c).submatrix bgLayout bgLayout :=
  globalOperation_local (alphabet θA θB W V hW hV) c

theorem native_circuit_dictionary :
    circuit (alphabet θA θB W V hW hV) schedule = wordMatrix (fixedWord θA θB W V) := by
  change (1 * globalOperation (alphabet θA θB W V hW hV) .b) *
      globalOperation (alphabet θA θB W V hW hV) .a =
    (1 * gate (.bg (IndexedLocalProcess.branch θB V))) *
      gate (.ag (IndexedLocalProcess.branch θA W))
  rw [native_gate_dictionary, native_gate_dictionary]
  rfl

theorem native_circuit_valid : IsEncoding (circuit (alphabet θA θB W V hW hV) schedule) :=
  circuit_valid (alphabet θA θB W V hW hV) schedule

/-- Independent Stage0 definition: actual original-M encoded conditional state. -/
def stage0Conditional (σ : Density (∀ k, F k)) (x : Path) : Density (∀ k, F k) :=
  σ.encode (IndexedLocalProcess.branch (localPhase θA θB) (localTable W V) x)
    (branch_isometry _ _ (localTable_valid W V hW hV) x)

theorem native_word_matrix (τ : Density (Whole (∀ k, F k))) :
    (nativeState (alphabet θA θB W V hW hV) schedule τ).matrix =
      (runDensity (fixedWord θA θB W V) (fixedWord_legal θA θB W V hW hV) τ).matrix := by
  change circuit (alphabet θA θB W V hW hV) schedule * τ.matrix *
    (circuit (alphabet θA θB W V hW hV) schedule)ᴴ = _
  rw [run_matrix, native_circuit_dictionary]

/-- All complex system/environment matrices on the SAME original mediator. -/
theorem native_full_state (R : CMatrix Path Path) (S : CMatrix (∀ k, F k) (∀ k, F k)) :
    circuit (alphabet θA θB W V hW hV) schedule * (R ⊗ₖ S) *
      (circuit (alphabet θA θB W V hW hV) schedule)ᴴ =
    ControlledSchur.controlled (IndexedLocalProcess.branch (localPhase θA θB) (localTable W V)) *
      (R ⊗ₖ S) *
      (ControlledSchur.controlled (IndexedLocalProcess.branch (localPhase θA θB) (localTable W V)))ᴴ := by
  rw [native_circuit_dictionary]
  exact all_matrix_full_state θA θB W V R S

theorem native_schur (R : CMatrix Path Path) (S : CMatrix (∀ k, F k) (∀ k, F k)) :
    partialTraceRight (circuit (alphabet θA θB W V hW hV) schedule * (R ⊗ₖ S) *
      (circuit (alphabet θA θB W V hW hV) schedule)ᴴ) =
    ControlledSchur.schur
      (ControlledSchur.gram S (IndexedLocalProcess.branch (localPhase θA θB) (localTable W V))) R := by
  rw [native_circuit_dictionary]
  exact all_matrix_schur_return θA θB W V R S

theorem native_channel (σ : Density (∀ k, F k)) (ρ : Density Path) :
    ((nativeState (alphabet θA θB W V hW hV) schedule (ρ.tensor σ)).marginalRight).matrix =
      ((IndexedLocalProcess.channel θA θB W V hW hV σ).apply ρ).matrix :=
  (congrArg partialTraceRight (native_word_matrix θA θB W V hW hV (ρ.tensor σ))).trans
    (IndexedLocalProcess.native_channel_return θA θB W V hW hV σ ρ)

/-- Correlated preparation retains the actual total trace, never a fictitious product. -/
theorem native_total_trace (σ : Density (∀ k, F k)) (ρ : Density Path) (x y : Path) :
    ((nativeState (alphabet θA θB W V hW hV) schedule (ρ.tensor σ)).marginalRight).matrix x y =
      (Complex.exp (((localPhase θA θB x - localPhase θA θB y : ℝ) : ℂ) * Complex.I) *
        Matrix.trace (σ.matrix * (FiniteTensor.matrix (fun k => V k y.2 * W k y.1))ᴴ *
          FiniteTensor.matrix (fun k => V k x.2 * W k x.1))) * ρ.matrix x y := by
  change partialTraceRight (nativeState (alphabet θA θB W V hW hV) schedule (ρ.tensor σ)).matrix x y = _
  rw [native_word_matrix]
  exact IndexedLocalProcess.native_total_trace_entry θA θB W V hW hV σ ρ x y

theorem native_product_complex (S : ∀ k, CMatrix (F k) (F k))
    (R : CMatrix Path Path) (x y : Path) :
    partialTraceRight (circuit (alphabet θA θB W V hW hV) schedule *
      (R ⊗ₖ FiniteTensor.matrix S) * (circuit (alphabet θA θB W V hW hV) schedule)ᴴ) x y =
      (Complex.exp (((localPhase θA θB x - localPhase θA θB y : ℝ) : ℂ) * Complex.I) *
        ∏ k, Matrix.trace (S k * (V k y.2 * W k y.1)ᴴ *
          (V k x.2 * W k x.1))) * R x y := by
  rw [native_circuit_dictionary]
  exact product_all_matrix_entry θA θB W V R S x y

theorem native_product_density (σ : ∀ k, Density (F k)) (ρ : Density Path) (x y : Path) :
    ((nativeState (alphabet θA θB W V hW hV) schedule
      (ρ.tensor (FiniteTensor.density σ))).marginalRight).matrix x y =
      (Complex.exp (((localPhase θA θB x - localPhase θA θB y : ℝ) : ℂ) * Complex.I) *
        ∏ k, Matrix.trace ((σ k).matrix * (V k y.2 * W k y.1)ᴴ *
          (V k x.2 * W k x.1))) * ρ.matrix x y := by
  change partialTraceRight (nativeState (alphabet θA θB W V hW hV) schedule
    (ρ.tensor (FiniteTensor.density σ))).matrix x y = _
  rw [native_word_matrix]
  exact product_native_entry θA θB W V hW hV σ ρ x y

/-- Prepared blocks of this very native circuit equal independent Stage0 states. -/
theorem native_conditional (σ : Density (∀ k, F k)) (x : Path) :
    pathBlock (nativeState (alphabet θA θB W V hW hV) schedule
      ((pathDensity x).tensor σ)).matrix x =
      (stage0Conditional θA θB W V hW hV σ x).matrix := by
  rw [native_word_matrix]
  exact (FixedMediatorWords.conditional_return (fixedWord θA θB W V)
    (fixedWord_legal θA θB W V hW hV) σ x).trans
      (same_table_conditional _ _ _
        (branch_isometry _ _ (localTable_valid W V hW hV))
        (fixedWord_table θA θB W V) σ x)

section PhysicalReadouts
variable {G : Type z} {H : Type t} {O : Type*}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [Fintype O]

theorem native_fragment_readout (D : FragmentReadout (∀ k, F k) G H O)
    (σ : Density (∀ k, F k)) (x : Path) (o : O) :
    D.probability (pathBlock (nativeState (alphabet θA θB W V hW hV) schedule
      ((pathDensity x).tensor σ)).matrix x) o =
      Classification.born (D.accessState (stage0Conditional θA θB W V hW hV σ x)) (D.effect o) :=
  congrArg (fun S : CMatrix (∀ k, F k) (∀ k, F k) => D.probability S o)
    (native_conditional θA θB W V hW hV σ x)

/-- Domain, fixed-readout persistence and recovery are external, visibly named premises. -/
theorem external_persistent_recovery (D : FragmentReadout (∀ k, F k) G H O)
    (future : KrausChannel (∀ k, F k)) (domain : CMatrix (∀ k, F k) (∀ k, F k) → Prop)
    (times : Finset ℕ) (σ : Density (∀ k, F k)) (label : Path → O) (δ : ℝ)
    (hin : ∀ x, domain (stage0Conditional θA θB W V hW hV σ x).matrix)
    (hp : Persists D future domain times)
    (hrecover : ∀ x, 1 - D.probability (stage0Conditional θA θB W V hW hV σ x).matrix (label x) ≤ δ)
    (n : ℕ) (hn : n ∈ times) (x : Path) :
    1 - D.probability ((krausMap future.operator)^[n]
      (pathBlock (nativeState (alphabet θA θB W V hW hV) schedule
        ((pathDensity x).tensor σ)).matrix x)) (label x) ≤ δ := by
  rw [native_conditional, hp n hn _ (hin x) (label x)]
  exact hrecover x
end PhysicalReadouts

/-- Actual complement carrier; no extra physical register is adjoined. -/
abbrev Rest (j : K) := ∀ k : {k : K // k ≠ j}, F k

def coordinateLayout (j : K) : (∀ k, F k) ≃ F j × Rest (F := F) j :=
  Equiv.piSplitAt j F

theorem coordinateLayout_apply (j : K) (m : ∀ k, F k) :
    coordinateLayout (F := F) j m = (m j, fun k : {k : K // k ≠ j} => m k.val) := rfl

/-- Physical j-coordinate access: tensor layout is constructed, not supplied. -/
def coordinateReadout {O : Type*} [Fintype O] (j : K)
    (access : KrausChannel (F j)) (effect : O → CMatrix (F j) (F j))
    (legal : Classification.LegalPOVM effect) :
    FragmentReadout (∀ k, F k) (F j) (Rest (F := F) j) O where
  layout := coordinateLayout j
  count := access.count
  access := access.operator
  complete := access.complete
  effect := effect
  legal := legal

theorem coordinate_addresses_disjoint (j k : K) (hjk : j ≠ k) :
    Disjoint ({j} : Finset K) {k} := Finset.disjoint_singleton.mpr hjk

theorem native_coordinate_readout {O : Type*} [Fintype O] (j : K)
    (access : KrausChannel (F j)) (effect : O → CMatrix (F j) (F j))
    (legal : Classification.LegalPOVM effect) (σ : Density (∀ k, F k)) (x : Path) (o : O) :
    (coordinateReadout j access effect legal).probability
      (pathBlock (nativeState (alphabet θA θB W V hW hV) schedule
        ((pathDensity x).tensor σ)).matrix x) o =
    Classification.born
      (access.apply (((stage0Conditional θA θB W V hW hV σ x).reindex
        (coordinateLayout j)).marginalRight)) (effect o) :=
  native_fragment_readout θA θB W V hW hV (coordinateReadout j access effect legal) σ x o

end SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter

#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.localOperation_valid
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_gate_dictionary
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_gate_local
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_circuit_valid
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_word_matrix
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_full_state
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_schur
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_channel
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_total_trace
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_product_complex
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_product_density
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_conditional
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_fragment_readout
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.external_persistent_recovery
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.coordinateLayout_apply
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.coordinate_addresses_disjoint
#print axioms SixBirdsQGGR.Mediation.IndexedNativeTier3Adapter.native_coordinate_readout

end
