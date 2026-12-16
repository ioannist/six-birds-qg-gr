import SixBirdsQGGR.Mediation.ArbitraryBranchNativeSynthesis
import SixBirdsQGGR.Mediation.WeylNativeCnot
import SixBirdsQGGR.Mediation.NativeCarrierTransport
import Mathlib.Data.Fintype.EquivFin

/-! P2784 UNEXECUTED SOURCE. Reuse a proved native CNOT bridge, extend its
actual local alphabet by five base/root controls, and synthesize every unitary
four-branch table on the SAME original finite M. The conditional bridge helper
is separate from the final construction: the final theorem transports the actual
finite Weyl circuit and obtains the residual root from the independent root law.
Its only carrier condition is 2 <= card M. No qubit factor, extra mediator,
prepared state, direct AB opcode, target-table input field or phase restriction
is assumed. Genuine parent qualification and Root strict checking remain due;
external primitive admission, Tier3/comparators and full D2 are not asserted.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.ArbitraryNativeBridge
open FixedMediatorWords ProcessEmbedding
open NativeFullPreparationRecord (perm perm_entry)
open ArbitraryBranchNativeSynthesis
  (baseW baseV baseTable residual correction rootSwitch rootDaggerSwitch)

universe u v w
variable {M : Type u} {BridgeCode : Type v} [Fintype M] [DecidableEq M]

/-- Inherited local bridge operations and five actual local controls. -/
inductive Code (BridgeCode : Type v) where
  | bridge (c : BridgeCode)
  | ba | bb | rootA | rootB | rootBadj

def lab (A : NativeAlphabet BridgeCode M) : Code BridgeCode → Lab
  | .bridge c => A.lab c
  | .ba | .rootA => .a
  | .bb | .rootB | .rootBadj => .b

def localOperation (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (S : CMatrix M M) : Code BridgeCode → CMatrix (Qubit × M) (Qubit × M)
  | .bridge c => A.operation c
  | .ba => ControlledSchur.controlled (baseW U)
  | .bb => ControlledSchur.controlled (baseV U)
  | .rootA | .rootB => ControlledSchur.controlled (rootSwitch S)
  | .rootBadj => ControlledSchur.controlled (rootDaggerSwitch S)

theorem localOperation_valid (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S)
    (c : Code BridgeCode) : IsEncoding (localOperation A U S c) := by
  cases c with
  | bridge c => exact A.unitary c
  | ba =>
    exact ControlledSchur.controlled_isometry _ (ArbitraryBranchNativeSynthesis.baseW_valid U hU)
  | bb =>
    exact ControlledSchur.controlled_isometry _ (ArbitraryBranchNativeSynthesis.baseV_valid U hU)
  | rootA =>
    exact ControlledSchur.controlled_isometry _ (ArbitraryBranchNativeSynthesis.rootSwitch_valid S hS)
  | rootB =>
    exact ControlledSchur.controlled_isometry _ (ArbitraryBranchNativeSynthesis.rootSwitch_valid S hS)
  | rootBadj =>
    exact ControlledSchur.controlled_isometry _ (ArbitraryBranchNativeSynthesis.rootDaggerSwitch_valid S hS)

def alphabet (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) :
    NativeAlphabet (Code BridgeCode) M :=
  ⟨lab A, localOperation A U S, localOperation_valid A U hU S hS⟩

theorem primitive_local (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S)
    (c : Code BridgeCode) :
    globalOperation (alphabet A U hU S hS) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation A U S c).submatrix agLayout agLayout ∨
    globalOperation (alphabet A U hU S hS) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ localOperation A U S c).submatrix bgLayout bgLayout :=
  globalOperation_local (alphabet A U hU S hS) c

theorem primitive_valid (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S)
    (c : Code BridgeCode) : IsEncoding (globalOperation (alphabet A U hU S hS) c) :=
  globalOperation_valid (alphabet A U hU S hS) c

theorem bridge_global_dictionary (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) (c : BridgeCode) :
    globalOperation (alphabet A U hU S hS) (.bridge c) = globalOperation A c := rfl

theorem map_bridge_circuit (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) (s : List BridgeCode) :
    circuit (alphabet A U hU S hS) (s.map Code.bridge) = circuit A s := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    change circuit (alphabet A U hU S hS) (s.map Code.bridge) *
      globalOperation (alphabet A U hU S hS) (.bridge c) = circuit A s * globalOperation A c
    rw [ih, bridge_global_dictionary]

def baseSchedule : List (Code BridgeCode) := [.ba,.bb]
def correctionSchedule (s : List BridgeCode) : List (Code BridgeCode) :=
  [.rootB] ++ s.map Code.bridge ++ [.rootBadj] ++ s.map Code.bridge ++ [.rootA]
def fullSchedule (s : List BridgeCode) : List (Code BridgeCode) := baseSchedule ++ correctionSchedule s

theorem fullSchedule_length (s : List BridgeCode) : (fullSchedule s).length = 5 + 2 * s.length := by
  simp [fullSchedule, baseSchedule, correctionSchedule] <;> omega

theorem circuit_append {C : Type*} (A : NativeAlphabet C M) (s t : List C) :
    circuit A (s ++ t) = circuit A t * circuit A s := by
  induction s with
  | nil =>
    change circuit A t = circuit A t * 1
    exact (Matrix.mul_one _).symm
  | cons c s ih =>
    change circuit A (s ++ t) * globalOperation A c = circuit A t * (circuit A s * globalOperation A c)
    rw [ih, Matrix.mul_assoc]

theorem circuit_single {C : Type*} (A : NativeAlphabet C M) (c : C) :
    circuit A [c] = globalOperation A c := by
  change (1 : CMatrix (Whole M) (Whole M)) * globalOperation A c = _
  exact Matrix.one_mul _

theorem ba_dictionary (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) :
    globalOperation (alphabet A U hU S hS) .ba =
      ControlledSchur.controlled (fun x : Path => baseW U x.1) := ag_dictionary (baseW U)

theorem bb_dictionary (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) :
    globalOperation (alphabet A U hU S hS) .bb =
      ControlledSchur.controlled (fun x : Path => baseV U x.2) := bg_dictionary (baseV U)

theorem rootA_dictionary (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) :
    globalOperation (alphabet A U hU S hS) .rootA =
      ControlledSchur.controlled (fun x : Path => rootSwitch S x.1) := ag_dictionary (rootSwitch S)

theorem rootB_dictionary (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) :
    globalOperation (alphabet A U hU S hS) .rootB =
      ControlledSchur.controlled (fun x : Path => rootSwitch S x.2) := bg_dictionary (rootSwitch S)

theorem rootBadj_dictionary (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) :
    globalOperation (alphabet A U hU S hS) .rootBadj =
      ControlledSchur.controlled (fun x : Path => rootDaggerSwitch S x.2) := bg_dictionary (rootDaggerSwitch S)

/-- Identify the analytic CNOT convention with the checked generic permutation. -/
theorem cnot_tensor_dictionary :
    PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M) =
      perm (ArbitraryBranchNativeSynthesis.abPermutation (M := M)) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  rw [Matrix.kroneckerMap_apply, PhaseToCnot.CNOT_entry, perm_entry]
  change ((if (a,b) = (c, if c=0 then d else PhaseToCnot.flip d) then (1 : ℂ) else 0) *
    (if m=n then 1 else 0)) =
      if ((a,b),m) = ((c,NativeFullPreparationRecord.xor c d),n) then 1 else 0
  delta PhaseToCnot.flip NativeFullPreparationRecord.xor
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    by_cases hmn : m=n <;> norm_num [hmn, Prod.mk.injEq]

theorem base_dictionary (A : NativeAlphabet BridgeCode M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) :
    circuit (alphabet A U hU S hS) baseSchedule = ControlledSchur.controlled (baseTable U) := by
  change (1 * globalOperation (alphabet A U hU S hS) .bb) *
    globalOperation (alphabet A U hU S hS) .ba = _
  rw [Matrix.one_mul, ba_dictionary, bb_dictionary]
  exact ControlledSchur.controlled_mul _ _

theorem correction_native_product (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) :
    circuit (alphabet A U hU S hS) (correctionSchedule s) =
      globalOperation (alphabet A U hU S hS) .rootA * circuit A s *
        globalOperation (alphabet A U hU S hS) .rootBadj * circuit A s *
          globalOperation (alphabet A U hU S hS) .rootB := by
  simp only [correctionSchedule, circuit_append, circuit_single, map_bridge_circuit, Matrix.mul_assoc]

/-- Conditional composition only. The final theorem below constructs hBridge. -/
theorem correction_dictionary (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U) :
    circuit (alphabet A U hU S hS) (correctionSchedule s) =
      ControlledSchur.controlled (correction (residual U)) := by
  rw [correction_native_product, rootA_dictionary, rootBadj_dictionary, rootB_dictionary,
    hBridge, cnot_tensor_dictionary]
  calc
    _ = ControlledSchur.controlled (fun x : Path => rootSwitch S x.1) *
      (perm (ArbitraryBranchNativeSynthesis.abPermutation (M := M)) *
        ControlledSchur.controlled (fun x : Path => rootDaggerSwitch S x.2) *
          perm (ArbitraryBranchNativeSynthesis.abPermutation (M := M))) *
            ControlledSchur.controlled (fun x : Path => rootSwitch S x.2) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [ArbitraryBranchNativeSynthesis.ab_controlled_conjugation,
        ControlledSchur.controlled_mul, ControlledSchur.controlled_mul]
      apply congrArg ControlledSchur.controlled
      funext x
      rcases x with ⟨a,b⟩
      exact ArbitraryBranchNativeSynthesis.root_toffoli_branch _ S hS hSq a b

theorem circuit_dictionary (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U) :
    circuit (alphabet A U hU S hS) (fullSchedule s) = ControlledSchur.controlled U := by
  rw [fullSchedule, circuit_append, correction_dictionary A s hBridge U hU S hS hSq,
    base_dictionary, ControlledSchur.controlled_mul]
  apply congrArg ControlledSchur.controlled
  funext x
  exact ArbitraryBranchNativeSynthesis.residual_corrects U hU x

theorem all_joint_matrix_return (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U)
    (T : CMatrix (Whole M) (Whole M)) :
    circuit (alphabet A U hU S hS) (fullSchedule s) * T *
      (circuit (alphabet A U hU S hS) (fullSchedule s))ᴴ =
        ControlledSchur.controlled U * T * (ControlledSchur.controlled U)ᴴ := by
  rw [circuit_dictionary A s hBridge U hU S hS hSq]

theorem all_matrix_schur_return (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U)
    (R : CMatrix Path Path) (B : CMatrix M M) :
    partialTraceRight (circuit (alphabet A U hU S hS) (fullSchedule s) * (R ⊗ₖ B) *
      (circuit (alphabet A U hU S hS) (fullSchedule s))ᴴ) =
        ControlledSchur.schur (ControlledSchur.gram B U) R := by
  rw [circuit_dictionary A s hBridge U hU S hS hSq]
  exact ControlledSchur.partial_trace_schur _ _ _

theorem native_joint_return (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U)
    (tau : Density (Whole M)) :
    (nativeState (alphabet A U hU S hS) (fullSchedule s) tau).matrix =
      ControlledSchur.controlled U * tau.matrix * (ControlledSchur.controlled U)ᴴ :=
  all_joint_matrix_return A s hBridge U hU S hS hSq tau.matrix

theorem native_density_return (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U)
    (rho : Density Path) (sigma : Density M) :
    ((nativeState (alphabet A U hU S hS) (fullSchedule s) (rho.tensor sigma)).marginalRight).matrix =
      (ControlledSchur.dilationDensity sigma U hU rho).matrix :=
  congrArg partialTraceRight
    (all_joint_matrix_return A s hBridge U hU S hS hSq (rho.matrix ⊗ₖ sigma.matrix))

theorem native_channel_return (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U)
    (rho : Density Path) (sigma : Density M) :
    ((nativeState (alphabet A U hU S hS) (fullSchedule s) (rho.tensor sigma)).marginalRight).matrix =
      ((ControlledSchur.channel sigma U hU).apply rho).matrix := by
  rw [native_density_return A s hBridge U hU S hS hSq]
  exact (ControlledSchur.channel_density_matrix sigma U hU rho).symm

theorem native_conditional_return (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U)
    (sigma : Density M) (x : Path) :
    pathBlock (nativeState (alphabet A U hU S hS) (fullSchedule s)
      ((pathDensity x).tensor sigma)).matrix x = (sigma.encode (U x) (hU x)).matrix := by
  change pathBlock (circuit (alphabet A U hU S hS) (fullSchedule s) *
    ((pathDensity x).matrix ⊗ₖ sigma.matrix) *
      (circuit (alphabet A U hU S hS) (fullSchedule s))ᴴ) x = _
  rw [circuit_dictionary A s hBridge U hU S hS hSq]
  ext m n
  change (ControlledSchur.controlled U * ((pathDensity x).matrix ⊗ₖ sigma.matrix) *
    (ControlledSchur.controlled U)ᴴ) (x,m) (x,n) = _
  rw [ControlledSchur.controlled_conjugation_entry]
  change ((if x=x then (1 : ℂ) else 0) * star (if x=x then (1 : ℂ) else 0)) *
    (U x * sigma.matrix * (U x)ᴴ) m n = (U x * sigma.matrix * (U x)ᴴ) m n
  simp only [if_pos rfl, ite_true, star_one, one_mul]

theorem every_original_effect (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U)
    (sigma : Density M) (x : Path) (E : CMatrix M M) :
    (Matrix.trace (E * pathBlock (nativeState (alphabet A U hU S hS) (fullSchedule s)
      ((pathDensity x).tensor sigma)).matrix x)).re =
        Classification.born (sigma.encode (U x) (hU x)) E :=
  congrArg (fun T : CMatrix M M => (Matrix.trace (E*T)).re)
    (native_conditional_return A s hBridge U hU S hS hSq sigma x)

theorem same_original_POVM (A : NativeAlphabet BridgeCode M) (s : List BridgeCode)
    (hBridge : circuit A s = PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M))
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (S : CMatrix M M) (hS : IsEncoding S) (hSq : S*S = residual U)
    {O : Type w} [Fintype O] (sigma : Density M) (E : O → CMatrix M M)
    (hE : Classification.LegalPOVM E) :
    Classification.LegalPOVM E ∧ ∀ x o,
      (Matrix.trace (E o * pathBlock (nativeState (alphabet A U hU S hS) (fullSchedule s)
        ((pathDensity x).tensor sigma)).matrix x)).re =
          Classification.born (sigma.encode (U x) (hU x)) (E o) :=
  ⟨hE, fun x o => every_original_effect A s hBridge U hU S hS hSq sigma x (E o)⟩

/-- Actual pullback of the Fin(card M) Weyl alphabet to the SAME M. -/
def finiteBridgeAlphabet (hM : 2 ≤ Fintype.card M) : NativeAlphabet WeylNativeCnot.Code M :=
  NativeCarrierTransport.alphabet (Fintype.equivFin M)
    (WeylNativeCnot.alphabet (Fintype.card M) hM)

def finiteBridgeSchedule (K : Type*) [Fintype K] : List WeylNativeCnot.Code :=
  WeylNativeCnot.schedule (Fintype.card K)

theorem finiteBridge_dictionary (hM : 2 ≤ Fintype.card M) :
    circuit (finiteBridgeAlphabet hM) (finiteBridgeSchedule M) =
      PhaseToCnot.CNOT ⊗ₖ (1 : CMatrix M M) := by
  change circuit (NativeCarrierTransport.alphabet (Fintype.equivFin M)
    (WeylNativeCnot.alphabet (Fintype.card M) hM)) (WeylNativeCnot.schedule (Fintype.card M)) = _
  rw [NativeCarrierTransport.circuit_dictionary,
    WeylNativeCnot.circuit_dictionary (Fintype.card M) hM,
    NativeCarrierTransport.tensor_identity_dictionary]

def finiteAlphabet (hM : 2 ≤ Fintype.card M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (S : CMatrix M M) (hS : IsEncoding S) :
    NativeAlphabet (Code WeylNativeCnot.Code) M := alphabet (finiteBridgeAlphabet hM) U hU S hS

def finiteSchedule (K : Type*) [Fintype K] : List (Code WeylNativeCnot.Code) :=
  fullSchedule (finiteBridgeSchedule K)

theorem finiteSchedule_length : (finiteSchedule M).length = 16 * (Fintype.card M / 2) + 15 := by
  change (fullSchedule (finiteBridgeSchedule M)).length = _
  rw [fullSchedule_length]
  change 5 + 2 * (WeylNativeCnot.schedule (Fintype.card M)).length = _
  rw [WeylNativeCnot.schedule_length]
  omega

/-- A single fully constructed native process serves every input/readout.
The only target data are the arbitrary unitary table and a nontrivial finite M.
Neither bridge equality nor root existence/square is supplied by the caller. -/
theorem exists_native_realizer (hM : 2 ≤ Fintype.card M) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) :
    ∃ (S : CMatrix M M) (hS : IsEncoding S), S*S = residual U ∧
      circuit (finiteAlphabet hM U hU S hS) (finiteSchedule M) = ControlledSchur.controlled U ∧
      (∀ T : CMatrix (Whole M) (Whole M),
        circuit (finiteAlphabet hM U hU S hS) (finiteSchedule M) * T *
          (circuit (finiteAlphabet hM U hU S hS) (finiteSchedule M))ᴴ =
            ControlledSchur.controlled U * T * (ControlledSchur.controlled U)ᴴ) ∧
      (∀ (R : CMatrix Path Path) (B : CMatrix M M),
        partialTraceRight (circuit (finiteAlphabet hM U hU S hS) (finiteSchedule M) * (R ⊗ₖ B) *
          (circuit (finiteAlphabet hM U hU S hS) (finiteSchedule M))ᴴ) =
            ControlledSchur.schur (ControlledSchur.gram B U) R) ∧
      (∀ tau : Density (Whole M),
        (nativeState (finiteAlphabet hM U hU S hS) (finiteSchedule M) tau).matrix =
          ControlledSchur.controlled U * tau.matrix * (ControlledSchur.controlled U)ᴴ) ∧
      (∀ (rho : Density Path) (sigma : Density M),
        ((nativeState (finiteAlphabet hM U hU S hS) (finiteSchedule M) (rho.tensor sigma)).marginalRight).matrix =
          (ControlledSchur.dilationDensity sigma U hU rho).matrix ∧
        ((nativeState (finiteAlphabet hM U hU S hS) (finiteSchedule M) (rho.tensor sigma)).marginalRight).matrix =
          ((ControlledSchur.channel sigma U hU).apply rho).matrix) ∧
      (∀ (sigma : Density M) (x : Path),
        pathBlock (nativeState (finiteAlphabet hM U hU S hS) (finiteSchedule M)
          ((pathDensity x).tensor sigma)).matrix x = (sigma.encode (U x) (hU x)).matrix) ∧
      (∀ (sigma : Density M) (x : Path) (E : CMatrix M M),
        (Matrix.trace (E * pathBlock (nativeState (finiteAlphabet hM U hU S hS) (finiteSchedule M)
          ((pathDensity x).tensor sigma)).matrix x)).re =
            Classification.born (sigma.encode (U x) (hU x)) E) ∧
      (∀ {O : Type w} [Fintype O] (sigma : Density M) (E : O → CMatrix M M)
        (hE : Classification.LegalPOVM E),
        Classification.LegalPOVM E ∧ ∀ x o,
          (Matrix.trace (E o * pathBlock (nativeState (finiteAlphabet hM U hU S hS) (finiteSchedule M)
            ((pathDensity x).tensor sigma)).matrix x)).re =
              Classification.born (sigma.encode (U x) (hU x)) (E o)) := by
  obtain ⟨S,hS,hSq⟩ := UnitarySquareRoot.exists_unitary_sqrt (residual U)
    (ArbitraryBranchNativeSynthesis.residual_valid U hU)
  have hBridge := finiteBridge_dictionary hM
  refine ⟨S,hS,hSq,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact circuit_dictionary _ _ hBridge U hU S hS hSq
  · exact all_joint_matrix_return _ _ hBridge U hU S hS hSq
  · exact all_matrix_schur_return _ _ hBridge U hU S hS hSq
  · exact native_joint_return _ _ hBridge U hU S hS hSq
  · intro rho sigma
    exact ⟨native_density_return _ _ hBridge U hU S hS hSq rho sigma,
      native_channel_return _ _ hBridge U hU S hS hSq rho sigma⟩
  · exact native_conditional_return _ _ hBridge U hU S hS hSq
  · exact every_original_effect _ _ hBridge U hU S hS hSq
  · intro O inst sigma E hE
    exact same_original_POVM _ _ hBridge U hU S hS hSq sigma E hE

end SixBirdsQGGR.Mediation.ArbitraryNativeBridge

#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.localOperation_valid
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.primitive_local
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.primitive_valid
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.map_bridge_circuit
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.fullSchedule_length
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.cnot_tensor_dictionary
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.base_dictionary
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.correction_native_product
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.correction_dictionary
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.all_joint_matrix_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.all_matrix_schur_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.native_joint_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.native_density_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.native_channel_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.native_conditional_return
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.every_original_effect
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.same_original_POVM
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.finiteBridge_dictionary
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.finiteSchedule_length
#print axioms SixBirdsQGGR.Mediation.ArbitraryNativeBridge.exists_native_realizer
end
