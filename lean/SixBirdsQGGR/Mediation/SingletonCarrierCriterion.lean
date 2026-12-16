import SixBirdsQGGR.Mediation.ScalarTableCriterion
import SixBirdsQGGR.Mediation.NativeCarrierTransport
import Mathlib.Data.Fintype.EquivFin

/-! P2813 UNEXECUTED SOURCE. Classify scalar-table native realizability on
every SAME original finite M with card M=1. An actual equivalence transports
the arbitrary native circuit, its original preparation and ordinary partial
trace to Fin1 for necessity. Sufficiency constructs two actual gates directly
on M. The final criterion residual U=I is coordinate-free. No selected blank
state, extra register, target-return field, adaptive/instrument/infinite-word
extension or full original D2 completion is asserted. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.SingletonCarrierCriterion
open FixedMediatorWords ProcessEmbedding

universe u v w
variable {M : Type u} {N : Type v} {Code : Type w}
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]

def coordinates (hM : Fintype.card M = 1) : M ≃ Fin 1 :=
  (Fintype.equivFin M).trans (finCongr hM)

/-- Derived from cardinality alone, independently of U, a state or a readout. -/
def point (hM : Fintype.card M = 1) : M := (coordinates hM).symm 0

theorem point_unique (hM : Fintype.card M = 1) (m : M) : m = point hM := by
  apply (coordinates hM).injective
  change coordinates hM m = coordinates hM ((coordinates hM).symm 0)
  rw [Equiv.apply_symm_apply]
  exact Subsingleton.elim _ _

def entry (hM : Fintype.card M = 1) (U : Path → CMatrix M M) (x : Path) : ℂ :=
  U x (point hM) (point hM)

theorem entry_dictionary (hM : Fintype.card M = 1) (U : Path → CMatrix M M)
    (x : Path) (m n : M) : U x m n = entry hM U x := by
  change U x m n = U x (point hM) (point hM)
  rw [point_unique hM m, point_unique hM n]

def Rectangle (hM : Fintype.card M = 1) (U : Path → CMatrix M M) : Prop :=
  entry hM U (0,0) * entry hM U (1,1) = entry hM U (0,1) * entry hM U (1,0)

def Corner (U : Path → CMatrix M M) : Prop := U (1,1) = U (0,1) * (U (0,0))ᴴ * U (1,0)
def residual (U : Path → CMatrix M M) : CMatrix M M :=
  U (1,1) * (U (0,1) * (U (0,0))ᴴ * U (1,0))ᴴ

def reindexedTable (e : M ≃ N) (U : Path → CMatrix M M) : Path → CMatrix N N :=
  fun x => (U x).submatrix e.symm e.symm

theorem reindexedTable_valid (e : M ≃ N) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) : ∀ x, IsEncoding (reindexedTable e U x) :=
  fun x => NativeCarrierTransport.reindex_valid e.symm (U x) (hU x)

theorem controlled_table_dictionary (e : M ≃ N) (U : Path → CMatrix M M) :
    ControlledSchur.controlled (reindexedTable e U) = (ControlledSchur.controlled U).submatrix
      (NativeCarrierTransport.wholeCoordinates e.symm) (NativeCarrierTransport.wholeCoordinates e.symm) := by
  ext ⟨x,m⟩ ⟨y,n⟩
  rfl

/-- Ordinary partial trace is unchanged by a mediator-only basis equivalence. -/
theorem partialTrace_dictionary (e : M ≃ N) (T : CMatrix (Whole M) (Whole M)) :
    partialTraceRight (T.submatrix (NativeCarrierTransport.wholeCoordinates e.symm)
      (NativeCarrierTransport.wholeCoordinates e.symm)) = partialTraceRight T := by
  ext x y
  change (∑ n : N, T (x,e.symm n) (y,e.symm n)) = ∑ m : M, T (x,m) (y,m)
  exact Equiv.sum_comp e.symm (fun m => T (x,m) (y,m))

theorem tensor_density_dictionary (e : M ≃ N) (rho : Density Path) (sigma : Density M) :
    rho.matrix ⊗ₖ (sigma.reindex e).matrix = (rho.matrix ⊗ₖ sigma.matrix).submatrix
      (NativeCarrierTransport.wholeCoordinates e.symm) (NativeCarrierTransport.wholeCoordinates e.symm) :=
  (NativeCarrierTransport.tensor_dictionary e.symm rho.matrix sigma.matrix).symm

/-- The original arbitrary circuit and original sigma, not a substitute preparation. -/
theorem native_return_transport (e : M ≃ N) (A : NativeAlphabet Code M) (s : List Code)
    (rho : Density Path) (sigma : Density M) :
    ((nativeState (NativeCarrierTransport.alphabet e.symm A) s
      (rho.tensor (sigma.reindex e))).marginalRight).matrix =
        ((nativeState A s (rho.tensor sigma)).marginalRight).matrix := by
  change partialTraceRight (circuit (NativeCarrierTransport.alphabet e.symm A) s *
    (rho.matrix ⊗ₖ (sigma.reindex e).matrix) *
      (circuit (NativeCarrierTransport.alphabet e.symm A) s)ᴴ) =
    partialTraceRight (circuit A s * (rho.matrix ⊗ₖ sigma.matrix) * (circuit A s)ᴴ)
  rw [tensor_density_dictionary e rho sigma,
    NativeCarrierTransport.matrix_conjugation_dictionary e.symm A s]
  exact partialTrace_dictionary e _

theorem target_return_transport (e : M ≃ N) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) (rho : Density Path) (sigma : Density M) :
    (ControlledSchur.dilationDensity (sigma.reindex e) (reindexedTable e U)
      (reindexedTable_valid e U hU) rho).matrix =
        (ControlledSchur.dilationDensity sigma U hU rho).matrix := by
  change partialTraceRight (ControlledSchur.controlled (reindexedTable e U) *
    (rho.matrix ⊗ₖ (sigma.reindex e).matrix) *
      (ControlledSchur.controlled (reindexedTable e U))ᴴ) =
    partialTraceRight (ControlledSchur.controlled U * (rho.matrix ⊗ₖ sigma.matrix) *
      (ControlledSchur.controlled U)ᴴ)
  rw [controlled_table_dictionary e U, tensor_density_dictionary e rho sigma,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  exact partialTrace_dictionary e _

theorem corner_transport (e : M ≃ N) (U : Path → CMatrix M M) :
    Corner (reindexedTable e U) ↔ Corner U := by
  change ((U (1,1)).submatrix e.symm e.symm =
    (U (0,1)).submatrix e.symm e.symm * ((U (0,0)).submatrix e.symm e.symm)ᴴ *
      (U (1,0)).submatrix e.symm e.symm) ↔ U (1,1) = U (0,1) * (U (0,0))ᴴ * U (1,0)
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  constructor
  · intro h
    ext m n
    have he := congrArg (fun T : CMatrix N N => T (e m) (e n)) h
    simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using he
  · intro h
    exact congrArg (fun T : CMatrix M M => T.submatrix e.symm e.symm) h

theorem rectangle_iff_corner (hM : Fintype.card M = 1) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) : Rectangle hM U ↔ Corner U := by
  change ScalarTableCriterion.Rectangle (reindexedTable (coordinates hM) U) ↔ Corner U
  exact (ScalarTableCriterion.rectangle_iff_corner _
    (reindexedTable_valid (coordinates hM) U hU)).trans (corner_transport (coordinates hM) U)

/-- Pure finite-square matrix algebra; the final necessity still requires card M=1. -/
theorem corner_iff_residual_one (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) :
    Corner U ↔ residual U = 1 := by
  let B := U (0,1) * (U (0,0))ᴴ * U (1,0)
  have hB : IsEncoding B := encoding_mul _ _
    (encoding_mul _ _ (hU (0,1)) (encoding_adjoint _ (hU (0,0)))) (hU (1,0))
  constructor
  · intro hc
    change U (1,1) * Bᴴ = 1
    rw [show U (1,1) = B from hc]
    exact mul_eq_one_comm.mp hB
  · intro hr
    change U (1,1) * Bᴴ = 1 at hr
    change U (1,1) = B
    calc
      _ = U (1,1) * (Bᴴ * B) := by rw [show Bᴴ*B=1 from hB, Matrix.mul_one]
      _ = (U (1,1) * Bᴴ) * B := by rw [Matrix.mul_assoc]
      _ = B := by rw [hr, Matrix.one_mul]

theorem rectangle_iff_residual_one (hM : Fintype.card M = 1) (U : Path → CMatrix M M)
    (hU : ∀ x, IsEncoding (U x)) : Rectangle hM U ↔ residual U = 1 :=
  (rectangle_iff_corner hM U hU).trans (corner_iff_residual_one U hU)

theorem native_plus_return_forces_rectangle (hM : Fintype.card M = 1)
    (A : NativeAlphabet Code M) (s : List Code) (sigma : Density M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : ((nativeState A s (Classification.productInput.tensor sigma)).marginalRight).matrix =
      (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix) :
    Rectangle hM U := by
  let e := coordinates hM
  have he : ((nativeState (NativeCarrierTransport.alphabet e.symm A) s
      (Classification.productInput.tensor (sigma.reindex e))).marginalRight).matrix =
    (ControlledSchur.dilationDensity (sigma.reindex e) (reindexedTable e U)
      (reindexedTable_valid e U hU) Classification.productInput).matrix :=
    (native_return_transport e A s Classification.productInput sigma).trans
      (hr.trans (target_return_transport e U hU Classification.productInput sigma).symm)
  exact ScalarTableCriterion.native_plus_return_forces_rectangle
    (NativeCarrierTransport.alphabet e.symm A) s (sigma.reindex e) (reindexedTable e U)
      (reindexedTable_valid e U hU) he

theorem native_plus_return_forces_residual_one (hM : Fintype.card M = 1)
    (A : NativeAlphabet Code M) (s : List Code) (sigma : Density M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : ((nativeState A s (Classification.productInput.tensor sigma)).marginalRight).matrix =
      (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix) :
    residual U = 1 :=
  (rectangle_iff_residual_one hM U hU).mp (native_plus_return_forces_rectangle hM A s sigma U hU hr)

def leftBranch (U : Path → CMatrix M M) (a : Qubit) := U (a,0)
def rightBranch (U : Path → CMatrix M M) (b : Qubit) := U (0,b) * (U (0,0))ᴴ
def twoWord (U : Path → CMatrix M M) : List (Letter M) := [.ag (leftBranch U),.bg (rightBranch U)]
def twoLab (c : Qubit) : Lab := if c=0 then .a else .b
def twoOperation (U : Path → CMatrix M M) (c : Qubit) : CMatrix (Qubit × M) (Qubit × M) :=
  if c=0 then ControlledSchur.controlled (leftBranch U) else ControlledSchur.controlled (rightBranch U)

theorem twoOperation_valid (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (c : Qubit) :
    IsEncoding (twoOperation U c) := by
  fin_cases c
  · exact ControlledSchur.controlled_isometry _ (fun a => hU (a,0))
  · exact ControlledSchur.controlled_isometry _ (fun b =>
      encoding_mul _ _ (hU (0,b)) (encoding_adjoint _ (hU (0,0))))

def twoAlphabet (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) :
    NativeAlphabet Qubit M := ⟨twoLab,twoOperation U,twoOperation_valid U hU⟩
def twoSchedule : List Qubit := [0,1]

theorem twoSchedule_length : twoSchedule.length = 2 := rfl

theorem two_primitive_local (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (c : Qubit) :
    globalOperation (twoAlphabet U hU) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ twoOperation U c).submatrix agLayout agLayout ∨
    globalOperation (twoAlphabet U hU) c =
      ((1 : CMatrix Qubit Qubit) ⊗ₖ twoOperation U c).submatrix bgLayout bgLayout :=
  globalOperation_local (twoAlphabet U hU) c

theorem corner_to_core (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hc : Corner U) : RectangleCriterion U := by
  have hl : (U (0,0))ᴴ * U (0,0) = 1 := hU (0,0)
  have hr : U (0,0) * (U (0,0))ᴴ = 1 := mul_eq_one_comm.mp hl
  intro a b
  fin_cases a <;> fin_cases b
  · change U (0,0) = U (0,0) * (U (0,0))ᴴ * U (0,0)
    rw [Matrix.mul_assoc, hl, Matrix.mul_one]
  · change U (0,1) = U (0,1) * (U (0,0))ᴴ * U (0,0)
    rw [Matrix.mul_assoc, hl, Matrix.mul_one]
  · change U (1,0) = U (0,0) * (U (0,0))ᴴ * U (1,0)
    rw [hr, Matrix.one_mul]
  · exact hc

theorem two_word_table (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : residual U = 1) : wordBranch (twoWord U) = U :=
  factors_give_fixed_M U (leftBranch U) (rightBranch U)
    (corner_to_core U hU ((corner_iff_residual_one U hU).mpr hr))

theorem two_circuit_word (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) :
    circuit (twoAlphabet U hU) twoSchedule = wordMatrix (twoWord U) := rfl

theorem two_circuit_dictionary (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : residual U = 1) : circuit (twoAlphabet U hU) twoSchedule = ControlledSchur.controlled U := by
  rw [two_circuit_word, word_dictionary, two_word_table U hU hr]

theorem two_all_joint_return (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : residual U = 1) (T : CMatrix (Whole M) (Whole M)) :
    circuit (twoAlphabet U hU) twoSchedule * T * (circuit (twoAlphabet U hU) twoSchedule)ᴴ =
      ControlledSchur.controlled U * T * (ControlledSchur.controlled U)ᴴ := by
  rw [two_circuit_dictionary U hU hr]

theorem two_all_complex_return (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : residual U = 1) (R : CMatrix Path Path) (B : CMatrix M M) :
    partialTraceRight (circuit (twoAlphabet U hU) twoSchedule * (R ⊗ₖ B) *
      (circuit (twoAlphabet U hU) twoSchedule)ᴴ) = ControlledSchur.schur (ControlledSchur.gram B U) R := by
  rw [two_circuit_dictionary U hU hr]
  exact ControlledSchur.partial_trace_schur _ _ _

theorem two_native_return (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : residual U = 1) (rho : Density Path) (sigma : Density M) :
    ((nativeState (twoAlphabet U hU) twoSchedule (rho.tensor sigma)).marginalRight).matrix =
      (ControlledSchur.dilationDensity sigma U hU rho).matrix := by
  change partialTraceRight (circuit (twoAlphabet U hU) twoSchedule * (rho.matrix ⊗ₖ sigma.matrix) *
    (circuit (twoAlphabet U hU) twoSchedule)ᴴ) = _
  rw [two_circuit_dictionary U hU hr]
  rfl

def NativeReturn (A : NativeAlphabet Code M) (s : List Code) (sigma : Density M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) : Prop :=
  ∀ rho : Density Path, ((nativeState A s (rho.tensor sigma)).marginalRight).matrix =
    (ControlledSchur.dilationDensity sigma U hU rho).matrix

theorem native_all_inputs_forces_residual_one (hM : Fintype.card M = 1)
    (A : NativeAlphabet Code M) (s : List Code) (sigma : Density M)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (hr : NativeReturn A s sigma U hU) : residual U = 1 :=
  native_plus_return_forces_residual_one hM A s sigma U hU (hr Classification.productInput)

def FiniteNativeRealizable (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x))
    (sigma : Density M) : Prop :=
  ∃ (n : ℕ) (A : NativeAlphabet (Fin n) M) (s : List (Fin n)), NativeReturn A s sigma U hU

theorem finite_native_realizable_iff_residual_one (hM : Fintype.card M = 1)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (sigma : Density M) :
    FiniteNativeRealizable U hU sigma ↔ residual U = 1 := by
  constructor
  · rintro ⟨n,A,s,hr⟩
    exact native_all_inputs_forces_residual_one hM A s sigma U hU hr
  · intro hr
    refine ⟨2,twoAlphabet U hU,twoSchedule,?_⟩
    intro rho
    exact two_native_return U hU hr rho sigma

theorem finite_native_realizable_iff_rectangle (hM : Fintype.card M = 1)
    (U : Path → CMatrix M M) (hU : ∀ x, IsEncoding (U x)) (sigma : Density M) :
    FiniteNativeRealizable U hU sigma ↔ Rectangle hM U :=
  (finite_native_realizable_iff_residual_one hM U hU sigma).trans (rectangle_iff_residual_one hM U hU).symm

end SixBirdsQGGR.Mediation.SingletonCarrierCriterion

#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.point_unique
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.entry_dictionary
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.reindexedTable_valid
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.controlled_table_dictionary
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.partialTrace_dictionary
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.native_return_transport
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.target_return_transport
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.corner_transport
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.rectangle_iff_corner
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.corner_iff_residual_one
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.rectangle_iff_residual_one
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.native_plus_return_forces_rectangle
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.native_plus_return_forces_residual_one
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.twoOperation_valid
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.two_primitive_local
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.two_word_table
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.two_circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.two_all_joint_return
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.two_all_complex_return
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.two_native_return
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.native_all_inputs_forces_residual_one
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.finite_native_realizable_iff_residual_one
#print axioms SixBirdsQGGR.Mediation.SingletonCarrierCriterion.finite_native_realizable_iff_rectangle
end
