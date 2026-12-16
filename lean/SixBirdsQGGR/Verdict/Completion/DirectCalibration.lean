import SixBirdsQGGR.Verdict.RowWitnesses
import SixBirdsQGGR.Verdict.Completion.DirectTransport

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 650000
set_option maxRecDepth 2000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.Completion.RealDirect
open Process Mediation Packages ConcreteSemantics FixedMediatorWords RowWitnesses

/-!
Test the primitive independently on a pair of legal product preparations.
These are tests of the direct gate. A parent factorization on a restricted
domain does not enlarge to the calibration domain.
-/

def EntanglesProduct (D : FrozenCarrier.DirectPrimitive) : Prop :=
  ∃ A B : Density Qubit, ¬ Classification.SeparableMatrix
    (((A.tensor B).encode D.operation D.unitary).matrix)

def cz : FrozenCarrier.DirectPrimitive := BlockDiagShadowG.czDirect

def cx : FrozenCarrier.DirectPrimitive :=
  ⟨ControlledSchur.controlled RetainedQubitFamilies.xSwitch,
    ControlledSchur.controlled_isometry _ RetainedQubitFamilies.xSwitch_valid⟩

theorem cz_calibration : EntanglesProduct cz :=
  ⟨Classification.plusDensity, Classification.plusDensity,
    (PositiveBusBridge.actual_entangling_core PositiveBusBridge.halfMediator).2⟩

/-- Controlled NOT prepares a Bell pair from |+0⟩. The antisymmetric
vector gives a negative quadratic form on the partial transpose. -/
theorem cx_calibration : EntanglesProduct cx := by
  let v : Classification.Path → ℂ := fun x =>
    if x = (0,1) then 1 else if x = (1,0) then -1 else 0
  let rho := Classification.plusDensity.tensor (Density.basis (0 : Qubit))
  let tau := rho.encode cx.operation cx.unitary
  have ht : tau.matrix =
      (fun x y : Classification.Path =>
        if x.1 = x.2 ∧ y.1 = y.2 then (1/2 : ℂ) else 0) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [tau, rho, Density.encode, Density.tensor, cx, Classification.plusDensity,
        Density.basis_matrix, ControlledSchur.controlled, RetainedQubitFamilies.xSwitch,
        Classification.pauliX, Matrix.one_apply, Matrix.single_apply, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  refine ⟨Classification.plusDensity, Density.basis 0, ?_⟩
  apply Classification.negative_partialTranspose_not_separable tau.matrix v
  rw [ht]
  norm_num [Classification.partialTranspose, v, dotProduct, Matrix.mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_two]

theorem cx_fixes_product :
    cx.operation * Classification.productInput.matrix * cx.operationᴴ =
      Classification.productInput.matrix := by
  rw [Classification.productInput_matrix]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [cx, ControlledSchur.controlled, RetainedQubitFamilies.xSwitch, Classification.pauliX,
      Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem id_fails_calibration : ¬ EntanglesProduct RowTransports.idDirect := by
  rintro ⟨A, B, h⟩
  apply h
  simp only [RowTransports.idDirect, Density.encode, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one]
  exact Classification.product_density_separable A B

/-- A direct substitution for the entire four-letter phase bus works
on every allowed or reference input, with no restriction on the source. -/
theorem phase_transfer (m : Model)
    (h : ∀ p : FrozenCarrier.Preparation m.core,
      (FrozenCarrier.nativeOutput m.core p).matrix =
        (PositiveBusBridge.cz * p.matter.matrix * PositiveBusBridge.czᴴ) ⊗ₖ p.mediator.matrix) :
    FullTransfer cz true m := by
  intro p
  rw [h p]
  change (ProcessEmbedding.nativeState m.core.alphabet []
    (((p.matter.encode cz.operation cz.unitary).tensor p.mediator))).matrix = _
  rw [ProcessEmbedding.nativeState_nil]
  rfl

theorem bus_transfer (m : Model) (h : m.core = PositiveBusBridge.core) :
    FullTransfer cz true m := by
  apply phase_transfer
  generalize m.core = T at *
  subst T
  exact PositiveBusBridge.native_matrix

theorem time_transfer (m : Model) (h : m.core = OriginalTOPlusCore.core) :
    FullTransfer cz true m := by
  apply phase_transfer
  generalize m.core = T at *
  subst T
  intro p
  rw [OriginalTOPlusCore.native_matrix, PositiveBusBridge.native_matrix]
  rfl

/-- If the occupied input is a fixed point, keep the full native
circuit. All allowed mediator states and future words are retained. -/
theorem selected_transfer (D : FrozenCarrier.DirectPrimitive) (m : Model)
    (rho : Density Classification.Path)
    (hd : m.core.direct = none) (hr : m.domain.matter = some rho)
    (hf : D.operation * rho.matrix * D.operationᴴ = rho.matrix) :
    Transfer D false m := by
  intro p hp
  have hx : selected m.domain.matter p.matter := hp.1
  rw [hr] at hx
  change p.matter = rho at hx
  change ProcessEmbedding.circuit m.core.alphabet m.core.word *
    ((D.operation * p.matter.matrix * D.operationᴴ) ⊗ₖ p.mediator.matrix) *
      (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ =
    ProcessEmbedding.circuit m.core.alphabet m.core.word *
      (FrozenCarrier.directInput m.core p).matrix *
        (ProcessEmbedding.circuit m.core.alphabet m.core.word)ᴴ
  simp only [FrozenCarrier.directInput, hd, FrozenCarrier.initial, Density.tensor, hx, hf]

theorem q_transfer (m : Model) (h : m.core.direct = none)
    (hm : m.domain.matter = some basis00) : Transfer cz false m :=
  selected_transfer cz m basis00 h hm cz_fixes_basis00

theorem g_transfer : Transfer cx false (BlockDiagShadowG.model none) :=
  selected_transfer cx _ Classification.productInput rfl rfl cx_fixes_product

end SixBirdsQGGR.Verdict.Completion.RealDirect
end
