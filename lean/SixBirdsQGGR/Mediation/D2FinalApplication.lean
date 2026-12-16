import Lean.Util.CollectAxioms
import SixBirdsQGGR.Mediation.QFTProductReturn

/-! P6074 SOURCE ONLY / UNCOMPILED / UNACCEPTED.
Final parent/readout application for the proposed original D2 finite-M QFT
family. All native/Hilbert/product/Convention laws are imported unchanged.
Gravity is the independently fixed singleton classical background; the full
mediator retains its genuinely quantum occupation field. No Cl_full_M result.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped Classical BigOperators Matrix Kronecker ComplexOrder InnerProductSpace

namespace SixBirdsQGGR.Mediation.D2FinalApplication
open ProcessEmbedding FixedMediatorWords FullTier3RecordTransport
open SixBirdsQGGR.Continuum C2KerrNativeCellQuantum
open OriginalNCQFTApplicability

variable {M Code : Type} [Fintype M] [DecidableEq M]

/-- Actual full-H output; its normalized finite-ensemble interpretation and
physical product input are the checked QFTProductReturn laws. -/
def physicalState (A : NativeAlphabet Code M) (w : List Code) (τ : Density (Whole M)) :
    JointField →L[ℂ] JointField :=
  ((fieldWord A w).comp (FiniteOperator.lift jointCode τ.matrix)).comp (fieldWord A w).adjoint

/-- Parent decoder on the actual joint field operator. It is a literal
bounded compression by J*, not an assumed finite-return field. On the
maintained normalized invariant family its complement has exactly zero mass.
No universal normal-state partial-trace API is asserted. -/
def jointDecodedMatrix (R : JointField →L[ℂ] JointField) : CMatrix (Whole M) (Whole M) :=
  Matrix.toEuclideanLin.symm
    ((((jointCode (M := M)).toContinuousLinearMap.adjoint.comp R).comp
      (jointCode (M := M)).toContinuousLinearMap).toLinearMap)

theorem jointDecoded_lift (X : CMatrix (Whole M) (Whole M)) :
    jointDecodedMatrix (FiniteOperator.lift jointCode X) = X := by
  have h : (((jointCode (M := M)).toContinuousLinearMap.adjoint.comp
      (FiniteOperator.lift jointCode X)).comp
        (jointCode (M := M)).toContinuousLinearMap) = FiniteOperator.matrixOperator X := by
    apply ContinuousLinearMap.ext
    intro v
    change (jointCode (M := M)).toContinuousLinearMap.adjoint
      (jointCode (FiniteOperator.matrixOperator X
        ((jointCode (M := M)).toContinuousLinearMap.adjoint (jointCode v)))) = _
    have hj (u : EuclideanSpace ℂ (Whole M)) :
        (jointCode (M := M)).toContinuousLinearMap.adjoint (jointCode u) = u :=
      congrArg (fun T : EuclideanSpace ℂ (Whole M) →L[ℂ] EuclideanSpace ℂ (Whole M) => T u)
        (FiniteOperator.adjoint_left_inverse (jointCode (M := M)))
    rw [hj,hj]
  rw [jointDecodedMatrix,h]
  exact Matrix.toEuclideanLin.symm_apply_apply X

def quantumProjection (R : JointField →L[ℂ] JointField) : CMatrix Path Path :=
  partialTraceRight (jointDecodedMatrix (M := M) R)

theorem actual_quantum_parent (A : NativeAlphabet Code M) (w : List Code)
    (τ : Density (Whole M)) :
    quantumProjection (M := M) (physicalState A w τ) =
      ((nativeState A w τ).marginalRight).matrix := by
  rw [physicalState,actual_joint_density_return]
  change partialTraceRight (jointDecodedMatrix (FiniteOperator.lift jointCode _)) = _
  rw [jointDecoded_lift]
  rfl

theorem parent_trace_identity (E : CMatrix Path Path) (X : CMatrix (Whole M) (Whole M)) :
    Matrix.trace ((E ⊗ₖ (1 : CMatrix M M)) * X) = Matrix.trace (E * partialTraceRight X) := by
  calc
    _ = ∑ x : Path, ∑ m : M, ∑ y : Path, E x y * X (y,m) (x,m) := by
      simp (config := {congrConsts := false}) [Matrix.trace,Matrix.mul_apply,
        Matrix.kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type]
    _ = ∑ x : Path, ∑ y : Path, ∑ m : M, E x y * X (y,m) (x,m) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      simp (config := {congrConsts := false}) [Matrix.trace,Matrix.mul_apply,
        partialTraceRight,Finset.mul_sum]

/-- Exact physical realization of every original finite AB effect. The
complement is retained by the complete code/reject readout, and has zero
weight on this declared preparation/evolution family. This is not called
E tensor identity on the entire unused occupation complement. -/
def quantumEffect (E : CMatrix Path Path) : JointField →L[ℂ] JointField :=
  FiniteOperator.lift jointCode (E ⊗ₖ (1 : CMatrix M M))

theorem quantum_effect_legal (E : CMatrix Path Path)
    (hE : E.PosSemidef) (hEc : (1-E).PosSemidef) :
    (quantumEffect (M := M) E).IsPositive ∧ (1-quantumEffect (M := M) E).IsPositive := by
  have hs : (E ⊗ₖ (1 : CMatrix M M)) + ((1-E) ⊗ₖ (1 : CMatrix M M)) = 1 := by
    rw [← Matrix.add_kronecker,show E+(1-E)=1 by abel,Matrix.one_kronecker_one]
  have hc : 1-(E ⊗ₖ (1 : CMatrix M M)) = (1-E) ⊗ₖ (1 : CMatrix M M) := by
    calc
      _ = ((E ⊗ₖ (1 : CMatrix M M)) + ((1-E) ⊗ₖ (1 : CMatrix M M))) -
          (E ⊗ₖ (1 : CMatrix M M)) := by rw [hs]
      _ = _ := by abel
  exact QFTHilbertReturn.effect_legal jointCode _ (hE.kronecker Matrix.PosSemidef.one)
    (hc.symm ▸ hEc.kronecker Matrix.PosSemidef.one)

/-- Actual full-field Born return for the AB parent for EVERY finite M,
every original joint preparation and every actual chronological native word. -/
theorem quantum_parent_born (A : NativeAlphabet Code M) (w : List Code)
    (τ : Density (Whole M)) (E : CMatrix Path Path) :
    FiniteOperator.readout jointCode (quantumEffect (M := M) E) (nativeState A w τ).matrix =
      Matrix.trace (E * quantumProjection (M := M) (physicalState A w τ)) := by
  rw [actual_quantum_parent]
  change FiniteOperator.readout jointCode
    (FiniteOperator.lift jointCode (E ⊗ₖ (1 : CMatrix M M))) _ = _
  rw [FiniteOperator.readout_return,parent_trace_identity]
  rfl

/-! Proposed κ_QFT: observe the full singleton gravity subtheory of this
full model. Its quantum field is retained in physicalState and every other
effect/operation, rather than declared classical or discarded from M. -/
def gravityState : FiniteGPTMediation.ClassicalState PUnit := FiniteGPTMediation.atomState PUnit.unit
def gravityProjection (_ : JointField →L[ℂ] JointField) : FiniteGPTMediation.ClassicalState PUnit := gravityState
def gravityEffect (e : FiniteGPTMediation.ClassicalEffect PUnit) : JointField →L[ℂ] JointField :=
  (e.value PUnit.unit : ℂ) • 1

theorem gravity_effect_legal (e : FiniteGPTMediation.ClassicalEffect PUnit) :
    (gravityEffect e).IsPositive ∧ (1-gravityEffect e).IsPositive := by
  constructor
  · exact ContinuousLinearMap.isPositive_one.smul_of_nonneg
      (Complex.zero_le_real.mpr (e.bounds PUnit.unit).1)
  · have hc : 1-gravityEffect e = ((1-e.value PUnit.unit : ℝ) : ℂ) •
        (1 : JointField →L[ℂ] JointField) := by
      simp (config := {congrConsts := false}) [gravityEffect,Complex.ofReal_sub,sub_smul]
    rw [hc]
    exact ContinuousLinearMap.isPositive_one.smul_of_nonneg
      (Complex.zero_le_real.mpr (sub_nonneg.mpr (e.bounds PUnit.unit).2))

theorem gravity_effect_central (e : FiniteGPTMediation.ClassicalEffect PUnit)
    (T : JointField →L[ℂ] JointField) : (gravityEffect e).comp T = T.comp (gravityEffect e) := by
  simp (config := {congrConsts := false}) [gravityEffect,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,ContinuousLinearMap.one_def]

/-- Pullback of every effect of the ENTIRE singleton gravity theory to the
actual full joint output. Unlike Cl_full_M this makes no classicality claim
about any matter/field operation. Identity gravity evolution is built into
the independently fixed background choice, not inferred from a Gram. -/
theorem gravity_parent_born (A : NativeAlphabet Code M) (w : List Code)
    (τ : Density (Whole M)) (e : FiniteGPTMediation.ClassicalEffect PUnit) :
    FiniteOperator.readout jointCode (gravityEffect e) (nativeState A w τ).matrix =
      (FiniteGPTMediation.effectEvaluation e (gravityProjection (physicalState A w τ)) : ℂ) := by
  have hs : FiniteOperator.readout jointCode (gravityEffect e) (nativeState A w τ).matrix =
      (e.value PUnit.unit : ℂ) * FiniteOperator.readout jointCode 1 (nativeState A w τ).matrix := by
    simp (config := {congrConsts := false}) only [gravityEffect,FiniteOperator.readout,
      ContinuousLinearMap.smul_apply,inner_smul_right,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs,QFTHilbertReturn.readout_identity,(nativeState A w τ).trace_one,mul_one]
  simp (config := {congrConsts := false}) [gravityProjection,gravityState,
    FiniteGPTMediation.effectEvaluation,FiniteGPTMediation.atomState,Pi.single_apply]

end SixBirdsQGGR.Mediation.D2FinalApplication

end
