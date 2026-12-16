import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.Parents
import SixBirdsQGGR.Mediation.Classification
import SixBirdsQGGR.Mediation.NativeClassicalWire
import SixBirdsQGGR.Mediation.FiniteGPTOperationalDictionary
import SixBirdsQGGR.Foundation.BasisStates

/-! Original V2.V.SEMANTICS required parent-relative controls, source only.
This is NOT the full Stage-4 frozen model universe or a Semantics instance.
It supplies the two original discriminators on actual complex/native carriers.
No semantic label, desired certificate or observation law is an input field.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Verdict.SemanticParentControls
open Process Packages

/-- The original nominal model is an actual Hilbert matrix family, with the
source's actual unweighted quantum parent and sector-weight geometry parent.
Their original weights split forbids the necessary SHADOW_Q factorization. -/
theorem hilbert_representation_not_parent_descent :
    Function.Injective (Subtype.val : Parents.Nominal → CMatrix Wire Wire) ∧
    (∀ n : Parents.Nominal, ProjectorValid n.val) ∧
    ¬ FactorsOnImage Parents.qQ Parents.qG := by
  refine ⟨Subtype.val_injective, Parents.nominal_projector_valid, ?_⟩
  apply (not_factorsOnImage_iff_split _ _).mpr
  exact ⟨Parents.weightThird, Parents.weightTwoThirds,
    Parents.weight_split_equal_quantum, Parents.weight_split_different_geometry⟩

namespace FairClassicalMediator
open Mediation

abbrev Bit := Fin 2
abbrev AB := Bit × Bit

/-- The entire classical state simplex and dual classical effect hypercube,
not a selected family of diagonal density matrices labelled classical. -/
def mediatorKinematics :=
  FiniteGPTOperationalDictionary.canonicalKinematics
    (LinearEquiv.refl ℝ (Bit → ℝ))

def fairState : FiniteGPTMediation.ClassicalState Bit where
  weight _ := 1/2
  nonnegative := by intro _; norm_num
  normalized := by norm_num [Fin.sum_univ_two]

def x : CMatrix Bit Bit := Classification.pauliX

theorem x_isometry : IsEncoding x := by
  change xᴴ*x=1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [x, Classification.pauliX, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

def flipBoth : CMatrix AB AB := x ⊗ₖ x

theorem flipBoth_isometry : IsEncoding flipBoth := by
  change (x ⊗ₖ x)ᴴ * (x ⊗ₖ x) = 1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    show xᴴ*x=1 from x_isometry, Matrix.one_kronecker_one]

/-- Primitive conditional response: the fair mediator label is retained.
At label0 both labs do I; at label1 A does X and B does X. There is no
joint entangling primitive and no update of the classical label. -/
def afterA (ρ : Density AB) (g : Bit) : CMatrix AB AB :=
  if g=0 then ρ.matrix else
    (x ⊗ₖ (1 : CMatrix Bit Bit))*ρ.matrix*(x ⊗ₖ (1 : CMatrix Bit Bit))ᴴ

def afterB (R : CMatrix AB AB) (g : Bit) : CMatrix AB AB :=
  if g=0 then R else
    ((1 : CMatrix Bit Bit) ⊗ₖ x)*R*((1 : CMatrix Bit Bit) ⊗ₖ x)ᴴ

theorem sequential_local_return (ρ : Density AB) (g : Bit) :
    afterB (afterA ρ g) g =
      if g=0 then ρ.matrix else flipBoth*ρ.matrix*flipBothᴴ := by
  by_cases h : g=0
  · simp [afterA, afterB, h]
  · simp only [afterA, afterB, h, if_false]
    have hm : ((1 : CMatrix Bit Bit) ⊗ₖ x)*(x ⊗ₖ 1)=flipBoth := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rfl
    calc
      _ = (((1 : CMatrix Bit Bit) ⊗ₖ x)*(x ⊗ₖ 1))*ρ.matrix*
          (((1 : CMatrix Bit Bit) ⊗ₖ x)*(x ⊗ₖ 1))ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hm]

def conditionalState (ρ : Density AB) (g : Bit) : Density AB :=
  if g=0 then ρ else ρ.encode flipBoth flipBoth_isometry

def blockState (ρ : Density AB) (g : Bit) : CMatrix AB AB :=
  fairState.weight g • (conditionalState ρ g).matrix

/-- The actual retained AB/classical-M composite, with full complex AB
blocks and an explicit normalized classical label. -/
def jointState (ρ : Density AB) : Density (AB × Bit) where
  matrix := NativeClassicalWire.embedMatrix (blockState ρ)
  positive := (NativeClassicalWire.embedMatrix_positive_iff _).mpr
    (fun g => (conditionalState ρ g).positive.smul (fairState.nonnegative g))
  trace_one := by
    rw [NativeClassicalWire.trace_embedMatrix]
    have ht (g : Bit) : Matrix.trace (blockState ρ g) = (fairState.weight g : ℂ) := by
      rw [blockState, Matrix.trace_smul, (conditionalState ρ g).trace_one]
      simp
    simp_rw [ht]
    norm_num [fairState, Fin.sum_univ_two]

theorem jointState_is_classical (ρ : Density AB) :
    NativeClassicalWire.CQ (jointState ρ).matrix :=
  NativeClassicalWire.embedMatrix_CQ _

/-- Literal actual quantum parent: discard M from the retained composite. -/
def quantumParent (ρ : Density AB) : CMatrix AB AB :=
  partialTraceRight (jointState ρ).matrix

/-- Literal actual geometric/classical parent: each retained label's mass.
Constancy is proved below from normalization, not assigned as the answer. -/
def geometryParent (ρ : Density AB) : Bit → ℝ :=
  fun g => (Matrix.trace (blockState ρ g)).re

theorem geometry_return (ρ : Density AB) (g : Bit) :
    geometryParent ρ g = fairState.weight g := by
  simp [geometryParent, blockState, Matrix.trace_smul,
    (conditionalState ρ g).trace_one]

theorem quantum_return (ρ : Density AB) :
    quantumParent ρ =
      (Density.mix (1/2) (by norm_num) (by norm_num)
        ρ (ρ.encode flipBoth flipBoth_isometry)).matrix := by
  rw [quantumParent, jointState, NativeClassicalWire.partialTraceRight_embedMatrix]
  rw [Fin.sum_univ_two]
  change (1/2 : ℝ) • ρ.matrix + (1/2 : ℝ) • (flipBoth*ρ.matrix*flipBothᴴ) =
    (1/2 : ℝ) • ρ.matrix + (1-1/2 : ℝ) • (flipBoth*ρ.matrix*flipBothᴴ)
  norm_num

def zeroInput : Density AB := Density.basis (0,0)
def plusInput : Density AB := Classification.plusDensity.tensor (Density.basis 0)

theorem zero_offdiagonal : quantumParent zeroInput (0,0) (1,0)=0 := by
  rw [quantum_return]
  change ((1/2 : ℝ) • zeroInput.matrix +
    (1-1/2 : ℝ) • (flipBoth*zeroInput.matrix*flipBothᴴ)) (0,0) (1,0)=0
  norm_num [zeroInput, Density.mix, Density.basis_matrix,
    flipBoth, x, Classification.pauliX, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.single_apply,
    Complex.real_smul]

theorem plus_offdiagonal : quantumParent plusInput (0,0) (1,0)=1/4 := by
  rw [quantum_return]
  change ((1/2 : ℝ) • plusInput.matrix +
    (1-1/2 : ℝ) • (flipBoth*plusInput.matrix*flipBothᴴ)) (0,0) (1,0)=1/4
  norm_num [plusInput, Density.mix, Density.tensor,
    Classification.plusDensity, Density.basis_matrix, flipBoth, x,
    Classification.pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.single_apply, Complex.real_smul]

theorem original_same_geometry : geometryParent zeroInput=geometryParent plusInput := by
  funext g
  rw [geometry_return, geometry_return]

theorem original_quantum_split : quantumParent zeroInput ≠ quantumParent plusInput := by
  intro h
  have he := congrArg (fun R : CMatrix AB AB => R (0,0) (1,0)) h
  change quantumParent zeroInput (0,0) (1,0) = quantumParent plusInput (0,0) (1,0) at he
  rw [zero_offdiagonal, plus_offdiagonal] at he
  norm_num at he

/-- The original fair-I/X classical mediator is lawful, normalized and has
the SAME actual mediator masses but different quantum outputs. Hence even
the necessary factorization clause of SHADOW_G fails on this regime. -/
theorem classical_mediator_not_parent_descent :
    (∀ ρ : Density AB, NativeClassicalWire.CQ (jointState ρ).matrix ∧
      Matrix.trace (jointState ρ).matrix=1) ∧
    ¬ FactorsOnImage geometryParent quantumParent := by
  refine ⟨fun ρ => ⟨jointState_is_classical ρ,(jointState ρ).trace_one⟩, ?_⟩
  apply (not_factorsOnImage_iff_split _ _).mpr
  exact ⟨zeroInput, plusInput, original_same_geometry, original_quantum_split⟩

end FairClassicalMediator
end SixBirdsQGGR.Verdict.SemanticParentControls

end

#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.hilbert_representation_not_parent_descent
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.x_isometry
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.flipBoth_isometry
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.sequential_local_return
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.jointState_is_classical
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.geometry_return
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.quantum_return
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.zero_offdiagonal
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.plus_offdiagonal
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.original_same_geometry
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.original_quantum_split
#print axioms SixBirdsQGGR.Verdict.SemanticParentControls.FairClassicalMediator.classical_mediator_not_parent_descent
