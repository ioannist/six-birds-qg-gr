import SixBirdsQGGR.OperatorAlgebra.WedgeChannels
import SixBirdsQGGR.OperatorAlgebra.SectorDimension
import SixBirdsQGGR.Foundation.ReachedSection

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR

namespace KrausChannel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The underlying complex linear map of the actual finite Kraus channel. -/
def complexLinear (C : KrausChannel ι) : CMatrix ι ι →ₗ[ℂ] CMatrix ι ι where
  toFun := krausMap C.operator
  map_add' M N := by
    simp only [krausMap,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' z M := by
    simp only [krausMap,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

end KrausChannel

theorem density_eq_of_matrix_eq {ι : Type*} [Fintype ι] {ρ σ : Density ι}
    (h : ρ.matrix=σ.matrix) : ρ=σ := by
  cases ρ
  cases σ
  cases h
  rfl

/-- Restrict a constructed matrix projection channel to actual density states. -/
theorem density_channel_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : KrausChannel ι) (E : CMatrix ι ι → CMatrix ι ι)
    (hC : ∀ M, krausMap C.operator M=E M) (hE : ∀ M, E (E M)=E M)
    (S : Set (CMatrix ι ι)) (hS : ∀ M, E M=M ↔ M ∈ S) :
    Set.range C.apply={ρ : Density ι | ρ.matrix ∈ S} := by
  ext ρ
  constructor
  · rintro ⟨σ,rfl⟩
    apply (hS _).mp
    change E (krausMap C.operator σ.matrix)=krausMap C.operator σ.matrix
    rw [hC,hE]
  · intro hρ
    refine ⟨ρ,density_eq_of_matrix_eq ?_⟩
    change krausMap C.operator ρ.matrix=ρ.matrix
    rw [hC]
    exact (hS _).mpr hρ

namespace SectorExpectations
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (H : α → Type*) [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]

theorem pinching_idempotent (M : CMatrix (Space H) (Space H)) :
    pinching Sigma.fst (pinching Sigma.fst M)=pinching Sigma.fst M :=
  Sbtq.recordPinch_idem _ M

theorem pinching_fixed_iff (M : CMatrix (Space H) (Space H)) :
    pinching Sigma.fst M=M ↔ M ∈ BlockCenter.blockAlgebra (Sigma.fst : Space H → α) :=
  Sbtq.recordPinch_fixed_iff _ M

theorem pinching_completely_positive {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : CMatrix (Space H × κ) (Space H × κ)) (hM : M.PosSemidef) :
    (matrixAmplification (pinching (Sigma.fst : Space H → α)) M).PosSemidef := by
  have he : pinching (Sigma.fst : Space H → α)=krausMap (pinchingChannel H).operator :=
    funext (fun M => (pinchingChannel_formula H M).symm)
  rw [he]
  exact (pinchingChannel H).completely_positive M hM

theorem pinching_range : Set.range (pinching (Sigma.fst : Space H → α))=
    (BlockCenter.blockAlgebra (Sigma.fst : Space H → α) : Set (CMatrix (Space H) (Space H))) := by
  rw [range_eq_fixed _ (pinching_idempotent H)]
  ext M
  exact pinching_fixed_iff H M

theorem center_range [∀ a, Nonempty (H a)] : Set.range (center H)=
    (NormalForm.ambientCenter (BlockCenter.blockAlgebra (Sigma.fst : Space H → α)) :
      Set (CMatrix (Space H) (Space H))) := by
  rw [range_eq_fixed _ (center_idempotent H)]
  ext M
  exact center_fixed_iff H M

theorem pinching_density_range : Set.range (pinchingChannel H).apply=
    {ρ : Density (Space H) | ρ.matrix ∈ BlockCenter.blockAlgebra (Sigma.fst : Space H → α)} :=
  density_channel_range _ _ (pinchingChannel_formula H) (pinching_idempotent H) _ (pinching_fixed_iff H)

theorem center_density_range [∀ a, Nonempty (H a)] : Set.range (centerChannel H).apply=
    {ρ : Density (Space H) | ρ.matrix ∈ NormalForm.ambientCenter
      (BlockCenter.blockAlgebra (Sigma.fst : Space H → α))} :=
  density_channel_range _ _ (centerChannel_formula H) (center_idempotent H) _ (center_fixed_iff H)

theorem pinching_section_formula (M : CMatrix (Space H) (Space H)) :
    krausMap (pinchingChannel H).operator M=lift H (observe H M) := by
  rw [pinchingChannel_formula,lift_observe]

abbrev BlockReadout := ReachedReadout (observe H)
def blockObserve (ρ : Density (Space H)) : BlockReadout H := reachedObserve (observe H) ρ
def blockLift (o : BlockReadout H) : Density (Space H) :=
  reachedLift (pinchingChannel H) (observe H) (lift H) (pinching_section_formula H) o

theorem block_density_section (o : BlockReadout H) : blockObserve H (blockLift H o)=o :=
  reached_section _ _ _ (pinching_section_formula H) (block_section H) o

theorem block_density_completion (ρ : Density (Space H)) :
    (blockLift H (blockObserve H ρ)).matrix=pinching Sigma.fst ρ.matrix := lift_observe H ρ.matrix

abbrev CenterReadout := ReachedReadout (weights H)
def centerObserve (ρ : Density (Space H)) : CenterReadout H := reachedObserve (weights H) ρ
def centerLiftDensity [∀ a, Nonempty (H a)] (o : CenterReadout H) : Density (Space H) :=
  reachedLift (centerChannel H) (weights H) (centerLift H) (centerChannel_formula H) o

theorem center_density_section [∀ a, Nonempty (H a)] (o : CenterReadout H) :
    centerObserve H (centerLiftDensity H o)=o :=
  reached_section (centerChannel H) (weights H) (centerLift H)
    (centerChannel_formula H) (center_section H) o

theorem center_density_completion [∀ a, Nonempty (H a)] (ρ : Density (Space H)) :
    (centerLiftDensity H (centerObserve H ρ)).matrix=center H ρ.matrix := rfl

end SectorExpectations

namespace Expectations
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (A B : α → Type*) [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

theorem left_range [∀ a, Nonempty (B a)] : Set.range (left A B)=
    (NormalForm.leftAlgebra A B : Set (CMatrix (Space A B) (Space A B))) := by
  rw [range_eq_fixed _ (left_idempotent A B)]
  ext M
  exact left_fixed_iff A B M

theorem right_range [∀ a, Nonempty (A a)] : Set.range (right A B)=
    (NormalForm.rightAlgebra A B : Set (CMatrix (Space A B) (Space A B))) := by
  rw [range_eq_fixed _ (right_idempotent A B)]
  ext M
  exact right_fixed_iff A B M

theorem left_density_range [∀ a, Nonempty (B a)] : Set.range (leftChannel A B).apply=
    {ρ : Density (Space A B) | ρ.matrix ∈ NormalForm.leftAlgebra A B} :=
  density_channel_range _ _ (leftChannel_formula A B) (left_idempotent A B) _ (left_fixed_iff A B)

theorem right_density_range [∀ a, Nonempty (A a)] : Set.range (rightChannel A B).apply=
    {ρ : Density (Space A B) | ρ.matrix ∈ NormalForm.rightAlgebra A B} :=
  density_channel_range _ _ (rightChannel_formula A B) (right_idempotent A B) _ (right_fixed_iff A B)

abbrev LeftReadout := ReachedReadout (WedgeReadouts.leftMarginal A B)
abbrev RightReadout := ReachedReadout (WedgeReadouts.rightMarginal A B)
def leftObserve (ρ : Density (Space A B)) : LeftReadout A B :=
  reachedObserve (WedgeReadouts.leftMarginal A B) ρ
def rightObserve (ρ : Density (Space A B)) : RightReadout A B :=
  reachedObserve (WedgeReadouts.rightMarginal A B) ρ

def leftLiftDensity [∀ a, Nonempty (B a)] (o : LeftReadout A B) : Density (Space A B) :=
  reachedLift (leftChannel A B) (WedgeReadouts.leftMarginal A B) (leftLift A B)
    (leftChannel_formula A B) o
def rightLiftDensity [∀ a, Nonempty (A a)] (o : RightReadout A B) : Density (Space A B) :=
  reachedLift (rightChannel A B) (WedgeReadouts.rightMarginal A B) (rightLift A B)
    (rightChannel_formula A B) o

theorem left_density_section [∀ a, Nonempty (B a)] (o : LeftReadout A B) :
    leftObserve A B (leftLiftDensity A B o)=o :=
  reached_section (leftChannel A B) (WedgeReadouts.leftMarginal A B) (leftLift A B)
    (leftChannel_formula A B) (left_section A B) o

theorem right_density_section [∀ a, Nonempty (A a)] (o : RightReadout A B) :
    rightObserve A B (rightLiftDensity A B o)=o :=
  reached_section (rightChannel A B) (WedgeReadouts.rightMarginal A B) (rightLift A B)
    (rightChannel_formula A B) (right_section A B) o

theorem left_density_completion [∀ a, Nonempty (B a)] (ρ : Density (Space A B)) :
    (leftLiftDensity A B (leftObserve A B ρ)).matrix=left A B ρ.matrix := rfl

theorem right_density_completion [∀ a, Nonempty (A a)] (ρ : Density (Space A B)) :
    (rightLiftDensity A B (rightObserve A B ρ)).matrix=right A B ρ.matrix := rfl

end Expectations
end SixBirdsQGGR
