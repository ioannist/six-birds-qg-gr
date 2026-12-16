import SixBirdsQGGR.Foundation.ChannelComposition
import SixBirdsQGGR.Foundation.PinchingChannel
import SixBirdsQGGR.OperatorAlgebra.MatrixUnitFormulas
import SixBirdsQGGR.OperatorAlgebra.HierarchyOrder

noncomputable section
open scoped BigOperators Kronecker Matrix ComplexOrder
namespace SixBirdsQGGR.RelativePackages

variable (L M : Type*) [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

def labelWeights (N : CMatrix (L × M) (L × M)) : L → ℂ := fun g => ∑ i, N (g,i) (g,i)
def matterMarginal (N : CMatrix (L × M) (L × M)) : CMatrix M M :=
  fun i j => ∑ g, N (g,i) (g,j)

def labelLift (p : L → ℂ) : CMatrix (L × M) (L × M) :=
  ((Fintype.card M : ℂ)⁻¹ • Matrix.diagonal p) ⊗ₖ (1 : CMatrix M M)
def matterLift (N : CMatrix M M) : CMatrix (L × M) (L × M) :=
  (1 : CMatrix L L) ⊗ₖ ((Fintype.card L : ℂ)⁻¹ • N)

def labelMap (N : CMatrix (L × M) (L × M)) := labelLift L M (labelWeights L M N)
def matterMap (N : CMatrix (L × M) (L × M)) := matterLift L M (matterMarginal L M N)

theorem labelWeights_nonneg (N : CMatrix (L × M) (L × M)) (hN : N.PosSemidef) (g : L) :
    0 ≤ labelWeights L M N g := Finset.sum_nonneg (fun i _ => hN.diag_nonneg)

theorem label_section [Nonempty M] (p : L → ℂ) : labelWeights L M (labelLift L M p)=p := by
  have hc : (Fintype.card M : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := M)
  funext g
  simp [labelWeights,labelLift,nsmul_eq_mul,hc,← mul_assoc]

theorem matter_section [Nonempty L] (N : CMatrix M M) : matterMarginal L M (matterLift L M N)=N := by
  have hc : (Fintype.card L : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := L)
  ext i j
  simp [matterMarginal,matterLift,nsmul_eq_mul,hc,← mul_assoc]

theorem label_idempotent [Nonempty M] (N : CMatrix (L × M) (L × M)) :
    labelMap L M (labelMap L M N)=labelMap L M N := by simp only [labelMap,label_section]
theorem matter_idempotent [Nonempty L] (N : CMatrix (L × M) (L × M)) :
    matterMap L M (matterMap L M N)=matterMap L M N := by simp only [matterMap,matter_section]

theorem label_pinching (N : CMatrix (L × M) (L × M)) :
    labelWeights L M (pinching Prod.fst N)=labelWeights L M N := by
  funext g
  simp [labelWeights,pinching,Sbtq.recordPinch]
theorem matter_pinching (N : CMatrix (L × M) (L × M)) :
    matterMarginal L M (pinching Prod.fst N)=matterMarginal L M N := by
  ext i j
  simp [matterMarginal,pinching,Sbtq.recordPinch]

def discardMatterChannel [Nonempty M] : KrausChannel (L × M) :=
  KrausChannel.ofFamily (MatrixUnitChannels.discardRight (ι := L) (κ := M)
    (MatrixUnitChannels.coefficient (Fintype.card M)))
    (MatrixUnitChannels.discardRight_complete _ (MatrixUnitChannels.coefficient_norm _))

def labelChannel [Nonempty M] : KrausChannel (L × M) :=
  (KrausChannel.ofPinching (Prod.fst : L × M → L)).comp (discardMatterChannel L M)

def matterChannel [Nonempty L] : KrausChannel (L × M) :=
  KrausChannel.ofFamily (MatrixUnitChannels.discardLeft (ι := L) (κ := M)
    (MatrixUnitChannels.coefficient (Fintype.card L)))
    (MatrixUnitChannels.discardLeft_complete _ (MatrixUnitChannels.coefficient_norm _))

theorem labelChannel_formula [Nonempty M] (N : CMatrix (L × M) (L × M)) :
    krausMap (labelChannel L M).operator N=labelMap L M N := by
  rw [labelChannel,KrausChannel.comp_formula,KrausChannel.ofPinching_formula,
    discardMatterChannel,KrausChannel.ofFamily_krausMap,
    MatrixUnitChannels.discardRight_formula _ (MatrixUnitChannels.coefficient_norm _)]
  ext ⟨g,i⟩ ⟨h,j⟩
  by_cases gh : g=h <;>
    simp [labelMap,labelLift,labelWeights,pinching,Sbtq.recordPinch,partialTraceRight,
      Matrix.diagonal_apply,gh]

theorem matterChannel_formula [Nonempty L] (N : CMatrix (L × M) (L × M)) :
    krausMap (matterChannel L M).operator N=matterMap L M N := by
  rw [matterChannel,KrausChannel.ofFamily_krausMap,
    MatrixUnitChannels.discardLeft_formula _ (MatrixUnitChannels.coefficient_norm _)]
  rfl

abbrev LabelReadout := ReachedReadout (labelWeights L M)
abbrev MatterReadout := ReachedReadout (matterMarginal L M)
def labelObserve (ρ : Density (L × M)) : LabelReadout L M := reachedObserve (labelWeights L M) ρ
def matterObserve (ρ : Density (L × M)) : MatterReadout L M := reachedObserve (matterMarginal L M) ρ
def labelLiftDensity [Nonempty M] (p : LabelReadout L M) : Density (L × M) :=
  reachedLift (labelChannel L M) (labelWeights L M) (labelLift L M) (labelChannel_formula L M) p
def matterLiftDensity [Nonempty L] (N : MatterReadout L M) : Density (L × M) :=
  reachedLift (matterChannel L M) (matterMarginal L M) (matterLift L M) (matterChannel_formula L M) N

theorem label_density_section [Nonempty M] (p : LabelReadout L M) :
    labelObserve L M (labelLiftDensity L M p)=p :=
  reached_section (labelChannel L M) (labelWeights L M) (labelLift L M)
    (labelChannel_formula L M) (label_section L M) p
theorem matter_density_section [Nonempty L] (N : MatterReadout L M) :
    matterObserve L M (matterLiftDensity L M N)=N :=
  reached_section (matterChannel L M) (matterMarginal L M) (matterLift L M)
    (matterChannel_formula L M) (matter_section L M) N

theorem label_density_completion [Nonempty M] (ρ : Density (L × M)) :
    (labelLiftDensity L M (labelObserve L M ρ)).matrix=labelMap L M ρ.matrix := rfl
theorem matter_density_completion [Nonempty L] (ρ : Density (L × M)) :
    (matterLiftDensity L M (matterObserve L M ρ)).matrix=matterMap L M ρ.matrix := rfl

theorem sum_labelWeights (N : CMatrix (L × M) (L × M)) :
    ∑ g, labelWeights L M N g=Matrix.trace N := by
  simp [labelWeights,Matrix.trace,Fintype.sum_prod_type]
theorem trace_matterMarginal (N : CMatrix (L × M) (L × M)) :
    Matrix.trace (matterMarginal L M N)=Matrix.trace N := by
  simp only [Matrix.trace,Matrix.diag_apply,matterMarginal,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem label_observe_matterLift (N : CMatrix M M) :
    labelWeights L M (matterLift L M N)=fun _ => (Fintype.card L : ℂ)⁻¹*Matrix.trace N := by
  funext g
  simp [labelWeights,matterLift,Matrix.trace,Finset.mul_sum]

theorem matter_observe_labelLift (p : L → ℂ) :
    matterMarginal L M (labelLift L M p)=
      ((Fintype.card M : ℂ)⁻¹*(∑ g, p g)) • (1 : CMatrix M M) := by
  ext i j
  by_cases hij : i=j <;>
    simp [matterMarginal,labelLift,hij,Finset.mul_sum]

def depolarize (N : CMatrix (L × M) (L × M)) : CMatrix (L × M) (L × M) :=
  (Matrix.trace N/(Fintype.card (L × M) : ℂ)) • (1 : CMatrix (L × M) (L × M))

theorem label_matter (N : CMatrix (L × M) (L × M)) :
    labelMap L M (matterMap L M N)=depolarize L M N := by
  rw [labelMap,matterMap,label_observe_matterLift,trace_matterMarginal]
  ext ⟨g,i⟩ ⟨h,j⟩
  by_cases gh : g=h <;> by_cases ij : i=j <;>
    simp [labelLift,depolarize,Fintype.card_prod,Matrix.one_apply,Matrix.diagonal_apply,
      gh,ij,div_eq_mul_inv] <;> ring

theorem matter_label (N : CMatrix (L × M) (L × M)) :
    matterMap L M (labelMap L M N)=depolarize L M N := by
  rw [matterMap,labelMap,matter_observe_labelLift,sum_labelWeights]
  ext ⟨g,i⟩ ⟨h,j⟩
  by_cases gh : g=h <;> by_cases ij : i=j <;>
    simp [matterLift,depolarize,Fintype.card_prod,Matrix.one_apply,gh,ij,div_eq_mul_inv] <;> ring

theorem commute (N : CMatrix (L × M) (L × M)) :
    labelMap L M (matterMap L M N)=matterMap L M (labelMap L M N) := by
  rw [label_matter,matter_label]

end SixBirdsQGGR.RelativePackages
