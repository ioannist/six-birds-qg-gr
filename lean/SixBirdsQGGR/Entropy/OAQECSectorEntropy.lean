import SixBirdsQGGR.Codes.OAQECAlgebra
import SixBirdsQGGR.Entropy.Scaling
import SixBirdsQGGR.OperatorAlgebra.WedgeProjections

/-! Return the intrinsic algebra entropy to the original sector probabilities
and normalized conditional states. Zero sectors have no conditional density. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.OAQEC
variable {S : Type*} [Fintype S] [DecidableEq S]
variable {A B : S → Type*} [∀ a, Fintype (A a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (A a)] [∀ a, DecidableEq (B a)]

def sectorWeight (ρ : Density (Logical A B)) (a : S) : ℝ :=
  (Matrix.trace (logicalMarginal ρ.matrix a)).re

theorem sectorWeight_nonneg (ρ : Density (Logical A B)) (a : S) :
    0 ≤ sectorWeight ρ a := psd_real_trace_nonneg _ (marginal_positive ρ a)

theorem sectorWeight_sum (ρ : Density (Logical A B)) : ∑ a, sectorWeight ρ a=1 := by
  have h := congrArg Complex.re (algebraDensity ρ).trace_one
  change (Matrix.trace (Matrix.blockDiagonal' (logicalMarginal ρ.matrix))).re=1 at h
  simpa only [Matrix.trace_blockDiagonal',Complex.re_sum] using h

/-- These are the original logical sector probabilities, computed by its
actual orthogonal central projectors, even for a coherent logical state. -/
theorem sectorWeight_projector (ρ : Density (Logical A B)) (a : S) :
    sectorWeight ρ a=(Matrix.trace (ρ.matrix*NormalForm.sectorProjector A B a)).re := by
  simp [sectorWeight,logicalMarginal,partialTraceRight,Matrix.trace,
    Fintype.sum_sigma,Fintype.sum_prod_type,NormalForm.sectorProjector,
    Matrix.submatrix_apply,Complex.re_sum,apply_ite]

theorem sectorWeight_zero_iff (ρ : Density (Logical A B)) (a : S) :
    sectorWeight ρ a=0 ↔ logicalMarginal ρ.matrix a=0 :=
  psd_real_trace_zero_iff _ (marginal_positive ρ a)

abbrev Occupied (ρ : Density (Logical A B)) := {a : S // 0 < sectorWeight ρ a}

/-- A typed normalized conditional state exists only on the occupied subtype. -/
def conditionalDensity (ρ : Density (Logical A B)) (a : Occupied ρ) : Density (A a.val) :=
  Density.normalize (logicalMarginal ρ.matrix a.val) (marginal_positive ρ a.val) a.property

theorem conditionalDensity_return (ρ : Density (Logical A B)) (a : Occupied ρ) :
    sectorWeight ρ a.val • (conditionalDensity ρ a).matrix=logicalMarginal ρ.matrix a.val :=
  Density.weight_smul_normalize _ _ _

theorem sectorEntropy_positive (ρ : Density (Logical A B)) (a : Occupied ρ) :
    vonNeumannEntropy (logicalMarginal ρ.matrix a.val)=Real.negMulLog (sectorWeight ρ a.val)+
      sectorWeight ρ a.val*vonNeumannEntropy (conditionalDensity ρ a).matrix :=
  entropy_normalize _ _ _

theorem sectorEntropy_zero (ρ : Density (Logical A B)) (a : S)
    (ha : sectorWeight ρ a=0) : vonNeumannEntropy (logicalMarginal ρ.matrix a)=0 := by
  rw [(sectorWeight_zero_iff ρ a).mp ha,vonNeumannEntropy_zero]

/-- The original explicit algebra-entropy formula, including zero sector weights
and singular positive-weight conditional states. Every entropy is intrinsic. -/
theorem algebraEntropy_sector_decomposition (ρ : Density (Logical A B)) :
    algebraEntropy ρ=(∑ a, Real.negMulLog (sectorWeight ρ a))+
      ∑ a : Occupied ρ, sectorWeight ρ a.val*vonNeumannEntropy (conditionalDensity ρ a).matrix := by
  classical
  let term : S → ℝ := fun a => if h : 0 < sectorWeight ρ a then
    sectorWeight ρ a*vonNeumannEntropy (conditionalDensity ρ ⟨a,h⟩).matrix else 0
  have hs (a : S) : vonNeumannEntropy (logicalMarginal ρ.matrix a)=
      Real.negMulLog (sectorWeight ρ a)+term a := by
    by_cases h : 0 < sectorWeight ρ a
    · simpa only [term,dif_pos h] using sectorEntropy_positive ρ ⟨a,h⟩
    · have hz : sectorWeight ρ a=0 := le_antisymm (le_of_not_gt h) (sectorWeight_nonneg ρ a)
      simp [sectorEntropy_zero ρ a hz,term,h,hz]
  rw [algebraEntropy_eq_sum]
  simp_rw [hs]
  rw [Finset.sum_add_distrib]
  congr 1
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun a => 0 < sectorWeight ρ a) term
  have hz : (∑ a : {a : S // ¬0 < sectorWeight ρ a}, term a.val)=0 := by
    apply Finset.sum_eq_zero
    intro a _
    simp [term,a.property]
  rw [hz,add_zero] at hsplit
  rw [← hsplit]
  apply Finset.sum_congr rfl
  intro a _
  simp [term,a.property]

variable {E F : S → Type*} [∀ a, Fintype (E a)] [∀ a, Fintype (F a)]
  [∀ a, DecidableEq (E a)] [∀ a, DecidableEq (F a)]

/-- The physical entropy law returned to Shannon and actual normalized sector
states, retaining both logical coherence and all zero-weight sectors. -/
theorem harlow_sector_decomposition (χ : ∀ a, E a × F a → ℂ)
    (hχ : ∀ a, ∑ x, χ a x*star (χ a x)=1) (ρ : Density (Logical A B)) :
    vonNeumannEntropy (encode χ hχ ρ).marginalRight.matrix=
      (Matrix.trace (ρ.matrix*area χ hχ)).re+
        ((∑ a, Real.negMulLog (sectorWeight ρ a))+
          ∑ a : Occupied ρ, sectorWeight ρ a.val*vonNeumannEntropy (conditionalDensity ρ a).matrix) := by
  rw [harlow,algebraEntropy_sector_decomposition]

end SixBirdsQGGR.OAQEC
