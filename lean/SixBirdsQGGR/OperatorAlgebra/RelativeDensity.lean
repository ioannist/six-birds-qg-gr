import SixBirdsQGGR.OperatorAlgebra.RelativeSiblings

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.RelativePackages

variable (L M : Type*) [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

theorem matterMarginal_positive (N : CMatrix (L × M) (L × M)) (hN : N.PosSemidef) :
    (matterMarginal L M N).PosSemidef := by
  have he : matterMarginal L M N=∑ g : L, N.submatrix (fun i => (g,i)) (fun i => (g,i)) := by
    ext i j
    simp [matterMarginal,Matrix.sum_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun g _ => hN.submatrix (fun i => (g,i)))

def matterObservation (ρ : Density (L × M)) : Density M where
  matrix := matterMarginal L M ρ.matrix
  positive := matterMarginal_positive L M ρ.matrix ρ.positive
  trace_one := (trace_matterMarginal L M ρ.matrix).trans ρ.trace_one

def matterLiftAll [Nonempty L] (σ : Density M) : Density (L × M) where
  matrix := matterLift L M σ.matrix
  positive := by
    apply Matrix.PosSemidef.kronecker Matrix.PosSemidef.one
    have hc : (0 : ℂ) ≤ (Fintype.card L : ℂ)⁻¹ := by positivity
    exact σ.positive.smul hc
  trace_one := by
    have hc : (Fintype.card L : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := L)
    simp [matterLift,Matrix.trace_kronecker,Matrix.trace_smul,σ.trace_one,hc]

theorem matter_all_density_section [Nonempty L] (σ : Density M) :
    matterObservation L M (matterLiftAll L M σ)=σ :=
  density_eq_of_matrix_eq (matter_section L M σ.matrix)

theorem matter_all_density_completion [Nonempty L] (ρ : Density (L × M)) :
    matterLiftAll L M (matterObservation L M ρ)=(matterChannel L M).apply ρ := by
  apply density_eq_of_matrix_eq
  exact (matterChannel_formula L M ρ.matrix).symm

theorem label_trace [Nonempty M] (N : CMatrix (L × M) (L × M)) :
    Matrix.trace (labelMap L M N)=Matrix.trace N := by
  rw [← labelChannel_formula L M N]
  exact trace_krausMap _ (labelChannel L M).complete N
theorem matter_trace [Nonempty L] (N : CMatrix (L × M) (L × M)) :
    Matrix.trace (matterMap L M N)=Matrix.trace N := by
  rw [← matterChannel_formula L M N]
  exact trace_krausMap _ (matterChannel L M).complete N

theorem label_completely_positive [Nonempty M] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : CMatrix ((L × M) × κ) ((L × M) × κ)) (hN : N.PosSemidef) :
    (matrixAmplification (labelMap L M) N).PosSemidef := by
  have he : labelMap L M=krausMap (labelChannel L M).operator := funext (fun N => (labelChannel_formula L M N).symm)
  rw [he]
  exact (labelChannel L M).completely_positive N hN
theorem matter_completely_positive [Nonempty L] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (N : CMatrix ((L × M) × κ) ((L × M) × κ)) (hN : N.PosSemidef) :
    (matrixAmplification (matterMap L M) N).PosSemidef := by
  have he : matterMap L M=krausMap (matterChannel L M).operator := funext (fun N => (matterChannel_formula L M N).symm)
  rw [he]
  exact (matterChannel L M).completely_positive N hN

end SixBirdsQGGR.RelativePackages
