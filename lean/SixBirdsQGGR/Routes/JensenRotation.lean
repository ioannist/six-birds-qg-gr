import SixBirdsQGGR.Routes.Jensen
import SixBirdsQGGR.Routes.JensenControls

noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.Jensen

def rotationProbe (z : ℝ) : CMatrix (Fin 2) (Fin 2) :=
 !![(Real.sqrt (1-z^2):ℂ),-(z:ℂ);(z:ℂ),(Real.sqrt (1-z^2):ℂ)]

theorem rotation_isometry (z : ℝ) (hz0 : -1≤z) (hz1 : z≤1) : IsEncoding (rotationProbe z) := by
 have hn : 0≤1-z^2 := by nlinarith
 have hs := Real.sq_sqrt hn
 change (rotationProbe z)ᴴ*rotationProbe z=1
 ext i j
 fin_cases i <;> fin_cases j <;>
  norm_num [rotationProbe,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    Matrix.one_apply,Complex.ext_iff] <;> nlinarith

theorem rotation_response (z : ℝ) : response zeroProbe rotationProbe oneEffect z=z^2 := by
 norm_num [response,zeroProbe,Density.pure,rotationProbe,oneEffect,Matrix.trace,
  Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,Matrix.vecMulVec,
  Matrix.of_apply,Pi.star_apply,Matrix.diagonal_apply,Matrix.one_apply]
 ring

theorem mean_interval {A : Type*} [Fintype A] (p : Law A) (s : A → ℝ)
 (hs : ∀ a, -1≤s a ∧ s a≤1) : -1≤ mean p s ∧ mean p s≤1 := by
 have hlo : (∑ a,p.mass a*(-1))≤ mean p s := by
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (hs a).1 (p.nonneg a)
 have hhi : mean p s≤∑ a,p.mass a*1 := by
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (hs a).2 (p.nonneg a)
 simp only [← Finset.sum_mul,p.total,one_mul] at hlo hhi
 exact ⟨hlo,hhi⟩

/-- Uniform actual quantum realization for every bounded finite source family,
including arbitrary real weights, zero masses and repeated source values. -/
theorem bounded_quantum_jensen {I A : Type*} [Fintype I] [DecidableEq I]
 [Fintype A] [DecidableEq A] (labels : I → A) (ρ : Density I) (s : A → ℝ)
 (hs : ∀ a, -1≤s a ∧ s a≤1) :
 (Matrix.trace (((1:CMatrix I I)⊗ₖ oneEffect)*
  (probeOutput ρ zeroProbe (fun i=>rotationProbe (s (labels i)))
    (fun i=>rotation_isometry _ (hs (labels i)).1 (hs (labels i)).2)).matrix)).re-
 (Matrix.trace (oneEffect*(zeroProbe.encode (rotationProbe (mean (sectorLaw labels ρ) s))
   (rotation_isometry _ (mean_interval _ _ hs).1 (mean_interval _ _ hs).2)).matrix)).re =
 variance (sectorLaw labels ρ) s := by
 have hc (z : ℝ) : response zeroProbe rotationProbe oneEffect z=quadratic 0 0 2 z := by
  rw [rotation_response]
  unfold quadratic
  ring
 have h := physical_quantum_defect labels ρ zeroProbe s rotationProbe oneEffect oneEffect_hermitian
  (fun a=>rotation_isometry _ (hs a).1 (hs a).2)
  (rotation_isometry _ (mean_interval _ _ hs).1 (mean_interval _ _ hs).2)
  0 0 2 (fun a=>hc (s a)) (hc _)
 norm_num at h
 exact h

end SixBirdsQGGR.Routes.Jensen
