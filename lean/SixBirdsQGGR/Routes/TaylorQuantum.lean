import SixBirdsQGGR.Routes.TaylorRemainder
import SixBirdsQGGR.Routes.Jensen

noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.TaylorRemainder
open Jensen
variable {I A K : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
 [Fintype K] [DecidableEq K]

/-- The response here is the actual quantum matrix readout, not a separately
stipulated sector mixture or a polynomial surrogate. -/
theorem quantum_readout_remainder (labels : I → A) (ρ : Density I) (τ : Density K)
 (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) (κ M : ℝ) (hM : 0≤M)
 (N : Set ℝ) (hN : IsOpen N) (hhull : sourceHull s⊆N)
 (hf : ContDiffOn ℝ 2 (response τ U O) N)
 (hcurv : ∀ t ∈ sourceHull s,
  |deriv (deriv (response τ U O)) t-κ|≤M*|t-mean (sectorLaw labels ρ) s|) :
 |(actualReadout ρ τ (fun i=>U (s (labels i))) O-
   response τ U O (mean (sectorLaw labels ρ) s))-(κ/2)*variance (sectorLaw labels ρ) s| ≤
 (M/6)*thirdMoment (sectorLaw labels ρ) s := by
 rw [actual_sector_mixture]
 exact c2_neighborhood_remainder (sectorLaw labels ρ) s (response τ U O) κ M hM N hN hhull hf hcurv

/-- Both routes are actual normalized quantum output densities, retaining the
original source-hull radial curvature hypothesis and the 1/6 coefficient. -/
theorem physical_readout_remainder (labels : I → A) (ρ : Density I) (τ : Density K)
 (s : A → ℝ) (U : ℝ → CMatrix K K) (O : CMatrix K K) (_hO : O.IsHermitian)
 (hU : ∀ z ∈ sourceHull s, IsEncoding (U z)) (κ M : ℝ) (hM : 0≤M)
 (N : Set ℝ) (hN : IsOpen N) (hhull : sourceHull s⊆N)
 (hf : ContDiffOn ℝ 2 (response τ U O) N)
 (hcurv : ∀ t ∈ sourceHull s,
  |deriv (deriv (response τ U O)) t-κ|≤M*|t-mean (sectorLaw labels ρ) s|) :
 |((Matrix.trace (((1:CMatrix I I)⊗ₖ O)*
   (probeOutput ρ τ (fun i=>U (s (labels i)))
     (fun i=>hU _ (subset_convexHull ℝ (Set.range s) ⟨labels i,rfl⟩))).matrix)).re-
   (Matrix.trace (O*(τ.encode (U (mean (sectorLaw labels ρ) s))
      (hU _ (mean_mem_sourceHull _ _))).matrix)).re)-
   (κ/2)*variance (sectorLaw labels ρ) s| ≤ (M/6)*thirdMoment (sectorLaw labels ρ) s := by
 change |(actualReadout ρ τ (fun i=>U (s (labels i))) O-
   (Matrix.trace (O*(U (mean (sectorLaw labels ρ) s)*τ.matrix*
     (U (mean (sectorLaw labels ρ) s))ᴴ))).re)-
   (κ/2)*variance (sectorLaw labels ρ) s| ≤ _
 rw [← response_actual]
 exact quantum_readout_remainder labels ρ τ s U O κ M hM N hN hhull hf hcurv

end SixBirdsQGGR.Routes.TaylorRemainder
