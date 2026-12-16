import SixBirdsQGGR.Routes.TaylorControls
import SixBirdsQGGR.Routes.JensenRotation

noncomputable section
open Set MeasureTheory
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Routes.TaylorRemainder
open Jensen

def quarticProbe (z : ℝ) : CMatrix (Fin 2) (Fin 2) := rotationProbe (z^2)

theorem quartic_isometry (z : ℝ) (hz0 : -1≤z) (hz1 : z≤1) : IsEncoding (quarticProbe z) := by
 apply rotation_isometry
 · nlinarith [sq_nonneg z]
 · nlinarith

theorem quartic_response (z : ℝ) : response zeroProbe quarticProbe oneEffect z=z^4 := by
 change response zeroProbe rotationProbe oneEffect (z^2)=z^4
 rw [rotation_response]
 ring

theorem quartic_response_function : response zeroProbe quarticProbe oneEffect=(fun z:ℝ=>z^4) :=
 funext quartic_response

theorem quartic_response_hasDeriv (z : ℝ) :
 HasDerivAt (response zeroProbe quarticProbe oneEffect) (4*z^3) z := by
 rw [quartic_response_function]
 convert (hasDerivAt_id z).pow 4 using 1 <;> simp <;> ring

theorem quartic_response_second (z : ℝ) :
 deriv (deriv (response zeroProbe quarticProbe oneEffect)) z=12*z^2 := by
 have he : deriv (response zeroProbe quarticProbe oneEffect)=(fun t:ℝ=>4*t^3) :=
  funext (fun t=>(quartic_response_hasDeriv t).deriv)
 rw [he]
 have h := (((hasDerivAt_id z).pow 3).const_mul 4).deriv
 convert h using 1 <;> simp <;> ring

theorem bounded_sourceHull {A : Type*} [Fintype A] (s : A → ℝ)
 (hs : ∀ a, -1≤s a ∧ s a≤1) : sourceHull s⊆Icc (-1:ℝ) 1 := by
 apply convexHull_min _ (convex_Icc (-1:ℝ) 1)
 rintro _ ⟨a,rfl⟩
 exact hs a

theorem quartic_radial_curvature {A : Type*} [Fintype A] (p : Law A) (s : A → ℝ)
 (hs : ∀ a, -1≤s a ∧ s a≤1) (t : ℝ) (ht : t∈sourceHull s) :
 |deriv (deriv (response zeroProbe quarticProbe oneEffect)) t-12*(mean p s)^2|≤
  24* |t-mean p s| := by
 rw [quartic_response_second]
 have htb := bounded_sourceHull s hs ht
 have hmb := mean_interval p s hs
 have hsum : |t+mean p s|≤2 := abs_le.mpr ⟨by linarith [htb.1,hmb.1],by linarith [htb.2,hmb.2]⟩
 have he : 12*t^2-12*(mean p s)^2=12*(t-mean p s)*(t+mean p s) := by ring
 rw [he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<12)]
 calc
  _ ≤ 12* |t-mean p s| *2 := mul_le_mul_of_nonneg_left hsum (by positivity)
  _ = 24* |t-mean p s| := by ring

/-- An actual normalized nonquadratic quantum family realizes the original
remainder on every finite bounded source and every real law of center weights. -/
theorem quartic_physical_remainder {I A : Type*} [Fintype I] [DecidableEq I]
 [Fintype A] [DecidableEq A] (labels : I → A) (ρ : Density I) (s : A → ℝ)
 (hs : ∀ a, -1≤s a ∧ s a≤1) :
 |((Matrix.trace (((1:CMatrix I I)⊗ₖ oneEffect)*
   (probeOutput ρ zeroProbe (fun i=>quarticProbe (s (labels i)))
    (fun i=>quartic_isometry _ (hs (labels i)).1 (hs (labels i)).2)).matrix)).re-
   (Matrix.trace (oneEffect*(zeroProbe.encode (quarticProbe (mean (sectorLaw labels ρ) s))
    (quartic_isometry _ (mean_interval _ _ hs).1 (mean_interval _ _ hs).2)).matrix)).re)-
   ((12*(mean (sectorLaw labels ρ) s)^2)/2)*variance (sectorLaw labels ρ) s| ≤
 (24/6)*thirdMoment (sectorLaw labels ρ) s := by
 have hU (z : ℝ) (hz : z∈sourceHull s) : IsEncoding (quarticProbe z) :=
  quartic_isometry z (bounded_sourceHull s hs hz).1 (bounded_sourceHull s hs hz).2
 have hC : ContDiffOn ℝ 2 (response zeroProbe quarticProbe oneEffect) Set.univ := by
  rw [quartic_response_function]
  fun_prop
 exact physical_readout_remainder labels ρ zeroProbe s quarticProbe oneEffect oneEffect_hermitian
  hU (12*(mean (sectorLaw labels ρ) s)^2) 24 (by norm_num)
  Set.univ isOpen_univ (by intro _ _; trivial) hC
  (quartic_radial_curvature (sectorLaw labels ρ) s hs)

end SixBirdsQGGR.Routes.TaylorRemainder
