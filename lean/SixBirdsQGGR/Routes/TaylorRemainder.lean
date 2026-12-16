import SixBirdsQGGR.Routes.TaylorRadial
import SixBirdsQGGR.Routes.JensenFinite

noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval
namespace SixBirdsQGGR.Routes.TaylorRemainder
open Jensen
variable {A : Type*} [Fintype A]

def sourceHull (s : A → ℝ) : Set ℝ := convexHull ℝ (Set.range s)
def thirdMoment (p : Law A) (s : A → ℝ) : ℝ := ∑ a,p.mass a*|s a-mean p s|^3

theorem sourceHull_closed (s : A → ℝ) : IsClosed (sourceHull s) :=
 (Set.finite_range s).isCompact_convexHull.isClosed

theorem mean_mem_sourceHull (p : Law A) (s : A → ℝ) : mean p s ∈ sourceHull s := by
 have h := (convex_convexHull ℝ (Set.range s)).sum_mem
  (fun a (_ : a∈Finset.univ)=>p.nonneg a) p.total
  (fun a (_ : a∈Finset.univ)=>subset_convexHull ℝ (Set.range s) ⟨a,rfl⟩)
 simpa only [smul_eq_mul] using h

theorem centered_first_moment (p : Law A) (s : A → ℝ) :
 (∑ a,p.mass a*(s a-mean p s))=0 := by
 simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,p.total,one_mul]
 exact sub_self _

theorem residual_sum_return (p : Law A) (s : A → ℝ) (f : ℝ → ℝ) (κ : ℝ) :
 defect p s f-(κ/2)*variance p s = ∑ a,p.mass a*residual f (mean p s) κ (s a) := by
 have ht (a : A) : p.mass a*residual f (mean p s) κ (s a) =
  p.mass a*f (s a)-f (mean p s)*p.mass a-
  deriv f (mean p s)*(p.mass a*(s a-mean p s))-
  (κ/2)*(p.mass a*(s a-mean p s)^2) := by unfold residual; ring
 simp_rw [ht]
 rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
  ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,p.total,centered_first_moment]
 unfold defect variance
 ring

/-- Original finite-law return with the actual radial curvature premise on the
entire listed source hull. It allows zero masses and repeated source values. -/
theorem finite_jensen_remainder (p : Law A) (s : A → ℝ) (f : ℝ → ℝ) (κ M : ℝ) (hM : 0≤M)
 (hD : ∀ t ∈ sourceHull s, HasDerivAt f (deriv f t) t)
 (hDD : ∀ t ∈ sourceHull s, HasDerivAt (deriv f) (deriv (deriv f) t) t)
 (hC : ContinuousOn (deriv (deriv f)) (sourceHull s))
 (hcurv : ∀ t ∈ sourceHull s, |deriv (deriv f) t-κ|≤M*|t-mean p s|) :
 |defect p s f-(κ/2)*variance p s|≤(M/6)*thirdMoment p s := by
 have hp (a : A) : |residual f (mean p s) κ (s a)|≤(M/6)*|s a-mean p s|^3 := by
  have ha : s a∈sourceHull s := subset_convexHull ℝ (Set.range s) ⟨a,rfl⟩
  have hsub := (convex_convexHull ℝ (Set.range s)).ordConnected.uIcc_subset
   (mean_mem_sourceHull p s) ha
  exact radial_taylor_bound f (mean p s) (s a) κ M hM
   (fun t ht=>hD t (hsub ht)) (fun t ht=>hDD t (hsub ht))
   (hC.mono hsub) (fun t ht=>hcurv t (hsub ht))
 rw [residual_sum_return]
 calc
  _ ≤ ∑ a,|p.mass a*residual f (mean p s) κ (s a)| := Finset.abs_sum_le_sum_abs _ _
  _ = ∑ a,p.mass a*|residual f (mean p s) κ (s a)| := by
   simp only [abs_mul,abs_of_nonneg (p.nonneg _)]
  _ ≤ ∑ a,p.mass a*((M/6)*|s a-mean p s|^3) :=
   Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (hp a) (p.nonneg a))
  _ = (M/6)*thirdMoment p s := by
   unfold thirdMoment
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro a _
   ring

/-- A conventional C² hypothesis on an open neighborhood derives the actual
first/second derivative and continuity premises, without any f''' condition. -/
theorem c2_neighborhood_remainder (p : Law A) (s : A → ℝ) (f : ℝ → ℝ) (κ M : ℝ)
 (hM : 0≤M) (U : Set ℝ) (hU : IsOpen U) (hhull : sourceHull s⊆U)
 (hf : ContDiffOn ℝ 2 f U)
 (hcurv : ∀ t ∈ sourceHull s, |deriv (deriv f) t-κ|≤M*|t-mean p s|) :
 |defect p s f-(κ/2)*variance p s|≤(M/6)*thirdMoment p s := by
 have hf' : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
 apply finite_jensen_remainder p s f κ M hM
 · intro t ht
   exact (hf.differentiableOn (by norm_num)).hasDerivAt (hU.mem_nhds (hhull ht))
 · intro t ht
   exact (hf'.differentiableOn (by norm_num)).hasDerivAt (hU.mem_nhds (hhull ht))
 · exact (hf'.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hhull
 · exact hcurv

end SixBirdsQGGR.Routes.TaylorRemainder
