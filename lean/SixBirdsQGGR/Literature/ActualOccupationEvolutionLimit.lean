import SixBirdsQGGR.Literature.ActualCutoffEvolutionMoments
import Mathlib.Topology.MetricSpace.Cauchy

/-! P6396 SOURCE ONLY / UNCOMPILED. Uniform-in-time strong occupation
limit on the SAME physical Fock; both endpoint inverse products are earned.
ROOT alone compiles. Graph convergence, the uncut strong equation and general
two-time/cocycle claims are deliberately not exported by this packet. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology
open Set Filter

namespace SixBirdsQGGR.Literature.ActualOccupationEvolutionLimit
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators
open BoundedVolterraEvolution ActualCutoffEvolutionMoments

local instance limitFockNormed : NormedAddCommGroup Fock := evolutionFockNormed
local instance limitFockSeminormed : SeminormedAddCommGroup Fock := evolutionFockSeminormed
local instance limitFockAddGroup : AddCommGroup Fock := evolutionFockAddGroup
local instance limitFockAddMonoid : AddCommMonoid Fock := evolutionFockAddMonoid
local instance limitFockInner : InnerProductSpace ℂ Fock := evolutionFockInner
local instance limitFockComplex : NormedSpace ℂ Fock := evolutionFockComplex
local instance limitFockModule : Module ℂ Fock := evolutionFockModule
local instance limitFockReal : NormedSpace ℝ Fock := evolutionFockReal
local instance limitFockRealModule : Module ℝ Fock := evolutionFockRealModule
local instance limitPairComplex : NormedSpace ℂ PairTensor := evolutionPairComplex
local instance limitPairModule : Module ℂ PairTensor := evolutionPairModule

/-- Only independently specified coefficient primitives and their true
selfadjointness are packaged here. No evolution or target estimate is data. -/
structure Coefficients (T : ℝ) where
  nu : Curves T ℝ
  A : Curves T OneOp
  B : Curves T OneOp
  C : Curves T PairTensor
  selfAdjointA : ∀ t, IsSelfAdjoint (A t)
  selfAdjointB : ∀ t, IsSelfAdjoint (B t)

variable {T : ℝ}

def sourceSize (P : Coefficients T) : ℝ := ‖P.nu‖ + ‖P.A‖ + ‖P.B‖ + 2*‖P.C‖

private theorem sourceSize_nonneg (P : Coefficients T) : 0 ≤ sourceSize P := by
  unfold sourceSize; positivity

private theorem hSize_le (P : Coefficients T) (t : Window T) :
    hSize (P.nu t) (P.A t) (P.B t) (P.C t) ≤ sourceSize P := by
  unfold hSize sourceSize
  have hn := P.nu.norm_coe_le_norm t
  rw [Real.norm_eq_abs] at hn
  linarith [P.A.norm_coe_le_norm t, P.B.norm_coe_le_norm t, P.C.norm_coe_le_norm t]

def cutoffCurve (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T) (L : ℕ) :
    Fock →L[ℂ] Curves T Fock :=
  solutionMap hT (physicalGenerator hbar L P.nu P.A P.B P.C)

@[simp] theorem cutoffCurve_apply (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (L : ℕ) (x : Fock) (t : Window T) :
    cutoffCurve hT hbar P L x t = physicalEvolution hT hbar L P.nu P.A P.B P.C t x := rfl

theorem cutoffCurve_contracts (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (L : ℕ) (x : Fock) : ‖cutoffCurve hT hbar P L x‖ ≤ ‖x‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg x)).mpr
  intro t
  exact (physicalEvolution_norm hT hbar L P.nu P.A P.B P.C
    P.selfAdjointA P.selfAdjointB x t).le

private theorem cutoffCurve_dist_le (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (L : ℕ) (x y : Fock) :
    dist (cutoffCurve hT hbar P L x) (cutoffCurve hT hbar P L y) ≤ dist x y := by
  simpa only [dist_eq_norm, ← map_sub] using cutoffCurve_contracts hT hbar P L (x-y)

section ForcedEnergy
set_option maxHeartbeats 200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

private theorem inner_energy_norm (y : H) : ‖inner ℂ y y‖ = ‖y‖^2 := by
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

/-- A deliberately coarse but cap-independent forced skew-energy law.
Young's inequality removes the norm-at-zero issue without dividing by ||f||.
This is an independent law on arbitrary actual strong curves. -/
private theorem forced_skew_bound (hT : 0 ≤ T) (K : Curves T (H →L[ℂ] H))
    (hskew : ∀ t : Window T, ∀ u v : H,
      inner ℂ (K t u) v + inner ℂ u (K t v) = 0)
    (f : Curves T H) (r : Window T → H) (F : ℝ) (hF : 0 ≤ F)
    (h0 : f (initialPoint T hT) = 0)
    (hf : ∀ t : Window T, HasDerivWithinAt (extend hT f)
      (K t (f t) + r t) (Window T) (t : ℝ))
    (hr : ∀ t, ‖r t‖ ≤ F) (t : Window T) : ‖f t‖ ≤ F * Real.exp T := by
  let y := extend hT f
  let e : ℝ → ℂ := fun u => inner ℂ (y u) (y u)
  let d : ℝ → ℂ := fun u => inner ℂ (y u) (r (clip T hT u)) +
    inner ℂ (r (clip T hT u)) (y u)
  have hy (s : Window T) : y s = f s := extend_on_window hT f s
  have hd (u : ℝ) (hu : u ∈ Window T) : HasDerivWithinAt e (d u) (Window T) u := by
    let s : Window T := ⟨u,hu⟩
    have hi := (hf s).inner ℂ (hf s)
    have hc : clip T hT u = s := by
      exact projIcc_of_mem hT hu
    have hv : inner ℂ (y u) (K s (f s) + r s) +
        inner ℂ (K s (f s) + r s) (y u) = d u := by
      rw [hy s, inner_add_right, inner_add_left]
      dsimp [d]
      rw [hc, hy s]
      linear_combination hskew s (f s) (f s)
    change HasDerivWithinAt e
      (inner ℂ (y u) (K s (f s)+r s) + inner ℂ (K s (f s)+r s) (y u)) _ u at hi
    exact hv ▸ hi
  have hdb (u : ℝ) (hu : u ∈ Window T) : ‖d u‖ ≤ 1*‖e u‖+F^2 := by
    have hb := hr (clip T hT u)
    have hnorm : ‖d u‖ ≤ 2*‖y u‖*F := by
      calc
        _ ≤ ‖inner ℂ (y u) (r (clip T hT u))‖ +
            ‖inner ℂ (r (clip T hT u)) (y u)‖ := norm_add_le _ _
        _ ≤ ‖y u‖*‖r (clip T hT u)‖ + ‖r (clip T hT u)‖*‖y u‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ ‖y u‖*F + F*‖y u‖ := add_le_add
          (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
        _ = _ := by ring
    dsimp [e]
    rw [inner_energy_norm]
    nlinarith [sq_nonneg (‖y u‖-F)]
  have he0 : ‖e 0‖ ≤ 0 := by
    have hy0 : y 0 = 0 := (hy (initialPoint T hT)).trans h0
    simp only [e, hy0, inner_zero_left, norm_zero, le_refl]
  have hright : ∀ u ∈ Ico (0 : ℝ) T, HasDerivWithinAt e (d u) (Ici u) u := by
    intro u hu
    exact (hd u ⟨hu.1,hu.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (y.continuous.inner y.continuous).continuousOn hright he0
    (fun u hu => hdb u ⟨hu.1,hu.2.le⟩) (t : ℝ) t.property
  have hs : ‖f t‖^2 ≤ F^2*(Real.exp (t : ℝ)-1) := by
    simpa only [gronwallBound, one_ne_zero, ↓reduceIte, one_mul, zero_mul,
      zero_add, div_one, sub_zero, e, inner_energy_norm, hy] using hg
  have hfac : Real.exp (t : ℝ)-1 ≤ (Real.exp T)^2 := by
    have ht := Real.exp_le_exp.mpr t.property.2
    have hTexp : 1 ≤ Real.exp T := Real.one_le_exp_iff.mpr hT
    nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hF (Real.exp_pos _).le)).mp
  simpa only [mul_pow] using hs.trans
    (mul_le_mul_of_nonneg_left hfac (sq_nonneg F))

end ForcedEnergy

/-- The two tails of H-H_L are used before taking any limit. -/
private theorem hamiltonian_difference_graph2 (P : Coefficients T) (L M : ℕ)
    (hL : 2 ≤ L) (hM : 2 ≤ M) (t : Window T) (w : Graph 2) :
    ‖(cutoffHamiltonian L (P.nu t) (P.A t) (P.B t) (P.C t) -
      cutoffHamiltonian M (P.nu t) (P.A t) (P.B t) (P.C t)) (embedGraph 2 w)‖ ≤
      (2*sourceSize P)*(1/(L:ℝ)+1/(M:ℝ))*‖w‖ := by
  let H := physicalH (P.nu t) (P.A t) (P.B t) (P.C t) (graphInclusion 1 2 w)
  have htailL := cutoffTail_bound 2 L (by omega) hL (P.nu t) (P.A t) (P.B t) (P.C t) w
  have htailM := cutoffTail_bound 2 M (by omega) hM (P.nu t) (P.A t) (P.B t) (P.C t) w
  simp only [show 2-1=1 from rfl, pow_one] at htailL htailM
  calc
    _ = ‖(H-cutoffHamiltonian M (P.nu t) (P.A t) (P.B t) (P.C t) (embedGraph 2 w)) -
        (H-cutoffHamiltonian L (P.nu t) (P.A t) (P.B t) (P.C t) (embedGraph 2 w))‖ := by
      congr 1
      simp only [ContinuousLinearMap.sub_apply]
      abel
    _ ≤ ‖H-cutoffHamiltonian M (P.nu t) (P.A t) (P.B t) (P.C t) (embedGraph 2 w)‖ +
        ‖H-cutoffHamiltonian L (P.nu t) (P.A t) (P.B t) (P.C t) (embedGraph 2 w)‖ := norm_sub_le _ _
    _ ≤ (2*hSize (P.nu t) (P.A t) (P.B t) (P.C t)/(M:ℝ))*‖w‖ +
        (2*hSize (P.nu t) (P.A t) (P.B t) (P.C t)/(L:ℝ))*‖w‖ := add_le_add htailM htailL
    _ ≤ (2*sourceSize P/(M:ℝ))*‖w‖+(2*sourceSize P/(L:ℝ))*‖w‖ := by
      gcongr <;> exact hSize_le P t
    _ = _ := by ring

private theorem physical_generator_difference_graph2 (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (L M : ℕ) (hL : 2 ≤ L) (hM : 2 ≤ M)
    (t : Window T) (w : Graph 2) :
    ‖(physicalGenerator hbar L P.nu P.A P.B P.C t -
      physicalGenerator hbar M P.nu P.A P.B P.C t) (embedGraph 2 w)‖ ≤
      (2*sourceSize P/hbar)*(1/(L:ℝ)+1/(M:ℝ))*‖w‖ := by
  have hn : ‖phaseRate hbar‖ = 1/hbar := by
    simp [phaseRate, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhbar]
  change ‖phaseRate hbar • (cutoffHamiltonian L (P.nu t) (P.A t) (P.B t) (P.C t) (embedGraph 2 w)) -
    phaseRate hbar • (cutoffHamiltonian M (P.nu t) (P.A t) (P.B t) (P.C t) (embedGraph 2 w))‖ ≤ _
  rw [← smul_sub, norm_smul, hn]
  exact (mul_le_mul_of_nonneg_left
    (hamiltonian_difference_graph2 P L M hL hM t w) (by positivity)).trans_eq (by ring)

/-- Coarse uniform constant; unlike the cutoff generator norms it is independent of L. -/
def errorConstant (hbar : ℝ) (P : Coefficients T) : ℝ :=
  Real.exp T * (2*sourceSize P/hbar) * Real.exp (momentRate hbar 2 P.C*T)

private theorem errorConstant_nonneg (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T) :
    0 ≤ errorConstant hbar P := by
  unfold errorConstant
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (mul_nonneg (by norm_num) (sourceSize_nonneg P)) hhbar.le)) (Real.exp_pos _).le

/-- Actual cutoff trajectories are uniformly Cauchy on physical D2 data.
No evolution equality, force bound or target estimate is assumed. -/
theorem cutoffCurve_difference_bound (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (L M : ℕ) (hL : 2 ≤ L) (hM : 2 ≤ M) (w : Graph 2) :
    ‖cutoffCurve hT hbar P L (embedGraph 2 w) - cutoffCurve hT hbar P M (embedGraph 2 w)‖ ≤
      errorConstant hbar P * (1/(L:ℝ)+1/(M:ℝ))*‖w‖ := by
  let x := embedGraph 2 w
  let f := cutoffCurve hT hbar P L x - cutoffCurve hT hbar P M x
  let K := physicalGenerator hbar L P.nu P.A P.B P.C
  let J := physicalGenerator hbar M P.nu P.A P.B P.C
  let r : Window T → Fock := fun t => (K t-J t) (cutoffCurve hT hbar P M x t)
  let F := (2*sourceSize P/hbar)*(1/(L:ℝ)+1/(M:ℝ))*
    Real.exp (momentRate hbar 2 P.C*T)*‖w‖
  have hsize : 0 ≤ sourceSize P := sourceSize_nonneg P
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hf0 : f (initialPoint T hT) = 0 := by
    change physicalEvolution hT hbar L P.nu P.A P.B P.C (initialPoint T hT) x -
      physicalEvolution hT hbar M P.nu P.A P.B P.C (initialPoint T hT) x = 0
    exact (congrArg₂ (fun a b : Fock => a-b)
      (physicalEvolution_zero hT hbar L P.nu P.A P.B P.C x)
      (physicalEvolution_zero hT hbar M P.nu P.A P.B P.C x)).trans (sub_self x)
  have hfd (t : Window T) : HasDerivWithinAt (extend hT f)
      (K t (f t)+r t) (Window T) (t : ℝ) := by
    have hd := (solution_hasDerivWithinAt hT K x t).sub (solution_hasDerivWithinAt hT J x t)
    have hv : K t (cutoffCurve hT hbar P L x t)-J t (cutoffCurve hT hbar P M x t) =
        K t (f t)+r t := by
      dsimp [f,r]
      simp only [ContinuousMap.sub_apply,map_sub,ContinuousLinearMap.sub_apply]
      abel
    change HasDerivWithinAt (extend hT f)
      (K t (cutoffCurve hT hbar P L x t)-J t (cutoffCurve hT hbar P M x t))
      (Window T) (t : ℝ) at hd
    rw [hv] at hd
    exact hd
  have hr (t : Window T) : ‖r t‖ ≤ F := by
    have he : cutoffCurve hT hbar P M x t =
        embedGraph 2 (graphEvolution hT hbar 2 M P.nu P.A P.B P.C t w) :=
      (graphEvolution_physical hT hbar 2 M P.nu P.A P.B P.C w t).symm
    change ‖(K t-J t) (cutoffCurve hT hbar P M x t)‖ ≤ F
    rw [he]
    calc
      _ ≤ (2*sourceSize P/hbar)*(1/(L:ℝ)+1/(M:ℝ))*
          ‖graphEvolution hT hbar 2 M P.nu P.A P.B P.C t w‖ :=
        physical_generator_difference_graph2 hbar hhbar P L M hL hM t _
      _ ≤ (2*sourceSize P/hbar)*(1/(L:ℝ)+1/(M:ℝ))*
          (Real.exp (momentRate hbar 2 P.C*T)*‖w‖) := by
        apply mul_le_mul_of_nonneg_left
          (graphEvolution_norm_le_exp_T hT hbar hhbar 2 M P.nu P.A P.B P.C
            P.selfAdjointA P.selfAdjointB w t)
        positivity
      _ = F := by dsimp [F]; ring
  apply (ContinuousMap.norm_le _ (by
    exact mul_nonneg (mul_nonneg (errorConstant_nonneg hbar hhbar P) (by positivity)) (norm_nonneg w))).mpr
  intro t
  exact (forced_skew_bound hT K
    (physicalGenerator_skew hbar L P.nu P.A P.B P.C P.selfAdjointA P.selfAdjointB)
    f r F hF hf0 hfd hr t).trans_eq (by unfold F errorConstant; ring)

private theorem reciprocal_cap_tendsto :
    Tendsto (fun n : ℕ => 1/((n+2:ℕ):ℝ)) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 2).mpr tendsto_one_div_atTop_nhds_zero_nat

/-- n+2 merely enumerates every original cap L>=2, without changing R_L. -/
theorem cutoffCurve_cauchy_graph2 (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (w : Graph 2) :
    CauchySeq (fun n : ℕ => cutoffCurve hT hbar P (n+2) (embedGraph 2 w)) := by
  let D := errorConstant hbar P * ‖w‖
  have hD : 0 ≤ D := mul_nonneg (errorConstant_nonneg hbar hhbar P) (norm_nonneg w)
  apply cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2*D*(1/((N+2:ℕ):ℝ)))
  · intro n m N hn hm
    have hn' : 1/((n+2:ℕ):ℝ) ≤ 1/((N+2:ℕ):ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hn 2
    have hm' : 1/((m+2:ℕ):ℝ) ≤ 1/((N+2:ℕ):ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hm 2
    calc
      _ ≤ errorConstant hbar P*(1/((n+2:ℕ):ℝ)+1/((m+2:ℕ):ℝ))*‖w‖ := by
        simpa only [dist_eq_norm] using cutoffCurve_difference_bound hT hbar hhbar P
          (n+2) (m+2) (by omega) (by omega) w
      _ = D*(1/((n+2:ℕ):ℝ)+1/((m+2:ℕ):ℝ)) := by dsimp [D]; ring
      _ ≤ D*(1/((N+2:ℕ):ℝ)+1/((N+2:ℕ):ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hn' hm') hD
      _ = _ := by ring
  · simpa only [mul_zero] using reciprocal_cap_tendsto.const_mul (2*D)

/-- Density and the uniform norm-one bound promote actual D2 Cauchy
to ALL full-Fock data, with convergence in the compact-time curve norm. -/
theorem cutoffCurve_cauchy (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) :
    CauchySeq (fun n : ℕ => cutoffCurve hT hbar P (n+2) x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨v,hv⟩ := Metric.denseRange_iff.mp finiteEmbedding_denseRange x (ε/3) (by positivity)
  have hc : CauchySeq (fun n : ℕ => cutoffCurve hT hbar P (n+2) (finiteEmbedding v)) := by
    simpa only [embedGraph_core] using cutoffCurve_cauchy_graph2 hT hbar hhbar P (weightedEmbedding 2 v)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  calc
    _ ≤ dist (cutoffCurve hT hbar P (m+2) x) (cutoffCurve hT hbar P (m+2) (finiteEmbedding v)) +
        dist (cutoffCurve hT hbar P (m+2) (finiteEmbedding v))
          (cutoffCurve hT hbar P (n+2) (finiteEmbedding v)) +
        dist (cutoffCurve hT hbar P (n+2) (finiteEmbedding v)) (cutoffCurve hT hbar P (n+2) x) :=
      dist_triangle4 _ _ _ _
    _ ≤ dist x (finiteEmbedding v) +
        dist (cutoffCurve hT hbar P (m+2) (finiteEmbedding v))
          (cutoffCurve hT hbar P (n+2) (finiteEmbedding v)) + dist (finiteEmbedding v) x := by
      gcongr
      · exact cutoffCurve_dist_le hT hbar P (m+2) x _
      · exact cutoffCurve_dist_le hT hbar P (n+2) _ x
    _ < ε := by rw [dist_comm (finiteEmbedding v) x]; linarith [hN m hm n hn]

/-- Actual limit of the actual cutoff curves. Completeness earns existence;
no limit vector, function or target witness is an input. -/
def limitCurveValue (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T) (x : Fock) : Curves T Fock :=
  limUnder atTop (fun n : ℕ => cutoffCurve hT hbar P (n+2) x)

theorem cutoffCurve_tendsto (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) :
    Tendsto (fun n : ℕ => cutoffCurve hT hbar P (n+2) x) atTop
      (𝓝 (limitCurveValue hT hbar P x)) :=
  (cutoffCurve_cauchy hT hbar hhbar P x).tendsto_limUnder

private theorem limitCurveValue_bound (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) : ‖limitCurveValue hT hbar P x‖ ≤ ‖x‖ :=
  le_of_tendsto (cutoffCurve_tendsto hT hbar hhbar P x).norm
    (Eventually.of_forall (fun n => cutoffCurve_contracts hT hbar P (n+2) x))

/-- A genuine bounded linear solution-curve map on full physical Fock,
earned from the actual pointwise strong limits and uniform norm bound. -/
def sourceSolutionMap (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T) :
    Fock →L[ℂ] Curves T Fock :=
  ({ toFun := limitCurveValue hT hbar P
     map_add' := by
       intro x y
       apply tendsto_nhds_unique (cutoffCurve_tendsto hT hbar hhbar P (x+y))
       simpa only [map_add] using
         (cutoffCurve_tendsto hT hbar hhbar P x).add (cutoffCurve_tendsto hT hbar hhbar P y)
     map_smul' := by
       intro c x
       apply tendsto_nhds_unique (cutoffCurve_tendsto hT hbar hhbar P (c • x))
       simpa only [map_smul] using (cutoffCurve_tendsto hT hbar hhbar P x).const_smul c
    } : Fock →ₗ[ℂ] Curves T Fock).mkContinuous 1
      (by intro x; simpa only [one_mul] using limitCurveValue_bound hT hbar hhbar P x)

/-- Uniform compact-time strong convergence, expressed in the actual
ContinuousMap sup norm. This holds even for full-Fock data outside D2. -/
theorem cutoff_to_source_uniform (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) :
    Tendsto (fun n : ℕ => cutoffCurve hT hbar P (n+2) x) atTop
      (𝓝 (sourceSolutionMap hT hbar hhbar P x)) :=
  cutoffCurve_tendsto hT hbar hhbar P x

/-- The convergence is along ALL original natural occupation caps; the
n+2 indexing in the construction only bypassed the two finite tail exceptions. -/
theorem cutoff_to_source_all_caps (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) :
    Tendsto (fun L : ℕ => cutoffCurve hT hbar P L x) atTop
      (𝓝 (sourceSolutionMap hT hbar hhbar P x)) :=
  (tendsto_add_atTop_iff_nat 2).mp (cutoff_to_source_uniform hT hbar hhbar P x)

/-- The explicitly vanishing coarse error, for every ORIGINAL cap L>=2.
This does not claim P6351's sharper integral-exponent/error constant. -/
theorem cutoff_to_source_error_graph2 (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (L : ℕ) (hL : 2 ≤ L) (w : Graph 2) :
    ‖cutoffCurve hT hbar P L (embedGraph 2 w) -
      sourceSolutionMap hT hbar hhbar P (embedGraph 2 w)‖ ≤
      errorConstant hbar P / (L:ℝ) * ‖w‖ := by
  have hl : Tendsto (fun n : ℕ => ‖cutoffCurve hT hbar P L (embedGraph 2 w) -
      cutoffCurve hT hbar P (n+2) (embedGraph 2 w)‖) atTop
      (𝓝 ‖cutoffCurve hT hbar P L (embedGraph 2 w) -
        sourceSolutionMap hT hbar hhbar P (embedGraph 2 w)‖) :=
    ((tendsto_const_nhds : Tendsto
      (fun _ : ℕ => cutoffCurve hT hbar P L (embedGraph 2 w)) atTop
      (𝓝 (cutoffCurve hT hbar P L (embedGraph 2 w)))).sub
        (cutoff_to_source_uniform hT hbar hhbar P (embedGraph 2 w))).norm
  have hr : Tendsto (fun n : ℕ => errorConstant hbar P *
      (1/(L:ℝ)+1/((n+2:ℕ):ℝ))*‖w‖) atTop
      (𝓝 (errorConstant hbar P/(L:ℝ)*‖w‖)) := by
    convert (tendsto_const_nhds.mul (tendsto_const_nhds.add reciprocal_cap_tendsto)).mul
      tendsto_const_nhds using 1 <;> simp [div_eq_mul_inv]
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall (fun n =>
    cutoffCurve_difference_bound hT hbar hhbar P L (n+2) hL (by omega) w))

/-- Exact return to physical graph-domain data, rather than an independently
named graph vector: the RHS is the literal ||G^2 v||. -/
theorem cutoff_to_source_error_domain2 (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (L : ℕ) (hL : 2 ≤ L) (v : actualDomain 2) :
    ‖cutoffCurve hT hbar P L v - sourceSolutionMap hT hbar hhbar P v‖ ≤
      errorConstant hbar P/(L:ℝ)*‖numberPower 2 v‖ := by
  simpa only [numberPower_physical] using
    cutoff_to_source_error_graph2 hT hbar hhbar P L hL (numberPower 2 v)

def sourceEvolution (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (t : Window T) : Fock →L[ℂ] Fock :=
  (ContinuousMap.evalCLM ℂ t).comp (sourceSolutionMap hT hbar hhbar P)

theorem cutoff_to_source_pointwise (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) (t : Window T) :
    Tendsto (fun n : ℕ => physicalEvolution hT hbar (n+2) P.nu P.A P.B P.C t x)
      atTop (𝓝 (sourceEvolution hT hbar hhbar P t x)) :=
  ((ContinuousMap.evalCLM ℂ t).continuous.tendsto _).comp
    (cutoff_to_source_uniform hT hbar hhbar P x)

theorem sourceEvolution_norm (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) (t : Window T) :
    ‖sourceEvolution hT hbar hhbar P t x‖ = ‖x‖ := by
  apply tendsto_nhds_unique (cutoff_to_source_pointwise hT hbar hhbar P x t).norm
  simpa only [physicalEvolution_norm hT hbar _ P.nu P.A P.B P.C
    P.selfAdjointA P.selfAdjointB] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ‖x‖) atTop (𝓝 ‖x‖))

theorem sourceEvolution_zero (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) :
    sourceEvolution hT hbar hhbar P (initialPoint T hT) x = x := by
  apply tendsto_nhds_unique (cutoff_to_source_pointwise hT hbar hhbar P x _)
  have he : (fun n : ℕ => physicalEvolution hT hbar (n+2) P.nu P.A P.B P.C
      (initialPoint T hT) x) = (fun _ : ℕ => x) := by
    funext n
    exact physicalEvolution_zero hT hbar (n+2) P.nu P.A P.B P.C x
  rw [he]
  exact tendsto_const_nhds

/-- Literal reversed coefficients: -(nu,A,B,C)(T-t). These are actual
coefficient paths again, so the SAME occupation-limit construction applies. -/
def Coefficients.reverse (P : Coefficients T) : Coefficients T where
  nu := -(P.nu.comp (reflection T))
  A := -(P.A.comp (reflection T))
  B := -(P.B.comp (reflection T))
  C := -(P.C.comp (reflection T))
  selfAdjointA := fun t => (P.selfAdjointA (reflection T t)).neg
  selfAdjointB := fun t => (P.selfAdjointB (reflection T t)).neg

private theorem cutoffHamiltonian_zero (L : ℕ) :
    cutoffHamiltonian L 0 0 0 0 = 0 := by
  simpa only [sub_self] using cutoffHamiltonian_sub L 0 0 0 0 0 0 0 0

private theorem cutoffHamiltonian_neg (L : ℕ) (nu : ℝ) (A B : OneOp) (C : PairTensor) :
    cutoffHamiltonian L (-nu) (-A) (-B) (-C) = -cutoffHamiltonian L nu A B C := by
  simpa only [zero_sub, cutoffHamiltonian_zero] using
    cutoffHamiltonian_sub L 0 nu 0 0 A B 0 C

theorem reverse_physicalGenerator (hbar : ℝ) (P : Coefficients T) (L : ℕ) :
    physicalGenerator hbar L P.reverse.nu P.reverse.A P.reverse.B P.reverse.C =
      reverseGenerator (physicalGenerator hbar L P.nu P.A P.B P.C) := by
  ext t x
  change phaseRate hbar • cutoffHamiltonian L (-P.nu (reflection T t))
    (-P.A (reflection T t)) (-P.B (reflection T t)) (-P.C (reflection T t)) x =
      -(phaseRate hbar • cutoffHamiltonian L (P.nu (reflection T t))
        (P.A (reflection T t)) (P.B (reflection T t)) (P.C (reflection T t)) x)
  rw [cutoffHamiltonian_neg]
  simp

section StrongInverse
set_option maxHeartbeats 200000
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Passing a product to a strong limit requires a moving-input estimate.
The uniform contraction bound supplies it explicitly; no operator-norm
convergence or isometric-limit surjectivity is presumed. -/
private theorem strong_inverse_product (F G : ℕ → H →L[ℂ] H) (U V : H →L[ℂ] H)
    (hF : ∀ n x, ‖F n x‖ ≤ ‖x‖)
    (hU : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (U x)))
    (hV : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (V x)))
    (hprod : ∀ n x, F n (G n x) = x) (x : H) : U (V x) = x := by
  have hb (n : ℕ) : ‖x-U (V x)‖ ≤ ‖G n x-V x‖+‖F n (V x)-U (V x)‖ := by
    calc
      _ = ‖F n (G n x)-U (V x)‖ := by rw [hprod]
      _ ≤ ‖F n (G n x)-F n (V x)‖+‖F n (V x)-U (V x)‖ := by
        have he : F n (G n x)-U (V x) =
            (F n (G n x)-F n (V x))+(F n (V x)-U (V x)) := by abel
        rw [he]
        exact norm_add_le _ _
      _ ≤ ‖G n x-V x‖+‖F n (V x)-U (V x)‖ := by
        rw [← map_sub]
        exact add_le_add (hF n (G n x-V x)) le_rfl
  have hz : Tendsto (fun n => ‖G n x-V x‖+‖F n (V x)-U (V x)‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, add_zero] using
      ((hV x).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => V x)
        atTop (𝓝 (V x)))).norm.add
          ((hU (V x)).sub (tendsto_const_nhds : Tendsto
            (fun _ : ℕ => U (V x)) atTop (𝓝 (U (V x))))).norm
  have he := le_of_tendsto_of_tendsto tendsto_const_nhds hz (Eventually.of_forall hb)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))).symm

end StrongInverse

/-- BOTH exact cutoff products pass to the earned full-Fock strong limits. -/
theorem source_forward_reverse (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) :
    sourceEvolution hT hbar hhbar P (terminalPoint T hT)
      (sourceEvolution hT hbar hhbar P.reverse (terminalPoint T hT) x) = x := by
  apply strong_inverse_product
    (fun n => physicalEvolution hT hbar (n+2) P.nu P.A P.B P.C (terminalPoint T hT))
    (fun n => physicalEvolution hT hbar (n+2) P.reverse.nu P.reverse.A P.reverse.B P.reverse.C
      (terminalPoint T hT))
    (sourceEvolution hT hbar hhbar P (terminalPoint T hT))
    (sourceEvolution hT hbar hhbar P.reverse (terminalPoint T hT))
    (fun n y => (physicalEvolution_norm hT hbar (n+2) P.nu P.A P.B P.C
      P.selfAdjointA P.selfAdjointB y _).le)
    (fun y => cutoff_to_source_pointwise hT hbar hhbar P y _)
    (fun y => cutoff_to_source_pointwise hT hbar hhbar P.reverse y _) _ x
  intro n y
  change propagator hT (physicalGenerator hbar (n+2) P.nu P.A P.B P.C) _
    (propagator hT (physicalGenerator hbar (n+2) P.reverse.nu P.reverse.A P.reverse.B P.reverse.C) _ y) = y
  rw [reverse_physicalGenerator]
  exact propagator_forward_reverse hT _ y

theorem source_reverse_forward (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) :
    sourceEvolution hT hbar hhbar P.reverse (terminalPoint T hT)
      (sourceEvolution hT hbar hhbar P (terminalPoint T hT) x) = x := by
  apply strong_inverse_product
    (fun n => physicalEvolution hT hbar (n+2) P.reverse.nu P.reverse.A P.reverse.B P.reverse.C
      (terminalPoint T hT))
    (fun n => physicalEvolution hT hbar (n+2) P.nu P.A P.B P.C (terminalPoint T hT))
    (sourceEvolution hT hbar hhbar P.reverse (terminalPoint T hT))
    (sourceEvolution hT hbar hhbar P (terminalPoint T hT))
    (fun n y => (physicalEvolution_norm hT hbar (n+2) P.reverse.nu P.reverse.A P.reverse.B P.reverse.C
      P.reverse.selfAdjointA P.reverse.selfAdjointB y _).le)
    (fun y => cutoff_to_source_pointwise hT hbar hhbar P.reverse y _)
    (fun y => cutoff_to_source_pointwise hT hbar hhbar P y _) _ x
  intro n y
  change propagator hT (physicalGenerator hbar (n+2) P.reverse.nu P.reverse.A P.reverse.B P.reverse.C) _
    (propagator hT (physicalGenerator hbar (n+2) P.nu P.A P.B P.C) _ y) = y
  rw [reverse_physicalGenerator]
  exact propagator_reverse_forward hT _ y

/-- Actual onto full-Fock endpoint unitary for every finite window T>=0.
No arbitrary two-time/cocycle or uncut-domain strong equation is asserted. -/
def sourceEndpointUnitary (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T) :
    Fock ≃ₗᵢ[ℂ] Fock where
  toLinearEquiv :=
    { (sourceEvolution hT hbar hhbar P (terminalPoint T hT)).toLinearMap with
      invFun := sourceEvolution hT hbar hhbar P.reverse (terminalPoint T hT)
      left_inv := source_reverse_forward hT hbar hhbar P
      right_inv := source_forward_reverse hT hbar hhbar P }
  norm_map' := fun x => sourceEvolution_norm hT hbar hhbar P x (terminalPoint T hT)

@[simp] theorem sourceEndpointUnitary_apply (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (x : Fock) :
    sourceEndpointUnitary hT hbar hhbar P x =
      sourceEvolution hT hbar hhbar P (terminalPoint T hT) x := rfl

end SixBirdsQGGR.Literature.ActualOccupationEvolutionLimit
end
