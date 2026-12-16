import SixBirdsQGGR.Continuum.KerrNativeBulkProjection
import SixBirdsQGGR.Continuum.KerrNativeTripleInstrument
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
P5691. Original milestones V2.C2.JOINT / V2.C2.CONSUMPTION.
PROPOSED CANONICAL SOURCE; UNCOMPILED / UNACCEPTED / ZERO TARGET CREDIT.
The two native imports above have accepted root-owned proofs (P5688/P5693).
This mixture consumer remains uncompiled and unaccepted; root owns qualification.

Countable square-summable amplitude ensembles on the SAME actual native H and
completed ordered-material/three-spatial K. Density and complex Born functional
are constructed by convergent series; no density/limit is a record field.
The full tensor projection limit is derived, not postulated. Its limit is bulk
projection in EACH of the three spatial factors, never full-K identity.
These are SOURCE-CODE projections (cell averaging), distinct from the true
native instrument's cell MULTIPLIERS. No measurement-instrument limit follows.
No identification with all abstract Schatten/trace-class densities is claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology BigOperators InnerProductSpace TensorProduct ComplexOrder

namespace SixBirdsQGGR.Continuum.C2KerrNativeMixedContinuum

/-! The general series lemmas are immediately instantiated on native H and K
below. Amplitudes include sqrt(probability), so every complex phase survives. -/
section Ensemble
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def energy (v : ℕ → F) (i : ℕ) : ℝ := ‖v i‖ ^ 2
def mass (v : ℕ → F) : ℝ := ∑' i, energy v i
def tail (v : ℕ → F) (N : ℕ) : ℝ := ∑' i, energy v (i+N)
def density (v : ℕ → F) : F →L[ℂ] F :=
  ∑' i, InnerProductSpace.rankOne ℂ (v i) (v i)
def partialDensity (v : ℕ → F) (N : ℕ) : F →L[ℂ] F :=
  ∑ i ∈ Finset.range N, InnerProductSpace.rankOne ℂ (v i) (v i)
def born (v : ℕ → F) (A : F →L[ℂ] F) : ℂ := ∑' i, inner ℂ (v i) (A (v i))

/-- Only primitive ensemble data and scalar normalization, never an assumed
density, positivity, projection estimate, or target limit. -/
structure Ensemble (F : Type*) [NormedAddCommGroup F] where
  amplitude : ℕ → F
  summable_energy : Summable (energy amplitude)
  mass_one : mass amplitude = 1

theorem density_summable (v : ℕ → F) (hv : Summable (energy v)) :
    Summable (fun i => InnerProductSpace.rankOne ℂ (v i) (v i)) := by
  apply hv.of_norm_bounded
  intro i
  simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne, energy, pow_two, le_refl]

theorem density_norm_le_mass (v : ℕ → F) (hv : Summable (energy v)) :
    ‖density v‖ ≤ mass v := by
  exact tsum_of_norm_bounded hv.hasSum (fun i => by
    simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne, energy, pow_two, le_refl])

theorem partialDensity_tendsto (v : ℕ → F) (hv : Summable (energy v)) :
    Tendsto (partialDensity v) atTop (𝓝 (density v)) :=
  (density_summable v hv).hasSum.tendsto_sum_nat

/-- Positivity is earned from positive finite sums and an actual norm limit. -/
theorem density_positive (v : ℕ → F) (hv : Summable (energy v)) :
    (density v).IsPositive := by
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
  apply (LinearMap.isPositive_iff_complex _).mpr
  intro x
  have hp (N : ℕ) : (partialDensity v N).IsPositive :=
    ContinuousLinearMap.isPositive_sum _ (fun i _ => InnerProductSpace.isPositive_rankOne_self _)
  have hl : Tendsto (fun N => inner ℂ (partialDensity v N x) x) atTop
      (𝓝 (inner ℂ (density v x) x)) :=
    (((ContinuousLinearMap.apply ℂ F x).continuous.tendsto _).comp
      (partialDensity_tendsto v hv)).inner tendsto_const_nhds
  have he (N : ℕ) := (LinearMap.isPositive_iff_complex _).mp (hp N).toLinearMap x
  refine ⟨?_,?_⟩
  · exact tendsto_nhds_unique
      ((Complex.continuous_ofReal.tendsto _).comp
        ((Complex.continuous_re.tendsto _).comp hl))
      (hl.congr' (Eventually.of_forall (fun N => (he N).1.symm)))
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hl)
      (Eventually.of_forall (fun N => (he N).2))

private theorem born_term_bound (A : F →L[ℂ] F) (x : F) :
    ‖inner ℂ x (A x)‖ ≤ ‖A‖ * ‖x‖^2 := by
  calc
    _ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

theorem born_absolutely_summable (v : ℕ → F) (hv : Summable (energy v))
    (A : F →L[ℂ] F) : Summable (fun i => ‖inner ℂ (v i) (A (v i))‖) := by
  apply (hv.mul_left ‖A‖).of_norm_bounded
  intro i
  simpa (config := {congrConsts := false}) only [norm_norm,energy] using born_term_bound A (v i)

theorem born_norm_le (v : ℕ → F) (hv : Summable (energy v)) (A : F →L[ℂ] F) :
    ‖born v A‖ ≤ ‖A‖ * mass v := by
  simpa (config := {congrConsts := false}) only [mass,tsum_mul_left] using
    tsum_of_norm_bounded (hv.mul_left ‖A‖).hasSum (fun i => born_term_bound A (v i))

/-- The actual bounded COMPLEX-linear Born functional; its value at A is the
series born v A by definition, and its operator norm is bounded by mass v. -/
def bornFunctional (v : ℕ → F) (hv : Summable (energy v)) : (F →L[ℂ] F) →L[ℂ] ℂ :=
  ({ toFun := born v
     map_add' := by
       intro A B
       simp (config := {congrConsts := false}) only [born,ContinuousLinearMap.add_apply,inner_add_right]
       exact ((born_absolutely_summable v hv A).of_norm).tsum_add
         ((born_absolutely_summable v hv B).of_norm)
     map_smul' := by
       intro c A
       simp (config := {congrConsts := false}) only [born,ContinuousLinearMap.smul_apply,inner_smul_right,
         tsum_mul_left,smul_eq_mul,RingHom.id_apply] } : (F →L[ℂ] F) →ₗ[ℂ] ℂ).mkContinuous
    (mass v) (fun A => by simpa (config := {congrConsts := false}) only [mul_comm] using born_norm_le v hv A)

theorem born_identity (v : ℕ → F) (hv : Summable (energy v)) :
    born v (1 : F →L[ℂ] F) = (mass v : ℂ) := by
  simp (config := {congrConsts := false}) only [born,ContinuousLinearMap.one_apply,inner_self_eq_norm_sq_to_K]
  simpa (config := {congrConsts := false}) only [Complex.ofRealCLM_apply,mass,energy,Complex.ofReal_pow] using
    (Complex.ofRealCLM.map_tsum hv).symm

theorem born_positive (v : ℕ → F) (hv : Summable (energy v))
    (A : F →L[ℂ] F) (hA : A.IsPositive) : 0 ≤ (born v A).re := by
  have hsum := (born_absolutely_summable v hv A).of_norm
  change 0 ≤ Complex.reCLM (∑' i, inner ℂ (v i) (A (v i)))
  rw [Complex.reCLM.map_tsum hsum]
  exact tsum_nonneg (fun i => hA.re_inner_nonneg_right _)

/-- Full complex rank-one observable pairing connects the constructed operator
and functional; the operator is not a nominal label on an unrelated series. -/
theorem born_rankOne (v : ℕ → F) (hv : Summable (energy v)) (x y : F) :
    born v (InnerProductSpace.rankOne ℂ x y) = inner ℂ y (density v x) := by
  let L : (F →L[ℂ] F) →L[ℂ] ℂ :=
    (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ F x)
  change (∑' i, inner ℂ (v i) (InnerProductSpace.rankOne ℂ x y (v i))) =
    L (∑' i, InnerProductSpace.rankOne ℂ (v i) (v i))
  rw [L.map_tsum (density_summable v hv)]
  apply tsum_congr
  intro i
  simp (config := {congrConsts := false}) only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    InnerProductSpace.rankOne_apply,innerSL_apply_apply,inner_smul_right]
  ring

/-- Conjugating the constructed density is exactly applying the operator to
every amplitude. This is a proved operator identity, not a new density field. -/
theorem density_map (v : ℕ → F) (hv : Summable (energy v)) (R : F →L[ℂ] F) :
    density (fun i => R (v i)) = (R.comp (density v)).comp R.adjoint := by
  let L : (F →L[ℂ] F) →L[ℂ] (F →L[ℂ] F) :=
    ((ContinuousLinearMap.compL ℂ F F F).flip R.adjoint).comp
      (ContinuousLinearMap.compL ℂ F F F R)
  change (∑' i, InnerProductSpace.rankOne ℂ (R (v i)) (R (v i))) =
    L (∑' i, InnerProductSpace.rankOne ℂ (v i) (v i))
  rw [L.map_tsum (density_summable v hv)]
  apply tsum_congr
  intro i
  simp (config := {congrConsts := false}) only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply,InnerProductSpace.comp_rankOne,
    InnerProductSpace.rankOne_comp,ContinuousLinearMap.adjoint_adjoint]

theorem born_map (v : ℕ → F) (R A : F →L[ℂ] F) :
    born (fun i => R (v i)) A = born v ((R.adjoint.comp A).comp R) := by
  apply tsum_congr
  intro i
  exact (ContinuousLinearMap.adjoint_inner_right R (v i) (A (R (v i)))).symm

theorem density_tail_bound (v : ℕ → F) (hv : Summable (energy v)) (N : ℕ) :
    ‖density v - partialDensity v N‖ ≤ tail v N := by
  have hs := (density_summable v hv).sum_add_tsum_nat_add N
  have he : density v - partialDensity v N =
      ∑' i, InnerProductSpace.rankOne ℂ (v (i+N)) (v (i+N)) := by
    dsimp [density,partialDensity] at *
    rw [←hs]
    abel
  rw [he]
  exact tsum_of_norm_bounded ((summable_nat_add_iff N).mpr hv).hasSum
    (fun i => by simp (config := {congrConsts := false}) only [energy,InnerProductSpace.norm_rankOne,pow_two,le_refl])

theorem tail_tendsto_zero (v : ℕ → F) (hv : Summable (energy v)) :
    Tendsto (tail v) atTop (𝓝 0) := by
  have he : ∀ N, tail v N = mass v - ∑ i ∈ Finset.range N, energy v i := by
    intro N
    have h := hv.sum_add_tsum_nat_add N
    dsimp [tail,mass]
    linarith
  have ht : Tendsto (fun N => mass v-∑ i ∈ Finset.range N,energy v i)
      atTop (𝓝 (0 : ℝ)) := by
    simpa (config := {congrConsts := false}) only [mass,sub_self] using
      (tendsto_const_nhds (x := mass v)).sub hv.hasSum.tendsto_sum_nat
  exact ht.congr' (Eventually.of_forall (fun N => (he N).symm))

private theorem rankOne_difference (x y : F) :
    ‖InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y‖ ≤
      (‖x‖+‖y‖)*‖x-y‖ := by
  have he : InnerProductSpace.rankOne ℂ x x - InnerProductSpace.rankOne ℂ y y =
      InnerProductSpace.rankOne ℂ (x-y) x + InnerProductSpace.rankOne ℂ y (x-y) := by
    simp (config := {congrConsts := false}) only [map_sub,ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  calc
    _ ≤ ‖InnerProductSpace.rankOne ℂ (x-y) x‖ +
        ‖InnerProductSpace.rankOne ℂ y (x-y)‖ := norm_add_le _ _
    _ = _ := by simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne]; ring

/-- Quantitative finite-ensemble cutoff plus actual vector/projection error.
No source rank or continuum norm is silently replaced by a rational model. -/
theorem cutoff_projection_bound (v w : ℕ → F) (hv : Summable (energy v)) (N : ℕ) :
    ‖partialDensity w N - density v‖ ≤
      (∑ i ∈ Finset.range N, (‖w i‖+‖v i‖)*‖w i-v i‖) + tail v N := by
  calc
    _ ≤ ‖partialDensity w N-partialDensity v N‖ +
        ‖partialDensity v N-density v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (∑ i ∈ Finset.range N, (‖w i‖+‖v i‖)*‖w i-v i‖) + tail v N := by
      apply add_le_add
      · rw [partialDensity,partialDensity,←Finset.sum_sub_distrib]
        exact (norm_sum_le _ _).trans
          (Finset.sum_le_sum (fun i _ => rankOne_difference _ _))
      · simpa (config := {congrConsts := false}) only [norm_sub_rev] using density_tail_bound v hv N

private theorem born_difference (A : F →L[ℂ] F) (x y : F) :
    ‖inner ℂ x (A x)-inner ℂ y (A y)‖ ≤ ‖A‖*(‖x‖+‖y‖)*‖x-y‖ := by
  have he : inner ℂ x (A x)-inner ℂ y (A y) =
      inner ℂ (x-y) (A x)+inner ℂ y (A (x-y)) := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    ring
  rw [he]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (x-y) (A x)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) y (A (x-y))
  have h3 := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg (x-y))
  have h4 := mul_le_mul_of_nonneg_left (A.le_opNorm (x-y)) (norm_nonneg y)
  calc
    _ ≤ ‖inner ℂ (x-y) (A x)‖+‖inner ℂ y (A (x-y))‖ := norm_add_le _ _
    _ ≤ ‖x-y‖*(‖A‖*‖x‖)+‖y‖*(‖A‖*‖x-y‖) := add_le_add (h1.trans h3) (h2.trans h4)
    _ = _ := by ring

theorem cutoff_born_bound (v w : ℕ → F) (hv : Summable (energy v))
    (N : ℕ) (A : F →L[ℂ] F) :
    ‖(∑ i ∈ Finset.range N,inner ℂ (w i) (A (w i)))-born v A‖ ≤
      ‖A‖*((∑ i ∈ Finset.range N,(‖w i‖+‖v i‖)*‖w i-v i‖)+tail v N) := by
  have hs := (born_absolutely_summable v hv A).of_norm.sum_add_tsum_nat_add N
  have ht : ‖(∑ i ∈ Finset.range N,inner ℂ (v i) (A (v i)))-born v A‖ ≤
      ‖A‖*tail v N := by
    have he : born v A-(∑ i ∈ Finset.range N,inner ℂ (v i) (A (v i))) =
        ∑' i,inner ℂ (v (i+N)) (A (v (i+N))) := by
      dsimp [born] at *
      rw [←hs]
      abel
    rw [norm_sub_rev,he]
    simpa (config := {congrConsts := false}) only [tail,tsum_mul_left] using
      tsum_of_norm_bounded (((summable_nat_add_iff N).mpr hv).mul_left ‖A‖).hasSum
        (fun i => born_term_bound A (v (i+N)))
  calc
    _ ≤ ‖(∑ i ∈ Finset.range N,inner ℂ (w i) (A (w i)))-
        (∑ i ∈ Finset.range N,inner ℂ (v i) (A (v i)))‖+
        ‖(∑ i ∈ Finset.range N,inner ℂ (v i) (A (v i)))-born v A‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (∑ i ∈ Finset.range N,‖A‖*(‖w i‖+‖v i‖)*‖w i-v i‖)+‖A‖*tail v N := by
      apply add_le_add _ ht
      rw [←Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => born_difference A _ _))
    _ = _ := by
      rw [mul_add,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- Operator-norm convergence of actual infinite mixtures under strong,
contractive component approximation. The summable dominating budget is earned. -/
theorem density_tendsto (v : ℕ → F) (hv : Summable (energy v))
    (w : ℕ → ℕ → F) (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (v i)))
    (hdom : ∀ n i, ‖w n i‖ ≤ ‖v i‖) :
    Tendsto (fun n => density (w n)) atTop (𝓝 (density v)) := by
  apply tendsto_tsum_of_dominated_convergence hv
  · intro i
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz : Tendsto (fun n => (‖w n i‖+‖v i‖)*‖w n i-v i‖) atTop (𝓝 (0 : ℝ)) := by
      simpa (config := {congrConsts := false}) only [sub_self,norm_zero,mul_zero] using
        ((hw i).norm.add (tendsto_const_nhds (x := ‖v i‖))).mul
          (((hw i).sub (tendsto_const_nhds (x := v i))).norm)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => rankOne_difference _ _) hz
  · exact Eventually.of_forall (fun n i => by
      simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne,energy]
      nlinarith [hdom n i,norm_nonneg (w n i),norm_nonneg (v i)])

theorem born_tendsto (v : ℕ → F) (hv : Summable (energy v))
    (w : ℕ → ℕ → F) (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (v i)))
    (hdom : ∀ n i, ‖w n i‖ ≤ ‖v i‖) (A : F →L[ℂ] F) :
    Tendsto (fun n => born (w n) A) atTop (𝓝 (born v A)) := by
  apply tendsto_tsum_of_dominated_convergence (hv.mul_left ‖A‖)
  · intro i
    exact (hw i).inner (A.continuous.tendsto _ |>.comp (hw i))
  · exact Eventually.of_forall (fun n i => (born_term_bound A _).trans
      (mul_le_mul_of_nonneg_left (by
        change ‖w n i‖^2 ≤ ‖v i‖^2
        nlinarith [hdom n i,norm_nonneg (w n i),norm_nonneg (v i)]) (norm_nonneg A)))

/-- Joint cofinal ensemble cutoff: every cofinal N(n), no chosen diagonal. -/
def cutoff (v : ℕ → F) (N : ℕ) (i : ℕ) : F := if i < N then v i else 0

theorem cutoff_tendsto (v : ℕ → F) (w : ℕ → ℕ → F)
    (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (v i)))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (i : ℕ) :
    Tendsto (fun n => cutoff (w n) (N n) i) atTop (𝓝 (v i)) := by
  apply (hw i).congr'
  filter_upwards [hN.eventually (eventually_ge_atTop (i+1))] with n hn
  simp (config := {congrConsts := false}) only [cutoff,if_pos (by omega : i < N n)]

private theorem density_cutoff (v : ℕ → F) (N : ℕ) :
    density (cutoff v N) = partialDensity v N := by
  unfold density partialDensity
  rw [tsum_eq_sum (s := Finset.range N) (fun i hi => by
    simp (config := {congrConsts := false}) only [Finset.mem_range] at hi
    simp (config := {congrConsts := false}) only [cutoff,if_neg hi,InnerProductSpace.rankOne_eq_zero.mpr (Or.inl rfl)])]
  apply Finset.sum_congr rfl
  intro i hi
  simp (config := {congrConsts := false}) only [cutoff,if_pos (Finset.mem_range.mp hi)]

private theorem born_cutoff (v : ℕ → F) (N : ℕ) (A : F →L[ℂ] F) :
    born (cutoff v N) A = ∑ i ∈ Finset.range N,inner ℂ (v i) (A (v i)) := by
  unfold born
  rw [tsum_eq_sum (s := Finset.range N) (fun i hi => by
    simp (config := {congrConsts := false}) only [Finset.mem_range] at hi
    simp (config := {congrConsts := false}) only [cutoff,if_neg hi,inner_zero_left])]
  apply Finset.sum_congr rfl
  intro i hi
  simp (config := {congrConsts := false}) only [cutoff,if_pos (Finset.mem_range.mp hi)]

private theorem mass_cutoff (v : ℕ → F) (N : ℕ) :
    mass (cutoff v N) = ∑ i ∈ Finset.range N,energy v i := by
  unfold mass
  rw [tsum_eq_sum (s := Finset.range N) (fun i hi => by
    simp (config := {congrConsts := false}) only [Finset.mem_range] at hi
    simp (config := {congrConsts := false}) only [energy,cutoff,if_neg hi,norm_zero,zero_pow (by decide : 2 ≠ 0)])]
  apply Finset.sum_congr rfl
  intro i hi
  simp (config := {congrConsts := false}) only [energy,cutoff,if_pos (Finset.mem_range.mp hi)]

theorem energy_contractive (v : ℕ → F) (hv : Summable (energy v))
    (w : ℕ → F) (hdom : ∀ i, ‖w i‖ ≤ ‖v i‖) : Summable (energy w) := by
  apply hv.of_norm_bounded
  intro i
  change ‖‖w i‖^2‖ ≤ ‖v i‖^2
  rw [Real.norm_of_nonneg (sq_nonneg ‖w i‖)]
  nlinarith [hdom i,norm_nonneg (w i),norm_nonneg (v i)]

theorem mass_tendsto (v : ℕ → F) (hv : Summable (energy v))
    (w : ℕ → ℕ → F) (hw : ∀ i, Tendsto (fun n => w n i) atTop (𝓝 (v i)))
    (hdom : ∀ n i, ‖w n i‖ ≤ ‖v i‖) :
    Tendsto (fun n => mass (w n)) atTop (𝓝 (mass v)) := by
  apply tendsto_tsum_of_dominated_convergence hv
  · intro i
    exact (hw i).norm.pow 2
  · exact Eventually.of_forall (fun n i => by
      change ‖‖w n i‖^2‖ ≤ ‖v i‖^2
      rw [Real.norm_of_nonneg (sq_nonneg ‖w n i‖)]
      nlinarith [hdom n i,norm_nonneg (w n i),norm_nonneg (v i)])

/-- Weighted unit ensembles produce the required amplitudes, including
arbitrary countably infinite support, without assuming a spectral theorem. -/
def ofWeights (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (u : ℕ → F) (hu : ∀ i, ‖u i‖ = 1) : Ensemble F where
  amplitude i := (Real.sqrt (p i) : ℂ) • u i
  summable_energy := by
    convert hs.summable using 1
    ext i
    simp (config := {congrConsts := false}) only [energy,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),hu,mul_one,Real.sq_sqrt (hp i)]
  mass_one := by
    convert hs.tsum_eq using 1
    apply tsum_congr
    intro i
    simp (config := {congrConsts := false}) only [energy,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),hu,mul_one,Real.sq_sqrt (hp i)]

/-- Explicit normalized infinite-support weights, on every sequence of unit
vectors of the actual carrier. Distinct vectors need not be orthogonal. -/
def dyadicEnsemble (u : ℕ → F) (hu : ∀ i, ‖u i‖ = 1) : Ensemble F :=
  ofWeights (fun i => (1/2 : ℝ)^(i+1)) (fun i => by positivity) (by
    convert hasSum_geometric_two.mul_left (1/2 : ℝ) using 1
    · ext i
      rw [pow_succ]
      ring
    · norm_num) u hu

end Ensemble

/-! Actual completed-field projection, including every auxiliary tensor sector. -/
open C2KerrCornerAttachment C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeCellQuantum C2KerrNativeBulkProjection C2KerrNativeTripleInstrument
variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

private theorem bulkCut_univ (u : Bulk P) :
    bulkCut P univ MeasurableSet.univ u = u := by
  apply Lp.ext
  filter_upwards [bulkCut_ae P univ MeasurableSet.univ u] with x hx
  simpa (config := {congrConsts := false}) only [indicator_univ] using hx

private theorem bulkProjector_native : bulkProjector P = nativeCut P univ MeasurableSet.univ := by
  ext u
  change bulkEmbedding P (WithLp.ofLp u).1 =
    bulkEmbedding P (bulkCut P univ MeasurableSet.univ (WithLp.ofLp u).1)
  rw [bulkCut_univ]

private theorem bulkProjector_adjoint : (bulkProjector P).adjoint = bulkProjector P := by
  rw [bulkProjector_native]
  exact nativeCut_adjoint P _ _

private theorem bulkProjector_square : (bulkProjector P).comp (bulkProjector P) = bulkProjector P := by
  rw [bulkProjector_native]
  exact nativeCut_self P _ _

def tripleCut (T : H P →L[ℂ] H P) (hsa : T.adjoint = T) (hid : T.comp T = T) :
    K P Mat →L[ℂ] K P Mat :=
  (factorCut P Mat 0 T hsa hid).comp
    ((factorCut P Mat 1 T hsa hid).comp (factorCut P Mat 2 T hsa hid))

theorem tripleCut_pure (T : H P →L[ℂ] H P) (hsa : T.adjoint = T)
    (hid : T.comp T = T) (a : EuclideanSpace ℂ (Material Mat)) (u v w : H P) :
    tripleCut P Mat T hsa hid (C2CompletedHilbertTensor.pure a u v w) =
      C2CompletedHilbertTensor.pure a (T u) (T v) (T w) := by
  rw [tripleCut,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    factorCut_pure,if_neg (show (2 : Fin 3) ≠ 0 by decide),
    if_neg (show (2 : Fin 3) ≠ 1 by decide),factorCut_pure,
    if_neg (show (1 : Fin 3) ≠ 0 by decide),if_pos rfl,factorCut_pure,if_pos rfl]

private theorem factorCut_contractive (k : Fin 3) (T : H P →L[ℂ] H P)
    (hsa : T.adjoint = T) (hid : T.comp T = T) (x : K P Mat) :
    ‖factorCut P Mat k T hsa hid x‖ ≤ ‖x‖ := by
  change ‖(1/2 : ℂ) • (x-factorReflection P Mat k T hsa hid x)‖ ≤ ‖x‖
  rw [norm_smul,show ‖(1/2 : ℂ)‖ = (1/2 : ℝ) by norm_num]
  have he := norm_sub_le x (factorReflection P Mat k T hsa hid x)
  rw [(factorReflection P Mat k T hsa hid).norm_map] at he
  linarith

theorem tripleCut_contractive (T : H P →L[ℂ] H P) (hsa : T.adjoint = T)
    (hid : T.comp T = T) (x : K P Mat) :
    ‖tripleCut P Mat T hsa hid x‖ ≤ ‖x‖ :=
  (factorCut_contractive P Mat 0 T hsa hid _).trans
    ((factorCut_contractive P Mat 1 T hsa hid _).trans
      (factorCut_contractive P Mat 2 T hsa hid _))

def fieldStage (n : ℕ) : K P Mat →L[ℂ] K P Mat :=
  tripleCut P Mat (Q P n) (Q_selfadjoint P n) (Q_idempotent P n)

private theorem fieldIsometry_single (n : ℕ) (r : Source P Mat n) :
    fieldIsometry P Mat n (EuclideanSpace.single r 1) = fieldColumn P Mat n r := by
  change (∑ s : Source P Mat n, (EuclideanSpace.single r 1) s • fieldColumn P Mat n s) = _
  simp (config := {congrConsts := false}) [EuclideanSpace.single_apply,Pi.single_apply]

private theorem fieldAdjoint_pure (n : ℕ) (a : EuclideanSpace ℂ (Material Mat))
    (u v w : H P) :
    (fieldIsometry P Mat n).toContinuousLinearMap.adjoint
      (C2CompletedHilbertTensor.pure a u v w) =
    WithLp.toLp 2 (fun r : Source P Mat n => a r.1 *
      ((stageIsometry P n).toContinuousLinearMap.adjoint u) r.2.1 *
      ((stageIsometry P n).toContinuousLinearMap.adjoint v) r.2.2.1 *
      ((stageIsometry P n).toContinuousLinearMap.adjoint w) r.2.2.2) := by
  ext r
  have h := ContinuousLinearMap.adjoint_inner_right
    (fieldIsometry P Mat n).toContinuousLinearMap (EuclideanSpace.single r 1)
      (C2CompletedHilbertTensor.pure a u v w)
  simpa (config := {congrConsts := false}) only [EuclideanSpace.inner_single_left,map_one,one_mul,
    LinearIsometry.coe_toContinuousLinearMap,fieldIsometry_single,fieldColumn_actual,
    C2CompletedHilbertTensor.pure_inner,adjoint_coefficient] using h

/-- Literal original all-label field isometry, with ordered material register
and all three original spatial label registers; no new source carrier. -/
theorem fieldStage_is_J_adjoint (n : ℕ) : fieldStage P Mat n =
    (fieldIsometry P Mat n).toContinuousLinearMap.comp
      (fieldIsometry P Mat n).toContinuousLinearMap.adjoint := by
  apply pure_ext P Mat
  intro a u v w
  rw [fieldStage,tripleCut_pure]
  change C2CompletedHilbertTensor.pure a (Q P n u) (Q P n v) (Q P n w) =
    fieldIsometry P Mat n ((fieldIsometry P Mat n).toContinuousLinearMap.adjoint
      (C2CompletedHilbertTensor.pure a u v w))
  rw [fieldAdjoint_pure,field_product_return]
  simp (config := {congrConsts := false}) only [Q_is_J_adjoint,ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]

def fieldBulk : K P Mat →L[ℂ] K P Mat :=
  tripleCut P Mat (bulkProjector P) (bulkProjector_adjoint P) (bulkProjector_square P)

theorem fieldStage_contractive (n : ℕ) (x : K P Mat) : ‖fieldStage P Mat n x‖ ≤ ‖x‖ :=
  tripleCut_contractive P Mat _ _ _ x

theorem fieldBulk_contractive (x : K P Mat) : ‖fieldBulk P Mat x‖ ≤ ‖x‖ :=
  tripleCut_contractive P Mat _ _ _ x

theorem fieldBulk_square : (fieldBulk P Mat).comp (fieldBulk P Mat) = fieldBulk P Mat := by
  apply pure_ext P Mat
  intro a u v w
  have ht (x : H P) : bulkProjector P (bulkProjector P x) = bulkProjector P x :=
    congrArg (fun T : H P →L[ℂ] H P => T x) (bulkProjector_square P)
  simp (config := {congrConsts := false}) only [fieldBulk,ContinuousLinearMap.comp_apply,tripleCut_pure,ht]

abbrev BulkField := C2CompletedHilbertTensor.Completed
  (A := EuclideanSpace ℂ (Material Mat)) (B := Bulk P) (C := Bulk P) (D := Bulk P)

/-- Actual completed tensor of nativeVolume L2 bulk, retaining both ordered
material registers, embedded isometrically in the unchanged full K. -/
def bulkFieldEmbedding : BulkField P Mat →ₗᵢ[ℂ] K P Mat :=
  C2CompletedHilbertTensor.completedMap (LinearIsometry.id)
    (bulkEmbedding P) (bulkEmbedding P) (bulkEmbedding P)

theorem fieldBulk_bulkFieldEmbedding (x : BulkField P Mat) :
    fieldBulk P Mat (bulkFieldEmbedding P Mat x) = bulkFieldEmbedding P Mat x := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq ((fieldBulk P Mat).continuous.comp (bulkFieldEmbedding P Mat).continuous)
      (bulkFieldEmbedding P Mat).continuous) ?_
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp (config := {congrConsts := false}) only [UniformSpace.Completion.coe_zero,map_zero]
  | tmul ab w =>
    induction ab using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul,UniformSpace.Completion.coe_zero,map_zero]
    | tmul av v =>
      induction av using TensorProduct.induction_on with
      | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul,UniformSpace.Completion.coe_zero,map_zero]
      | tmul a u =>
        change fieldBulk P Mat (bulkFieldEmbedding P Mat (C2CompletedHilbertTensor.pure a u v w)) =
          bulkFieldEmbedding P Mat (C2CompletedHilbertTensor.pure a u v w)
        rw [bulkFieldEmbedding,C2CompletedHilbertTensor.completedMap_pure,
          fieldBulk,tripleCut_pure]
        rfl
      | add av bv ha hb =>
        simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul,UniformSpace.Completion.coe_add,map_add]
          using congrArg₂ (· + ·) ha hb
    | add ab bb ha hb =>
      simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul,UniformSpace.Completion.coe_add,map_add]
        using congrArg₂ (· + ·) ha hb
  | add y z hy hz =>
    simpa (config := {congrConsts := false}) only [UniformSpace.Completion.coe_add,map_add] using congrArg₂ (· + ·) hy hz

def bulkFieldEnsemble (v : Ensemble (BulkField P Mat)) : Ensemble (K P Mat) where
  amplitude i := bulkFieldEmbedding P Mat (v.amplitude i)
  summable_energy := by
    have he : energy (fun i => bulkFieldEmbedding P Mat (v.amplitude i)) = energy v.amplitude := by
      funext i
      exact congrArg (fun r : ℝ => r^2) ((bulkFieldEmbedding P Mat).norm_map _)
    rw [he]
    exact v.summable_energy
  mass_one := by
    simpa (config := {congrConsts := false}) only [mass,energy,(bulkFieldEmbedding P Mat).norm_map] using v.mass_one

theorem bulkFieldEnsemble_supported (v : Ensemble (BulkField P Mat)) (i : ℕ) :
    fieldBulk P Mat ((bulkFieldEnsemble P Mat v).amplitude i) =
      (bulkFieldEnsemble P Mat v).amplitude i :=
  fieldBulk_bulkFieldEmbedding P Mat (v.amplitude i)

/-! Closedness below is proved by its actual uniform contraction estimate,
so the completion step does not assume convergence on completed vectors. -/
private theorem strongZero_closed {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : ℕ → F →L[ℂ] G) (hb : ∀ n x, ‖T n x‖ ≤ 2*‖x‖) :
    IsClosed {x | Tendsto (fun n => T n x) atTop (𝓝 0)} := by
  apply isClosed_of_closure_subset
  intro x hx
  change Tendsto (fun n => T n x) atTop (𝓝 (0 : G))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/4) (by positivity)
  have hy' := Metric.tendsto_nhds.mp hy (ε/2) (by positivity)
  filter_upwards [hy'] with n hn
  rw [dist_zero_right] at hn ⊢
  have he : T n x = T n (x-y)+T n y := by rw [map_sub]; abel
  rw [he]
  have hxy' : ‖x-y‖ < ε/4 := by simpa (config := {congrConsts := false}) only [dist_eq_norm] using hxy
  exact (norm_add_le _ _).trans_lt (by linarith [hb n (x-y)])

/-- Strong return on EVERY vector of the actual full completed fourfold tensor.
The limit is explicitly all-three-spatial bulk projection. -/
theorem fieldStage_tendsto (x : K P Mat) :
    Tendsto (fun n => fieldStage P Mat n x) atTop (𝓝 (fieldBulk P Mat x)) := by
  have hc : IsClosed {x : K P Mat | Tendsto
      (fun n => fieldStage P Mat n x-fieldBulk P Mat x) atTop (𝓝 0)} :=
    strongZero_closed (fun n => fieldStage P Mat n-fieldBulk P Mat) (by
      intro n x
      change ‖fieldStage P Mat n x-fieldBulk P Mat x‖ ≤ 2*‖x‖
      calc
        _ ≤ ‖fieldStage P Mat n x‖+‖fieldBulk P Mat x‖ := norm_sub_le _ _
        _ ≤ ‖x‖+‖x‖ := add_le_add (fieldStage_contractive P Mat n x)
          (fieldBulk_contractive P Mat x)
        _ = _ := by ring)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hr : Tendsto (fun n => fieldStage P Mat n x-fieldBulk P Mat x) atTop (𝓝 0) := by
    refine UniformSpace.Completion.induction_on x hc ?_
    intro y
    have hadd (y z : K P Mat)
        (hy : Tendsto (fun n => fieldStage P Mat n y-fieldBulk P Mat y) atTop (𝓝 0))
        (hz : Tendsto (fun n => fieldStage P Mat n z-fieldBulk P Mat z) atTop (𝓝 0)) :
        Tendsto (fun n => fieldStage P Mat n (y+z)-fieldBulk P Mat (y+z)) atTop (𝓝 0) := by
      have he : (fun n => fieldStage P Mat n (y+z)-fieldBulk P Mat (y+z)) =
          (fun n => (fieldStage P Mat n y-fieldBulk P Mat y)+
            (fieldStage P Mat n z-fieldBulk P Mat z)) := by
        funext n
        rw [map_add,map_add]
        abel
      rw [he]
      simpa (config := {congrConsts := false}) only [zero_add] using hy.add hz
    induction y using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [UniformSpace.Completion.coe_zero,map_zero,sub_self]; exact tendsto_const_nhds
    | tmul ab w =>
      induction ab using TensorProduct.induction_on with
      | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul,UniformSpace.Completion.coe_zero,map_zero,sub_self]; exact tendsto_const_nhds
      | tmul av v =>
        induction av using TensorProduct.induction_on with
        | zero => simp (config := {congrConsts := false}) only [TensorProduct.zero_tmul,UniformSpace.Completion.coe_zero,map_zero,sub_self]; exact tendsto_const_nhds
        | tmul a u =>
          have hp := C2CompletedHilbertTensor.pure_tendsto
            (a := fun _ : ℕ => a) tendsto_const_nhds
            (Q_full_tendsto P u) (Q_full_tendsto P v) (Q_full_tendsto P w)
          have hp' : Tendsto
              (fun n => fieldStage P Mat n (C2CompletedHilbertTensor.pure a u v w)) atTop
              (𝓝 (fieldBulk P Mat (C2CompletedHilbertTensor.pure a u v w))) := by
            simpa (config := {congrConsts := false}) only [fieldStage,fieldBulk,tripleCut_pure] using hp
          simpa (config := {congrConsts := false}) only [sub_self] using hp'.sub
            (tendsto_const_nhds (x := fieldBulk P Mat (C2CompletedHilbertTensor.pure a u v w)))
        | add av bv ha hb =>
          simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul,UniformSpace.Completion.coe_add] using hadd _ _ ha hb
      | add ab bb ha hb =>
        simpa (config := {congrConsts := false}) only [TensorProduct.add_tmul,UniformSpace.Completion.coe_add] using hadd _ _ ha hb
    | add y z hy hz =>
      simpa (config := {congrConsts := false}) only [UniformSpace.Completion.coe_add] using hadd _ _ hy hz
  simpa (config := {congrConsts := false}) using hr.norm

/-! This is the primary continuum-mixed return, on SAME full K. -/
theorem field_mixed_limit (v : ℕ → K P Mat) (hv : Summable (energy v)) :
    Tendsto (fun n => density (fun i => fieldStage P Mat n (v i))) atTop
      (𝓝 (density (fun i => fieldBulk P Mat (v i)))) := by
  apply tendsto_tsum_of_dominated_convergence hv
  · intro i
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hi := fieldStage_tendsto P Mat (v i)
    have hz : Tendsto (fun n => (‖fieldStage P Mat n (v i)‖+‖fieldBulk P Mat (v i)‖)*
        ‖fieldStage P Mat n (v i)-fieldBulk P Mat (v i)‖) atTop (𝓝 (0 : ℝ)) := by
      simpa (config := {congrConsts := false}) only [sub_self,norm_zero,mul_zero] using
        (hi.norm.add (tendsto_const_nhds (x := ‖fieldBulk P Mat (v i)‖))).mul
          ((hi.sub (tendsto_const_nhds (x := fieldBulk P Mat (v i)))).norm)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => rankOne_difference _ _) hz
  · exact Eventually.of_forall (fun n i => by
      simp (config := {congrConsts := false}) only [InnerProductSpace.norm_rankOne,energy]
      nlinarith [fieldStage_contractive P Mat n (v i),norm_nonneg (fieldStage P Mat n (v i)),norm_nonneg (v i)])

theorem field_bulk_mixed_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i) :
    Tendsto (fun n => density (fun i => fieldStage P Mat n (v.amplitude i))) atTop
      (𝓝 (density v.amplitude)) := by
  simpa (config := {congrConsts := false}) only [hbulk] using field_mixed_limit P Mat v.amplitude v.summable_energy

theorem field_bulk_born_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (A : K P Mat →L[ℂ] K P Mat) :
    Tendsto (fun n => born (fun i => fieldStage P Mat n (v.amplitude i)) A) atTop
      (𝓝 (born v.amplitude A)) := by
  apply born_tendsto v.amplitude v.summable_energy _ _ _ A
  · intro i
    simpa (config := {congrConsts := false}) only [hbulk] using fieldStage_tendsto P Mat (v.amplitude i)
  · exact fun n i => fieldStage_contractive P Mat n _

theorem field_bulk_mass_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i) :
    Tendsto (fun n => mass (fun i => fieldStage P Mat n (v.amplitude i))) atTop (𝓝 1) := by
  rw [←v.mass_one]
  apply mass_tendsto v.amplitude v.summable_energy
  · intro i
    simpa (config := {congrConsts := false}) only [hbulk] using fieldStage_tendsto P Mat (v.amplitude i)
  · exact fun n i => fieldStage_contractive P Mat n _

/-- Every cofinal ensemble cutoff and every native stage advance together.
Output is an actual finite-rank positive operator on the SAME K; its target
may be an infinite-rank countable ensemble. No convergence field is supplied. -/
theorem field_bulk_joint_cutoff_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => density (cutoff (fun i => fieldStage P Mat n (v.amplitude i)) (N n)))
      atTop (𝓝 (density v.amplitude)) := by
  apply density_tendsto v.amplitude v.summable_energy
  · intro i
    apply cutoff_tendsto _ _ _ N hN i
    intro j
    simpa (config := {congrConsts := false}) only [hbulk] using fieldStage_tendsto P Mat (v.amplitude j)
  · intro n i
    dsimp only [cutoff]
    split_ifs
    · exact fieldStage_contractive P Mat n _
    · simpa (config := {congrConsts := false}) only [norm_zero] using norm_nonneg (v.amplitude i)

theorem field_bulk_joint_born_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (A : K P Mat →L[ℂ] K P Mat) :
    Tendsto (fun n => born (cutoff (fun i => fieldStage P Mat n (v.amplitude i)) (N n)) A)
      atTop (𝓝 (born v.amplitude A)) := by
  apply born_tendsto v.amplitude v.summable_energy _ _ _ A
  · intro i
    apply cutoff_tendsto _ _ _ N hN i
    intro j
    simpa (config := {congrConsts := false}) only [hbulk] using fieldStage_tendsto P Mat (v.amplitude j)
  · intro n i
    dsimp only [cutoff]
    split_ifs
    · exact fieldStage_contractive P Mat n _
    · simpa (config := {congrConsts := false}) only [norm_zero] using norm_nonneg (v.amplitude i)

/-- The genuine arbitrary native bulk L2 one-particle specialization. -/
theorem native_bulk_mixed_return (u : ℕ → Bulk P)
    (hu : Summable (fun i => ‖u i‖^2)) :
    Tendsto (fun n => density (fun i => Q P n (bulkEmbedding P (u i)))) atTop
      (𝓝 (density (fun i => bulkEmbedding P (u i)))) := by
  have he : energy (fun i => bulkEmbedding P (u i)) = (fun i => ‖u i‖^2) := by
    funext i
    exact congrArg (fun r : ℝ => r^2) ((bulkEmbedding P).norm_map _)
  apply density_tendsto _ (by rw [he]; exact hu) _ (fun i => Q_bulk_tendsto P (u i))
  exact fun n i => Q_contractive P n _

/-- Every normalized ensemble of arbitrary ENTANGLED completed native-bulk
field vectors has the actual same-K operator and all fixed bounded complex
Born returns. Bulk support is derived by the preceding embedding theorem. -/
theorem native_bulk_field_mixed_return (v : Ensemble (BulkField P Mat)) :
    Tendsto (fun n => density (fun i => fieldStage P Mat n
      (bulkFieldEmbedding P Mat (v.amplitude i)))) atTop
        (𝓝 (density (fun i => bulkFieldEmbedding P Mat (v.amplitude i)))) ∧
    ∀ A : K P Mat →L[ℂ] K P Mat,
      Tendsto (fun n => born (fun i => fieldStage P Mat n
        (bulkFieldEmbedding P Mat (v.amplitude i))) A) atTop
          (𝓝 (born (fun i => bulkFieldEmbedding P Mat (v.amplitude i)) A)) := by
  have hv : Summable (energy (fun i => bulkFieldEmbedding P Mat (v.amplitude i))) := by
    have he : energy (fun i => bulkFieldEmbedding P Mat (v.amplitude i)) = energy v.amplitude := by
      funext i
      exact congrArg (fun r : ℝ => r^2) ((bulkFieldEmbedding P Mat).norm_map _)
    rw [he]
    exact v.summable_energy
  have hlim (i : ℕ) : Tendsto
      (fun n => fieldStage P Mat n (bulkFieldEmbedding P Mat (v.amplitude i))) atTop
        (𝓝 (bulkFieldEmbedding P Mat (v.amplitude i))) := by
    simpa (config := {congrConsts := false}) only [fieldBulk_bulkFieldEmbedding] using
      fieldStage_tendsto P Mat (bulkFieldEmbedding P Mat (v.amplitude i))
  exact ⟨density_tendsto _ hv _ hlim (fun n i => fieldStage_contractive P Mat n _),
    fun A => born_tendsto _ hv _ hlim (fun n i => fieldStage_contractive P Mat n _) A⟩

/-! The literal ORIGINAL finite Source endpoint. No relabeling or trimming. -/
private theorem matrixOperator_outer {I : Type} [Fintype I] [DecidableEq I]
    (c : EuclideanSpace ℂ I) :
    FiniteOperator.matrixOperator (Matrix.vecMulVec c (star c)) =
      InnerProductSpace.rankOne ℂ c c := by
  apply ContinuousLinearMap.ext
  intro x
  change Matrix.toEuclideanLin (Matrix.vecMulVec c (star c)) x = _
  have he := Matrix.toEuclideanLin.apply_symm_apply
    (InnerProductSpace.rankOne ℂ c c).toLinearMap
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne] at he
  exact congrArg (fun T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I => T x) he

private theorem lift_outer {I : Type} [Fintype I] [DecidableEq I]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (c : EuclideanSpace ℂ I) :
    FiniteOperator.lift J (Matrix.vecMulVec c (star c)) =
      InnerProductSpace.rankOne ℂ (J c) (J c) := by
  simp (config := {congrConsts := false}) only [FiniteOperator.lift,matrixOperator_outer,InnerProductSpace.comp_rankOne,
    InnerProductSpace.rankOne_comp,ContinuousLinearMap.adjoint_adjoint,
    LinearIsometry.coe_toContinuousLinearMap]

private theorem readout_outer {I : Type} [Fintype I] [DecidableEq I]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (c : EuclideanSpace ℂ I) (A : F →L[ℂ] F) :
    FiniteOperator.readout J A (Matrix.vecMulVec c (star c)) = inner ℂ (J c) (A (J c)) := by
  have hc : c = ∑ i, c i • EuclideanSpace.single i (1 : ℂ) := by
    ext j
    simp (config := {congrConsts := false}) [EuclideanSpace.single_apply,Pi.single_apply]
  have hJ : J c = ∑ i,c i • J (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hc]
    simp (config := {congrConsts := false}) only [map_sum,map_smul]
  simp (config := {congrConsts := false}) only [FiniteOperator.readout,Matrix.vecMulVec_apply,Pi.star_apply,hJ,
    map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    Finset.mul_sum,Finset.sum_mul,starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

def sourceAmplitude (v : ℕ → K P Mat) (n i : ℕ) : EuclideanSpace ℂ (Source P Mat n) :=
  (fieldIsometry P Mat n).toContinuousLinearMap.adjoint (v i)

def sourceMatrix (v : ℕ → K P Mat) (n N : ℕ) : CMatrix (Source P Mat n) (Source P Mat n) :=
  ∑ i ∈ Finset.range N, Matrix.vecMulVec (sourceAmplitude P Mat v n i)
    (star (sourceAmplitude P Mat v n i))

def sourceMass (v : ℕ → K P Mat) (n N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, ‖sourceAmplitude P Mat v n i‖^2

theorem sourceMatrix_positive (v : ℕ → K P Mat) (n N : ℕ) :
    (sourceMatrix P Mat v n N).PosSemidef :=
  Matrix.posSemidef_sum _ (fun i _ => Matrix.posSemidef_vecMulVec_self_star _)

theorem sourceMatrix_trace (v : ℕ → K P Mat) (n N : ℕ) :
    Matrix.trace (sourceMatrix P Mat v n N) = (sourceMass P Mat v n N : ℂ) := by
  simp (config := {congrConsts := false}) only [sourceMatrix,sourceMass,Matrix.trace_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.trace_vecMulVec]
  have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (sourceAmplitude P Mat v n i)
  simpa (config := {congrConsts := false}) only [PiLp.inner_apply,RCLike.inner_apply,dotProduct,mul_comm,Complex.ofReal_pow] using he

private theorem sourceAmplitude_return (v : ℕ → K P Mat) (n i : ℕ) :
    fieldIsometry P Mat n (sourceAmplitude P Mat v n i) = fieldStage P Mat n (v i) := by
  rw [fieldStage_is_J_adjoint]
  rfl

theorem sourceMass_actual (v : ℕ → K P Mat) (n N : ℕ) :
    sourceMass P Mat v n N = mass (cutoff (fun i => fieldStage P Mat n (v i)) N) := by
  rw [mass_cutoff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [energy,←sourceAmplitude_return,(fieldIsometry P Mat n).norm_map]

theorem sourceMatrix_lift (v : ℕ → K P Mat) (n N : ℕ) :
    FiniteOperator.lift (fieldIsometry P Mat n) (sourceMatrix P Mat v n N) =
      density (cutoff (fun i => fieldStage P Mat n (v i)) N) := by
  rw [density_cutoff]
  have lift_sum_finset {I : Type} [Fintype I] [DecidableEq I]
      {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (J : EuclideanSpace ℂ I →ₗᵢ[ℂ] F) (s : Finset ℕ) (X : ℕ → CMatrix I I) :
      FiniteOperator.lift J (∑ i ∈ s,X i) = ∑ i ∈ s,FiniteOperator.lift J (X i) := by
    induction s using Finset.induction_on with
    | empty => simp (config := {congrConsts := false}) only [Finset.sum_empty,FiniteOperator.lift_zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha,FiniteOperator.lift_add,ih,Finset.sum_insert ha]
  rw [sourceMatrix,lift_sum_finset]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lift_outer,sourceAmplitude_return]

theorem sourceMatrix_readout (v : ℕ → K P Mat) (n N : ℕ)
    (A : K P Mat →L[ℂ] K P Mat) :
    FiniteOperator.readout (fieldIsometry P Mat n) A (sourceMatrix P Mat v n N) =
      born (cutoff (fun i => fieldStage P Mat n (v i)) N) A := by
  rw [born_cutoff]
  have hsum : FiniteOperator.readout (fieldIsometry P Mat n) A (sourceMatrix P Mat v n N) =
      ∑ i ∈ Finset.range N,FiniteOperator.readout (fieldIsometry P Mat n) A
        (Matrix.vecMulVec (sourceAmplitude P Mat v n i) (star (sourceAmplitude P Mat v n i))) := by
    simp (config := {congrConsts := false}) only [FiniteOperator.readout,sourceMatrix,Matrix.sum_apply,Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext r
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [readout_outer,sourceAmplitude_return]

theorem sourceMass_tendsto_one (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => sourceMass P Mat v.amplitude n (N n)) atTop (𝓝 1) := by
  simp (config := {congrConsts := false}) only [sourceMass_actual]
  rw [←v.mass_one]
  apply mass_tendsto v.amplitude v.summable_energy
  · intro i
    apply cutoff_tendsto _ _ _ N hN i
    intro j
    simpa (config := {congrConsts := false}) only [hbulk] using fieldStage_tendsto P Mat (v.amplitude j)
  · intro n i
    dsimp only [cutoff]
    split_ifs
    · exact fieldStage_contractive P Mat n _
    · simpa (config := {congrConsts := false}) only [norm_zero] using norm_nonneg (v.amplitude i)

theorem sourceMass_eventually_positive (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    ∀ᶠ n in atTop,0 < sourceMass P Mat v.amplitude n (N n) :=
  (sourceMass_tendsto_one P Mat v hbulk N hN).eventually
    (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))

def normalizedSourceMatrix (v : ℕ → K P Mat) (n N : ℕ) :
    CMatrix (Source P Mat n) (Source P Mat n) :=
  ((sourceMass P Mat v n N)⁻¹ : ℂ) • sourceMatrix P Mat v n N

/-- The positivity premise is EARNED eventually by the previous theorem.
No normalization at a zero-mass early stage is asserted. -/
def normalizedSource (v : ℕ → K P Mat) (n N : ℕ)
    (hm : 0 < sourceMass P Mat v n N) : Density (Source P Mat n) where
  matrix := normalizedSourceMatrix P Mat v n N
  positive := by
    rw [normalizedSourceMatrix,←Complex.ofReal_inv]
    exact (sourceMatrix_positive P Mat v n N).smul
      ((RCLike.ofReal_nonneg (K := ℂ)).mpr (inv_nonneg.mpr hm.le))
  trace_one := by
    rw [normalizedSourceMatrix,Matrix.trace_smul,sourceMatrix_trace]
    simp (config := {congrConsts := false}) only [Complex.real_smul,smul_eq_mul,←Complex.ofReal_inv,←Complex.ofReal_mul,
      inv_mul_cancel₀ hm.ne',Complex.ofReal_one]

/-- Finite ORIGINAL Source(P,Mat,n), trace-one PSD at every sufficiently late
stage, with actual normalized full-K lift and every fixed complex readout limit. -/
theorem normalized_source_return (v : Ensemble (K P Mat))
    (hbulk : ∀ i, fieldBulk P Mat (v.amplitude i) = v.amplitude i)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => FiniteOperator.lift (fieldIsometry P Mat n)
      (normalizedSourceMatrix P Mat v.amplitude n (N n))) atTop (𝓝 (density v.amplitude)) ∧
    ∀ A : K P Mat →L[ℂ] K P Mat,
      Tendsto (fun n => FiniteOperator.readout (fieldIsometry P Mat n) A
        (normalizedSourceMatrix P Mat v.amplitude n (N n))) atTop (𝓝 (born v.amplitude A)) := by
  have hc : Tendsto (fun n => ((sourceMass P Mat v.amplitude n (N n))⁻¹ : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    simpa (config := {congrConsts := false}) only [Function.comp_def,Complex.ofReal_inv,inv_one,Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto _).comp
        ((sourceMass_tendsto_one P Mat v hbulk N hN).inv₀ (by norm_num : (1 : ℝ) ≠ 0))
  have hLift (n : ℕ) : FiniteOperator.lift (fieldIsometry P Mat n)
      (normalizedSourceMatrix P Mat v.amplitude n (N n)) =
      ((sourceMass P Mat v.amplitude n (N n))⁻¹ : ℂ) •
        FiniteOperator.lift (fieldIsometry P Mat n) (sourceMatrix P Mat v.amplitude n (N n)) := by
    ext x
    simp (config := {congrConsts := false}) only [normalizedSourceMatrix,FiniteOperator.lift,FiniteOperator.matrixOperator,
      map_smul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply]
  have hRead (n : ℕ) (A : K P Mat →L[ℂ] K P Mat) :
      FiniteOperator.readout (fieldIsometry P Mat n) A
        (normalizedSourceMatrix P Mat v.amplitude n (N n)) =
      ((sourceMass P Mat v.amplitude n (N n))⁻¹ : ℂ) *
        FiniteOperator.readout (fieldIsometry P Mat n) A (sourceMatrix P Mat v.amplitude n (N n)) := by
    simp (config := {congrConsts := false}) only [normalizedSourceMatrix,FiniteOperator.readout,Matrix.smul_apply,
      smul_eq_mul,mul_assoc,Finset.mul_sum]
  constructor
  · have hl := hc.smul (field_bulk_joint_cutoff_return P Mat v hbulk N hN)
    simpa (config := {congrConsts := false}) only [←sourceMatrix_lift,one_smul,←hLift] using hl
  · intro A
    have hl := hc.mul (field_bulk_joint_born_return P Mat v hbulk N hN A)
    simpa (config := {congrConsts := false}) only [←sourceMatrix_readout,one_mul,←hRead] using hl

/-! Nonempty material is needed only to construct a nonzero K countercontrol. -/
section Countercontrol
variable [Nonempty Mat]

def fieldAuxCountercontrol : K P Mat := C2CompletedHilbertTensor.pure
  (EuclideanSpace.single (Classical.choice (inferInstance : Nonempty Mat),
    Classical.choice (inferInstance : Nonempty Mat)) 1)
  (auxiliaryCountercontrol P) (auxiliaryCountercontrol P) (auxiliaryCountercontrol P)

theorem fieldAuxCountercontrol_norm : ‖fieldAuxCountercontrol P Mat‖ = 1 := by
  simp (config := {congrConsts := false}) only [fieldAuxCountercontrol,C2CompletedHilbertTensor.pure_norm,
    EuclideanSpace.norm_single,norm_one,auxiliaryCountercontrol_norm,mul_one]

theorem fieldAuxCountercontrol_eventually_killed :
    ∀ᶠ n in atTop, fieldStage P Mat n (fieldAuxCountercontrol P Mat) = 0 := by
  filter_upwards [auxiliaryCountercontrol_eventually_killed P] with n hn
  rw [fieldStage,fieldAuxCountercontrol,tripleCut_pure,hn]
  simp (config := {congrConsts := false}) only [C2CompletedHilbertTensor.pure,TensorProduct.tmul_zero,TensorProduct.zero_tmul,map_zero]

/-- A unit pure auxiliary density has identity Born mass 1 initially, and
exactly zero at all sufficiently late projected stages. Hence bulk support
cannot be deleted from the mixed-state return. -/
theorem field_auxiliary_mass_countercontrol :
    inner ℂ (fieldAuxCountercontrol P Mat) (fieldAuxCountercontrol P Mat) = 1 ∧
    ∀ᶠ n in atTop, inner ℂ (fieldStage P Mat n (fieldAuxCountercontrol P Mat))
      (fieldStage P Mat n (fieldAuxCountercontrol P Mat)) = 0 := by
  constructor
  · rw [inner_self_eq_norm_sq_to_K,fieldAuxCountercontrol_norm]
    norm_num
  · filter_upwards [fieldAuxCountercontrol_eventually_killed P Mat] with n hn
    simp (config := {congrConsts := false}) only [hn,inner_zero_left]

end Countercontrol
end SixBirdsQGGR.Continuum.C2KerrNativeMixedContinuum
