import SixBirdsQGGR.Continuum.NativeD3DenseOrbitCore
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Bounded

/-!
P5463 / original V2.C3.BRACKETS. SOURCE ONLY / UNCOMPILED / UNCREDITED.
All owning imports refer to frozen source packets supplied in root's scratch
tree. Only this new packet is written. No compiler or axiom gate was run.

Concrete large geometric class: restrictions of arbitrary ambient real C_c∞
complex functions on E2×E3 whose compact support lies in UV<1. The state carrier
is still the original native Bulk/H/K; E2×E3 is only a geometric readout
extension space. Coverage of EVERY intrinsic native C_c∞ readout by this class
is NOT assumed or claimed. The exact formal endpoints/debts are in HANDOFF.md.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology ContDiff Manifold CompactlySupported InnerProductSpace Classical

namespace SixBirdsQGGR.Continuum.C3NativeD3GeometricCoreCommutator
open C2GlobalSphere C2GlobalNativeSampling C2D3CompletedFieldReturn
open C3NativeD3SpatialAction C3NativeD3DenseOrbitCore

abbrev Ambient := E2 × E3
def ambientDomain : Set Ambient := {z | z.1 0*z.1 1<1}
def sphereLocus : Set Ambient := {z | ‖z.2‖=1}

theorem ambientDomain_open : IsOpen ambientDomain :=
  isOpen_lt (((angleProj 0).continuous.comp continuous_fst).mul
    ((angleProj 1).continuous.comp continuous_fst)) continuous_const

def nativeEmbedding (x : FullTarget) : Ambient := (x.val.1,(x.val.2 : E3))

theorem nativeEmbedding_isEmbedding : Topology.IsEmbedding nativeEmbedding :=
  (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal).comp
    Topology.IsEmbedding.subtypeVal

theorem nativeEmbedding_continuous : Continuous nativeEmbedding :=
  nativeEmbedding_isEmbedding.continuous

theorem nativeEmbedding_smooth : ContMDiff ProductModel 𝓘(ℝ,Ambient) ∞ nativeEmbedding :=
  (contMDiff_fst.comp contMDiff_subtype_val).prodMk_space
    (contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_subtype_val))

theorem sphereLocus_closed : IsClosed sphereLocus :=
  isClosed_eq continuous_snd.norm continuous_const

/-- Compact ambient support away from UV=1 has compact preimage on the
actual full native sphere-bearing target, including all poles. -/
theorem compact_native_preimage (K : Set Ambient) (hK : IsCompact K)
    (hKD : K ⊆ ambientDomain) : IsCompact (nativeEmbedding ⁻¹' K) := by
  rw [nativeEmbedding_isEmbedding.isCompact_iff]
  have he : nativeEmbedding '' (nativeEmbedding ⁻¹' K) = K ∩ sphereLocus := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hx,?_⟩
      exact mem_sphere_zero_iff_norm.mp x.val.2.property
    · rintro ⟨hzK,hzS⟩
      let p : Sphere := ⟨z.2,mem_sphere_zero_iff_norm.mpr hzS⟩
      let x : FullTarget := ⟨(z.1,p),hKD hzK⟩
      exact ⟨x,hzK,rfl⟩
  rw [he]
  exact hK.inter_right sphereLocus_closed

/-- Primitive geometric regularity/support data, NOT norm-smoothness,
domain-invariance or commutator endpoint fields. -/
structure AmbientReadout where
  profile : C_c(Ambient, ℂ)
  smooth : ContDiff ℝ ∞ (profile : Ambient → ℂ)
  inside : tsupport (profile : Ambient → ℂ) ⊆ ambientDomain

def AmbientReadout.native (a : AmbientReadout) (x : FullTarget) : ℂ := a.profile (nativeEmbedding x)

theorem AmbientReadout.native_continuous (a : AmbientReadout) : Continuous a.native :=
  a.profile.continuous.comp nativeEmbedding_continuous

theorem AmbientReadout.native_smooth (a : AmbientReadout) :
    ContMDiff ProductModel 𝓘(ℝ,ℂ) ∞ a.native := a.smooth.contMDiff.comp nativeEmbedding_smooth

theorem AmbientReadout.native_compact (a : AmbientReadout) : HasCompactSupport a.native := by
  apply HasCompactSupport.intro
    (compact_native_preimage (tsupport (a.profile : Ambient → ℂ)) a.profile.hasCompactSupport a.inside)
  intro x hx
  apply notMem_support.mp
  intro hne
  exact hx (subset_tsupport a.profile hne)

def AmbientReadout.nativeCc (a : AmbientReadout) : C_c(FullTarget, ℂ) :=
  ⟨⟨a.native,a.native_continuous⟩,a.native_compact⟩

/-- The declared class is not a single control or a vacuous zero class:
it contains an actual smooth compact native readout equal to one at EVERY
chosen old-native point, including either pole and every allowed UV pair. -/
theorem exists_readout_at_nativePoint (x : FullTarget) :
    ∃ a : AmbientReadout, a.native x = 1 := by
  let c := nativeEmbedding x
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ambientDomain_open c x.property
  let b : ContDiffBump c := ⟨ε/4,ε/2,by positivity,by linarith⟩
  let a : AmbientReadout :=
    { profile := ⟨⟨fun z => (b z : ℂ),Complex.continuous_ofReal.comp b.continuous⟩,
        b.hasCompactSupport.comp_left Complex.ofReal_zero⟩
      smooth := Complex.ofRealCLM.contDiff.comp b.contDiff
      inside := by
        intro z hz
        have hb := tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero (b : Ambient → ℝ) hz
        rw [b.tsupport_eq] at hb
        apply hball
        have hd : dist z c ≤ ε/2 := by simpa (config := {congrConsts := false}) [b,Metric.mem_closedBall] using hb
        exact hd.trans_lt (half_lt_self hε) }
  refine ⟨a,?_⟩
  have hb : b c = 1 := b.one_of_mem_closedBall (by
    simp (config := {congrConsts := false}) only [Metric.mem_closedBall,dist_self]
    exact b.rIn_pos.le)
  simp (config := {congrConsts := false}) [AmbientReadout.native,a,c,hb]

def radialDirection : Ambient := (angles (-1) 1,0)

def velocity (z : Ambient) : Ambient := cutoff (timeL z.1) • radialDirection

theorem velocity_smooth : ContDiff ℝ ∞ velocity :=
  ((cutoff_smooth.comp (timeL.contDiff.comp contDiff_fst)).smul contDiff_const)

def ambientFlow (s : ℝ) (z : Ambient) : Ambient := (shear s z.1,z.2)

@[simp] theorem ambientFlow_native (s : ℝ) (x : FullTarget) :
    ambientFlow s (nativeEmbedding x) = nativeEmbedding (phi s x) := rfl

theorem ambientFlow_hasDerivAt (s : ℝ) (z : Ambient) :
    HasDerivAt (fun t : ℝ => ambientFlow t z) (velocity (ambientFlow s z)) s := by
  have h := (shear_parameter_hasDerivAt s z.1).prodMk (hasDerivAt_const s z.2)
  simpa (config := {congrConsts := false}) [ambientFlow, velocity, radialDirection, shear_time] using h

def ambientLie (f : Ambient → ℂ) (z : Ambient) : ℂ := fderiv ℝ f z (velocity z)

theorem ambientLie_smooth (a : AmbientReadout) : ContDiff ℝ ∞ (ambientLie a.profile) :=
  (a.smooth.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk velocity_smooth)

theorem ambientLie_tsupport_subset (f : Ambient → ℂ) :
    tsupport (ambientLie f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hnot
  have hf := fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot
  exact hz (by simp (config := {congrConsts := false}) [ambientLie,hf])

def AmbientReadout.lie (a : AmbientReadout) : AmbientReadout where
  profile :=
    ⟨⟨ambientLie a.profile,(ambientLie_smooth a).continuous⟩,
      a.profile.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (ambientLie_tsupport_subset _)⟩
  smooth := ambientLie_smooth a
  inside := (ambientLie_tsupport_subset _).trans a.inside

def lieIter (a : AmbientReadout) (n : ℕ) : AmbientReadout :=
  Nat.rec a (fun _ b => b.lie) n

def AmbientReadout.bound (a : AmbientReadout) : ℝ := ‖a.profile.toBoundedContinuousFunction‖+1

theorem AmbientReadout.bound_pos (a : AmbientReadout) : 0 < a.bound := by
  dsimp [AmbientReadout.bound]; positivity

theorem AmbientReadout.ambient_bound (a : AmbientReadout) (z : Ambient) :
    ‖a.profile z‖ ≤ a.bound :=
  (a.profile.toBoundedContinuousFunction.norm_coe_le_norm z).trans (by
    dsimp [AmbientReadout.bound]; linarith)

theorem AmbientReadout.native_bound (a : AmbientReadout) (x : FullTarget) :
    ‖a.native x‖ ≤ a.bound := a.ambient_bound (nativeEmbedding x)

/-- Literal old-native shear derivative. The angular component is zero
at EVERY sphere point, not merely in an Euler chart. -/
theorem native_readout_hasDerivAt (a : AmbientReadout) (x : FullTarget) (s : ℝ) :
    HasDerivAt (fun t : ℝ => a.native (phi t x)) (a.lie.native (phi s x)) s := by
  have hf : HasFDerivAt (a.profile : Ambient → ℂ)
      (fderiv ℝ (a.profile : Ambient → ℂ) (ambientFlow s (nativeEmbedding x)))
      (ambientFlow s (nativeEmbedding x)) :=
    (a.smooth.differentiable (by simp (config := {congrConsts := false}))).differentiableAt.hasFDerivAt
  have h := hf.comp_hasDerivAt s (ambientFlow_hasDerivAt s (nativeEmbedding x))
  simpa (config := {congrConsts := false}) [AmbientReadout.native, AmbientReadout.lie, ambientLie, ambientFlow_native] using h

def partialX (a : AmbientReadout) (x : FullTarget) : ℂ :=
  fderiv ℝ (a.profile : Ambient → ℂ) (nativeEmbedding x) radialDirection

/-- xi = chi(T) partial_X for the ACTUAL old-native cutoff shear. -/
theorem native_xi_return (a : AmbientReadout) (x : FullTarget) :
    a.lie.native x = cutoff (timeL x.val.1) • partialX a x := by
  exact (fderiv ℝ (a.profile : Ambient → ℂ) (nativeEmbedding x)).map_smul _ _

/-- Every iterated native derivative is again an actual compact smooth
geometric readout in the same declared class, with a constructed finite
global bound. No all-order derivative-bound record is assumed. -/
theorem iterated_native_derivative (a : AmbientReadout) (n : ℕ) (x : FullTarget) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (lieIter a n).native (phi t x))
      ((lieIter a (n+1)).native (phi s x)) s :=
  native_readout_hasDerivAt (lieIter a n) x s

theorem iterated_native_global_bound (a : AmbientReadout) (n : ℕ) (s : ℝ) (x : FullTarget) :
    ‖(lieIter a n).native (phi s x)‖ ≤ (lieIter a n).bound :=
  (lieIter a n).native_bound (phi s x)

theorem native_orbit_increment_bound (a : AmbientReadout) (n : ℕ) (s t : ℝ) (x : FullTarget) :
    ‖(lieIter a n).native (phi t x)-(lieIter a n).native (phi s x)‖ ≤
      (lieIter a (n+1)).bound * ‖t-s‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (iterated_native_derivative a n x r).hasDerivWithinAt)
    (fun r _ => iterated_native_global_bound a (n+1) r x)
    convex_univ (mem_univ s) (mem_univ t)

/-- Actual uniform quadratic Taylor remainder over ALL native points.
The coefficient is the constructed global bound of the second Lie derivative. -/
theorem native_orbit_remainder_bound (a : AmbientReadout) (n : ℕ) (s t : ℝ) (x : FullTarget) :
    ‖(lieIter a n).native (phi t x)-(lieIter a n).native (phi s x) -
      (t-s) • (lieIter a (n+1)).native (phi s x)‖ ≤
      (lieIter a (n+2)).bound * ‖t-s‖^2 := by
  let f : ℝ → ℂ := fun r => (lieIter a n).native (phi r x)
  let g : ℝ → ℂ := fun r => (lieIter a (n+1)).native (phi r x)
  let q : ℝ → ℂ := fun r => f r-f s-(r-s) • g s
  have hq (r : ℝ) : HasDerivAt q (g r-g s) r := by
    have h := ((iterated_native_derivative a n x r).sub_const (f s)).sub
      (((hasDerivAt_id r).sub_const s).smul_const (g s))
    simpa (config := {congrConsts := false}) [f,g,q] using h
  have hg (r : ℝ) (hr : r ∈ segment ℝ s t) :
      ‖g r-g s‖ ≤ ((lieIter a (n+2)).bound*‖t-s‖) := by
    exact (native_orbit_increment_bound a (n+1) s r x).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hr)
        (lieIter a (n+2)).bound_pos.le)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hq r).hasDerivWithinAt) hg (convex_segment (𝕜 := ℝ) s t)
    (left_mem_segment ℝ s t) (right_mem_segment ℝ s t)
  simpa (config := {congrConsts := false}) [q,f,g,pow_two,mul_assoc] using h

/-! Actual old-bulk multiplier orbit. The all-order scalar remainder above
is the input to a derived operator-norm derivative, not an assumed premise. -/

def bulkReadoutOrbit (M : ℝ) (hM : 0 < M) (a : AmbientReadout) (n : ℕ) (s : ℝ) :
    C2NativeLocalizedQuantum.Bulk M hM →L[ℂ] C2NativeLocalizedQuantum.Bulk M hM :=
  bulkMultiplier M hM (fun x => (lieIter a n).native (phi s x))
    (((lieIter a n).native_continuous.comp (phi_continuous s)).measurable)
    (lieIter a n).bound (lieIter a n).bound_pos.le
    (iterated_native_global_bound a n s)

theorem bulkReadoutOrbit_ae (M : ℝ) (hM : 0 < M) (a : AmbientReadout) (n : ℕ) (s : ℝ)
    (u : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkReadoutOrbit M hM a n s u =ᵐ[nativeMeasure M hM]
      fun x => (lieIter a n).native (phi s x) * u x :=
  bulkMultiplier_ae M hM _ _ _ _ _ u

theorem bulkReadoutOrbit_remainder_norm (M : ℝ) (hM : 0 < M) (a : AmbientReadout)
    (n : ℕ) (s t : ℝ) :
    ‖bulkReadoutOrbit M hM a n t-bulkReadoutOrbit M hM a n s -
      (t-s) • bulkReadoutOrbit M hM a (n+1) s‖ ≤ (lieIter a (n+2)).bound*‖t-s‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (lieIter a (n+2)).bound_pos.le (sq_nonneg _))
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (bulkReadoutOrbit M hM a n t u-bulkReadoutOrbit M hM a n s u)
      ((t-s) • bulkReadoutOrbit M hM a (n+1) s u),
    Lp.coeFn_sub (bulkReadoutOrbit M hM a n t u) (bulkReadoutOrbit M hM a n s u),
    Lp.coeFn_smul (t-s) (bulkReadoutOrbit M hM a (n+1) s u),
    bulkReadoutOrbit_ae M hM a n t u, bulkReadoutOrbit_ae M hM a n s u,
    bulkReadoutOrbit_ae M hM a (n+1) s u] with x hsub hpair hsm ht hs hd
  change ‖((bulkReadoutOrbit M hM a n t u-bulkReadoutOrbit M hM a n s u -
      (t-s) • bulkReadoutOrbit M hM a (n+1) s u) : C2NativeLocalizedQuantum.Bulk M hM) x‖ ≤ _
  rw [hsub,Pi.sub_apply,hpair,Pi.sub_apply,hsm,Pi.smul_apply,ht,hs,hd]
  have he : ((lieIter a n).native (phi t x)*u x-(lieIter a n).native (phi s x)*u x -
      (t-s) • ((lieIter a (n+1)).native (phi s x)*u x)) =
      ((lieIter a n).native (phi t x)-(lieIter a n).native (phi s x)-
        (t-s) • (lieIter a (n+1)).native (phi s x))*u x := by
    simp (config := {congrConsts := false}) only [Complex.real_smul]; ring
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right (native_orbit_remainder_bound a n s t x) (norm_nonneg _)

theorem bulkReadoutOrbit_hasDerivAt (M : ℝ) (hM : 0 < M) (a : AmbientReadout) (n : ℕ) (s : ℝ) :
    HasDerivAt (bulkReadoutOrbit M hM a n) (bulkReadoutOrbit M hM a (n+1) s) s := by
  apply hasDerivAt_iff_tendsto.mpr
  have hbound (t : ℝ) : ‖t-s‖⁻¹ *
      ‖bulkReadoutOrbit M hM a n t-bulkReadoutOrbit M hM a n s -
        (t-s) • bulkReadoutOrbit M hM a (n+1) s‖ ≤ (lieIter a (n+2)).bound*‖t-s‖ := by
    by_cases hts : t=s
    · subst t
      simp (config := {congrConsts := false}) only [sub_self,norm_zero,inv_zero,
        zero_mul,mul_zero,zero_smul,sub_zero,le_refl]
    · have hn : ‖t-s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hts)
      calc
        _ ≤ ‖t-s‖⁻¹ * ((lieIter a (n+2)).bound*‖t-s‖^2) :=
          mul_le_mul_of_nonneg_left (bulkReadoutOrbit_remainder_norm M hM a n s t)
            (inv_nonneg.mpr (norm_nonneg _))
        _ = (lieIter a (n+2)).bound*‖t-s‖ := by field_simp [hn]
  apply squeeze_zero (fun _ => by positivity) hbound
  have hc : Continuous (fun t : ℝ => (lieIter a (n+2)).bound*‖t-s‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  simpa (config := {congrConsts := false}) only [sub_self,norm_zero,mul_zero] using hc.tendsto s

/-- The all-order native scalar bounds earn C-infinity in OPERATOR NORM,
not merely pointwise or strong differentiability. -/
theorem bulkReadoutOrbit_smooth (M : ℝ) (hM : 0 < M) (a : AmbientReadout) (n : ℕ) :
    ContDiff ℝ ∞ (bulkReadoutOrbit M hM a n) := by
  have hall : ∀ k m : ℕ, ContDiff ℝ m (bulkReadoutOrbit M hM a k) := by
    intro k m
    induction m generalizing k with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun s => (bulkReadoutOrbit_hasDerivAt M hM a k s).continuousAt))
    | succ m ih =>
      rw [Nat.cast_add_one,contDiff_succ_iff_deriv]
      refine ⟨(fun s => (bulkReadoutOrbit_hasDerivAt M hM a k s).differentiableAt),by simp,?_⟩
      have he : deriv (bulkReadoutOrbit M hM a k) = bulkReadoutOrbit M hM a (k+1) :=
        funext (fun s => (bulkReadoutOrbit_hasDerivAt M hM a k s).deriv)
      rw [he]
      exact ih (k+1)
  exact contDiff_infty.mpr (hall n)

theorem bulkReadoutOrbit_covariance (M : ℝ) (hM : 0 < M) (a : AmbientReadout)
    (s : ℝ) (u : C2NativeLocalizedQuantum.Bulk M hM) :
    bulkAction M hM s (bulkReadoutOrbit M hM a 0 0 u) =
      bulkReadoutOrbit M hM a 0 s (bulkAction M hM s u) := by
  simpa (config := {congrConsts := false}) only [bulkReadoutOrbit,lieIter,phi_zero,Function.comp_def] using
    bulk_geometric_covariance M hM a.native a.native_continuous.measurable a.bound a.bound_pos.le
      a.native_bound s u

/-! Generic product calculus. The norm-smooth operator orbit and its actual
derivative are proved above and instantiated below; these are not new
target-bearing assumption records or claimed generic native applicability. -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def realOperators : (E →L[ℂ] E) →L[ℝ] (E →L[ℝ] E) :=
  ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ

theorem smoothDomain_multiplier (U : ℝ → E →ₗᵢ[ℂ] E) (B : ℝ → E →L[ℂ] E)
    (hB : ContDiff ℝ ∞ B) (hcov : ∀ s v, U s (B 0 v) = B s (U s v))
    (v : smoothDomain U) : B 0 v.val ∈ smoothDomain U := by
  change ContDiff ℝ ∞ (fun s : ℝ => U s (B 0 v.val))
  have he : (fun s : ℝ => U s (B 0 v.val)) = (fun s : ℝ => B s (U s v.val)) :=
    funext (fun s => hcov s v.val)
  rw [he]
  exact ((realOperators (E := E)).contDiff.comp hB).clm_apply v.property

theorem smoothDomain_commutator (U : ℝ → E →ₗᵢ[ℂ] E)
    (hzero : ∀ v, U 0 v = v) (B : ℝ → E →L[ℂ] E) (B' : E →L[ℂ] E)
    (hB : ContDiff ℝ ∞ B) (hB' : HasDerivAt B B' 0)
    (hcov : ∀ s v, U s (B 0 v) = B s (U s v)) (v : smoothDomain U) :
    orbitGenerator U ⟨B 0 v.val,smoothDomain_multiplier U B hB hcov v⟩ -
      B 0 (orbitGenerator U v) = B' v.val := by
  have hreal := (realOperators (E := E)).hasFDerivAt.comp_hasDerivAt 0 hB'
  have hprod := hreal.clm_apply (orbitGenerator_hasDerivAt_zero U v)
  have he : (fun s : ℝ => (realOperators (E := E) (B s)) (U s v.val)) =
      (fun s : ℝ => U s (B 0 v.val)) := funext (fun s => (hcov s v.val).symm)
  simp (config := {congrConsts := false}) only [Function.comp_def] at hprod
  rw [he] at hprod
  have h := (orbitGenerator_hasDerivAt_zero U
    ⟨B 0 v.val,smoothDomain_multiplier U B hB hcov v⟩).unique hprod
  change orbitGenerator U ⟨B 0 v.val,smoothDomain_multiplier U B hB hcov v⟩ =
    B' (U 0 v.val)+B 0 (orbitGenerator U v) at h
  rw [hzero] at h
  rw [h]
  abel

end

/-- Actual old-native Bulk smooth-domain invariance for EVERY readout in
the declared ambient-restriction geometric class. -/
theorem bulk_geometric_domain_invariance (M : ℝ) (hM : 0 < M) (a : AmbientReadout)
    (v : BulkSmoothDomain M hM) :
    bulkReadoutOrbit M hM a 0 0 v.val ∈ BulkSmoothDomain M hM :=
  smoothDomain_multiplier (bulkAction M hM) (bulkReadoutOrbit M hM a 0)
    (bulkReadoutOrbit_smooth M hM a 0) (bulkReadoutOrbit_covariance M hM a) v

/-- Actual commutator [A,M_a]=M_(xi a) on P5461's OLD native bulk smooth
orbit domain. xi is identified with chi(T) partial_X above, not supplied. -/
theorem bulk_geometric_commutator (M : ℝ) (hM : 0 < M) (a : AmbientReadout)
    (v : BulkSmoothDomain M hM) :
    bulkGenerator M hM ⟨bulkReadoutOrbit M hM a 0 0 v.val,
      bulk_geometric_domain_invariance M hM a v⟩ -
      bulkReadoutOrbit M hM a 0 0 (bulkGenerator M hM v) = bulkReadoutOrbit M hM a 1 0 v.val :=
  smoothDomain_commutator (bulkAction M hM) (bulkAction_zero M hM)
    (bulkReadoutOrbit M hM a 0) (bulkReadoutOrbit M hM a 1 0)
    (bulkReadoutOrbit_smooth M hM a 0) (bulkReadoutOrbit_hasDerivAt M hM a 0 0)
    (bulkReadoutOrbit_covariance M hM a) v

/-! Extend by the EXISTING embedding/projection, retaining all old Aux.
This gives the same zero-on-Aux geometric readout convention as P5449. -/

def modeLift (M : ℝ) (hM : 0 < M) :
    (C2NativeLocalizedQuantum.Bulk M hM →L[ℂ] C2NativeLocalizedQuantum.Bulk M hM) →L[ℂ]
      (H M hM →L[ℂ] H M hM) :=
  ((ContinuousLinearMap.compL ℂ (H M hM) (C2NativeLocalizedQuantum.Bulk M hM) (H M hM)).flip
    (WithLp.fstL 2 ℂ _ _)).comp
    ((ContinuousLinearMap.compL ℂ (C2NativeLocalizedQuantum.Bulk M hM)
      (C2NativeLocalizedQuantum.Bulk M hM) (H M hM))
      (C2NativeLocalizedQuantum.bulkEmbedding M hM).toContinuousLinearMap)

def modeReadoutOrbit (M : ℝ) (hM : 0 < M) (a : AmbientReadout) (n : ℕ) (s : ℝ) :
    H M hM →L[ℂ] H M hM := modeLift M hM (bulkReadoutOrbit M hM a n s)

theorem modeReadoutOrbit_auxiliary_zero (M : ℝ) (hM : 0 < M) (a : AmbientReadout)
    (n : ℕ) (s : ℝ) (u : C2NativeLocalizedQuantum.Aux M hM) :
    modeReadoutOrbit M hM a n s (WithLp.toLp 2 (0,u)) = 0 := by
  change C2NativeLocalizedQuantum.bulkEmbedding M hM (bulkReadoutOrbit M hM a n s 0) = 0
  rw [map_zero,map_zero]

theorem modeReadoutOrbit_smooth (M : ℝ) (hM : 0 < M) (a : AmbientReadout) (n : ℕ) :
    ContDiff ℝ ∞ (modeReadoutOrbit M hM a n) :=
  ((modeLift M hM).restrictScalars ℝ).contDiff.comp (bulkReadoutOrbit_smooth M hM a n)

theorem modeReadoutOrbit_hasDerivAt (M : ℝ) (hM : 0 < M) (a : AmbientReadout) (n : ℕ) (s : ℝ) :
    HasDerivAt (modeReadoutOrbit M hM a n) (modeReadoutOrbit M hM a (n+1) s) s :=
  ((modeLift M hM).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (bulkReadoutOrbit_hasDerivAt M hM a n s)

theorem modeReadoutOrbit_covariance (M : ℝ) (hM : 0 < M) (a : AmbientReadout)
    (s : ℝ) (u : H M hM) :
    modeAction M hM s (modeReadoutOrbit M hM a 0 0 u) =
      modeReadoutOrbit M hM a 0 s (modeAction M hM s u) := by
  have hreturn (n : ℕ) (r : ℝ) (w : H M hM) :
      modeReadoutOrbit M hM a n r w =
        modeMultiplier M hM (fun x => (lieIter a n).native (phi r x))
          (((lieIter a n).native_continuous.comp (phi_continuous r)).measurable)
          (lieIter a n).bound (lieIter a n).bound_pos.le
          (iterated_native_global_bound a n r) w := rfl
  rw [hreturn,hreturn]
  simpa (config := {congrConsts := false}) only [lieIter,phi_zero,Function.comp_def] using
    mode_geometric_covariance M hM s a.native a.native_continuous.measurable
      a.bound a.bound_pos.le a.native_bound u

theorem mode_geometric_domain_invariance (M : ℝ) (hM : 0 < M) (a : AmbientReadout)
    (v : ModeSmoothDomain M hM) : modeReadoutOrbit M hM a 0 0 v.val ∈ ModeSmoothDomain M hM :=
  smoothDomain_multiplier (modeAction M hM) (modeReadoutOrbit M hM a 0)
    (modeReadoutOrbit_smooth M hM a 0) (modeReadoutOrbit_covariance M hM a) v

theorem mode_geometric_commutator (M : ℝ) (hM : 0 < M) (a : AmbientReadout)
    (v : ModeSmoothDomain M hM) :
    modeGenerator M hM ⟨modeReadoutOrbit M hM a 0 0 v.val,
      mode_geometric_domain_invariance M hM a v⟩ -
      modeReadoutOrbit M hM a 0 0 (modeGenerator M hM v) = modeReadoutOrbit M hM a 1 0 v.val :=
  smoothDomain_commutator (modeAction M hM) (modeAction_zero M hM)
    (modeReadoutOrbit M hM a 0) (modeReadoutOrbit M hM a 1 0)
    (modeReadoutOrbit_smooth M hM a 0) (modeReadoutOrbit_hasDerivAt M hM a 0 0)
    (modeReadoutOrbit_covariance M hM a) v

end SixBirdsQGGR.Continuum.C3NativeD3GeometricCoreCommutator
end
