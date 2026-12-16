import SixBirdsQGGR.Continuum.NativeD3GeometricCoreCommutator
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
P5477 / original V2.C3.BRACKETS. SOURCE ONLY / UNCOMPILED / AXIOMS UNCHECKED.
The geometric-core import denotes frozen P5463 in root's scratch import tree;
its dense-orbit dependency denotes frozen P5461, with root's unchanged public
signatures. The native action/factor/continuity owners are the accepted current
canonical sources. Only this new packet is written; root owns compilation.

The actual completed-K factor map is proved complex linear as a function of
bounded continuous native readouts. Positive-bound epsilon removal earns norm
at most 2. Actual all-order geometric Taylor estimates then earn operator-norm
C-infinity, actual FieldSmoothDomain invariance, and the commutator for EVERY
j : Fin 3 and EVERY P5463 AmbientReadout. No norm smoothness, commutator or
domain-preservation endpoint is an assumed field. No intrinsic coverage claim.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function MeasureTheory Filter
open scoped Topology ContDiff BoundedContinuousFunction Classical

namespace SixBirdsQGGR.Continuum.C3NativeD3FullFieldCommutator
open C2GlobalSphere C2GlobalNativeSampling C2D3CompletedFieldReturn
open C3NativeD3SpatialAction C3NativeD3FactorCovariance
open C3NativeD3DenseOrbitCore C3NativeD3GeometricCoreCommutator

/-- Cache precisely the already available real structure, without changing it. -/
private def fieldRealSpace (M : ℝ) (hM : 0 < M) : NormedSpace ℝ (K M hM) := inferInstance
attribute [local instance] fieldRealSpace

private def fieldRealModule (M : ℝ) (hM : 0 < M) : Module ℝ (K M hM) :=
  (fieldRealSpace M hM).toModule
attribute [local instance] fieldRealModule

private def fieldRealComplexTower (M : ℝ) (hM : 0 < M) :
    IsScalarTower ℝ ℂ (K M hM) := inferInstance
attribute [local instance] fieldRealComplexTower

private def fieldComplexRealComm (M : ℝ) (hM : 0 < M) :
    SMulCommClass ℂ ℝ (K M hM) where
  smul_comm c r v := by
    calc
      c • (r • v) = c • ((algebraMap ℝ ℂ r) • v) :=
        congrArg (fun w : K M hM => c • w) (algebraMap_smul ℂ r v).symm
      _ = (c * algebraMap ℝ ℂ r) • v := smul_smul _ _ _
      _ = (algebraMap ℝ ℂ r * c) • v :=
        congrArg (fun z : ℂ => z • v) (mul_comm _ _)
      _ = (algebraMap ℝ ℂ r) • (c • v) := (smul_smul _ _ _).symm
      _ = r • (c • v) := algebraMap_smul ℂ r (c • v)
attribute [local instance] fieldComplexRealComm

private def fieldOperatorRealSpace (M : ℝ) (hM : 0 < M) :
    NormedSpace ℝ (K M hM →L[ℂ] K M hM) := inferInstance
attribute [local instance] fieldOperatorRealSpace

private def fieldOperatorRealModule (M : ℝ) (hM : 0 < M) : Module ℝ (K M hM →L[ℂ] K M hM) :=
  (fieldOperatorRealSpace M hM).toModule
attribute [local instance] fieldOperatorRealModule

private theorem real_remainder_map {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (b c d : E) (r : ℝ) :
    L b-L c-r • L d = L (b-c-r • d) := by
  rw [L.map_sub,L.map_sub,L.map_smul]

private theorem factor_same_readout (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f g : FullTarget → ℂ) (hf : Measurable f) (hg : Measurable g)
    (C : ℝ) (hC : 0 < C) (hfC : ∀ x, ‖f x‖ ≤ C) (hgC : ∀ x, ‖g x‖ ≤ C)
    (hfg : f = g) :
    factorMultiplier M hM j f hf C hC hfC = factorMultiplier M hM j g hg C hC hgC := by
  subst g
  rfl

abbrev NativeReadout := FullTarget →ᵇ ℂ

def readoutBound (f : NativeReadout) : ℝ := ‖f‖+1

theorem readoutBound_pos (f : NativeReadout) : 0 < readoutBound f := by
  dsimp [readoutBound]
  positivity

theorem readoutBound_apply (f : NativeReadout) (x : FullTarget) : ‖f x‖ ≤ readoutBound f :=
  (f.norm_coe_le_norm x).trans (by dsimp [readoutBound]; linarith)

def boundedBulk (M : ℝ) (hM : 0 < M) (f : NativeReadout) :
    C2NativeLocalizedQuantum.Bulk M hM →L[ℂ] C2NativeLocalizedQuantum.Bulk M hM :=
  bulkMultiplier M hM f f.continuous.measurable (readoutBound f)
    (readoutBound_pos f).le (readoutBound_apply f)

theorem boundedBulk_ae (M : ℝ) (hM : 0 < M) (f : NativeReadout)
    (u : C2NativeLocalizedQuantum.Bulk M hM) :
    boundedBulk M hM f u =ᵐ[nativeMeasure M hM] fun x => f x*u x :=
  bulkMultiplier_ae M hM f f.continuous.measurable (readoutBound f)
    (readoutBound_pos f).le (readoutBound_apply f) u

/-! Linearity in the READOUT, distinct from the carried linearity in the
state. This uses actual Lp representative identities, never raw completion
representatives or a premise that tensoring arbitrary bounded maps is bounded. -/

theorem boundedBulk_add (M : ℝ) (hM : 0 < M) (f g : NativeReadout)
    (u : C2NativeLocalizedQuantum.Bulk M hM) :
    boundedBulk M hM (f+g) u = boundedBulk M hM f u+boundedBulk M hM g u := by
  apply Lp.ext
  filter_upwards [boundedBulk_ae M hM (f+g) u, boundedBulk_ae M hM f u,
    boundedBulk_ae M hM g u, Lp.coeFn_add (boundedBulk M hM f u)
      (boundedBulk M hM g u)] with x hfg hf hg hadd
  rw [hfg,hadd,Pi.add_apply,hf,hg]
  change (f x+g x)*u x = f x*u x+g x*u x
  ring

theorem boundedBulk_smul (M : ℝ) (hM : 0 < M) (c : ℂ) (f : NativeReadout)
    (u : C2NativeLocalizedQuantum.Bulk M hM) :
    boundedBulk M hM (c • f) u = c • boundedBulk M hM f u := by
  apply Lp.ext
  filter_upwards [boundedBulk_ae M hM (c • f) u, boundedBulk_ae M hM f u,
    Lp.coeFn_smul c (boundedBulk M hM f u)] with x hcf hf hsm
  rw [hcf,hsm,Pi.smul_apply,hf]
  change (c*f x)*u x = c*(f x*u x)
  ring

def boundedMode (M : ℝ) (hM : 0 < M) (f : NativeReadout) : H M hM →L[ℂ] H M hM :=
  modeMultiplier M hM f f.continuous.measurable (readoutBound f)
    (readoutBound_pos f).le (readoutBound_apply f)

theorem boundedMode_add (M : ℝ) (hM : 0 < M) (f g : NativeReadout) (u : H M hM) :
    boundedMode M hM (f+g) u = boundedMode M hM f u+boundedMode M hM g u := by
  change C2NativeLocalizedQuantum.bulkEmbedding M hM
      (boundedBulk M hM (f+g) (WithLp.ofLp u).1) =
    C2NativeLocalizedQuantum.bulkEmbedding M hM (boundedBulk M hM f (WithLp.ofLp u).1)+
      C2NativeLocalizedQuantum.bulkEmbedding M hM (boundedBulk M hM g (WithLp.ofLp u).1)
  rw [boundedBulk_add, map_add]

theorem boundedMode_smul (M : ℝ) (hM : 0 < M) (c : ℂ) (f : NativeReadout) (u : H M hM) :
    boundedMode M hM (c • f) u = c • boundedMode M hM f u := by
  change C2NativeLocalizedQuantum.bulkEmbedding M hM
      (boundedBulk M hM (c • f) (WithLp.ofLp u).1) =
    c • C2NativeLocalizedQuantum.bulkEmbedding M hM (boundedBulk M hM f (WithLp.ofLp u).1)
  rw [boundedBulk_smul, map_smul]

def boundedFactor (M : ℝ) (hM : 0 < M) (j : Fin 3) (f : NativeReadout) :
    K M hM →L[ℂ] K M hM :=
  factorMultiplier M hM j f f.continuous.measurable (readoutBound f)
    (readoutBound_pos f) (readoutBound_apply f)

theorem boundedFactor_pure (M : ℝ) (hM : 0 < M) (j : Fin 3) (f : NativeReadout)
    (v : InternalHilbert) (b c d : H M hM) :
    boundedFactor M hM j f (C2CompletedHilbertTensor.pure v b c d) =
      insertionLinear M hM j v b c d (boundedMode M hM f (selectFactor j b c d)) :=
  factorMultiplier_pure M hM j f f.continuous.measurable (readoutBound f)
    (readoutBound_pos f) (readoutBound_apply f) v b c d

theorem boundedFactor_add (M : ℝ) (hM : 0 < M) (j : Fin 3) (f g : NativeReadout) :
    boundedFactor M hM j (f+g) = boundedFactor M hM j f+boundedFactor M hM j g := by
  apply completed_operator_ext
  intro v b c d
  change boundedFactor M hM j (f+g) (C2CompletedHilbertTensor.pure v b c d) =
    boundedFactor M hM j f (C2CompletedHilbertTensor.pure v b c d) +
      boundedFactor M hM j g (C2CompletedHilbertTensor.pure v b c d)
  exact (boundedFactor_pure M hM j (f+g) v b c d).trans
    ((congrArg (insertionLinear M hM j v b c d)
      (boundedMode_add M hM f g (selectFactor j b c d))).trans
      (((insertionLinear M hM j v b c d).map_add _ _).trans
        (congrArg₂ (fun x y : K M hM => x+y)
          (boundedFactor_pure M hM j f v b c d).symm
          (boundedFactor_pure M hM j g v b c d).symm)))

theorem boundedFactor_smul (M : ℝ) (hM : 0 < M) (j : Fin 3) (c : ℂ) (f : NativeReadout) :
    boundedFactor M hM j (c • f) = c • boundedFactor M hM j f := by
  apply completed_operator_ext
  intro v b c₁ d
  change boundedFactor M hM j (c • f) (C2CompletedHilbertTensor.pure v b c₁ d) =
    c • boundedFactor M hM j f (C2CompletedHilbertTensor.pure v b c₁ d)
  exact (boundedFactor_pure M hM j (c • f) v b c₁ d).trans
    ((congrArg (insertionLinear M hM j v b c₁ d)
      (boundedMode_smul M hM c f (selectFactor j b c₁ d))).trans
      (((insertionLinear M hM j v b c₁ d).map_smul c _).trans
        (congrArg (fun x : K M hM => c • x)
          (boundedFactor_pure M hM j f v b c₁ d).symm)))

def factorReadoutLinear (M : ℝ) (hM : 0 < M) (j : Fin 3) :
    NativeReadout →ₗ[ℂ] (K M hM →L[ℂ] K M hM) where
  toFun := boundedFactor M hM j
  map_add' := boundedFactor_add M hM j
  map_smul' := boundedFactor_smul M hM j

/-- No dependence on the positive bound remains in this actual completed
operator, including at the zero readout. Measurability proofs are propositions. -/
theorem boundedFactor_eq_factorMultiplier (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f : NativeReadout) (C : ℝ) (hC : 0 < C) (hfC : ∀ x, ‖f x‖ ≤ C) :
    boundedFactor M hM j f =
      factorMultiplier M hM j f f.continuous.measurable C hC hfC :=
  factorMultiplier_bound_independent M hM j f f.continuous.measurable
    (readoutBound f) C (readoutBound_pos f) hC (readoutBound_apply f) hfC

/-- Remove the construction's strictly positive bound with epsilon/2.
This also earns the norm-zero endpoint; no sharp norm-C theorem is used. -/
theorem boundedFactor_norm (M : ℝ) (hM : 0 < M) (j : Fin 3) (f : NativeReadout) :
    ‖boundedFactor M hM j f‖ ≤ 2*‖f‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hC : 0 < ‖f‖+ε/2 := by positivity
  have hfC (x : FullTarget) : ‖f x‖ ≤ ‖f‖+ε/2 :=
    (f.norm_coe_le_norm x).trans (by linarith)
  have he := congrArg (fun T : K M hM →L[ℂ] K M hM => ‖T‖)
    (boundedFactor_eq_factorMultiplier M hM j f (‖f‖+ε/2) hC hfC)
  have hb := factorMultiplier_norm_bound M hM j f f.continuous.measurable
    (‖f‖+ε/2) hC hfC
  exact (he.le.trans hb).trans_eq (by ring)

/-- The actual bounded complex-linear lift. Its range is the ORIGINAL
completed-K operators, not an auxiliary/reference Hilbert representation. -/
def factorReadoutLift (M : ℝ) (hM : 0 < M) (j : Fin 3) :
    NativeReadout →L[ℂ] (K M hM →L[ℂ] K M hM) :=
  (factorReadoutLinear M hM j).mkContinuous 2 (boundedFactor_norm M hM j)

theorem factorReadoutLift_norm (M : ℝ) (hM : 0 < M) (j : Fin 3) :
    ‖factorReadoutLift M hM j‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (boundedFactor_norm M hM j)

theorem factorReadoutLift_zero (M : ℝ) (hM : 0 < M) (j : Fin 3) :
    factorReadoutLift M hM j 0 = 0 := (factorReadoutLift M hM j).map_zero

theorem factorReadoutLift_sub (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (f g : NativeReadout) :
    factorReadoutLift M hM j (f-g) = factorReadoutLift M hM j f-factorReadoutLift M hM j g :=
  (factorReadoutLift M hM j).map_sub f g

/-! Every geometric derivative has a bounded continuous native orbit, with
no compact-support-at-infinity assumption in the real group parameter. -/

def nativeReadoutOrbit (a : AmbientReadout) (n : ℕ) (s : ℝ) : NativeReadout :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (lieIter a n).native (phi s x),
      (lieIter a n).native_continuous.comp (phi_continuous s)⟩
    (2*(lieIter a n).bound)
    (fun x y => BoundedContinuousFunction.dist_le_two_norm'
      (iterated_native_global_bound a n s) x y)

@[simp] theorem nativeReadoutOrbit_apply (a : AmbientReadout) (n : ℕ) (s : ℝ) (x : FullTarget) :
    nativeReadoutOrbit a n s x = (lieIter a n).native (phi s x) := rfl

theorem nativeReadoutOrbit_norm (a : AmbientReadout) (n : ℕ) (s : ℝ) :
    ‖nativeReadoutOrbit a n s‖ ≤ (lieIter a n).bound :=
  (BoundedContinuousFunction.norm_le (lieIter a n).bound_pos.le).mpr
    (iterated_native_global_bound a n s)

theorem nativeReadoutOrbit_remainder_norm (a : AmbientReadout) (n : ℕ) (s t : ℝ) :
    ‖nativeReadoutOrbit a n t-nativeReadoutOrbit a n s -
      (t-s) • nativeReadoutOrbit a (n+1) s‖ ≤ (lieIter a (n+2)).bound*‖t-s‖^2 := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (lieIter a (n+2)).bound_pos.le (sq_nonneg _))).mpr
  intro x
  change ‖(lieIter a n).native (phi t x)-(lieIter a n).native (phi s x) -
    (t-s) • (lieIter a (n+1)).native (phi s x)‖ ≤ _
  exact native_orbit_remainder_bound a n s t x

theorem nativeReadoutOrbit_hasDerivAt (a : AmbientReadout) (n : ℕ) (s : ℝ) :
    HasDerivAt (nativeReadoutOrbit a n) (nativeReadoutOrbit a (n+1) s) s := by
  apply hasDerivAt_iff_tendsto.mpr
  have hbound (t : ℝ) : ‖t-s‖⁻¹ *
      ‖nativeReadoutOrbit a n t-nativeReadoutOrbit a n s -
        (t-s) • nativeReadoutOrbit a (n+1) s‖ ≤ (lieIter a (n+2)).bound*‖t-s‖ := by
    by_cases hts : t=s
    · subst t
      simp (config := {congrConsts := false}) only [sub_self,norm_zero,inv_zero,
        mul_zero,zero_smul,le_refl]
    · have hn : ‖t-s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hts)
      calc
        _ ≤ ‖t-s‖⁻¹*((lieIter a (n+2)).bound*‖t-s‖^2) :=
          mul_le_mul_of_nonneg_left (nativeReadoutOrbit_remainder_norm a n s t)
            (inv_nonneg.mpr (norm_nonneg _))
        _ = _ := by field_simp [hn]
  apply squeeze_zero (fun _ => by positivity) hbound
  have hc : Continuous (fun t : ℝ => (lieIter a (n+2)).bound*‖t-s‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  simpa (config := {congrConsts := false}) only [sub_self,norm_zero,mul_zero] using hc.tendsto s

theorem nativeReadoutOrbit_smooth (a : AmbientReadout) (n : ℕ) :
    ContDiff ℝ ∞ (nativeReadoutOrbit a n) := by
  have hall : ∀ k m : ℕ, ContDiff ℝ m (nativeReadoutOrbit a k) := by
    intro k m
    induction m generalizing k with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun s => (nativeReadoutOrbit_hasDerivAt a k s).continuousAt))
    | succ m ih =>
      rw [Nat.cast_add_one,contDiff_succ_iff_deriv]
      refine ⟨(fun s => (nativeReadoutOrbit_hasDerivAt a k s).differentiableAt),
        by simp (config := {congrConsts := false}),?_⟩
      have he : deriv (nativeReadoutOrbit a k) = nativeReadoutOrbit a (k+1) :=
        funext (fun s => (nativeReadoutOrbit_hasDerivAt a k s).deriv)
      rw [he]
      exact ih (k+1)
  exact contDiff_infty.mpr (hall n)

/-! Now actual operator-norm smoothness and derivative for ALL THREE old
factors. The common lift is earned above, not an assumed smoothness field. -/

def fieldReadoutOrbit (M : ℝ) (hM : 0 < M) (j : Fin 3) (a : AmbientReadout)
    (n : ℕ) (s : ℝ) : K M hM →L[ℂ] K M hM :=
  factorReadoutLift M hM j (nativeReadoutOrbit a n s)

/-- Literal return to the existing accepted factorMultiplier at its original
geometric bound. The completed operator, not only its pure action, agrees. -/
theorem fieldReadoutOrbit_eq_factorMultiplier (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (n : ℕ) (s : ℝ) :
    fieldReadoutOrbit M hM j a n s =
      factorMultiplier M hM j (fun x => (lieIter a n).native (phi s x))
        (((lieIter a n).native_continuous.comp (phi_continuous s)).measurable)
        (lieIter a n).bound (lieIter a n).bound_pos (iterated_native_global_bound a n s) :=
  boundedFactor_eq_factorMultiplier M hM j (nativeReadoutOrbit a n s)
    (lieIter a n).bound (lieIter a n).bound_pos (iterated_native_global_bound a n s)

theorem fieldReadoutOrbit_remainder_norm (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (n : ℕ) (s t : ℝ) :
    ‖fieldReadoutOrbit M hM j a n t-fieldReadoutOrbit M hM j a n s -
      (t-s) • fieldReadoutOrbit M hM j a (n+1) s‖ ≤ 2*(lieIter a (n+2)).bound*‖t-s‖^2 := by
  have he : fieldReadoutOrbit M hM j a n t-fieldReadoutOrbit M hM j a n s -
      (t-s) • fieldReadoutOrbit M hM j a (n+1) s =
      (factorReadoutLift M hM j).restrictScalars ℝ
        (nativeReadoutOrbit a n t-nativeReadoutOrbit a n s -
          (t-s) • nativeReadoutOrbit a (n+1) s) := by
    let L := (factorReadoutLift M hM j).restrictScalars ℝ
    change L (nativeReadoutOrbit a n t)-L (nativeReadoutOrbit a n s) -
      (t-s) • L (nativeReadoutOrbit a (n+1) s) =
        L (nativeReadoutOrbit a n t-nativeReadoutOrbit a n s -
          (t-s) • nativeReadoutOrbit a (n+1) s)
    exact real_remainder_map L.toLinearMap (nativeReadoutOrbit a n t)
      (nativeReadoutOrbit a n s) (nativeReadoutOrbit a (n+1) s) (t-s)
  rw [he]
  change ‖factorReadoutLift M hM j
    (nativeReadoutOrbit a n t-nativeReadoutOrbit a n s -
      (t-s) • nativeReadoutOrbit a (n+1) s)‖ ≤ _
  calc
    _ ≤ ‖factorReadoutLift M hM j‖ *
        ‖nativeReadoutOrbit a n t-nativeReadoutOrbit a n s -
          (t-s) • nativeReadoutOrbit a (n+1) s‖ := (factorReadoutLift M hM j).le_opNorm _
    _ ≤ 2 * ‖nativeReadoutOrbit a n t-nativeReadoutOrbit a n s -
          (t-s) • nativeReadoutOrbit a (n+1) s‖ :=
      mul_le_mul_of_nonneg_right (factorReadoutLift_norm M hM j) (norm_nonneg _)
    _ ≤ 2 * ((lieIter a (n+2)).bound*‖t-s‖^2) :=
      mul_le_mul_of_nonneg_left (nativeReadoutOrbit_remainder_norm a n s t)
        (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by ring

theorem fieldReadoutOrbit_hasDerivAt (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (n : ℕ) (s : ℝ) :
    HasDerivAt (fieldReadoutOrbit M hM j a n) (fieldReadoutOrbit M hM j a (n+1) s) s :=
  ((factorReadoutLift M hM j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
    (nativeReadoutOrbit_hasDerivAt a n s)

theorem fieldReadoutOrbit_smooth (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (n : ℕ) : ContDiff ℝ ∞ (fieldReadoutOrbit M hM j a n) :=
  ((factorReadoutLift M hM j).restrictScalars ℝ).contDiff.comp
    (nativeReadoutOrbit_smooth a n)

/-- The all-order covariance remains the accepted actual full-K covariance;
only bound-proof normalizations and the readout-to-operator return are used. -/
theorem fieldReadoutOrbit_covariance (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (n : ℕ) (s : ℝ) (v : K M hM) :
    fieldAction M hM s (fieldReadoutOrbit M hM j a n 0 v) =
      fieldReadoutOrbit M hM j a n s (fieldAction M hM s v) := by
  have hz := (fieldReadoutOrbit_eq_factorMultiplier M hM j a n 0).trans
    (factor_same_readout M hM j
      (fun x => (lieIter a n).native (phi 0 x)) (lieIter a n).native
      (((lieIter a n).native_continuous.comp (phi_continuous 0)).measurable)
      (lieIter a n).native_continuous.measurable
      (lieIter a n).bound (lieIter a n).bound_pos
      (iterated_native_global_bound a n 0) (lieIter a n).native_bound
      (funext (fun x => congrArg (lieIter a n).native (phi_zero x))))
  have ht := fieldReadoutOrbit_eq_factorMultiplier M hM j a n s
  have h := congrArg (fun T : K M hM →L[ℂ] K M hM => T v)
    (full_factor_geometric_covariance M hM s j (lieIter a n).native
      (lieIter a n).native_continuous.measurable (lieIter a n).bound
      (lieIter a n).bound_pos (lieIter a n).native_bound)
  exact (congrArg (fieldAction M hM s)
    (congrArg (fun T : K M hM →L[ℂ] K M hM => T v) hz)).trans
      (h.trans (congrArg (fun T : K M hM →L[ℂ] K M hM =>
        T (fieldAction M hM s v)) ht).symm)

/-- Every readout in the ENTIRE AmbientReadout class preserves the actual
P5461 smooth orbit domain on the unchanged completed K, in every factor. -/
theorem field_geometric_domain_invariance (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (v : FieldSmoothDomain M hM) :
    fieldReadoutOrbit M hM j a 0 0 v.val ∈ FieldSmoothDomain M hM :=
  smoothDomain_multiplier (fieldAction M hM) (fieldReadoutOrbit M hM j a 0)
    (fieldReadoutOrbit_smooth M hM j a 0) (fieldReadoutOrbit_covariance M hM j a 0) v

/-- The actual unbounded commutator on its earned invariant domain.
Order 1 is a.lie, the native xi a = chi(T) partial_X a proved in P5463. -/
theorem field_geometric_commutator (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (v : FieldSmoothDomain M hM) :
    fieldGenerator M hM ⟨fieldReadoutOrbit M hM j a 0 0 v.val,
      field_geometric_domain_invariance M hM j a v⟩ -
      fieldReadoutOrbit M hM j a 0 0 (fieldGenerator M hM v) =
        fieldReadoutOrbit M hM j a 1 0 v.val :=
  smoothDomain_commutator (fieldAction M hM) (actual_field_zero M hM)
    (fieldReadoutOrbit M hM j a 0) (fieldReadoutOrbit M hM j a 1 0)
    (fieldReadoutOrbit_smooth M hM j a 0) (fieldReadoutOrbit_hasDerivAt M hM j a 0 0)
    (fieldReadoutOrbit_covariance M hM j a 0) v

/-! Exact endpoint in the original accepted factor-multiplier notation,
including the actual geometric Lie readout, rather than only orbit indices. -/

def geometricFieldMultiplier (M : ℝ) (hM : 0 < M) (j : Fin 3) (a : AmbientReadout) :
    K M hM →L[ℂ] K M hM :=
  factorMultiplier M hM j a.native a.native_continuous.measurable
    a.bound a.bound_pos a.native_bound

theorem fieldReadoutOrbit_initial (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (n : ℕ) :
    fieldReadoutOrbit M hM j a n 0 = geometricFieldMultiplier M hM j (lieIter a n) := by
  exact (fieldReadoutOrbit_eq_factorMultiplier M hM j a n 0).trans
    (factor_same_readout M hM j
      (fun x => (lieIter a n).native (phi 0 x)) (lieIter a n).native
      (((lieIter a n).native_continuous.comp (phi_continuous 0)).measurable)
      (lieIter a n).native_continuous.measurable
      (lieIter a n).bound (lieIter a n).bound_pos
      (iterated_native_global_bound a n 0) (lieIter a n).native_bound
      (funext (fun x => congrArg (lieIter a n).native (phi_zero x))))

/-- The constructed operator curve IS the actual conjugation orbit on all
completed states; no operator-norm regularity of U itself is asserted. -/
theorem fieldReadoutOrbit_conjugation (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (n : ℕ) (s : ℝ) :
    (fieldAction M hM s).toContinuousLinearMap.comp
      ((geometricFieldMultiplier M hM j (lieIter a n)).comp
        (fieldAction M hM (-s)).toContinuousLinearMap) =
      fieldReadoutOrbit M hM j a n s := by
  apply ContinuousLinearMap.ext
  intro v
  change fieldAction M hM s
    (geometricFieldMultiplier M hM j (lieIter a n) (fieldAction M hM (-s) v)) =
      fieldReadoutOrbit M hM j a n s v
  have h := fieldReadoutOrbit_covariance M hM j a n s (fieldAction M hM (-s) v)
  have hi := congrArg (fun T : K M hM →L[ℂ] K M hM =>
    T (fieldAction M hM (-s) v)) (fieldReadoutOrbit_initial M hM j a n).symm
  have hg : fieldAction M hM s (fieldAction M hM (-s) v) = v := by
    simpa (config := {congrConsts := false}) only [add_neg_cancel,actual_field_zero] using
      actual_field_add M hM s (-s) v
  exact (congrArg (fieldAction M hM s) hi).trans
    (h.trans (congrArg (fieldReadoutOrbit M hM j a n s) hg))

theorem field_geometric_conjugation_smooth (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (n : ℕ) :
    ContDiff ℝ ∞ (fun s : ℝ => (fieldAction M hM s).toContinuousLinearMap.comp
      ((geometricFieldMultiplier M hM j (lieIter a n)).comp
        (fieldAction M hM (-s)).toContinuousLinearMap)) := by
  have he : (fun s : ℝ => (fieldAction M hM s).toContinuousLinearMap.comp
      ((geometricFieldMultiplier M hM j (lieIter a n)).comp
        (fieldAction M hM (-s)).toContinuousLinearMap)) =
      fieldReadoutOrbit M hM j a n :=
    funext (fieldReadoutOrbit_conjugation M hM j a n)
  exact Eq.mpr (congrArg (fun f : ℝ → (K M hM →L[ℂ] K M hM) => ContDiff ℝ ∞ f) he)
    (fieldReadoutOrbit_smooth M hM j a n)

theorem geometricFieldMultiplier_domain_invariance (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (v : FieldSmoothDomain M hM) :
    geometricFieldMultiplier M hM j a v.val ∈ FieldSmoothDomain M hM := by
  have he : fieldReadoutOrbit M hM j a 0 0 v.val = geometricFieldMultiplier M hM j a v.val :=
    congrArg (fun T : K M hM →L[ℂ] K M hM => T v.val)
      (fieldReadoutOrbit_initial M hM j a 0)
  exact Eq.mp (congrArg (fun w : K M hM => w ∈ FieldSmoothDomain M hM) he)
    (field_geometric_domain_invariance M hM j a v)

/-- [fieldGenerator,A_(j,a)] = A_(j,xi a) on the actual invariant domain,
for every factor and the entire declared AmbientReadout class. -/
theorem geometricFieldMultiplier_commutator (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (v : FieldSmoothDomain M hM) :
    fieldGenerator M hM ⟨geometricFieldMultiplier M hM j a v.val,
      geometricFieldMultiplier_domain_invariance M hM j a v⟩ -
      geometricFieldMultiplier M hM j a (fieldGenerator M hM v) =
        geometricFieldMultiplier M hM j a.lie v.val := by
  have h0 := fieldReadoutOrbit_initial M hM j a 0
  have h1 := fieldReadoutOrbit_initial M hM j a 1
  have hv : (⟨fieldReadoutOrbit M hM j a 0 0 v.val,
      field_geometric_domain_invariance M hM j a v⟩ : FieldSmoothDomain M hM) =
    ⟨geometricFieldMultiplier M hM j a v.val,
      geometricFieldMultiplier_domain_invariance M hM j a v⟩ :=
    Subtype.ext (congrArg (fun T : K M hM →L[ℂ] K M hM => T v.val) h0)
  have hg := congrArg (fieldGenerator M hM) hv
  have hm := congrArg (fun T : K M hM →L[ℂ] K M hM => T (fieldGenerator M hM v)) h0
  have ho := congrArg (fun T : K M hM →L[ℂ] K M hM => T v.val) h1
  exact (congrArg₂ (fun x y : K M hM => x-y) hg.symm hm.symm).trans
    ((field_geometric_commutator M hM j a v).trans ho)

/-- Explicit selected-Aux return with every other factor and both original
internal registers arbitrary. The whole Aux carrier remains present. -/
theorem fieldReadoutOrbit_auxiliary_zero (M : ℝ) (hM : 0 < M) (j : Fin 3)
    (a : AmbientReadout) (n : ℕ) (s : ℝ) (v : InternalHilbert) (b c d : H M hM)
    (u : C2NativeLocalizedQuantum.Aux M hM) :
    fieldReadoutOrbit M hM j a n s
      (insertFactor M hM j v b c d (WithLp.toLp 2 (0,u))) = 0 := by
  apply (congrArg (fun T : K M hM →L[ℂ] K M hM =>
    T (insertFactor M hM j v b c d (WithLp.toLp 2 (0,u))))
      (fieldReadoutOrbit_eq_factorMultiplier M hM j a n s)).trans
  exact factorMultiplier_auxiliary_zero M hM j
    (fun x => (lieIter a n).native (phi s x))
    (((lieIter a n).native_continuous.comp (phi_continuous s)).measurable)
    (lieIter a n).bound (lieIter a n).bound_pos (iterated_native_global_bound a n s)
    v b c d u

end SixBirdsQGGR.Continuum.C3NativeD3FullFieldCommutator
end
