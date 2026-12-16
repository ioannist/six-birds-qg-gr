import SixBirdsQGGR.Continuum.ActualSmoothConstraintDomain
import SixBirdsQGGR.Continuum.ActualOriginalSourceFrames

/-! Uncompiled actual-admission consumer. ROOT's compact native/spectral
construction below is to be fused with P6565 actual spacelike/source-chart
geometry before qualification. No original obligation or formal credit. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000

/-! ROOT source construction, UNCOMPILED / UNAUDITED.
Append to the actual smooth common-domain owner. Original V2.C3.BRACKETS.
This pays only actual native-Jacobian admission when checked. Full spacelike,
mass/source-chart, original shells, W and bracket/physical returns remain.
The original coefficient radii are chosen ONCE; the unit brick is auxiliary
to a proof of exact scaling, never a change of physical coefficient carrier. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical BigOperators ContDiff
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.CompactAdmission
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

/-- The compact universal-quantifier law, proved by the actual tube lemma.
The varying space need not be normed or first countable. -/
theorem compact_forall_open {X B Y : Type*}
    [TopologicalSpace X] [TopologicalSpace B] [CompactSpace B]
    [TopologicalSpace Y] (f : X × B → Y) (hf : Continuous f)
    (O : Set Y) (hO : IsOpen O) :
    IsOpen {x : X | ∀ b : B, f (x,b) ∈ O} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hp : ({x} : Set X) ×ˢ (Set.univ : Set B) ⊆ f ⁻¹' O := by
    rintro ⟨y,b⟩ ⟨hy,hb⟩
    have he : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact hx b
  obtain ⟨U,V,hU,hV,hxU,hBV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hO.preimage hf) hp
  have hxu : x ∈ U := hxU (by simp (config := {congrConsts := false}) only [Set.mem_singleton_iff])
  filter_upwards [hU.mem_nhds hxu] with y hy b
  exact hUV ⟨hy,hBV (Set.mem_univ b)⟩

/-- Joint scalar continuity and compactness give ONE scalar neighborhood for
the whole compact family, not separate radii for its members. -/
theorem compact_scalar_eventually (K : Set F) (hK : IsCompact K)
    (O : Set F) (hO : IsOpen O) (hzero : (0 : F) ∈ O) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ u ∈ K, r • u ∈ O := by
  have hp : ({0} : Set ℝ) ×ˢ K ⊆ (fun p : ℝ × F => p.1 • p.2) ⁻¹' O := by
    rintro ⟨r,u⟩ ⟨hr,hu⟩
    have he : r = 0 := Set.mem_singleton_iff.mp hr
    subst r
    change (0 : ℝ) • u ∈ O
    simpa (config := {congrConsts := false}) only [zero_smul] using hzero
  obtain ⟨U,V,hU,hV,hzeroU,hKV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hO.preimage continuous_smul) hp
  have hz : (0 : ℝ) ∈ U := hzeroU (by simp (config := {congrConsts := false}) only [Set.mem_singleton_iff])
  filter_upwards [hU.mem_nhds hz] with r hr u hu
  have hp : (r,u) ∈ U ×ˢ V := ⟨hr,hKV hu⟩
  exact hUV hp

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (m : ℕ → Mode)

private theorem actualDeltaFormula (r : ℝ) (j : ℕ) :
    delta c m r j = r * (1/2 : ℝ)^j * Real.exp (-(frequencySize (m j))^2) /
      (1 + (L c m j : ℝ)) := rfl

theorem delta_scales (r : ℝ) (j : ℕ) :
    delta c m r j = r * delta c m 1 j := by
  rw [actualDeltaFormula,actualDeltaFormula]
  ring

/-- A coefficient in the ORIGINAL radius-epsilon carrier is represented by
an auxiliary unit-brick point. The final carrier/radii are never modified. -/
def unitCoefficient (hepsilon : 0 < epsilon) (a : Coefficients c m epsilon) :
    Coefficients c m 1 := by
  refine ⟨fun j => a.val j / epsilon,?_⟩
  intro j
  rw [abs_div,abs_of_pos hepsilon]
  apply (div_le_iff₀ hepsilon).mpr
  calc
    |a.val j| ≤ delta c m epsilon j := a.property j
    _ = delta c m 1 j * epsilon := by rw [delta_scales]; ring

/-- LITERAL scaling of the actual tsum, in the full all-derivative carrier. -/
theorem S_scale_unit (hepsilon : 0 < epsilon) (a : Coefficients c m epsilon) :
    S c m hepsilon a = epsilon • S c m (by norm_num : (0 : ℝ) < 1)
      (unitCoefficient c m hepsilon a) := by
  apply Subtype.ext
  funext x
  change (∑' j : ℕ, a.val j • txModeFunction (m j) x) =
    epsilon • ∑' j : ℕ, (a.val j / epsilon) • txModeFunction (m j) x
  have hs : Summable (fun j : ℕ => (a.val j / epsilon) • txModeFunction (m j) x) := by
    simpa (config := {congrConsts := false}) only [unitCoefficient] using
      (series_summable c m (by norm_num : (0 : ℝ) < 1)
        (unitCoefficient c m hepsilon a) x)
  rw [← Summable.tsum_const_smul epsilon hs]
  apply tsum_congr
  intro j
  rw [smul_smul]
  congr 1
  field_simp [hepsilon.ne']

/-- ONE exact old coefficient brick lies in ANY actually established open
reference neighborhood. No C2 norm, selected mode-growth estimate, later radius
shrink, or dimension-by-dimension neighborhood construction is required. -/
theorem exists_brick_in_open (O : Set F) (hO : IsOpen O) (hzero : (0 : F) ∈ O) :
    ∃ epsilon : ℝ, ∃ hepsilon : 0 < epsilon, epsilon ≤ 1/8 ∧
      ∀ a : Coefficients c m epsilon, S c m hepsilon a ∈ O := by
  let K := BrickImage c m (epsilon := 1) (by norm_num : (0 : ℝ) < 1)
  have hK : IsCompact K := actualBrickImage_isCompact c m (by norm_num : (0 : ℝ) < 1)
  have ht := compact_scalar_eventually K hK O hO hzero
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp ht
  let epsilon := min (1/8 : ℝ) (d/2)
  have hepsilon : 0 < epsilon := lt_min (by norm_num) (by positivity)
  have he : dist epsilon (0 : ℝ) < d := by
    rw [dist_eq_norm,sub_zero,Real.norm_eq_abs,abs_of_pos hepsilon]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨epsilon,hepsilon,min_le_left _ _,?_⟩
  intro a
  rw [S_scale_unit c m hepsilon a]
  apply hball he
  exact ⟨unitCoefficient c m hepsilon a,rfl⟩

/-- Actual original zero native profile, not an admission premise. -/
theorem native_zero_admitted (z : NativeCompactSupport c) :
    (z.val,(0 : NativeVariation)) ∈ actualJacobianLocus := by
  change (z.val,(z.val+0,ContinuousLinearMap.id ℝ NativeE+0)) ∈
    ActualNativeFirstJetDerivatives.jetDomain
  have hz := c.support_domain z.property
  delta ActualNativeFirstJetDerivatives.jetDomain
  simp (config := {congrConsts := false}) only [add_zero,Set.mem_prod,Metric.mem_ball,dist_self]
  exact ⟨hz,hz,by norm_num⟩

/-- The actual FOUR-dimensional native finite-jet locus. Its profile retains
the full cutoff derivative Dchi, the metric density and the true native point. -/
def nativeAdmissible : Set F :=
  {u | ∀ z : NativeCompactSupport c,
    (nativeBaseProfile c z,nativeJacobianJetProfile c u z) ∈ actualJacobianLocus}

theorem nativeAdmissible_open : IsOpen (nativeAdmissible c) := by
  have hc : Continuous (fun p : F × NativeCompactSupport c =>
      (nativeBaseProfile c p.2,nativeJacobianJetProfile c p.1 p.2)) :=
    ((nativeBaseProfile c).continuous.comp continuous_snd).prodMk
      (continuous_eval.comp
        (((nativeJacobianJetProfile c).continuous.comp continuous_fst).prodMk continuous_snd))
  exact compact_forall_open _ hc actualJacobianLocus actualJacobianLocus_open

theorem zero_mem_nativeAdmissible : (0 : F) ∈ nativeAdmissible c := by
  intro z
  change (z.val,nativeJacobianJetProfile c (0 : F) z) ∈ actualJacobianLocus
  rw [map_zero,ContinuousMap.zero_apply]
  exact native_zero_admitted c z

/-- Original native-primitive eligibility is EARNED for one literal old brick
before every coefficient point and every finite restriction. No hypothesis
assumes that brick admission, primitive closure, density or word invariance. -/
theorem exists_native_admissible_brick :
    ∃ epsilon : ℝ, ∃ hepsilon : 0 < epsilon, epsilon ≤ 1/8 ∧
      ∀ (a : Coefficients c m epsilon) (z : NativeCompactSupport c),
        Primitive.graph (nativeBaseProfile c)
          (0+nativeJacobianJetProfile c (S c m hepsilon a)) z ∈ actualJacobianLocus := by
  obtain ⟨epsilon,hepsilon,hsmall,ha⟩ := exists_brick_in_open c m
    (nativeAdmissible c) (nativeAdmissible_open c) (zero_mem_nativeAdmissible c)
  refine ⟨epsilon,hepsilon,hsmall,?_⟩
  intro a z
  change (nativeBaseProfile c z,
    ((0 : C(NativeCompactSupport c,NativeVariation))+
      nativeJacobianJetProfile c (S c m hepsilon a)) z) ∈ actualJacobianLocus
  simpa (config := {congrConsts := false}) only [zero_add] using ha a z

end SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.CompactAdmission
end


/-! P6559 SOURCE ONLY. Fuse after P6557's complete series/coefficient packet.
ROOT alone compiles. No canonical source is changed by this lane. -/
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent ActualSmoothConstraintDomain.Brick

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (m : ℕ → Mode)
  (hepsilon : 0 < epsilon)

/-- Literal old radii; only coordinates outside I become zero. -/
def restrictCoefficient (I : Finset ℕ) (a : Coefficients c m epsilon) :
    Coefficients c m epsilon :=
  ⟨fun j => if j ∈ I then a.val j else 0, by
    intro j
    change |if j ∈ I then a.val j else 0| ≤ delta c m epsilon j
    split_ifs with hj
    · exact a.property j
    · simpa (config := {congrConsts := false}) only [abs_zero] using (delta_pointwise c m hepsilon j).1.le⟩

@[simp] theorem restrictCoefficient_apply (I : Finset ℕ)
    (a : Coefficients c m epsilon) (j : ℕ) :
    (restrictCoefficient c m hepsilon I a).val j =
      if j ∈ I then a.val j else 0 := rfl

/-- No shell-order assumption. Equality is in the actual full smooth carrier. -/
theorem S_restrict (I : Finset ℕ) (a : Coefficients c m epsilon) :
    S c m hepsilon (restrictCoefficient c m hepsilon I a) =
      ∑ j ∈ I, a.val j • txMode (m j) := by
  apply Subtype.ext
  funext x
  rw [S_apply]
  rw [tsum_eq_sum (s := I) (fun j hj => by
    simp (config := {congrConsts := false}) only [restrictCoefficient_apply, if_neg hj, zero_smul])]
  simp (config := {congrConsts := false}) only [Finset.sum_apply, Submodule.coe_sum, Submodule.coe_smul,
    Pi.smul_apply, restrictCoefficient_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_pos hj]
  rfl

/-- Exact actual finite-alphabet constructor on the subtype I. -/
theorem S_restrict_finiteDirection (I : Finset ℕ) (a : Coefficients c m epsilon) :
    S c m hepsilon (restrictCoefficient c m hepsilon I a) =
      finiteDirection (fun j : I => m j.val) (fun j : I => a.val j.val) := by
  rw [S_restrict c m hepsilon]
  apply Subtype.ext
  funext x
  rw [finiteDirection_apply]
  delta oldFourierDisplacement
  simp (config := {congrConsts := false}) only [Submodule.coe_sum,Submodule.coe_smul,
    Finset.sum_apply,Pi.smul_apply]
  change (∑ j ∈ I, a.val j • txModeFunction (m j) x) =
    ∑ j : I, (a.val j.val * scalarMode (m j.val) x) •
      (Pi.single (m j.val).component (1 : ℝ) : TXCoordinates)
  rw [← Finset.sum_coe_sort I (fun j => a.val j • txModeFunction (m j) x)]
  apply Finset.sum_congr rfl
  intro j hj
  change a.val j.val • (scalarMode (m j.val) x •
    (Pi.single (m j.val).component (1 : ℝ) : TXCoordinates)) = _
  rw [smul_smul]

/-- Literal native displacement, hence the accepted finite first-jet adapter
also applies by rewriting this equality. -/
theorem S_restrict_native (I : Finset ℕ) (a : Coefficients c m epsilon)
    (z : C2GlobalSphere.StereoCoordinates) :
    extendNative c (S c m hepsilon (restrictCoefficient c m hepsilon I a)) z =
      displacement c (fun j : I => m j.val) (fun j : I => a.val j.val) z := by
  rw [S_restrict_finiteDirection c m hepsilon]
  exact finiteDirection_native c _ _ z

include hepsilon in
/-- The chosen-witness budget is earned on EVERY finite restriction.
This says nothing about an infinite L-weighted open domain on full F. -/
theorem finiteSubset_budget (I : Finset ℕ) (a : Coefficients c m epsilon) :
    (lipschitzBudget c (fun j : I => m j.val) (fun j : I => a.val j.val) : ℝ)
      ≤ 2*epsilon := by
  have hold := oldDelta_summable_budget m hepsilon.le
  simp (config := {congrConsts := false}) only [lipschitzBudget, NNReal.coe_sum, NNReal.coe_mul,
    coe_nnnorm, Real.norm_eq_abs]
  calc
    _ ≤ ∑ j : I, oldDelta m epsilon j.val := by
      apply Finset.sum_le_sum
      intro j hj
      exact (mul_le_mul_of_nonneg_right (a.property j.val)
        (L c m j.val).coe_nonneg).trans (delta_pointwise c m hepsilon j.val).2.2
    _ = ∑ j ∈ I, oldDelta m epsilon j := Finset.sum_coe_sort I _
    _ ≤ ∑' j, oldDelta m epsilon j :=
      hold.1.sum_le_tsum I (fun j _ => by delta oldDelta; positivity)
    _ ≤ 2*epsilon := hold.2

include hepsilon in
/-- Selected-witness coefficientDomain is open at each finite stage and
contains its projected literal brick. -/
theorem finiteSubset_coefficientDomain (hsmall : epsilon ≤ 1/8)
    (I : Finset ℕ) (a : Coefficients c m epsilon) :
    (fun j : I => a.val j.val) ∈
      ActualNativeVolumeFirstDerivative.coefficientDomain c
        (fun j : I => m j.val) (1/2) := by
  change (lipschitzBudget c (fun j : I => m j.val) (fun j : I => a.val j.val) : ℝ) < 1/2
  have h := finiteSubset_budget c m hepsilon I a
  linarith

/-- A genuine finite continuous projection on the FULL nonnormed F. -/
def finiteProjection (I : Finset ℕ) : F →L[ℝ] F :=
  ∑ j ∈ I, (coefficientCLM (modes j)).smulRight (txMode (modes j))

@[simp] theorem finiteProjection_apply (I : Finset ℕ) (u : F) :
    finiteProjection I u = ∑ j ∈ I, coefficient (modes j) u • txMode (modes j) := by
  simp (config := {congrConsts := false}) only [finiteProjection, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  rfl

/-- Actual projection identity, not a cardinality or arbitrary-prefix claim. -/
theorem finiteProjection_S (I : Finset ℕ) (a : Coefficients c modes epsilon) :
    finiteProjection I (S c modes hepsilon a) =
      S c modes hepsilon (restrictCoefficient c modes hepsilon I a) := by
  rw [finiteProjection_apply, S_restrict c modes hepsilon]
  simp_rw [coefficient_extract c hepsilon]

private theorem actualFrequencyFormula (m : Mode) :
    frequencySize m = ‖(WithLp.toLp 2 (fun i : Fin 3 => (m.frequency i : ℝ)) :
      EuclideanSpace ℝ (Fin 3))‖ := rfl

/-- Original Euclidean frequency cutoff. -/
def shellSet (r : ℕ) : Set ℕ := {j | frequencySize (modes j) ≤ (r : ℝ)}

/-- Finiteness comes from the actual integer-coordinate box and the accepted
modeCode injection; arbitrary Denumerable prefixes are never used. -/
theorem shellSet_finite (r : ℕ) : (shellSet r).Finite := by
  let box : Set (Fin 3 → ℤ) := Icc (fun _ => -(r : ℤ)) (fun _ => (r : ℤ))
  let codes : Set ((Fin 3 → ℤ) × Bool × Fin 4) := box ×ˢ (univ ×ˢ univ)
  have hc : codes.Finite := (Set.finite_Icc _ _).prod (Set.finite_univ.prod Set.finite_univ)
  have hi : Injective (fun j => modeCode (modes j)) := modeCode_injective.comp modes_injective
  have hp := hc.preimage hi.injOn
  apply hp.subset
  intro j hj
  refine ⟨?_,mem_univ _,mem_univ _⟩
  constructor
  · intro i
    have hcoord : |((modes j).frequency i : ℝ)| ≤ frequencySize (modes j) := by
      simpa (config := {congrConsts := false}) [actualFrequencyFormula,Real.norm_eq_abs] using
        (PiLp.norm_apply_le
          (WithLp.toLp 2 (fun i : Fin 3 => ((modes j).frequency i : ℝ)) :
            EuclideanSpace ℝ (Fin 3)) i)
    have h := (abs_le.mp (hcoord.trans hj)).1
    exact_mod_cast h
  · intro i
    have hcoord : |((modes j).frequency i : ℝ)| ≤ frequencySize (modes j) := by
      simpa (config := {congrConsts := false}) [actualFrequencyFormula,Real.norm_eq_abs] using
        (PiLp.norm_apply_le
          (WithLp.toLp 2 (fun i : Fin 3 => ((modes j).frequency i : ℝ)) :
            EuclideanSpace ℝ (Fin 3)) i)
    have h := (abs_le.mp (hcoord.trans hj)).2
    exact_mod_cast h

def shellIndices (r : ℕ) : Finset ℕ := (shellSet_finite r).toFinset

@[simp] theorem mem_shellIndices (j r : ℕ) :
    j ∈ shellIndices r ↔ frequencySize (modes j) ≤ (r : ℝ) := by
  simp (config := {congrConsts := false}) only [shellIndices,Set.Finite.mem_toFinset,shellSet,Set.mem_setOf_eq]

theorem shellIndices_mono {r s : ℕ} (hrs : r ≤ s) : shellIndices r ⊆ shellIndices s := by
  intro j hj
  exact (mem_shellIndices j s).mpr
    (((mem_shellIndices j r).mp hj).trans (by exact_mod_cast hrs))

theorem shellIndices_exhaust (j : ℕ) : ∃ r, j ∈ shellIndices r := by
  obtain ⟨r,hr⟩ := exists_nat_ge (frequencySize (modes j))
  exact ⟨r,(mem_shellIndices j r).mpr hr⟩

/-- Every finite direction is contained in a named ORIGINAL shell. -/
theorem shellIndices_cofinal (I : Finset ℕ) : ∃ r, I ⊆ shellIndices r := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,Finset.empty_subset _⟩
  | @insert j I hj hI =>
    obtain ⟨r,hr⟩ := hI
    obtain ⟨s,hs⟩ := shellIndices_exhaust j
    refine ⟨max r s,Finset.insert_subset ?_ ?_⟩
    · exact shellIndices_mono (le_max_right r s) hs
    · exact hr.trans (shellIndices_mono (le_max_left r s))

/-- The actual original spectral stage, uniformly in r. -/
def shellProjection (r : ℕ) : F →L[ℝ] F := finiteProjection (shellIndices r)

end SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages

end


/-! ROOT construction, UNCOMPILED / UNAUDITED. Consume P6559's finite-subset
adapter with the Brick namespace updated to ActualSmoothConstraintDomain.Brick.
The rate is indexed by the ORIGINAL Euclidean frequency radius, never the
arbitrary enumeration prefix. Every derivative order and polynomial decay
order is covered by the same argument. No original C3 completion is claimed. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology Classical BigOperators ContDiff
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

/-- One Gaussian law simultaneously supplies every polynomial shell rate.
This is independent of the desired bracket/anomaly comparison. -/
theorem weighted_gaussian_absorption (n q : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-(x^2)) * (3*x)^n * (1+x^2)^q ≤
      (3 : ℝ)^n * Real.exp 1 * ((n+q).factorial : ℝ) := by
  have hx' : x ≤ 1+x^2 := by nlinarith [sq_nonneg (x-1/2)]
  have hfac : 0 < ((n+q).factorial : ℝ) := by positivity
  have hp : (1+x^2)^(n+q) ≤ Real.exp (1+x^2) * ((n+q).factorial : ℝ) :=
    (div_le_iff₀ hfac).mp
      (Real.pow_div_factorial_le_exp (1+x^2) (by positivity) (n+q))
  have hexp : Real.exp (-(x^2)) * Real.exp (1+x^2) = Real.exp 1 := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (3 : ℝ)^n * (Real.exp (-(x^2)) * x^n * (1+x^2)^q) := by
      rw [mul_pow]
      ring
    _ ≤ (3 : ℝ)^n *
        (Real.exp (-(x^2)) * (1+x^2)^n * (1+x^2)^q) := by gcongr
    _ = (3 : ℝ)^n * (Real.exp (-(x^2)) * (1+x^2)^(n+q)) := by
      rw [pow_add]
      ring
    _ ≤ (3 : ℝ)^n *
        (Real.exp (-(x^2)) * (Real.exp (1+x^2) * ((n+q).factorial : ℝ))) := by
      gcongr
    _ = _ := by
      calc
        _ = (3 : ℝ)^n * (Real.exp (-(x^2)) * Real.exp (1+x^2)) *
          ((n+q).factorial : ℝ) := by ring
        _ = _ := by rw [hexp]

def shellConstant (n q : ℕ) : ℝ :=
  amplitudeBound * (3 : ℝ)^n * Real.exp 1 * ((n+q).factorial : ℝ)

theorem shellConstant_nonneg (n q : ℕ) : 0 ≤ shellConstant n q := by
  have ha := amplitudeBound_nonneg
  delta shellConstant
  positivity

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

include hepsilon in
/-- Compact derivative observation of one omitted actual coefficient. The
chosen Lipschitz denominator is retained in the carrier and only bounded away
here, exactly as in the accepted all-order majorant. -/
theorem omitted_jetTerm_bound (a : Coefficients c modes epsilon)
    (n q r j : ℕ) (hj : j ∉ shellIndices r) :
    ‖jetTerm c modes n j a‖ ≤
      (epsilon * shellConstant n q / (1+(r : ℝ)^2)^q) * (1/2 : ℝ)^j := by
  have ha := amplitudeBound_nonneg
  have hC := shellConstant_nonneg n q
  have hfreq0 : 0 ≤ frequencySize (modes j) := norm_nonneg _
  have hden : 0 < (1+(r : ℝ)^2)^q := by positivity
  have hfreq : (r : ℝ) < frequencySize (modes j) :=
    lt_of_not_ge (fun h => hj ((mem_shellIndices j r).mpr h))
  have hpoly : (1+(r : ℝ)^2)^q ≤ (1+(frequencySize (modes j))^2)^q := by
    gcongr
  have hg : Real.exp (-(frequencySize (modes j))^2) *
      (3*frequencySize (modes j))^n ≤
      ((3 : ℝ)^n * Real.exp 1 * ((n+q).factorial : ℝ)) /
        (1+(r : ℝ)^2)^q := by
    apply (le_div_iff₀ hden).mpr
    exact (mul_le_mul_of_nonneg_left hpoly (by positivity)).trans
      (weighted_gaussian_absorption n q _ (norm_nonneg _))
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖a.val j • iteratedFDeriv ℝ n (txModeFunction (modes j)) x.val‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ oldDelta modes epsilon j *
        (amplitudeBound * (3*frequencySize (modes j))^n) :=
      mul_le_mul ((a.property j).trans (delta_pointwise c modes hepsilon j).2.1)
        (actual_mode_derivative_bound (modes j) n x.val)
        (norm_nonneg _) (by delta oldDelta; positivity)
    _ = (epsilon * (1/2 : ℝ)^j * amplitudeBound) *
        (Real.exp (-(frequencySize (modes j))^2) *
          (3*frequencySize (modes j))^n) := by
      delta oldDelta
      ring
    _ ≤ (epsilon * (1/2 : ℝ)^j * amplitudeBound) *
        (((3 : ℝ)^n * Real.exp 1 * ((n+q).factorial : ℝ)) /
          (1+(r : ℝ)^2)^q) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by delta shellConstant; ring

/-- The original-radius tail, simultaneous in ALL brick points, every jet
order and every polynomial decay order. Inherited anomaly comparisons consume
this estimate with their own fixed derivative order; smooth density alone
would not provide it. -/
theorem original_shell_derivative_tail (a : Coefficients c modes epsilon)
    (n q r : ℕ) :
    ‖derivativeOnCube n (S c modes hepsilon a) -
      derivativeOnCube n (shellProjection r (S c modes hepsilon a))‖ ≤
        2*epsilon*shellConstant n q / (1+(r : ℝ)^2)^q := by
  change ‖derivativeOnCube n (S c modes hepsilon a) -
      derivativeOnCube n (finiteProjection (shellIndices r) (S c modes hepsilon a))‖ ≤ _
  rw [finiteProjection_S c hepsilon]
  rw [S_derivativeOnCube c modes hepsilon,S_derivativeOnCube c modes hepsilon]
  rw [← (jetTerm_summable c modes hepsilon n a).tsum_sub
    (jetTerm_summable c modes hepsilon n
      (restrictCoefficient c modes hepsilon (shellIndices r) a))]
  have hsum : HasSum
      (fun j : ℕ => (epsilon*shellConstant n q/(1+(r : ℝ)^2)^q) * (1/2 : ℝ)^j)
      (2*epsilon*shellConstant n q/(1+(r : ℝ)^2)^q) := by
    convert hasSum_geometric_two.mul_left
      (epsilon*shellConstant n q/(1+(r : ℝ)^2)^q) using 1 <;> ring
  apply tsum_of_norm_bounded (E := C(Cube,Tensor n))
    (f := fun j : ℕ => jetTerm c modes n j a -
      jetTerm c modes n j (restrictCoefficient c modes hepsilon (shellIndices r) a)) hsum
  intro j
  by_cases hj : j ∈ shellIndices r
  · have he : jetTerm c modes n j
        (restrictCoefficient c modes hepsilon (shellIndices r) a) =
        jetTerm c modes n j a := by
      change (if j ∈ shellIndices r then a.val j else 0) • _ = _
      rw [if_pos hj]
      rfl
    rw [he,sub_self]
    have hz : ‖(0 : C(Cube,Tensor n))‖ = 0 := norm_zero (E := C(Cube,Tensor n))
    rw [hz]
    have hC := shellConstant_nonneg n q
    positivity
  · have he : jetTerm c modes n j
        (restrictCoefficient c modes hepsilon (shellIndices r) a) = 0 := by
      change (if j ∈ shellIndices r then a.val j else 0) • _ = 0
      rw [if_neg hj]
      exact zero_smul ℝ (derivativeOnCube n (txMode (modes j)))
    rw [he,sub_zero]
    exact omitted_jetTerm_bound c hepsilon a n q r j hj

end SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages
end


noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothFiniteJetDomain.SmoothTangent ActualSmoothConstraintDomain.Brick

/-- No infinite weighted-domain topology is installed. Every finite stage
retains the actual selected-witness coefficientDomain. -/
def finiteCoefficientMap (I : Finset ℕ) : F →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi (fun j : I => coefficientCLM (modes j.val))

def regulatedNeighborhood {T0 ell : ℝ} (c : Cutoff T0 ell) (O : Set F)
    (I : Finset ℕ) : Set F :=
  O ∩ finiteProjection I ⁻¹' O ∩ finiteCoefficientMap I ⁻¹'
    ActualNativeVolumeFirstDerivative.coefficientDomain c (fun j : I => modes j.val) (1/2)

theorem regulatedNeighborhood_open {T0 ell : ℝ} (c : Cutoff T0 ell)
    {O : Set F} (hO : IsOpen O) (I : Finset ℕ) :
    IsOpen (regulatedNeighborhood c O I) := by
  exact (hO.inter (hO.preimage (finiteProjection I).continuous)).inter
    ((ActualNativeVolumeFirstDerivative.coefficientDomain_open c
      (fun j : I => modes j.val) (1/2)).preimage (finiteCoefficientMap I).continuous)

/-- Genuine germ-domain return. hbrick is used ONLY as the already proved
set inclusion (exists_common_epsilon); it is not a geometric admission premise. -/
theorem brick_mem_regulatedNeighborhood {T0 ell epsilon : ℝ} (c : Cutoff T0 ell)
    (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ 1/8) (O : Set F)
    (hbrick : ∀ a : Coefficients c modes epsilon, S c modes hepsilon a ∈ O)
    (I : Finset ℕ) (a : Coefficients c modes epsilon) :
    S c modes hepsilon a ∈ regulatedNeighborhood c O I := by
  refine ⟨⟨hbrick a,?_⟩,?_⟩
  · change finiteProjection I (S c modes hepsilon a) ∈ O
    rw [finiteProjection_S c hepsilon]
    exact hbrick (restrictCoefficient c modes hepsilon I a)
  · have hcoeff : finiteCoefficientMap I (S c modes hepsilon a) =
        (fun j : I => a.val j.val) := by
      funext j
      exact coefficient_extract c hepsilon a j.val
    change finiteCoefficientMap I (S c modes hepsilon a) ∈
      ActualNativeVolumeFirstDerivative.coefficientDomain c (fun j : I => modes j.val) (1/2)
    rw [hcoeff]
    exact finiteSubset_coefficientDomain c modes hepsilon hsmall I a

end SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SpectralStages

end


/-! P6565 mathematical reuse of P6559 ReferenceGeometry (uncompiled),
with namespace/presentation adapted to this consumer module. P6559 SOURCE ONLY. Proposed actual reference and open-spacelike proof
bodies. Fuse after imports ActualNativeNormalVariation and the actual smooth
carrier. ROOT alone compiles. No geometric admission assumption is a field. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.ReferenceGeometry
open NativeCutoffFourierPerturbation C2GlobalSphere
open ActualNativeNormalVariation

/-- The actual three source derivatives of the fixed affine reference. -/
def spatialTXLinear (ell : ℝ) : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source →ₗ[ℝ] TXCoordinates where
  toFun s := ![0,ell*s 0,ell*s 1,ell*s 2]
  map_add' s t := by ext i; fin_cases i <;> simp (config := {congrConsts := false}) <;> ring
  map_smul' a s := by ext i; fin_cases i <;> simp (config := {congrConsts := false}) <;> ring

def referenceDerivative (ell : ℝ) : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source →L[ℝ] StereoCoordinates :=
  txToNative.comp (spatialTXLinear ell).toContinuousLinearMap

@[simp] theorem referenceDerivative_apply (ell : ℝ) (s : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    referenceDerivative ell s =
      (angles (-ell*s 0) (ell*s 0),angles (ell*s 1) (ell*s 2)) := by
  change txToNative ![0,ell*s 0,ell*s 1,ell*s 2] = _
  rw [txToNative_apply]
  change (angles (0-ell*s 0) (0+ell*s 0),angles (ell*s 1) (ell*s 2)) = _
  simp (config := {congrConsts := false}) only [zero_sub,zero_add,neg_mul]

theorem reference_eq_affine (T0 ell : ℝ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    reference T0 ell x = reference T0 ell 0 + referenceDerivative ell x := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp (config := {congrConsts := false}) [reference,referenceTX,referenceDerivative_apply,txToNative_apply,angles] <;> ring

theorem reference_fderiv (T0 ell : ℝ) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    fderiv ℝ (reference T0 ell) x = referenceDerivative ell := by
  have heq : reference T0 ell =
      (fun y => reference T0 ell 0 + referenceDerivative ell y) :=
    funext (reference_eq_affine T0 ell)
  rw [heq]
  simpa (config := {congrConsts := false}) only [zero_add] using
    ((hasFDerivAt_const (reference T0 ell 0) x).add
      (referenceDerivative ell).hasFDerivAt).fderiv

/-- Literal coordinatePairing, retaining its original sphere coefficient. -/
theorem reference_energy (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (x s : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    metric M hM (reference T0 ell x) (referenceDerivative ell s)
      (referenceDerivative ell s) =
      2*coordinateC M hM (reference T0 ell x)*ell^2*(s 0)^2 +
      (coordinateRadius M hM (reference T0 ell x))^2 *
        (16/(‖(reference T0 ell x).2‖^2+4)^2) *
          ell^2*((s 1)^2+(s 2)^2) := by
  have hnorm : ‖angles (ell*s 1) (ell*s 2)‖^2 =
      (ell*s 1)^2+(ell*s 2)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp (config := {congrConsts := false}) [Fin.sum_univ_two,angles,Real.norm_eq_abs,sq_abs]
  rw [metric_apply,referenceDerivative_apply]
  delta coordinatePairing
  rw [real_inner_self_eq_norm_sq]
  change -coordinateC M hM (reference T0 ell x) *
      ((-ell*s 0)*(ell*s 0)+(ell*s 0)*(-ell*s 0)) +
      (coordinateRadius M hM (reference T0 ell x))^2 *
        (16/(‖(reference T0 ell x).2‖^2+4)^2) * ‖angles (ell*s 1) (ell*s 2)‖^2 = _
  rw [hnorm]
  ring

/-- Actual nondegenerate original parameters earn reference spacelikeness. -/
theorem reference_spacelike (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (hT : T0^2 < 1) (hell : 0 < ell) (x : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) :
    Spacelike M hM (reference T0 ell x,fderiv ℝ (reference T0 ell) x) := by
  have hz := reference_mem_domain T0 ell hT x
  refine ⟨hz,?_⟩
  intro s hs
  rw [reference_fderiv,reference_energy]
  have hC := coordinateC_positive M hM hz
  have hR := coordinateRadius_positive M hM hz
  have hS := stereo_round_coefficient_positive (reference T0 ell x).2
  have ha : 0 < 2*coordinateC M hM (reference T0 ell x)*ell^2 :=
    mul_pos (mul_pos (show (0 : ℝ) < 2 from zero_lt_two) hC) (sq_pos_of_pos hell)
  have hb : 0 < (coordinateRadius M hM (reference T0 ell x))^2 *
      (16/(‖(reference T0 ell x).2‖^2+4)^2)*ell^2 :=
    mul_pos (mul_pos (sq_pos_of_pos hR) hS) (sq_pos_of_pos hell)
  have hsquare : 0 < (s 0)^2+(s 1)^2+(s 2)^2 := by
    by_contra hh
    have hsum : (s 0)^2+(s 1)^2+(s 2)^2 = 0 := by
      nlinarith only [hh,sq_nonneg (s 0),sq_nonneg (s 1),sq_nonneg (s 2)]
    have h0 : s 0=0 := by nlinarith only [hsum,sq_nonneg (s 1),sq_nonneg (s 2)]
    have h1 : s 1=0 := by nlinarith only [hsum,sq_nonneg (s 0),sq_nonneg (s 2)]
    have h2 : s 2=0 := by nlinarith only [hsum,sq_nonneg (s 0),sq_nonneg (s 1)]
    apply hs
    ext i
    fin_cases i <;> assumption
  have ha0 : 0 ≤ 2*coordinateC M hM (reference T0 ell x)*ell^2*(s 0)^2 :=
    mul_nonneg ha.le (sq_nonneg _)
  have hb0 : 0 ≤ (coordinateRadius M hM (reference T0 ell x))^2 *
      (16/(‖(reference T0 ell x).2‖^2+4)^2)*ell^2*((s 1)^2+(s 2)^2) :=
    mul_nonneg hb.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases h0 : s 0=0
  · have h12 : 0 < (s 1)^2+(s 2)^2 := by simpa (config := {congrConsts := false}) [h0] using hsquare
    have hpos := mul_pos hb h12
    exact add_pos_of_nonneg_of_pos ha0 hpos
  · have hpos := mul_pos ha (sq_pos_of_ne_zero h0)
    exact add_pos_of_pos_of_nonneg hpos hb0

end SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.ReferenceGeometry

end


/-! P6565, original V2.C3.BRACKETS. Proposed consumer source, UNCOMPILED.
ROOT alone compiles. Append after Source024, ROOT CompactAdmission and the
locally adapted ReferenceGeometry fragment. No norm on F, no changed coefficient brick.
The only reference inputs below are the literal original M,T0,ell data and
P6559's proved-formula reference_spacelike (itself still to be compiled).
No supplied openness, uniform admission or closure field occurs here. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.Geometry
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.ActualNativeFields
open ActualSmoothConstraintAdmission.CompactAdmission
open NativeCutoffFourierPerturbation C2GlobalSphere
open ActualNativeNormalVariation

abbrev UnitSource := Metric.sphere (0 : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) 1
instance unitSourceCompact : CompactSpace UnitSource :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) 1)

def validJet : Set Jet := {j | j.1 ∈ coordinateDomain}

theorem validJet_open : IsOpen validJet :=
  coordinateDomain_open.preimage continuous_fst

/-- The moving, nonflat Gram energy on the ACTUAL max-norm source sphere.
Restricting the point to coordinateDomain is essential: no global continuity
of the totalized metric at its singular boundary is being asserted. -/
def unitEnergy (M : ℝ) (hM : 0 < M) (p : validJet × UnitSource) : ℝ :=
  metric M hM p.1.val.1 (p.1.val.2 p.2.val) (p.1.val.2 p.2.val)

theorem unitEnergy_continuous (M : ℝ) (hM : 0 < M) :
    Continuous (unitEnergy M hM) := by
  have hm : Continuous (fun j : validJet => metric M hM j.val.1) := by
    exact (metric_smooth M hM).continuousOn.comp_continuous
      (continuous_fst.comp continuous_subtype_val) (fun j => j.property)
  have ht : Continuous (fun p : validJet × UnitSource => p.1.val.2 p.2.val) :=
    ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  exact ((hm.comp continuous_fst).clm_apply ht).clm_apply ht

/-- Homogeneity returns positivity on the compact unit sphere to EVERY
nonzero source direction. This is not an Euclidean/sup norm replacement. -/
theorem spacelike_iff_unit (M : ℝ) (hM : 0 < M) (j : Jet) :
    Spacelike M hM j ↔ j.1 ∈ coordinateDomain ∧
      ∀ s : UnitSource, 0 < metric M hM j.1 (j.2 s.val) (j.2 s.val) := by
  constructor
  · rintro ⟨hj,hq⟩
    refine ⟨hj,fun s => hq s.val ?_⟩
    intro hz
    have hn : ‖s.val‖ = 1 := by simpa (config := {congrConsts := false}) only [Metric.mem_sphere,dist_zero_right] using s.property
    simp (config := {congrConsts := false}) only [hz,norm_zero] at hn
    norm_num at hn
  · rintro ⟨hj,hq⟩
    refine ⟨hj,?_⟩
    intro s hs
    have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs
    let t : UnitSource := ⟨‖s‖⁻¹ • s,by
      change dist (‖s‖⁻¹ • s) 0 = 1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']⟩
    have ht := hq t
    change 0 < metric M hM j.1 (j.2 (‖s‖⁻¹ • s)) (j.2 (‖s‖⁻¹ • s)) at ht
    simp (config := {congrConsts := false}) only [map_smul,RingHom.id_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at ht
    have hi : 0 < ‖s‖⁻¹ := inv_pos.mpr hn
    exact (mul_pos_iff_of_pos_left hi).mp ((mul_pos_iff_of_pos_left hi).mp ht)

/-- Actual spacelikeness is OPEN, proved from the actual metric and compact
unit directions rather than asserted as a geometric package field. -/
theorem spacelike_open (M : ℝ) (hM : 0 < M) : IsOpen {j | Spacelike M hM j} := by
  let O : Set validJet := {j | ∀ s : UnitSource, 0 < unitEnergy M hM (j,s)}
  have hO : IsOpen O :=
    compact_forall_open (unitEnergy M hM) (unitEnergy_continuous M hM)
      (Ioi 0) isOpen_Ioi
  have he : {j | Spacelike M hM j} = (Subtype.val : validJet → Jet) '' O := by
    ext j
    constructor
    · intro hj
      have h := (spacelike_iff_unit M hM j).mp hj
      exact ⟨⟨j,h.1⟩,h.2,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact (spacelike_iff_unit M hM k.val).mpr ⟨k.property,hk⟩
  rw [he]
  exact validJet_open.isOpenMap_subtype_val O hO

/-- Full-F/cube joint continuity uses the ALREADY constructed CLM of actual
finite derivatives; no joint-F fderiv theorem for an invented norm on F. -/
theorem actualJet_joint_continuous (T0 ell : ℝ) :
    Continuous (fun p : F × Cube => actualJet T0 ell p.1 p.2.val) := by
  let r : C(Cube,SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source) := ⟨Subtype.val,continuous_subtype_val⟩
  have hp : Continuous (fun p : F × Cube => jetAlong r 1 p.1 p.2) :=
    continuous_eval.comp
      (((jetAlong r 1).continuous.comp continuous_fst).prodMk continuous_snd)
  have hd := (jetDensity_smooth T0 ell).continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk hp)
  simpa (config := {congrConsts := false}) only
    [Function.comp_def,jetAlong_apply,ContinuousMap.coe_mk,r,jetDensity_actual] using hd

def spacelikeAdmissible (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) : Set F :=
  {u | ∀ x : Cube, Spacelike M hM (actualJet T0 ell u x.val)}

theorem spacelikeAdmissible_open (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) :
    IsOpen (spacelikeAdmissible M hM T0 ell) :=
  compact_forall_open _ (actualJet_joint_continuous T0 ell)
    {j | Spacelike M hM j} (spacelike_open M hM)

theorem zero_mem_spacelikeAdmissible (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (hT : T0^2 < 1) (hell : 0 < ell) :
    (0 : F) ∈ spacelikeAdmissible M hM T0 ell := by
  intro x
  have he : embedding T0 ell (0 : F) = reference T0 ell := by
    funext y
    change reference T0 ell y + txToNative (0 : TXCoordinates) = reference T0 ell y
    rw [map_zero,add_zero]
  change Spacelike M hM (embedding T0 ell (0 : F) x.val,
    fderiv ℝ (embedding T0 ell (0 : F)) x.val)
  rw [he]
  exact ActualSmoothConstraintAdmission.ReferenceGeometry.reference_spacelike M hM T0 ell hT hell x.val

theorem openCube_subset_closedCube : ActualSmoothConstraintDomain.ZeroCollar.openCube ⊆
    closedCube := by
  intro x hx
  have hn : ‖x‖ < Real.pi := by
    simpa (config := {congrConsts := false}) only [ActualSmoothConstraintDomain.ZeroCollar.openCube,Metric.mem_ball,
      dist_zero_right] using hx
  constructor <;> intro i
  · have hi : |x i| < Real.pi :=
      by simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using
        (norm_le_pi_norm x i).trans_lt hn
    exact (abs_lt.mp hi).1.le
  · have hi : |x i| < Real.pi :=
      by simpa (config := {congrConsts := false}) only [Real.norm_eq_abs] using
        (norm_le_pi_norm x i).trans_lt hn
    exact (abs_lt.mp hi).2.le

/-- The one closed-cube admission pays the EXACT normalGenerator input for
EVERY original compactly supported smooth lapse, without choosing its support. -/
theorem normalGenerator_admission (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (u : F) (hu : u ∈ spacelikeAdmissible M hM T0 ell)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :
    ∀ x ∈ tsupport N, Spacelike M hM (actualJet T0 ell u x) := by
  intro x hx
  exact hu ⟨x,openCube_subset_closedCube (hNs hx)⟩

end SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.Geometry
end


/-! P6565, original V2.C3.BRACKETS, UNCOMPILED proposed source.
Append after Source024, ROOT CompactAdmission, CommonGeometry and import the
accepted ActualOriginalSourceFrames. ROOT owns compilation. This file keeps
the actual four-dimensional native measure, both literal original event
regions, fixed rough indicators, complete Dchi and the second-coordinate /2.
The native/source identity is proved below; it is never a record field. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical BigOperators
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SourceChart
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintAdmission.CompactAdmission
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling
open NativeChartJacobianLift ActualNativeFirstJetDerivatives
open ActualNativeVolumeFirstDerivative C2D3CompletedFieldReturn

/-- Real-valued companion to the accepted ENNReal coordinateReadout. The
off-domain zero branch only defines a total integrand; coordinateSet is
already a subset of the original UV<1 coordinate domain. -/
def realCoordinateReadout (pole : Sphere) (f : FullTarget → ℝ)
    (v : StereoCoordinates) : ℝ :=
  if hv : v ∈ coordinateDomain then f (nativeStereo pole ⟨v,hv⟩) else 0

theorem mem_coordinateSet_iff (pole : Sphere) (R : Set FullTarget)
    (v : CoordinateTarget) : v.val ∈ coordinateSet pole R ↔ nativeStereo pole v ∈ R := by
  constructor
  · rintro ⟨w,hw,he⟩
    have hwv : w = v := Subtype.ext he
    simpa (config := {congrConsts := false}) only [hwv] using hw
  · intro hv
    exact ⟨v,hv,rfl⟩

theorem coordinate_indicator_eq (pole : Sphere) (R : Set FullTarget)
    (f : FullTarget → ℝ) :
    (fun v : CoordinateTarget => R.indicator f (nativeStereo pole v)) =
      (fun v : CoordinateTarget => (coordinateSet pole R).indicator
        (realCoordinateReadout pole f) v.val) := by
  funext v
  by_cases hv : nativeStereo pole v ∈ R
  · rw [Set.indicator_of_mem hv,
      Set.indicator_of_mem ((mem_coordinateSet_iff pole R v).mpr hv)]
    simp (config := {congrConsts := false}) only [realCoordinateReadout,dif_pos v.property]
  · rw [Set.indicator_of_notMem hv,
      Set.indicator_of_notMem (fun h => hv ((mem_coordinateSet_iff pole R v).mp h))]

/-- Exact real native/coordinate integral return, derived from the accepted
measure-preserving actual stereographic map, retaining the pole-null law in
that map's proof. No surface-volume identification or boundary smoothness. -/
theorem native_set_integral_coordinates (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R) (f : FullTarget → ℝ) :
    (∫ x in R, f x ∂nativeMeasure M hM) =
      ∫ v in coordinateSet pole R, realCoordinateReadout pole f v
        ∂stereoCoordinateMeasure M hM := by
  have hA := coordinateSet_measurable pole hR
  rw [← integral_indicator hR,
    ← (nativeStereo_measurePreserving M hM pole).integral_comp
      (nativeStereo_measurableEmbedding pole),coordinate_indicator_eq]
  delta coordinateNativeMeasure
  rw [integral_subtype_comap coordinateDomain_open.measurableSet,
    integral_indicator hA,Measure.restrict_restrict hA,
    inter_eq_left.mpr (coordinateSet_subset pole R)]

/-- The corresponding L1 bridge is proved through the SAME exact measure
maps. It permits use of the actual finite native integrability theorem. -/
theorem native_set_integrable_coordinates (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R) (f : FullTarget → ℝ) :
    IntegrableOn f R (nativeMeasure M hM) ↔
      IntegrableOn (realCoordinateReadout pole f) (coordinateSet pole R)
        (stereoCoordinateMeasure M hM) := by
  have hA := coordinateSet_measurable pole hR
  have hn := (nativeStereo_measurePreserving M hM pole).integrable_comp_emb
    (nativeStereo_measurableEmbedding pole) (g := R.indicator f)
  change Integrable (fun v : CoordinateTarget => R.indicator f (nativeStereo pole v))
    (coordinateNativeMeasure M hM) ↔ _ at hn
  rw [coordinate_indicator_eq] at hn
  have hs : Integrable (fun v : CoordinateTarget => (coordinateSet pole R).indicator
        (realCoordinateReadout pole f) v.val) (coordinateNativeMeasure M hM) ↔
      Integrable ((coordinateSet pole R).indicator (realCoordinateReadout pole f))
        (stereoCoordinateMeasure M hM) := by
    change Integrable (((coordinateSet pole R).indicator
      (realCoordinateReadout pole f)) ∘ Subtype.val)
      (Measure.comap Subtype.val (stereoCoordinateMeasure M hM)) ↔ _
    rw [← (MeasurableEmbedding.subtype_coe coordinateDomain_open.measurableSet).integrable_map_iff,
      map_comap_subtype_coe coordinateDomain_open.measurableSet,coordinateMeasure_restrict]
  rw [integrable_indicator_iff hR] at hn
  rw [integrable_indicator_iff hA] at hs
  exact hn.symm.trans hs

theorem coordinateSet_measure (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R) :
    stereoCoordinateMeasure M hM (coordinateSet pole R) = nativeMeasure M hM R := by
  have h := native_set_lintegral_coordinates M hM pole hR (fun _ => 1)
  have he : (∫⁻ v in coordinateSet pole R,
      coordinateReadout pole (fun _ => 1) v ∂stereoCoordinateMeasure M hM) =
      stereoCoordinateMeasure M hM (coordinateSet pole R) := by
    calc
      _ = ∫⁻ v in coordinateSet pole R, 1 ∂stereoCoordinateMeasure M hM :=
        setLIntegral_congr_fun (coordinateSet_measurable pole hR) (fun v hv => by
          simp (config := {congrConsts := false}) only [coordinateReadout,dif_pos (coordinateSet_subset pole R hv)])
      _ = _ := by simp (config := {congrConsts := false})
  simpa (config := {congrConsts := false}) [he] using h.symm

variable {T0 ell : ℝ} (c : Cutoff T0 ell)

/-- Literal original region indicator pulled to the actual compact native
cutoff support. No moving indicator is differentiated. -/
def regionWeight (pole : Sphere) (R : Set FullTarget) : NativeCompactSupport c → ℝ :=
  fun v => (coordinateSet pole R).indicator (fun _ => (1 : ℝ)) v.val

theorem regionWeight_integrable (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R)
    (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal)) :
    Integrable (regionWeight c pole R) (nativeCompactMeasure c M hM) := by
  have hfin : stereoCoordinateMeasure M hM (coordinateSet pole R) ≠ (⊤ : ENNReal) := by
    rw [coordinateSet_measure M hM pole R hR]
    exact hRfin
  have hi : Integrable ((coordinateSet pole R).indicator (fun _ => (1 : ℝ)))
      (stereoCoordinateMeasure M hM) :=
    (integrableOn_const hfin (enorm_ne_top (x := (1 : ℝ)))).integrable_indicator (coordinateSet_measurable pole hR)
  change Integrable (((coordinateSet pole R).indicator (fun _ => (1 : ℝ))) ∘ Subtype.val)
    (Measure.comap Subtype.val (stereoCoordinateMeasure M hM))
  apply (MeasurableEmbedding.subtype_coe c.compact.measurableSet).integrable_map_iff.mp
  rw [map_comap_subtype_coe c.compact.measurableSet]
  exact hi.restrict

def regionAtom (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R) (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal)) : Atom :=
  nativeAtom c M hM (regionWeight c pole R)
    (regionWeight_integrable c M hM pole R hR hRfin)

def regionVolume (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R) (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal))
    (u : F) : ℝ :=
  (nativeMeasure M hM).real R -
    (∫ v, regionWeight c pole R v ∂nativeCompactMeasure c M hM) +
      (regionAtom c M hM pole R hR hRfin).eval u

theorem regionAtom_admit (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R) (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal))
    (u : F) (hu : u ∈ nativeAdmissible c) :
    (regionAtom c M hM pole R hR hRfin).Admit u := by
  intro v
  exact hu v

theorem regionVolume_continuousAt (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R) (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal))
    (u : F) (hu : u ∈ nativeAdmissible c) :
    ContinuousAt (regionVolume c M hM pole R hR hRfin) u :=
  continuousAt_const.add ((regionAtom c M hM pole R hR hRfin).continuousAt_eval u
    (regionAtom_admit c M hM pole R hR hRfin u hu))

theorem actualJacobianDensity_zero (M : ℝ) (hM : 0 < M)
    (v : StereoCoordinates) (hv : v ∈ coordinateDomain) :
    actualJacobianDensity M hM (v,(0 : NativeVariation)) = 1 := by
  change rho M hM (v+0) * |(ContinuousLinearMap.id ℝ StereoCoordinates + 0).det| /
    rho M hM v = 1
  simp (config := {congrConsts := false}) only [add_zero]
  change rho M hM v * |LinearMap.det (LinearMap.id : StereoCoordinates →ₗ[ℝ] StereoCoordinates)| /
    rho M hM v = 1
  rw [LinearMap.det_id,abs_one,mul_one]
  exact div_self (ne_of_gt (rho_positive M hM hv))

theorem regionVolume_zero (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (R : Set FullTarget) (hR : MeasurableSet R) (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal)) :
    regionVolume c M hM pole R hR hRfin (0 : F) = (nativeMeasure M hM).real R := by
  have he : (regionAtom c M hM pole R hR hRfin).eval (0 : F) =
      ∫ v, regionWeight c pole R v ∂nativeCompactMeasure c M hM := by
    rw [show (regionAtom c M hM pole R hR hRfin).eval (0 : F) =
      (nativeAtom c M hM (regionWeight c pole R)
        (regionWeight_integrable c M hM pole R hR hRfin)).eval (0 : F) from rfl,
      nativeAtom_eval]
    delta actualNativeJacobianPrimitive Primitive.primitive Primitive.graph
    simp (config := {congrConsts := false}) only [map_zero,zero_add,ContinuousMap.zero_apply]
    apply integral_congr_ae
    exact ae_of_all _ (fun v => by
      change regionWeight c pole R v • actualJacobianDensity M hM (v.val,0) =
        regionWeight c pole R v
      rw [actualJacobianDensity_zero M hM v.val (c.support_domain v.property)]
      simp (config := {congrConsts := false}) only [smul_eq_mul,mul_one])
  delta regionVolume
  rw [he]
  ring

/-- Independent correction law. This is where fixed rough region indicators
and compact cutoff support are reconciled with the whole original volume. -/
theorem compact_correction {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (A K : Set E) (hA : MeasurableSet A) (hK : MeasurableSet K)
    (hfin : μ A ≠ (⊤ : ENNReal)) (g : E → ℝ) (hg : IntegrableOn g A μ)
    (hoff : ∀ x ∈ A \ K, g x = 1) :
    μ.real A - (∫ x in K, A.indicator (fun _ => (1 : ℝ)) x ∂μ) +
      (∫ x in K, A.indicator g x ∂μ) = ∫ x in A, g x ∂μ := by
  have hgSplit := integral_inter_add_diff hK hg
  have h1Split := integral_inter_add_diff hK
    (integrableOn_const hfin (enorm_ne_top (x := (1 : ℝ))) : IntegrableOn (fun _ : E => (1 : ℝ)) A μ)
  have hdiff : (∫ x in A \ K, g x ∂μ) = ∫ x in A \ K, (1 : ℝ) ∂μ :=
    setIntegral_congr_fun (hA.diff hK) hoff
  have hind (f : E → ℝ) :
      (∫ x in K, A.indicator f x ∂μ) = ∫ x in A ∩ K, f x ∂μ := by
    rw [integral_indicator hA,Measure.restrict_restrict hA]
  rw [hind (fun _ => (1 : ℝ)),hind g]
  rw [hdiff] at hgSplit
  simp (config := {congrConsts := false}) only [setIntegral_const,smul_eq_mul,mul_one] at h1Split hgSplit ⊢
  linarith

/-- ACTUAL finite native return. This is not a mass matching premise:
finiteDirection_native/finite_nativeJacobianJetProfile identify the exact
displacement and complete derivative; scalar_integral_actual_volume provides
the original native image law; compact_correction pays the reference term. -/
theorem regionVolume_finite {J : Type*} [Fintype J]
    (M : ℝ) (hM : 0 < M) (pole : Sphere) (m : J → Mode)
    (R : Set FullTarget) (hR : MeasurableSet R) (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal))
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2)) :
    regionVolume c M hM pole R hR hRfin (finiteDirection m a) =
      transportedVolume M hM pole c m (1/2) (by norm_num) R a := by
  let A := coordinateSet pole R
  let μ := stereoCoordinateMeasure M hM
  let g := fourierNativeJacobian M hM c m a
  have hA : MeasurableSet A := coordinateSet_measurable pole hR
  have hfin : μ A ≠ (⊤ : ENNReal) := by rw [coordinateSet_measure M hM pole R hR]; exact hRfin
  have hread : EqOn (realCoordinateReadout pole (scalarJac M hM pole c m a)) g A := by
    intro v hv
    have hvD := coordinateSet_subset pole R hv
    simp (config := {congrConsts := false}) only [realCoordinateReadout,dif_pos hvD,scalarJac,
      if_neg (nativeStereo_ne_pole pole ⟨v,hvD⟩),nativeChart_nativeStereo,g]
  obtain ⟨hni,hnvol⟩ := scalar_integral_actual_volume M hM pole c m (1/2)
    (by norm_num) a ha R hR hRfin
  have hg : IntegrableOn g A μ :=
    ((native_set_integrable_coordinates M hM pole R hR _).mp hni).congr_fun hread hA
  have hgv : (∫ v in A, g v ∂μ) =
      transportedVolume M hM pole c m (1/2) (by norm_num) R a := by
    rw [← setIntegral_congr_fun hA hread,
      ← native_set_integral_coordinates M hM pole R hR,hnvol]
    simp (config := {congrConsts := false}) only [transportedVolume,dif_pos ha]
  have hprofile (v : NativeCompactSupport c) :
      actualJacobianDensity M hM (nativeBaseProfile c v,
        nativeJacobianJetProfile c (finiteDirection m a) v) = g v.val := by
    rw [finite_nativeJacobianJetProfile]
    rfl
  have heval : (regionAtom c M hM pole R hR hRfin).eval (finiteDirection m a) =
      ∫ v in tsupport c.chi, A.indicator g v ∂μ := by
    rw [show (regionAtom c M hM pole R hR hRfin).eval (finiteDirection m a) =
      (nativeAtom c M hM (regionWeight c pole R)
        (regionWeight_integrable c M hM pole R hR hRfin)).eval (finiteDirection m a) from rfl,
      nativeAtom_eval]
    delta actualNativeJacobianPrimitive Primitive.primitive Primitive.graph
    simp (config := {congrConsts := false}) only [zero_add]
    have hi : (fun v : NativeCompactSupport c => regionWeight c pole R v •
        actualJacobianDensity M hM (nativeBaseProfile c v,
          nativeJacobianJetProfile c (finiteDirection m a) v)) =
        (fun v : NativeCompactSupport c => A.indicator g v.val) := by
      funext v
      rw [hprofile,smul_eq_mul]
      change A.indicator (fun _ => (1 : ℝ)) v.val * g v.val = A.indicator g v.val
      by_cases hv : v.val ∈ A
      · rw [Set.indicator_of_mem hv,Set.indicator_of_mem hv,one_mul]
      · rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem hv,zero_mul]
    rw [hi]
    exact integral_subtype_comap c.compact.measurableSet (A.indicator g)
  have hw : (∫ v, regionWeight c pole R v ∂nativeCompactMeasure c M hM) =
      ∫ v in tsupport c.chi, A.indicator (fun _ => (1 : ℝ)) v ∂μ :=
    integral_subtype_comap c.compact.measurableSet _
  have hoff : ∀ v ∈ A \ tsupport c.chi, g v = 1 := by
    intro v hv
    exact congrFun (fourierNativeJacobian_one_off_support M hM c m v
      (coordinateSet_subset pole R hv.1) hv.2) a
  have hμ : μ.real A = (nativeMeasure M hM).real R := by
    simp (config := {congrConsts := false}) only [measureReal_def,μ,A,coordinateSet_measure M hM pole R hR]
  delta regionVolume
  rw [hw,heval,← hμ,
    compact_correction μ A (tsupport c.chi) hA c.compact.measurableSet hfin g hg hoff,hgv]

def sourceMass (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (u : F) :
    D3CountingMatter.Parameter :=
  (regionVolume c M hM pole (C2D3MovingNativeRegions.eventRegion M hM z hz 0)
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 0).measurableSet
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 0).measure_lt_top.ne u,
   regionVolume c M hM pole (C2D3MovingNativeRegions.eventRegion M hM z hz 1)
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measurableSet
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measure_lt_top.ne u / 2)

theorem sourceMass_zero (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    sourceMass c M hM pole z hz (0 : F) = z := by
  delta sourceMass
  rw [regionVolume_zero,regionVolume_zero]
  apply Prod.ext
  · exact actualRegion_real_mass M hM z hz 0
  · change (nativeMeasure M hM).real
      (C2D3MovingNativeRegions.eventRegion M hM z hz 1) / 2 = z.2
    rw [show (nativeMeasure M hM).real
      (C2D3MovingNativeRegions.eventRegion M hM z hz 1) = 2*z.2 from
        actualRegion_real_mass M hM z hz 1]
    ring

theorem sourceMass_finite {J : Type*} [Fintype J]
    (M : ℝ) (hM : 0 < M) (pole : Sphere) (m : J → Mode)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (a : J → ℝ) (ha : a ∈ coefficientDomain c m (1/2)) :
    sourceMass c M hM pole z hz (finiteDirection m a) =
      ActualOriginalSourceFrames.ActualNativeSourceFrameReturn.mass M hM pole c m z hz a := by
  delta sourceMass ActualOriginalSourceFrames.ActualNativeSourceFrameReturn.mass
  rw [regionVolume_finite c M hM pole m _ _ _ a ha,
    regionVolume_finite c M hM pole m _ _ _ a ha]

theorem sourceMass_continuousAt (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (u : F) (hu : u ∈ nativeAdmissible c) :
    ContinuousAt (sourceMass c M hM pole z hz) u :=
  (regionVolume_continuousAt c M hM pole _ _ _ u hu).prodMk
    ((regionVolume_continuousAt c M hM pole _ _ _ u hu).div_const 2)

theorem originalChart_open : IsOpen {z : D3CountingMatter.Parameter | D3CountingMatter.chart z} := by
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)))

def sourceAdmissible (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) : Set F :=
  {u | u ∈ nativeAdmissible c ∧ D3CountingMatter.chart (sourceMass c M hM pole z hz u)}

theorem sourceAdmissible_open (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    IsOpen (sourceAdmissible c M hM pole z hz) := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have hn := (nativeAdmissible_open c).mem_nhds hu.1
  have hc := (sourceMass_continuousAt c M hM pole z hz u hu.1)
    (originalChart_open.mem_nhds hu.2)
  filter_upwards [hn,hc] with v hvn hvc
  exact ⟨hvn,hvc⟩

theorem zero_mem_sourceAdmissible (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    (0 : F) ∈ sourceAdmissible c M hM pole z hz := by
  refine ⟨zero_mem_nativeAdmissible c,?_⟩
  rw [sourceMass_zero]
  exact hz

end SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.SourceChart
end


/-! P6565 original V2.C3.BRACKETS, proposed final consumer. UNCOMPILED.
Append after NativeSourceReturn. CompactAdmission is ROOT's distinct compact
scaling law, not duplicated here. This output CHOOSES one original epsilon,
then supplies actual normalGenerator and nativeMassExpression consumers with
no admission/uniformity/closure fields among their application parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff Classical
namespace SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.Common
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.ActualNativeFields
open ActualSmoothConstraintDomain.Expressions
open ActualSmoothConstraintAdmission.CompactAdmission
open ActualSmoothConstraintAdmission.Geometry
open ActualSmoothConstraintAdmission.SourceChart
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open C2GlobalSphere C2GlobalSphereVolume C2GlobalNativeSampling

variable {T0 ell : ℝ} (c : Cutoff T0 ell)
    (M : ℝ) (hM : 0 < M) (pole : Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)

/-- ONE structural common neighborhood, in the unchanged full-F topology.
It includes the actual nonsingular native locus through sourceAdmissible. -/
def commonO0 : Set F :=
  spacelikeAdmissible M hM T0 ell ∩ sourceAdmissible c M hM pole z hz

theorem commonO0_open : IsOpen (commonO0 c M hM pole z hz) :=
  (spacelikeAdmissible_open M hM T0 ell).inter
    (sourceAdmissible_open c M hM pole z hz)

theorem zero_mem_commonO0 (hT : T0^2 < 1) (hell : 0 < ell) :
    (0 : F) ∈ commonO0 c M hM pole z hz :=
  ⟨zero_mem_spacelikeAdmissible M hM T0 ell hT hell,
    zero_mem_sourceAdmissible c M hM pole z hz⟩

/-- The quantifiers are epsilon BEFORE every coefficient, all cube points,
every source label, smearing and finite restriction. Coefficients/radii stay
the LITERAL original Gaussian brick; the unit brick occurs only inside
ROOT's independent compact scaling proof. -/
theorem exists_common_brick (hT : T0^2 < 1) (hell : 0 < ell) :
    ∃ epsilon : ℝ, ∃ hepsilon : 0 < epsilon, epsilon ≤ 1/8 ∧
      ∀ a : Coefficients c modes epsilon,
        S c modes hepsilon a ∈ commonO0 c M hM pole z hz :=
  exists_brick_in_open c modes (commonO0 c M hM pole z hz)
    (commonO0_open c M hM pole z hz) (zero_mem_commonO0 c M hM pole z hz hT hell)

def epsilon (hT : T0^2 < 1) (hell : 0 < ell) : ℝ :=
  Classical.choose (exists_common_brick c M hM pole z hz hT hell)

theorem epsilon_pos (hT : T0^2 < 1) (hell : 0 < ell) :
    0 < epsilon c M hM pole z hz hT hell :=
  Classical.choose (Classical.choose_spec (exists_common_brick c M hM pole z hz hT hell))

theorem epsilon_small (hT : T0^2 < 1) (hell : 0 < ell) :
    epsilon c M hM pole z hz hT hell ≤ 1/8 :=
  (Classical.choose_spec
    (Classical.choose_spec (exists_common_brick c M hM pole z hz hT hell))).1

theorem chosenBrick_mem (hT : T0^2 < 1) (hell : 0 < ell)
    (a : Coefficients c modes (epsilon c M hM pole z hz hT hell)) :
    S c modes (epsilon_pos c M hM pole z hz hT hell) a ∈ commonO0 c M hM pole z hz :=
  (Classical.choose_spec
    (Classical.choose_spec (exists_common_brick c M hM pole z hz hT hell))).2 a

theorem chosenBrick_native (hT : T0^2 < 1) (hell : 0 < ell)
    (a : Coefficients c modes (epsilon c M hM pole z hz hT hell))
    (v : NativeCompactSupport c) :
    Primitive.graph (nativeBaseProfile c)
      (0+nativeJacobianJetProfile c (S c modes (epsilon_pos c M hM pole z hz hT hell) a)) v
      ∈ actualJacobianLocus := by
  delta Primitive.graph
  simpa (config := {congrConsts := false}) only [zero_add] using
    (chosenBrick_mem c M hM pole z hz hT hell a).2.1 v

theorem chosenBrick_source_chart (hT : T0^2 < 1) (hell : 0 < ell)
    (a : Coefficients c modes (epsilon c M hM pole z hz hT hell)) :
    D3CountingMatter.chart (sourceMass c M hM pole z hz
      (S c modes (epsilon_pos c M hM pole z hz hT hell) a)) :=
  (chosenBrick_mem c M hM pole z hz hT hell a).2.2

/-- Concrete original normal generator: its formerly unpaid geometric
argument is now derived, for ALL original smooth lapse smearings. -/
def commonNormalGenerator (hT : T0^2 < 1) (hell : 0 < ell)
    (N : SixBirdsQGGR.Continuum.ActualSmoothFiniteJetDomain.SmoothTangent.Source → ℝ) (hN : ContDiff ℝ ∞ N)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube) :
    ActualSmoothConstraintDomain.NullQuotient.Generator c
      (epsilon_pos c M hM pole z hz hT hell) :=
  ActualSmoothConstraintDomain.NullQuotient.normalGenerator c
    (epsilon_pos c M hM pole z hz hT hell) M hM N hN hNs
      (fun a => normalGenerator_admission M hM T0 ell _
        (chosenBrick_mem c M hM pole z hz hT hell a).1 N hNs)

/-- Concrete original FOUR-dimensional region-mass expression. Its ONLY
remaining data are original physical parameters and an original fixed finite
native region. The native primitive admission is a theorem above. -/
def commonRegionVolumeExpression (hT : T0^2 < 1) (hell : 0 < ell)
    (R : Set FullTarget) (hR : MeasurableSet R) (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal)) :
    Eligible c (epsilon_pos c M hM pole z hz hT hell) :=
  nativeMassExpression c (epsilon_pos c M hM pole z hz hT hell) M hM
    ((nativeMeasure M hM).real R) (regionWeight c pole R)
    (regionWeight_integrable c M hM pole R hR hRfin)
    (chosenBrick_native c M hM pole z hz hT hell)

theorem commonRegionVolumeExpression_return (hT : T0^2 < 1) (hell : 0 < ell)
    (R : Set FullTarget) (hR : MeasurableSet R) (hRfin : nativeMeasure M hM R ≠ (⊤ : ENNReal))
    (u : F) :
    Eligible.eval c (epsilon_pos c M hM pole z hz hT hell)
      (commonRegionVolumeExpression c M hM pole z hz hT hell R hR hRfin) u =
      regionVolume c M hM pole R hR hRfin u := by
  rfl

/-- The pair uses the two exact inherited regions; the second component is
scaled by the original 1/2 inside the actual eligible expression algebra. -/
def commonSourceExpressions (hT : T0^2 < 1) (hell : 0 < ell) :
    Fin 2 → Eligible c (epsilon_pos c M hM pole z hz hT hell) :=
  ![commonRegionVolumeExpression c M hM pole z hz hT hell
      (C2D3MovingNativeRegions.eventRegion M hM z hz 0)
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 0).measurableSet
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 0).measure_lt_top.ne,
    Eligible.mul c (epsilon_pos c M hM pole z hz hT hell)
      (commonRegionVolumeExpression c M hM pole z hz hT hell
        (C2D3MovingNativeRegions.eventRegion M hM z hz 1)
        (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measurableSet
        (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measure_lt_top.ne)
      (Eligible.const c (epsilon_pos c M hM pole z hz hT hell) (1/2))]

theorem commonSourceExpressions_return (hT : T0^2 < 1) (hell : 0 < ell) (u : F) :
    (Eligible.eval c (epsilon_pos c M hM pole z hz hT hell)
        (commonSourceExpressions c M hM pole z hz hT hell 0) u,
      Eligible.eval c (epsilon_pos c M hM pole z hz hT hell)
        (commonSourceExpressions c M hM pole z hz hT hell 1) u) =
      sourceMass c M hM pole z hz u := by
  apply Prod.ext
  · rfl
  · let R := C2D3MovingNativeRegions.eventRegion M hM z hz 1
    have hR : MeasurableSet R :=
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measurableSet
    have hfin : nativeMeasure M hM R ≠ (⊤ : ENNReal) :=
      (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1).measure_lt_top.ne
    change regionVolume c M hM pole R hR hfin u * (1/2) =
      regionVolume c M hM pole R hR hfin u / 2
    ring

end SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission.Common
end

