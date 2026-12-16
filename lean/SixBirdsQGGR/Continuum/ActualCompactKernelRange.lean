import Lean.Util.CollectAxioms
import SixBirdsQGGR.Literature.ActualSourcePairKernel
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic

/-! P6638 source proposal. ROOT owns compilation and acceptance.
The accepted physical pair-kernel isometry is reused unchanged. The only
scientific endpoint is its range membership for EVERY continuous kernel
masked by the actual compact cut. No arbitrary measurable onto theorem,
massless/Fock identification, Wick operator or original C4 closure is claimed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set Filter
open scoped TensorProduct InnerProductSpace ENNReal

namespace SixBirdsQGGR.Continuum.P6638

open SixBirdsQGGR.Literature
open ActualPhysicalSourceKernel ActualPhysicalModeCompression
open ActualSourcePairKernel DimensionIndependentPhysicalSectors

-- Same inherited pointwise structures, cached privately as in accepted P6633.
-- No different function algebra, physical hypothesis or proof credit.
private abbrev functionAddMonoid (X : Type*) [TopologicalSpace X] :
    AddMonoid C(X, ℂ) := inferInstance
attribute [local instance] functionAddMonoid
private abbrev functionStarAddMonoid (X : Type*) [TopologicalSpace X] :
    StarAddMonoid C(X, ℂ) := inferInstance
attribute [local instance] functionStarAddMonoid

local instance physicalMomentumSFinite : SFinite momentumMeasure := by
  delta momentumMeasure
  infer_instance
local instance physicalPairNormedSpace : NormedSpace ℂ PairTensor := physicalPairComplex
local instance physicalPairModuleInstance : Module ℂ PairTensor := physicalPairModule

/- A finite-support zero-extension CLM. Its bound is earned by comparison
with the actual indicator, and requires no subtype measure identification. -/
section ZeroExtension

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [MeasurableSpace Y]
  (μ : Measure Y) (i : X → Y) (hi : MeasurableEmbedding i)
  (hfinite : μ (Set.range i) < ⊤)

private def zeroExtend (f : C(X, ℂ)) : Y → ℂ :=
  Function.extend i f (fun _ => 0)

include hi in
private theorem zeroExtend_on (f : C(X, ℂ)) (x : X) :
    zeroExtend i f (i x) = f x :=
  hi.injective.extend_apply f (fun _ => 0) x

private theorem zeroExtend_off {f : C(X, ℂ)} {y : Y}
    (hy : y ∉ Set.range i) : zeroExtend i f y = 0 := by
  exact Function.extend_apply' f (fun _ => 0) y hy

include hi in
private theorem zeroExtend_bound (f : C(X, ℂ)) (y : Y) :
    ‖zeroExtend i f y‖ ≤ ‖f‖ * ‖(Set.range i).indicator (fun _ => (1 : ℂ)) y‖ := by
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    rw [zeroExtend_on i hi, Set.indicator_of_mem (Set.mem_range_self x)]
    simpa using f.norm_coe_le_norm x
  · rw [zeroExtend_off i hy, Set.indicator_of_notMem hy]
    simp

include hi in
private theorem zeroExtend_stronglyMeasurable (f : C(X, ℂ)) :
    StronglyMeasurable (zeroExtend i f) :=
  hi.stronglyMeasurable_extend f.continuous.stronglyMeasurable stronglyMeasurable_const

include hi hfinite in
private theorem zeroExtend_memLp (f : C(X, ℂ)) : MemLp (zeroExtend i f) 2 μ := by
  have hb : MemLp ((Set.range i).indicator (fun _ => (‖f‖ : ℂ))) 2 μ :=
    memLp_indicator_const 2 hi.measurableSet_range (‖f‖ : ℂ) (Or.inr hfinite.ne)
  apply hb.mono (zeroExtend_stronglyMeasurable i hi f).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    rw [zeroExtend_on i hi, Set.indicator_of_mem (Set.mem_range_self x)]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg f)] using
      f.norm_coe_le_norm x
  · simpa only [zeroExtend_off i hy, Set.indicator_of_notMem hy, norm_zero] using
      (le_refl (0 : ℝ))

private def zeroExtendLp (f : C(X, ℂ)) : Lp ℂ 2 μ :=
  (zeroExtend_memLp μ i hi hfinite f).toLp (zeroExtend i f)

private theorem zeroExtendLp_ae (f : C(X, ℂ)) :
    (zeroExtendLp μ i hi hfinite f : Y → ℂ) =ᵐ[μ] zeroExtend i f :=
  MemLp.coeFn_toLp (zeroExtend_memLp μ i hi hfinite f)

include hi in
private theorem zeroExtend_add (f g : C(X, ℂ)) :
    zeroExtend i (f + g) = zeroExtend i f + zeroExtend i g := by
  funext y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    simp only [zeroExtend_on i hi, Pi.add_apply, ContinuousMap.add_apply]
  · simp only [zeroExtend_off i hy, Pi.add_apply, add_zero]

include hi in
private theorem zeroExtend_smul (a : ℂ) (f : C(X, ℂ)) :
    zeroExtend i (a • f) = a • zeroExtend i f := by
  funext y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    simp only [zeroExtend_on i hi, Pi.smul_apply, ContinuousMap.smul_apply]
  · simp only [zeroExtend_off i hy, Pi.smul_apply, smul_zero]

private def zeroExtendLinear : C(X, ℂ) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := zeroExtendLp μ i hi hfinite
  map_add' f g := by
    apply Lp.ext
    filter_upwards [zeroExtendLp_ae μ i hi hfinite (f + g),
      zeroExtendLp_ae μ i hi hfinite f, zeroExtendLp_ae μ i hi hfinite g,
      Lp.coeFn_add (zeroExtendLp μ i hi hfinite f) (zeroExtendLp μ i hi hfinite g)]
      with y hfg hf hg ha
    rw [hfg, ha, Pi.add_apply, hf, hg]
    exact congrFun (zeroExtend_add i hi f g) y
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [zeroExtendLp_ae μ i hi hfinite (a • f),
      zeroExtendLp_ae μ i hi hfinite f,
      Lp.coeFn_smul a (zeroExtendLp μ i hi hfinite f)] with y haf hf ha
    change zeroExtendLp μ i hi hfinite (a • f) y =
      (a • zeroExtendLp μ i hi hfinite f) y
    rw [haf, ha, Pi.smul_apply, hf]
    exact congrFun (zeroExtend_smul i hi a f) y

private def zeroExtendCLM : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ :=
  (zeroExtendLinear μ i hi hfinite).mkContinuous
    ‖indicatorConstLp 2 hi.measurableSet_range hfinite.ne (1 : ℂ)‖ (by
      intro f
      have h : ‖zeroExtendLp μ i hi hfinite f‖ ≤
          ‖f‖ * ‖indicatorConstLp 2 hi.measurableSet_range hfinite.ne (1 : ℂ)‖ := by
        apply Lp.norm_le_mul_norm_of_ae_le_mul
        filter_upwards [zeroExtendLp_ae μ i hi hfinite f,
          indicatorConstLp_coeFn (p := 2) (hs := hi.measurableSet_range)
            (hμs := hfinite.ne) (c := (1 : ℂ))] with y hf h1
        rw [hf, h1]
        exact zeroExtend_bound i hi f y
      simpa only [mul_comm] using h)

private theorem zeroExtendCLM_ae (f : C(X, ℂ)) :
    (zeroExtendCLM μ i hi hfinite f : Y → ℂ) =ᵐ[μ] zeroExtend i f :=
  zeroExtendLp_ae μ i hi hfinite f

end ZeroExtension

/- The actual compact physical cut, including Lambda=0. -/
private abbrev Cut (Lambda : ℝ) := cutBall Lambda
private instance compactCut (Lambda : ℝ) : CompactSpace (Cut Lambda) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space) (2 * Lambda))

private theorem cut_measurable (Lambda : ℝ) : MeasurableSet (cutBall Lambda) :=
  measurableSet_closedBall

private def cutInclusion (Lambda : ℝ) : Cut Lambda → Space := Subtype.val
private theorem cutInclusion_measurableEmbedding (Lambda : ℝ) :
    MeasurableEmbedding (cutInclusion Lambda) :=
  MeasurableEmbedding.subtype_coe (cut_measurable Lambda)
private theorem cutInclusion_range (Lambda : ℝ) :
    Set.range (cutInclusion Lambda) = cutBall Lambda := by
  ext k
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.property, fun hk => ⟨⟨k, hk⟩, rfl⟩⟩

private def pairInclusion (Lambda : ℝ) : Cut Lambda × Cut Lambda → Space × Space :=
  Prod.map (cutInclusion Lambda) (cutInclusion Lambda)
private theorem pairInclusion_measurableEmbedding (Lambda : ℝ) :
    MeasurableEmbedding (pairInclusion Lambda) :=
  (cutInclusion_measurableEmbedding Lambda).prodMap
    (cutInclusion_measurableEmbedding Lambda)
private theorem pairInclusion_range (Lambda : ℝ) :
    Set.range (pairInclusion Lambda) = cutBall Lambda ×ˢ cutBall Lambda := by
  simp only [pairInclusion, Set.range_prodMap, cutInclusion_range]

private theorem cutInclusion_finite (Lambda : ℝ) :
    momentumMeasure (Set.range (cutInclusion Lambda)) < ⊤ := by
  rw [cutInclusion_range]
  exact cutBall_finite Lambda
private theorem pairInclusion_finite (Lambda : ℝ) :
    pairMeasure (Set.range (pairInclusion Lambda)) < ⊤ := by
  rw [pairInclusion_range, pairMeasure, Measure.prod_prod]
  exact ENNReal.mul_lt_top (cutBall_finite Lambda) (cutBall_finite Lambda)

private def cutLp (Lambda : ℝ) : C(Cut Lambda, ℂ) →L[ℂ] OneParticle :=
  zeroExtendCLM momentumMeasure (cutInclusion Lambda)
    (cutInclusion_measurableEmbedding Lambda) (cutInclusion_finite Lambda)
private def pairLp (Lambda : ℝ) : C(Cut Lambda × Cut Lambda, ℂ) →L[ℂ] KernelL2 :=
  zeroExtendCLM pairMeasure (pairInclusion Lambda)
    (pairInclusion_measurableEmbedding Lambda) (pairInclusion_finite Lambda)

private theorem cutLp_ae (Lambda : ℝ) (f : C(Cut Lambda, ℂ)) :
    (cutLp Lambda f : Space → ℂ) =ᵐ[momentumMeasure]
      zeroExtend (cutInclusion Lambda) f :=
  zeroExtendCLM_ae _ _ _ _ f
private theorem pairLp_ae (Lambda : ℝ) (f : C(Cut Lambda × Cut Lambda, ℂ)) :
    (pairLp Lambda f : Space × Space → ℂ) =ᵐ[pairMeasure]
      zeroExtend (pairInclusion Lambda) f :=
  zeroExtendCLM_ae _ _ _ _ f

private def leftHom (Lambda : ℝ) :
    C(Cut Lambda, ℂ) →ₐ[ℂ] C(Cut Lambda × Cut Lambda, ℂ) :=
  ContinuousMap.compRightAlgHom ℂ ℂ ContinuousMap.fst
private def rightHom (Lambda : ℝ) :
    C(Cut Lambda, ℂ) →ₐ[ℂ] C(Cut Lambda × Cut Lambda, ℂ) :=
  ContinuousMap.compRightAlgHom ℂ ℂ ContinuousMap.snd
private def productHom (Lambda : ℝ) :
    (C(Cut Lambda, ℂ) ⊗[ℂ] C(Cut Lambda, ℂ)) →ₐ[ℂ]
      C(Cut Lambda × Cut Lambda, ℂ) :=
  Algebra.TensorProduct.lift (leftHom Lambda) (rightHom Lambda)
    (fun _ _ => Commute.all _ _)

private theorem productHom_tmul (Lambda : ℝ) (f g : C(Cut Lambda, ℂ)) :
    productHom Lambda (f ⊗ₜ[ℂ] g) = leftHom Lambda f * rightHom Lambda g := rfl
private theorem productHom_tmul_apply (Lambda : ℝ) (f g : C(Cut Lambda, ℂ))
    (u : Cut Lambda × Cut Lambda) :
    productHom Lambda (f ⊗ₜ[ℂ] g) u = f u.1 * g u.2 := rfl

private theorem zeroExtend_product (Lambda : ℝ) (f g : C(Cut Lambda, ℂ))
    (u : Space × Space) :
    zeroExtend (pairInclusion Lambda) (productHom Lambda (f ⊗ₜ[ℂ] g)) u =
      zeroExtend (cutInclusion Lambda) f u.1 * zeroExtend (cutInclusion Lambda) g u.2 := by
  by_cases hk : u.1 ∈ cutBall Lambda
  · by_cases hl : u.2 ∈ cutBall Lambda
    · let k : Cut Lambda := ⟨u.1, hk⟩
      let l : Cut Lambda := ⟨u.2, hl⟩
      have hu : pairInclusion Lambda (k, l) = u := rfl
      rw [← hu, zeroExtend_on _ (pairInclusion_measurableEmbedding Lambda)]
      change f k * g l =
        zeroExtend (cutInclusion Lambda) f (cutInclusion Lambda k) *
          zeroExtend (cutInclusion Lambda) g (cutInclusion Lambda l)
      rw [zeroExtend_on _ (cutInclusion_measurableEmbedding Lambda),
        zeroExtend_on _ (cutInclusion_measurableEmbedding Lambda)]
    · have hp : u ∉ Set.range (pairInclusion Lambda) := by
        rw [pairInclusion_range]
        exact fun h => hl h.2
      have hl' : u.2 ∉ Set.range (cutInclusion Lambda) := by rwa [cutInclusion_range]
      rw [zeroExtend_off _ hp, zeroExtend_off _ hl', mul_zero]
  · have hp : u ∉ Set.range (pairInclusion Lambda) := by
      rw [pairInclusion_range]
      exact fun h => hk h.1
    have hk' : u.1 ∉ Set.range (cutInclusion Lambda) := by rwa [cutInclusion_range]
    rw [zeroExtend_off _ hp, zeroExtend_off _ hk', zero_mul]

private theorem pairLp_product (Lambda : ℝ) (f g : C(Cut Lambda, ℂ)) :
    pairLp Lambda (productHom Lambda (f ⊗ₜ[ℂ] g)) =
      pairKernelEmbedding (HilbertTensor.tmul (cutLp Lambda f) (cutLp Lambda g)) := by
  apply Lp.ext
  filter_upwards [pairLp_ae Lambda (productHom Lambda (f ⊗ₜ[ℂ] g)),
    pairKernelEmbedding_tmul (cutLp Lambda f) (cutLp Lambda g),
    (Measure.quasiMeasurePreserving_fst (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (cutLp_ae Lambda f),
    (Measure.quasiMeasurePreserving_snd (μ := momentumMeasure) (ν := momentumMeasure)).ae
      (cutLp_ae Lambda g)] with u hp ht hf hg
  rw [hp, ht, hf, hg]
  exact zeroExtend_product Lambda f g u

/- Algebraic tensor products provide finite sums of separable products;
the star proof is algebraic induction, not a density premise. -/
private theorem productHom_star_mem (Lambda : ℝ)
    (z : C(Cut Lambda, ℂ) ⊗[ℂ] C(Cut Lambda, ℂ)) :
    star (productHom Lambda z) ∈ (productHom Lambda).range := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    refine ⟨x' + y', ?_⟩
    simpa only [map_add, star_add] using congrArg₂ (· + ·) hx' hy'
  | tmul f g =>
    refine ⟨star f ⊗ₜ[ℂ] star g, ?_⟩
    ext u
    change star (f u.1) * star (g u.2) = star (f u.1 * g u.2)
    exact (map_mul (starRingEnd ℂ) (f u.1) (g u.2)).symm

private def productStarAlgebra (Lambda : ℝ) :
    StarSubalgebra ℂ C(Cut Lambda × Cut Lambda, ℂ) where
  toSubalgebra := (productHom Lambda).range
  star_mem' := by
    rintro f ⟨z, rfl⟩
    exact productHom_star_mem Lambda z

private def coordinate (Lambda : ℝ) (j : Fin 3) : C(Cut Lambda, ℂ) :=
  ⟨fun k => ((k : Space) j : ℂ), by fun_prop⟩

private theorem productStarAlgebra_separates (Lambda : ℝ) :
    (productStarAlgebra Lambda).SeparatesPoints := by
  intro x y hxy
  by_cases hfst : x.1 = y.1
  · have hsnd : x.2 ≠ y.2 := fun h => hxy (Prod.ext hfst h)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, (x.2 : Space) j ≠ (y.2 : Space) j := by
      by_contra h
      push_neg at h
      apply hsnd
      apply Subtype.ext
      ext j
      exact h j
    let z := (1 : C(Cut Lambda, ℂ)) ⊗ₜ[ℂ] coordinate Lambda j
    refine ⟨(productHom Lambda z : Cut Lambda × Cut Lambda → ℂ),
      ⟨productHom Lambda z, ⟨z, rfl⟩, rfl⟩, ?_⟩
    change (1 : ℂ) * ((x.2 : Space) j : ℂ) ≠ 1 * ((y.2 : Space) j : ℂ)
    intro he
    exact hj (Complex.ofReal_injective (by simpa only [one_mul] using he))
  · obtain ⟨j, hj⟩ : ∃ j : Fin 3, (x.1 : Space) j ≠ (y.1 : Space) j := by
      by_contra h
      push_neg at h
      apply hfst
      apply Subtype.ext
      ext j
      exact h j
    let z := coordinate Lambda j ⊗ₜ[ℂ] (1 : C(Cut Lambda, ℂ))
    refine ⟨(productHom Lambda z : Cut Lambda × Cut Lambda → ℂ),
      ⟨productHom Lambda z, ⟨z, rfl⟩, rfl⟩, ?_⟩
    change ((x.1 : Space) j : ℂ) * (1 : ℂ) ≠ ((y.1 : Space) j : ℂ) * 1
    intro he
    exact hj (Complex.ofReal_injective (by simpa only [mul_one] using he))

private theorem productHom_range_returns (Lambda : ℝ)
    (z : C(Cut Lambda, ℂ) ⊗[ℂ] C(Cut Lambda, ℂ)) :
    pairLp Lambda (productHom Lambda z) ∈ pairKernelEmbedding.toLinearMap.range := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | tmul f g =>
    rw [pairLp_product]
    exact ⟨HilbertTensor.tmul (cutLp Lambda f) (cutLp Lambda g), rfl⟩

private theorem all_continuous_cut_range (Lambda : ℝ)
    (f : C(Cut Lambda × Cut Lambda, ℂ)) :
    pairLp Lambda f ∈ pairKernelEmbedding.toLinearMap.range := by
  have hclosed : IsClosed (Set.range pairKernelEmbedding) :=
    pairKernelEmbedding.isometry.isClosedEmbedding.isClosed_range
  have hpre : IsClosed {g : C(Cut Lambda × Cut Lambda, ℂ) |
      pairLp Lambda g ∈ pairKernelEmbedding.toLinearMap.range} := by
    exact hclosed.preimage (pairLp Lambda).continuous
  have hin : (productStarAlgebra Lambda : Set C(Cut Lambda × Cut Lambda, ℂ)) ⊆
      {g | pairLp Lambda g ∈ pairKernelEmbedding.toLinearMap.range} := by
    rintro g ⟨z, rfl⟩
    exact productHom_range_returns Lambda z
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (productStarAlgebra Lambda) (productStarAlgebra_separates Lambda)
  have hf : f ∈ (productStarAlgebra Lambda).topologicalClosure := by
    rw [hdense]
    trivial
  have hclosure := closure_minimal hin hpre
  exact hclosure hf

private def restrictKernel (Lambda : ℝ) (W : Space × Space → ℂ) (hW : Continuous W) :
    C(Cut Lambda × Cut Lambda, ℂ) :=
  ⟨fun u => W (pairInclusion Lambda u), hW.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩

private theorem restrictKernel_extend (Lambda : ℝ) (W : Space × Space → ℂ)
    (hW : Continuous W) :
    zeroExtend (pairInclusion Lambda) (restrictKernel Lambda W hW) =
      (cutBall Lambda ×ˢ cutBall Lambda).indicator W := by
  funext u
  by_cases hu : u ∈ Set.range (pairInclusion Lambda)
  · obtain ⟨v, rfl⟩ := hu
    rw [zeroExtend_on _ (pairInclusion_measurableEmbedding Lambda)]
    have hv : pairInclusion Lambda v ∈ cutBall Lambda ×ˢ cutBall Lambda := by
      rw [← pairInclusion_range]
      exact Set.mem_range_self v
    rw [Set.indicator_of_mem hv]
    rfl
  · have hu' : u ∉ cutBall Lambda ×ˢ cutBall Lambda := by
      rwa [← pairInclusion_range]
    rw [zeroExtend_off _ hu, Set.indicator_of_notMem hu']

/-- The literal masked continuous physical kernel is square integrable.
The nonnegative-radius scope includes Lambda=0 without a positivity premise. -/
theorem compact_kernel_memLp (Lambda : ℝ) (_hLambda : 0 ≤ Lambda)
    (W : Space × Space → ℂ) (hW : Continuous W) :
    MemLp ((cutBall Lambda ×ˢ cutBall Lambda).indicator W) 2 pairMeasure := by
  rw [← restrictKernel_extend Lambda W hW]
  exact zeroExtend_memLp _ _ (pairInclusion_measurableEmbedding Lambda)
    (pairInclusion_finite Lambda) (restrictKernel Lambda W hW)

/-- Universal compact-kernel range law, with no range/density/onto premise. -/
theorem compact_kernel_in_range (Lambda : ℝ) (hLambda : 0 ≤ Lambda)
    (W : Space × Space → ℂ) (hW : Continuous W) :
    (compact_kernel_memLp Lambda hLambda W hW).toLp
      ((cutBall Lambda ×ˢ cutBall Lambda).indicator W) ∈
        pairKernelEmbedding.toLinearMap.range := by
  have he : (compact_kernel_memLp Lambda hLambda W hW).toLp
      ((cutBall Lambda ×ˢ cutBall Lambda).indicator W) =
        pairLp Lambda (restrictKernel Lambda W hW) := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (compact_kernel_memLp Lambda hLambda W hW),
      pairLp_ae Lambda (restrictKernel Lambda W hW)] with u h0 h1
    rw [h0, h1, restrictKernel_extend]
  rw [he]
  exact all_continuous_cut_range Lambda (restrictKernel Lambda W hW)

/-- An actual tensor witness with literal L2 equality and literal AE kernel.
This is the source-admission interface; it is not an inverse-kernel assumption. -/
theorem compact_kernel_tensor_witness (Lambda : ℝ) (hLambda : 0 ≤ Lambda)
    (W : Space × Space → ℂ) (hW : Continuous W) :
    ∃ C : PairTensor,
      pairKernelEmbedding C = (compact_kernel_memLp Lambda hLambda W hW).toLp
        ((cutBall Lambda ×ˢ cutBall Lambda).indicator W) ∧
      (pairKernelEmbedding C : Space × Space → ℂ) =ᵐ[pairMeasure]
        (cutBall Lambda ×ˢ cutBall Lambda).indicator W := by
  obtain ⟨C, hC⟩ := compact_kernel_in_range Lambda hLambda W hW
  change pairKernelEmbedding C = _ at hC
  refine ⟨C, hC, ?_⟩
  rw [hC]
  exact MemLp.coeFn_toLp (compact_kernel_memLp Lambda hLambda W hW)

end SixBirdsQGGR.Continuum.P6638

end
