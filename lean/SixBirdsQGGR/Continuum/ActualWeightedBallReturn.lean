import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.GlobalSphereVolume
import SixBirdsQGGR.Continuum.ActualCurvatureVariation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import SixBirdsQGGR.Continuum.ActualGeodesicVariationalReturn
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped ContDiff Manifold


/-!
P6658 source proposal. ROOT alone compiles and qualifies this file.

This file derives actual ball flux from the box-divergence/polar construction,
then earns the C1 shape cancellation and arbitrary-h weighted Green return.
The cutoff product balance, ambient-to-shell equality, exact substitution,
compact Fubini and dominated limit are actual proved source constructions.
`surface` is the already constructed actual round surface measure, with its
accepted stereographic Gram/Jacobian return. This source remains uncompiled;
the distinct compact-label IFT quantifier is retained in DERIVATION.md.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

namespace SixBirdsQGGR.Continuum.P6658

abbrev Space := C2GlobalSphere.E3
abbrev Sphere := C2GlobalSphere.Sphere

/-- Actual ambient-volume polar transport for an unrestricted scalar
integrand. The radial factor is the literal r² with-density measure inherited
from the checked Haar-to-sphere law, not an assumed surface convention. -/
theorem actual_polar_transport (f : Space → ℝ) :
    (∫ x : Space, f x) =
      ∫ p : Sphere × Ioi (0 : ℝ), f (p.2.1 • (p.1 : Space))
        ∂C2GlobalSphereVolume.surface.prod (Measure.volumeIoiPow 2) := by
  let H := homeomorphUnitSphereProd Space
  calc
    (∫ x : Space, f x) =
        ∫ x : ({(0 : Space)}ᶜ : Set Space), f x.1
          ∂((volume : Measure Space).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,
        restrict_compl_singleton]
    _ = ∫ p : Sphere × Ioi (0 : ℝ), f (H.symm p).1
        ∂(volume : Measure Space).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ Space - 1)) := by
      simpa only [H, Homeomorph.symm_apply_apply] using
        (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _) (fun p => f (H.symm p).1)
    _ = _ := by
      simp only [H, homeomorphUnitSphereProd_symm_apply_coe,
        C2GlobalSphereVolume.surface, Space, C2GlobalSphere.E3,
        finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub]

/-- Actual iterated polar integration, including the R² Lebesgue density.
Integrability is an ordinary analytic condition, not a flux or area law. -/
theorem actual_polar_iterated (f : Space → ℝ) (hf : Integrable f) :
    (∫ x : Space, f x) = ∫ n : Sphere,
      (∫ R in Ioi (0 : ℝ), R ^ 2 * f (R • (n : Space)))
        ∂C2GlobalSphereVolume.surface := by
  let H := homeomorphUnitSphereProd Space
  have hT : Integrable (fun x : ({(0 : Space)}ᶜ : Set Space) => f x.1)
      ((volume : Measure Space).comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : Space)).compl).1
      hf.integrableOn
  have hprod : Integrable
      (fun p : Sphere × Ioi (0 : ℝ) => f (p.2.1 • (p.1 : Space)))
      (C2GlobalSphereVolume.surface.prod (Measure.volumeIoiPow 2)) := by
    have ht := (MeasurePreserving.integrable_comp_emb
      ((volume : Measure Space).measurePreserving_homeomorphUnitSphereProd)
      (Homeomorph.measurableEmbedding _)
      (g := fun p => f (H.symm p).1)).1
      (by simpa only [H, Function.comp_def, Homeomorph.symm_apply_apply] using hT)
    simpa only [H, homeomorphUnitSphereProd_symm_apply_coe,
      C2GlobalSphereVolume.surface, Space, C2GlobalSphere.E3,
      finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub] using ht
  rw [actual_polar_transport, integral_prod _ hprod]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro n
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi
      (fun R : ℝ => Real.toNNReal (R ^ 2) • f (R • (n : Space)))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro R hR
    change Real.toNNReal (R^2) • f (R • (n : Space)) = R^2 * f (R • (n : Space))
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg R)]
    rfl
  · exact (measurable_subtype_coe.pow_const 2).real_toNNReal

/-- The exact zero-flux compact-field consequence of the checked box theorem.
The enclosing box is a support bound, not a physical-ball readout. It is used
only on a cutoff field that vanishes near every face. -/
theorem compact_field_integral_divergence_zero
    (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hF : ContDiff ℝ 1 F)
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (hsupp : tsupport F ⊆ Set.pi univ (fun i => Ioo (a i) (b i))) :
    (∫ x, ∑ i : Fin 3, fderiv ℝ F x (Pi.single i 1) i) = 0 := by
  have hd : Continuous (fun x => ∑ i : Fin 3,
      fderiv ℝ F x (Pi.single i 1) i) := by
    apply continuous_finset_sum
    intro i hi
    exact (continuous_apply i).comp
      ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hz (x : Fin 3 → ℝ) (hx : x ∉ tsupport F) : F x = 0 := by
    by_contra hn
    exact hx (subset_closure (show x ∈ Function.support F from hn))
  have hfront (i : Fin 3) (y : Fin 2 → ℝ) : F (i.insertNth (b i) y) = 0 := by
    apply hz
    intro hx
    have hi := hsupp hx i (mem_univ i)
    simpa using hi.2
  have hback (i : Fin 3) (y : Fin 2 → ℝ) : F (i.insertNth (a i) y) = 0 := by
    apply hz
    intro hx
    have hi := hsupp hx i (mem_univ i)
    simpa using hi.1
  have hbox := integral_divergence_of_hasFDerivAt_off_countable a b hab F
    (fderiv ℝ F) ∅ countable_empty hF.continuous.continuousOn
    (fun x hx => (hF.differentiable_one x).hasFDerivAt)
    (ContinuousOn.integrableOn_compact isCompact_Icc hd.continuousOn)
  have hwhole :
      (∫ x in Icc a b, ∑ i : Fin 3, fderiv ℝ F x (Pi.single i 1) i) =
        ∫ x, ∑ i : Fin 3, fderiv ℝ F x (Pi.single i 1) i := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxt : x ∉ tsupport F := by
      intro hxt
      apply hx
      have ht := hsupp hxt
      exact ⟨fun i => (ht i (mem_univ i)).1.le,
        fun i => (ht i (mem_univ i)).2.le⟩
    rw [fderiv_of_notMem_tsupport ℝ hxt]
    simp
  rw [hwhole] at hbox
  simpa only [hfront, hback, Pi.zero_apply, integral_zero, sub_self,
    Finset.sum_const_zero] using hbox

def spatialBasis (i : Fin 3) : Space := WithLp.toLp 2 (Pi.single i 1)

def spatialDivergence (F : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ F x (spatialBasis i) i

theorem spatialDivergence_continuous (F : Space → Space)
    (hF : ContDiff ℝ 1 F) : Continuous (spatialDivergence F) := by
  apply continuous_finset_sum
  intro i hi
  exact (PiLp.continuous_apply 2 _ i).comp
    ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const)

theorem spatialDivergence_compact_support (F : Space → Space)
    (hc : HasCompactSupport F) : HasCompactSupport (spatialDivergence F) := by
  apply hc.mono'
  intro x hx
  by_contra hn
  apply hx
  unfold spatialDivergence
  rw [fderiv_of_notMem_tsupport ℝ hn]
  simp

/-- The actual Euclidean compact-field law. The coordinate transport is the
checked volume-preserving toLp map, so the preceding Pi-box law is applied
without changing the physical L2 spatial geometry. -/
theorem euclidean_compact_divergence_zero (F : Space → Space)
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    (∫ x : Space, spatialDivergence F x) = 0 := by
  let L : Space ≃L[ℝ] (Fin 3 → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let Fc : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z => L (F (L.symm z))
  have hFc : ContDiff ℝ 1 Fc := L.contDiff.comp (hF.comp L.symm.contDiff)
  have hcc : HasCompactSupport Fc := by
    apply (hc.comp_homeomorph L.symm.toHomeomorph).mono'
    intro z hz
    apply subset_closure
    intro hzero
    apply hz
    change F (L.symm z) = 0 at hzero
    simp only [Fc, hzero, map_zero]
  obtain ⟨M,hM⟩ := hcc.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun z : Fin 3 → ℝ => z) (tsupport Fc))
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsupp : tsupport Fc ⊆ Set.pi univ
      (fun _ : Fin 3 => Ioo (-R) R) := by
    intro z hz i hi
    have hi' : |z i| ≤ M := by
      have hzi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i
      exact hzi.trans (hM z hz)
    have hMR : M < R := by dsimp [R]; linarith [le_max_left M 0]
    exact ⟨by linarith [(abs_le.mp hi').1], by linarith [(abs_le.mp hi').2]⟩
  have hz := compact_field_integral_divergence_zero Fc hFc
    (fun _ => -R) (fun _ => R) (fun _ => by linarith) hsupp
  have hder (z : Fin 3 → ℝ) :
      fderiv ℝ Fc z = L.toContinuousLinearMap.comp
        ((fderiv ℝ F (L.symm z)).comp L.symm.toContinuousLinearMap) := by
    exact (L.hasFDerivAt.comp z
      ((hF.differentiable_one (L.symm z)).hasFDerivAt.comp z L.symm.hasFDerivAt)).fderiv
  have hpoint (z : Fin 3 → ℝ) :
      (∑ i : Fin 3, fderiv ℝ Fc z (Pi.single i 1) i) =
        spatialDivergence F (WithLp.toLp 2 z) := by
    rw [hder]
    rfl
  simp_rw [hpoint] at hz
  have ht := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (spatialDivergence F)
  exact ht.symm.trans hz

/-- One fixed actual smooth unit-mass shell kernel. Its primitive is constant
outside [0,1], so the ambient radial cutoff is genuinely smooth at the shell
edges as well as at the spatial origin. -/
def shellKernel (t : ℝ) : ℝ := deriv Real.smoothTransition t

theorem shellKernel_continuous : Continuous shellKernel :=
  (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).continuous_deriv_one

theorem shellKernel_nonnegative {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ shellKernel t := by
  exact Real.smoothTransition.monotone.deriv_nonneg

theorem shellKernel_zero_left {t : ℝ} (ht : t ≤ 0) : shellKernel t = 0 := by
  have he : HasDerivWithinAt Real.smoothTransition 0 (Iic t) t := by
    apply (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr
    · intro x hx
      exact Real.smoothTransition.zero_of_nonpos (hx.trans ht)
    · exact Real.smoothTransition.zero_of_nonpos ht
  have hd := (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable_one t
  exact (hd.derivWithin (uniqueDiffWithinAt_Iic t)).symm.trans
    (he.derivWithin (uniqueDiffWithinAt_Iic t))

theorem shellKernel_zero_right {t : ℝ} (ht : 1 ≤ t) : shellKernel t = 0 := by
  have he : HasDerivWithinAt Real.smoothTransition 0 (Ici t) t := by
    apply (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).congr
    · intro x hx
      exact Real.smoothTransition.one_of_one_le (ht.trans hx)
    · exact Real.smoothTransition.one_of_one_le ht
  have hd := (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable_one t
  exact (hd.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    (he.derivWithin (uniqueDiffWithinAt_Ici t))

theorem shellKernel_mass : (∫ t in Icc (0 : ℝ) 1, shellKernel t) = 1 := by
  calc
    (∫ t in Icc (0 : ℝ) 1, shellKernel t) =
        ∫ t in (0 : ℝ)..1, shellKernel t := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (setIntegral_congr_set Ioc_ae_eq_Icc).symm
    _ = 1 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t (_ : t ∈ uIcc (0 : ℝ) 1) =>
          ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable_one t).hasDerivAt)
        (shellKernel_continuous.intervalIntegrable 0 1)
      simpa only [shellKernel, Real.smoothTransition.one,
        Real.smoothTransition.zero, sub_zero] using h

/-- The one actual radial cutoff used in the divergence construction. -/
def radialCutoff (r δ : ℝ) (x : Space) : ℝ :=
  1 - Real.smoothTransition ((‖x‖ ^ 2 - r ^ 2) / δ)

theorem radialCutoff_smooth (r δ : ℝ) : ContDiff ℝ ∞ (radialCutoff r δ) := by
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const δ))

theorem radialCutoff_inner (r δ : ℝ) (hδ : 0 < δ) (x : Space)
    (hx : ‖x‖ ^ 2 ≤ r ^ 2) : radialCutoff r δ x = 1 := by
  have hq : (‖x‖ ^ 2 - r ^ 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) hδ.le
  simp only [radialCutoff, Real.smoothTransition.zero_of_nonpos hq, sub_zero]

theorem radialCutoff_outer (r δ : ℝ) (hδ : 0 < δ) (x : Space)
    (hx : r ^ 2 + δ ≤ ‖x‖ ^ 2) : radialCutoff r δ x = 0 := by
  have hq : 1 ≤ (‖x‖ ^ 2 - r ^ 2) / δ := by
    apply (le_div_iff₀ hδ).2
    linarith
  simp only [radialCutoff, Real.smoothTransition.one_of_one_le hq, sub_self]

theorem radialCutoff_compact_support (r δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (radialCutoff r δ) := by
  have hR : 0 ≤ r ^ 2 + δ := by positivity
  have hs : Function.support (radialCutoff r δ) ⊆
      Metric.closedBall (0 : Space) (Real.sqrt (r ^ 2 + δ)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hn
    have hlt : Real.sqrt (r ^ 2 + δ) < ‖x‖ := lt_of_not_ge hn
    have hh : r ^ 2 + δ ≤ ‖x‖ ^ 2 := by
      nlinarith [Real.sq_sqrt hR, Real.sqrt_nonneg (r ^ 2 + δ)]
    exact hx (radialCutoff_outer r δ hδ x hh)
  exact (isCompact_closedBall (0 : Space) (Real.sqrt (r ^ 2 + δ))).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal hs Metric.isClosed_closedBall)

/-- Actual source-independent derivative of the radial cutoff on every
affine spatial line. No prescribed shell/flux identity is used. -/
theorem radialCutoff_line_derivative (r δ : ℝ) (x v : Space) :
    HasDerivAt (fun a : ℝ => radialCutoff r δ (x + a • v))
      (-(shellKernel ((‖x‖ ^ 2 - r ^ 2) / δ) *
        (2 * inner ℝ x v / δ))) 0 := by
  have hl : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
    simpa only [Pi.add_apply,id_eq,zero_add,one_smul] using
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hn : HasDerivAt (fun a : ℝ => ‖x + a • v‖ ^ 2)
      (2 * inner ℝ x v) 0 := by
    simpa only [zero_smul, add_zero] using hl.norm_sq
  have hq : HasDerivAt (fun a : ℝ => (‖x+a • v‖^2-r^2)/δ)
      (2*inner ℝ x v/δ) 0 := by
    simpa only [Pi.sub_apply] using (hn.sub_const (r^2)).div_const δ
  have hS := ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable_one ((‖x‖ ^ 2 - r ^ 2) / δ)).hasDerivAt.comp_of_eq (0 : ℝ) hq (by simp only [zero_smul,add_zero])
  simpa only [radialCutoff, shellKernel, zero_smul, add_zero, zero_sub] using
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hS

/-- The hard ambient balance is obtained by differentiating the literal
cutoff field and applying the actual Euclidean compact-field divergence
theorem. No ball flux, shell equality, Green identity or area is supplied. -/
theorem actual_cutoff_divergence_balance (r δ : ℝ) (hδ : 0 < δ)
    (F : Space → Space) (hF : ContDiff ℝ 1 F) :
    (∫ x : Space, radialCutoff r δ x * spatialDivergence F x) =
      ∫ x : Space, (2 / δ) * shellKernel ((‖x‖ ^ 2 - r ^ 2) / δ) *
        inner ℝ x (F x) := by
  let χ := radialCutoff r δ
  let U : Space → Space := fun x => χ x • F x
  have hχ : ContDiff ℝ 1 χ := (radialCutoff_smooth r δ).of_le (by simp)
  have hcχ : HasCompactSupport χ := radialCutoff_compact_support r δ hδ
  have hU : ContDiff ℝ 1 U := hχ.smul hF
  have hcU : HasCompactSupport U := hcχ.smul_right
  have hzero := euclidean_compact_divergence_zero U hU hcU
  have hu (x : Space) (i : Fin 3) :
      fderiv ℝ U x (spatialBasis i) =
        (-(shellKernel ((‖x‖ ^ 2 - r ^ 2) / δ) *
          (2 * inner ℝ x (spatialBasis i) / δ))) • F x +
          χ x • fderiv ℝ F x (spatialBasis i) := by
    have hl : HasDerivAt (fun a : ℝ => x + a • spatialBasis i) (spatialBasis i) 0 := by
      simpa only [Pi.add_apply,id_eq,zero_add,zero_smul,add_zero,one_smul] using
        (hasDerivAt_const (0 : ℝ) x).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (spatialBasis i))
    have hf := (hF.differentiable_one x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      hl (by simp only [zero_smul,add_zero])
    have hp := (radialCutoff_line_derivative r δ x (spatialBasis i)).fun_smul hf
    have hd := (hU.differentiable_one x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      hl (by simp only [zero_smul,add_zero])
    exact hd.unique (by simpa only [Function.comp_def,zero_smul,add_zero,U,χ,add_comm] using hp)
  have hinner (x : Space) (i : Fin 3) : inner ℝ x (spatialBasis i) = x i := by
    change inner ℝ x (EuclideanSpace.single i (1 : ℝ)) = x i
    simp only [EuclideanSpace.inner_single_right, starRingEnd_apply,star_trivial, one_mul]
  have hpoint (x : Space) :
      χ x * spatialDivergence F x - spatialDivergence U x =
        (2 / δ) * shellKernel ((‖x‖ ^ 2 - r ^ 2) / δ) * inner ℝ x (F x) := by
    unfold spatialDivergence
    simp_rw [hu, hinner]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, starRingEnd_apply,star_trivial]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring
  have hiχ : Integrable (fun x => χ x * spatialDivergence F x) :=
    (hχ.continuous.mul (spatialDivergence_continuous F hF)).integrable_of_hasCompactSupport
      hcχ.mul_right
  have hiU : Integrable (spatialDivergence U) :=
    (spatialDivergence_continuous U hU).integrable_of_hasCompactSupport
      (spatialDivergence_compact_support U hcU)
  calc
    (∫ x, χ x * spatialDivergence F x) =
        ∫ x, χ x * spatialDivergence F x - spatialDivergence U x := by
      rw [integral_sub hiχ hiU, hzero, sub_zero]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall hpoint)

theorem actual_cutoff_gradient_integrable (r δ : ℝ) (hδ : 0 < δ)
    (F : Space → Space) (hF : Continuous F) :
    Integrable (fun x : Space => (2 / δ) *
      shellKernel ((‖x‖ ^ 2 - r ^ 2) / δ) * inner ℝ x (F x)) := by
  let g : Space → ℝ := fun x => (2 / δ) *
    shellKernel ((‖x‖ ^ 2 - r ^ 2) / δ) * inner ℝ x (F x)
  have hg : Continuous g := by
    apply (continuous_const.mul (shellKernel_continuous.comp
      (((continuous_id.norm.pow 2).sub continuous_const).div_const δ))).mul
    exact continuous_id.inner hF
  have hR : 0 ≤ r ^ 2 + δ := by positivity
  have hs : Function.support g ⊆
      Metric.closedBall (0 : Space) (Real.sqrt (r ^ 2 + δ)) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hn
    have hlt : Real.sqrt (r ^ 2 + δ) < ‖x‖ := lt_of_not_ge hn
    have hsq : r ^ 2 + δ ≤ ‖x‖ ^ 2 := by
      nlinarith [Real.sq_sqrt hR, Real.sqrt_nonneg (r ^ 2 + δ)]
    have hq : 1 ≤ (‖x‖ ^ 2 - r ^ 2) / δ := by
      apply (le_div_iff₀ hδ).2
      linarith
    apply hx
    simp only [g, shellKernel_zero_right hq, mul_zero, zero_mul]
  exact hg.integrable_of_hasCompactSupport
    ((isCompact_closedBall (0 : Space) (Real.sqrt (r ^ 2 + δ))).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal hs Metric.isClosed_closedBall))

/-- Flux against the ACTUAL round surface measure on the radius-R sphere.
For R>0, scaling the checked round Gram form multiplies its area density by
R². Thus this is the standard geometric flux, not a normalized probability
or an ambient-volume restriction to a null sphere. -/
def radialFlux (F : Space → Space) (R : ℝ) : ℝ :=
  R ^ 2 * ∫ n : Sphere, inner ℝ (F (R • (n : Space))) (n : Space)
    ∂C2GlobalSphereVolume.surface

theorem radialFlux_continuous (F : Space → Space) (hF : Continuous F) :
    Continuous (radialFlux F) := by
  have hj : Continuous (fun z : ℝ × Sphere =>
      inner ℝ (F (z.1 • (z.2 : Space))) (z.2 : Space)) := by
    exact (hF.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).inner
      (continuous_subtype_val.comp continuous_snd)
  have hi : Continuous (fun R : ℝ => ∫ n : Sphere,
      inner ℝ (F (R • (n : Space))) (n : Space)
        ∂C2GlobalSphereVolume.surface) := by
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous
        (μ := C2GlobalSphereVolume.surface) hj isCompact_univ)
  exact (continuous_id.pow 2).mul hi

/-- The actual radial coordinate after the squared-radius substitution.
Using squared radius keeps the cutoff smooth at the origin. -/
def shellRadius (r δ t : ℝ) : ℝ := Real.sqrt (r ^ 2 + δ * t)

/-- The precise fixed-domain shell expression obtained from the actual
cutoff derivative. Its ambient integral equality is earned below, never
assumed as a premise. -/
def radialShellFlux (r : ℝ) (F : Space → Space) (δ : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, shellKernel t * radialFlux F (shellRadius r δ t)

theorem radialShellFlux_continuous (r : ℝ) (F : Space → Space)
    (hF : Continuous F) : Continuous (radialShellFlux r F) := by
  have hi : Continuous (fun z : ℝ × ℝ =>
      shellKernel z.2 * radialFlux F (shellRadius r z.1 z.2)) := by
    have hk : Continuous (fun z : ℝ × ℝ => shellKernel z.2) := by
      exact shellKernel_continuous.comp continuous_snd
    have hr : Continuous (fun z : ℝ × ℝ => shellRadius r z.1 z.2) := by
      unfold shellRadius
      fun_prop
    exact hk.mul ((radialFlux_continuous F hF).comp hr)
  exact continuous_parametric_integral_of_continuous hi isCompact_Icc

/-- A real boundary-limit theorem. Every continuous vector field is allowed.
There is no flux, Green, area-variation or field-equation hypothesis.
The proof earns domination from joint continuity and compactness through the
checked general parametric-integral theorem. The limit is two-sided in δ;
physical shrinking shells use the weaker δ→0+ specialization. -/
theorem actual_radial_shell_limit (r : ℝ) (hr : 0 < r)
    (F : Space → Space) (hF : Continuous F) :
    Tendsto (radialShellFlux r F) (𝓝 (0 : ℝ)) (𝓝 (radialFlux F r)) := by
  have h₀ : radialShellFlux r F 0 = radialFlux F r := by
    have hR (t : ℝ) : shellRadius r 0 t = r := by
      simp only [shellRadius, zero_mul, add_zero, Real.sqrt_sq_eq_abs,
        abs_of_pos hr]
    unfold radialShellFlux
    simp_rw [hR]
    rw [integral_mul_const, shellKernel_mass, one_mul]
  rw [← h₀]
  exact (radialShellFlux_continuous r F hF).continuousAt

/-- The one-sided physical shell limit is a consequence of the proved
two-sided limit, with the same literal field and actual surface measure. -/
theorem actual_positive_radial_shell_limit (r : ℝ) (hr : 0 < r)
    (F : Space → Space) (hF : Continuous F) :
    Tendsto (radialShellFlux r F) (𝓝[>] (0 : ℝ)) (𝓝 (radialFlux F r)) :=
  (actual_radial_shell_limit r hr F hF).mono_left nhdsWithin_le_nhds

/-- Exact radial substitution for the ambient cutoff-gradient shell term.
It includes the factor 2R/δ that comes from differentiating squared radius.
In particular, no singular or radius-dependent normalization is discarded.
This is an equality at every positive δ, before the boundary limit. -/
theorem radial_shell_substitution (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (Φ : ℝ → ℝ) (hΦ : Continuous Φ) :
    (∫ R in r..Real.sqrt (r ^ 2 + δ),
      (2 * R / δ) * shellKernel ((R ^ 2 - r ^ 2) / δ) * Φ R) =
        ∫ t in Icc (0 : ℝ) 1, shellKernel t * Φ (shellRadius r δ t) := by
  let q : ℝ → ℝ := shellRadius r δ
  let q' : ℝ → ℝ := fun t => δ / (2 * q t)
  let g : ℝ → ℝ := fun R =>
    (2 * R / δ) * shellKernel ((R ^ 2 - r ^ 2) / δ) * Φ R
  have hp (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : 0 < r ^ 2 + δ * t := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hh := mul_nonneg hδ.le ht.1
    nlinarith [sq_pos_of_pos hr]
  have hq (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt q (q' t) t := by
    have hd : HasDerivAt (fun a : ℝ => r ^ 2 + δ * a) δ t := by
      simpa only [Pi.add_apply,id_eq,zero_add,mul_one] using
        (hasDerivAt_const t (r ^ 2)).add ((hasDerivAt_id t).const_mul δ)
    exact hd.sqrt (hp t ht).ne'
  have hq' : ContinuousOn q' (uIcc (0 : ℝ) 1) := by
    apply continuousOn_const.div
      (continuousOn_const.mul (by unfold q shellRadius; fun_prop))
    intro t ht
    exact mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hp t ht)).ne'
  have hg : Continuous g := by
    have hk : Continuous shellKernel := shellKernel_continuous
    exact (((continuous_const.mul continuous_id).div_const δ).mul
      (hk.comp (((continuous_id.pow 2).sub continuous_const).div_const δ))).mul
        hΦ
  have hc := intervalIntegral.integral_comp_mul_deriv hq hq' hg
  have hq0 : q 0 = r := by
    simp only [q, shellRadius, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  have hq1 : q 1 = Real.sqrt (r ^ 2 + δ) := by simp only [q, shellRadius, mul_one]
  rw [hq0, hq1] at hc
  calc
    (∫ R in r..Real.sqrt (r ^ 2 + δ), g R) =
        ∫ t in (0 : ℝ)..1, (g ∘ q) t * q' t := hc.symm
    _ = ∫ t in (0 : ℝ)..1, shellKernel t * Φ (q t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have hqn : q t ≠ 0 := (Real.sqrt_pos.2 (hp t ht)).ne'
      have hqs : (q t) ^ 2 = r ^ 2 + δ * t := Real.sq_sqrt (hp t ht).le
      have htq : ((q t) ^ 2 - r ^ 2) / δ = t := by
        rw [hqs]
        field_simp [hδ.ne']
        <;> ring
      dsimp only [Function.comp_def, g, q']
      rw [htq]
      field_simp [hδ.ne', hqn]
      <;> ring
    _ = ∫ t in Icc (0 : ℝ) 1, shellKernel t * Φ (shellRadius r δ t) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_set Ioc_ae_eq_Icc

theorem actual_radial_shell_substitution (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (F : Space → Space) (hF : Continuous F) :
    (∫ R in r..Real.sqrt (r ^ 2 + δ),
      (2 * R / δ) * shellKernel ((R ^ 2 - r ^ 2) / δ) * radialFlux F R) =
        radialShellFlux r F δ :=
  radial_shell_substitution r δ hr hδ (radialFlux F) (radialFlux_continuous F hF)

private theorem shell_integral_swap (r δ : ℝ) (F : Space → Space) (hF : Continuous F) :
    (∫ n : Sphere, (∫ t in Icc (0 : ℝ) 1,
      shellKernel t * (shellRadius r δ t) ^ 2 *
        inner ℝ (F (shellRadius r δ t • (n : Space))) (n : Space))
      ∂C2GlobalSphereVolume.surface) = radialShellFlux r F δ := by
  let b : Sphere × ℝ → ℝ := fun p => shellKernel p.2 * (shellRadius r δ p.2) ^ 2 *
    inner ℝ (F (shellRadius r δ p.2 • (p.1 : Space))) (p.1 : Space)
  have hb : Continuous b := by
    have hR : Continuous (fun p : Sphere × ℝ => shellRadius r δ p.2) := by
      unfold shellRadius
      fun_prop
    exact ((shellKernel_continuous.comp continuous_snd).mul (hR.pow 2)).mul
      ((hF.comp (hR.smul (continuous_subtype_val.comp continuous_fst))).inner
        (continuous_subtype_val.comp continuous_fst))
  have hi : IntegrableOn b (univ ×ˢ Icc (0 : ℝ) 1)
      (C2GlobalSphereVolume.surface.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_univ.prod isCompact_Icc) hb.continuousOn
  have hip : Integrable b (C2GlobalSphereVolume.surface.prod
      (volume.restrict (Icc (0 : ℝ) 1))) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hi
  rw [integral_integral_swap hip]
  unfold radialShellFlux radialFlux
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun n => by simp only [b]; ring)

/-- The literal ambient cutoff-gradient integral equals the actual fixed
domain shell integral. Polar transport, radial support, the exact squared
radius substitution, and compact-domain Fubini are all used in the proof;
no boundary flux or Green identity is supplied as a premise. -/
theorem actual_ambient_to_shell (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (F : Space → Space) (hF : Continuous F) :
    (∫ x : Space, (2 / δ) * shellKernel ((‖x‖ ^ 2 - r ^ 2) / δ) *
      inner ℝ x (F x)) = radialShellFlux r F δ := by
  let b := Real.sqrt (r ^ 2 + δ)
  have hbpos : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hbsq : b ^ 2 = r ^ 2 + δ := Real.sq_sqrt (by positivity)
  have hrb : r ≤ b := by nlinarith
  rw [actual_polar_iterated _ (actual_cutoff_gradient_integrable r δ hδ F hF)]
  calc
    (∫ n : Sphere, (∫ R in Ioi (0 : ℝ),
      R ^ 2 * ((2 / δ) * shellKernel ((‖R • (n : Space)‖ ^ 2 - r ^ 2) / δ) *
        inner ℝ (R • (n : Space)) (F (R • (n : Space)))))
        ∂C2GlobalSphereVolume.surface) =
      ∫ n : Sphere, (∫ t in Icc (0 : ℝ) 1,
        shellKernel t * (shellRadius r δ t) ^ 2 *
          inner ℝ (F (shellRadius r δ t • (n : Space))) (n : Space))
        ∂C2GlobalSphereVolume.surface := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro n
      have hn : ‖(n : Space)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using n.property
      let Φ : ℝ → ℝ := fun R => R ^ 2 * inner ℝ (F (R • (n : Space))) (n : Space)
      let g : ℝ → ℝ := fun R => (2 * R / δ) *
        shellKernel ((R ^ 2 - r ^ 2) / δ) * Φ R
      have hΦ : Continuous Φ := (continuous_id.pow 2).mul
        ((hF.comp (continuous_id.smul continuous_const)).inner continuous_const)
      have hfirst : (∫ R in Ioi (0 : ℝ),
          R ^ 2 * ((2 / δ) * shellKernel ((‖R • (n : Space)‖ ^ 2 - r ^ 2) / δ) *
            inner ℝ (R • (n : Space)) (F (R • (n : Space))))) =
          ∫ R in Ioi (0 : ℝ), g R := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro R hR
        simp only [g, Φ, norm_smul, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ)<R from hR), hn, mul_one,
          inner_smul_left,real_inner_comm,starRingEnd_apply,star_trivial]
        ring
      dsimp only
      rw [hfirst]
      have hsupport : (∫ R in Ioi (0 : ℝ), g R) = ∫ R in Icc r b, g R := by
        apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
          (fun R hR => lt_of_lt_of_le hr hR.1)
        intro R hR
        rcases not_and_or.mp hR.2 with hlow | hhigh
        · have hq : (R ^ 2 - r ^ 2) / δ ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg _ hδ.le
            have hl : R < r := lt_of_not_ge hlow
            have hRpos : (0 : ℝ) < R := hR.1
            nlinarith [hRpos]
          simp only [g, shellKernel_zero_left hq, mul_zero, zero_mul]
        · have hq : 1 ≤ (R ^ 2 - r ^ 2) / δ := by
            apply (le_div_iff₀ hδ).2
            have hh : b < R := lt_of_not_ge hhigh
            nlinarith [hbsq, hbpos]
          simp only [g, shellKernel_zero_right hq, mul_zero, zero_mul]
      rw [hsupport]
      have hinterval : (∫ R in Icc r b, g R) = ∫ R in r..b, g R := by
        rw [intervalIntegral.integral_of_le hrb]
        exact (setIntegral_congr_set Ioc_ae_eq_Icc).symm
      rw [hinterval]
      simpa only [b,g,Φ,mul_assoc] using radial_shell_substitution r δ hr hδ Φ hΦ
    _ = radialShellFlux r F δ := shell_integral_swap r δ F hF

/-- Actual curved-boundary flux theorem, constructed from the checked box
law and the literal cutoff/polar/shell arguments above. It holds for EVERY
C1 spatial vector field. There is no flux, surface or target identity in
its hypotheses. -/
theorem actual_ball_flux (r : ℝ) (hr : 0 < r)
    (F : Space → Space) (hF : ContDiff ℝ 1 F) :
    (∫ x in Metric.closedBall (0 : Space) r, spatialDivergence F x) =
      radialFlux F r := by
  let δ : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1)
  have hδpos (N : ℕ) : 0 < δ N := by dsimp [δ]; positivity
  have hδle (N : ℕ) : δ N ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hδlim : Tendsto δ atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  let D := Metric.closedBall (0 : Space) (Real.sqrt (r ^ 2 + 1))
  let B := Metric.closedBall (0 : Space) r
  let bound : Space → ℝ := D.indicator (fun x => ‖spatialDivergence F x‖)
  have hdiv := spatialDivergence_continuous F hF
  have hi : Integrable bound := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hdiv.norm.continuousOn
  have hmeas (N : ℕ) : AEStronglyMeasurable
      (fun x : Space => radialCutoff r (δ N) x * spatialDivergence F x) volume :=
    (((radialCutoff_smooth r (δ N)).continuous).mul hdiv).aestronglyMeasurable
  have hbound (N : ℕ) : ∀ᵐ x : Space, ‖radialCutoff r (δ N) x *
      spatialDivergence F x‖ ≤ bound x := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ D
    · simp only [bound, Set.indicator_of_mem hx, norm_mul]
      have hχ₀ : 0 ≤ radialCutoff r (δ N) x :=
        sub_nonneg.mpr (Real.smoothTransition.le_one _)
      have hχ₁ : radialCutoff r (δ N) x ≤ 1 :=
        sub_le_self _ (Real.smoothTransition.nonneg _)
      have hχ : ‖radialCutoff r (δ N) x‖ ≤ 1 := by
        rwa [Real.norm_eq_abs, abs_of_nonneg hχ₀]
      exact (mul_le_mul_of_nonneg_right hχ (norm_nonneg _)).trans_eq (one_mul _)
    · simp only [bound, Set.indicator_of_notMem hx]
      have hnorm : Real.sqrt (r ^ 2 + 1) < ‖x‖ := by
        simpa only [D, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      have hh : r ^ 2 + δ N ≤ ‖x‖ ^ 2 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r ^ 2 + 1),
          Real.sqrt_nonneg (r ^ 2 + 1), hδle N]
      rw [radialCutoff_outer r (δ N) (hδpos N) x hh, zero_mul, norm_zero]
  have hlim : ∀ᵐ x : Space, Tendsto
      (fun N => radialCutoff r (δ N) x * spatialDivergence F x) atTop
        (𝓝 (B.indicator (spatialDivergence F) x)) := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ B
    · have hh : ‖x‖ ^ 2 ≤ r ^ 2 := by
        have hn : ‖x‖ ≤ r := by simpa only [B, Metric.mem_closedBall, dist_zero_right] using hx
        nlinarith [norm_nonneg x]
      apply tendsto_const_nhds.congr'
      filter_upwards [] with N
      rw [radialCutoff_inner r (δ N) (hδpos N) x hh, one_mul, Set.indicator_of_mem hx]
    · have hh : 0 < ‖x‖ ^ 2 - r ^ 2 := by
        have hn : r < ‖x‖ := by simpa only [B, Metric.mem_closedBall, dist_zero_right, not_le] using hx
        nlinarith [norm_nonneg x]
      have hev : ∀ᶠ N in atTop, δ N < ‖x‖ ^ 2 - r ^ 2 := hδlim.eventually (gt_mem_nhds hh)
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with N hN
      rw [radialCutoff_outer r (δ N) (hδpos N) x (by linarith),
        zero_mul, Set.indicator_of_notMem hx]
  have hleft := tendsto_integral_of_dominated_convergence bound hmeas hi hbound hlim
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet] at hleft
  have hright := (actual_radial_shell_limit r hr F hF.continuous).comp hδlim
  apply tendsto_nhds_unique_of_eventuallyEq hleft hright
  apply Filter.Eventually.of_forall
  intro N
  exact (actual_cutoff_divergence_balance r (δ N) (hδpos N) F hF).trans
    (actual_ambient_to_shell r (δ N) hr (hδpos N) F hF.continuous)

def sphericalMean (f : Space → ℝ) (R : ℝ) : ℝ :=
  ∫ n : Sphere, f (R • (n : Space)) ∂C2GlobalSphereVolume.surface

theorem sphericalMean_continuous (f : Space → ℝ) (hf : Continuous f) :
    Continuous (sphericalMean f) := by
  have hc : Continuous (fun p : ℝ × Sphere => f (p.1 • (p.2 : Space))) :=
    hf.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  simpa only [sphericalMean, setIntegral_univ] using
    (continuous_parametric_integral_of_continuous
      (μ := C2GlobalSphereVolume.surface) hc isCompact_univ)

/-- Actual polar ball integral for every continuous scalar field. The
indicator is used only to restrict ambient measure; the boundary measure
continues to be the earned round surface measure. -/
theorem actual_ball_integral_polar (f : Space → ℝ) (hf : Continuous f)
    (r : ℝ) (hr : 0 < r) :
    (∫ x in Metric.closedBall (0 : Space) r, f x) =
      ∫ R in (0 : ℝ)..r, R ^ 2 * sphericalMean f R := by
  let B := Metric.closedBall (0 : Space) r
  have hi : Integrable (B.indicator f) := by
    rw [integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hf.continuousOn
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
    actual_polar_iterated _ hi]
  have hinner (n : Sphere) :
      (∫ R in Ioi (0 : ℝ), R ^ 2 * B.indicator f (R • (n : Space))) =
        ∫ R in Icc (0 : ℝ) r, R ^ 2 * f (R • (n : Space)) := by
    have hn : ‖(n : Space)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using n.property
    have he : (∫ R in Ioi (0 : ℝ), R ^ 2 * B.indicator f (R • (n : Space))) =
        ∫ R in Ioi (0 : ℝ), (Iic r).indicator
          (fun R => R ^ 2 * f (R • (n : Space))) R := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro R hR
      have hm : R • (n : Space) ∈ B ↔ R ≤ r := by
        simp only [B, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_pos (show (0 : ℝ)<R from hR), hn, mul_one]
      by_cases hh : R ≤ r
      · simp [Set.indicator,hm,hh]
      · simp [Set.indicator,hm,hh]
    rw [he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hset : Iic r ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) r := by ext R; simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]; tauto
    rw [hset]
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  simp_rw [hinner]
  let b : Sphere × ℝ → ℝ := fun p => p.2 ^ 2 * f (p.2 • (p.1 : Space))
  have hb : Continuous b := (continuous_snd.pow 2).mul
    (hf.comp (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)))
  have hip : Integrable b (C2GlobalSphereVolume.surface.prod
      (volume.restrict (Icc (0 : ℝ) r))) := by
    have h := ContinuousOn.integrableOn_compact
      (isCompact_univ.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) r)))
      (μ := C2GlobalSphereVolume.surface.prod volume) hb.continuousOn
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using h
  rw [integral_integral_swap hip]
  calc
    (∫ R in Icc (0 : ℝ) r, ∫ n : Sphere, b (n,R)
        ∂C2GlobalSphereVolume.surface) =
        ∫ R in Icc (0 : ℝ) r, R ^ 2 * sphericalMean f R := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro R hR
      dsimp only [b,sphericalMean]
      exact integral_const_mul _ _
    _ = _ := by
      rw [intervalIntegral.integral_of_le hr.le]
      exact (setIntegral_congr_set Ioc_ae_eq_Icc).symm

/-- Radius differentiation is earned from actual polar transport and the
one-dimensional FTC. It differentiates no spatial derivative of f. -/
theorem actual_ball_integral_radius_derivative (f : Space → ℝ) (hf : Continuous f)
    (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun R => ∫ x in Metric.closedBall (0 : Space) R, f x)
      (r ^ 2 * sphericalMean f r) r := by
  have hc := (continuous_id.pow 2).mul (sphericalMean_continuous f hf)
  have hd := (hc.integral_hasStrictDerivAt (0 : ℝ) r).hasDerivAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with R hR
  simpa only [Pi.mul_apply,id_eq] using actual_ball_integral_polar f hf R hR

theorem radialFlux_hasDerivAt (F : Space → Space) (hF : ContDiff ℝ 1 F) (r : ℝ) :
    HasDerivAt (radialFlux F)
      (2 * r * (∫ n : Sphere, inner ℝ (F (r • (n : Space))) (n : Space)
        ∂C2GlobalSphereVolume.surface) +
        r ^ 2 * (∫ n : Sphere, inner ℝ
          (fderiv ℝ F (r • (n : Space)) (n : Space)) (n : Space)
          ∂C2GlobalSphereVolume.surface)) r := by
  let J : ℝ → Sphere → ℝ := fun R n => inner ℝ (F (R • (n : Space))) (n : Space)
  let D : ℝ → Sphere → ℝ := fun R n => inner ℝ
    (fderiv ℝ F (R • (n : Space)) (n : Space)) (n : Space)
  have hJ : Continuous J.uncurry :=
    (hF.continuous.comp (continuous_fst.smul
      (continuous_subtype_val.comp continuous_snd))).inner
        (continuous_subtype_val.comp continuous_snd)
  have hD : Continuous D.uncurry :=
    (((hF.continuous_fderiv (by norm_num)).comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).clm_apply
      (continuous_subtype_val.comp continuous_snd)).inner
        (continuous_subtype_val.comp continuous_snd)
  have hd (R : ℝ) (n : Sphere) : HasDerivAt (fun a => J a n) (D R n) R := by
    have hl : HasDerivAt (fun a : ℝ => a • (n : Space)) (n : Space) R :=
      by simpa only [id_eq,one_smul] using (hasDerivAt_id R).smul_const (n : Space)
    have hf := (hF.differentiable_one (R • (n : Space))).hasFDerivAt.comp_hasDerivAt R hl
    simpa only [J,D,Function.comp_def,inner_zero_right,add_zero,zero_add] using hf.inner ℝ (hasDerivAt_const R (n : Space))
  obtain ⟨M,hM⟩ := ((isCompact_Icc : IsCompact (Icc (r-1) (r+1))).prod
    (isCompact_univ : IsCompact (univ : Set Sphere))).bddAbove_image hD.norm.continuousOn
  have hm : ∀ᶠ R in 𝓝 r, AEStronglyMeasurable (J R) C2GlobalSphereVolume.surface := by
    exact Filter.Eventually.of_forall (fun R =>
      (hJ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  have hi : Integrable (J r) C2GlobalSphereVolume.surface :=
    (hJ.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdm : AEStronglyMeasurable (D r) C2GlobalSphereVolume.surface :=
    (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hb : ∀ᵐ n : Sphere ∂C2GlobalSphereVolume.surface,
      ∀ R ∈ Metric.ball r 1, ‖D R n‖ ≤ max 0 M := by
    apply Filter.Eventually.of_forall
    intro n R hR
    have hRI : R ∈ Icc (r-1) (r+1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hR
      constructor <;> linarith [hR.1,hR.2]
    exact (hM ⟨(R,n),⟨hRI,mem_univ _⟩,rfl⟩).trans (le_max_right _ _)
  have hda : ∀ᵐ n : Sphere ∂C2GlobalSphereVolume.surface,
      ∀ R ∈ Metric.ball r 1, HasDerivAt (fun a => J a n) (D R n) R :=
    Filter.Eventually.of_forall (fun n R hR => hd R n)
  have hdint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := J) (F' := D) (bound := fun _ : Sphere => max 0 M)
    (μ := C2GlobalSphereVolume.surface) (Metric.ball_mem_nhds r (by norm_num))
      hm hi hdm hb (integrable_const _) hda).2
  have hp := ((hasDerivAt_id r).pow 2).mul hdint
  simpa only [radialFlux, J, D, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    mul_one] using hp

/-- The integrated moving-sphere shape identity. It is earned by radius
differentiation of the actual ball flux law. V needs only C1; its second
spatial derivatives never occur. -/
theorem actual_sphere_shape_cancellation (V : Space → Space) (hV : ContDiff ℝ 1 V)
    (r : ℝ) (hr : 0 < r) :
    r ^ 2 * (∫ n : Sphere,
      spatialDivergence V (r • (n : Space)) -
        inner ℝ (fderiv ℝ V (r • (n : Space)) (n : Space)) (n : Space)
      ∂C2GlobalSphereVolume.surface) = (2 / r) * radialFlux V r := by
  have hleft := actual_ball_integral_radius_derivative
    (spatialDivergence V) (spatialDivergence_continuous V hV) r hr
  have heq : (fun R => ∫ x in Metric.closedBall (0 : Space) R, spatialDivergence V x)
      =ᶠ[𝓝 r] radialFlux V := by
    filter_upwards [Ioi_mem_nhds hr] with R hR
    exact actual_ball_flux R hR V hV
  have he := (hleft.congr_of_eventuallyEq heq.symm).unique (radialFlux_hasDerivAt V hV r)
  have hi₁ : Integrable (fun n : Sphere => spatialDivergence V (r • (n : Space)))
      C2GlobalSphereVolume.surface :=
    ((spatialDivergence_continuous V hV).comp
      (continuous_const.smul continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun n : Sphere => inner ℝ
      (fderiv ℝ V (r • (n : Space)) (n : Space)) (n : Space))
      C2GlobalSphereVolume.surface :=
    ((((hV.continuous_fderiv (by norm_num)).comp
      (continuous_const.smul continuous_subtype_val)).clm_apply continuous_subtype_val).inner
      continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi₁ hi₂]
  unfold sphericalMean at he
  unfold radialFlux
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hr.ne').2
  linear_combination r * he

def spatialPartial (f : Space → ℝ) (x : Space) (i : Fin 3) : ℝ :=
  fderiv ℝ f x (spatialBasis i)

theorem partial_sum {ι : Type*} [Fintype ι] (f : ι → Space → ℝ)
    (x : Space) (i : Fin 3) (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    spatialPartial (fun y => ∑ j, f j y) x i = ∑ j, spatialPartial (f j) x i := by
  unfold spatialPartial
  rw [fderiv_fun_sum (fun j hj => hf j)]
  simp

theorem partial_sub (f g : Space → ℝ) (x : Space) (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialPartial (fun y => f y - g y) x i =
      spatialPartial f x i - spatialPartial g x i := by
  unfold spatialPartial
  rw [fderiv_fun_sub hf hg]
  rfl

private theorem partial_add (f g : Space → ℝ) (x : Space) (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialPartial (fun y => f y + g y) x i =
      spatialPartial f x i + spatialPartial g x i := by
  unfold spatialPartial
  rw [fderiv_fun_add hf hg]
  rfl

private theorem partial_mul (f g : Space → ℝ) (x : Space) (i : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spatialPartial (fun y => f y * g y) x i =
      spatialPartial f x i * g x + f x * spatialPartial g x i := by
  unfold spatialPartial
  rw [fderiv_fun_mul hf hg]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem partial_div (f : Space → ℝ) (x : Space) (i : Fin 3) (r : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    spatialPartial (fun y => f y / r) x i = spatialPartial f x i / r := by
  unfold spatialPartial
  simp only [div_eq_mul_inv]
  rw [fderiv_mul_const hf]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem partial_coordinate (x : Space) (i j : Fin 3) :
    spatialPartial (fun y : Space => y j) x i = if i=j then 1 else 0 := by
  have hd := (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) j).hasFDerivAt (x:=x)
  change (fderiv ℝ (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) j) x) (spatialBasis i) = _
  rw [hd.fderiv]
  simp [spatialBasis,PiLp.proj,PiLp.projₗ,Pi.single_apply,eq_comm]

theorem vector_partial (F : Space → Space) (hF : ContDiff ℝ 1 F)
    (x : Space) (i j : Fin 3) :
    spatialPartial (fun y => F y i) x j = fderiv ℝ F x (spatialBasis j) i := by
  have hd := (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x
    (hF.differentiable_one x).hasFDerivAt
  change (fderiv ℝ ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i) ∘ F) x) (spatialBasis j) = _
  rw [hd.fderiv]
  rfl

theorem divergence_partials (F : Space → Space) (hF : ContDiff ℝ 1 F) (x : Space) :
    spatialDivergence F x = ∑ i : Fin 3, spatialPartial (fun y => F y i) x i := by
  apply Finset.sum_congr rfl
  intro i hi
  exact (vector_partial F hF x i i).symm

def tensorTrace (h : Space → Matrix (Fin 3) (Fin 3) ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, h x i i

def constraintField (h : Space → Matrix (Fin 3) (Fin 3) ℝ) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 3,
    (spatialPartial (fun y => h y i j) x j - spatialPartial (fun y => h y j j) x i))

def ckWeight (r : ℝ) (x : Space) : ℝ := (r ^ 2 - ‖x‖ ^ 2) / (2*r)

def greenField (h : Space → Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => ckWeight r x * constraintField h x i +
    ((∑ j : Fin 3, h x i j * x j) - tensorTrace h x * x i) / r)

theorem constraintField_C1 (h : Space → Matrix (Fin 3) (Fin 3) ℝ)
    (hh : ∀ i j, ContDiff ℝ 2 (fun x => h x i j)) : ContDiff ℝ 1 (constraintField h) := by
  apply (contDiff_piLp 2).2
  intro i
  change ContDiff ℝ 1 (fun x : Space => ∑ j : Fin 3,
    (spatialPartial (fun y => h y i j) x j-spatialPartial (fun y => h y j j) x i))
  apply ContDiff.sum
  intro j hj
  exact (((hh i j).fderiv_right (by norm_num)).clm_apply contDiff_const).sub
    (((hh j j).fderiv_right (by norm_num)).clm_apply contDiff_const)

theorem greenField_C1 (h : Space → Matrix (Fin 3) (Fin 3) ℝ)
    (hh : ∀ i j, ContDiff ℝ 2 (fun x => h x i j)) (r : ℝ) :
    ContDiff ℝ 1 (greenField h r) := by
  have hb := constraintField_C1 h hh
  have hw : ContDiff ℝ 1 (ckWeight r) :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const (2*r)
  have ht : ContDiff ℝ 1 (tensorTrace h) := by
    apply ContDiff.sum
    intro i hi
    exact (hh i i).of_le (by norm_num)
  apply (contDiff_piLp 2).2
  intro i
  apply (hw.mul ((contDiff_piLp 2).1 hb i)).add
  apply ContDiff.div_const
  apply ContDiff.sub
  · apply ContDiff.sum
    intro j hj
    exact ((hh i j).of_le (by norm_num)).mul
      (contDiff_piLp_apply 2 (𝕜:=ℝ) (i:=j))
  · exact ht.mul (contDiff_piLp_apply 2 (𝕜:=ℝ) (i:=i))

private theorem partial_weight (r : ℝ) (x : Space) (i : Fin 3) :
    spatialPartial (ckWeight r) x i = -(x i / r) := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hd := ((hasFDerivAt_const (r^2) x).sub hn).mul_const ((2*r)⁻¹)
  change fderiv ℝ (fun y : Space => (r^2-‖y‖^2)*(2*r)⁻¹) x (spatialBasis i) = -(x i/r)
  have hd' : HasFDerivAt (fun y : Space => (r^2-‖y‖^2)*(2*r)⁻¹)
      ((2*r)⁻¹ • ((0 : Space →L[ℝ] ℝ)-(2 : ℝ) • (innerSL ℝ) x)) x := by
    simpa only [Pi.sub_apply,two_nsmul,two_smul] using hd
  have hi : inner ℝ x (spatialBasis i) = x i := by
    change inner ℝ (WithLp.toLp 2 (WithLp.ofLp x))
      (WithLp.toLp 2 (Pi.single i 1)) = x i
    rw [EuclideanSpace.inner_toLp_toLp]
    simp [dotProduct,Pi.single_apply]
  rw [hd'.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply,
    hi]
  simp only [mul_inv_rev,div_eq_mul_inv]
  ring

/-- The independent pointwise Green law on arbitrary smooth symmetric h.
The shape field does not occur and no curvature of an embedding jet is
differentiated. This law is composed with actual ball flux below. -/
theorem actual_green_divergence (h : Space → Matrix (Fin 3) (Fin 3) ℝ)
    (hh : ∀ i j, ContDiff ℝ 2 (fun x => h x i j))
    (hsym : ∀ x i j, h x i j = h x j i) (r : ℝ) (x : Space) :
    spatialDivergence (greenField h r) x =
      ckWeight r x * spatialDivergence (constraintField h) x -
        (2/r) * tensorTrace h x := by
  have hb := constraintField_C1 h hh
  have hq := greenField_C1 h hh r
  have hw : DifferentiableAt ℝ (ckWeight r) x :=
    (((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const (2*r) :
      ContDiff ℝ 1 (ckWeight r)).differentiable_one x)
  have hd (i j : Fin 3) := ((hh i j).differentiable (by norm_num) x)
  have ht : DifferentiableAt ℝ (tensorTrace h) x :=
    by simpa only [tensorTrace] using DifferentiableAt.fun_sum (u:=Finset.univ) (fun i hi => hd i i)
  have hc (i : Fin 3) : DifferentiableAt ℝ (fun y : Space => y i) x :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).differentiableAt
  have hbd (i : Fin 3) : DifferentiableAt ℝ (fun y => constraintField h y i) x :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).differentiableAt.comp x
      (hb.differentiable_one x)
  have hpartial (i : Fin 3) : spatialPartial (fun y => greenField h r y i) x i =
      -(x i / r) * constraintField h x i +
        ckWeight r x * spatialPartial (fun y => constraintField h y i) x i +
      ((∑ j : Fin 3, (spatialPartial (fun y => h y i j) x i * x j +
          h x i j * (if i=j then 1 else 0))) -
        ((∑ j : Fin 3, spatialPartial (fun y => h y j j) x i) * x i +
          tensorTrace h x)) / r := by
    have hsum : DifferentiableAt ℝ
        (fun y : Space => ∑ j : Fin 3, h y i j*y j) x :=
      DifferentiableAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
        (fun j _ => (hd i j).fun_mul (hc j))
    have hprod : DifferentiableAt ℝ (fun y : Space => tensorTrace h y*y i) x :=
      ht.fun_mul (hc i)
    have hnum : DifferentiableAt ℝ
        (fun y : Space => (∑ j : Fin 3, h y i j*y j)-tensorTrace h y*y i) x :=
      hsum.fun_sub hprod
    have hnumdiv : DifferentiableAt ℝ
        (fun y : Space => ((∑ j : Fin 3,h y i j*y j)-tensorTrace h y*y i)/r) x := by
      simpa only [div_eq_mul_inv] using hnum.mul_const r⁻¹
    change spatialPartial (fun y : Space => ckWeight r y*constraintField h y i +
      ((∑ j : Fin 3, h y i j*y j)-tensorTrace h y*y i)/r) x i = _
    rw [partial_add
      (fun y : Space => ckWeight r y*constraintField h y i)
      (fun y : Space => ((∑ j : Fin 3, h y i j*y j)-tensorTrace h y*y i)/r)
      x i (hw.fun_mul (hbd i)) hnumdiv,
      partial_mul (ckWeight r) (fun y => constraintField h y i) x i hw (hbd i),
      partial_weight,
      partial_div (fun y : Space => (∑ j : Fin 3,h y i j*y j)-tensorTrace h y*y i)
        x i r hnum,
      partial_sub (fun y : Space => ∑ j : Fin 3,h y i j*y j)
        (fun y : Space => tensorTrace h y*y i) x i hsum hprod,
      partial_sum (fun j : Fin 3 => fun y : Space => h y i j*y j)
        x i (fun j => (hd i j).fun_mul (hc j)),
      partial_mul (tensorTrace h) (fun y : Space => y i) x i ht (hc i)]
    have htrace := partial_sum (fun j : Fin 3 => fun y : Space => h y j j)
      x i (fun j => hd j j)
    change spatialPartial (tensorTrace h) x i = _ at htrace
    rw [htrace,partial_coordinate]
    all_goals simp_rw [partial_mul _ _ x i (hd i _) (hc _),partial_coordinate]
    all_goals simp [tensorTrace]
  have hdsym (i j k : Fin 3) : spatialPartial (fun y => h y i j) x k =
      spatialPartial (fun y => h y j i) x k := by
    congr 2
    funext y
    exact hsym y i j
  rw [divergence_partials _ hq, divergence_partials _ hb]
  simp_rw [hpartial]
  simp only [constraintField,tensorTrace, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero, Fin.isValue, ite_true, ite_false, mul_one, mul_zero, add_zero,
    Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  simp only [hdsym 1 0 0,hdsym 1 0 1,hdsym 1 0 2,
    hdsym 2 0 0,hdsym 2 0 1,hdsym 2 0 2,
    hdsym 2 1 0,hdsym 2 1 1,hdsym 2 1 2]
  norm_num [show (0 : Fin 3) ≠ 1 by decide,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide,show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem actual_green_boundary (h : Space → Matrix (Fin 3) (Fin 3) ℝ)
    (r : ℝ) (hr : 0 < r) :
    radialFlux (greenField h r) r = r ^ 2 *
      (∫ n : Sphere, Matrix.toBilin' (h (r • (n : Space)))
        (fun i => (n : Space) i) (fun i => (n : Space) i) -
          tensorTrace h (r • (n : Space)) ∂C2GlobalSphereVolume.surface) := by
  unfold radialFlux
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro n
  have hn : ‖(n : Space)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using n.property
  have hns : (n : Space) 0 ^ 2 + (n : Space) 1 ^ 2 + (n : Space) 2 ^ 2 = 1 := by
    have hs := EuclideanSpace.norm_sq_eq (n : Space)
    simp only [hn,one_pow,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
      Real.norm_eq_abs,sq_abs] at hs
    simpa only [add_assoc] using hs.symm
  have hnorm : ‖r • (n : Space)‖ ^ 2 = r ^ 2 := by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hn, mul_one]
  simp only [greenField, ckWeight, hnorm, sub_self, zero_div, zero_mul,
    PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply,star_trivial, PiLp.smul_apply,
    smul_eq_mul, Matrix.toBilin'_apply, tensorTrace,
    Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  simp only [Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
  field_simp [hr.ne']
  linear_combination -(h (r • (n : Space)) 0 0 + h (r • (n : Space)) 1 1 +
    h (r • (n : Space)) 2 2) * hns

/-- Exact-in-radius weighted Green law on arbitrary smooth symmetric h,
earned by the actual ball-flux theorem. No source, gauge, Einstein equation,
area derivative or Green equality appears as a premise. -/
theorem actual_weighted_green (h : Space → Matrix (Fin 3) (Fin 3) ℝ)
    (hh : ∀ i j, ContDiff ℝ 2 (fun x => h x i j))
    (hsym : ∀ x i j, h x i j = h x j i) (r : ℝ) (hr : 0 < r) :
    (∫ x in Metric.closedBall (0 : Space) r,
      ckWeight r x * spatialDivergence (constraintField h) x) =
      r ^ 2 * (∫ n : Sphere,
        Matrix.toBilin' (h (r • (n : Space)))
          (fun i => (n : Space) i) (fun i => (n : Space) i) -
            tensorTrace h (r • (n : Space)) ∂C2GlobalSphereVolume.surface) +
      (2/r) * (∫ x in Metric.closedBall (0 : Space) r, tensorTrace h x) := by
  have hflux := actual_ball_flux r hr (greenField h r) (greenField_C1 h hh r)
  have hb := constraintField_C1 h hh
  have ht : Continuous (tensorTrace h) := by
    apply continuous_finset_sum
    intro i hi
    exact (hh i i).continuous
  have hw : Continuous (ckWeight r) := by unfold ckWeight; fun_prop
  have hi₁ : IntegrableOn
      (fun x => ckWeight r x * spatialDivergence (constraintField h) x)
      (Metric.closedBall (0 : Space) r) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (hw.mul (spatialDivergence_continuous _ hb)).continuousOn
  have hi₂ : IntegrableOn (fun x => (2/r) * tensorTrace h x)
      (Metric.closedBall (0 : Space) r) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (continuous_const.mul ht).continuousOn
  simp_rw [actual_green_divergence h hh hsym] at hflux
  rw [integral_sub hi₁ hi₂, integral_const_mul, actual_green_boundary h r hr] at hflux
  linarith

/-- Explicit actual surface transport, carried unchanged from its accepted
proof. That proof computes the stereographic tangent Gram coefficient and
the ambient cone Jacobian; total mass 4π alone would not establish this. -/
theorem actual_surface_chart_transport (p : Sphere) :
    MeasurePreserving (C2GlobalSphereVolume.stereo p)
      C2GlobalSphereVolume.angularCoordinateMeasure C2GlobalSphereVolume.surface :=
  C2GlobalSphereVolume.surface_stereo_measurePreserving p

end SixBirdsQGGR.Continuum.P6658
end


-- Pending SAME-packet parent: ROOT must stage/qualify its exact source first.

/-! P6658 direct geometric source construction, continuing the SAME packet.
The cofactor expression below is earned from the actual 2x2 tangent Gram
determinant. It is not an arbitrary area readout or a field assuming Green.
ROOT owns qualification. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory
open scoped BigOperators Topology Matrix

namespace SixBirdsQGGR.Continuum.P6658Geometry

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev V3 := Fin 3 → ℝ
private abbrev rawM3NormedGroup : NormedAddCommGroup M3 :=
  inferInstanceAs (NormedAddCommGroup (Fin 3 → Fin 3 → ℝ))
attribute [local instance] rawM3NormedGroup
private abbrev rawM3NormedSpace : NormedSpace ℝ M3 :=
  inferInstanceAs (NormedSpace ℝ (Fin 3 → Fin 3 → ℝ))
attribute [local instance] rawM3NormedSpace

section CompactDensityIntegral
variable {A Z : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Joint C1 of the actual compact density integral, needed for the volume
implicit function theorem. All domination is earned from the actual C1
integrand and one compact source/region product. -/
theorem compact_density_integral_C1 (ρ : A × Z → ℝ) (hρ : ContDiff ℝ 1 ρ)
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] (D : Set Z) (hD : IsCompact D) :
    ContDiff ℝ 1 (fun a => ∫ z in D, ρ (a,z) ∂μ) := by
  let DF : A × Z → A →L[ℝ] ℝ := fun p =>
    (fderiv ℝ ρ p).comp (ContinuousLinearMap.inl ℝ A Z)
  have hDF : Continuous DF :=
    (hρ.continuous_fderiv (by norm_num)).clm_comp continuous_const
  let L : A → A →L[ℝ] ℝ := fun a => ∫ z in D, DF (a,z) ∂μ
  have hL : Continuous L := continuous_parametric_integral_of_continuous hDF hD
  refine contDiff_one_iff_hasFDerivAt.2 ⟨L,hL,?_⟩
  intro a
  let ν := μ.restrict D
  letI : IsFiniteMeasure ν := ⟨by simpa [ν] using hD.measure_lt_top (μ := μ)⟩
  obtain ⟨M,hM⟩ := ((isCompact_closedBall a 1).prod hD).bddAbove_image hDF.norm.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun a z => ρ (a,z)) (F' := fun a z => DF (a,z))
    (bound := fun _ => max 0 M) (μ := ν) (Metric.ball_mem_nhds a (show (0 : ℝ)<1 by norm_num))
  · exact Filter.Eventually.of_forall (fun a =>
      (hρ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact ContinuousOn.integrableOn_compact hD
      (hρ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  · exact (hDF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    intro b hb
    exact (hM ⟨(b,z),⟨Metric.ball_subset_closedBall hb,hz⟩,rfl⟩).trans
      (le_max_right _ _)
  · exact integrable_const _
  · apply Filter.Eventually.of_forall
    intro z b hb
    exact (hρ.differentiable_one (b,z)).hasFDerivAt.comp b
      (hasFDerivAt_prodMk_left b z)

private theorem compact_density_extension {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (ρ : Y → ℝ) (Ω : Set Y) (hΩ : IsOpen Ω) (hρ : ContDiffOn ℝ 1 ρ Ω)
    (C : Set Y) (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ (b : Y → ℝ) (U : Set Y), IsOpen U ∧ C ⊆ U ∧
      ContDiff ℝ 1 b ∧ EqOn b ρ U := by
  obtain ⟨V,hVo,hCV,hVΩ,hVc⟩ := exists_open_between_and_isCompact_closure hC hΩ hCΩ
  obtain ⟨χ,hχ,hχzero,hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓘(ℝ,Y))
      (s := C) (t := V) (n := (⊤ : ℕ∞)) hC.isClosed
        (by simpa [hVo.interior_eq] using hCV)
  have hχsmooth : ContDiff ℝ 1 (fun y => χ y) := χ.contMDiff.contDiff.of_le (by simp)
  obtain ⟨U,hUo,hCU,hUχ⟩ := eventually_nhdsSet_iff_exists.1 hχ
  let b : Y → ℝ := fun y => χ y * ρ y
  have hb : ContDiff ℝ 1 b := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ closure V
    · exact hχsmooth.contDiffAt.mul (hρ.contDiffAt (hΩ.mem_nhds (hVΩ hy)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
      have hzV : z ∉ V := fun hz' => hz (subset_closure hz')
      simp [b,hχzero z hzV]
  exact ⟨b,U,hUo,hCU,hb,by intro y hy; simp [b,hUχ y hy]⟩

/-- Local version on the actual positive-Gram domain. The extension is used
only in the proof and agrees with the literal density on one source
neighborhood times the entire original compact region. -/
theorem local_compact_density_integral_C1 (ρ : A × Z → ℝ)
    (Ω : Set (A × Z)) (hΩ : IsOpen Ω) (hρ : ContDiffOn ℝ 1 ρ Ω)
    (μ : Measure Z) [IsFiniteMeasureOnCompacts μ] (D : Set Z) (hD : IsCompact D)
    (a : A) (ha : ∀ z ∈ D, (a,z) ∈ Ω) :
    ContDiffAt ℝ 1 (fun b => ∫ z in D, ρ (b,z) ∂μ) a := by
  let C : Set (A × Z) := {a} ×ˢ D
  have hC : IsCompact C := isCompact_singleton.prod hD
  have hCΩ : C ⊆ Ω := by
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    have hb' : b=a := Set.mem_singleton_iff.1 hb
    subst b
    exact ha z hz
  obtain ⟨b,U,hUo,hCU,hb,hbρ⟩ := compact_density_extension ρ Ω hΩ hρ C hC hCΩ
  obtain ⟨I,W,hIo,hWo,haI,hDW,hIWU⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({a} : Set A)) hD hUo hCU
  apply (compact_density_integral_C1 b hb μ D hD).contDiffAt.congr_of_eventuallyEq
  filter_upwards [hIo.mem_nhds (haI (by simp))] with c hc
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
  exact (hbρ (hIWU (show (c,z) ∈ I ×ˢ W from ⟨hc,hDW hz⟩))).symm
end CompactDensityIntegral

abbrev Space := P6658.Space
abbrev Coord := P6614.Coord
abbrev Index := P6614.Index

def spatialJacobian (C : ℝ × Space → Coord) (p : ℝ × Space) (i : Fin 3) : Coord :=
  fderiv ℝ C p (0,P6658.spatialBasis i)

def sourceVelocity (C : ℝ × Space → Coord) (y : Space) : Coord :=
  fderiv ℝ C (0,y) (1,0)

/-- Actual pullback of the actual ambient metric eta+e h(C_e), in the fixed
reference spatial parameter basis. -/
def actualGram (h : Coord → P6614.Tensor) (C : ℝ × Space → Coord)
    (p : ℝ × Space) : M3 := fun i j =>
  Matrix.toBilin' (P6619.family h p.1 (C p))
    (spatialJacobian C p i) (spatialJacobian C p j)

def spatialVelocity (E : Space →L[ℝ] Coord) (C : ℝ × Space → Coord) (y : Space) : Space :=
  WithLp.toLp 2 (fun i => Matrix.toBilin' P6619.eta
    (E (P6658.spatialBasis i)) (sourceVelocity C y))

def referenceSpatialJet (h : Coord → P6614.Tensor) (o : Coord)
    (E : Space →L[ℝ] Coord) (y : Space) : M3 := fun i j =>
  Matrix.toBilin' (h (o + E y)) (E (P6658.spatialBasis i)) (E (P6658.spatialBasis j))

theorem actualGram_C1 (h : Coord → P6614.Tensor)
    (hh : ∀ a b, ContDiff ℝ 1 (fun x => h x a b))
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) (i j : Fin 3) :
    ContDiff ℝ 1 (fun p => actualGram h C p i j) := by
  have hJ : ContDiff ℝ 1 (fderiv ℝ C) := hC.fderiv_right (by norm_num)
  have hc : ContDiff ℝ 1 C := hC.of_le (by norm_num)
  have hj (i : Fin 3) (a : Index) : ContDiff ℝ 1
      (fun p => spatialJacobian C p i a) :=
    (contDiff_apply ℝ ℝ a).comp (hJ.clm_apply (contDiff_const (c := ((0 : ℝ),P6658.spatialBasis i))))
  unfold actualGram
  simp only [Matrix.toBilin'_apply]
  apply ContDiff.sum
  intro a ha
  apply ContDiff.sum
  intro b hb
  have hg : ContDiff ℝ 1 (fun p : ℝ × Space => P6619.family h p.1 (C p) a b) :=
    contDiff_const.add (contDiff_fst.mul ((hh a b).comp hc))
  exact ((hj i a).mul hg).mul (hj j b)

theorem sourceVelocity_C1 (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) :
    ContDiff ℝ 1 (sourceVelocity C) :=
  ((hC.fderiv_right (by norm_num)).comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

theorem spatialVelocity_C1 (E : Space →L[ℝ] Coord)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) :
    ContDiff ℝ 1 (spatialVelocity E C) := by
  have hW := sourceVelocity_C1 C hC
  apply (contDiff_piLp 2).2
  intro i
  unfold spatialVelocity
  simp only [Matrix.toBilin'_apply]
  apply ContDiff.sum
  intro a ha
  apply ContDiff.sum
  intro b hb
  exact (contDiff_const.mul contDiff_const).mul ((contDiff_apply ℝ ℝ b).comp hW)

/-- The spatial derivative of the actual source velocity equals the source
derivative of the actual spatial Jacobian, by C2 Schwarz symmetry. This is
the step which avoids adding a third derivative to the geodesic flow. -/
theorem actual_source_spatial_mixed (C : ℝ × Space → Coord)
    (hC : ContDiff ℝ 2 C) (y : Space) (i : Fin 3) :
    fderiv ℝ (fun e : ℝ => spatialJacobian C (e,y) i) 0 1 =
      fderiv ℝ (sourceVelocity C) y (P6658.spatialBasis i) := by
  have hJ : DifferentiableAt ℝ (fderiv ℝ C) (0,y) :=
    (hC.fderiv_right (by norm_num)).differentiable_one (0,y)
  have hdJ : HasFDerivAt (fderiv ℝ C)
      (fderiv ℝ (fderiv ℝ C) (0,y)) (0,y) := hJ.hasFDerivAt
  have hleft₀ := hdJ.comp (0 : ℝ)
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) (0 : ℝ) y)
  have hleft := hleft₀.clm_apply
    (hasFDerivAt_const ((0 : ℝ),P6658.spatialBasis i) (0 : ℝ))
  have hright₀ := hdJ.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) (0 : ℝ) y)
  have hright := hright₀.clm_apply
    (hasFDerivAt_const ((1 : ℝ),(0 : Space)) y)
  simp only [Function.comp_def] at hleft hright
  change fderiv ℝ (fun e : ℝ => fderiv ℝ C (e,y) ((0 : ℝ),P6658.spatialBasis i)) 0 1 =
    fderiv ℝ (fun z : Space => fderiv ℝ C ((0 : ℝ),z) ((1 : ℝ),(0 : Space))) y
      (P6658.spatialBasis i)
  rw [hleft.fderiv, hright.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add,add_zero]
  change fderiv ℝ (fderiv ℝ C) (0,y) ((1 : ℝ),(0 : Space))
      ((0 : ℝ),P6658.spatialBasis i) =
    fderiv ℝ (fderiv ℝ C) (0,y) ((0 : ℝ),P6658.spatialBasis i)
      ((1 : ℝ),(0 : Space))
  exact ((show ContDiffAt ℝ 2 C (0,y) from hC.contDiffAt).isSymmSndFDerivAt
    (by norm_num)).eq ((1 : ℝ),(0 : Space)) ((0 : ℝ),P6658.spatialBasis i)

theorem actual_reference_spatialJacobian (C : ℝ × Space → Coord)
    (hC : ContDiff ℝ 2 C) (o : Coord) (E : Space →L[ℝ] Coord)
    (h₀ : ∀ y, C (0,y) = o + E y) (y : Space) (i : Fin 3) :
    spatialJacobian C (0,y) i = E (P6658.spatialBasis i) := by
  have hd := (hC.differentiable (by norm_num) (0,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (0 : ℝ) y)
  have href : HasFDerivAt (fun y => C (0,y)) E y := by
    simpa only [h₀, zero_add] using (hasFDerivAt_const o y).add E.hasFDerivAt
  have he := hd.unique href
  exact congrArg (fun L : Space →L[ℝ] Coord => L (P6658.spatialBasis i)) he

theorem actual_reference_Gram (h : Coord → P6614.Tensor)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) (o : Coord)
    (E : Space →L[ℝ] Coord) (h₀ : ∀ y, C (0,y) = o + E y)
    (hE : ∀ i j, Matrix.toBilin' P6619.eta (E (P6658.spatialBasis i))
      (E (P6658.spatialBasis j)) = if i=j then 1 else 0) (y : Space) :
    actualGram h C (0,y) = 1 := by
  ext i j
  simp only [actualGram, P6619.family, zero_smul, add_zero,
    actual_reference_spatialJacobian C hC o E h₀, Matrix.one_apply]
  exact hE i j

def spatialProjection (E : Space →L[ℝ] Coord) : Coord →L[ℝ] Space :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      (Matrix.toBilin' P6619.eta (E (P6658.spatialBasis i))).toContinuousLinearMap))

theorem spatialProjection_apply (E : Space →L[ℝ] Coord) (z : Coord) (i : Fin 3) :
    spatialProjection E z i = Matrix.toBilin' P6619.eta (E (P6658.spatialBasis i)) z := rfl

private theorem eta_symmetric (a b : Coord) :
    Matrix.toBilin' P6619.eta a b = Matrix.toBilin' P6619.eta b a := by
  simp only [Matrix.toBilin'_apply, P6619.eta,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem actual_spatialVelocity_derivative (E : Space →L[ℝ] Coord)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C)
    (y : Space) (i j : Fin 3) :
    P6658.spatialPartial (fun z => spatialVelocity E C z j) y i =
      Matrix.toBilin' P6619.eta (E (P6658.spatialBasis j))
        (fderiv ℝ (sourceVelocity C) y (P6658.spatialBasis i)) := by
  have heq : spatialVelocity E C = (spatialProjection E) ∘ sourceVelocity C := rfl
  have hd := (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp y
    ((spatialProjection E).hasFDerivAt.comp y
      ((sourceVelocity_C1 C hC).differentiable_one y).hasFDerivAt)
  change fderiv ℝ
    (⇑(PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) j) ∘
      (spatialProjection E) ∘ sourceVelocity C) y (P6658.spatialBasis i) = _
  rw [hd.fderiv]
  rfl

/-- Earned first source derivative of the literal actual pullback Gram.
The only assumptions are smooth h, actual C2 C, and its flat reference
parameterization. No volume, area, shape or curvature identity is assumed. -/
theorem actual_Gram_source_firstJet (h : Coord → P6614.Tensor)
    (hh : ∀ a b, ContDiff ℝ 1 (fun x => h x a b))
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) (o : Coord)
    (E : Space →L[ℝ] Coord) (h₀ : ∀ y, C (0,y) = o + E y)
    (y : Space) (i j : Fin 3) :
    HasDerivAt (fun e => actualGram h C (e,y) i j)
      (referenceSpatialJet h o E y i j +
        P6658.spatialPartial (fun z => spatialVelocity E C z j) y i +
        P6658.spatialPartial (fun z => spatialVelocity E C z i) y j) 0 := by
  let K : Fin 3 → Coord := fun i => fderiv ℝ (sourceVelocity C) y (P6658.spatialBasis i)
  have hJ (i : Fin 3) : HasDerivAt (fun e => spatialJacobian C (e,y) i) (K i) 0 := by
    have hj : ContDiff ℝ 1 (fun e => spatialJacobian C (e,y) i) :=
      ((hC.fderiv_right (by norm_num)).comp
        (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
    have hd := (hj.differentiable_one (0 : ℝ)).hasDerivAt
    change HasDerivAt (fun e => spatialJacobian C (e,y) i)
      (fderiv ℝ (fun e => spatialJacobian C (e,y) i) 0 1) 0 at hd
    simpa only [actual_source_spatial_mixed C hC, K] using hd
  have hJc (i : Fin 3) (a : Index) :
      HasDerivAt (fun e => spatialJacobian C (e,y) i a) (K i a) 0 :=
    by simpa only [Function.comp_def] using
      (ContinuousLinearMap.proj a : Coord →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hJ i)
  have hm (a b : Index) : HasDerivAt
      (fun e => P6619.family h e (C (e,y)) a b) (h (o + E y) a b) 0 := by
    have hc : HasDerivAt (fun e => h (C (e,y)) a b)
        (deriv (fun e => h (C (e,y)) a b) 0) 0 :=
      ((((hh a b).comp (hC.of_le (by norm_num))).comp
        (contDiff_id.prodMk contDiff_const)).differentiable_one (0 : ℝ)).hasDerivAt
    have hd := (hasDerivAt_const (0 : ℝ) (P6619.eta a b)).add
      ((hasDerivAt_id (0 : ℝ)).mul hc)
    simpa only [P6619.family, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h₀, one_mul, zero_mul, add_zero, zero_add,id_eq,Pi.mul_apply] using hd
  have hd := HasDerivAt.fun_sum (fun a (_ : a ∈ (Finset.univ : Finset Index)) =>
    HasDerivAt.fun_sum (fun b (_ : b ∈ (Finset.univ : Finset Index)) =>
      ((hJc i a).fun_mul (hm a b)).fun_mul (hJc j b)))
  have hform : HasDerivAt (fun e => actualGram h C (e,y) i j)
      (Matrix.toBilin' (h (o+E y)) (E (P6658.spatialBasis i)) (E (P6658.spatialBasis j)) +
        Matrix.toBilin' P6619.eta (K i) (E (P6658.spatialBasis j)) +
        Matrix.toBilin' P6619.eta (E (P6658.spatialBasis i)) (K j)) 0 := by
    convert hd using 1
    · funext e
      simp only [actualGram,Matrix.toBilin'_apply]
    · simp only [P6619.family, zero_smul, add_zero,
        actual_reference_spatialJacobian C hC o E h₀, Matrix.toBilin'_apply,
        Pi.mul_apply,add_mul,mul_add,Finset.sum_add_distrib]
      ring
  rw [actual_spatialVelocity_derivative E C hC y i j,
    actual_spatialVelocity_derivative E C hC y j i]
  simpa only [referenceSpatialJet, K, eta_symmetric] using hform

def firstGramJet (h : Coord → P6614.Tensor) (C : ℝ × Space → Coord)
    (o : Coord) (E : Space →L[ℝ] Coord) (y : Space) : M3 := fun i j =>
  referenceSpatialJet h o E y i j +
    P6658.spatialPartial (fun z => spatialVelocity E C z j) y i +
    P6658.spatialPartial (fun z => spatialVelocity E C z i) y j

def gramVolume (G : ℝ × Space → M3) (r e : ℝ) : ℝ :=
  ∫ y in Metric.closedBall (0 : Space) r, Real.sqrt (G (e,y)).det

def referenceSphereMeasure (r : ℝ) : Measure Space :=
  Measure.map (fun n : P6658.Sphere => r • (n : Space)) C2GlobalSphereVolume.surface

instance referenceSphereMeasure_finite (r : ℝ) : IsFiniteMeasure (referenceSphereMeasure r) := by
  unfold referenceSphereMeasure
  infer_instance

def gramAreaDensity (G : ℝ × Space → M3) (r : ℝ) (p : ℝ × Space) : ℝ :=
  Real.sqrt (Matrix.toBilin' (G p).adjugate (fun i => p.2 i/r) (fun i => p.2 i/r))

/-- Genuine induced two-area represented through the proved tangent-Gram
cofactor identity and the accepted reference sphere measure. It is defined
before any stress/Einstein/Green evaluation. -/
def gramArea (G : ℝ × Space → M3) (r e : ℝ) : ℝ :=
  r ^ 2 * ∫ y in Metric.sphere (0 : Space) r,
    gramAreaDensity G r (e,y) ∂referenceSphereMeasure r

theorem reference_sphere_integral (r : ℝ) (hr : 0 < r) (f : Space → ℝ) :
    (∫ y in Metric.sphere (0 : Space) r, f y ∂referenceSphereMeasure r) =
      ∫ n : P6658.Sphere, f (r • (n : Space)) ∂C2GlobalSphereVolume.surface := by
  let T : P6658.Sphere → Space := fun n => r • (n : Space)
  have hT : Continuous T := continuous_const.smul continuous_subtype_val
  have hTi : Function.Injective T := by
    intro n m h
    apply Subtype.ext
    exact (smul_right_injective Space hr.ne') h
  have hmem (n : P6658.Sphere) : T n ∈ Metric.sphere (0 : Space) r := by
    have hn : ‖(n : Space)‖ = 1 := by simpa using n.property
    simp only [T, Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, hn, mul_one]
  rw [← integral_indicator Metric.isClosed_sphere.measurableSet]
  change (∫ y, (Metric.sphere (0 : Space) r).indicator f y
    ∂Measure.map T C2GlobalSphereVolume.surface) = _
  rw [(hT.measurableEmbedding hTi).integral_map]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun n => Set.indicator_of_mem (hmem n) f)

private theorem det_C1 {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (G : Y → M3) (hG : ∀ i j, ContDiff ℝ 1 (fun p => G p i j)) :
    ContDiff ℝ 1 (fun p => (G p).det) := by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ hσ
  apply contDiff_const.mul
  apply contDiff_prod
  intro i hi
  exact hG (σ i) i

private theorem cofactorQuadratic_C1 (G : ℝ × Space → M3)
    (hG : ∀ i j, ContDiff ℝ 1 (fun p => G p i j)) (r : ℝ) :
    ContDiff ℝ 1 (fun p => Matrix.toBilin' (G p).adjugate
      (fun i => p.2 i/r) (fun i => p.2 i/r)) := by
  have hGM : ContDiff ℝ 1 G := contDiff_pi.2 (fun i => contDiff_pi.2 (hG i))
  have hAdj : ContDiff ℝ 1 (fun G : M3 => G.adjugate) := by
    apply contDiff_pi.2
    intro i
    apply contDiff_pi.2
    intro j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_fin_three,Matrix.of_apply,
        Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',
        Matrix.cons_val_one,Matrix.cons_val_two] <;> fun_prop
  have hA := hAdj.comp hGM
  have hn (i : Fin 3) : ContDiff ℝ 1 (fun p : ℝ × Space => p.2 i/r) :=
    (((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).contDiff).comp
      contDiff_snd).div_const r
  simp only [Matrix.toBilin'_apply]
  apply ContDiff.sum
  intro i hi
  apply ContDiff.sum
  intro j hj
  exact ((hn i).mul ((contDiff_apply_apply ℝ ℝ i j).comp hA)).mul (hn j)

/-- The exact induced two-plane Gram determinant under a 3x3 pullback form.
This finite Cauchy--Binet law supplies the cofactor surface density. -/
theorem actual_tangent_gram_cofactor (G : M3) (a b : V3) :
    Matrix.toBilin' G a a * Matrix.toBilin' G b b -
        Matrix.toBilin' G a b * Matrix.toBilin' G b a =
      Matrix.toBilin' G.adjugate (crossProduct a b) (crossProduct a b) := by
  rw [Matrix.adjugate_fin_three]
  simp only [Matrix.toBilin'_apply,cross_apply,Fin.sum_univ_succ,
    Fin.sum_univ_zero,add_zero,Matrix.of_apply,
    Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_zero',Matrix.cons_val_succ',
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]
  ring

/-- Actual area-density transport on EVERY regular oriented tangent chart.
The cross-product equation is ordinary reference tangent/normal geometry;
the metric Gram determinant is constructed on the left. Thus the cofactor
density used by gramArea is earned as the ratio to the actual round chart
Jacobian |lambda|, rather than declared to be an area readout. -/
theorem actual_tangent_area_density (G : M3) (a b n : V3) («λ» : ℝ)
    (hcross : crossProduct a b=«λ» • n) :
    Real.sqrt (Matrix.det !![Matrix.toBilin' G a a,Matrix.toBilin' G a b;
      Matrix.toBilin' G b a,Matrix.toBilin' G b b]) =
      |«λ»| * Real.sqrt (Matrix.toBilin' G.adjugate n n) := by
  rw [Matrix.det_fin_two]
  change Real.sqrt (Matrix.toBilin' G a a * Matrix.toBilin' G b b -
    Matrix.toBilin' G a b * Matrix.toBilin' G b a) = _
  rw [actual_tangent_gram_cofactor,hcross]
  have hq : Matrix.toBilin' G.adjugate («λ» • n) («λ» • n)=
      «λ»^2 * Matrix.toBilin' G.adjugate n n := by
    simp only [Matrix.toBilin'_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hq,Real.sqrt_mul (sq_nonneg «λ»),Real.sqrt_sq_eq_abs]

private theorem det_three_derivative (G : ℝ → M3) (H : M3)
    (hG : ∀ i j, HasDerivAt (fun e => G e i j) (H i j) 0) :
    HasDerivAt (fun e => (G e).det)
      (H 0 0 * G 0 1 1 * G 0 2 2 + G 0 0 0 * H 1 1 * G 0 2 2 +
          G 0 0 0 * G 0 1 1 * H 2 2 -
        (H 0 0 * G 0 1 2 * G 0 2 1 + G 0 0 0 * H 1 2 * G 0 2 1 +
          G 0 0 0 * G 0 1 2 * H 2 1) -
        (H 0 1 * G 0 1 0 * G 0 2 2 + G 0 0 1 * H 1 0 * G 0 2 2 +
          G 0 0 1 * G 0 1 0 * H 2 2) +
        (H 0 1 * G 0 1 2 * G 0 2 0 + G 0 0 1 * H 1 2 * G 0 2 0 +
          G 0 0 1 * G 0 1 2 * H 2 0) +
        (H 0 2 * G 0 1 0 * G 0 2 1 + G 0 0 2 * H 1 0 * G 0 2 1 +
          G 0 0 2 * G 0 1 0 * H 2 1) -
        (H 0 2 * G 0 1 1 * G 0 2 0 + G 0 0 2 * H 1 1 * G 0 2 0 +
          G 0 0 2 * G 0 1 1 * H 2 0)) 0 := by
  have h000 := ((hG 0 0).fun_mul (hG 1 1)).fun_mul (hG 2 2)
  have h012 := ((hG 0 0).fun_mul (hG 1 2)).fun_mul (hG 2 1)
  have h102 := ((hG 0 1).fun_mul (hG 1 0)).fun_mul (hG 2 2)
  have h120 := ((hG 0 1).fun_mul (hG 1 2)).fun_mul (hG 2 0)
  have h201 := ((hG 0 2).fun_mul (hG 1 0)).fun_mul (hG 2 1)
  have h210 := ((hG 0 2).fun_mul (hG 1 1)).fun_mul (hG 2 0)
  have hd := ((((h000.fun_sub h012).fun_sub h102).fun_add h120).fun_add h201).fun_sub h210
  convert hd using 1
  · funext e
    simp only [Matrix.det_fin_three] <;> ring
  · ring

/-- Density derivative for an ACTUAL differentiable positive-Gram curve at
the Euclidean reference. The entry derivatives are ordinary calculus inputs,
not an area/volume/Green identity. -/
theorem actual_volume_density_firstJet (G : ℝ → M3) (H : M3)
    (hG : ∀ i j, HasDerivAt (fun e => G e i j) (H i j) 0)
    (h₀ : G 0 = 1) :
    HasDerivAt (fun e => Real.sqrt (G e).det) (Matrix.trace H / 2) 0 := by
  have hd := det_three_derivative G H hG
  have hdet : (G 0).det = 1 := by rw [h₀, Matrix.det_one]
  have hd' : HasDerivAt (fun e => (G e).det) (Matrix.trace H) 0 := by
    convert hd using 1 <;>
      norm_num [h₀,Matrix.one_apply,Matrix.trace,Matrix.diag,Fin.sum_univ_succ,
        show (0 : Fin 3) ≠ 1 by decide,show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide,show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide] <;> ring
  simpa only [hdet, Real.sqrt_one, mul_one] using hd'.sqrt (by rw [hdet]; norm_num)

private theorem adjugate_entry_firstJet (G : ℝ → M3) (H : M3)
    (hG : ∀ i j, HasDerivAt (fun e => G e i j) (H i j) 0)
    (h₀ : G 0 = 1) (i j : Fin 3) :
    HasDerivAt (fun e => (G e).adjugate i j)
      ((if i = j then Matrix.trace H else 0) - H i j) 0 := by
  have hp (a b c d : Fin 3) := (hG a b).mul (hG c d)
  rw [show (fun e => (G e).adjugate i j) =
      (fun e =>
        (!![(G e) 1 1 * (G e) 2 2 - (G e) 1 2 * (G e) 2 1,
          -((G e) 0 1 * (G e) 2 2) + (G e) 0 2 * (G e) 2 1,
          (G e) 0 1 * (G e) 1 2 - (G e) 0 2 * (G e) 1 1;
          -((G e) 1 0 * (G e) 2 2) + (G e) 1 2 * (G e) 2 0,
          (G e) 0 0 * (G e) 2 2 - (G e) 0 2 * (G e) 2 0,
          -((G e) 0 0 * (G e) 1 2) + (G e) 0 2 * (G e) 1 0;
          (G e) 1 0 * (G e) 2 1 - (G e) 1 1 * (G e) 2 0,
          -((G e) 0 0 * (G e) 2 1) + (G e) 0 1 * (G e) 2 0,
          (G e) 0 0 * (G e) 1 1 - (G e) 0 1 * (G e) 1 0] : M3) i j) by
        funext e; rw [Matrix.adjugate_fin_three]]
  fin_cases i <;> fin_cases j
  · convert (hp 1 1 2 2).sub (hp 1 2 2 1) using 1 <;> simp [h₀, Matrix.trace, Fin.sum_univ_succ] <;> ring
  · convert (hp 0 1 2 2).neg.add (hp 0 2 2 1) using 1 <;> simp [h₀, Matrix.trace, Fin.sum_univ_succ] <;> ring
  · convert (hp 0 1 1 2).sub (hp 0 2 1 1) using 1 <;> simp [h₀, Matrix.trace, Fin.sum_univ_succ] <;> ring
  · convert (hp 1 0 2 2).neg.add (hp 1 2 2 0) using 1 <;> simp [h₀, Matrix.trace, Fin.sum_univ_succ] <;> ring
  · convert (hp 0 0 2 2).sub (hp 0 2 2 0) using 1 <;> simp [h₀, Matrix.trace, Fin.sum_univ_succ] <;> ring
  · convert (hp 0 0 1 2).neg.add (hp 0 2 1 0) using 1 <;> simp [h₀, Matrix.trace, Fin.sum_univ_succ] <;> ring
  · convert (hp 1 0 2 1).sub (hp 1 1 2 0) using 1 <;> simp [h₀, Matrix.trace, Fin.sum_univ_succ] <;> ring
  · convert (hp 0 0 2 1).neg.add (hp 0 1 2 0) using 1 <;> simp [h₀, Matrix.trace, Fin.sum_univ_succ] <;> ring
  · convert (hp 0 0 1 1).sub (hp 0 1 1 0) using 1 <;> simp [h₀, Matrix.trace, Fin.sum_univ_succ] <;> ring

/-- Actual two-dimensional density derivative via the earned cofactor law.
It requires only the unit reference normal and the actual Gram first jet. -/
theorem actual_area_density_firstJet (G : ℝ → M3) (H : M3)
    (hG : ∀ i j, HasDerivAt (fun e => G e i j) (H i j) 0)
    (h₀ : G 0 = 1) (n : V3) (hn : ∑ i, n i ^ 2 = 1) :
    HasDerivAt (fun e => Real.sqrt (Matrix.toBilin' (G e).adjugate n n))
      ((Matrix.trace H - Matrix.toBilin' H n n) / 2) 0 := by
  have ha := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
    HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
      (((adjugate_entry_firstJet G H hG h₀ i j).const_mul (n i)).mul_const (n j))))
  have hnormal : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hn
  have hval : Matrix.toBilin' (G 0).adjugate n n = 1 := by
    rw [h₀, Matrix.adjugate_one]
    simpa [Matrix.toBilin'_apply, Fin.sum_univ_succ, pow_two] using hn
  have hd : HasDerivAt (fun e => Matrix.toBilin' (G e).adjugate n n)
      (Matrix.trace H - Matrix.toBilin' H n n) 0 := by
    convert ha using 1
    · funext e
      simp only [Matrix.toBilin'_apply,Finset.sum_apply]
    · simp only [Matrix.toBilin'_apply, Matrix.trace, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero, Fin.isValue, ite_true, ite_false,
        sub_zero, zero_sub,Matrix.diag,Fin.succ_zero_eq_one,Fin.succ_one_eq_two]
      norm_num [show (0 : Fin 3) ≠ 1 by decide,show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide,show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide]
      linear_combination -(H 0 0 + H 1 1 + H 2 2) * hnormal
  simpa only [hval, Real.sqrt_one, mul_one] using hd.sqrt (by rw [hval]; norm_num)

/-- Actual scalar volume compensation: C1 volume and its calculated nonzero
radius derivative construct the radius curve. No fixed-volume curve or area
formula is assumed. The conclusion retains an actual volume equality on a
source neighborhood, not just a declared zero derivative. -/
theorem actual_fixed_volume_radius (V : ℝ × ℝ → ℝ) (r a b : ℝ)
    (hV : ContDiffAt ℝ 1 V (0,r))
    (hd : HasFDerivAt V
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b) (0,r))
    (hb : b ≠ 0) :
    ∃ R : ℝ → ℝ, R 0 = r ∧ ContDiff ℝ 1 R ∧
      (∀ᶠ e in 𝓝 (0 : ℝ), V (e,R e) = V (0,r)) ∧
      HasDerivAt R (-a / b) 0 := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
  have hi : IsContDiffImplicitAt 1 V L (0,r) := by
    refine ⟨hd,hV,?_,by norm_num⟩
    constructor
    · intro x y hxy
      have h : x * b = y * b := by simpa [L] using hxy
      exact mul_right_cancel₀ hb h
    · intro y
      refine ⟨y / b,?_⟩
      simp [L, hb]
  let R := hi.implicitFunction
  have hR₀ : R 0 = r := (hi.eventually_implicitFunction_apply_eq).self_of_nhds rfl
  have hR : ContDiffAt ℝ 1 R 0 := hi.contDiffAt_implicitFunction
  have hRd := hR.differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun e => V (e,R e))
      (a + b * deriv R 0) 0 := by
    have hdp : HasFDerivAt V L (0,R 0) := by simpa only [hR₀] using hd
    have hc := hdp.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk hRd.hasDerivAt)
    simpa [L, hR₀, mul_comm,id_eq] using hc
  have hz : a + b * deriv R 0 = 0 := by
    apply hcomp.unique
    apply (hasDerivAt_const (0 : ℝ) (V (0,r))).congr_of_eventuallyEq
    filter_upwards [hi.apply_implicitFunction] with e he
    exact he
  have hder : deriv R 0 = -a / b := by
    apply (eq_div_iff hb).2
    nlinarith
  obtain ⟨U,hUn,hRU⟩ := hR.contDiffOn (m:=1) le_rfl (by norm_num)
  obtain ⟨W,hWU,hWo,h0W⟩ := mem_nhds_iff.1 hUn
  obtain ⟨R₁,Z,hZo,h0Z,hR₁,hR₁R⟩ := compact_density_extension R W hWo
    (hRU.mono hWU) ({0} : Set ℝ) isCompact_singleton
      (by intro e he; have he':e=0:=Set.mem_singleton_iff.1 he; simpa [he'] using h0W)
  have hev : R₁ =ᶠ[𝓝 (0 : ℝ)] R := by
    filter_upwards [hZo.mem_nhds (h0Z (by simp))] with e he
    exact hR₁R he
  have hR₁₀ : R₁ 0=r := hev.self_of_nhds.trans hR₀
  have hfix : ∀ᶠ e in 𝓝 (0 : ℝ), V (e,R₁ e)=V (0,r) := by
    filter_upwards [hev,hi.apply_implicitFunction] with e he hf
    simpa only [he] using hf
  exact ⟨R₁,hR₁₀,hR₁,hfix,(hder ▸ hRd.hasDerivAt).congr_of_eventuallyEq hev⟩

/-- Actual compact induced-volume first derivative. Positivity near the
reference is earned from the actual C1 Gram and G_0=I, not supplied as a
volume-variation equation. -/
theorem actual_gramVolume_firstJet (G : ℝ × Space → M3)
    (hG : ∀ i j, ContDiff ℝ 1 (fun p => G p i j)) (H : Space → M3)
    (hd : ∀ y i j, HasDerivAt (fun e => G (e,y) i j) (H y i j) 0)
    (h₀ : ∀ y, G (0,y) = 1) (r : ℝ) :
    HasDerivAt (gramVolume G r)
      (∫ y in Metric.closedBall (0 : Space) r, Matrix.trace (H y) / 2) 0 := by
  let ρ : ℝ × Space → ℝ := fun p => Real.sqrt (G p).det
  let Ω : Set (ℝ × Space) := {p | 0 < (G p).det}
  have hdet := det_C1 G hG
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hdet.continuous
  have hρ : ContDiffOn ℝ 1 ρ Ω := by
    apply hΩ.contDiffOn_iff.2
    intro p hp
    exact hdet.contDiffAt.sqrt hp.ne'
  have hbase (y : Space) : (0,y) ∈ Ω := by simp [Ω,h₀ y]
  have hint := P6651.local_compact_integral_firstJet ρ Ω hΩ hρ volume
    (Metric.closedBall (0 : Space) r) (isCompact_closedBall _ _) 0 (fun y hy => hbase y)
  have hder (y : Space) : fderiv ℝ ρ (0,y) (1,0) = Matrix.trace (H y) / 2 := by
    have hpoint := (hρ.contDiffAt (hΩ.mem_nhds (hbase y))).differentiableAt (by norm_num)
    have hp := hpoint.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
    exact hp.unique (actual_volume_density_firstJet (fun e => G (e,y)) (H y) (hd y) (h₀ y))
  simpa only [gramVolume,ρ,hder] using hint

/-- Actual compact induced-area first derivative. The area density is the
earned cofactor Gram density; no area first-variation law is a premise. -/
theorem actual_gramArea_firstJet (G : ℝ × Space → M3)
    (hG : ∀ i j, ContDiff ℝ 1 (fun p => G p i j)) (H : Space → M3)
    (hd : ∀ y i j, HasDerivAt (fun e => G (e,y) i j) (H y i j) 0)
    (h₀ : ∀ y, G (0,y) = 1) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (gramArea G r)
      (r ^ 2 * (∫ n : P6658.Sphere,
        (Matrix.trace (H (r • (n : Space))) - Matrix.toBilin' (H (r • (n : Space)))
          (fun i => (n : Space) i) (fun i => (n : Space) i)) / 2
        ∂C2GlobalSphereVolume.surface)) 0 := by
  let q : ℝ × Space → ℝ := fun p => Matrix.toBilin' (G p).adjugate
    (fun i => p.2 i/r) (fun i => p.2 i/r)
  let Ω : Set (ℝ × Space) := {p | 0 < q p}
  have hq := cofactorQuadratic_C1 G hG r
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hq.continuous
  have hρ : ContDiffOn ℝ 1 (gramAreaDensity G r) Ω := by
    apply hΩ.contDiffOn_iff.2
    intro p hp
    exact hq.contDiffAt.sqrt hp.ne'
  have hnormal (y : Space) (hy : y ∈ Metric.sphere (0 : Space) r) :
      (∑ i : Fin 3, (y i/r) ^ 2) = 1 := by
    have hn : ‖y‖ = r := by simpa using hy
    have hs := EuclideanSpace.norm_sq_eq y
    simp only [hn, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Real.norm_eq_abs, sq_abs] at hs ⊢
    field_simp [hr.ne']
    nlinarith
  have hbase (y : Space) (hy : y ∈ Metric.sphere (0 : Space) r) : (0,y) ∈ Ω := by
    have hn := hnormal y hy
    change 0 < Matrix.toBilin' (G (0,y)).adjugate
      (fun i => y i/r) (fun i => y i/r)
    rw [h₀ y,Matrix.adjugate_one]
    simpa only [Matrix.toBilin'_apply,Matrix.one_apply,mul_ite,ite_mul,mul_zero,zero_mul,
      Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one,← pow_two] using
      (show (0 : ℝ) < ∑ i : Fin 3,(y i/r)^2 by rw [hn]; norm_num)
  have hint := P6651.local_compact_integral_firstJet (gramAreaDensity G r) Ω hΩ hρ
    (referenceSphereMeasure r) (Metric.sphere (0 : Space) r) (isCompact_sphere _ _) 0 hbase
  have hder (y : Space) (hy : y ∈ Metric.sphere (0 : Space) r) :
      fderiv ℝ (gramAreaDensity G r) (0,y) (1,0) =
        (Matrix.trace (H y) - Matrix.toBilin' (H y) (fun i => y i/r) (fun i => y i/r))/2 := by
    have hp := ((hρ.contDiffAt (hΩ.mem_nhds (hbase y hy))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y))
    exact hp.unique (actual_area_density_firstJet (fun e => G (e,y)) (H y)
      (hd y) (h₀ y) (fun i => y i/r) (hnormal y hy))
  have hval : (∫ y in Metric.sphere (0 : Space) r,
      fderiv ℝ (gramAreaDensity G r) (0,y) (1,0) ∂referenceSphereMeasure r) =
      ∫ n : P6658.Sphere,
        (Matrix.trace (H (r • (n : Space))) - Matrix.toBilin' (H (r • (n : Space)))
          (fun i => (n : Space) i) (fun i => (n : Space) i))/2
          ∂C2GlobalSphereVolume.surface := by
    rw [reference_sphere_integral r hr]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro n
    have hm : r • (n : Space) ∈ Metric.sphere (0 : Space) r := by
      have hn : ‖(n : Space)‖=1 := by simpa using n.property
      simp [Metric.mem_sphere,norm_smul,hr.le,hn]
    dsimp only
    rw [hder _ hm]
    simp only [PiLp.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hr.ne']
  simpa only [gramArea,hval] using hint.const_mul (r^2)

private theorem firstGramJet_trace (h : Coord → P6614.Tensor)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) (o : Coord)
    (E : Space →L[ℝ] Coord) (y : Space) :
    Matrix.trace (firstGramJet h C o E y) =
      P6658.tensorTrace (referenceSpatialJet h o E) y +
        2 * P6658.spatialDivergence (spatialVelocity E C) y := by
  rw [P6658.divergence_partials _ (spatialVelocity_C1 E C hC)]
  simp only [Matrix.trace,Matrix.diag,firstGramJet,P6658.tensorTrace,
    Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

private theorem firstGramJet_normal (h : Coord → P6614.Tensor)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) (o : Coord)
    (E : Space →L[ℝ] Coord) (y n : Space) :
    Matrix.toBilin' (firstGramJet h C o E y) (fun i => n i) (fun i => n i) =
      Matrix.toBilin' (referenceSpatialJet h o E y) (fun i => n i) (fun i => n i) +
        2 * inner ℝ (fderiv ℝ (spatialVelocity E C) y n) n := by
  have hn : n = ∑ i : Fin 3, n i • P6658.spatialBasis i := by
    ext j
    simp [P6658.spatialBasis,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,Pi.single_apply]
  have hD : fderiv ℝ (spatialVelocity E C) y n =
      ∑ i : Fin 3, n i • fderiv ℝ (spatialVelocity E C) y (P6658.spatialBasis i) := by
    conv_lhs => rw [hn]
    simp only [map_sum,map_smul]
  rw [hD]
  simp only [Matrix.toBilin'_apply,firstGramJet,
    P6658.vector_partial _ (spatialVelocity_C1 E C hC),PiLp.inner_apply,
    RCLike.inner_apply,starRingEnd_apply,star_trivial,WithLp.ofLp_sum,
    WithLp.ofLp_add,PiLp.add_apply,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,
    Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  ring

theorem referenceSpatialJet_C2 (h : Coord → P6614.Tensor)
    (hh : ∀ a b, ContDiff ℝ 2 (fun x => h x a b))
    (o : Coord) (E : Space →L[ℝ] Coord) (i j : Fin 3) :
    ContDiff ℝ 2 (fun y => referenceSpatialJet h o E y i j) := by
  unfold referenceSpatialJet
  simp only [Matrix.toBilin'_apply]
  apply ContDiff.sum
  intro a ha
  apply ContDiff.sum
  intro b hb
  have hc : ContDiff ℝ 2 (fun y : Space => h (o+E y) a b) :=
    (hh a b).comp (contDiff_const.add E.contDiff)
  exact (contDiff_const.mul hc).mul contDiff_const

private theorem referenceSpatialJet_symmetric (h : Coord → P6614.Tensor)
    (hsym : ∀ x a b, h x a b=h x b a) (o : Coord)
    (E : Space →L[ℝ] Coord) (y : Space) (i j : Fin 3) :
    referenceSpatialJet h o E y i j = referenceSpatialJet h o E y j i := by
  unfold referenceSpatialJet
  simp only [Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [hsym]
  ring

/-- Full actual induced-area/volume first-jet return BEFORE radius IFT.
The moving region is the literal C_e image, its measures are its actual
Gram/cofactor densities, and all displacement terms cancel by the earned
C1 sphere/ball law. No area, volume, Green or shape equality is a premise. -/
theorem actual_moving_geometric_weighted_return
    (h : Coord → P6614.Tensor) (hh : ∀ a b, ContDiff ℝ 2 (fun x => h x a b))
    (hsym : ∀ x a b, h x a b=h x b a)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) (o : Coord)
    (E : Space →L[ℝ] Coord) (h₀ : ∀ y, C (0,y)=o+E y)
    (hE : ∀ i j, Matrix.toBilin' P6619.eta (E (P6658.spatialBasis i))
      (E (P6658.spatialBasis j)) = if i=j then 1 else 0)
    (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun e => gramArea (actualGram h C) r e -
      (2/r) * gramVolume (actualGram h C) r e)
      (-(1/2 : ℝ) * (∫ y in Metric.closedBall (0 : Space) r,
        P6658.ckWeight r y * P6658.spatialDivergence
          (P6658.constraintField (referenceSpatialJet h o E)) y)) 0 := by
  let k := referenceSpatialJet h o E
  let V := spatialVelocity E C
  let H := firstGramJet h C o E
  have hk : ∀ i j, ContDiff ℝ 2 (fun y => k y i j) := referenceSpatialJet_C2 h hh o E
  have hV : ContDiff ℝ 1 V := spatialVelocity_C1 E C hC
  have hG : ∀ i j, ContDiff ℝ 1 (fun p => actualGram h C p i j) :=
    actualGram_C1 h (fun a b => (hh a b).of_le (by norm_num)) C hC
  have hjet : ∀ y i j, HasDerivAt (fun e => actualGram h C (e,y) i j) (H y i j) 0 :=
    actual_Gram_source_firstJet h (fun a b => (hh a b).of_le (by norm_num)) C hC o E h₀
  have hbase := actual_reference_Gram h C hC o E h₀ hE
  have ha := actual_gramArea_firstJet (actualGram h C) hG H hjet hbase r hr
  have hv := actual_gramVolume_firstJet (actualGram h C) hG H hjet hbase r
  have hd := ha.sub (hv.const_mul (2/r))
  let T : Space → ℝ := P6658.tensorTrace k
  let N : P6658.Sphere → ℝ := fun n => Matrix.toBilin' (k (r • (n : Space)))
    (fun i => (n : Space) i) (fun i => (n : Space) i)
  let D : P6658.Sphere → ℝ := fun n => P6658.spatialDivergence V (r • (n : Space)) -
    inner ℝ (fderiv ℝ V (r • (n : Space)) (n : Space)) (n : Space)
  have hscale : Continuous (fun n : P6658.Sphere => r • (n : Space)) :=
    continuous_const.smul continuous_subtype_val
  have hT : Continuous T := by
    apply continuous_finset_sum
    intro i hi
    exact (hk i i).continuous
  have hN : Continuous N := by
    unfold N
    simp only [Matrix.toBilin'_apply]
    apply continuous_finset_sum
    intro i hi
    apply continuous_finset_sum
    intro j hj
    exact ((PiLp.continuous_apply 2 _ i |>.comp continuous_subtype_val).mul
      ((hk i j).continuous.comp hscale)).mul
        (PiLp.continuous_apply 2 _ j |>.comp continuous_subtype_val)
  have hD : Continuous D :=
    ((P6658.spatialDivergence_continuous V hV).comp
      hscale).sub
      ((((hV.continuous_fderiv (by norm_num)).comp
        hscale).clm_apply continuous_subtype_val).inner
          continuous_subtype_val)
  have hiT : IntegrableOn T (Metric.closedBall (0 : Space) r) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hT.continuousOn
  have hiV : IntegrableOn (P6658.spatialDivergence V) (Metric.closedBall (0 : Space) r) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (P6658.spatialDivergence_continuous V hV).continuousOn
  have hiTN : Integrable (fun n : P6658.Sphere => T (r • (n : Space))-N n)
      C2GlobalSphereVolume.surface :=
    ((hT.comp hscale).sub hN).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiD : Integrable D C2GlobalSphereVolume.surface :=
    hD.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvol : (∫ y in Metric.closedBall (0 : Space) r, Matrix.trace (H y)/2) =
      (1/2 : ℝ) * (∫ y in Metric.closedBall (0 : Space) r,T y) +
        ∫ y in Metric.closedBall (0 : Space) r,P6658.spatialDivergence V y := by
    have he : (fun y => Matrix.trace (H y)/2) =
        (fun y => (1/2 : ℝ)*T y+P6658.spatialDivergence V y) := by
      funext y
      rw [firstGramJet_trace h C hC o E]
      dsimp [H,T,k,V]
      ring
    rw [he,integral_add (hiT.const_mul _) hiV,integral_const_mul]
  have harea : (r^2 * (∫ n : P6658.Sphere,
      (Matrix.trace (H (r • (n : Space))) - Matrix.toBilin' (H (r • (n : Space)))
        (fun i => (n : Space) i) (fun i => (n : Space) i))/2
        ∂C2GlobalSphereVolume.surface)) =
      (r^2/2) * (∫ n : P6658.Sphere,T (r • (n : Space))-N n
        ∂C2GlobalSphereVolume.surface) +
      r^2 * (∫ n : P6658.Sphere,D n ∂C2GlobalSphereVolume.surface) := by
    have he : (fun n : P6658.Sphere =>
        (Matrix.trace (H (r • (n : Space))) - Matrix.toBilin' (H (r • (n : Space)))
          (fun i => (n : Space) i) (fun i => (n : Space) i))/2) =
        (fun n : P6658.Sphere => (1/2 : ℝ)*(T (r • (n : Space))-N n)+D n) := by
      funext n
      rw [firstGramJet_trace h C hC o E,firstGramJet_normal h C hC o E]
      dsimp [H,T,k,V,N,D]
      ring
    rw [he,integral_add (hiTN.const_mul _) hiD,integral_const_mul]
    ring
  have hshape := P6658.actual_sphere_shape_cancellation V hV r hr
  have hflux := P6658.actual_ball_flux r hr V hV
  have hgreen := P6658.actual_weighted_green k hk
    (referenceSpatialJet_symmetric h hsym o E) r hr
  have hneg : (∫ n : P6658.Sphere,N n-T (r • (n : Space))
      ∂C2GlobalSphereVolume.surface) =
      -(∫ n : P6658.Sphere,T (r • (n : Space))-N n
        ∂C2GlobalSphereVolume.surface) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun n => by ring)
  rw [hneg] at hgreen
  have hvalue : (r^2 * (∫ n : P6658.Sphere,
      (Matrix.trace (H (r • (n : Space))) - Matrix.toBilin' (H (r • (n : Space)))
        (fun i => (n : Space) i) (fun i => (n : Space) i))/2
        ∂C2GlobalSphereVolume.surface)) -
      (2/r) * (∫ y in Metric.closedBall (0 : Space) r,Matrix.trace (H y)/2) =
      -(1/2 : ℝ) * (∫ y in Metric.closedBall (0 : Space) r,
        P6658.ckWeight r y * P6658.spatialDivergence (P6658.constraintField k) y) := by
    rw [harea,hvol]
    dsimp only [D] at hshape
    rw [hshape,← hflux]
    dsimp only [T] at hgreen ⊢
    linear_combination (1/2 : ℝ) * hgreen
  exact hvalue ▸ hd

/-- Actual geometric volume at varied radius, written on ONE fixed compact
reference ball. Near R=r>0, the factor (R/r)^3 is the literal determinant
Jacobian of the parameter dilation y -> (R/r)y. -/
def radiusVolume (G : ℝ × Space → M3) (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ y in Metric.closedBall (0 : Space) r,
    (p.2/r)^3 * Real.sqrt (G (p.1,(p.2/r) • y)).det

theorem radiusVolume_C1 (G : ℝ × Space → M3)
    (hG : ∀ i j, ContDiff ℝ 1 (fun p => G p i j))
    (h₀ : ∀ y, G (0,y)=1) (r : ℝ) (hr : 0<r) :
    ContDiffAt ℝ 1 (radiusVolume G r) (0,r) := by
  let K : (ℝ × ℝ) × Space → M3 := fun p => G (p.1.1,(p.1.2/r) • p.2)
  have hK : ∀ i j, ContDiff ℝ 1 (fun p => K p i j) := by
    intro i j
    apply (hG i j).comp
    exact (contDiff_fst.fst).prodMk (((contDiff_fst.snd).div_const r).smul contDiff_snd)
  have hd := det_C1 K hK
  let Ω : Set ((ℝ × ℝ) × Space) := {p | 0 < (K p).det}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const hd.continuous
  have hρ : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × Space =>
      (p.1.2/r)^3 * Real.sqrt (K p).det) Ω := by
    apply hΩ.contDiffOn_iff.2
    intro p hp
    exact (((contDiffAt_fst.snd).div_const r).pow 3).mul (hd.contDiffAt.sqrt hp.ne')
  apply local_compact_density_integral_C1 _ Ω hΩ hρ volume
    (Metric.closedBall (0 : Space) r) (isCompact_closedBall _ _) (0,r)
  intro y hy
  simp [Ω,K,h₀,hr.ne']

theorem radiusVolume_reference (G : ℝ × Space → M3)
    (h₀ : ∀ y, G (0,y)=1) (r R : ℝ) (hr : 0<r) :
    radiusVolume G r (0,R) = (4*Real.pi/3)*R^3 := by
  unfold radiusVolume
  simp only [h₀,Matrix.det_one,Real.sqrt_one,mul_one,integral_const,smul_eq_mul,
    measureReal_def,Measure.restrict_apply_univ,EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤Real.pi*4/3)]
  field_simp [hr.ne']
  <;> ring

theorem radiusVolume_fixed_radius (G : ℝ × Space → M3) (r e : ℝ) (hr : r≠0) :
    radiusVolume G r (e,r)=gramVolume G r e := by
  simp only [radiusVolume,gramVolume,div_self hr,one_pow,one_smul,one_mul]

/-- The actual volume-IFT return specialized to the constructed metric
density. Its C1 and radius derivative premises are earned above. -/
theorem actual_gram_fixed_volume_radius (G : ℝ × Space → M3)
    (hG : ∀ i j, ContDiff ℝ 1 (fun p => G p i j))
    (h₀ : ∀ y, G (0,y)=1) (r a : ℝ) (hr : 0<r)
    (ha : HasDerivAt (gramVolume G r) a 0) :
    ∃ R : ℝ → ℝ, R 0=r ∧ ContDiff ℝ 1 R ∧
      (∀ᶠ e in 𝓝 (0:ℝ), radiusVolume G r (e,R e)=gramVolume G r 0) ∧
      HasDerivAt R (-a/(4*Real.pi*r^2)) 0 := by
  have hV := radiusVolume_C1 G hG h₀ r hr
  let L := fderiv ℝ (radiusVolume G r) (0,r)
  have hd := (hV.differentiableAt (by norm_num)).hasFDerivAt
  have he : L (1,0)=a := by
    have h := hd.comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) r))
    have ha' : HasDerivAt (fun e => radiusVolume G r (e,r)) a 0 := by
      simpa only [radiusVolume_fixed_radius G r _ hr.ne'] using ha
    exact h.unique ha'
  have hrad : HasDerivAt (fun R => radiusVolume G r (0,R)) (4*Real.pi*r^2) r := by
    have h := ((hasDerivAt_id r).pow 3).const_mul (4*Real.pi/3)
    convert h using 1
    · funext R
      exact radiusVolume_reference G h₀ r R hr
    · norm_num
      ring
  have hR : L (0,1)=4*Real.pi*r^2 := by
    exact (hd.comp_hasDerivAt r
      ((hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_id r))).unique hrad
  have hL : L = (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (4*Real.pi*r^2) := by
    apply ContinuousLinearMap.ext
    intro p
    have hp : p=p.1 • ((1:ℝ),(0:ℝ))+p.2 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
    conv_lhs => rw [hp]
    simp only [map_add,map_smul,he,hR,smul_eq_mul,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.fst,ContinuousLinearMap.snd]
    rfl
  obtain ⟨R,hR₀,hRc,hfix,hder⟩ := actual_fixed_volume_radius (radiusVolume G r) r a
    (4*Real.pi*r^2) hV (hL ▸ hd) (by positivity)
  refine ⟨R,hR₀,hRc,?_,hder⟩
  filter_upwards [hfix] with e he
  exact he.trans (radiusVolume_fixed_radius G r 0 hr.ne')

def radiusGram (G : ℝ × Space → M3) (R : ℝ → ℝ) (r : ℝ) (p : ℝ × Space) : M3 :=
  (R p.1/r)^2 • G (p.1,(R p.1/r) • p.2)

def radiusEmbedding (C : ℝ × Space → Coord) (R : ℝ → ℝ)
    (r : ℝ) (p : ℝ × Space) : Coord := C (p.1,(R p.1/r) • p.2)

theorem radiusGram_C1 (G : ℝ × Space → M3)
    (hG : ∀ i j, ContDiff ℝ 1 (fun p => G p i j))
    (R : ℝ → ℝ) (hR : ContDiff ℝ 1 R) (r : ℝ) (i j : Fin 3) :
    ContDiff ℝ 1 (fun p => radiusGram G R r p i j) := by
  have hc : ContDiff ℝ 1 (fun p : ℝ × Space => R p.1/r) :=
    (hR.comp contDiff_fst).div_const r
  exact (hc.pow 2).mul ((hG i j).comp (contDiff_fst.prodMk (hc.smul contDiff_snd)))

theorem radiusGram_reference (G : ℝ × Space → M3) (h₀ : ∀ y,G (0,y)=1)
    (R : ℝ → ℝ) (r : ℝ) (hR₀ : R 0=r) (hr : r≠0) (y : Space) :
    radiusGram G R r (0,y)=1 := by
  simp only [radiusGram,hR₀,div_self hr,one_pow,one_smul,h₀]

/-- Actual Gram of the actually radius-dilated embedding. A C1 radius is
enough: only the spatial tangent derivative enters the pullback Gram. -/
theorem radiusEmbedding_actualGram (h : Coord → P6614.Tensor)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C)
    (R : ℝ → ℝ) (hR : ContDiff ℝ 1 R) (r : ℝ) (p : ℝ × Space) :
    actualGram h (radiusEmbedding C R r) p = radiusGram (actualGram h C) R r p := by
  let A : ℝ × Space → ℝ × Space := fun p => (p.1,(R p.1/r) • p.2)
  have hA : ContDiff ℝ 1 A :=
    contDiff_fst.prodMk (((hR.comp contDiff_fst).div_const r).smul contDiff_snd)
  have hDA := (hA.differentiable_one p).hasFDerivAt
  have hCcomp := (hC.differentiable (by norm_num) (A p)).hasFDerivAt.comp p hDA
  have hAi (i : Fin 3) : fderiv ℝ A p (0,P6658.spatialBasis i) =
      (0,(R p.1/r) • P6658.spatialBasis i) := by
    have hd := hasFDerivAt_fst.prodMk
      ((((hR.differentiable_one p.1).hasFDerivAt.comp p hasFDerivAt_fst).mul_const (r⁻¹)).smul
        hasFDerivAt_snd)
    change HasFDerivAt A _ p at hd
    rw [hd.fderiv]
    change ((0 : ℝ),(R p.1/r) • P6658.spatialBasis i +
      (r⁻¹ * fderiv ℝ R p.1 0) • p.2) =
        ((0 : ℝ),(R p.1/r) • P6658.spatialBasis i)
    simp only [map_zero,mul_zero,zero_smul,add_zero]
  have hJ (i : Fin 3) : spatialJacobian (radiusEmbedding C R r) p i =
      (R p.1/r) • spatialJacobian C (A p) i := by
    unfold spatialJacobian
    change fderiv ℝ (C ∘ A) p ((0 : ℝ),P6658.spatialBasis i) = _
    rw [hCcomp.fderiv,ContinuousLinearMap.comp_apply,hAi]
    rw [show ((0:ℝ),(R p.1/r) • P6658.spatialBasis i) =
      (R p.1/r) • ((0:ℝ),P6658.spatialBasis i) by simp]
    exact map_smul _ _ _
  ext i j
  change Matrix.toBilin' (P6619.family h p.1 (C (A p)))
      (spatialJacobian (radiusEmbedding C R r) p i)
      (spatialJacobian (radiusEmbedding C R r) p j) =
    (R p.1/r)^2 * Matrix.toBilin' (P6619.family h p.1 (C (A p)))
      (spatialJacobian C (A p) i) (spatialJacobian C (A p) j)
  rw [hJ i,hJ j]
  simp only [Matrix.toBilin'_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem radiusGram_source_firstJet (G : ℝ × Space → M3)
    (hG : ∀ i j, ContDiff ℝ 1 (fun p => G p i j)) (h₀ : ∀ y,G (0,y)=1)
    (R : ℝ → ℝ) (r κ : ℝ) (hr : r≠0) (hR₀ : R 0=r)
    (hRd : HasDerivAt R κ 0) (y : Space) (i j : Fin 3) :
    HasDerivAt (fun e => radiusGram G R r (e,y) i j)
      ((2*κ/r)*(if i=j then 1 else 0) +
        fderiv ℝ (fun p => G p i j) (0,y) (1,(κ/r) • y)) 0 := by
  have hc := hRd.div_const r
  have hpath := (hasDerivAt_id (0:ℝ)).prodMk (hc.smul_const y)
  have hg := (hG i j).differentiable_one (0,y) |>.hasFDerivAt
  have hpath' : HasDerivAt (fun e : ℝ => (e,(R e/r) • y))
      ((1 : ℝ),(κ/r) • y) (0 : ℝ) := by
    simpa only [id_eq] using hpath
  have hg0 : HasFDerivAt (fun p => G p i j)
      (fderiv ℝ (fun p => G p i j) (0,y)) ((0 : ℝ),(R 0/r) • y) := by
    simpa only [hR₀,div_self hr,one_smul] using hg
  have hg' := hg0.comp_hasDerivAt (0 : ℝ) hpath'

  have hd := (hc.pow 2).mul hg'
  convert hd using 1
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,
    hR₀,div_self hr,one_pow,one_smul,Nat.cast_ofNat,Nat.reduceSub,
    pow_one,h₀,Matrix.one_apply,one_mul,mul_one]
  ring

theorem radiusGram_volume (G : ℝ × Space → M3) (R : ℝ → ℝ)
    (r e : ℝ) (hr : 0<r) (hRe : 0≤R e) :
    gramVolume (radiusGram G R r) r e = radiusVolume G r (e,R e) := by
  unfold gramVolume radiusVolume
  apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
  intro y hy
  have hc : 0≤R e/r := div_nonneg hRe hr.le
  simp only [radiusGram,Matrix.det_smul,Fintype.card_fin]
  rw [show ((R e/r)^2)^3 = ((R e/r)^3)^2 by ring,
    Real.sqrt_mul (sq_nonneg ((R e/r)^3)),Real.sqrt_sq_eq_abs,
    abs_of_nonneg (pow_nonneg hc 3)]

/-- UNIVERSAL ACTUAL FIXED-GEOMETRIC-VOLUME AREA ENDPOINT. The radius is
constructed from the actual geometric volume. The area is the actual
cofactor/tangent-Gram area of the SAME radius-dilated embedding and metric.
No area identity, Green identity, volume compensation or target-valued record
is supplied. C2 of C is sufficient; the earned radius curve only needs C1. -/
theorem actual_fixed_volume_geometric_weighted_return
    (h : Coord → P6614.Tensor) (hh : ∀ a b, ContDiff ℝ 2 (fun x => h x a b))
    (hsym : ∀ x a b,h x a b=h x b a)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) (o : Coord)
    (E : Space →L[ℝ] Coord) (h₀ : ∀ y,C (0,y)=o+E y)
    (hE : ∀ i j, Matrix.toBilin' P6619.eta (E (P6658.spatialBasis i))
      (E (P6658.spatialBasis j))=if i=j then 1 else 0)
    (r : ℝ) (hr : 0<r) :
    ∃ R : ℝ → ℝ, R 0=r ∧ ContDiff ℝ 1 R ∧
      (∀ᶠ e in 𝓝 (0:ℝ), gramVolume
        (actualGram h (radiusEmbedding C R r)) r e=gramVolume (actualGram h C) r 0) ∧
      HasDerivAt (fun e => gramArea (actualGram h (radiusEmbedding C R r)) r e)
        (-(1/2 : ℝ) * (∫ y in Metric.closedBall (0 : Space) r,
          P6658.ckWeight r y * P6658.spatialDivergence
            (P6658.constraintField (referenceSpatialJet h o E)) y)) 0 := by
  let G := actualGram h C
  let H := firstGramJet h C o E
  have hG : ∀ i j, ContDiff ℝ 1 (fun p => G p i j) :=
    actualGram_C1 h (fun a b => (hh a b).of_le (by norm_num)) C hC
  have hbase : ∀ y,G (0,y)=1 := actual_reference_Gram h C hC o E h₀ hE
  have hjet : ∀ y i j,HasDerivAt (fun e => G (e,y) i j) (H y i j) 0 :=
    actual_Gram_source_firstJet h (fun a b => (hh a b).of_le (by norm_num)) C hC o E h₀
  let v := ∫ y in Metric.closedBall (0 : Space) r,Matrix.trace (H y)/2
  have hv : HasDerivAt (gramVolume G r) v 0 :=
    actual_gramVolume_firstJet G hG H hjet hbase r
  obtain ⟨R,hR₀,hRc,hfix,hRd⟩ := actual_gram_fixed_volume_radius G hG hbase r v hr hv
  let κ := -v/(4*Real.pi*r^2)
  let S : ℝ → ℝ := fun e => r+κ*e
  have hS₀ : S 0=r := by simp [S]
  have hSc : ContDiff ℝ 2 S := by unfold S; fun_prop
  have hSd : HasDerivAt S κ 0 := by
    simpa only [S,mul_one,zero_add] using
      (hasDerivAt_const (0:ℝ) r).add ((hasDerivAt_id (0:ℝ)).const_mul κ)
  let J : Space → M3 := fun y i j => (2*κ/r)*(if i=j then 1 else 0) +
    fderiv ℝ (fun p => G p i j) (0,y) (1,(κ/r) • y)
  let GR := radiusGram G R r
  let GS := radiusGram G S r
  have hGR : ∀ i j,ContDiff ℝ 1 (fun p => GR p i j) := radiusGram_C1 G hG R hRc r
  have hGS : ∀ i j,ContDiff ℝ 1 (fun p => GS p i j) :=
    radiusGram_C1 G hG S (hSc.of_le (by norm_num)) r
  have hGR₀ : ∀ y,GR (0,y)=1 := radiusGram_reference G hbase R r hR₀ hr.ne'
  have hGS₀ : ∀ y,GS (0,y)=1 := radiusGram_reference G hbase S r hS₀ hr.ne'
  have hGRd : ∀ y i j,HasDerivAt (fun e => GR (e,y) i j) (J y i j) 0 :=
    radiusGram_source_firstJet G hG hbase R r κ hr.ne' hR₀ hRd
  have hGSd : ∀ y i j,HasDerivAt (fun e => GS (e,y) i j) (J y i j) 0 :=
    radiusGram_source_firstJet G hG hbase S r κ hr.ne' hS₀ hSd
  let a := r^2 * (∫ n : P6658.Sphere,
    (Matrix.trace (J (r • (n : Space))) - Matrix.toBilin' (J (r • (n : Space)))
      (fun i => (n : Space) i) (fun i => (n : Space) i))/2
      ∂C2GlobalSphereVolume.surface)
  let b := ∫ y in Metric.closedBall (0 : Space) r,Matrix.trace (J y)/2
  have haR : HasDerivAt (gramArea GR r) a 0 :=
    actual_gramArea_firstJet GR hGR J hGRd hGR₀ r hr
  have haS : HasDerivAt (gramArea GS r) a 0 :=
    actual_gramArea_firstJet GS hGS J hGSd hGS₀ r hr
  have hvR : HasDerivAt (gramVolume GR r) b 0 :=
    actual_gramVolume_firstJet GR hGR J hGRd hGR₀ r
  have hvS : HasDerivAt (gramVolume GS r) b 0 :=
    actual_gramVolume_firstJet GS hGS J hGSd hGS₀ r
  have hRpos : ∀ᶠ e in 𝓝 (0:ℝ),0<R e :=
    hRc.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [hR₀]; exact hr))
  have hfixed : ∀ᶠ e in 𝓝 (0:ℝ),gramVolume GR r e=gramVolume G r 0 := by
    filter_upwards [hRpos,hfix] with e he hf
    exact (radiusGram_volume G R r e hr he.le).trans hf
  have hb : b=0 := hvR.unique
    ((hasDerivAt_const (0:ℝ) (gramVolume G r 0)).congr_of_eventuallyEq hfixed)
  have hCS : ContDiff ℝ 2 (radiusEmbedding C S r) :=
    hC.comp (contDiff_fst.prodMk
      (((hSc.comp contDiff_fst).div_const r).smul contDiff_snd))
  have hCS₀ (y : Space) : radiusEmbedding C S r (0,y)=o+E y := by
    simp only [radiusEmbedding,hS₀,div_self hr.ne',one_smul,h₀]
  have hGSactual : actualGram h (radiusEmbedding C S r)=GS := by
    funext p
    exact radiusEmbedding_actualGram h C hC S (hSc.of_le (by norm_num)) r p
  have hweighted := actual_moving_geometric_weighted_return h hh hsym
    (radiusEmbedding C S r) hCS o E hCS₀ hE r hr
  rw [hGSactual] at hweighted
  have he := (haS.sub (hvS.const_mul (2/r))).unique hweighted
  rw [hb,mul_zero,sub_zero] at he
  have hGRactual : actualGram h (radiusEmbedding C R r)=GR := by
    funext p
    exact radiusEmbedding_actualGram h C hC R hRc r p
  refine ⟨R,hR₀,hRc,?_,?_⟩
  · simpa only [hGRactual] using hfixed
  · simpa only [hGRactual,he] using haR

/-- A local actual C2 embedding germ is realized globally only for applying
the independent analytic law. The displacement is cut off, preserving the
flat reference everywhere; the actual embedding and all its jets agree on
one neighborhood of the whole original compact region. -/
theorem actual_embedding_germ_realization (C : ℝ × Space → Coord)
    (Ω : Set (ℝ × Space)) (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ 2 C Ω)
    (o : Coord) (E : Space →L[ℝ] Coord)
    (h₀ : ∀ y,(0,y)∈Ω → C (0,y)=o+E y)
    (D : Set Space) (hD : IsCompact D) (hbase : ∀ y∈D,(0,y)∈Ω) :
    ∃ (B : ℝ × Space → Coord) (U : Set (ℝ × Space)),
      ContDiff ℝ 2 B ∧ (∀ y,B (0,y)=o+E y) ∧ IsOpen U ∧
      ({0} ×ˢ D) ⊆ U ∧ EqOn B C U := by
  let K : Set (ℝ × Space) := {0} ×ˢ D
  have hK : IsCompact K := isCompact_singleton.prod hD
  have hKΩ : K⊆Ω := by
    rintro ⟨e,y⟩ ⟨he,hy⟩
    have he':e=0:=Set.mem_singleton_iff.1 he
    subst e
    exact hbase y hy
  obtain ⟨V,hVo,hKV,hVΩ,hVc⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  obtain ⟨χ,hχ,hχzero,hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I:=𝓘(ℝ,ℝ × Space))
      (s:=K) (t:=V) (n:=(⊤:ℕ∞)) hK.isClosed
        (by simpa [hVo.interior_eq] using hKV)
  have hχsmooth : ContDiff ℝ 2 (fun p => χ p) := χ.contMDiff.contDiff.of_le
    (by exact WithTop.coe_le_coe.2 (show (2 : ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨U,hUo,hKU,hUχ⟩ := eventually_nhdsSet_iff_exists.1 hχ
  let A : ℝ × Space → Coord := fun p => o+E p.2
  let B : ℝ × Space → Coord := fun p => A p+χ p • (C p-A p)
  have hA : ContDiff ℝ 2 A := contDiff_const.add (E.contDiff.comp contDiff_snd)
  have hB : ContDiff ℝ 2 B := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p∈closure V
    · exact hA.contDiffAt.add (hχsmooth.contDiffAt.smul
        ((hC.contDiffAt (hΩ.mem_nhds (hVΩ hp))).sub hA.contDiffAt))
    · apply hA.contDiffAt.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with q hq
      have hqV:q∉V:=fun h=>hq (subset_closure h)
      simp only [B,hχzero q hqV,zero_smul,add_zero]
  have hB₀ (y : Space) : B (0,y)=o+E y := by
    by_cases hy:(0,y)∈closure V
    · simp only [B,A,h₀ y (hVΩ hy),sub_self,smul_zero,add_zero]
    · have hyV:(0,y)∉V:=fun h=>hy (subset_closure h)
      simp only [B,A,hχzero (0,y) hyV,zero_smul,add_zero]
  exact ⟨B,U,hB,hB₀,hUo,hKU,by intro p hp; simp [B,hUχ p hp]⟩

/-- The actual local C2 embedding-germ version, with a positive domain
margin. It returns the ORIGINAL embedding's Gram area/volume, not the
auxiliary global extension. This is the interface consumed by the SAME
actual P6651/P6656 geodesic normal-chart germs. -/
theorem actual_local_fixed_volume_geometric_weighted_return
    (h : Coord → P6614.Tensor) (hh : ∀ a b,ContDiff ℝ 2 (fun x=>h x a b))
    (hsym : ∀ x a b,h x a b=h x b a)
    (C : ℝ × Space → Coord) (Ω : Set (ℝ × Space)) (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ 2 C Ω) (o : Coord) (E : Space →L[ℝ] Coord)
    (h₀ : ∀ y,(0,y)∈Ω → C (0,y)=o+E y)
    (hE : ∀ i j,Matrix.toBilin' P6619.eta (E (P6658.spatialBasis i))
      (E (P6658.spatialBasis j))=if i=j then 1 else 0)
    (r d : ℝ) (hr : 0<r) (hrd : r<d)
    (hbase : ∀ y∈Metric.closedBall (0 : Space) d,(0,y)∈Ω) :
    ∃ R : ℝ → ℝ,R 0=r ∧ ContDiff ℝ 1 R ∧
      (∀ᶠ e in 𝓝 (0:ℝ),gramVolume
        (actualGram h (radiusEmbedding C R r)) r e=gramVolume (actualGram h C) r 0) ∧
      HasDerivAt (fun e=>gramArea (actualGram h (radiusEmbedding C R r)) r e)
        (-(1/2:ℝ)*(∫ y in Metric.closedBall (0 : Space) r,
          P6658.ckWeight r y*P6658.spatialDivergence
            (P6658.constraintField (referenceSpatialJet h o E)) y)) 0 := by
  obtain ⟨B,U,hB,hB₀,hUo,hKU,hBC⟩ := actual_embedding_germ_realization
    C Ω hΩ hC o E h₀ (Metric.closedBall (0 : Space) d) (isCompact_closedBall _ _) hbase
  obtain ⟨R,hR₀,hRc,hfix,harea⟩ := actual_fixed_volume_geometric_weighted_return
    h hh hsym B hB o E hB₀ hE r hr
  obtain ⟨I,W,hIo,hWo,h0I,hDW,hIWU⟩ := generalized_tube_lemma
    (isCompact_singleton : IsCompact ({(0:ℝ)})) (isCompact_closedBall (0 : Space) d) hUo hKU
  have hRi : ∀ᶠ e in 𝓝 (0:ℝ),e∈I ∧ 0<R e ∧ R e<d := by
    have hp : ∀ᶠ e in 𝓝 (0:ℝ),R e∈Ioo (0:ℝ) d :=
      hRc.continuous.continuousAt.eventually (Ioo_mem_nhds (by rw [hR₀];exact hr)
        (by rw [hR₀];exact hrd))
    filter_upwards [hIo.mem_nhds (h0I (by simp)),hp] with e he hp
    exact ⟨he,hp.1,hp.2⟩
  have hGram (e : ℝ) (he : e∈I ∧ 0<R e ∧ R e<d)
      (y : Space) (hy : y∈Metric.closedBall (0 : Space) r) :
      actualGram h (radiusEmbedding C R r) (e,y)=
        actualGram h (radiusEmbedding B R r) (e,y) := by
    have hn : ‖y‖≤r := by simpa using hy
    have hs : (R e/r) • y∈Metric.closedBall (0 : Space) d := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (div_pos he.2.1 hr)]
      calc
        (R e/r)*‖y‖≤(R e/r)*r := mul_le_mul_of_nonneg_left hn (div_pos he.2.1 hr).le
        _=R e := div_mul_cancel₀ _ hr.ne'
        _≤d := he.2.2.le
    have hp : (e,(R e/r) • y)∈U := hIWU ⟨he.1,hDW hs⟩
    let A : ℝ × Space → ℝ × Space := fun p => (p.1,(R p.1/r) • p.2)
    have hAc : Continuous A :=
      continuous_fst.prodMk (((hRc.continuous.comp continuous_fst).div_const r).smul continuous_snd)
    have hev : radiusEmbedding C R r=ᶠ[𝓝 (e,y)] radiusEmbedding B R r := by
      filter_upwards [hAc.continuousAt.preimage_mem_nhds (hUo.mem_nhds hp)] with p hp
      exact (hBC hp).symm
    ext i j
    simp only [actualGram,spatialJacobian,hev.self_of_nhds,hev.fderiv_eq]
  have hvol : ∀ᶠ e in 𝓝 (0:ℝ),gramVolume
      (actualGram h (radiusEmbedding C R r)) r e=
        gramVolume (actualGram h (radiusEmbedding B R r)) r e := by
    filter_upwards [hRi] with e he
    apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
    intro y hy
    dsimp only
    rw [hGram e he y hy]
  have hArea : (fun e=>gramArea (actualGram h (radiusEmbedding C R r)) r e)=ᶠ[𝓝 (0:ℝ)]
      (fun e=>gramArea (actualGram h (radiusEmbedding B R r)) r e) := by
    filter_upwards [hRi] with e he
    unfold gramArea
    apply congrArg (fun q : ℝ => r^2*q)
    apply setIntegral_congr_fun Metric.isClosed_sphere.measurableSet
    intro y hy
    dsimp only [gramAreaDensity]
    rw [hGram e he y (Metric.sphere_subset_closedBall hy)]
  have hbaseV : gramVolume (actualGram h C) r 0=gramVolume (actualGram h B) r 0 := by
    apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
    intro y hy
    have hy' : y∈Metric.closedBall (0 : Space) d := Metric.closedBall_subset_closedBall hrd.le hy
    have hp : (0,y)∈U := hKU ⟨by simp,hy'⟩
    have hev : C=ᶠ[𝓝 (0,y)] B := by
      filter_upwards [hUo.mem_nhds hp] with p hp
      exact (hBC hp).symm
    have hg : actualGram h C (0,y)=actualGram h B (0,y) := by
      funext i j
      change Matrix.toBilin' (P6619.family h 0 (C (0,y)))
          (fderiv ℝ C (0,y) (0,P6658.spatialBasis i))
          (fderiv ℝ C (0,y) (0,P6658.spatialBasis j)) = _
      rw [hev.self_of_nhds,hev.fderiv_eq]
      rfl
    exact congrArg (fun M : M3 => Real.sqrt (Matrix.det M)) hg
  refine ⟨R,hR₀,hRc,?_,harea.congr_of_eventuallyEq hArea⟩
  filter_upwards [hvol,hfix] with e he hf
  exact he.trans (hf.trans hbaseV.symm)


end SixBirdsQGGR.Continuum.P6658Geometry
end



/-! P6658 source proposal; ROOT owns compiler and audit qualification.
This is an actual SAME-source CK-weighted geometric Einstein-jet return.
No geometric area is defined in this component. The actual area-to-curvature
return is constructed in the Geometry/Einstein companions, rather than
assumed as an input of this SAME-source curvature consumer.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set MeasureTheory
open scoped BigOperators

namespace SixBirdsQGGR.Continuum.P6658Source

abbrev Space := C2GlobalSphere.E3
abbrev Coord := P6614.Coord

def ballWeight (r : ℝ) (y : Space) : ℝ := (r ^ 2 - ‖y‖ ^ 2) / (2 * r)

/-- Literal derivative of the independently defined nonlinear geometric
Einstein tensor of g_e=eta+e h_s, evaluated on the fixed reference u. -/
def geometricEinsteinJet (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (x u : Coord) : ℝ :=
  deriv (fun e : ℝ => Matrix.toBilin'
    (P6619.actualEinstein (P6619.family (P6614.metric s hbar GN) e) x) u u) 0

theorem geometricEinsteinJet_same_source (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (x u : Coord) :
    geometricEinsteinJet s hbar GN x u =
      (8 * Real.pi * GN) * Matrix.toBilin' (P6614.stress s hbar x) u u :=
  (P6619.actual_fourier_geometric_einstein_bilinear s hbar GN x u u).deriv

/-- One affine reference spatial frame and one physical source are retained
through the full ball integral. `Space` has its Euclidean L2 norm; this is
not the default sup-norm ball on an unwrapped coordinate Pi type. -/
def weightedGeometricEinsteinJet (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (o u : Coord) (E : Space →L[ℝ] Coord) (r : ℝ) : ℝ :=
  ∫ y in Metric.closedBall (0 : Space) r,
    ballWeight r y * geometricEinsteinJet s hbar GN (o + E y) u

def ckEnergy (s : P6614.SpinTwoSource) (hbar : ℝ)
    (o u : Coord) (E : Space →L[ℝ] Coord) (r : ℝ) : ℝ :=
  ∫ y in Metric.closedBall (0 : Space) r,
    ballWeight r y * Matrix.toBilin' (P6614.stress s hbar (o + E y)) u u

/-- Exact-in-r integral equality, without a per-ball source, a fitted readout,
an Einstein-equation premise, or a source-admission restriction. This theorem
also holds for arbitrary affine E/u; the physical ball application uses the
reference orthonormal/time-oriented frame supplied by the geometry owner. -/
theorem actual_weightedEinstein_same_source (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (o u : Coord) (E : Space →L[ℝ] Coord) (r : ℝ) :
    weightedGeometricEinsteinJet s hbar GN o u E r =
      (8 * Real.pi * GN) * ckEnergy s hbar o u E r := by
  unfold weightedGeometricEinsteinJet ckEnergy
  simp_rw [geometricEinsteinJet_same_source]
  calc
    (∫ y in Metric.closedBall (0 : Space) r,
      ballWeight r y * ((8 * Real.pi * GN) *
        Matrix.toBilin' (P6614.stress s hbar (o + E y)) u u)) =
      ∫ y in Metric.closedBall (0 : Space) r,
        (8 * Real.pi * GN) * (ballWeight r y *
          Matrix.toBilin' (P6614.stress s hbar (o + E y)) u u) := by
      congr 1
      funext y
      ring
    _ = _ := integral_const_mul _ _

/-- The physical coefficient is earned from the literal independently
constructed source/metric relation. Its actual area return is earned in the
Geometry/Einstein companions, rather than assumed here. -/
theorem actual_eta_weightedEinstein_same_source (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (hhbar : 0 < hbar) (hGN : 0 < GN)
    (o u : Coord) (E : Space →L[ℝ] Coord) (r : ℝ) :
    (1 / (4 * GN * hbar)) *
      (-weightedGeometricEinsteinJet s hbar GN o u E r) =
        -(2 * Real.pi / hbar) * ckEnergy s hbar o u E r := by
  rw [actual_weightedEinstein_same_source]
  field_simp [hhbar.ne', hGN.ne']
  <;> ring

end SixBirdsQGGR.Continuum.P6658Source
end


-- Pending SAME-packet parents, to be staged/qualified by ROOT first.

/-! P6658: universal flat Gauss return and actual SAME Fourier source.
All finite tensors and reference frames are independent of the target.
ROOT owns all compiler/audit qualification. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SixBirdsQGGR.Continuum.P6658Einstein
open P6658Geometry
abbrev Index := P6614.Index
abbrev Coord := P6614.Coord
abbrev Tensor := P6614.Tensor
abbrev Space := P6658.Space
abbrev Jet := Index → Index → Index → Index → ℝ

def frameColumn (u : Coord) (E : Space →L[ℝ] Coord) : Index → Coord
  | none => u
  | some i => E (P6658.spatialBasis i)

def spatialProjector (E : Space →L[ℝ] Coord) (a b : Index) : ℝ :=
  ∑ i : Fin 3,E (P6658.spatialBasis i) a * E (P6658.spatialBasis i) b

private theorem eta_squared :
    let η : Matrix Index Index ℝ := P6619.eta
    η*η=1 := by
  dsimp only
  ext a b
  simp only [Matrix.mul_apply,P6619.eta,Matrix.one_apply]
  cases a <;> cases b <;> simp [P6614.sign]

/-- Reference Lorentz-frame completeness is constructed from its ordinary
orthonormal pairing, before any metric jet or desired source is evaluated. -/
theorem actual_frame_completeness (u : Coord) (E : Space →L[ℝ] Coord)
    (hF : ∀ a b,Matrix.toBilin' P6619.eta (frameColumn u E a)
      (frameColumn u E b)=P6619.eta a b) (a b : Index) :
    spatialProjector E a b = P6619.eta a b + u a*u b := by
  let η : Matrix Index Index ℝ := P6619.eta
  let L : Matrix Index Index ℝ := fun a b => frameColumn u E b a
  have hη : η*η=1 := eta_squared
  have hp : L.transpose*η*L=η := by
    ext a b
    change (L.transpose*η*L) a b=P6619.eta a b
    rw [← hF a b]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.toBilin'_apply,L,η,
      Finset.sum_mul]
    rw [Finset.sum_comm]
  let A : Matrix Index Index ℝ := η*L.transpose*η
  have hAL : A*L=1 := by
    calc
      A*L=η*(L.transpose*η*L) := by simp only [A,Matrix.mul_assoc]
      _=1 := by rw [hp,hη]
  have hLA : L*A=1 := mul_eq_one_comm.1 hAL
  have hc : L*η*L.transpose=η := by
    calc
      L*η*L.transpose=(L*η*L.transpose)*(η*η) := by rw [hη,Matrix.mul_one]
      _=(L*A)*η := by simp only [A,Matrix.mul_assoc]
      _=η := by rw [hLA,Matrix.one_mul]
  have he := congrArg (fun M : Matrix Index Index ℝ => M a b) hc
  simp only [Matrix.mul_apply,Matrix.transpose_apply,η,P6619.eta,L,
    Finset.sum_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  simp [Fintype.sum_option,frameColumn,P6614.sign] at he
  simp only [spatialProjector,P6619.eta,P6614.sign]
  linarith

def quad (D : Jet) (v w a b : Coord) : ℝ :=
  ∑ i,∑ j,∑ k,∑ l,D i j k l*v i*w j*a k*b l

def projectorScalar (D : Jet) (P : Tensor) : ℝ :=
  ∑ a,∑ b,∑ c,∑ d,D a b c d*(P a c*P b d-P a b*P c d)

def ricciJet (D : Jet) (a b : Index) : ℝ :=
  (1/2 : ℝ)*∑ c,P6614.sign c*(D c a c b+D c b c a-D c c a b-D a b c c)

def scalarJet (D : Jet) : ℝ := ∑ a,P6614.sign a*ricciJet D a a

def einsteinJet (D : Jet) (a b : Index) : ℝ :=
  ricciJet D a b-(1/2 : ℝ)*P6619.eta a b*scalarJet D

/-!
ROOT insertion fragment, not a standalone module.

Inside namespace `SixBirdsQGGR.Continuum.P6658Einstein`, immediately after
`einsteinJet`, replace the original `projector_gauss_algebra` and
`spatial_quad_projector` declarations by this fragment. All original public
headers are unchanged. The private lemmas only contract/reorder the finite
sums used by these two declarations. No coordinate enumeration or cap change.

Proposed proof scripts: ROOT alone compiles and qualifies them.
-/

private theorem p6667_sum3_rotate (f : Index → Index → Index → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  calc
    _ = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b hb
      exact Finset.sum_comm

private def p6667_sum4 (f : Jet) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, f a b c d

private theorem p6667_eta13 (D : Jet) (Q : Tensor) :
    p6667_sum4 (fun a b c d => D a b c d * P6619.eta a c * Q b d) =
      ∑ a, ∑ b, ∑ d, P6614.sign a * D a b a d * Q b d := by
  classical
  unfold p6667_sum4
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [P6619.eta, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem p6667_eta24 (D : Jet) (Q : Tensor) :
    p6667_sum4 (fun a b c d => D a b c d * P6619.eta b d * Q a c) =
      ∑ a, ∑ b, ∑ c, P6614.sign b * D a b c b * Q a c := by
  classical
  unfold p6667_sum4
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  simp only [P6619.eta, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem p6667_eta12 (D : Jet) (Q : Tensor) :
    p6667_sum4 (fun a b c d => D a b c d * P6619.eta a b * Q c d) =
      ∑ a, ∑ c, ∑ d, P6614.sign a * D a a c d * Q c d := by
  classical
  unfold p6667_sum4
  apply Finset.sum_congr rfl
  intro a ha
  rw [p6667_sum3_rotate]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  simp only [P6619.eta, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem p6667_eta34 (D : Jet) (Q : Tensor) :
    p6667_sum4 (fun a b c d => D a b c d * P6619.eta c d * Q a b) =
      ∑ a, ∑ b, ∑ c, P6614.sign c * D a b c c * Q a b := by
  classical
  unfold p6667_sum4
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  simp only [P6619.eta, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The original arbitrary-Hessian/all-frame statement. The quartic term
cancels pointwise; only the second mixed contraction uses hD and hM. -/
theorem projector_gauss_algebra (D : Jet)
    (hD : ∀ a b c d,D a b c d=D b a c d)
    (hM : ∀ a b c d,D a b c d=D a b d c) (u : Coord)
    (hu : Matrix.toBilin' P6619.eta u u = -1) :
    projectorScalar D (fun a b => P6619.eta a b+u a*u b)=
      2*Matrix.toBilin' (einsteinJet D) u u := by
  classical
  let A : ℝ := ∑ a, ∑ b, P6614.sign a * P6614.sign b * D a b a b
  let B : ℝ := ∑ a, ∑ b, P6614.sign a * P6614.sign b * D a a b b
  let C : ℝ := ∑ a, ∑ b, ∑ c,
    P6614.sign c * D c a c b * u a * u b
  let F : ℝ := ∑ a, ∑ b, ∑ c,
    P6614.sign c * D c c a b * u a * u b
  let H : ℝ := ∑ a, ∑ b, ∑ c,
    P6614.sign c * D a b c c * u a * u b
  have hEE13 : p6667_sum4 (fun a b c d =>
      D a b c d * P6619.eta a c * P6619.eta b d) = A := by
    rw [p6667_eta13]
    dsimp [A]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    simp only [P6619.eta, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hEE12 : p6667_sum4 (fun a b c d =>
      D a b c d * P6619.eta a b * P6619.eta c d) = B := by
    rw [p6667_eta12]
    dsimp [B]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro c hc
    simp only [P6619.eta, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hEU13 : p6667_sum4 (fun a b c d =>
      D a b c d * P6619.eta a c * (u b * u d)) = C := by
    rw [p6667_eta13, p6667_sum3_rotate]
    dsimp [C]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hEU24 : p6667_sum4 (fun a b c d =>
      D a b c d * P6619.eta b d * (u a * u c)) = C := by
    rw [p6667_eta24]
    dsimp [C]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro b hb
    rw [hD a b c b, hM b a c b]
    ring
  have hEU12 : p6667_sum4 (fun a b c d =>
      D a b c d * P6619.eta a b * (u c * u d)) = F := by
    rw [p6667_eta12, p6667_sum3_rotate]
    dsimp [F]
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro a ha
    ring
  have hEU34 : p6667_sum4 (fun a b c d =>
      D a b c d * P6619.eta c d * (u a * u b)) = H := by
    rw [p6667_eta34]
    dsimp [H]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro c hc
    ring
  have hp : projectorScalar D (fun a b => P6619.eta a b+u a*u b) =
      A - B + C + C - F - H := by
    have hs : projectorScalar D (fun a b => P6619.eta a b+u a*u b) =
        p6667_sum4 (fun a b c d => D a b c d * P6619.eta a c * P6619.eta b d) -
        p6667_sum4 (fun a b c d => D a b c d * P6619.eta a b * P6619.eta c d) +
        p6667_sum4 (fun a b c d => D a b c d * P6619.eta a c * (u b*u d)) +
        p6667_sum4 (fun a b c d => D a b c d * P6619.eta b d * (u a*u c)) -
        p6667_sum4 (fun a b c d => D a b c d * P6619.eta a b * (u c*u d)) -
        p6667_sum4 (fun a b c d => D a b c d * P6619.eta c d * (u a*u b)) := by
      unfold projectorScalar p6667_sum4
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [hs, hEE13, hEE12, hEU13, hEU24, hEU12, hEU34]
  have hRicci : 2 * Matrix.toBilin' (ricciJet D) u u = C+C-F-H := by
    have hSecond : (∑ a, ∑ b, ∑ c,
        P6614.sign c * D c b c a * u a * u b) = C := by
      rw [Finset.sum_comm]
      dsimp [C]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro c hc
      ring
    have hs : 2 * Matrix.toBilin' (ricciJet D) u u =
        C + (∑ a, ∑ b, ∑ c, P6614.sign c * D c b c a * u a * u b)-F-H := by
      dsimp [C, F, H]
      simp only [Matrix.toBilin'_apply, ricciJet, Finset.mul_sum, Finset.sum_mul]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      ring
    rw [hs, hSecond]
  have hScalar : scalarJet D = A-B := by
    have hA : (∑ a, ∑ c, P6614.sign a * P6614.sign c * D c a c a) = A := by
      rw [Finset.sum_comm]
      dsimp [A]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro a ha
      ring
    have hB : (∑ a, ∑ c, P6614.sign a * P6614.sign c * D c c a a) = B := by
      rw [Finset.sum_comm]
      dsimp [B]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro a ha
      ring
    have hs : scalarJet D =
        (∑ a, ∑ c, P6614.sign a * P6614.sign c * D c a c a) -
        (1/2 : ℝ) * (∑ a, ∑ c, P6614.sign a * P6614.sign c * D c c a a) -
        (1/2 : ℝ) * B := by
      dsimp [B]
      simp only [scalarJet, ricciJet, Finset.mul_sum, Finset.sum_mul]
      simp_rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro c hc
      ring
    rw [hs, hA, hB]
    ring
  have hEinstein : Matrix.toBilin' (einsteinJet D) u u =
      Matrix.toBilin' (ricciJet D) u u -
        (1/2 : ℝ) * scalarJet D * Matrix.toBilin' P6619.eta u u := by
    simp only [Matrix.toBilin'_apply, einsteinJet, Finset.mul_sum, Finset.sum_mul]
    simp_rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    ring
  rw [hp, hEinstein, hu, hScalar]
  linarith only [hRicci]

/- Move the two frame sums through the four coordinate sums. The index types
stay abstract; this does not expand Fin 3 or Index into a list of cases. -/
private theorem p6667_pair_sum_swap
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℝ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem p6667_pair_sum_swap4
    (f : Fin 3 → Fin 3 → Index → Index → Index → Index → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, f i j a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, f i j a b c d := by
  rw [p6667_pair_sum_swap]
  apply Finset.sum_congr rfl
  intro a ha
  rw [p6667_pair_sum_swap]
  apply Finset.sum_congr rfl
  intro b hb
  rw [p6667_pair_sum_swap]
  apply Finset.sum_congr rfl
  intro c hc
  exact p6667_pair_sum_swap _

theorem spatial_quad_projector (D : Jet) (E : Space →L[ℝ] Coord) :
    (∑ i : Fin 3,∑ j : Fin 3,
      (quad D (E (P6658.spatialBasis i)) (E (P6658.spatialBasis j))
        (E (P6658.spatialBasis i)) (E (P6658.spatialBasis j)) -
       quad D (E (P6658.spatialBasis i)) (E (P6658.spatialBasis i))
        (E (P6658.spatialBasis j)) (E (P6658.spatialBasis j)))) =
      projectorScalar D (spatialProjector E) := by
  classical
  let e : Fin 3 → Coord := fun i => E (P6658.spatialBasis i)
  have hquad : (∑ i : Fin 3, ∑ j : Fin 3,
      (quad D (e i) (e j) (e i) (e j) - quad D (e i) (e i) (e j) (e j))) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ i : Fin 3, ∑ j : Fin 3,
        (D a b c d * e i a * e j b * e i c * e j d -
         D a b c d * e i a * e i b * e j c * e j d) := by
    unfold quad
    simp_rw [← Finset.sum_sub_distrib]
    exact p6667_pair_sum_swap4 _
  change (∑ i : Fin 3, ∑ j : Fin 3,
      (quad D (e i) (e j) (e i) (e j) - quad D (e i) (e i) (e j) (e j))) = _
  rw [hquad]
  unfold projectorScalar spatialProjector
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  change (∑ i : Fin 3, ∑ j : Fin 3,
      (D a b c d * e i a * e j b * e i c * e j d -
       D a b c d * e i a * e i b * e j c * e j d)) =
    D a b c d * ((∑ i : Fin 3, e i a * e i c) * (∑ j : Fin 3, e j b * e j d) -
      (∑ i : Fin 3, e i a * e i b) * (∑ j : Fin 3, e j c * e j d))
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum]
  simp only [mul_sub,Finset.mul_sum]
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring


def hessianJet (h : Coord → Tensor) (x : Coord) : Jet := fun a b c d =>
  iteratedFDeriv ℝ 2 (fun z => h z c d) x ![P6614.basis a,P6614.basis b]

private theorem jet_derivative_symm (h : Coord → Tensor)
    (hh : ∀ a b,ContDiff ℝ ∞ (fun x => h x a b)) (x : Coord) (a b c d : Index) :
    hessianJet h x a b c d=hessianJet h x b a c d := by
  unfold hessianJet
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact ((hh c d).contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 (show (2:ℕ∞)≤⊤ from le_top))).eq
      (P6614.basis a) (P6614.basis b)

private theorem jet_metric_symm (h : Coord → Tensor)
    (hs : ∀ x a b,h x a b=h x b a) (x : Coord) (a b c d : Index) :
    hessianJet h x a b c d=hessianJet h x a b d c := by
  unfold hessianJet
  rw [show (fun z => h z c d)=(fun z => h z d c) from funext (fun z => hs z c d)]

theorem jet_einstein_literal (h : Coord → Tensor) (x : Coord) :
    einsteinJet (hessianJet h x)=P6614.einsteinLinear h x := rfl

private theorem coordinate_expansion (v : Coord) : v=∑ a,v a • P6614.basis a := by
  funext b
  simp [P6614.basis,Pi.single_apply]

private theorem hessian_expansion (f : Coord → ℝ) (x v w : Coord) :
    iteratedFDeriv ℝ 2 f x ![v,w] =
      ∑ a,∑ b,v a*w b*iteratedFDeriv ℝ 2 f x ![P6614.basis a,P6614.basis b] := by
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  let H := fderiv ℝ (fderiv ℝ f) x
  change H v w=∑ a,∑ b,v a*w b*H (P6614.basis a) (P6614.basis b)
  calc
    H v w=∑ a,v a*H (P6614.basis a) w := by
      conv_lhs => rw [coordinate_expansion v]
      simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul]
    _=_ := by
      apply Finset.sum_congr rfl
      intro a ha
      conv_lhs => rw [coordinate_expansion w]
      simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring

def tensorEval (a b : Coord) : Tensor →L[ℝ] ℝ :=
  ∑ i,∑ j,(a i*b j) •
    ((ContinuousLinearMap.proj j : Coord →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Tensor →L[ℝ] Coord))

private theorem tensorEval_apply (a b : Coord) (M : Tensor) :
    tensorEval a b M=Matrix.toBilin' M a b := by
  simp only [tensorEval,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
    Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem reference_hessian_quad (h : Coord → Tensor)
    (hh : ∀ a b,ContDiff ℝ ∞ (fun x => h x a b)) (o : Coord)
    (E : Space →L[ℝ] Coord) (y : Space) (i j k l : Fin 3) :
    iteratedFDeriv ℝ 2 (fun z => referenceSpatialJet h o E z k l) y
      ![P6658.spatialBasis i,P6658.spatialBasis j] =
      quad (hessianJet h (o+E y))
        (E (P6658.spatialBasis i)) (E (P6658.spatialBasis j))
        (E (P6658.spatialBasis k)) (E (P6658.spatialBasis l)) := by
  have hH : ContDiff ℝ ∞ h := contDiff_pi.2 (fun a => contDiff_pi.2 (hh a))
  let f : Space → Tensor := fun z => h (o+E z)
  have hf : ContDiff ℝ ∞ f := hH.comp (contDiff_const.add E.contDiff)
  let B := tensorEval (E (P6658.spatialBasis k)) (E (P6658.spatialBasis l))
  have heq : (fun z => referenceSpatialJet h o E z k l)=B ∘ f := by
    funext z
    exact (tensorEval_apply _ _ _).symm
  rw [heq,B.iteratedFDeriv_comp_left hf.contDiffAt
    (by exact WithTop.coe_le_coe.2 (show (2 : ℕ∞) ≤ ⊤ from le_top))]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply]
  have htranslate : ContDiff ℝ ∞ (fun z : Coord => h (o+z)) :=
    hH.comp ((contDiff_const (c:=o)).add contDiff_id)
  have hlin := E.iteratedFDeriv_comp_right (f := fun z : Coord => h (o+z))
    htranslate y (i:=2)
      (by exact WithTop.coe_le_coe.2 (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have haff : iteratedFDeriv ℝ 2 f y
      ![P6658.spatialBasis i,P6658.spatialBasis j] =
      iteratedFDeriv ℝ 2 h (o+E y)
        ![E (P6658.spatialBasis i),E (P6658.spatialBasis j)] := by
    change (iteratedFDeriv ℝ 2 ((fun z : Coord => h (o+z)) ∘ E) y)
      ![P6658.spatialBasis i,P6658.spatialBasis j] = _
    rw [hlin,iteratedFDeriv_comp_add_left,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext v
    fin_cases v <;> rfl
  rw [haff,tensorEval_apply]
  have hcomp (a b : Index) (v : Fin 2 → Coord) :
      (iteratedFDeriv ℝ 2 h (o+E y) v) a b =
        iteratedFDeriv ℝ 2 (fun z => h z a b) (o+E y) v := by
    let P : Tensor →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj b : Coord →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj a : Tensor →L[ℝ] Coord)
    have hp := P.iteratedFDeriv_comp_left (f:=h) (x:=o+E y) hH.contDiffAt
      (by exact WithTop.coe_le_coe.2 (show (2 : ℕ∞) ≤ ⊤ from le_top))
    simpa only [ContinuousLinearMap.compContinuousMultilinearMap_coe,Function.comp_apply,P,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
      using (congrArg (fun F => F v) hp).symm
  have hexp (a b : Index) :
      iteratedFDeriv ℝ 2 (fun z => h z a b) (o+E y)
        ![E (P6658.spatialBasis i),E (P6658.spatialBasis j)] =
      ∑ c,∑ d,(E (P6658.spatialBasis i)) c * (E (P6658.spatialBasis j)) d *
        iteratedFDeriv ℝ 2 (fun z => h z a b) (o+E y)
          ![P6614.basis c,P6614.basis d] := hessian_expansion _ _ _ _
  simp only [Matrix.toBilin'_apply]
  simp_rw [hcomp,hexp]
  simp only [quad,hessianJet,Finset.mul_sum,Finset.sum_mul]
  rw [p6667_pair_sum_swap]
  apply Finset.sum_congr rfl
  intro a ha
  rw [p6667_pair_sum_swap]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro d hd
  ring

private theorem spatial_partial_twice (f : Space → ℝ) (hf : ContDiff ℝ 2 f)
    (y : Space) (i j : Fin 3) :
    P6658.spatialPartial (fun z => P6658.spatialPartial f z j) y i =
      iteratedFDeriv ℝ 2 f y ![P6658.spatialBasis i,P6658.spatialBasis j] := by
  have hF : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd := (hF.differentiable_one y).hasFDerivAt.clm_apply
    (hasFDerivAt_const (P6658.spatialBasis j) y)
  change fderiv ℝ (fun z => fderiv ℝ f z (P6658.spatialBasis j)) y
    (P6658.spatialBasis i) = _
  rw [hd.fderiv,iteratedFDeriv_two_apply]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,
    zero_add,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- The actual spatial second derivative expression is returned to the
independently frozen projector/Hessian tensor. All derivatives are of smooth
ambient h; the moving embedding displacement has already canceled. -/
theorem actual_spatial_constraint_symbol (h : Coord → Tensor)
    (hh : ∀ a b,ContDiff ℝ ∞ (fun x => h x a b)) (o : Coord)
    (E : Space →L[ℝ] Coord) (y : Space) :
    P6658.spatialDivergence (P6658.constraintField (referenceSpatialJet h o E)) y =
      projectorScalar (hessianJet h (o+E y)) (spatialProjector E) := by
  let k := referenceSpatialJet h o E
  have hk : ∀ i j,ContDiff ℝ 2 (fun z => k z i j) :=
    referenceSpatialJet_C2 h (fun a b => (hh a b).of_le (by exact WithTop.coe_le_coe.2 (show (2 : ℕ∞) ≤ ⊤ from le_top))) o E
  have hb := P6658.constraintField_C1 k hk
  have hp (i j d : Fin 3) : DifferentiableAt ℝ
      (fun z => P6658.spatialPartial (fun w => k w i j) z d) y :=
    ((((hk i j).fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable_one y)
  rw [P6658.divergence_partials _ hb]
  change (∑ i : Fin 3,P6658.spatialPartial
    (fun z : Space => ∑ j : Fin 3,
      (P6658.spatialPartial (fun w => k w i j) z j-
        P6658.spatialPartial (fun w => k w j j) z i)) y i) = _
  simp_rw [P6658.partial_sum _ y _ (fun j => (hp _ _ _).fun_sub (hp _ _ _)),
    P6658.partial_sub _ _ y _ (hp _ _ _) (hp _ _ _),
    spatial_partial_twice _ (hk _ _)]
  dsimp only [k]
  simp_rw [reference_hessian_quad h hh o E]
  exact spatial_quad_projector (hessianJet h (o+E y)) E

/-- Arbitrary smooth h, arbitrary orthonormal Lorentz reference frame: the
exact flat first-order Gauss constraint. This is the universal bridge from
the earned geometric area law to the actual Einstein tensor derivative. -/
theorem actual_flat_gauss_return (h : Coord → Tensor)
    (hh : ∀ a b,ContDiff ℝ ∞ (fun x => h x a b))
    (hs : ∀ x a b,h x a b=h x b a) (o u : Coord)
    (E : Space →L[ℝ] Coord)
    (hF : ∀ a b,Matrix.toBilin' P6619.eta (frameColumn u E a)
      (frameColumn u E b)=P6619.eta a b) (y : Space) :
    P6658.spatialDivergence (P6658.constraintField (referenceSpatialJet h o E)) y =
      2*Matrix.toBilin' (P6614.einsteinLinear h (o+E y)) u u := by
  rw [actual_spatial_constraint_symbol h hh o E]
  have hp : spatialProjector E=(fun a b => P6619.eta a b+u a*u b) := by
    funext a b
    exact actual_frame_completeness u E hF a b
  rw [hp,projector_gauss_algebra _ (jet_derivative_symm h hh _) (jet_metric_symm h hs _)]
  · rw [jet_einstein_literal]
  · simpa only [frameColumn,P6619.eta,P6614.sign,ite_true] using hF none none

theorem actual_fourier_metric_symmetric (s : P6614.SpinTwoSource)
    (hbar GN : ℝ) (x : Coord) (a b : Index) :
    P6614.metric s hbar GN x a b=P6614.metric s hbar GN x b a := by
  have hq (P : Coord) : P6614.boostedQuadrupole P a b=P6614.boostedQuadrupole P b a := by
    unfold P6614.boostedQuadrupole
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have ham (P : Coord) : P6614.metricAmplitude s GN P a b=P6614.metricAmplitude s GN P b a := by
    unfold P6614.metricAmplitude P6614.stressAmplitude
    rw [hq P]
  have hf : (fun P => (P6614.metricAmplitude s GN P a b : ℂ))=
      (fun P => (P6614.metricAmplitude s GN P b a : ℂ)) :=
    funext (fun P => congrArg (fun t : ℝ => (t:ℂ)) (ham P))
  unfold P6614.metric
  rw [hf]

/-- ACTUAL SAME-SOURCE fixed-geometric-volume area/CK return. The metric is
the literal independently constructed Fourier field of EVERY original s.
The moving region is an actual C2 embedding with its actual Gram measures;
the radius is constructed by the actual geometric-volume IFT. The universal
law covers the admitted geodesic germs when composed with the separately
constructed P6656 actual normal chart. No area/Green/Einstein equation is a
premise, and no source admission or boost list is introduced. -/
theorem actual_fourier_fixed_volume_ck_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (hhbar : 0<hbar) (hGN : 0<GN)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) (o u : Coord)
    (E : Space →L[ℝ] Coord) (h₀ : ∀ y,C (0,y)=o+E y)
    (hF : ∀ a b,Matrix.toBilin' P6619.eta (frameColumn u E a)
      (frameColumn u E b)=P6619.eta a b) (r : ℝ) (hr : 0<r) :
    ∃ R : ℝ → ℝ,R 0=r ∧ ContDiff ℝ 1 R ∧
      (∀ᶠ e in 𝓝 (0:ℝ),gramVolume
        (actualGram (P6614.metric s hbar GN) (radiusEmbedding C R r)) r e=
          gramVolume (actualGram (P6614.metric s hbar GN) C) r 0) ∧
      HasDerivAt (fun e => gramArea
        (actualGram (P6614.metric s hbar GN) (radiusEmbedding C R r)) r e)
        (-8*Real.pi*GN*P6658Source.ckEnergy s hbar o u E r) 0 ∧
      HasDerivAt (fun e => (1/(4*GN*hbar))*gramArea
        (actualGram (P6614.metric s hbar GN) (radiusEmbedding C R r)) r e)
        (-(2*Real.pi/hbar)*P6658Source.ckEnergy s hbar o u E r) 0 := by
  have hhs := P6614.actual_metric_smooth s hbar GN
  have hsym := actual_fourier_metric_symmetric s hbar GN
  have hE : ∀ i j,Matrix.toBilin' P6619.eta (E (P6658.spatialBasis i))
      (E (P6658.spatialBasis j))=if i=j then 1 else 0 := by
    intro i j
    simpa only [frameColumn,P6619.eta,P6614.sign,Option.some.injEq] using hF (some i) (some j)
  obtain ⟨R,hR₀,hRc,hfix,harea⟩ := actual_fixed_volume_geometric_weighted_return
    (P6614.metric s hbar GN) (fun a b => (hhs a b).of_le (by exact WithTop.coe_le_coe.2 (show (2 : ℕ∞) ≤ ⊤ from le_top))) hsym
    C hC o E h₀ hE r hr
  have hpoint (y : Space) : P6658.spatialDivergence
      (P6658.constraintField (referenceSpatialJet (P6614.metric s hbar GN) o E)) y =
        (16*Real.pi*GN)*Matrix.toBilin' (P6614.stress s hbar (o+E y)) u u := by
    rw [actual_flat_gauss_return (P6614.metric s hbar GN) hhs hsym o u E hF,
      P6614.actual_fourier_einstein_tensor]
    simp only [LinearMap.smul_apply,smul_eq_mul]
    ring
  have hvalue : (-(1/2 : ℝ)*(∫ y in Metric.closedBall (0 : Space) r,
      P6658.ckWeight r y*P6658.spatialDivergence
        (P6658.constraintField (referenceSpatialJet (P6614.metric s hbar GN) o E)) y)) =
      -8*Real.pi*GN*P6658Source.ckEnergy s hbar o u E r := by
    simp_rw [hpoint]
    unfold P6658Source.ckEnergy
    have he : (fun y : Space => P6658.ckWeight r y*((16*Real.pi*GN)*
        Matrix.toBilin' (P6614.stress s hbar (o+E y)) u u)) =
      (fun y => (16*Real.pi*GN)*(P6658Source.ballWeight r y*
        Matrix.toBilin' (P6614.stress s hbar (o+E y)) u u)) := by
      funext y
      unfold P6658.ckWeight P6658Source.ballWeight
      ring
    rw [he,integral_const_mul]
    ring
  rw [hvalue] at harea
  refine ⟨R,hR₀,hRc,hfix,harea,?_⟩
  have hη := harea.const_mul (1/(4*GN*hbar))
  convert hη using 1
  field_simp [hhbar.ne',hGN.ne']
  <;> ring

/-- The entropy step retains exactly the original supplied B_i first law.
It is composed AFTER the actual geometric/source return, never used to
manufacture an area or radius. -/
theorem actual_same_source_entropy_equilibrium
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (hhbar : 0<hbar) (hGN : 0<GN)
    (C : ℝ × Space → Coord) (hC : ContDiff ℝ 2 C) (o u : Coord)
    (E : Space →L[ℝ] Coord) (h₀ : ∀ y,C (0,y)=o+E y)
    (hF : ∀ a b,Matrix.toBilin' P6619.eta (frameColumn u E a)
      (frameColumn u E b)=P6619.eta a b) (r : ℝ) (hr : 0<r)
    (SIR : ℝ → ℝ)
    (hBi : HasDerivAt SIR ((2*Real.pi/hbar)*P6658Source.ckEnergy s hbar o u E r) 0) :
    ∃ R : ℝ → ℝ,R 0=r ∧ ContDiff ℝ 1 R ∧
      (∀ᶠ e in 𝓝 (0:ℝ),gramVolume
        (actualGram (P6614.metric s hbar GN) (radiusEmbedding C R r)) r e=
          gramVolume (actualGram (P6614.metric s hbar GN) C) r 0) ∧
      HasDerivAt (fun e => (1/(4*GN*hbar))*gramArea
        (actualGram (P6614.metric s hbar GN) (radiusEmbedding C R r)) r e+SIR e) 0 0 := by
  obtain ⟨R,hR₀,hRc,hfix,harea,hη⟩ := actual_fourier_fixed_volume_ck_return
    s hbar GN hhbar hGN C hC o u E h₀ hF r hr
  refine ⟨R,hR₀,hRc,hfix,?_⟩
  simpa only [neg_mul,neg_add_cancel] using hη.add hBi

/-- Local normal-chart-germ interface for the SAME original Fourier source.
The input is an actual C2 embedding on its open domain and a positive domain
margin, exactly the regularity supplied by the actual geodesic/normal-chart
construction. The auxiliary extension is eliminated from all conclusions. -/
theorem actual_local_fourier_fixed_volume_ck_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (hhbar : 0<hbar) (hGN : 0<GN)
    (C : ℝ × Space → Coord) (Ω : Set (ℝ × Space)) (hΩ : IsOpen Ω)
    (hC : ContDiffOn ℝ 2 C Ω) (o u : Coord) (E : Space →L[ℝ] Coord)
    (h₀ : ∀ y,(0,y)∈Ω → C (0,y)=o+E y)
    (hF : ∀ a b,Matrix.toBilin' P6619.eta (frameColumn u E a)
      (frameColumn u E b)=P6619.eta a b)
    (r d : ℝ) (hr : 0<r) (hrd : r<d)
    (hbase : ∀ y∈Metric.closedBall (0 : Space) d,(0,y)∈Ω) :
    ∃ R : ℝ → ℝ,R 0=r ∧ ContDiff ℝ 1 R ∧
      (∀ᶠ e in 𝓝 (0:ℝ),gramVolume
        (actualGram (P6614.metric s hbar GN) (radiusEmbedding C R r)) r e=
          gramVolume (actualGram (P6614.metric s hbar GN) C) r 0) ∧
      HasDerivAt (fun e=>(1/(4*GN*hbar))*gramArea
        (actualGram (P6614.metric s hbar GN) (radiusEmbedding C R r)) r e)
        (-(2*Real.pi/hbar)*P6658Source.ckEnergy s hbar o u E r) 0 := by
  have hhs := P6614.actual_metric_smooth s hbar GN
  have hsym := actual_fourier_metric_symmetric s hbar GN
  have hE : ∀ i j,Matrix.toBilin' P6619.eta (E (P6658.spatialBasis i))
      (E (P6658.spatialBasis j))=if i=j then 1 else 0 := by
    intro i j
    simpa only [frameColumn,P6619.eta,P6614.sign,Option.some.injEq] using hF (some i) (some j)
  obtain ⟨R,hR₀,hRc,hfix,harea⟩ := actual_local_fixed_volume_geometric_weighted_return
    (P6614.metric s hbar GN) (fun a b=>(hhs a b).of_le (by exact WithTop.coe_le_coe.2 (show (2 : ℕ∞) ≤ ⊤ from le_top))) hsym
      C Ω hΩ hC o E h₀ hE r d hr hrd hbase
  have hpoint (y : Space) : P6658.spatialDivergence
      (P6658.constraintField (referenceSpatialJet (P6614.metric s hbar GN) o E)) y=
      (16*Real.pi*GN)*Matrix.toBilin' (P6614.stress s hbar (o+E y)) u u := by
    rw [actual_flat_gauss_return (P6614.metric s hbar GN) hhs hsym o u E hF,
      P6614.actual_fourier_einstein_tensor]
    simp only [LinearMap.smul_apply,smul_eq_mul]
    ring
  have hvalue : (-(1/2:ℝ)*(∫ y in Metric.closedBall (0 : Space) r,
      P6658.ckWeight r y*P6658.spatialDivergence
        (P6658.constraintField (referenceSpatialJet (P6614.metric s hbar GN) o E)) y))=
      -8*Real.pi*GN*P6658Source.ckEnergy s hbar o u E r := by
    simp_rw [hpoint]
    unfold P6658Source.ckEnergy
    have he : (fun y : Space=>P6658.ckWeight r y*((16*Real.pi*GN)*
        Matrix.toBilin' (P6614.stress s hbar (o+E y)) u u))=
      (fun y=>(16*Real.pi*GN)*(P6658Source.ballWeight r y*
        Matrix.toBilin' (P6614.stress s hbar (o+E y)) u u)) := by
      funext y
      unfold P6658.ckWeight P6658Source.ballWeight
      ring
    rw [he,integral_const_mul]
    ring
  rw [hvalue] at harea
  refine ⟨R,hR₀,hRc,hfix,?_⟩
  have hη:=harea.const_mul (1/(4*GN*hbar))
  convert hη using 1
  field_simp [hhbar.ne',hGN.ne']
  <;> ring

end SixBirdsQGGR.Continuum.P6658Einstein
end

