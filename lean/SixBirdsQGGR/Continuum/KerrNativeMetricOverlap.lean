import SixBirdsQGGR.Continuum.KerrNativeJointCompactReadout
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Matrix.Normed

/-!
P5849 / original V2.C2.FAMILY / JOINT / CONSUMPTION.
SOURCE ONLY: root owns compilation, axioms and acceptance.
Two independently decoded TRUE charts, the SAME original stage, and every
fixed compact overlap. All labels/orders/weights are those of the parents.
No finite-stage gluing or regularity of piecewise constant decoders is claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators Manifold ENNReal Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2KerrNativeMetricOverlap
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAllChartLocalConnection
open C2KerrNativeCompactMetricReadout
open C2KerrNativeJointCompactReadout
open C2KerrNativeDensityTransport (coefficientMatrix transition jacobian)

abbrev Coord := C2FiniteMetricReconstruction.Coord
abbrev Mat := C2FiniteMetricReconstruction.Mat

variable (P : Parameters) (a b : Piece) (p q : Sphere)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- The overlap is the TRUE open-partial-homeomorphism source. -/
theorem overlap_iff (u : Coord) :
    u ∈ (transition P a p b q).source ↔
      u ∈ (allChart P a p).target ∧
        allParameter P a p u ∈ (allChart P b q).source := by
  change (u ∈ (allChart P a p).target ∧
    (allChart P a p).symm u ∈ (allChart P b q).source) ↔ _
  rw [allChart_inverse]

/-- The coordinate transition differential is the actual native differential
under both true inverse charts; no Jacobian identity is a premise. -/
theorem native_derivative_transport (u : Coord)
    (hu : u ∈ (transition P a p b q).source) (v : Coord) :
    mfderiv C2KerrNativeEulerCoordinates.CoordinateModel
      C2GlobalSphere.ProductModel (allParameter P b q)
      (transition P a p b q u) (fderiv ℝ (transition P a p b q) u v) =
    allDerivativeEquiv P a p u
      ((C2KerrNativeDensityTransport.transition_source_data P a p b q u hu).1) v := by
  rw [allDerivativeEquiv_apply]
  exact C2KerrNativeDensityTransport.parameter_chain P a p b q u hu v

theorem transition_continuousOn :
    ContinuousOn (transition P a p b q) (transition P a p b q).source := by
  intro u hu
  exact (C2KerrNativeDensityTransport.transition_analyticAt P a p b q u hu).continuousAt.continuousWithinAt

/-- Analyticity of the TRUE transition earns continuity of every actual
Jacobian coefficient, hence of its elementwise matrix value. -/
theorem jacobian_continuousAt (u : Coord)
    (hu : u ∈ (transition P a p b q).source) :
    ContinuousAt (jacobian P a p b q) u := by
  have hd : ContinuousAt (fderiv ℝ (transition P a p b q)) u :=
    ((C2KerrNativeDensityTransport.transition_analyticAt P a p b q u hu).fderiv_right
      (m := 0) (by simp)).continuousAt
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  simpa (config := {congrConsts := false}) only [C2KerrNativeDensityTransport.jacobian_apply] using
    (continuous_apply i).continuousAt.comp
      (hd.clm_apply (continuousAt_const :
        ContinuousAt (fun _ : Coord => C2KerrNativeEulerCoordinates.coordinateVector j) u))

theorem jacobian_continuousOn :
    ContinuousOn (jacobian P a p b q) (transition P a p b q).source := by
  intro u hu
  exact (jacobian_continuousAt P a b p q u hu).continuousWithinAt

/-- Includes EMPTY compact overlaps: no Nonempty hypothesis or native
auxiliary properness occurs. Compactness is purely coordinate compactness. -/
theorem compact_overlap_geometry (K : Set Coord) (hK : IsCompact K)
    (hsub : K ⊆ (transition P a p b q).source) :
    IsCompact (transition P a p b q '' K) ∧
      (transition P a p b q '' K ⊆ (allChart P b q).target) ∧
      ∃ L : ℝ, 0 < L ∧ ∀ u ∈ K, ‖jacobian P a p b q u‖ ≤ L := by
  have hc := (transition_continuousOn P a b p q).mono hsub
  have hj := (jacobian_continuousOn P a b p q).mono hsub
  obtain ⟨L,hL,hbound⟩ :=
    (hK.image_of_continuousOn hj).isBounded.exists_pos_norm_le
  refine ⟨hK.image_of_continuousOn hc,?_,L,hL,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact C2KerrNativeDensityTransport.transition_mem_right P a p b q u (hsub hu)
  · intro u hu
    exact hbound _ (mem_image_of_mem _ hu)

/-- Deterministic pullback. This reads the TRUE transition Jacobian as
comparison metadata; it does not claim a new finite observational metric. -/
def pullback (J H : Mat) : Mat := J.transpose * H * J

theorem pullback_sub (J H G : Mat) :
    pullback J (H-G) = pullback J H - pullback J G := by
  simp (config := {congrConsts := false}) only [pullback,Matrix.mul_sub,Matrix.sub_mul]

/-- Elementwise sup norm multiplication costs dimension four. -/
theorem matrix_mul_bound (A B : Mat) : ‖A*B‖ ≤ 4*‖A‖*‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  calc
    ‖(A*B) i j‖ = ‖∑ r : Fin 4, A i r * B r j‖ := by rw [Matrix.mul_apply]
    _ ≤ ∑ r : Fin 4, ‖A i r * B r j‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Fin 4, ‖A‖*‖B‖ := by
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = 4*‖A‖*‖B‖ := by simp; ring

theorem pullback_bound (J H : Mat) (L : ℝ) (hL : 0 ≤ L) (hJ : ‖J‖ ≤ L) :
    ‖pullback J H‖ ≤ 16*L^2*‖H‖ := by
  calc
    ‖pullback J H‖ ≤ 4*‖J.transpose*H‖*‖J‖ := matrix_mul_bound _ _
    _ ≤ 4*(4*‖J.transpose‖*‖H‖)*‖J‖ := by
      gcongr
      exact matrix_mul_bound _ _
    _ = 16*‖J‖^2*‖H‖ := by rw [Matrix.norm_transpose]; ring
    _ ≤ 16*L^2*‖H‖ := by
      gcongr
      all_goals assumption

/-- Independent quantitative transport law. Its hypotheses are paid by the
actual native covariance/compact-Jacobian/packet laws in the main theorem. -/
theorem transport_error (D E G H J : Mat) (L ε : ℝ)
    (hL : 0 ≤ L) (hJ : ‖J‖ ≤ L) (hcov : G = pullback J H)
    (hD : dist D G ≤ ε) (hE : dist E H ≤ ε) :
    ‖D-pullback J E‖ ≤ (1+16*L^2)*ε := by
  have he : D-pullback J E = (D-G)+pullback J (H-E) := by
    rw [pullback_sub,hcov]
    abel
  calc
    ‖D-pullback J E‖ = ‖(D-G)+pullback J (H-E)‖ := congrArg norm he
    _ ≤ ‖D-G‖+‖pullback J (H-E)‖ := norm_add_le _ _
    _ ≤ ‖D-G‖ + 16*L^2*‖H-E‖ :=
      add_le_add le_rfl (pullback_bound J (H-E) L hL hJ)
    _ = dist D G + 16*L^2*dist E H := by
      rw [dist_eq_norm,dist_eq_norm,norm_sub_rev E H]
    _ ≤ ε+16*L^2*ε :=
      add_le_add hD (mul_le_mul_of_nonneg_left hE (by positivity))
    _ = (1+16*L^2)*ε := by ring

/-- The SAME native metric supplies all sixteen covariance identities. The
accepted proof derives this from parameter_chain and native pairings. -/
theorem actual_coefficient_pullback (u : Coord)
    (hu : u ∈ (transition P a p b q).source) :
    coefficientMatrix P a p u =
      pullback (jacobian P a p b q u)
        (coefficientMatrix P b q (transition P a p b q u)) :=
  C2KerrNativeDensityTransport.coefficient_covariance P a p b q u hu

/-- Full matrix overlap defect of the two actual finite-data fields. -/
def overlapDefect (D E : Coord → Mat) (u : Coord) : Mat :=
  D u-pullback (jacobian P a p b q u) (E (transition P a p b q u))

/-- MAIN actual applicability: finite covers/cutoffs BEFORE every extra bound
B and EVERY dominating supplied ORIGINAL S. Fresh packets in BOTH true charts
are selected at literally S(k). No decoder limit/Jacobian/covariance is assumed.
The transformed FULL matrix defect tends uniformly to zero, hence all16
coefficients. Genuine target/source inclusion is encoded by hsub. -/
theorem native_compact_metric_overlap
    (K : Set Coord) (hK : IsCompact K)
    (hsub : K ⊆ (transition P a p b q).source) :
    ∃ (L : ℝ) (C₁ : ℕ → Finset K) (r₁ : (k : ℕ) → C₁ k → ℝ)
      (C₂ : ℕ → Finset (transition P a p b q '' K))
      (r₂ : (k : ℕ) → C₂ k → ℝ) (N : ℕ → ℕ),
      0 < L ∧ (∀ u ∈ K, ‖jacobian P a p b q u‖ ≤ L) ∧
      (∀ k c, 0 < r₁ k c) ∧
      (∀ k u, u ∈ K → ∃ c : C₁ k, dist u c.val.val < r₁ k c) ∧
      (∀ k c, 0 < r₂ k c) ∧
      (∀ k u, u ∈ transition P a p b q '' K →
        ∃ c : C₂ k, dist u c.val.val < r₂ k c) ∧
      ∀ B S : ℕ → ℕ, (∀ k, max (max k (N k)) (B k) ≤ S k) →
        ∃ (D₁ : (k : ℕ) → (c : C₁ k) → FinitePacket P a p c.val.val (S k))
          (D₂ : (k : ℕ) → (c : C₂ k) → FinitePacket P b q c.val.val (S k)),
          Tendsto S atTop atTop ∧
          (∀ k c, ValidPacket P a p c.val.val (S k) (D₁ k c)) ∧
          (∀ k c, ValidPacket P b q c.val.val (S k) (D₂ k c)) ∧
          TendstoUniformlyOn
            (fun k => compactReadout P a p K (C₁ k) (r₁ k) (S k) (D₁ k))
            (coefficientMatrix P a p) atTop K ∧
          TendstoUniformlyOn
            (fun k => compactReadout P b q (transition P a p b q '' K)
              (C₂ k) (r₂ k) (S k) (D₂ k))
            (coefficientMatrix P b q) atTop (transition P a p b q '' K) ∧
          (∀ k u, u ∈ K →
            ‖overlapDefect P a b p q
              (compactReadout P a p K (C₁ k) (r₁ k) (S k) (D₁ k))
              (compactReadout P b q (transition P a p b q '' K)
                (C₂ k) (r₂ k) (S k) (D₂ k)) u‖ ≤
              (1+16*L^2)*(2/((k : ℝ)+1))) ∧
          TendstoUniformlyOn
            (fun k => overlapDefect P a b p q
              (compactReadout P a p K (C₁ k) (r₁ k) (S k) (D₁ k))
              (compactReadout P b q (transition P a p b q '' K)
                (C₂ k) (r₂ k) (S k) (D₂ k)))
            (fun _ => (0 : Mat)) atTop K ∧
          (∀ i j : Fin 4, TendstoUniformlyOn
            (fun k u => overlapDefect P a b p q
              (compactReadout P a p K (C₁ k) (r₁ k) (S k) (D₁ k))
              (compactReadout P b q (transition P a p b q '' K)
                (C₂ k) (r₂ k) (S k) (D₂ k)) u i j)
            (fun _ => (0 : ℝ)) atTop K) := by
  obtain ⟨hK₂,hsub₂,L,hL,hJ⟩ := compact_overlap_geometry P a b p q K hK hsub
  have hsub₁ : K ⊆ (allChart P a p).target := by
    intro u hu
    exact (C2KerrNativeDensityTransport.transition_source_data P a p b q u (hsub hu)).1
  obtain ⟨C₁,r₁,N₁,hr₁,hcover₁,H₁⟩ :=
    compact_metric_for_every_dominating_stage P a p K hK hsub₁
  obtain ⟨C₂,r₂,N₂,hr₂,hcover₂,H₂⟩ :=
    compact_metric_for_every_dominating_stage P b q (transition P a p b q '' K) hK₂ hsub₂
  let N : ℕ → ℕ := fun k => max (N₁ k) (N₂ k)
  refine ⟨L,C₁,r₁,C₂,r₂,N,hL,hJ,hr₁,hcover₁,hr₂,hcover₂,?_⟩
  intro B S hS
  have hS₁ (k : ℕ) : max (max k (N₁ k)) (B k) ≤ S k := by
    have hh := hS k
    dsimp only [N] at hh
    omega
  have hS₂ (k : ℕ) : max (max k (N₂ k)) (B k) ≤ S k := by
    have hh := hS k
    dsimp only [N] at hh
    omega
  obtain ⟨D₁,hcof,hvalid₁,herror₁,huniform₁,_⟩ := H₁ B S hS₁
  obtain ⟨D₂,_,hvalid₂,herror₂,huniform₂,_⟩ := H₂ B S hS₂
  let F : ℕ → Coord → Mat := fun k =>
    overlapDefect P a b p q
      (compactReadout P a p K (C₁ k) (r₁ k) (S k) (D₁ k))
      (compactReadout P b q (transition P a p b q '' K)
        (C₂ k) (r₂ k) (S k) (D₂ k))
  have herr (k : ℕ) (u : Coord) (hu : u ∈ K) :
      ‖F k u‖ ≤ (1+16*L^2)*(2/((k : ℝ)+1)) := by
    exact transport_error _ _ _ _ _ L (2/((k : ℝ)+1)) hL.le (hJ u hu)
      (actual_coefficient_pullback P a b p q u (hsub hu))
      (herror₁ k u hu).le (herror₂ k _ (mem_image_of_mem _ hu)).le
  have hlim : Tendsto (fun k : ℕ => (1+16*L^2)*(2/((k : ℝ)+1)))
      atTop (𝓝 (0 : ℝ)) := by
    have ht : Tendsto (fun k : ℕ => 1/((k : ℝ)+1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hh : Tendsto
        (fun k : ℕ => (1+16*L^2)*(2*(1/((k : ℝ)+1)))) atTop
        (𝓝 ((1+16*L^2)*(2*(0 : ℝ)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul ht)
    simpa (config := {congrConsts := false}) only [mul_zero,mul_one_div] using hh
  have huniform : TendstoUniformlyOn F (fun _ => (0 : Mat)) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with k hk
    intro u hu
    simpa (config := {congrConsts := false}) only [dist_zero_left] using (herr k u hu).trans_lt hk
  refine ⟨D₁,D₂,hcof,hvalid₁,hvalid₂,huniform₁,huniform₂,herr,huniform,?_⟩
  intro i j
  have heval : UniformContinuous (fun M : Mat => M i j) :=
    (Pi.uniformContinuous_proj (fun _ : Fin 4 => ℝ) j).comp
      (Pi.uniformContinuous_proj (fun _ : Fin 4 => Fin 4 → ℝ) i)
  simpa (config := {congrConsts := false}) only [Function.comp_def,Matrix.zero_apply] using
    heval.comp_tendstoUniformlyOn huniform

end SixBirdsQGGR.Continuum.C2KerrNativeMetricOverlap
end
