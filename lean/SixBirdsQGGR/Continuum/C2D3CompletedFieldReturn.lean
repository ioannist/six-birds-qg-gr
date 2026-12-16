import SixBirdsQGGR.Continuum.C2CompletedHilbertTensor
import SixBirdsQGGR.Continuum.C2D3DistributedField

/-!
V2.C2.JOINT. SOURCE ONLY / UNCOMPILED.
Actual D3 source ket, completed tensor field, finite source/site coefficient
return, and fixed-M strong convergence for every original chart point.
The promoted site alphabet is Option Physical × Option Physical × Fin 2.
It is not identified with the old anchored field. Fixed bounded operators
are mathematical readouts, not automatically admitted physical protocols.
No C1 assertion, derivative interchange, or mass-independent Hilbert space.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set MeasureTheory Filter
open scoped Topology BigOperators InnerProductSpace TensorProduct ComplexConjugate
open scoped Matrix Kronecker Classical ENNReal

namespace SixBirdsQGGR.Continuum.C2D3CompletedFieldReturn
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion C2GlobalNativeSampling
open C2D3DistributedField

abbrev Physical := D3CountingMatter.Physical
abbrev Internal := Physical × Physical
abbrev InternalHilbert := EuclideanSpace ℂ Internal

/-- Original logical Schmidt pair times original ancillary edge Schmidt pair.
Neither internal register is replaced by an event/particle-number label. -/
def sourceAmplitude (z : D3CountingMatter.Parameter) (b : Internal) : ℂ :=
  D3CountingMatter.schmidt z.2 (b.1.2.1, b.2.2.1) *
    D3CountingMatter.schmidt z.1 (b.1.2.2, b.2.2.2)

def sourceKet (z : D3CountingMatter.Parameter) : InternalHilbert :=
  WithLp.toLp 2 (sourceAmplitude z)

/-- Actual source entries, proved by the original OAQEC entry formula. -/
theorem fullState_entry (z : D3CountingMatter.Parameter) (a b : Internal) :
    (D3CountingMatter.fullState z.1 z.2).matrix a b =
      sourceAmplitude z a * star (sourceAmplitude z b) := by
  rcases a with ⟨⟨⟨⟩,i,e⟩,⟨⟨⟩,j,f⟩⟩
  rcases b with ⟨⟨⟨⟩,k,g⟩,⟨⟨⟩,l,h⟩⟩
  simp (config := {congrConsts := false}) only [D3CountingMatter.fullState, OAQEC.encode, Density.encode,
    OAQEC.encoded_entry, D3CountingMatter.edgeKet, D3CountingMatter.logicalState,
    Density.reindex, D3CountingMatter.pair, Density.pure, Matrix.vecMulVec,
    sourceAmplitude, star_mul]
  change D3CountingMatter.schmidt z.1 (e, f) *
      (D3CountingMatter.schmidt z.2 (i, j) * star (D3CountingMatter.schmidt z.2 (k, l))) *
      star (D3CountingMatter.schmidt z.1 (g, h)) = _
  ring

theorem sourceAmplitude_normalized (z : D3CountingMatter.Parameter) :
    (∑ b, sourceAmplitude z b * star (sourceAmplitude z b)) = 1 := by
  have h := (D3CountingMatter.fullState z.1 z.2).trace_one
  change (∑ b, (D3CountingMatter.fullState z.1 z.2).matrix b b) = 1 at h
  simpa (config := {congrConsts := false}) only [fullState_entry] using h

theorem sourceKet_unit (z : D3CountingMatter.Parameter) : ‖sourceKet z‖ = 1 := by
  have hi : inner ℂ (sourceKet z) (sourceKet z) = 1 := by
    simpa (config := {congrConsts := false}) only [PiLp.inner_apply, sourceKet, RCLike.inner_apply, mul_comm]
      using sourceAmplitude_normalized z
  have hn : ‖sourceKet z‖ ^ 2 = 1 := by
    calc
      _ = RCLike.re (inner ℂ (sourceKet z) (sourceKet z)) :=
        norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = 1 := by rw [hi]; rfl
  nlinarith [norm_nonneg (sourceKet z)]

/-- Purity is derived from actual entries, never assumed as an endpoint field. -/
theorem fullState_pure (z : D3CountingMatter.Parameter) :
    D3CountingMatter.fullState z.1 z.2 =
      Density.pure (sourceAmplitude z) (sourceAmplitude_normalized z) := by
  cases hρ : D3CountingMatter.fullState z.1 z.2 with
  | mk A hA ht =>
    have h : A = Matrix.vecMulVec (sourceAmplitude z) (star (sourceAmplitude z)) := by
      ext a b
      simpa (config := {congrConsts := false}) only [hρ] using fullState_entry z a b
    cases h
    rfl

theorem sourceKet_continuousAt (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) : ContinuousAt sourceKet z := by
  apply (PiLp.continuous_toLp 2 (fun _ : Internal => ℂ)).continuousAt.comp
  apply continuousAt_pi.mpr
  intro b
  exact ((D3CountingMatter.bond_entry_differentiableAt ⟨hz.2.2.1,hz.2.2.2⟩
      b.1.2.1 b.2.2.1).continuousAt.comp continuous_snd.continuousAt).mul
    ((D3CountingMatter.bond_entry_differentiableAt ⟨hz.1,hz.2.1⟩
      b.1.2.2 b.2.2.2).continuousAt.comp continuous_fst.continuousAt)

theorem actual_sourceKet_tendsto (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    Tendsto (fun n => sourceKet (finiteParameter M hM z hz n)) atTop (𝓝 (sourceKet z)) :=
  (sourceKet_continuousAt z hz).tendsto.comp
    (C2NativeDistributedRegionModes.finiteRecoveredParameter_tendsto M hM z hz)

abbrev H (M : ℝ) (hM : 0 < M) := C2NativeLocalizedQuantum.H M hM

/-- Fixed in n for EACH M>0; a genuine completed Hilbert tensor product. -/
abbrev K (M : ℝ) (hM : 0 < M) :=
  C2CompletedHilbertTensor.Completed (A := InternalHilbert)
    (B := H M hM) (C := H M hM) (D := H M hM)

abbrev FiniteSource (M : ℝ) (hM : 0 < M) (n : ℕ) :=
  Source (E := Sample M hM n) (P := Physical)

def commonCodeBasis (M : ℝ) (hM : 0 < M) (n : ℕ) : FiniteSource M hM n → K M hM :=
  C2CompletedHilbertTensor.codeBasis (C2NativeLocalizedQuantum.stageIsometry M hM n)

/-- The actual full finite Source space embeds isometrically, including the
zero-weight labels retained by the original stage isometry. -/
def fieldIsometry (M : ℝ) (hM : 0 < M) (n : ℕ) :
    EuclideanSpace ℂ (FiniteSource M hM n) →ₗᵢ[ℂ] K M hM :=
  C2CompletedHilbertTensor.codeIsometry (C2NativeLocalizedQuantum.stageIsometry M hM n)

/-- The generic completed tensor lift specializes to the ACTUAL J_n on each
of the three spatial factors, preserving both original internal registers. -/
def completedStageIsometry (M : ℝ) (hM : 0 < M) (n : ℕ) :
    C2CompletedHilbertTensor.Completed (A := InternalHilbert)
      (B := EuclideanSpace ℂ (Sample M hM n))
      (C := EuclideanSpace ℂ (Sample M hM n))
      (D := EuclideanSpace ℂ (Sample M hM n)) →ₗᵢ[ℂ] K M hM :=
  C2CompletedHilbertTensor.completedMap (LinearIsometry.id)
    (C2NativeLocalizedQuantum.stageIsometry M hM n)
    (C2NativeLocalizedQuantum.stageIsometry M hM n)
    (C2NativeLocalizedQuantum.stageIsometry M hM n)

def embeddedMode (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (i : Fin 2) : H M hM :=
  C2NativeLocalizedQuantum.stageIsometry M hM n (actualMode M hM z hz n i)

def embeddedMarker (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) : H M hM :=
  C2NativeLocalizedQuantum.stageIsometry M hM n (actualMarker M hM z hz n)

def limitRaw (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) : C2NativeLocalizedQuantum.Bulk M hM :=
  C2NativeDistributedRegionModes.rawMode M hM (actualRegion M hM z hz i)
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i)

def limitMode (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (i : Fin 2) : H M hM :=
  C2NativeLocalizedQuantum.bulkEmbedding M hM (C2NativeLocalizedQuantum.normalize
    (limitRaw M hM z hz i))

def limitMarker (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) : H M hM :=
  C2NativeLocalizedQuantum.bulkEmbedding M hM (C2NativeLocalizedQuantum.normalize
    (limitRaw M hM z hz 0 + limitRaw M hM z hz 1))

theorem actualRegion_real_mass (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (i : Fin 2) :
    (nativeMeasure M hM).real (actualRegion M hM z hz i) = D3CountingMatter.atomMass z i := by
  change (nativeMeasure M hM).real (C2D3MovingNativeRegions.eventRegion M hM z hz i) = _
  rw [measureReal_def, C2D3MovingNativeRegions.eventRegion_mass,
    ENNReal.toReal_ofReal (D3CountingMatter.atomMass_positive hz i).le]

theorem limitRaw_norm_sq (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (i : Fin 2) :
    ‖limitRaw M hM z hz i‖ ^ 2 = D3CountingMatter.atomMass z i := by
  rw [limitRaw, C2NativeDistributedRegionModes.rawMode_norm_sq, actualRegion_real_mass]

theorem limitRaw_orthogonal (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    inner ℂ (limitRaw M hM z hz 0) (limitRaw M hM z hz 1) = 0 :=
  C2NativeDistributedRegionModes.rawMode_inner_zero M hM
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 0)
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz 1)
    (C2D3MovingNativeRegions.regions_disjoint M hM z hz)

theorem limitRaw_sum_norm_sq (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ‖limitRaw M hM z hz 0 + limitRaw M hM z hz 1‖ ^ 2 =
      D3CountingMatter.atomMass z 0 + D3CountingMatter.atomMass z 1 := by
  rw [norm_add_sq (𝕜 := ℂ), limitRaw_orthogonal]
  simp (config := {congrConsts := false}) only [RCLike.zero_re, mul_zero, add_zero]
  rw [limitRaw_norm_sq, limitRaw_norm_sq]

theorem limitRaw_sum_ne_zero (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    limitRaw M hM z hz 0 + limitRaw M hM z hz 1 ≠ 0 := by
  intro he
  have hn := limitRaw_sum_norm_sq M hM z hz
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
  linarith [D3CountingMatter.atomMass_positive hz 0, D3CountingMatter.atomMass_positive hz 1]

theorem limitMode_unit (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (i : Fin 2) :
    ‖limitMode M hM z hz i‖ = 1 := by
  rw [limitMode, LinearIsometry.norm_map]
  apply C2NativeLocalizedQuantum.normalize_norm
  intro he
  have hn := limitRaw_norm_sq M hM z hz i
  rw [he, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
  linarith [D3CountingMatter.atomMass_positive hz i]

theorem limitMarker_unit (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ‖limitMarker M hM z hz‖ = 1 := by
  rw [limitMarker, LinearIsometry.norm_map]
  exact C2NativeLocalizedQuantum.normalize_norm _ (limitRaw_sum_ne_zero M hM z hz)

private theorem map_normalize {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (J : E →ₗᵢ[ℂ] F) (u : E) :
    J (C2NativeLocalizedQuantum.normalize u) = C2NativeLocalizedQuantum.normalize (J u) := by
  simp (config := {congrConsts := false}) only [C2NativeLocalizedQuantum.normalize, J.map_smul, J.norm_map]

private theorem normalize_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : ℕ → E} {v : E} (hu : Tendsto u atTop (𝓝 v)) (hv : v ≠ 0) :
    Tendsto (fun n => C2NativeLocalizedQuantum.normalize (u n)) atTop
      (𝓝 (C2NativeLocalizedQuantum.normalize v)) := by
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  exact (((Complex.continuous_ofReal.tendsto _).comp hu.norm).inv₀ hn).smul hu

theorem embeddedMode_tendsto (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (i : Fin 2) :
    Tendsto (fun n => embeddedMode M hM z hz n i) atTop (𝓝 (limitMode M hM z hz i)) := by
  exact C2NativeDistributedRegionModes.normalized_region_commonH_tendsto M hM _
    (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i)
    (C2D3MovingNativeRegions.eventRegion_frontier_zero M hM z hz i)
    (by
      change 0 < (nativeMeasure M hM).real (actualRegion M hM z hz i)
      rw [actualRegion_real_mass]
      exact D3CountingMatter.atomMass_positive hz i)

/-- The actual normalized SUM marker converges. No continuum marker
coefficients are inserted into the finite state. -/
theorem embeddedMarker_tendsto (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    Tendsto (fun n => embeddedMarker M hM z hz n) atTop (𝓝 (limitMarker M hM z hz)) := by
  have hraw (i : Fin 2) : Tendsto (fun n =>
      C2NativeLocalizedQuantum.stageIsometry M hM n (actualRawKet M hM z hz n i))
      atTop (𝓝 (C2NativeLocalizedQuantum.bulkEmbedding M hM (limitRaw M hM z hz i))) := by
    have he (n : ℕ) :
        C2NativeLocalizedQuantum.stageIsometry M hM n (actualRawKet M hM z hz n i) =
          C2NativeLocalizedQuantum.bulkEmbedding M hM
            (C2NativeDistributedRegionModes.finiteRawMode M hM n
              (actualRegion M hM z hz i)
              (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i)) :=
      C2NativeDistributedRegionModes.finite_region_isometry_return M hM n _
        (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i)
    simp_rw (config := {congrConsts := false}) [he]
    exact (C2NativeLocalizedQuantum.bulkEmbedding M hM).continuous.tendsto _ |>.comp
      (C2NativeDistributedRegionModes.finiteRawMode_tendsto M hM _
        (C2D3MovingNativeRegions.eventRegion_compact M hM z hz i)
        (C2D3MovingNativeRegions.eventRegion_frontier_zero M hM z hz i))
  have hsum := (hraw 0).add (hraw 1)
  have hn : C2NativeLocalizedQuantum.bulkEmbedding M hM (limitRaw M hM z hz 0) +
      C2NativeLocalizedQuantum.bulkEmbedding M hM (limitRaw M hM z hz 1) ≠ 0 := by
    rw [← map_add]
    exact (C2NativeLocalizedQuantum.bulkEmbedding M hM).injective.ne
      (limitRaw_sum_ne_zero M hM z hz)
  have ht := normalize_tendsto hsum hn
  change Tendsto (fun n => C2NativeLocalizedQuantum.stageIsometry M hM n
      (C2NativeLocalizedQuantum.normalize
        (actualRawKet M hM z hz n 0 + actualRawKet M hM z hz n 1))) atTop
    (𝓝 (C2NativeLocalizedQuantum.bulkEmbedding M hM
      (C2NativeLocalizedQuantum.normalize (limitRaw M hM z hz 0 + limitRaw M hM z hz 1))))
  simp_rw (config := {congrConsts := false}) [map_normalize, map_add]
  exact ht

/-- Finite coefficients of the SAME promoted field, with actual z_n. -/
def finiteAmplitude (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) (r : FiniteSource M hM n) : ℂ :=
  sourceAmplitude (finiteParameter M hM z hz n) r.1 *
    actualPositionAmplitude M hM z hz n r.2

def finiteKet (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) : EuclideanSpace ℂ (FiniteSource M hM n) :=
  WithLp.toLp 2 (finiteAmplitude M hM z hz n)

def commonVector (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) : K M hM :=
  C2CompletedHilbertTensor.pure (sourceKet (finiteParameter M hM z hz n))
    (embeddedMode M hM z hz n 0) (embeddedMode M hM z hz n 1)
    (embeddedMarker M hM z hz n)

def finiteTensorVector (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    C2CompletedHilbertTensor.Completed (A := InternalHilbert)
      (B := EuclideanSpace ℂ (Sample M hM n))
      (C := EuclideanSpace ℂ (Sample M hM n))
      (D := EuclideanSpace ℂ (Sample M hM n)) :=
  C2CompletedHilbertTensor.pure (sourceKet (finiteParameter M hM z hz n))
    (actualMode M hM z hz n 0) (actualMode M hM z hz n 1) (actualMarker M hM z hz n)

theorem completedStageIsometry_actual (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    completedStageIsometry M hM n (finiteTensorVector M hM z hz n) =
      commonVector M hM z hz n := by
  exact C2CompletedHilbertTensor.completedMap_pure _ _ _ _ _ _ _ _

def limitVector (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) : K M hM :=
  C2CompletedHilbertTensor.pure (sourceKet z) (limitMode M hM z hz 0)
    (limitMode M hM z hz 1) (limitMarker M hM z hz)

/-- Genuine tensor-isometry identification with every finite coefficient. -/
theorem commonVector_isometry (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    fieldIsometry M hM n (finiteKet M hM z hz n) = commonVector M hM z hz n := by
  have he : finiteKet M hM z hz n = WithLp.toLp 2 (fun r : FiniteSource M hM n =>
      sourceKet (finiteParameter M hM z hz n) r.1 * actualMode M hM z hz n 0 r.2.1 *
      actualMode M hM z hz n 1 r.2.2.1 * actualMarker M hM z hz n r.2.2.2) := by
    ext r
    change sourceAmplitude (finiteParameter M hM z hz n) r.1 *
        (actualMode M hM z hz n 0 r.2.1 * actualMode M hM z hz n 1 r.2.2.1 *
          actualMarker M hM z hz n r.2.2.2) =
      sourceAmplitude (finiteParameter M hM z hz n) r.1 *
        actualMode M hM z hz n 0 r.2.1 * actualMode M hM z hz n 1 r.2.2.1 *
        actualMarker M hM z hz n r.2.2.2
    ring
  rw [he]
  exact C2CompletedHilbertTensor.code_product _ _ _ _ _

theorem commonVector_coefficient (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (r : FiniteSource M hM n) :
    inner ℂ (commonCodeBasis M hM n r) (commonVector M hM z hz n) =
      finiteAmplitude M hM z hz n r := by
  rw [← commonVector_isometry]
  exact C2CompletedHilbertTensor.code_coefficient _ _ _

/-- Tensor density before site encoding is exactly the outer product of the
finite coefficients, including every off-diagonal complex coherence. -/
theorem actual_tensor_density_outer (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : goodStage M hM z hz n) :
    ((D3CountingMatter.fullState (finiteParameter M hM z hz n).1
      (finiteParameter M hM z hz n).2).tensor
      (positionState _ _ _
        (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 0))
        (coefficient_weight_one _ (actualMode_unit M hM z hz n hg 1))
        (coefficient_weight_one _ (actualMarker_unit M hM z hz n hg)))).matrix =
      Matrix.vecMulVec (finiteAmplitude M hM z hz n)
        (star (finiteAmplitude M hM z hz n)) := by
  ext r s
  change (D3CountingMatter.fullState (finiteParameter M hM z hz n).1
      (finiteParameter M hM z hz n).2).matrix r.1 s.1 *
      (actualPositionAmplitude M hM z hz n r.2 *
        star (actualPositionAmplitude M hM z hz n s.2)) = _
  simp (config := {congrConsts := false}) only [fullState_entry, Matrix.vecMulVec,
    Matrix.of_apply, Pi.star_apply, finiteAmplitude, star_mul]
  ring

theorem actual_sourceDensityKernel_coefficient_return (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : goodStage M hM z hz n) (r s : FiniteSource M hM n) :
    sourceDensityKernel (actualFieldState M hM z hz n hg).matrix r s =
      inner ℂ (commonCodeBasis M hM n r) (commonVector M hM z hz n) *
        star (inner ℂ (commonCodeBasis M hM n s) (commonVector M hM z hz n)) := by
  rw [commonVector_coefficient, commonVector_coefficient]
  unfold actualFieldState
  rw [sourceDensityKernel_return, actual_tensor_density_outer M hM z hz n hg]
  rfl

/-- Literal ket in the full finite tensor-site alphabet. -/
def siteKet (M : ℝ) (hM : 0 < M) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (n : ℕ) :
    Config (E := Sample M hM n) (P := Physical) → ℂ :=
  siteEncoder *ᵥ finiteAmplitude M hM z hz n

private theorem encoded_outer {I J : Type*} [Fintype I]
    (W : CMatrix J I) (v : I → ℂ) :
    W * Matrix.vecMulVec v (star v) * W.conjTranspose =
      Matrix.vecMulVec (W *ᵥ v) (star (W *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  ext i j
  simp (config := {congrConsts := false}) [Matrix.vecMulVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Matrix.conjTranspose_apply, mul_comm]

/-- Exact density return for the SAME actual promoted site field. -/
theorem actual_site_density_return (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : goodStage M hM z hz n) :
    (actualFieldState M hM z hz n hg).matrix =
      Matrix.vecMulVec (siteKet M hM z hz n) (star (siteKet M hM z hz n)) := by
  change siteEncoder * _ * siteEncoder.conjTranspose = _
  rw [actual_tensor_density_outer M hM z hz n hg, encoded_outer]
  rfl

theorem siteKet_placement (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (r : FiniteSource M hM n) :
    siteKet M hM z hz n (placement r) = finiteAmplitude M hM z hz n r := by
  unfold siteKet
  delta C2D3DistributedField.siteEncoder
  simp (config := {congrConsts := false}) [basisEncoding, Matrix.mulVec, dotProduct,
    placement_injective.eq_iff]

theorem siteKet_zero_off_code (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (c : Config (E := Sample M hM n) (P := Physical))
    (hc : c ∉ Set.range (placement (E := Sample M hM n) (P := Physical))) :
    siteKet M hM z hz n c = 0 := by
  change ∑ r : FiniteSource M hM n, _ = 0
  apply Finset.sum_eq_zero
  intro r hr
  have he : c ≠ placement r := fun h => hc ⟨r, h.symm⟩
  delta C2D3DistributedField.siteEncoder
  simp (config := {congrConsts := false}) [basisEncoding, he]

/-- Same common-vector coefficient data reconstruct the actual site ket. -/
theorem siteKet_from_commonVector (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ) :
    siteKet M hM z hz n = siteEncoder *ᵥ (fun r =>
      inner ℂ (commonCodeBasis M hM n r) (commonVector M hM z hz n)) := by
  simp (config := {congrConsts := false}) only [commonVector_coefficient]
  rfl

theorem same_field_full_material_return (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : goodStage M hM z hz n) :
    materialKernel (actualFieldState M hM z hz n hg).matrix =
      (D3CountingMatter.fullState (finiteParameter M hM z hz n).1
        (finiteParameter M hM z hz n).2).matrix :=
  actual_full_material_return M hM z hz n hg

theorem commonVector_unit (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : goodStage M hM z hz n) : ‖commonVector M hM z hz n‖ = 1 := by
  simp (config := {congrConsts := false}) only [commonVector, C2CompletedHilbertTensor.pure_norm, sourceKet_unit,
    embeddedMode, embeddedMarker, LinearIsometry.norm_map,
    actualMode_unit M hM z hz n hg, actualMarker_unit M hM z hz n hg, one_mul]

theorem finiteKet_unit (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : goodStage M hM z hz n) : ‖finiteKet M hM z hz n‖ = 1 := by
  rw [← (fieldIsometry M hM n).norm_map, commonVector_isometry]
  exact commonVector_unit M hM z hz n hg

theorem siteKet_normalized (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) (n : ℕ)
    (hg : goodStage M hM z hz n) :
    (∑ c, siteKet M hM z hz n c * star (siteKet M hM z hz n c)) = 1 := by
  have ht := (actualFieldState M hM z hz n hg).trace_one
  rw [actual_site_density_return] at ht
  exact ht

theorem limitVector_unit (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ‖limitVector M hM z hz‖ = 1 := by
  simp (config := {congrConsts := false}) only [limitVector, C2CompletedHilbertTensor.pure_norm, sourceKet_unit,
    limitMode_unit, limitMarker_unit, one_mul]

theorem commonVector_eventually_unit (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    ∀ᶠ n in atTop, ‖commonVector M hM z hz n‖ = 1 := by
  filter_upwards [goodStage_eventually M hM z hz] with n hn
  exact commonVector_unit M hM z hz n hn

/-- Strong convergence for ALL M>0 and ALL original chart points; early zero
stages are totalized honestly and no positivity at those stages is asserted. -/
theorem commonVector_tendsto (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z) :
    Tendsto (commonVector M hM z hz) atTop (𝓝 (limitVector M hM z hz)) :=
  C2CompletedHilbertTensor.pure_tendsto (actual_sourceKet_tendsto M hM z hz)
    (embeddedMode_tendsto M hM z hz 0) (embeddedMode_tendsto M hM z hz 1)
    (embeddedMarker_tendsto M hM z hz)

/-- Every fixed bounded operator is a mathematical readout of this field.
This theorem carries no assertion of physical protocol admission. -/
theorem every_bounded_operator_tendsto (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (T : K M hM →L[ℂ] K M hM) :
    Tendsto (fun n => inner ℂ (commonVector M hM z hz n) (T (commonVector M hM z hz n)))
      atTop (𝓝 (inner ℂ (limitVector M hM z hz) (T (limitVector M hM z hz)))) := by
  have h := commonVector_tendsto M hM z hz
  exact h.inner (T.continuous.tendsto _ |>.comp h)

theorem every_bounded_operator_eventual_bound (M : ℝ) (hM : 0 < M)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (T : K M hM →L[ℂ] K M hM) :
    ∀ᶠ n in atTop,
      ‖inner ℂ (commonVector M hM z hz n) (T (commonVector M hM z hz n)) -
        inner ℂ (limitVector M hM z hz) (T (limitVector M hM z hz))‖ ≤
          2 * ‖T‖ * ‖commonVector M hM z hz n - limitVector M hM z hz‖ := by
  filter_upwards [commonVector_eventually_unit M hM z hz] with n hn
  exact C2CommonHilbert.operator_expectation_difference T _ _ hn (limitVector_unit M hM z hz)

end SixBirdsQGGR.Continuum.C2D3CompletedFieldReturn
end
