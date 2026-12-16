import SixBirdsQGGR.Continuum.FiniteMetricReconstruction
import SixBirdsQGGR.Continuum.KerrNativeSignedQuerySamples
import SixBirdsQGGR.Continuum.KerrNativePointwiseDensityReadout
import SixBirdsQGGR.Continuum.KerrAttachedLorentzianSignature

/-!
P5795 / original V2.C2.JOINT/FAMILY. SOURCE ONLY, UNCOMPILED, UNCOUNTED.

PENDING OWNER BINDINGS: P5785 FiniteMetricReconstruction and P5790
KerrNativeSignedQuerySamples are frozen source-only dependencies. P5771
KerrNativePointwiseDensityReadout is root ACCEPTED at P5783; its canonical
source/receipt hashes are pinned. Imports name the pending packets' intended
stable owners; this packet creates none of those owners.

Actual native applicability, not an assumed-sign assembly: the true reference
coefficient/frame bridge is proved from accepted actual metric statements;
original finite comparability earns strict signs (P5790); original selected
masses earn actual density (P5771). The finite-data selector then returns the
full matrix (P5785). All original queries AND selected mass in decoder k use
literally the SAME original stage s(t(k)). No sign/density/cone/metric limit is
an input to either final native reconstruction theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators Manifold ENNReal

namespace SixBirdsQGGR.Continuum.C2KerrNativeFiniteMetricReadout
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrAllChartLocalConnection
open C2KerrNativeEulerCoordinates (coordinateVector)
open C2FiniteMetricReconstruction (candidate feasible normalized density rescale StrictSignData ReferenceFrame)

abbrev Coord := C2FiniteMetricReconstruction.Coord
abbrev Mat := C2FiniteMetricReconstruction.Mat

variable (P : C2KerrCornerAttachment.Parameters) (a : Piece) (p : Sphere)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- ACTUAL sixteen coefficients, with symmetry earned from the native metric. -/
theorem actualMatrix_symmetric (u : Coord) :
    C2FiniteMetricReconstruction.Symmetric
      (C2KerrNativeDensityTransport.coefficientMatrix P a p u) := by
  intro i j
  exact entry_symmetric P a p u i j

theorem actualMatrix_ne_zero (u : Coord) (hu : u ∈ (allChart P a p).target) :
    C2KerrNativeDensityTransport.coefficientMatrix P a p u ≠ 0 := by
  intro hz
  have hd := C2KerrNativeDensityTransport.coefficientMatrix_det_ne_zero P a p u hu
  apply hd
  rw [hz]
  exact Matrix.det_zero (R := ℝ) (n := Fin 4) ⟨0⟩

/-- FULL bilinear coefficient return in the genuine derivative basis. -/
theorem actualMatrix_bilinear (u : Coord) (hu : u ∈ (allChart P a p).target)
    (v w : Coord) :
    Matrix.toBilin' (C2KerrNativeDensityTransport.coefficientMatrix P a p u) v w =
      metric P (allParameter P a p u)
        (allDerivativeEquiv P a p u hu v) (allDerivativeEquiv P a p u hu w) := by
  rw [actual_metric_return P a p u hu,Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change v i * entry P a p u i j * w j = entry P a p u i j * v i * w j
  ring

/-- Exact adapter for P5790's earned actual quadratic signs. -/
theorem actualMatrix_quad (u : Coord) (hu : u ∈ (allChart P a p).target) (v : Coord) :
    C2FiniteMetricReconstruction.quad
      (C2KerrNativeDensityTransport.coefficientMatrix P a p u) v =
        C2KerrNativeTimelikeSampling.coordinateNorm P a p u v := by
  rw [C2FiniteMetricReconstruction.quad,actualMatrix_bilinear P a p u hu,
    C2KerrNativeTimelikeSampling.coordinateNorm_return P a p u v hu]

/-- PROOF ONLY: true pointwise Lorentz frame transported to chart coordinates.
Neither the fixed probes, candidate nor observed readout uses this definition. -/
def actualReferenceFrame (u : Coord) (hu : u ∈ (allChart P a p).target) :
    Coord ≃ₗ[ℝ] Coord :=
  (C2KerrAttachedLorentzianSignature.globalFrame P (allParameter P a p u)).trans
    (allDerivativeEquiv P a p u hu).toLinearEquiv.symm

/-- Earn the reference congruence from full actual native pairing, not det. -/
theorem actualReferenceFrame_pairing (u : Coord) (hu : u ∈ (allChart P a p).target) :
    ReferenceFrame (C2KerrNativeDensityTransport.coefficientMatrix P a p u)
      (actualReferenceFrame P a p u hu) := by
  intro x y
  rw [actualMatrix_bilinear P a p u hu]
  have hx : allDerivativeEquiv P a p u hu (actualReferenceFrame P a p u hu x) =
      C2KerrAttachedLorentzianSignature.globalFrame P (allParameter P a p u) x := by
    exact (allDerivativeEquiv P a p u hu).apply_symm_apply _
  have hy : allDerivativeEquiv P a p u hu (actualReferenceFrame P a p u hu y) =
      C2KerrAttachedLorentzianSignature.globalFrame P (allParameter P a p u) y := by
    exact (allDerivativeEquiv P a p u hu).apply_symm_apply _
  rw [hx,hy,C2KerrAttachedLorentzianSignature.globalFrame_pairing,
    C2ConeVolumeMetricRigidity.lorentzForm_apply]

theorem actualMatrix_density (u : Coord) :
    density (C2KerrNativeDensityTransport.coefficientMatrix P a p u) =
      C2KerrNativeDensityTransport.density P a p u := rfl

/-- Literal finite ORIGINAL comparability table. No norm or metric argument. -/
def queryBits (u : Coord) (stage : ℕ → ℕ)
    (i j : (n : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u (stage n)) :
    ℕ → ℕ → Bool :=
  fun n m => C2KerrNativeSignedQuerySamples.signedQueryBool P a p u (stage n) (i n m) (j n m)

/-- The ORIGINAL selected-label mass divided by TRUE coordinate Lebesgue
volume. No reweighting, reference metric, frame or target scalar is an input. -/
def observedDensity (stage : ℕ → ℕ) (A : ℕ → Set (Attached P)) (d : ℕ → ℝ)
    (n : ℕ) : ℝ := C2KerrNativeRegionMass.selectedMass P (stage n) (A n) / d n

theorem observedDensity_nonneg (stage : ℕ → ℕ) (A : ℕ → Set (Attached P))
    (d : ℕ → ℝ) (n : ℕ) (hd : 0 ≤ d n) : 0 ≤ observedDensity P stage A d n :=
  div_nonneg (C2KerrNativeRegionMass.selectedMass_nonneg P (stage n) (A n)) hd

/-- The entire finite metric decoder. At precision k it reads only the first
k+1 actual comparability bits and one original selected-mass scalar at the
SAME original stage stage(t(k)). Early empty feasible classes and singular
candidate densities use the fixed/total defaults already defined in P5785. -/
def observedMatrix (u : Coord) (V : ℕ → Coord) (stage : ℕ → ℕ)
    (i j : (n : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u (stage n))
    (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (t : ℕ → ℕ) (k : ℕ) : Mat :=
  rescale (observedDensity P stage A d (t k))
    (candidate V (queryBits P a p u stage i j) k (t k))

theorem observedMatrix_symmetric (u : Coord) (V : ℕ → Coord) (stage : ℕ → ℕ)
    (i j : (n : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u (stage n))
    (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (t : ℕ → ℕ) (k : ℕ) :
    C2FiniteMetricReconstruction.Symmetric (observedMatrix P a p u V stage i j A d t k) := by
  have hs := C2FiniteMetricReconstruction.candidate_symmetric V
    (queryBits P a p u stage i j) k (t k)
  intro r c
  simp (config := {congrConsts := false}) only [observedMatrix,rescale,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,hs r c]

/-- Expansion makes the same ORIGINAL-stage identity literal at every k. -/
theorem observedMatrix_same_original_stage (u : Coord) (V : ℕ → Coord) (stage : ℕ → ℕ)
    (i j : (n : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u (stage n))
    (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (t : ℕ → ℕ) (k : ℕ) :
    observedMatrix P a p u V stage i j A d t k =
      rescale (C2KerrNativeRegionMass.selectedMass P (stage (t k)) (A (t k)) / d (t k))
        (candidate V (fun n m =>
          C2KerrNativeSignedQuerySamples.signedQueryBool P a p u (stage n) (i n m) (j n m))
          k (t k)) := rfl

/-- Matrix coefficients are evaluated on TRUE inverse-derivative coordinates.
This is the native pairing decoder, not an asserted native metric equality. -/
def nativePairing (u : Coord) (hu : u ∈ (allChart P a p).target) (M : Mat)
    (X Y : GlobalNative P (allParameter P a p u)) : ℝ :=
  Matrix.toBilin' M ((allDerivativeEquiv P a p u hu).symm X)
    ((allDerivativeEquiv P a p u hu).symm Y)

theorem nativePairing_actual (u : Coord) (hu : u ∈ (allChart P a p).target)
    (X Y : GlobalNative P (allParameter P a p u)) :
    nativePairing P a p u hu (C2KerrNativeDensityTransport.coefficientMatrix P a p u) X Y =
      metric P (allParameter P a p u) X Y := by
  unfold nativePairing
  rw [actualMatrix_bilinear P a p u hu]
  simp (config := {congrConsts := false}) only [ContinuousLinearEquiv.apply_symm_apply]

theorem bilinear_matrix_continuous (v w : Coord) :
    Continuous (fun M : Mat => Matrix.toBilin' M v w) := by
  simp_rw (config := {congrConsts := false}) [Matrix.toBilin'_apply]
  fun_prop

/-- Return from full matrix convergence to EVERY actual native pair. -/
theorem matrix_limit_native_pairing (u : Coord) (hu : u ∈ (allChart P a p).target)
    (M : ℕ → Mat)
    (hM : Tendsto M atTop (𝓝 (C2KerrNativeDensityTransport.coefficientMatrix P a p u)))
    (X Y : GlobalNative P (allParameter P a p u)) :
    Tendsto (fun k => nativePairing P a p u hu (M k) X Y) atTop
      (𝓝 (metric P (allParameter P a p u) X Y)) := by
  have hh := (bilinear_matrix_continuous
    ((allDerivativeEquiv P a p u hu).symm X)
    ((allDerivativeEquiv P a p u hu).symm Y)).tendsto
      (C2KerrNativeDensityTransport.coefficientMatrix P a p u) |>.comp hM
  change Tendsto (fun k => nativePairing P a p u hu (M k) X Y) atTop
    (𝓝 (nativePairing P a p u hu
      (C2KerrNativeDensityTransport.coefficientMatrix P a p u) X Y)) at hh
  rw [nativePairing_actual P a p u hu] at hh
  exact hh

/-- The constructed regions are independently lawful and the denominator is
TRUE positive finite coordinate volume. This predicate has no target density
or metric-convergence field; the main theorem CONSTRUCTS its witnesses. -/
def LawfulWindows (u : Coord) (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) : Prop :=
  ∀ n, (allChart P a p).symm u ∈ A n ∧ IsOpen (A n) ∧ MeasurableSet (A n) ∧
    IsCompact (closure (A n)) ∧ C2KerrNativeGlobalMeasure.nativeVolume P (frontier (A n)) = 0 ∧
    A n ⊆ (allChart P a p).source ∧
    C2KerrNativeGlobalMeasure.coordinateSet P a p (A n) ⊆ Metric.ball u (1/((n : ℝ)+1)) ∧
    d n = (volume (C2KerrNativeGlobalMeasure.coordinateSet P a p (A n))).toReal ∧
    0 < d n ∧ volume (C2KerrNativeGlobalMeasure.coordinateSet P a p (A n)) < ∞

/-- MAIN ACTUAL NATIVE CONSTRUCTION. No sign correctness, scalar-density limit,
cone equality, candidate limit or matrix limit is an input. All are earned
from actual finite original queries and actual original selected masses.

Quantifier order: construct windows/denominators and Nden, then query scales
and Nquery, then common ORIGINAL s=max(max(n,Nquery(n)),Nden(n)), then Nfit in
query-index n. EVERY later t(k)>=max(k,Nfit(k)) reconstructs the full ACTUAL
matrix from SAME-original-stage s(t(k)) observations. -/
theorem native_finite_metric_reconstruction
    (u : Coord) (hu : u ∈ (allChart P a p).target)
    (V : ℕ → Coord) (hV : DenseRange V) :
    ∃ (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (Nden : ℕ → ℕ)
      (δ : ℕ → ℝ) (Nquery : ℕ → ℕ) (s : ℕ → ℕ)
      (i j : (n : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u (s n))
      (Nfit : ℕ → ℕ),
      LawfulWindows P a p u A d ∧
      (∀ n, s n = max (max n (Nquery n)) (Nden n)) ∧
      (∀ n, max n (Nden n) ≤ s n) ∧ Tendsto s atTop atTop ∧
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ m,
        Tendsto (fun n => allChart P a p
          (C2KerrNativeSampling.site P (s n) (i n m).val)) atTop (𝓝 u) ∧
        Tendsto (fun n => allChart P a p
          (C2KerrNativeSampling.site P (s n) (j n m).val)) atTop (𝓝 u) ∧
        Tendsto (fun n => (δ n)⁻¹ •
          (allChart P a p (C2KerrNativeSampling.site P (s n) (j n m).val) -
            allChart P a p (C2KerrNativeSampling.site P (s n) (i n m).val)))
          atTop (𝓝 (V m))) ∧
      (∀ t : ℕ → ℕ, (∀ k, max k (Nfit k) ≤ t k) →
        Tendsto t atTop atTop ∧ Tendsto (fun k => s (t k)) atTop atTop ∧
        (∀ k, candidate V (queryBits P a p u s i j) k (t k) ∈
          feasible V (queryBits P a p u s i j) k (t k)) ∧
        Tendsto (fun k => observedDensity P s A d (t k)) atTop
          (𝓝 (C2KerrNativeDensityTransport.density P a p u)) ∧
        (∀ᶠ k in atTop, 0 < density (candidate V (queryBits P a p u s i j) k (t k))) ∧
        Tendsto (observedMatrix P a p u V s i j A d t) atTop
          (𝓝 (C2KerrNativeDensityTransport.coefficientMatrix P a p u)) ∧
        (∀ r c : Fin 4, Tendsto (fun k => observedMatrix P a p u V s i j A d t k r c) atTop
          (𝓝 (C2KerrNativeDensityTransport.coefficientMatrix P a p u r c))) ∧
        (∀ X Y : GlobalNative P (allParameter P a p u),
          Tendsto (fun k => nativePairing P a p u hu
            (observedMatrix P a p u V s i j A d t k) X Y) atTop
            (𝓝 (metric P (allParameter P a p u) X Y)))) := by
  obtain ⟨A,d,Nden,hregions,haverage,hrelative,hdensity⟩ :=
    C2KerrNativePointwiseDensityReadout.pointwise_density_from_original_selected_masses P a p u hu
  obtain ⟨δ,Nquery,hδpos,hδbound,hδlim,hqueries⟩ :=
    C2KerrNativeSignedQuerySamples.countable_native_signed_query_samples P a p u hu V
  obtain ⟨s,i,j,b,hsExact,hsBound,hsCofinal,hb,hfinite,hqueryLimits,hstrict⟩ := hqueries Nden
  let G : Mat := C2KerrNativeDensityTransport.coefficientMatrix P a p u
  let bits := queryBits P a p u s i j
  have hbits : b = bits := by funext n m; exact hb n m
  have hsigns : StrictSignData G V bits := by
    intro m
    simpa (config := {congrConsts := false}) only [G,actualMatrix_quad P a p u hu,←hbits] using hstrict m
  have hG : G ≠ 0 := actualMatrix_ne_zero P a p u hu
  have hGs : C2FiniteMetricReconstruction.Symmetric G := actualMatrix_symmetric P a p u
  have hdet : G.det ≠ 0 :=
    C2KerrNativeDensityTransport.coefficientMatrix_det_ne_zero P a p u hu
  obtain ⟨Nfit,hfit⟩ := C2FiniteMetricReconstruction.candidate_reconstruction
    G hG hGs (actualReferenceFrame P a p u hu) (actualReferenceFrame_pairing P a p u hu)
    V hV bits hsigns
  have hD : Tendsto (observedDensity P s A d) atTop (𝓝 (density G)) := by
    simpa (config := {congrConsts := false}) only [observedDensity,G,actualMatrix_density P a p u] using hdensity s hsBound
  have hwindows : LawfulWindows P a p u A d := by
    intro n
    obtain ⟨hbase,hopen,hmeas,hcompact,hnull,hsource,hcoord,hdEq,hdPos,hvol,_,_,_⟩ := hregions n
    exact ⟨hbase,hopen,hmeas,hcompact,hnull,hsource,hcoord,hdEq,hdPos,hvol⟩
  refine ⟨A,d,Nden,δ,Nquery,s,i,j,Nfit,hwindows,hsExact,hsBound,hsCofinal,
    hδpos,hδlim,hqueryLimits,?_⟩
  intro t ht
  have htCofinal : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun k => (le_max_left k (Nfit k)).trans (ht k)) tendsto_id
  have hcandidate := hfit t ht
  have hDselected : Tendsto (fun k => observedDensity P s A d (t k)) atTop (𝓝 (density G)) :=
    hD.comp htCofinal
  have hreturn := C2FiniteMetricReconstruction.density_rescaled_tendsto G hG hdet
    (fun k => candidate V bits k (t k)) hcandidate.2
    (fun k => observedDensity P s A d (t k)) hDselected
  have hM : Tendsto (observedMatrix P a p u V s i j A d t) atTop (𝓝 G) := by
    simpa (config := {congrConsts := false}) only [observedMatrix,bits] using hreturn.2
  refine ⟨htCofinal,hsCofinal.comp htCofinal,hcandidate.1,?_,hreturn.1,hM,?_,?_⟩
  · simpa (config := {congrConsts := false}) only [G,actualMatrix_density P a p u] using hDselected
  · intro r c
    exact ((continuous_apply c).comp (continuous_apply r)).tendsto G |>.comp hM
  · intro X Y
    exact matrix_limit_native_pairing P a p u hu _ hM X Y

/-- FIXED target-independent REAL dense probes. There is no choice of probes
based on G, the true frame, any null cone, or the candidate. This theorem has
only the physical parameters and genuine chart-base membership as inputs. -/
theorem native_fixed_probe_metric_reconstruction
    (u : Coord) (hu : u ∈ (allChart P a p).target) :
    ∃ (A : ℕ → Set (Attached P)) (d : ℕ → ℝ) (s : ℕ → ℕ)
      (i j : (n : ℕ) → ℕ → C2KerrNativeSampling.PatchSample P a p u (s n))
      (Nfit : ℕ → ℕ),
      LawfulWindows P a p u A d ∧ Tendsto s atTop atTop ∧
      (∀ t : ℕ → ℕ, (∀ k, max k (Nfit k) ≤ t k) →
        Tendsto (fun k => s (t k)) atTop atTop ∧
        (∀ᶠ k in atTop, 0 < density (candidate C2FiniteMetricReconstruction.fixedProbes
          (queryBits P a p u s i j) k (t k))) ∧
        Tendsto (observedMatrix P a p u C2FiniteMetricReconstruction.fixedProbes s i j A d t)
          atTop (𝓝 (C2KerrNativeDensityTransport.coefficientMatrix P a p u)) ∧
        (∀ r c : Fin 4, Tendsto (fun k => observedMatrix P a p u
          C2FiniteMetricReconstruction.fixedProbes s i j A d t k r c) atTop
          (𝓝 (C2KerrNativeDensityTransport.coefficientMatrix P a p u r c))) ∧
        (∀ X Y : GlobalNative P (allParameter P a p u),
          Tendsto (fun k => nativePairing P a p u hu
            (observedMatrix P a p u C2FiniteMetricReconstruction.fixedProbes s i j A d t k) X Y)
            atTop (𝓝 (metric P (allParameter P a p u) X Y)))) := by
  obtain ⟨A,d,Nden,δ,Nquery,s,i,j,Nfit,hwin,hsExact,hsBound,hsCofinal,
    hδpos,hδlim,hqueryLimits,hreturn⟩ := native_finite_metric_reconstruction P a p u hu
      C2FiniteMetricReconstruction.fixedProbes C2FiniteMetricReconstruction.fixedProbes_dense
  refine ⟨A,d,s,i,j,Nfit,hwin,hsCofinal,?_⟩
  intro t ht
  obtain ⟨htCofinal,hS,hfeasible,hD,hpos,hM,hcoeff,hpair⟩ := hreturn t ht
  exact ⟨hS,hpos,hM,hcoeff,hpair⟩

end SixBirdsQGGR.Continuum.C2KerrNativeFiniteMetricReadout
end
