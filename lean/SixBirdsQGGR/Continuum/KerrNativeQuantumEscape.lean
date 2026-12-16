import SixBirdsQGGR.Continuum.KerrNativeRawEnsembleCompactness
import SixBirdsQGGR.Continuum.KerrNativeJointCompactReadout
import SixBirdsQGGR.Continuum.KerrNativeRegionMass
import SixBirdsQGGR.Continuum.KerrNativeRegionalQuantumAdapter
import Mathlib.Topology.NatEmbedding

/-!
P5905 / ORIGINAL C2 explicit escaping-quantum-family CAN-FAIL control.
SOURCE ONLY, UNCOMPILED, UNACCEPTED, ZERO ORIGINAL CREDIT.

Actual native P is FIXED. Earn infinitely many disjoint nonempty open native
sets from an explicit injection of native corner points and Hausdorffness.
Actual positive null-frontier precompact basis windows then give finite,
nonzero native L2 indicators. Normalize those actual vectors and use the
actual completed ordered-material/three-spatial tensor and bulk embedding.
No assumed orthonormal family, positive-region field, infinite-dimensionality,
auxiliary tags or ensemble-slot translation supplies the control.

Every original Ensemble has its amplitude in the SAME slot 0. The physical
states/densities are separated. The enlarged family permits varying native
bulk directions in that slot; it does NOT contradict compactness for fixed
prescribed directions. No geometric obstruction/every-family foreclosure,
zero-outcome normalized continuity or failure of the accepted compact family.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function MeasureTheory
open scoped Classical Topology BigOperators ENNReal InnerProductSpace ComplexConjugate
open scoped Matrix.Norms.Elementwise

namespace SixBirdsQGGR.Continuum.C2KerrNativeQuantumEscape
open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrNativeGlobalMeasure C2KerrNativeSampling C2KerrNativeCellQuantum
open C2KerrNativeMeasurementLimit C2KerrNativeNullFrontierBasis C2KerrNativeRegionMass
open C2KerrNativeMixedContinuum C2KerrNativeMixedMeasurement
open C2KerrNativeRawEnsembleCompactness C2KerrNativeJointCompactReadout

variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- Actual normalization/orthogonality applicability is EARNED on the native
carrier. The explicit infinite points are spacetime corner points, never
quantum auxiliary axes. Their open neighborhoods have positive native volume. -/
theorem exists_disjoint_positive_native_regions :
    ∃ R : ℕ → Region P,
      (∀ n, IsOpen (R n).val ∧ IsCompact (closure (R n).val) ∧
        0 < nativeVolume P (R n).val ∧ nativeVolume P (R n).val < ∞) ∧
      Pairwise (fun n m => Disjoint (R n).val (R m).val) := by
  let f : ℕ → Attached P := fun n => Sum.inr ((false,(n : ℤ)),north)
  have hf : Function.Injective f := by
    intro n m h
    have hh : (n : ℤ) = (m : ℤ) :=
      congrArg (fun z : C2KerrCornerAttachment.Tag × Sphere => z.1.2) (Sum.inr.inj h)
    exact_mod_cast hh
  letI : Infinite (Attached P) := Infinite.of_injective f hf
  letI : T2Space (Attached P) := attached_isHausdorff P
  obtain ⟨U,hUi,hUo,hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint (Attached P)
  choose x hx using (fun n => (hUi n).nonempty)
  choose i hxi hisub hc hp hfin using (fun n =>
    precompact_basis_refinement P (U n) (hUo n) (x n) (hx n))
  let R : ℕ → Region P := fun n => ⟨basisBall P (i n),basisBall_region_hypotheses P (i n)⟩
  refine ⟨R,(fun n => ⟨basisBall_open P (i n),hc n,hp n,hfin n⟩),?_⟩
  intro n m hnm
  exact (hUd hnm).mono (hisub n) (hisub m)

def region : ℕ → Region P := (exists_disjoint_positive_native_regions P).choose

theorem region_laws :
    (∀ n, IsOpen (region P n).val ∧ IsCompact (closure (region P n).val) ∧
      0 < nativeVolume P (region P n).val ∧ nativeVolume P (region P n).val < ∞) ∧
    Pairwise (fun n m => Disjoint (region P n).val (region P m).val) :=
  (exists_disjoint_positive_native_regions P).choose_spec

/-- Actual positive finite-volume native indicator vector. No sampler label
or probability renormalization substitutes for the native L2 function. -/
def rawMode (n : ℕ) : Bulk P :=
  indicatorConstLp 2 (region P n).property.1 ((region_laws P).1 n).2.2.2.ne (1 : ℂ)

/-- Exact native L2 inner product, not an assumed orthogonality equation. -/
theorem rawMode_inner (n m : ℕ) :
    inner ℂ (rawMode P n) (rawMode P m) =
      ((nativeVolume P).real ((region P n).val ∩ (region P m).val) : ℂ) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, ((region P n).val ∩ (region P m).val).indicator
        (fun _ => (1 : ℂ)) x ∂nativeVolume P := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := (region P n).property.1)
          (hμs := ((region_laws P).1 n).2.2.2.ne) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (hs := (region P m).property.1)
          (hμs := ((region_laws P).1 m).2.2.2.ne) (c := (1 : ℂ))] with x hn hm
      change rawMode P n x = (region P n).val.indicator (fun _ => (1 : ℂ)) x at hn
      change rawMode P m x = (region P m).val.indicator (fun _ => (1 : ℂ)) x at hm
      rw [hn,hm]
      by_cases hx : x ∈ (region P n).val <;> by_cases hy : x ∈ (region P m).val <;>
        simp (config := {congrConsts := false}) [hx,hy]
    _ = _ := by
      rw [integral_indicator ((region P n).property.1.inter (region P m).property.1),integral_const]
      simp (config := {congrConsts := false}) [measureReal_def]

def mode (n : ℕ) : Bulk P := normalize (rawMode P n)

/-- Unit normalization follows from the earned POSITIVE finite native mass;
zero-weight auxiliary labels cannot furnish any member of this family. -/
theorem modes_orthonormal : Orthonormal ℂ (mode P) := by
  rw [orthonormal_iff_ite]
  intro n m
  by_cases hnm : n = m
  · subst m
    have hp : 0 < (nativeVolume P).real (region P n).val :=
      ENNReal.toReal_pos ((region_laws P).1 n).2.2.1.ne' ((region_laws P).1 n).2.2.2.ne
    have hraw : rawMode P n ≠ 0 := by
      intro hz
      have h := congrArg Complex.re (rawMode_inner P n n)
      simp (config := {congrConsts := false}) only [hz,inner_zero_left,Complex.zero_re,inter_self,Complex.ofReal_re] at h
      linarith
    have hu : ‖mode P n‖ = 1 := normalize_norm _ hraw
    simp (config := {congrConsts := false}) only [if_pos rfl,ite_true,inner_self_eq_norm_sq_to_K,hu]
    norm_num
  · have hraw : inner ℂ (rawMode P n) (rawMode P m) = 0 := by
      rw [rawMode_inner,Set.disjoint_iff_inter_eq_empty.mp ((region_laws P).2 hnm)]
      simp (config := {congrConsts := false}) [measureReal_def]
    simp (config := {congrConsts := false}) only [mode,C2KerrNativeCellQuantum.normalize,inner_smul_left,inner_smul_right,hraw,mul_zero,if_neg hnm]

section Field
variable (Mat : Type) [Fintype Mat] [DecidableEq Mat] (mleft mright : Mat)

/-- BOTH ordered material slots remain. Their concrete unit vector is earned,
not supplied as a hypothetical normalized tensor direction. -/
def materialVector : EuclideanSpace ℂ (Material Mat) := EuclideanSpace.single (mleft,mright) 1

def bulkState (n : ℕ) : BulkField P Mat :=
  C2CompletedHilbertTensor.pure (materialVector Mat mleft mright)
    (mode P n) (mode P 0) (mode P 0)

def state (n : ℕ) : K P Mat := bulkFieldEmbedding P Mat (bulkState P Mat mleft mright n)

/-- Actual completed tensor inner products and the actual bulk isometry earn
this family on BOTH native BulkField and the unchanged full K. -/
theorem states_orthonormal :
    Orthonormal ℂ (bulkState P Mat mleft mright) ∧ Orthonormal ℂ (state P Mat mleft mright) := by
  have hm : inner ℂ (materialVector Mat mleft mright) (materialVector Mat mleft mright) = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp (config := {congrConsts := false}) [materialVector,EuclideanSpace.norm_single]
  have hmode := orthonormal_iff_ite.mp (modes_orthonormal P)
  have hb : Orthonormal ℂ (bulkState P Mat mleft mright) := by
    rw [orthonormal_iff_ite]
    intro n m
    simp (config := {congrConsts := false}) only [bulkState,C2CompletedHilbertTensor.pure_inner,hm,hmode n m,hmode 0 0,
      if_pos rfl,ite_true,one_mul,mul_one]
  refine ⟨hb,?_⟩
  rw [orthonormal_iff_ite]
  intro n m
  rw [state,state,(bulkFieldEmbedding P Mat).inner_map_map]
  exact orthonormal_iff_ite.mp hb n m

theorem state_bulk_supported (n : ℕ) :
    fieldBulk P Mat (state P Mat mleft mright n) = state P Mat mleft mright n :=
  fieldBulk_bulkFieldEmbedding P Mat (bulkState P Mat mleft mright n)

/-- EVERY state uses the SAME ensemble slot 0. The state itself varies in
actual positive-volume spatial modes; this is NOT a slot-spike control. -/
def ensemble (n : ℕ) : Ensemble (BulkField P Mat) :=
  asEnsemble (lp.single 2 0 (bulkState P Mat mleft mright n)) (by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    exact (states_orthonormal P Mat mleft mright).1.norm_eq_one n)

def stateDensity (n : ℕ) : K P Mat →L[ℂ] K P Mat :=
  InnerProductSpace.rankOne ℂ (state P Mat mleft mright n) (state P Mat mleft mright n)

/-- Original native Ensemble amplitudes are literal one-atom physical states,
with exact density and every complex Born value. No density is an input field. -/
theorem original_ensemble_readouts (n : ℕ) :
    let e := bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)
    (∀ i, e.amplitude i = if i = 0 then state P Mat mleft mright n else 0) ∧
    density e.amplitude = stateDensity P Mat mleft mright n ∧
    ∀ A : K P Mat →L[ℂ] K P Mat, born e.amplitude A =
      inner ℂ (state P Mat mleft mright n) (A (state P Mat mleft mright n)) := by
  dsimp only
  have hsingle {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
      (v : ℕ → F) (ψ : F) (hv : ∀ i, v i = if i = 0 then ψ else 0) :
      density v = InnerProductSpace.rankOne ℂ ψ ψ ∧
      ∀ A : F →L[ℂ] F, born v A = inner ℂ ψ (A ψ) := by
    constructor
    · unfold density
      rw [tsum_eq_single 0 (fun i hi => by
        rw [hv i,if_neg hi]
        exact InnerProductSpace.rankOne_eq_zero.mpr (Or.inl rfl))]
      rw [hv 0,if_pos rfl]
    · intro A
      unfold born
      rw [tsum_eq_single 0 (fun i hi => by rw [hv i,if_neg hi,inner_zero_left])]
      rw [hv 0,if_pos rfl]
  have ha (i : ℕ) : (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude i =
      if i = 0 then state P Mat mleft mright n else 0 := by
    change bulkFieldEmbedding P Mat
      ((lp.single (E := fun _ : ℕ => BulkField P Mat) 2 0 (bulkState P Mat mleft mright n)) i) =
        if i = 0 then state P Mat mleft mright n else 0
    by_cases hi : i = 0
    · subst i
      rw [lp.single_apply_self,if_pos rfl]
      rfl
    · rw [lp.single_apply_ne 2 0 _ hi,if_neg hi]
      exact (bulkFieldEmbedding P Mat).map_zero
  have hread := hsingle (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude
    (state P Mat mleft mright n) ha
  exact ⟨ha,hread.1,hread.2⟩

/-- Actual norm-one positive projection observables distinguish the physical
states exactly. Their expectations are independent of a phase convention. -/
theorem density_observable_laws (n : ℕ) :
    ‖stateDensity P Mat mleft mright n‖ = 1 ∧
    (stateDensity P Mat mleft mright n).IsPositive ∧
    IsIdempotentElem (stateDensity P Mat mleft mright n) ∧
    ∀ m, inner ℂ (state P Mat mleft mright m)
      (stateDensity P Mat mleft mright n (state P Mat mleft mright m)) = if n = m then 1 else 0 := by
  have ho := (states_orthonormal P Mat mleft mright).2
  have hi := orthonormal_iff_ite.mp ho
  refine ⟨?_,InnerProductSpace.isPositive_rankOne_self _,
    InnerProductSpace.isIdempotentElem_rankOne_self (ho.norm_eq_one n),?_⟩
  · simp (config := {congrConsts := false}) only [stateDensity,InnerProductSpace.norm_rankOne,ho.norm_eq_one n,one_mul]
  · intro m
    simp (config := {congrConsts := false}) only [stateDensity,InnerProductSpace.rankOne_apply,inner_smul_right,hi n m,hi m n]
    by_cases h : n = m
    · simp (config := {congrConsts := false}) only [if_pos h,if_pos h.symm,ite_true,one_mul]
    · simp (config := {congrConsts := false}) only [if_neg h,if_neg (Ne.symm h),zero_mul]

/-- Quantitative PHYSICAL separation: actual fields have squared distance 2;
actual density operators have operator-norm distance at least 1. -/
theorem physical_state_separation {n m : ℕ} (hnm : n ≠ m) :
    ‖state P Mat mleft mright n - state P Mat mleft mright m‖ ^ 2 = 2 ∧
    1 ≤ ‖stateDensity P Mat mleft mright n - stateDensity P Mat mleft mright m‖ := by
  have ho := (states_orthonormal P Mat mleft mright).2
  have hi := orthonormal_iff_ite.mp ho
  refine ⟨?_,?_⟩
  · rw [norm_sub_sq (𝕜 := ℂ),ho.norm_eq_one n,ho.norm_eq_one m,hi n m,if_neg hnm]
    norm_num
  · have happ : (stateDensity P Mat mleft mright n - stateDensity P Mat mleft mright m)
        (state P Mat mleft mright n) = state P Mat mleft mright n := by
      simp (config := {congrConsts := false}) only [ContinuousLinearMap.sub_apply,stateDensity,InnerProductSpace.rankOne_apply,
        hi n n,hi m n,if_pos rfl,ite_true,if_neg hnm.symm,one_smul,zero_smul,sub_zero]
    have h := (stateDensity P Mat mleft mright n - stateDensity P Mat mleft mright m).le_opNorm
      (state P Mat mleft mright n)
    simpa (config := {congrConsts := false}) only [happ,ho.norm_eq_one n,mul_one] using h

/-- No strictly monotone subsequence is Cauchy in either declared STRONG-field
or OPERATOR-norm comparison space. This is stronger than raw-slot separation. -/
theorem physical_no_cauchy_subsequence (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬CauchySeq (state P Mat mleft mright ∘ φ) ∧
    ¬CauchySeq (stateDensity P Mat mleft mright ∘ φ) := by
  constructor
  · intro hc
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc 1 (by norm_num)
    have hnear := hN N le_rfl (N+1) (by omega)
    have hfar := (physical_state_separation P Mat mleft mright (hφ.injective.ne (show N ≠ N+1 by omega))).1
    simp (config := {congrConsts := false}) only [Function.comp_apply,dist_eq_norm] at hnear
    have hh : 0 ≤ (1 - ‖state P Mat mleft mright (φ N) - state P Mat mleft mright (φ (N+1))‖) *
        (1 + ‖state P Mat mleft mright (φ N) - state P Mat mleft mright (φ (N+1))‖) :=
      mul_nonneg (sub_nonneg.mpr hnear.le) (by positivity)
    nlinarith
  · intro hc
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc 1 (by norm_num)
    have hnear := hN N le_rfl (N+1) (by omega)
    have hfar := (physical_state_separation P Mat mleft mright (hφ.injective.ne (show N ≠ N+1 by omega))).2
    simp (config := {congrConsts := false}) only [Function.comp_apply,dist_eq_norm] at hnear
    linarith

/-- Strong-field and operator-norm escaping families cannot be contained in
ANY compact subset of their actual native comparison spaces. -/
theorem physical_not_compactly_contained :
    (∀ L : Set (K P Mat), IsCompact L → ¬∀ n, state P Mat mleft mright n ∈ L) ∧
    (∀ L : Set (K P Mat →L[ℂ] K P Mat), IsCompact L →
      ¬∀ n, stateDensity P Mat mleft mright n ∈ L) := by
  constructor
  · intro L hL hin
    obtain ⟨x,hx,φ,hφ,hlim⟩ := hL.tendsto_subseq hin
    exact (physical_no_cauchy_subsequence P Mat mleft mright φ hφ).1 hlim.cauchySeq
  · intro L hL hin
    obtain ⟨x,hx,φ,hφ,hlim⟩ := hL.tendsto_subseq hin
    exact (physical_no_cauchy_subsequence P Mat mleft mright φ hφ).2 hlim.cauchySeq

/-- Literal all-label ORIGINAL finite Born readout, using the actual original
normalized source matrix. Its Density interpretation is guarded by earned
positive source mass; early zero stages remain total. -/
def finiteBorn (test input : ℕ) (S N : ℕ → ℕ) (k : ℕ) : ℂ :=
  FiniteOperator.readout (fieldIsometry P Mat (S k)) (stateDensity P Mat mleft mright test)
    (normalizedSourceMatrix P Mat
      (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright input)).amplitude (S k) (N k))

/-- The physical escape is visible in actual original finite q_Q data, along
EVERY supplied original cofinal S and INDEPENDENT cofinal ensemble cutoff N.
The pair/test is FIXED before the limit; no uniform-in-state diagonal claim. -/
theorem original_finite_born_return (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (test input : ℕ) :
    (∀ᶠ k in atTop, 0 < sourceMass P Mat
      (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright input)).amplitude (S k) (N k)) ∧
    Tendsto (finiteBorn P Mat mleft mright test input S N) atTop
      (𝓝 (if test = input then 1 else 0)) := by
  have h := same_stage_fullK_quantum P Mat (ensemble P Mat mleft mright input) [] S hS N hN
  refine ⟨h.2.1.mono (fun _ hk => hk.1),?_⟩
  have hb := h.2.2.2.1 (stateDensity P Mat mleft mright test)
  simpa (config := {congrConsts := false}) only [finiteBorn,(original_ensemble_readouts P Mat mleft mright input).2.2,
    (density_observable_laws P Mat mleft mright test).2.2.2 input] using hb

/-- Every fixed distinct pair is eventually distinguished by original finite
Born data with gap>1/2, AND by its original full regional SITE density. All
original labels remain; the mass guards forbid a zero-outcome normalization. -/
theorem original_qQ_eventually_distinguishes
    (S : ℕ → ℕ) (hS : Tendsto S atTop atTop)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) {n m : ℕ} (hnm : n ≠ m) :
    ∀ᶠ k in atTop, ∃
      (hn : 0 < sourceMass P Mat (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude (S k) (N k))
      (hm : 0 < sourceMass P Mat (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright m)).amplitude (S k) (N k)),
      (1/2 : ℝ) < ‖finiteBorn P Mat mleft mright n n S N k - finiteBorn P Mat mleft mright n m S N k‖ ∧
      C2KerrNativeRegionalQuantumAdapter.regionalState P Mat (S k)
        (normalizedSource P Mat (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude (S k) (N k) hn) Finset.univ ≠
      C2KerrNativeRegionalQuantumAdapter.regionalState P Mat (S k)
        (normalizedSource P Mat (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright m)).amplitude (S k) (N k) hm) Finset.univ := by
  have hn := original_finite_born_return P Mat mleft mright S hS N hN n n
  have hm := original_finite_born_return P Mat mleft mright S hS N hN n m
  have hgap : Tendsto (fun k => ‖finiteBorn P Mat mleft mright n n S N k -
      finiteBorn P Mat mleft mright n m S N k‖) atTop (𝓝 (1 : ℝ)) := by
    simpa (config := {congrConsts := false}) only [if_pos rfl,ite_true,if_neg hnm,sub_zero,norm_one] using (hn.2.sub hm.2).norm
  filter_upwards [hn.1,hm.1,hgap.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1))] with k hkn hkm hkg
  refine ⟨hkn,hkm,hkg,?_⟩
  intro heq
  have hmat : normalizedSourceMatrix P Mat
      (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude (S k) (N k) =
      normalizedSourceMatrix P Mat
      (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright m)).amplitude (S k) (N k) := by
    ext r s
    have hh := congrArg (fun ρ : Density (C2KerrNativeRegionalQuantumAdapter.RegionalBasis P Mat (S k) Finset.univ) => ρ.matrix
      (fun e => C2D3DistributedField.placement r e.val)
      (fun e => C2D3DistributedField.placement s e.val)) heq
    simpa (config := {congrConsts := false}) only [C2KerrNativeRegionalQuantumAdapter.full_region_source_entry] using hh
  have hz : finiteBorn P Mat mleft mright n n S N k - finiteBorn P Mat mleft mright n m S N k = 0 := by
    simp (config := {congrConsts := false}) only [finiteBorn,hmat,sub_self]
  rw [hz,norm_zero] at hkg
  linarith

/-- MAIN original finite-source escape control. Actual normalized all-label
source densities are selected at earned COFINAL original stages, with genuine
native lift error<1/8. Their physical operator-norm gap is>3/4, so no Cauchy
subsequence or compact container exists. No uniform-in-state convergence
assumption is used: each approximation cutoff is earned before diagonalizing. -/
theorem exists_original_finite_escaping_family :
    ∃ (S : ℕ → ℕ) (ρ : (n : ℕ) → Density (Source P Mat (S n))),
      Tendsto S atTop atTop ∧
      let F := fun n => FiniteOperator.lift (fieldIsometry P Mat (S n)) (ρ n).matrix
      (∀ n, ‖F n - stateDensity P Mat mleft mright n‖ < (1/8 : ℝ)) ∧
      (∀ n m, n ≠ m → (3/4 : ℝ) < ‖F n - F m‖) ∧
      (∀ (φ : ℕ → ℕ), StrictMono φ → ¬CauchySeq (F ∘ φ)) ∧
      (∀ L : Set (K P Mat →L[ℂ] K P Mat), IsCompact L → ¬∀ n, F n ∈ L) := by
  have htail (n : ℕ) : ∃ cutoff : ℕ, ∀ s ≥ cutoff,
      0 < sourceMass P Mat (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude s s ∧
      ‖FiniteOperator.lift (fieldIsometry P Mat s)
        (normalizedSourceMatrix P Mat (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude s s) -
          stateDensity P Mat mleft mright n‖ < (1/8 : ℝ) := by
    have h := same_stage_fullK_quantum P Mat (ensemble P Mat mleft mright n) []
      id tendsto_id id tendsto_id
    have hlim : Tendsto (fun s => FiniteOperator.lift (fieldIsometry P Mat s)
        (normalizedSourceMatrix P Mat (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude s s))
        atTop (𝓝 (stateDensity P Mat mleft mright n)) := by
      simpa (config := {congrConsts := false}) only [(original_ensemble_readouts P Mat mleft mright n).2.1] using h.2.2.1
    have he : ∀ᶠ s in atTop, ‖FiniteOperator.lift (fieldIsometry P Mat s)
        (normalizedSourceMatrix P Mat (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude s s) -
          stateDensity P Mat mleft mright n‖ < (1/8 : ℝ) := by
      simpa (config := {congrConsts := false}) only [Metric.mem_ball,dist_eq_norm] using
        hlim.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/8))
    exact eventually_atTop.mp ((h.2.1.mono (fun _ hs => hs.1)).and he)
  choose cutoff hcutoff using htail
  let S : ℕ → ℕ := fun n => max (n+1) (cutoff n)
  have hbound (n : ℕ) : cutoff n ≤ S n := le_max_right _ _
  let ρ : (n : ℕ) → Density (Source P Mat (S n)) := fun n =>
    normalizedSource P Mat (bulkFieldEnsemble P Mat (ensemble P Mat mleft mright n)).amplitude
      (S n) (S n) (hcutoff n (S n) (hbound n)).1
  let F := fun n => FiniteOperator.lift (fieldIsometry P Mat (S n)) (ρ n).matrix
  have he (n : ℕ) : ‖F n - stateDensity P Mat mleft mright n‖ < (1/8 : ℝ) :=
    (hcutoff n (S n) (hbound n)).2
  have hsep (n m : ℕ) (hnm : n ≠ m) : (3/4 : ℝ) < ‖F n - F m‖ := by
    have hfar := (physical_state_separation P Mat mleft mright hnm).2
    have htri := dist_triangle (stateDensity P Mat mleft mright n) (F n)
      (stateDensity P Mat mleft mright m)
    have htri' := dist_triangle (F n) (F m) (stateDensity P Mat mleft mright m)
    simp (config := {congrConsts := false}) only [dist_eq_norm] at htri htri'
    have hen : ‖stateDensity P Mat mleft mright n - F n‖ < (1/8 : ℝ) := by
      rw [norm_sub_rev]
      exact he n
    linarith [hen,he m]
  have hno (φ : ℕ → ℕ) (hφ : StrictMono φ) : ¬CauchySeq (F ∘ φ) := by
    intro hc
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc (3/4) (by norm_num)
    have hnear := hN N le_rfl (N+1) (by omega)
    have hfar := hsep (φ N) (φ (N+1)) (hφ.injective.ne (show N ≠ N+1 by omega))
    simp (config := {congrConsts := false}) only [Function.comp_apply,dist_eq_norm] at hnear
    linarith
  refine ⟨S,ρ,tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (le_max_left _ _)) tendsto_id,
    he,hsep,hno,?_⟩
  intro L hL hin
  obtain ⟨x,hx,φ,hφ,hlim⟩ := hL.tendsto_subseq hin
  exact hno φ hφ hlim.cauchySeq

end Field
end SixBirdsQGGR.Continuum.C2KerrNativeQuantumEscape
