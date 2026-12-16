import SixBirdsQGGR.Completion.ExtPhaseTiming
import SixBirdsQGGR.Completion.ExtHybridRegions
import SixBirdsQGGR.Completion.ExtInterventionReturn
import SixBirdsQGGR.Completion.ExtFrameReturn

/-! Route R5 (`ROUTE-EXT-CALIBRATED-EXCLUSION-REGIONS`), Module 4 (Target):
Frozen parameter domain `Θ`, independent calibration map `K`, intervention
response map `F`, compatible set `Θ_D`, separate logical levels for
**Rejected** (`Θ_D = ∅`), **Compatible** (`Θ_D.Nonempty`), **Unresolved**,
and **Unclassified** (semantic-label level), exact product decoupling with zero
artificial coupling between unrelated parameters, positive & negative boundary
witnesses across all 16 `ADVISOR_004 §7.5` controls, and the registered R5
target theorem `calibrated_exclusion_regions : CalibratedExclusionRegions`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped BigOperators Classical

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Process SixBirdsQGGR.Mediation
open SixBirdsQGGR.Verdict SixBirdsQGGR.Verdict.ConcreteSemantics
open SixBirdsQGGR.Completion SixBirdsQGGR.Integration

/-! ### Generic Calibrated Parameter-Region Framework -/

/-- A frozen calibrated experiment: parameter domain `Θ`, admissibility subset,
independent calibration map `K : Θ → Cal`, and indexed intervention response
map `F : I → Θ → Obs`. -/
structure CalibratedExperiment (Θ Cal I Obs : Type) where
  admissible : Set Θ
  calibrationMap : Θ → Cal
  responseMap : I → Θ → Obs

/-- Certified independent calibration region `C_cal` and intervention observation
regions `C_i`. -/
structure CalibratedData (Cal I Obs : Type) where
  calRegion : Set Cal
  obsRegion : I → Set Obs

/-- Compatible parameter set
`Θ_D = { θ ∈ Θ_adm | K(θ) ∈ C_cal ∧ ∀ i, F_i(θ) ∈ C_i }`. -/
def CompatibleRegion {Θ Cal I Obs : Type}
    (E : CalibratedExperiment Θ Cal I Obs)
    (D : CalibratedData Cal I Obs) : Set Θ :=
  { θ | θ ∈ E.admissible ∧
        E.calibrationMap θ ∈ D.calRegion ∧
        ∀ i : I, E.responseMap i θ ∈ D.obsRegion i }

/-- Parameter-level status 1: **Rejected** (`Θ_D = ∅`). -/
def RegionRejected {Θ Cal I Obs : Type}
    (E : CalibratedExperiment Θ Cal I Obs)
    (D : CalibratedData Cal I Obs) : Prop :=
  CompatibleRegion E D = ∅

/-- Parameter-level status 2: **Compatible** (`Θ_D` inhabited by an explicit witness). -/
def RegionCompatible {Θ Cal I Obs : Type}
    (E : CalibratedExperiment Θ Cal I Obs)
    (D : CalibratedData Cal I Obs) : Prop :=
  (CompatibleRegion E D).Nonempty

/-- Parameter-level status 3: **Unresolved** with respect to a target property `P`
(certified data admit witnesses both satisfying and violating `P`). -/
def RegionUnresolved {Θ Cal I Obs : Type}
    (E : CalibratedExperiment Θ Cal I Obs)
    (D : CalibratedData Cal I Obs) (P : Θ → Prop) : Prop :=
  (∃ θ ∈ CompatibleRegion E D, P θ) ∧ (∃ θ ∈ CompatibleRegion E D, ¬ P θ)

/-- Semantic-interpretation level status 4: **Unclassified** (separate logical level
from parameter compatibility: an inhabited model set has zero semantic certificates). -/
def InterpretationUnclassified (r : Row) (S : Set Model) : Prop :=
  FamilyUnclassified r S

theorem regionRejected_not_compatible {Θ Cal I Obs : Type}
    (E : CalibratedExperiment Θ Cal I Obs) (D : CalibratedData Cal I Obs)
    (h : RegionRejected E D) : ¬ RegionCompatible E D := by
  rintro ⟨θ, hθ⟩
  rw [RegionRejected, Set.eq_empty_iff_forall_notMem] at h
  exact h θ hθ

theorem regionUnresolved_compatible {Θ Cal I Obs : Type}
    (E : CalibratedExperiment Θ Cal I Obs) (D : CalibratedData Cal I Obs) (P : Θ → Prop)
    (h : RegionUnresolved E D P) : RegionCompatible E D := by
  obtain ⟨⟨θ, hθ, _⟩, _⟩ := h
  exact ⟨θ, hθ⟩

theorem compatibleRegion_mono {Θ Cal I Obs : Type}
    (E : CalibratedExperiment Θ Cal I Obs) (D D' : CalibratedData Cal I Obs)
    (hcal : D'.calRegion ⊆ D.calRegion)
    (hobs : ∀ i, D'.obsRegion i ⊆ D.obsRegion i) :
    CompatibleRegion E D' ⊆ CompatibleRegion E D := by
  intro θ ⟨hadm, hc, ho⟩
  exact ⟨hadm, hcal hc, fun i => hobs i (ho i)⟩

/-! ### Product Decoupling: No Artificial Coupling Between Unrelated Parameters -/

/-- Cartesian product of two unrelated calibrated experiments. -/
def prodExperiment {Θ₁ Cal₁ I₁ Obs₁ Θ₂ Cal₂ I₂ Obs₂ : Type}
    (E₁ : CalibratedExperiment Θ₁ Cal₁ I₁ Obs₁)
    (E₂ : CalibratedExperiment Θ₂ Cal₂ I₂ Obs₂) :
    CalibratedExperiment (Θ₁ × Θ₂) (Cal₁ × Cal₂) (I₁ ⊕ I₂) (Obs₁ ⊕ Obs₂) where
  admissible := E₁.admissible ×ˢ E₂.admissible
  calibrationMap := fun p => (E₁.calibrationMap p.1, E₂.calibrationMap p.2)
  responseMap := fun i p =>
    match i with
    | .inl i₁ => .inl (E₁.responseMap i₁ p.1)
    | .inr i₂ => .inr (E₂.responseMap i₂ p.2)

def prodData {Cal₁ I₁ Obs₁ Cal₂ I₂ Obs₂ : Type}
    (D₁ : CalibratedData Cal₁ I₁ Obs₁)
    (D₂ : CalibratedData Cal₂ I₂ Obs₂) :
    CalibratedData (Cal₁ × Cal₂) (I₁ ⊕ I₂) (Obs₁ ⊕ Obs₂) where
  calRegion := D₁.calRegion ×ˢ D₂.calRegion
  obsRegion := fun i =>
    match i with
    | .inl i₁ => Sum.inl '' D₁.obsRegion i₁
    | .inr i₂ => Sum.inr '' D₂.obsRegion i₂

/-- Exact decoupling theorem: combining unrelated parameter sectors introduces ZERO
artificial coupling between `Θ₁` and `Θ₂`. -/
theorem compatibleRegion_prod {Θ₁ Cal₁ I₁ Obs₁ Θ₂ Cal₂ I₂ Obs₂ : Type}
    (E₁ : CalibratedExperiment Θ₁ Cal₁ I₁ Obs₁)
    (E₂ : CalibratedExperiment Θ₂ Cal₂ I₂ Obs₂)
    (D₁ : CalibratedData Cal₁ I₁ Obs₁)
    (D₂ : CalibratedData Cal₂ I₂ Obs₂) :
    CompatibleRegion (prodExperiment E₁ E₂) (prodData D₁ D₂) =
      CompatibleRegion E₁ D₁ ×ˢ CompatibleRegion E₂ D₂ := by
  ext ⟨θ₁, θ₂⟩
  simp only [CompatibleRegion, prodExperiment, prodData, Set.mem_setOf_eq, Set.mem_prod,
    Sum.forall, Set.mem_image, Sum.inl.injEq, Sum.inr.injEq, exists_eq_right]
  tauto

/-! ### Concrete Physically Parameterized Source & Hybrid Experiments -/

/-- Shared source/phase/timing parameter vector on the common Newtonian source
`crossedModel.force`: common coupling `b`, pulse duration `T`, visibility `v`. -/
structure SourceParam where
  b : ℝ
  T : ℝ
  v : ℝ

/-- Source-leg experiment: independent force calibration `K(θ) = b` (via two-radius
contrast), with three intervention responses:
- `0`: controlled-phase negativity `𝒩(bmvPhase b T 1)`
- `1`: depolarized temporal CHSH score `|S(v)| = 2√2 v`
- `2`: clock lapse at `r = 10` (`Gravity.lapse crossedModel.force b 10`). -/
def sourceExperiment : CalibratedExperiment SourceParam ℝ (Fin 3) ℝ where
  admissible := { θ | 0 ≤ θ.b ∧ θ.b ≤ 1 ∧ 0 ≤ θ.T ∧ θ.T ≤ 300 * Real.pi ∧ 0 ≤ θ.v ∧ θ.v ≤ 1 }
  calibrationMap := fun θ => θ.b
  responseMap := fun i θ =>
    match i with
    | 0 => SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase θ.b θ.T 1))
    | 1 => |TemporalTest.conditionalCHSH (depolarizedBranch θ.v)|
    | 2 => Gravity.lapse crossedModel.force θ.b 10

/-- Environmental CQ hybrid parameter vector `(d₀, m_p, μ)` evaluated across two
frequencies `(ω₁ = 100, ω₂ = 300)` sharing the exact same `(d₀, m_p, μ)`. -/
structure HybridParam where
  d0 : ℝ
  mp : ℝ
  mu : ℝ

def hybridExperiment : CalibratedExperiment HybridParam (ℝ × ℝ) (Fin 2) ℝ where
  admissible := { θ | 0 < θ.d0 ∧ 0 < θ.mp ∧ 0 < θ.mu }
  calibrationMap := fun θ => (θ.mp, θ.mu)
  responseMap := fun i θ =>
    if h : 0 < θ.d0 ∧ 0 < θ.mp ∧ 0 < θ.mu then
      let p : HybridSpectralTest.EnvironmentalParameters := ⟨θ.d0, θ.mp, θ.mu, h.1, h.2.1, h.2.2⟩
      match i with
      | 0 => HybridSpectralTest.strainPSD p 100
      | 1 => HybridSpectralTest.strainPSD p 300
    else 0

/-- Joint product experiment pairing the physically linked source/phase/timing
parameters with the separate hybrid spectral parameters (zero artificial coupling). -/
def jointExperiment := prodExperiment sourceExperiment hybridExperiment

/-! ### Principal Positive & Negative Boundary Witnesses -/

/-- Compatible source data at `(b = 1, T = 150π, v = 1)`. -/
def compatibleSourceData : CalibratedData ℝ (Fin 3) ℝ where
  calRegion := Set.Icc (1 / 2 : ℝ) 1
  obsRegion := fun i =>
    match i with
    | 0 => Set.Icc (1 / 4 : ℝ) (1 / 2)
    | 1 => Set.Ioi (2 + 1 / 100 : ℝ)
    | 2 => Set.Ioo (0 : ℝ) 1

/-- Phase-recurrence unresolved data (`T = 300π`, `𝒩 = 0`, no force constraint):
both `b = 0` and `b = 1` survive inside `CompatibleRegion`, leaving `b > 0` unresolved. -/
def recurrenceUnresolvedSourceData : CalibratedData ℝ (Fin 3) ℝ where
  calRegion := Set.Icc (0 : ℝ) 1
  obsRegion := fun i =>
    match i with
    | 0 => {0}
    | 1 => Set.univ
    | 2 => Set.univ

/-- Force-calibrated data rejecting `b = 0` (`K(θ) = b ∈ [1/2, 1]`). -/
def nonzeroForceRejectedZeroData : CalibratedData ℝ (Fin 3) ℝ where
  calRegion := Set.Icc (1 / 2 : ℝ) 1
  obsRegion := fun i =>
    match i with
    | 0 => Set.univ
    | 1 => Set.univ
    | 2 => Set.univ

/-- Single-frequency compatible hybrid data at `ω = 100, μ = 30, m_p = 1`, `U = 2√(AB)`. -/
def tangentHybridData : CalibratedData (ℝ × ℝ) (Fin 2) ℝ where
  calRegion := {(1, 30)}
  obsRegion := fun i =>
    match i with
    | 0 => Set.Iic (2 * Real.sqrt (envCoeffA 100 30 * envCoeffB 100 30 1))
    | 1 => Set.univ

/-- Single-frequency uniform-exclusion hybrid data (`U = (9/10) * 2√(AB) < 2√(AB)`). -/
def excludedSingleFreqHybridData : CalibratedData (ℝ × ℝ) (Fin 2) ℝ where
  calRegion := {(1, 30)}
  obsRegion := fun i =>
    match i with
    | 0 => Set.Iic ((9 / 10 : ℝ) * (2 * Real.sqrt (envCoeffA 100 30 * envCoeffB 100 30 1)))
    | 1 => Set.univ

/-- Two-frequency individually feasible, jointly empty hybrid data (`ω₁ = 100, ω₂ = 300`). -/
def excludedTwoFreqHybridData : CalibratedData (ℝ × ℝ) (Fin 2) ℝ where
  calRegion := {(1, 30)}
  obsRegion := fun i =>
    match i with
    | 0 => Set.Iic ((13 / 12 : ℝ) * (2 * Real.sqrt (envCoeffA 100 30 * envCoeffB 100 30 1)))
    | 1 => Set.Iic ((13 / 12 : ℝ) * (2 * Real.sqrt (envCoeffA 300 30 * envCoeffB 300 30 1)))

/-- Zero-support boundary unresolved hybrid data (`ω = 100, μ = 50, S_h = 0`):
all `d₀ > 0` survive (`d₀ = 1` and `d₀ = 2`), leaving `d₀ ≤ 1` unresolved. -/
def zeroSupportUnresolvedHybridData : CalibratedData (ℝ × ℝ) (Fin 2) ℝ where
  calRegion := {(1, 50)}
  obsRegion := fun i =>
    match i with
    | 0 => {0}
    | 1 => Set.univ

theorem compatibleSourceData_compatible :
    RegionCompatible sourceExperiment compatibleSourceData := by
  refine ⟨⟨1, 150 * Real.pi, 1⟩, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by positivity, by linarith [Real.pi_pos], by norm_num, by norm_num⟩
  · change (1 / 2 : ℝ) ≤ 1 ∧ 1 ≤ 1; norm_num
  · intro i
    fin_cases i
    · change (1 / 4 : ℝ) ≤ SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 1 (150 * Real.pi) 1)) ∧
        SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 1 (150 * Real.pi) 1)) ≤ 1 / 2
      rw [bmv_controlled_phase_table.2.2.1.2]
      norm_num
    · change (2 + 1 / 100 : ℝ) < |TemporalTest.conditionalCHSH (depolarizedBranch 1)|
      rw [(depolarizedBranch_mass_and_score 1).2, mul_one, abs_neg]
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [abs_of_pos (by positivity)]
      nlinarith
    · change (0 : ℝ) < Gravity.lapse crossedModel.force 1 10 ∧
        Gravity.lapse crossedModel.force 1 10 < 1
      have hr := common_source_timing_and_source_off_gates.2.1
      exact ⟨hr.1, hr.2.1.trans hr.2.2⟩

theorem recurrence_unresolved_witness :
    RegionUnresolved sourceExperiment recurrenceUnresolvedSourceData (fun θ => 0 < θ.b) := by
  constructor
  · refine ⟨⟨1, 300 * Real.pi, 0⟩, ⟨?_, ?_, ?_⟩, by norm_num⟩
    · refine ⟨by norm_num, by norm_num, by positivity, le_rfl, by norm_num, by norm_num⟩
    · exact ⟨by norm_num [sourceExperiment], by norm_num [sourceExperiment]⟩
    · intro i; fin_cases i
      · exact bmv_controlled_phase_table.2.2.2.2
      · trivial
      · trivial
  · refine ⟨⟨0, 150 * Real.pi, 0⟩, ⟨?_, ?_, ?_⟩, by norm_num⟩
    · refine ⟨by norm_num, by norm_num, by positivity, by linarith [Real.pi_pos], by norm_num, by norm_num⟩
    · exact ⟨by norm_num [sourceExperiment], by norm_num [sourceExperiment]⟩
    · intro i; fin_cases i
      · exact bmv_controlled_phase_table.1.2
      · trivial
      · trivial

theorem force_rejects_zero_coupling :
    ∀ θ ∈ CompatibleRegion sourceExperiment nonzeroForceRejectedZeroData, θ.b ≠ 0 := by
  intro θ ⟨_, hcal, _⟩
  change (1 / 2 : ℝ) ≤ θ.b ∧ θ.b ≤ 1 at hcal
  linarith

theorem tangentHybridData_unique_compatible :
    RegionCompatible hybridExperiment tangentHybridData ∧
    (∀ θ ∈ CompatibleRegion hybridExperiment tangentHybridData,
      θ.d0 = Real.sqrt (envCoeffB 100 30 1 / envCoeffA 100 30)) := by
  obtain ⟨_, _, hA, hB, ⟨pStar, hmu, hmp, hd0, hpsd⟩, _, _⟩ :=
    environmental_support_and_boundary_controls 1 one_pos
  constructor
  · refine ⟨⟨pStar.d0, 1, 30⟩, ⟨pStar.d0_positive, one_pos, by norm_num⟩, rfl, ?_⟩
    intro i; fin_cases i
    · change (if h : 0 < pStar.d0 ∧ 0 < (1 : ℝ) ∧ 0 < (30 : ℝ) then
          HybridSpectralTest.strainPSD ⟨pStar.d0, 1, 30, h.1, h.2.1, h.2.2⟩ 100 else 0) ≤ _
      rw [dif_pos ⟨pStar.d0_positive, one_pos, by norm_num⟩]
      have hpeq : (⟨pStar.d0, 1, 30, pStar.d0_positive, one_pos, by norm_num⟩ :
          HybridSpectralTest.EnvironmentalParameters) = pStar := by
        cases pStar; simp_all
      rw [hpeq, hpsd]
    · trivial
  · intro θ ⟨hadm, hcal, hobs⟩
    have hmp' : θ.mp = 1 := congrArg Prod.fst hcal
    have hmu' : θ.mu = 30 := congrArg Prod.snd hcal
    have h0 := hobs 0
    change (if h : 0 < θ.d0 ∧ 0 < θ.mp ∧ 0 < θ.mu then
        HybridSpectralTest.strainPSD ⟨θ.d0, θ.mp, θ.mu, h.1, h.2.1, h.2.2⟩ 100 else 0) ≤
      2 * Real.sqrt (envCoeffA 100 30 * envCoeffB 100 30 1) at h0
    have hadm' : 0 < θ.d0 ∧ 0 < θ.mp ∧ 0 < θ.mu := hadm
    rw [dif_pos hadm'] at h0
    let p : HybridSpectralTest.EnvironmentalParameters := ⟨θ.d0, θ.mp, θ.mu, hadm'.1, hadm'.2.1, hadm'.2.2⟩
    rw [strainPSD_eq_linear_inv p 100 (by change 2 * θ.mu ≤ 100; linarith)] at h0
    change envCoeffA 100 θ.mu * θ.d0 + envCoeffB 100 θ.mu θ.mp / θ.d0 ≤ _ at h0
    rw [hmu', hmp'] at h0
    exact (amgm_spectral_unique_at_floor hA hB hadm'.1).mp h0

theorem excludedSingleFreqHybridData_rejected :
    RegionRejected hybridExperiment excludedSingleFreqHybridData := by
  rw [RegionRejected, Set.eq_empty_iff_forall_notMem]
  intro θ ⟨hadm, hcal, hobs⟩
  have hmp' : θ.mp = 1 := congrArg Prod.fst hcal
  have hmu' : θ.mu = 30 := congrArg Prod.snd hcal
  have h0 := hobs 0
  change (if h : 0 < θ.d0 ∧ 0 < θ.mp ∧ 0 < θ.mu then
      HybridSpectralTest.strainPSD ⟨θ.d0, θ.mp, θ.mu, h.1, h.2.1, h.2.2⟩ 100 else 0) ≤
    (9 / 10 : ℝ) * (2 * Real.sqrt (envCoeffA 100 30 * envCoeffB 100 30 1)) at h0
  have hadm' : 0 < θ.d0 ∧ 0 < θ.mp ∧ 0 < θ.mu := hadm
  rw [dif_pos hadm'] at h0
  obtain ⟨_, hA, hB⟩ := envCoeffs_pos (omega := 100) (mu := 30) (mp := 1)
    (by norm_num) one_pos (by norm_num)
  have hlt : (9 / 10 : ℝ) * (2 * Real.sqrt (envCoeffA 100 30 * envCoeffB 100 30 1)) <
      2 * Real.sqrt (envCoeffA 100 30 * envCoeffB 100 30 1) := by
    have : 0 < Real.sqrt (envCoeffA 100 30 * envCoeffB 100 30 1) :=
      Real.sqrt_pos.mpr (mul_pos hA hB)
    linarith
  exact environmental_uniform_exclusion (by norm_num) one_pos (by norm_num) hlt
    ⟨θ.d0, θ.mp, θ.mu, hadm'.1, hadm'.2.1, hadm'.2.2⟩ hmu' hmp' h0

theorem excludedTwoFreqHybridData_rejected :
    RegionRejected hybridExperiment excludedTwoFreqHybridData := by
  rw [RegionRejected, Set.eq_empty_iff_forall_notMem]
  intro θ ⟨hadm, hcal, hobs⟩
  have hmp' : θ.mp = 1 := congrArg Prod.fst hcal
  have hmu' : θ.mu = 30 := congrArg Prod.snd hcal
  have h0 := hobs 0
  have h1 := hobs 1
  change (if h : 0 < θ.d0 ∧ 0 < θ.mp ∧ 0 < θ.mu then
      HybridSpectralTest.strainPSD ⟨θ.d0, θ.mp, θ.mu, h.1, h.2.1, h.2.2⟩ 100 else 0) ≤ _ at h0
  change (if h : 0 < θ.d0 ∧ 0 < θ.mp ∧ 0 < θ.mu then
      HybridSpectralTest.strainPSD ⟨θ.d0, θ.mp, θ.mu, h.1, h.2.1, h.2.2⟩ 300 else 0) ≤ _ at h1
  have hadm' : 0 < θ.d0 ∧ 0 < θ.mp ∧ 0 < θ.mu := hadm
  rw [dif_pos hadm'] at h0 h1
  exact (two_frequency_joint_rejection 1 one_pos).2.2.2
    ⟨θ.d0, θ.mp, θ.mu, hadm'.1, hadm'.2.1, hadm'.2.2⟩ hmu' hmp' ⟨h0, h1⟩

theorem zeroSupport_unresolved_witness :
    RegionUnresolved hybridExperiment zeroSupportUnresolvedHybridData (fun θ => θ.d0 ≤ 1) := by
  have hzero := (environmental_support_and_boundary_controls 1 one_pos).2.2.2.2.2.1
  constructor
  · refine ⟨⟨1, 1, 50⟩, ⟨⟨one_pos, one_pos, by norm_num⟩, rfl, ?_⟩, le_rfl⟩
    intro i; fin_cases i
    · change (if h : 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (50 : ℝ) then
          HybridSpectralTest.strainPSD ⟨1, 1, 50, h.1, h.2.1, h.2.2⟩ 100 else 0) = 0
      rw [dif_pos ⟨one_pos, one_pos, by norm_num⟩]
      exact hzero ⟨1, 1, 50, one_pos, one_pos, by norm_num⟩ rfl
    · trivial
  · refine ⟨⟨2, 1, 50⟩, ⟨⟨by norm_num, one_pos, by norm_num⟩, rfl, ?_⟩, by norm_num⟩
    intro i; fin_cases i
    · change (if h : 0 < (2 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (50 : ℝ) then
          HybridSpectralTest.strainPSD ⟨2, 1, 50, h.1, h.2.1, h.2.2⟩ 100 else 0) = 0
      rw [dif_pos ⟨by norm_num, one_pos, by norm_num⟩]
      exact hzero ⟨2, 1, 50, by norm_num, one_pos, by norm_num⟩ rfl
    · trivial

/-- Complete R5 target proposition (0 universe parameters). -/
def CalibratedExclusionRegions : Prop :=
  -- 1. Generic region logic: mutual exclusion, monotonicity, and product decoupling
  ((∀ (Θ Cal I Obs : Type) (E : CalibratedExperiment Θ Cal I Obs) (D : CalibratedData Cal I Obs),
      RegionRejected E D → ¬ RegionCompatible E D) ∧
   (∀ (Θ Cal I Obs : Type) (E : CalibratedExperiment Θ Cal I Obs) (D : CalibratedData Cal I Obs)
      (P : Θ → Prop), RegionUnresolved E D P → RegionCompatible E D) ∧
   (∀ (Θ Cal I Obs : Type) (E : CalibratedExperiment Θ Cal I Obs) (D D' : CalibratedData Cal I Obs),
      D'.calRegion ⊆ D.calRegion → (∀ i, D'.obsRegion i ⊆ D.obsRegion i) →
      CompatibleRegion E D' ⊆ CompatibleRegion E D) ∧
   (∀ (D₁ : CalibratedData ℝ (Fin 3) ℝ) (D₂ : CalibratedData (ℝ × ℝ) (Fin 2) ℝ),
      CompatibleRegion jointExperiment (prodData D₁ D₂) =
        CompatibleRegion sourceExperiment D₁ ×ˢ CompatibleRegion hybridExperiment D₂)) ∧
  -- 2. Shared Newtonian source geometry, two-radius force calibration, exchanged source & synthetic fence
  ((Gravity.distance (Gravity.firstArm false) (Gravity.secondArm false) = 300 ∧
    Gravity.distance (Gravity.firstArm true) (Gravity.secondArm true) = 100 ∧
    Gravity.energy crossedModel.force false false = (-1/300 : ℂ) ∧
    Gravity.energy crossedModel.force true true = (-1/100 : ℂ)) ∧
   (∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      Assay.Potential.voltage (scaledForceSource crossedModel.force b)
        crossedModel.force.separation = b ∧
      Assay.Potential.voltage (scaledForceSource crossedModel.force b)
        (2 * crossedModel.force.separation) = b / 2 ∧
      2 * (Assay.Potential.click (scaledForceSource crossedModel.force b) true -
        Assay.Potential.click (scaledForceSource crossedModel.force b) false) = b) ∧
   (NewtonSourceLaw exchangedSource ∧
    exchangedSource.potential 100 ≠ crossedModel.force.potential 100 ∧
    ¬ Gravity.UnitSource exchangedSource ∧
    ¬ SameSourceIdentity crossedModel.force exchangedSource 1 1) ∧
   (relabeledSyntheticAudit.raw.domain = .actualSource ∧
    ¬ RealizationAdmissible relabeledSyntheticAudit ∧
    ¬ Records.Encloses (relabelPhysical syntheticForceRecord) exchangedModel)) ∧
  -- 3. BMV/QGEM controlled-phase benchmark derived from actual runPulse + partial-transpose spectrum
  ((∀ b T : ℝ, ∀ hT : 0 ≤ T ∧ T ≤ 300 * Real.pi,
      Gravity.runPulse crossedModel.force b (bmvPulse T hT) =
        controlledPhaseUnitary (bmvPhase b T 1)) ∧
   (∀ φ : ℝ, SixBirdsQGGR.negativity (controlledPhasePT φ) = (1 / 2) * |Real.sin (φ / 2)|) ∧
   (bmvPhase 0 (150 * Real.pi) 1 = 0 ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 0 (150 * Real.pi) 1)) = 0) ∧
   (bmvPhase 1 (75 * Real.pi) 1 = Real.pi / 2 ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 1 (75 * Real.pi) 1)) = Real.sqrt 2 / 4) ∧
   (bmvPhase 1 (150 * Real.pi) 1 = Real.pi ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 1 (150 * Real.pi) 1)) = 1 / 2) ∧
   (bmvPhase 1 (300 * Real.pi) 1 = 2 * Real.pi ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase 1 (300 * Real.pi) 1)) = 0) ∧
   (∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
      0 < bmvPhase b (150 * Real.pi) 1 ∧
      SixBirdsQGGR.negativity (controlledPhasePT (bmvPhase b (150 * Real.pi) 1)) < ε)) ∧
  -- 4. Gravitational timing, source-off local gate preservation & depolarized temporal Bell thresholds
  ((∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ c i j : Qubit,
      3 / 8 < Gravity.instant crossedModel.force b c i j ∧
      Gravity.instant crossedModel.force b c i j ≤ 2 ∧
      Gravity.instant crossedModel.force b c i j + 100 +
        Gravity.hold crossedModel.force + 100 < Gravity.finishTime crossedModel.force) ∧
   (∀ c : Qubit,
      Gravity.byArrival crossedModel.force 0 crossedModel.temporal c =
        orderBranch crossedModel.temporal 0) ∧
   (∀ v : ℝ, TemporalTest.mass (depolarizedBranch v) = 1 / 2 ∧
      TemporalTest.conditionalCHSH (depolarizedBranch v) = -(2 * Real.sqrt 2 * v)) ∧
   (∀ v : ℝ, 0 ≤ v →
      ((TemporalTest.branchSensitivity ≤ TemporalTest.mass (depolarizedBranch v) ∧
        2 < |TemporalTest.conditionalCHSH (depolarizedBranch v)| - TemporalTest.scoreError) ↔
       criticalVisibility < v)) ∧
   ¬ (TemporalTest.branchSensitivity ≤ TemporalTest.mass (depolarizedBranch criticalVisibility) ∧
        2 < |TemporalTest.conditionalCHSH (depolarizedBranch criticalVisibility)| - TemporalTest.scoreError) ∧
   (TemporalTest.branchSensitivity ≤ TemporalTest.mass (depolarizedBranch (3 / 4)) ∧
        2 < |TemporalTest.conditionalCHSH (depolarizedBranch (3 / 4))| - TemporalTest.scoreError) ∧
   (TemporalTest.mass subThresholdBranch = 99 / 10000 ∧
      ¬ TemporalTest.branchSensitivity ≤ TemporalTest.mass subThresholdBranch)) ∧
  -- 5. Environmental CQ spectral regions, uniform AM-GM floor, two-frequency rejection, boundary & noise controls
  ((∀ (omega mu mp U : ℝ), 0 < mu → 0 < mp → 2 * mu < omega →
      U < 2 * Real.sqrt (envCoeffA omega mu * envCoeffB omega mu mp) →
      ∀ p : HybridSpectralTest.EnvironmentalParameters,
        p.mu = mu → p.mp = mp → ¬ HybridSpectralTest.strainPSD p omega ≤ U) ∧
   (∀ (A B U d0 : ℝ), 0 < A → 0 < B → 0 < d0 → 2 * Real.sqrt (A * B) ≤ U →
      (A * d0 + B / d0 ≤ U ↔ envDMinus A B U ≤ d0 ∧ d0 ≤ envDPlus A B U)) ∧
   (Real.sqrt ((100 : ℝ) ^ 2 - 4 * 30 ^ 2) = 80 ∧
    0 < envCoeffA 100 30 ∧ 0 < envCoeffB 100 30 1 ∧
    (∀ p : HybridSpectralTest.EnvironmentalParameters,
      p.mu = 50 → HybridSpectralTest.strainPSD p 100 = 0)) ∧
   (∀ mp : ℝ, 0 < mp →
      let A1 := envCoeffA 100 30
      let B1 := envCoeffB 100 30 mp
      let A2 := envCoeffA 300 30
      let B2 := envCoeffB 300 30 mp
      let U1 := (13 / 12 : ℝ) * (2 * Real.sqrt (A1 * B1))
      let U2 := (13 / 12 : ℝ) * (2 * Real.sqrt (A2 * B2))
      (∃ p1 : HybridSpectralTest.EnvironmentalParameters,
        p1.mu = 30 ∧ p1.mp = mp ∧ HybridSpectralTest.strainPSD p1 100 ≤ U1) ∧
      (∃ p2 : HybridSpectralTest.EnvironmentalParameters,
        p2.mu = 30 ∧ p2.mp = mp ∧ HybridSpectralTest.strainPSD p2 300 ≤ U2) ∧
      envDPlus A2 B2 U2 < envDMinus A1 B1 U1 ∧
      (∀ p : HybridSpectralTest.EnvironmentalParameters,
        p.mu = 30 → p.mp = mp →
        ¬ (HybridSpectralTest.strainPSD p 100 ≤ U1 ∧ HybridSpectralTest.strainPSD p 300 ≤ U2))) ∧
   (Records.scalar (some ⟨99 / (10 : ℚ) ^ 48, 99 / (10 : ℚ) ^ 48⟩)
      (1 / (10 : ℚ) ^ 46) (1 / (10 : ℚ) ^ 48) = .neg ∧
    (∀ p : HybridSpectralTest.EnvironmentalParameters,
      HybridSpectralTest.strainPSD p HybridSpectralTest.testedFrequency = ((99 / (10 : ℚ) ^ 48 : ℚ) : ℝ) →
      ¬ HybridSpectralTest.belowSensitivity p)) ∧
   (∀ kappa : Comparator,
      OriginalNoiseAlternative.model ∈ B (OriginalNoiseAlternative.row kappa) ∧
      OriginalNoiseAlternative.model.spectral.source = .otherNoise ∧
      predictedPSD OriginalNoiseAlternative.model.spectral
        HybridSpectralTest.testedFrequency = 3 / 100000000)) ∧
  -- 6. Principal boundary witnesses separating Compatible / Rejected / Unresolved / Unclassified
  (RegionCompatible jointExperiment (prodData compatibleSourceData tangentHybridData) ∧
   RegionCompatible sourceExperiment compatibleSourceData ∧
   RegionRejected hybridExperiment excludedSingleFreqHybridData ∧
   RegionRejected hybridExperiment excludedTwoFreqHybridData ∧
   RegionUnresolved sourceExperiment recurrenceUnresolvedSourceData (fun θ => 0 < θ.b) ∧
   RegionUnresolved hybridExperiment zeroSupportUnresolvedHybridData (fun θ => θ.d0 ≤ 1) ∧
   (∀ θ ∈ CompatibleRegion sourceExperiment nonzeroForceRejectedZeroData, θ.b ≠ 0) ∧
   (∀ θ ∈ CompatibleRegion hybridExperiment tangentHybridData,
      θ.d0 = Real.sqrt (envCoeffB 100 30 1 / envCoeffA 100 30)) ∧
   InterpretationUnclassified crossedRow {fixedCrossedModel})

/-- Registered R5 target theorem (0 universe parameters). -/
theorem calibrated_exclusion_regions : CalibratedExclusionRegions := by
  have hGeom := shared_arm_geometry_and_energies
  have hExch := exchanged_source_applicability_failure
  have hSyn := synthetic_relabeled_physical_fails_realization
  have hTab := bmv_controlled_phase_table
  have hTim := common_source_timing_and_source_off_gates
  have hVis := temporal_visibility_and_mass_controls
  have hSup := environmental_support_and_boundary_controls 1 one_pos
  have hBnd := spectral_negative_boundary_distinction
  have hTan := tangentHybridData_unique_compatible
  have hJointComp : RegionCompatible jointExperiment (prodData compatibleSourceData tangentHybridData) := by
    unfold RegionCompatible jointExperiment
    rw [compatibleRegion_prod]
    obtain ⟨θ₁, h₁⟩ := compatibleSourceData_compatible
    obtain ⟨θ₂, h₂⟩ := hTan.1
    exact ⟨(θ₁, θ₂), h₁, h₂⟩
  have hUnclass : InterpretationUnclassified crossedRow {fixedCrossedModel} :=
    intervention_adequacy.2.2.2.2.2.2.2.2.2.2.2
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · exact ⟨fun _ _ _ _ E D => regionRejected_not_compatible E D,
      fun _ _ _ _ E D P => regionUnresolved_compatible E D P,
      fun _ _ _ _ E D D' => compatibleRegion_mono E D D',
      fun D₁ D₂ => compatibleRegion_prod sourceExperiment hybridExperiment D₁ D₂⟩
  · refine ⟨⟨hGeom.1, hGeom.2.2.2.1, hGeom.2.2.2.2.1, hGeom.2.2.2.2.2.2.2.1⟩, ?_,
      ⟨hExch.1, hExch.2.2.2.1, hExch.2.2.2.2.2.1, hExch.2.2.2.2.2.2⟩,
      ⟨hSyn.2.1, hSyn.2.2.1, hSyn.2.2.2.2.1⟩⟩
    intro b hb0 hb1
    have hcal := two_radius_force_calibration hb0 hb1
    exact ⟨hcal.1, hcal.2.1, hcal.2.2.2⟩
  · refine ⟨runPulse_eq_controlledPhaseUnitary, controlledPhase_negativity,
      hTab.1, hTab.2.1, hTab.2.2.1, hTab.2.2.2, ?_⟩
    intro ε hε
    obtain ⟨b, hb, hph, _, hlt⟩ := weak_nonzero_phase_defeats_universal_floor ε hε
    exact ⟨b, hb, hph, hlt⟩
  · exact ⟨hTim.2.2.2.1, hTim.2.2.2.2.2.2.1, depolarizedBranch_mass_and_score,
      fun _ hv => depolarized_detection_iff hv,
      hVis.1, hVis.2.1, ⟨hVis.2.2.1, hVis.2.2.2.1⟩⟩
  · refine ⟨fun _ _ _ _ hmu hmp hsup hU => environmental_uniform_exclusion hmu hmp hsup hU,
      fun _ _ _ _ hA hB hd0 hU => (quadratic_compatible_interval_iff hA hB hd0 hU).2,
      ⟨hSup.1, hSup.2.2.1, hSup.2.2.2.1, hSup.2.2.2.2.2.1⟩,
      two_frequency_joint_rejection,
      ⟨hBnd.1, hBnd.2.2⟩, ?_⟩
    intro kappa
    have hn := environmental_noise_alternative_control kappa
    exact ⟨hn.1, hn.2.1, hn.2.2.2.1⟩
  · exact ⟨hJointComp, compatibleSourceData_compatible,
      excludedSingleFreqHybridData_rejected, excludedTwoFreqHybridData_rejected,
      recurrence_unresolved_witness, zeroSupport_unresolved_witness,
      force_rejects_zero_coupling, hTan.2, hUnclass⟩

end SixBirdsQGGR.Completion.Ext
