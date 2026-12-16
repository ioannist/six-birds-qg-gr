import SixBirdsQGGR.Completion.DualFrameEstimate
import SixBirdsQGGR.Verdict.Adequacy

/-! Simultaneous finite-sample confidence for an arbitrary finite panel
of binary settings. Each setting has its own independent block. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 600000
open scoped BigOperators
open MeasureTheory

namespace SixBirdsQGGR.Completion.Tomography
open Process.LocalFrame Verdict.Adequacy

abbrev Batch (N : ℕ) := Fin N → Bool

/-- Change from the top measurable space of the exact one-setting law
to the canonical (also discrete) finite product measurable space. -/
def batchLaw (N : ℕ) (p : ℝ) : Measure (Batch N) :=
  @Measure.map (Batch N) (Batch N) ⊤ inferInstance id (bernoulliLaw N p)

theorem batchLaw_apply (N : ℕ) (p : ℝ) (s : Set (Batch N)) :
    batchLaw N p s = bernoulliLaw N p s := by
  have hm : @Measurable (Batch N) (Batch N) ⊤ inferInstance id :=
    fun _ _ => trivial
  rw [batchLaw, Measure.map_apply hm (MeasurableSet.of_discrete (s := s))]
  rfl

theorem batch_probability (N : ℕ) (p : ℝ) (h : 0 ≤ p ∧ p ≤ 1) :
    IsProbabilityMeasure (batchLaw N p) := by
  constructor
  rw [batchLaw_apply]
  exact (bernoulliLaw_isProbability N p h.1 h.2).measure_univ

variable {S : Type} [Fintype S]

def panel (N : ℕ) (p : S → ℝ) : Measure (S → Batch N) :=
  Measure.pi (fun r => batchLaw N (p r))

theorem panel_probability (N : ℕ) (p : S → ℝ) (h : ∀ r, 0 ≤ p r ∧ p r ≤ 1) :
    IsProbabilityMeasure (panel N p) := by
  letI : ∀ r, IsProbabilityMeasure (batchLaw N (p r)) :=
    fun r => batch_probability N _ (h r)
  unfold panel
  infer_instance

theorem panel_marginal (N : ℕ) (p : S → ℝ) (h : ∀ r, 0 ≤ p r ∧ p r ≤ 1)
    (r : S) (s : Set (Batch N)) :
    panel N p {ω | ω r ∈ s} = bernoulliLaw N (p r) s := by
  letI : ∀ t, IsProbabilityMeasure (batchLaw N (p t)) :=
    fun t => batch_probability N _ (h t)
  exact ((measurePreserving_eval (fun t => batchLaw N (p t)) r).measure_preimage
    (MeasurableSet.of_discrete (s := s)).nullMeasurableSet).trans (batchLaw_apply _ _ s)

def frequency {N : ℕ} (ω : Batch N) : ℝ := (hitCountNat N ω : ℝ) / (N : ℝ)

def Accurate {N : ℕ} (p : S → ℝ) (ε : ℝ) (ω : S → Batch N) : Prop :=
  ∀ r, |frequency (ω r) - p r| ≤ ε

theorem panel_confidence (N : ℕ) (p : S → ℝ) (ε : ℝ) (hN : 0 < N)
    (h : ∀ r, 0 ≤ p r ∧ p r ≤ 1) (hε : 0 < ε) :
    panel N p {ω | ¬ Accurate p ε ω} ≤
      ENNReal.ofReal ((Fintype.card S : ℝ) * (1 / (4 * (N : ℝ) * ε ^ 2))) := by
  let E : S → Set (Batch N) := fun r => {v | ε < |frequency v - p r|}
  let bad : S → Set (S → Batch N) := fun r => {ω | ω r ∈ E r}
  have sub : {ω : S → Batch N | ¬ Accurate p ε ω} ⊆ ⋃ r, bad r := by
    intro ω hf
    by_contra hn
    apply hf
    intro r
    exact le_of_not_gt (fun hgt => hn (Set.mem_iUnion.mpr ⟨r,hgt⟩))
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le _ bad).trans ?_)
  calc
    _ ≤ ∑ _r : S, ENNReal.ofReal (1 / (4 * (N : ℝ) * ε ^ 2)) := by
      apply Finset.sum_le_sum
      intro r _
      rw [show bad r = {ω | ω r ∈ E r} from rfl, panel_marginal N p h]
      exact bernoulli_chebyshev_tail_uniform N (p r) ε hN (h r).1 (h r).2 hε
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]

/-- One common count, fixed before the input is known. -/
def shots : ℕ := 1638400000000

abbrev Outcome := Setting → Batch shots

def trial (ρ : Density Local) : Measure Outcome := panel shots (click ρ)

theorem simultaneous (ρ : Density Local) :
    trial ρ {ω | ¬ Accurate (click ρ) (1 / 64000) ω} ≤ ENNReal.ofReal (1 / 100) := by
  refine (panel_confidence shots (click ρ) (1 / 64000)
    (by norm_num [shots]) (click_unit ρ) (by norm_num)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  norm_num [Setting, shots]

end SixBirdsQGGR.Completion.Tomography
