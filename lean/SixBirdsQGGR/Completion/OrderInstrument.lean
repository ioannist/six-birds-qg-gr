import SixBirdsQGGR.Completion.ParityEffects
import SixBirdsQGGR.Completion.FrequencyPanel

/-! Binary events on fresh copies. Count all preparations, including
those in which the other outcome of the order measurement was seen. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 600000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Completion.Parity
open Process Mediation.Classification Verdict Verdict.ConcreteSemantics

open TemporalTest MeasureTheory

theorem selected_pos (m : Model) (z : Qubit) :
    (temporalSelected m m.point z).PosSemidef := by
  apply partialTraceRight_positive
  exact ((temporalDensity m m.point).positive.mul_mul_conjTranspose_same _).submatrix _

theorem projection (z : Qubit) :
    (orderProjector z)ᴴ * orderProjector z = orderProjector z := by
  ext i j
  fin_cases z <;> fin_cases i <;> fin_cases j <;>
    norm_num [orderProjector, plusDensity, Matrix.one_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def]

theorem trace_permute {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : CMatrix κ κ) (e : ι ≃ κ) :
    Matrix.trace (M.submatrix e e) = Matrix.trace M :=
  e.sum_comp (fun i => M i i)

theorem branch_probability (m : Model) (z : Qubit) :
    bellMass m m.point z =
      (Matrix.trace ((orderProjector z ⊗ₖ (1 : Pair)) *
        (temporalDensity m m.point).matrix)).re := by
  unfold bellMass mass temporalSelected
  dsimp only
  rw [trace_partialTraceRight, trace_permute, Matrix.trace_mul_cycle,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul, projection]

theorem mass_total (m : Model) :
    bellMass m m.point 0 + bellMass m m.point 1 = 1 := by
  have ht : orderProjector 0 + orderProjector 1 = 1 := by
    simp [orderProjector]
  rw [branch_probability, branch_probability, ← Complex.add_re, ← Matrix.trace_add,
    ← add_mul, ← Matrix.add_kronecker, ht, Matrix.one_kronecker_one, one_mul,
    (temporalDensity m m.point).trace_one, Complex.one_re]

theorem mass_bounds (m : Model) (z : Qubit) :
    0 ≤ bellMass m m.point z ∧ bellMass m m.point z ≤ 1 := by
  have hp : ∀ i, 0 ≤ bellMass m m.point i := fun i =>
    (game_law _ (selected_pos m i)).1.trans (game_law _ (selected_pos m i)).2.1
  refine ⟨hp z, ?_⟩
  fin_cases z <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith [hp 0, hp 1, mass_total m]

abbrev Setting := Fin 2 × Bool

def click (m : Model) (s : Setting) : ℝ :=
  if s.2 then win (temporalSelected m m.point s.1) else bellMass m m.point s.1

theorem click_unit (m : Model) (s : Setting) : 0 ≤ click m s ∧ click m s ≤ 1 := by
  unfold click
  split
  · have h := game_law _ (selected_pos m s.1)
    exact ⟨h.1, h.2.1.trans (mass_bounds m s.1).2⟩
  · exact mass_bounds m s.1

def shots : ℕ := 40000000000
abbrev Outcome := Setting → Tomography.Batch shots

def trial (m : Model) : Measure Outcome := Tomography.panel shots (click m)

theorem simultaneous (m : Model) :
    trial m {ω | ¬ Tomography.Accurate (click m) (1 / 20000) ω} ≤
      ENNReal.ofReal (1 / 100) := by
  refine (Tomography.panel_confidence shots (click m) (1 / 20000)
    (by norm_num [shots]) (click_unit m) (by norm_num)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  norm_num [Setting, shots]

/-- Optional model-class guarantee for the sharper reporting rule.
It must be certified for the preparation independently of the counts. -/
def Gap (m : Model) : Prop :=
  ∀ z, bellMass m m.point z = 0 ∨ 1/100 ≤ bellMass m m.point z

end SixBirdsQGGR.Completion.Parity
