import SixBirdsQGGR.Process.SelectiveFilter

/-! A fixed six-symbol subalphabet on the trusted lab qubit. It contains no
state-space declaration for the unknown geometry register. Each primitive has
two reported outcomes, including its explicit complementary Kraus outcome.
This subalphabet does not replace the required identity/noncommuting/tomographic
settings in the full L0 alphabet; their independent operational return remains
an additional obligation. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace SixBirdsQGGR.Operational.TrustedFilter
open Process Process.SelectiveFilter

inductive Symbol
  | leftOne | rightOne | leftSqrt | rightSqrt | phase | inversePhase
  deriving DecidableEq, Fintype

theorem alphabet_card : Fintype.card Symbol = 6 := by decide +kernel

def angle : ℝ := 2 * Real.pi * Real.sqrt 2

def damping (c : ℝ) (side : Qubit) : Amplitudes :=
  fun i => if i=side then (Real.exp (-c) : ℂ) else 1

def phase (t : ℝ) : Amplitudes :=
  fun i => if i=0 then 1 else Complex.exp ((t : ℂ) * Complex.I)

def amplitude : Symbol → Amplitudes
  | .leftOne => damping 1 0
  | .rightOne => damping 1 1
  | .leftSqrt => damping (Real.sqrt 2) 0
  | .rightSqrt => damping (Real.sqrt 2) 1
  | .phase => phase angle
  | .inversePhase => phase (-angle)

theorem damping_admissible (c : ℝ) (hc : 0 ≤ c) (side : Qubit) :
    Admissible (damping c side) := by
  intro i
  by_cases hi : i=side
  · have hp := Real.exp_pos (-c)
    have hb : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)
    simp only [damping,if_pos hi,Complex.normSq_ofReal]
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hb)]
  · simp [damping,hi,Complex.normSq]

theorem phase_admissible (t : ℝ) : Admissible (phase t) := by
  intro i
  by_cases hi : i=0
  · simp [phase,hi,Complex.normSq]
  · simp [phase,hi,Complex.normSq_eq_norm_sq]

theorem amplitude_admissible (s : Symbol) : Admissible (amplitude s) := by
  cases s
  · exact damping_admissible 1 (by norm_num) 0
  · exact damping_admissible 1 (by norm_num) 1
  · exact damping_admissible _ (Real.sqrt_nonneg _) 0
  · exact damping_admissible _ (Real.sqrt_nonneg _) 1
  · exact phase_admissible _
  · exact phase_admissible _

def branchAmplitude (s : Symbol) (o : Qubit) : Amplitudes :=
  if o=0 then amplitude s else complementAmplitude (amplitude s)

def kraus (s : Symbol) (o : Qubit) : CMatrix Qubit Qubit := operator (amplitude s) o

theorem kraus_diagonal (s : Symbol) (o : Qubit) :
    kraus s o = Matrix.diagonal (branchAmplitude s o) := rfl

theorem branch_admissible (s : Symbol) (o : Qubit) : Admissible (branchAmplitude s o) := by
  by_cases ho : o=0
  · simpa [branchAmplitude,ho] using amplitude_admissible s
  · intro i
    have hs := Real.mul_self_sqrt (sub_nonneg.mpr (amplitude_admissible s i))
    simp only [branchAmplitude,if_neg ho,complementAmplitude,Complex.normSq_ofReal]
    rw [hs]
    linarith [Complex.normSq_nonneg (amplitude s i)]

theorem primitive_complete (s : Symbol) : ∑ o : Qubit, (kraus s o).conjTranspose * kraus s o = 1 :=
  complete (amplitude s) (amplitude_admissible s)

theorem primitive_total_tp (s : Symbol) :
    ChoiTP (∑ o : Qubit, outcome (amplitude s) o) :=
  total_tp (amplitude s) (amplitude_admissible s)

theorem primitive_completely_positive {κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Symbol) (o : Qubit) (M : CMatrix (Qubit × κ) (Qubit × κ)) (hM : M.PosSemidef) :
    (matrixAmplification (operation (amplitude s) o) M).PosSemidef :=
  operation_completely_positive (amplitude s) o M hM

end SixBirdsQGGR.Operational.TrustedFilter
