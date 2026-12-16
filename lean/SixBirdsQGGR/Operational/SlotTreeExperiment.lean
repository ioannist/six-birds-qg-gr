import SixBirdsQGGR.Operational.SlotTreeRecorded

/-! Original-tree calibrated events and public histories return the physical
experiment constructed by extraction. These are joint masses on the entire
finite alphabet, with zero paths retained before any conditioning. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.SlotTree
open Process Process.LocalOperation
variable {E D I : Type} [Fintype E] [Fintype D] [Fintype I]
  [DecidableEq E] [DecidableEq D] [DecidableEq I]
  (T : Tree E D .before I) (ρ : Density I)

def probability (r : ProductFrame.Settings) (a b f : Qubit) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f*evaluate T a b
    (frameReports r.1 a) (frameReports r.2.1 b) ρ.matrix)

theorem probability_extracted (r : ProductFrame.Settings) (a b f : Qubit) :
    probability T ρ r a b f=StrategyCut.probability (toData T ρ) r a b f := by
  simp only [probability,StrategyCut.probability,to_data_return]
  rfl

theorem normalized (r : ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,probability T ρ r a b f)=1 := by
  simp only [probability_extracted,StrategyCut.normalized]

theorem probability_law (r : ProductFrame.Settings) (a b f : Qubit) :
    0≤probability T ρ r a b f ∧ probability T ρ r a b f≤1 := by
  rw [probability_extracted]
  exact StrategyCut.probability_law (toData T ρ) r a b f

def pathProbability (r : ProductFrame.Settings) (a b f : Qubit) (p : Paths T a b) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f*pathOutput T a b p
    (frameReports r.1 a) (frameReports r.2.1 b) ρ.matrix)

theorem path_probability_forget (r : ProductFrame.Settings) (a b f : Qubit) :
    (∑ p : Paths T a b,pathProbability T ρ r a b f p)=probability T ρ r a b f := by
  simp only [pathProbability,← Matrix.trace_sum,← Matrix.mul_sum,path_forget,probability]

theorem joint_normalized (r : ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,∑ p : Paths T a b,pathProbability T ρ r a b f p)=1 := by
  simp only [path_probability_forget,normalized]

theorem path_probability_nonnegative (r : ProductFrame.Settings) (a b f : Qubit) (p : Paths T a b) :
    0≤pathProbability T ρ r a b f p :=
  trace_psd_pairing _ _ (LocalFrame.final_positive r.2.2 f)
    (path_positive T a b p _ _ _ ρ.positive)

theorem path_probability_law (r : ProductFrame.Settings) (a b f : Qubit) (p : Paths T a b) :
    0≤pathProbability T ρ r a b f p ∧ pathProbability T ρ r a b f p≤1 := by
  refine ⟨path_probability_nonnegative T ρ r a b f p,?_⟩
  calc
    _ ≤ ∑ p',pathProbability T ρ r a b f p' :=
      Finset.single_le_sum (s:=Finset.univ) (fun p' _ => path_probability_nonnegative T ρ r a b f p') (Finset.mem_univ p)
    _ = probability T ρ r a b f := path_probability_forget T ρ r a b f
    _ ≤ 1 := (probability_law T ρ r a b f).2

def orderedProbability (reverse : Bool) (r : ProductFrame.Settings) (a b f : Qubit) : ℂ :=
  if reverse then probability T ρ (Feedback.swapSettings r) b a f else probability T ρ r a b f

theorem ordered_extracted (reverse : Bool) (r : ProductFrame.Settings) (a b f : Qubit) :
    orderedProbability T ρ reverse r a b f=
      StrategyCut.orderedProbability (toData T ρ) reverse r a b f := by
  cases reverse <;> simp only [orderedProbability,StrategyCut.orderedProbability,
    Bool.false_eq_true,ite_false,ite_true,probability_extracted]

def statistic (reverse : Bool) (H : CMatrix Wire Wire) : ℂ := ∑ r : ProductFrame.Settings,
  ((8*(ProductFrame.coefficient H r).re:ℝ):ℂ)*orderedProbability T ρ reverse r 0 0 0

theorem statistic_extracted (reverse : Bool) (H : CMatrix Wire Wire) :
    statistic T ρ reverse H=StrategyCut.statistic (toData T ρ) reverse H := by
  simp only [statistic,StrategyCut.statistic,ordered_extracted]

theorem witness_nonnegative (reverse : Bool) : 0≤statistic T ρ reverse WitnessModel.witness := by
  rw [statistic_extracted]
  exact StrategyCut.witness_nonnegative (toData T ρ) reverse

theorem no_reference_witness (reverse : Bool) : statistic T ρ reverse WitnessModel.witness≠-(1/16:ℂ) := by
  rw [statistic_extracted]
  exact StrategyCut.no_reference_witness (toData T ρ) reverse

theorem recorded_future_return {P : Type} [Fintype P] [DecidableEq P]
    (g : History (Final×FullPaths T) P) (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) :
    g.output ((relabel T ρ).output (StrategyCut.compiledRecordedOutput (toData T ρ) a b h k X))=
      g.output (recordedOutput T a b h k X) := by rw [recorded_return]

end SixBirdsQGGR.Operational.SlotTree
