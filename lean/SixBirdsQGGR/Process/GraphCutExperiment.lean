import SixBirdsQGGR.Process.GraphCutLocality

/-! The original legal-graph experiment has a complete measured witness
return for every schedule, including the one constructed from acyclicity.
The result is on the declared fixed global frontier, not every adaptive DAG. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.GraphCut
open LocalOperation Operational.Graph
variable {V H E D:Type} [Fintype V] [PartialOrder V]
  [Fintype H] [DecidableEq H] [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
  (N:Data V H E D)

def probability (T:Schedule V) (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f*output N T
    (frameReports r.1 a) (frameReports r.2.1 b) N.initial.matrix)

theorem a_trusted : UnitaryPorts.DeclaredTrusted N.aFrame N.aFrame
    (UnitaryPorts.physicalLift N.aFrame N.aFrame) := fun _ _ => rfl
theorem b_trusted : UnitaryPorts.DeclaredTrusted N.bFrame N.bFrame
    (UnitaryPorts.physicalLift N.bFrame N.bFrame) := fun _ _ => rfl

theorem probability_return (T:Schedule V) (r:ProductFrame.Settings) (a b f:Qubit) :
    probability N T r a b f=Feedback.probability (context N T)
      (UnitaryPorts.physicalLift N.aFrame N.aFrame)
      (UnitaryPorts.physicalLift N.bFrame N.bFrame) r a b f := by
  simp only [probability,Feedback.probability,context_output_return]
  simp [context,UnitaryPorts.Frame.symm,UnitaryPorts.Frame.refl,UnitaryPorts.Frame.action]

theorem normalized (T:Schedule V) (r:ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,probability N T r a b f)=1 := by
  simp only [probability_return]
  exact Feedback.probability_normalized (context N T) _ _ (a_trusted N) (b_trusted N) r

theorem probability_law (T:Schedule V) (r:ProductFrame.Settings) (a b f:Qubit) :
    0≤probability N T r a b f ∧ probability N T r a b f≤1 := by
  rw [probability_return]
  exact Feedback.probability_law (context N T) _ _ (a_trusted N) (b_trusted N) r a b f

def statistic (T:Schedule V) (reverse:Bool) (W:CMatrix Wire Wire) : ℂ :=
  Feedback.orderedStatistic (context N T) (UnitaryPorts.physicalLift N.aFrame N.aFrame)
    (UnitaryPorts.physicalLift N.bFrame N.bFrame) reverse W

theorem statistic_return (T:Schedule V) (reverse:Bool) (W:CMatrix Wire Wire) :
    statistic N T reverse W=∑ r:ProductFrame.Settings,
      ((8*(ProductFrame.coefficient W r).re:ℝ):ℂ)*
      (if reverse then probability N T (Feedback.swapSettings r) 0 0 0 else probability N T r 0 0 0) := by
  cases reverse <;> simp only [statistic,Feedback.orderedStatistic,Feedback.orderedProbability,
    Bool.false_eq_true,ite_false,ite_true,probability_return]

theorem witness_nonnegative (T:Schedule V) (reverse:Bool) :
    0≤statistic N T reverse WitnessModel.witness :=
  Feedback.ordered_witness_nonnegative (context N T) _ _ (a_trusted N) (b_trusted N) reverse

theorem no_reference_witness (T:Schedule V) (reverse:Bool) :
    statistic N T reverse WitnessModel.witness≠-(1/16:ℂ) := by
  intro he
  have hp := witness_nonnegative N T reverse
  rw [he] at hp
  have hr := (Complex.nonneg_iff.mp hp).1
  norm_num [Complex.div_re] at hr

end SixBirdsQGGR.Process.GraphCut
