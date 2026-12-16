import SixBirdsQGGR.Operational.DynamicTreeRecorded
import SixBirdsQGGR.Process.DependentCutExperiment

/-! Physical calibrated probabilities of the original adaptive source tree.
The source density and all physical channels are constructed from its nodes.
The fixed AB tree discipline, qubit slot alphabet and finite public paths are
explicit; this is not an identification with all original strategies. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.DynamicTree
open Process Process.LocalOperation
variable {I:Type} [Fintype I] [DecidableEq I] (T:Tree .before I) (ρ:Density I)

abbrev data := DynamicCut.toData (extract T) ρ

theorem compiled_output_return (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    DependentCut.compiledOutput (data T ρ) a b h k X=evaluate T a b h k X := by
  rw [data,DynamicCut.compiled_return]
  exact extract_return T a b h k X

theorem raw_output_return (a b:Qubit) (h k:History Qubit Qubit) (X:CMatrix I I) :
    DependentCut.rawOutput (data T ρ) a b h k X=evaluate T a b h k X := by
  rw [← DependentCut.output_return]
  exact compiled_output_return T ρ a b h k X

def probability (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f*evaluate T a b
    (frameReports r.1 a) (frameReports r.2.1 b) ρ.matrix)

theorem probability_return (r:ProductFrame.Settings) (a b f:Qubit) :
    probability T ρ r a b f=DependentCut.probability (data T ρ) r a b f := by
  exact congrArg (fun Y => Matrix.trace (LocalFrame.finalEffect r.2.2 f*Y))
    (raw_output_return T ρ a b (frameReports r.1 a) (frameReports r.2.1 b) ρ.matrix).symm

theorem normalized (r:ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,probability T ρ r a b f)=1 := by
  simp only [probability_return]
  exact DependentCut.normalized (data T ρ) r

theorem probability_law (r:ProductFrame.Settings) (a b f:Qubit) :
    0≤probability T ρ r a b f ∧ probability T ρ r a b f≤1 := by
  rw [probability_return]
  exact DependentCut.probability_law (data T ρ) r a b f

def pathProbability (r:ProductFrame.Settings) (a b f:Qubit) (p:Paths T a b) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f*pathOutput T a b p
    (frameReports r.1 a) (frameReports r.2.1 b) ρ.matrix)

theorem path_probability_forget (r:ProductFrame.Settings) (a b f:Qubit) :
    (∑ p:Paths T a b,pathProbability T ρ r a b f p)=probability T ρ r a b f := by
  simp only [pathProbability,probability,← Matrix.trace_sum,← Matrix.mul_sum,path_forget]

theorem joint_normalized (r:ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,∑ p:Paths T a b,pathProbability T ρ r a b f p)=1 := by
  simp only [path_probability_forget,normalized]

theorem path_nonnegative (r:ProductFrame.Settings) (a b f:Qubit) (p:Paths T a b) :
    0≤pathProbability T ρ r a b f p :=
  trace_psd_pairing _ _ (LocalFrame.final_positive r.2.2 f)
    (path_positive T a b p _ _ _ ρ.positive)

theorem path_law (r:ProductFrame.Settings) (a b f:Qubit) (p:Paths T a b) :
    0≤pathProbability T ρ r a b f p ∧ pathProbability T ρ r a b f p≤1 := by
  refine ⟨path_nonnegative T ρ r a b f p,?_⟩
  calc
    _ ≤ ∑ p',pathProbability T ρ r a b f p' :=
      Finset.single_le_sum (s:=Finset.univ) (fun p' _ => path_nonnegative T ρ r a b f p')
        (Finset.mem_univ p)
    _ = probability T ρ r a b f := path_probability_forget T ρ r a b f
    _ ≤ 1 := (probability_law T ρ r a b f).2

def statistic (reverse:Bool) (H:CMatrix Wire Wire) : ℂ := ∑ r:ProductFrame.Settings,
  ((8*(ProductFrame.coefficient H r).re:ℝ):ℂ)*
    (if reverse then probability T ρ (Feedback.swapSettings r) 0 0 0
      else probability T ρ r 0 0 0)

theorem statistic_return (reverse:Bool) (H:CMatrix Wire Wire) :
    statistic T ρ reverse H=DependentCut.statistic (data T ρ) reverse H := by
  simp only [statistic,DependentCut.statistic,probability_return]

theorem witness_nonnegative (reverse:Bool) : 0≤statistic T ρ reverse WitnessModel.witness := by
  rw [statistic_return]
  exact DependentCut.witness_nonnegative (data T ρ) reverse

theorem no_reference_witness (reverse:Bool) : statistic T ρ reverse WitnessModel.witness≠-(1/16:ℂ) := by
  rw [statistic_return]
  exact DependentCut.no_reference_witness (data T ρ) reverse

end SixBirdsQGGR.Operational.DynamicTree
