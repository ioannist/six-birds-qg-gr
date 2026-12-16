import SixBirdsQGGR.Process.StrategyCutControls

/-! All public controller paths and all calibrated lab/final outcomes form one
complete joint experiment. Forgetting reports is explicit and commutes with
arbitrary later CP readouts, not merely current scalar observations. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.StrategyCut
open LocalOperation
variable {I E D : Type} [Fintype I] [Fintype E] [Fintype D]
  [DecidableEq I] [DecidableEq E] [DecidableEq D] (N : Data I E D)

theorem path_output_forget (a b : Qubit) (h k : History Qubit Qubit) (X : CMatrix I I) :
    (∑ p : First N,∑ l : Operational.Controller.Reports (N.link p a),
      ∑ m : Operational.Controller.Reports (N.last p a l b),pathOutput N p a l b m h k X)=
        rawOutput N a b h k X := by
  simp only [pathOutput,Operational.Controller.report_forget,middleOutput,rawOutput]

variable {P : Type} [Fintype P] [DecidableEq P]

theorem future_report_return (g : History Final P) (a b : Qubit) (h k : History Qubit Qubit)
    (X : CMatrix I I) :
    g.output (compiledOutput N a b h k X)=
      ∑ p : First N,∑ l : Operational.Controller.Reports (N.link p a),
        ∑ m : Operational.Controller.Reports (N.last p a l b),g.output (pathOutput N p a l b m h k X) := by
  rw [output_return,← path_output_forget]
  simp only [PublicRecord.output_sum]

def pathProbability (r : ProductFrame.Settings) (a b f : Qubit) (p : First N)
    (l : Operational.Controller.Reports (N.link p a))
    (m : Operational.Controller.Reports (N.last p a l b)) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f*pathOutput N p a l b m
    (frameReports r.1 a) (frameReports r.2.1 b) N.initial.matrix)

theorem path_probability_forget (r : ProductFrame.Settings) (a b f : Qubit) :
    (∑ p : First N,∑ l : Operational.Controller.Reports (N.link p a),
      ∑ m : Operational.Controller.Reports (N.last p a l b),pathProbability N r a b f p l m)=
        probability N r a b f := by
  simp only [pathProbability,← Matrix.trace_sum,← Matrix.mul_sum,path_output_forget,probability]

theorem joint_normalized (r : ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,∑ p : First N,
      ∑ l : Operational.Controller.Reports (N.link p a),
        ∑ m : Operational.Controller.Reports (N.last p a l b),pathProbability N r a b f p l m)=1 := by
  simp only [path_probability_forget,normalized]

theorem path_probability_nonnegative (r : ProductFrame.Settings) (a b f : Qubit) (p : First N)
    (l : Operational.Controller.Reports (N.link p a))
    (m : Operational.Controller.Reports (N.last p a l b)) : 0≤pathProbability N r a b f p l m :=
  trace_psd_pairing _ _ (LocalFrame.final_positive r.2.2 f)
    (path_positive N p a l b m _ _ _ N.initial.positive)

set_option maxHeartbeats 800000 in
theorem path_probability_law (r : ProductFrame.Settings) (a b f : Qubit) (p : First N)
    (l : Operational.Controller.Reports (N.link p a))
    (m : Operational.Controller.Reports (N.last p a l b)) :
    0≤pathProbability N r a b f p l m ∧ pathProbability N r a b f p l m≤1 := by
  have hp := path_probability_nonnegative N r a b f
  have hm (p : First N) (l : Operational.Controller.Reports (N.link p a)) :
      0≤∑ m,pathProbability N r a b f p l m := Finset.sum_nonneg (fun m _ => hp p l m)
  have hl (p : First N) :
      0≤∑ l,∑ m,pathProbability N r a b f p l m := Finset.sum_nonneg (fun l _ => hm p l)
  refine ⟨hp p l m,?_⟩
  calc
    _ ≤ ∑ m',pathProbability N r a b f p l m' :=
      Finset.single_le_sum (s:=Finset.univ) (fun m' _ => hp p l m') (Finset.mem_univ m)
    _ ≤ ∑ l',∑ m',pathProbability N r a b f p l' m' :=
      Finset.single_le_sum (s:=Finset.univ) (fun l' _ => hm p l') (Finset.mem_univ l)
    _ ≤ ∑ p',∑ l',∑ m',pathProbability N r a b f p' l' m' :=
      Finset.single_le_sum (s:=Finset.univ) (fun p' _ => hl p') (Finset.mem_univ p)
    _ = probability N r a b f := path_probability_forget N r a b f
    _ ≤ 1 := (probability_law N r a b f).2

end SixBirdsQGGR.Process.StrategyCut
