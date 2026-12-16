import SixBirdsQGGR.Process.DependentCutReturn

/-! Calibrated complete experiments and original branch masses on the
dependent-memory compiler. Both chronological orders use the existing
physical feedback theorem, with derived trusted slot action. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.DependentCut
open LocalOperation
variable {I R : Type} {S E : R → Type} {D : (r:R) → S r → Type}
  [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
  [∀ r,Fintype (S r)] [∀ r,DecidableEq (S r)]
  [∀ r,Fintype (E r)] [∀ r,DecidableEq (E r)]
  [∀ r s,Fintype (D r s)] [∀ r s,DecidableEq (D r s)]
  (N : Data I R S E D)

theorem branch_positive (p:Report (S:=S)) (a b:Qubit)
    (h k:History Qubit Qubit) (X:CMatrix I I) (hX:X.PosSemidef) :
    (branchOutput N p.1 p.2 a b h k X).PosSemidef :=
  krausMap_positive _ _ (krausMap_positive _ _ (krausMap_positive _ _
    (krausMap_positive _ _ (krausMap_positive _ _ hX))))

def probability (r:ProductFrame.Settings) (a b f:Qubit) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f*rawOutput N a b
    (frameReports r.1 a) (frameReports r.2.1 b) N.initial.matrix)

theorem probability_return (r:ProductFrame.Settings) (a b f:Qubit) :
    probability N r a b f=Feedback.probability (context N)
      (DependentMemory.slot E) (DependentMemory.slot BMemory) r a b f := by
  simp only [probability,Feedback.probability,context_output_return]
  simp [context,UnitaryPorts.Frame.symm,UnitaryPorts.Frame.refl,UnitaryPorts.Frame.action]

theorem normalized (r:ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,probability N r a b f)=1 := by
  simp only [probability_return]
  exact Feedback.probability_normalized (context N) _ _
    (DependentMemory.slot_trusted E) (DependentMemory.slot_trusted BMemory) r

theorem probability_law (r:ProductFrame.Settings) (a b f:Qubit) :
    0≤probability N r a b f ∧ probability N r a b f≤1 := by
  rw [probability_return]
  exact Feedback.probability_law (context N) _ _
    (DependentMemory.slot_trusted E) (DependentMemory.slot_trusted BMemory) r a b f

def pathProbability (r:ProductFrame.Settings) (a b f:Qubit) (p:Report (S:=S)) : ℂ :=
  Matrix.trace (LocalFrame.finalEffect r.2.2 f*branchOutput N p.1 p.2 a b
    (frameReports r.1 a) (frameReports r.2.1 b) N.initial.matrix)

theorem path_forget (r:ProductFrame.Settings) (a b f:Qubit) :
    (∑ p:Report (S:=S),pathProbability N r a b f p)=probability N r a b f := by
  simp only [Fintype.sum_sigma,pathProbability,probability,rawOutput,
    Matrix.mul_sum,Matrix.trace_sum]

theorem joint_normalized (r:ProductFrame.Settings) :
    (∑ a:Qubit,∑ b:Qubit,∑ f:Qubit,∑ p:Report (S:=S),pathProbability N r a b f p)=1 := by
  simp only [path_forget,normalized]

theorem path_nonnegative (r:ProductFrame.Settings) (a b f:Qubit) (p:Report (S:=S)) :
    0≤pathProbability N r a b f p :=
  trace_psd_pairing _ _ (LocalFrame.final_positive r.2.2 f)
    (branch_positive N p a b _ _ _ N.initial.positive)

theorem path_law (r:ProductFrame.Settings) (a b f:Qubit) (p:Report (S:=S)) :
    0≤pathProbability N r a b f p ∧ pathProbability N r a b f p≤1 := by
  refine ⟨path_nonnegative N r a b f p,?_⟩
  calc
    _ ≤ ∑ p',pathProbability N r a b f p' :=
      Finset.single_le_sum (s:=Finset.univ) (fun p' _ => path_nonnegative N r a b f p') (Finset.mem_univ p)
    _ = probability N r a b f := path_forget N r a b f
    _ ≤ 1 := (probability_law N r a b f).2

def statistic (reverse:Bool) (H:CMatrix Wire Wire) : ℂ := ∑ r:ProductFrame.Settings,
  ((8*(ProductFrame.coefficient H r).re:ℝ):ℂ)*
    (if reverse then probability N (Feedback.swapSettings r) 0 0 0 else probability N r 0 0 0)

theorem statistic_return (reverse:Bool) (H:CMatrix Wire Wire) :
    statistic N reverse H=Feedback.orderedStatistic (context N)
      (DependentMemory.slot E) (DependentMemory.slot BMemory) reverse H := by
  cases reverse <;> simp only [statistic,Feedback.orderedStatistic,Feedback.orderedProbability,
    Bool.false_eq_true,ite_false,ite_true,probability_return]

theorem witness_nonnegative (reverse:Bool) : 0≤statistic N reverse WitnessModel.witness := by
  rw [statistic_return]
  exact Feedback.ordered_witness_nonnegative (context N) _ _
    (DependentMemory.slot_trusted E) (DependentMemory.slot_trusted BMemory) reverse

theorem no_reference_witness (reverse:Bool) : statistic N reverse WitnessModel.witness≠-(1/16:ℂ) := by
  intro he
  have hp := witness_nonnegative N reverse
  rw [he] at hp
  have hr := (Complex.nonneg_iff.mp hp).1
  norm_num [Complex.div_re] at hr

end SixBirdsQGGR.Process.DependentCut
