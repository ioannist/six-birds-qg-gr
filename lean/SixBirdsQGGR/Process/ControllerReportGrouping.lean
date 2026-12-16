import SixBirdsQGGR.Process.ControllerReportProbability

/-! Public grouping is a disjoint CP sum. It retains selected masses and
commutes with every full complex-input output readout. It does not normalize
branches or infer branch causal-order constraints from those of the total. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ControllerNetwork
open Comb
variable {E D C : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]
  [Fintype C] [DecidableEq C] (N : Data E D)

def groupedMatrix (f : LinkReports N×LastReports N → C) (c : C) : CMatrix Wire Wire :=
  ∑ p : LinkReports N×LastReports N, if f p=c then reportMatrix N p.1 p.2 else 0

theorem grouped_positive (f : LinkReports N×LastReports N → C) (c : C) :
    (groupedMatrix N f c).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro p _
  split_ifs
  · exact report_positive N p.1 p.2
  · exact Matrix.PosSemidef.zero

theorem grouped_forget (f : LinkReports N×LastReports N → C) :
    (∑ c,groupedMatrix N f c)=matrix N := by
  unfold groupedMatrix
  rw [Finset.sum_comm]
  simpa [eq_comm,Fintype.sum_prod_type] using report_forget N

variable {α β γ A B : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]
  (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
  (σ : CMatrix ((α×β)×γ) ((α×β)×γ))

def groupedOutput (f : LinkReports N×LastReports N → C) (c : C) : CMatrix (γ×Final) (γ×Final) :=
  ∑ p : LinkReports N×LastReports N, if f p=c then reportOutput N K L σ p.1 p.2 else 0

theorem tester_zero : testerOutput (0:CMatrix Wire Wire) (sourceChoi K) (sourceChoi L) σ=0 := by
  have h := tester_output_smul (0:ℂ) (0:CMatrix Wire Wire) (sourceChoi K) (sourceChoi L) σ
  simpa only [zero_smul] using h

theorem grouped_output_return (f : LinkReports N×LastReports N → C) (c : C) :
    groupedOutput N K L σ f c=testerOutput (groupedMatrix N f c) (sourceChoi K) (sourceChoi L) σ := by
  rw [groupedOutput,groupedMatrix,tester_output_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · exact report_output_return N K L σ p.1 p.2
  · exact (tester_zero K L σ).symm

theorem grouped_output_forget (f : LinkReports N×LastReports N → C) :
    (∑ c,groupedOutput N K L σ f c)=nativeOutput (circuit N) K L σ := by
  simp_rw [grouped_output_return,← tester_output_sum]
  rw [grouped_forget,ControllerNetwork.output_return]

theorem grouped_born_return (f : LinkReports N×LastReports N → C) (c : C)
    (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F*groupedOutput N K L σ f c)=
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ (groupedMatrix N f c) := by
  rw [grouped_output_return,tester_output_pairing]

end SixBirdsQGGR.Process.ControllerNetwork
