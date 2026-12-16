import SixBirdsQGGR.Process.ControllerReportGrouping

/-! Both definite orders retain every controller report. Reversing lab names
also exchanges their coupled ancillary inputs; the final context is retained.
Complete joint probabilities are normalized without selected-branch TP. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ControllerNetwork
open Comb
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]
variable (N : Data E D)

def orderedReportMatrix (reverse : Bool) (l : LinkReports N) (m : LastReports N) : CMatrix Wire Wire :=
  if reverse then exchange (reportMatrix N l m) else reportMatrix N l m

theorem exchange_sum {A : Type} [Fintype A] (W : A → CMatrix Wire Wire) :
    exchange (∑ a,W a)=∑ a,exchange (W a) := by
  ext i j
  simp only [exchange,Matrix.submatrix_apply,Matrix.sum_apply]

theorem ordered_report_forget (reverse : Bool) :
    (∑ l : LinkReports N,∑ m : LastReports N,orderedReportMatrix N reverse l m)=orderedMatrix N reverse := by
  cases reverse <;> simp only [orderedReportMatrix,orderedMatrix,Bool.false_eq_true,if_false,if_true,
    ← exchange_sum,report_forget]

theorem ordered_report_positive (reverse : Bool) (l : LinkReports N) (m : LastReports N) :
    (orderedReportMatrix N reverse l m).PosSemidef := by
  cases reverse
  · exact report_positive N l m
  · exact exchange_positive _ (report_positive N l m)

variable {α β γ A B : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]
  (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
  (σ : CMatrix ((α×β)×γ) ((α×β)×γ))

def orderedReportOutput (reverse : Bool) (l : LinkReports N) (m : LastReports N) :
    CMatrix (γ×Final) (γ×Final) :=
  if reverse then reportOutput N L K (swapAncillas σ) l m else reportOutput N K L σ l m

theorem ordered_report_output_return (reverse : Bool) (l : LinkReports N) (m : LastReports N) :
    orderedReportOutput N K L σ reverse l m=
      testerOutput (orderedReportMatrix N reverse l m) (sourceChoi K) (sourceChoi L) σ := by
  cases reverse <;> simp only [orderedReportOutput,orderedReportMatrix,Bool.false_eq_true,
    if_false,if_true,report_output_return,tester_exchange_output]

theorem ordered_report_output_forget (reverse : Bool) :
    (∑ l : LinkReports N,∑ m : LastReports N,orderedReportOutput N K L σ reverse l m)=
      branchOutput (branch N reverse) K L σ := by
  simp_rw [ordered_report_output_return,← tester_output_sum]
  rw [ordered_report_forget,Comb.branch_output_return,branch_return]

theorem ordered_report_born_return (reverse : Bool) (l : LinkReports N) (m : LastReports N)
    (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F*orderedReportOutput N K L σ reverse l m)=
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ (orderedReportMatrix N reverse l m) := by
  rw [ordered_report_output_return,tester_output_pairing]

theorem ordered_joint_normalized {F : Type} [Fintype F] (reverse : Bool)
    (M : A → AncChoi α) (L : B → AncChoi β) (σ : Density ((α×β)×γ))
    (E : F → CMatrix (γ×Final) (γ×Final))
    (hM : AncTP (∑ a,M a)) (hL : AncTP (∑ b,L b)) (hE : ∑ f,E f=1) :
    (∑ l : LinkReports N,∑ m : LastReports N,∑ a,∑ b,∑ f,
      outcomeProbability (M a) (L b) (E f) σ.matrix (orderedReportMatrix N reverse l m))=1 := by
  simp_rw [← outcomeProbability_sum_final,← outcomeProbability_sum_right,← outcomeProbability_sum_left]
  rw [hE]
  simp_rw [← outcome_sum_process]
  rw [ordered_report_forget,← branch_return N reverse,
    branch_identity_trace (branch N reverse) _ _ _ hM hL,σ.trace_one]

theorem ordered_joint_probability_law {F : Type} [Fintype F] (reverse : Bool)
    (M : A → AncChoi α) (L : B → AncChoi β) (σ : Density ((α×β)×γ))
    (E : F → CMatrix (γ×Final) (γ×Final))
    (hpM : ∀ a,(M a).PosSemidef) (hpL : ∀ b,(L b).PosSemidef) (hpE : ∀ f,(E f).PosSemidef)
    (hM : AncTP (∑ a,M a)) (hL : AncTP (∑ b,L b)) (hE : ∑ f,E f=1) :
    (∑ l : LinkReports N,∑ m : LastReports N,∑ a,∑ b,∑ f,
      outcomeProbability (M a) (L b) (E f) σ.matrix (orderedReportMatrix N reverse l m))=1 ∧
      ∀ l m a b f,0≤outcomeProbability (M a) (L b) (E f) σ.matrix (orderedReportMatrix N reverse l m) ∧
        outcomeProbability (M a) (L b) (E f) σ.matrix (orderedReportMatrix N reverse l m)≤1 := by
  have hs := ordered_joint_normalized N reverse M L σ E hM hL hE
  have hp (p : LinkReports N×LastReports N×A×B×F) :
      0≤outcomeProbability (M p.2.2.1) (L p.2.2.2.1) (E p.2.2.2.2) σ.matrix
        (orderedReportMatrix N reverse p.1 p.2.1) :=
    outcomeProbability_nonnegative _ _ _ _ _ (hpM _) (hpL _) (hpE _) σ.positive
      (ordered_report_positive N reverse _ _)
  refine ⟨hs,?_⟩
  intro l m a b f
  refine ⟨hp (l,m,a,b,f),?_⟩
  have h := Finset.single_le_sum (s:=Finset.univ) (fun p _ => hp p) (Finset.mem_univ (l,m,a,b,f))
  simpa only [Fintype.sum_prod_type,hs] using h

end SixBirdsQGGR.Process.ControllerNetwork
