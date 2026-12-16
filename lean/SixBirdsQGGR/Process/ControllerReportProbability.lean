import SixBirdsQGGR.Process.ControllerReports

/-! The complete experiment reports both controller paths and all laboratory
outcomes. It is positive and normalized before any conditioning. Marginalizing
only the controller paths returns the original full experiment/statistic. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ControllerNetwork
open Comb
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]
variable (N : Data E D)
variable {α β γ A B F : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [Fintype F] [DecidableEq γ]

theorem report_probability_forget (M : AncChoi α) (L : AncChoi β)
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) (E : CMatrix (γ×Final) (γ×Final)) :
    (∑ l : LinkReports N,∑ m : LastReports N,outcomeProbability M L E σ (reportMatrix N l m))=
      outcomeProbability M L E σ (matrix N) := by
  simp_rw [← outcome_sum_process]
  rw [report_forget]

theorem joint_normalized (M : A → AncChoi α) (L : B → AncChoi β)
    (σ : Density ((α×β)×γ)) (E : F → CMatrix (γ×Final) (γ×Final))
    (hM : AncTP (∑ a,M a)) (hL : AncTP (∑ b,L b)) (hE : ∑ f,E f=1) :
    (∑ l : LinkReports N,∑ m : LastReports N,∑ a,∑ b,∑ f,
      outcomeProbability (M a) (L b) (E f) σ.matrix (reportMatrix N l m))=1 := by
  simp_rw [← outcomeProbability_sum_final,← outcomeProbability_sum_right,← outcomeProbability_sum_left]
  rw [hE,report_probability_forget,← circuit_return N,
    outcome_identity_trace (circuit N) _ _ _ hM hL,σ.trace_one]

theorem joint_nonnegative (l : LinkReports N) (m : LastReports N)
    (M : AncChoi α) (L : AncChoi β) (σ : Density ((α×β)×γ))
    (E : CMatrix (γ×Final) (γ×Final))
    (hM : M.PosSemidef) (hL : L.PosSemidef) (hE : E.PosSemidef) :
    0≤outcomeProbability M L E σ.matrix (reportMatrix N l m) :=
  outcomeProbability_nonnegative _ _ _ _ _ hM hL hE σ.positive (report_positive N l m)

theorem joint_probability_law (M : A → AncChoi α) (L : B → AncChoi β)
    (σ : Density ((α×β)×γ)) (E : F → CMatrix (γ×Final) (γ×Final))
    (hpM : ∀ a,(M a).PosSemidef) (hpL : ∀ b,(L b).PosSemidef) (hpE : ∀ f,(E f).PosSemidef)
    (hM : AncTP (∑ a,M a)) (hL : AncTP (∑ b,L b)) (hE : ∑ f,E f=1) :
    (∑ l : LinkReports N,∑ m : LastReports N,∑ a,∑ b,∑ f,
      outcomeProbability (M a) (L b) (E f) σ.matrix (reportMatrix N l m))=1 ∧
      ∀ l m a b f,0≤outcomeProbability (M a) (L b) (E f) σ.matrix (reportMatrix N l m) ∧
        outcomeProbability (M a) (L b) (E f) σ.matrix (reportMatrix N l m)≤1 := by
  have hs := joint_normalized N M L σ E hM hL hE
  have hp (p : LinkReports N×LastReports N×A×B×F) :
      0≤outcomeProbability (M p.2.2.1) (L p.2.2.2.1) (E p.2.2.2.2) σ.matrix (reportMatrix N p.1 p.2.1) :=
    joint_nonnegative N _ _ _ _ σ _ (hpM _) (hpL _) (hpE _)
  refine ⟨hs,?_⟩
  intro l m a b f
  refine ⟨hp (l,m,a,b,f),?_⟩
  have h := Finset.single_le_sum (s:=Finset.univ) (fun p _ => hp p) (Finset.mem_univ (l,m,a,b,f))
  simpa only [Fintype.sum_prod_type,hs] using h

theorem measured_report_forget (S : CMatrix Wire Wire) (hS : S.IsHermitian) :
    (∑ l : LinkReports N,∑ m : LastReports N,MeasurementReturn.measured S (reportMatrix N l m))=
      MeasurementReturn.measured S (matrix N) := by
  simp_rw [MeasurementReturn.measured_return S hS,← Matrix.trace_sum,← Matrix.mul_sum]
  rw [report_forget]

theorem measured_complete_bound :
    0≤(∑ l : LinkReports N,∑ m : LastReports N,
      MeasurementReturn.measured WitnessModel.witness (reportMatrix N l m)) := by
  rw [measured_report_forget N _ MeasurementReturn.witness_hermitian]
  exact measured_bound N

end SixBirdsQGGR.Process.ControllerNetwork
