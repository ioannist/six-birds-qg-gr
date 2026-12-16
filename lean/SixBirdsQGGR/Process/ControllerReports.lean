import SixBirdsQGGR.Process.OpenNetworkOutput

/-! Selected controller reports retain their actual subnormalized process
and full chronological output. Summing all public controller paths returns
the complete network, before any normalization or comparison statistic. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ControllerNetwork
open LocalOperation Comb
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E] [DecidableEq D]
variable (N : Data E D)

abbrev LinkReports := Operational.Controller.Reports N.link
abbrev LastReports := Operational.Controller.Reports N.last

def selected (l : LinkReports N) (m : LastReports N) :
    OpenNetwork.Data (SourceLabels N.source) E D
      (Fin (Operational.Controller.leaf N.link l).count) (Fin (Operational.Controller.leaf N.last m).count) where
  source := densitySource N.source
  link := (Operational.Controller.leaf N.link l).operator
  last := (Operational.Controller.leaf N.last m).operator

def reportMatrix (l : LinkReports N) (m : LastReports N) : CMatrix Wire Wire :=
  OpenNetwork.matrix (selected N l m)

theorem report_positive (l : LinkReports N) (m : LastReports N) : (reportMatrix N l m).PosSemidef :=
  OpenNetwork.positive (selected N l m)

theorem report_contraction (l : LinkReports N) (m : LastReports N) :
    reportMatrix N l m=OpenNetwork.contraction N.source.matrix
      (Operational.Controller.leaf N.link l).signature.val
      (Operational.Controller.leaf N.last m).signature.val := by
  rw [reportMatrix,OpenNetwork.density_choi_return]
  have hs : OpenNetwork.sourceMatrix (selected N l m)=N.source.matrix := by
    ext i j
    simpa only [OpenNetwork.sourceMatrix,selected,Matrix.sum_apply,Matrix.vecMulVec,
      Matrix.of_apply,Pi.star_apply] using density_source_return N.source i j
  rw [hs]
  rfl

theorem report_forget : (∑ l : LinkReports N,∑ m : LastReports N,reportMatrix N l m)=matrix N := by
  simp_rw [report_contraction,← OpenNetwork.contraction_sum_last]
  rw [← OpenNetwork.contraction_sum_link]
  rw [← forget_signature,← forget_signature]
  rfl

variable {α β γ A B : Type} [Fintype α] [Fintype β] [Fintype γ]
  [Fintype A] [Fintype B] [DecidableEq γ]
  (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
  (σ : CMatrix ((α×β)×γ) ((α×β)×γ))

def reportOutput (l : LinkReports N) (m : LastReports N) : CMatrix (γ×Final) (γ×Final) :=
  OpenNetwork.nativeOutput (selected N l m) K L σ

theorem report_output_return (l : LinkReports N) (m : LastReports N) :
    reportOutput N K L σ l m=testerOutput (reportMatrix N l m) (sourceChoi K) (sourceChoi L) σ :=
  OpenNetwork.output_return (selected N l m) K L σ

theorem report_output_positive (l : LinkReports N) (m : LastReports N) (hp : σ.PosSemidef) :
    (reportOutput N K L σ l m).PosSemidef :=
  OpenNetwork.native_output_positive (selected N l m) K L σ hp

theorem report_output_forget :
    (∑ l : LinkReports N,∑ m : LastReports N,reportOutput N K L σ l m)=
      nativeOutput (circuit N) K L σ := by
  simp_rw [report_output_return,← tester_output_sum]
  rw [report_forget,ControllerNetwork.output_return]

theorem report_born_return (l : LinkReports N) (m : LastReports N)
    (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F*reportOutput N K L σ l m)=
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ (reportMatrix N l m) := by
  rw [report_output_return,tester_output_pairing]

end SixBirdsQGGR.Process.ControllerNetwork
