import SixBirdsQGGR.OperatorAlgebra.SectorSections

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.SectorExpectations

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (H : α → Type*) [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]
  [∀ a, Nonempty (H a)]

theorem pinching_eq_center_iff :
    (pinching (Sigma.fst : Space H → α))=center H ↔ ∀ a, Fintype.card (H a)=1 := by
  constructor
  · intro he a
    have hsub : Subsingleton (H a) := by
      constructor
      intro i j
      by_contra hij
      have hs : (⟨a,i⟩ : Space H) ≠ ⟨a,j⟩ := by simpa using hij
      have hm := congrArg (fun F => F (Matrix.single (⟨a,i⟩ : Space H) ⟨a,j⟩ 1)
        ⟨a,i⟩ ⟨a,j⟩) he
      dsimp only at hm
      rw [center,centerLift_diagonal,Matrix.diagonal_apply_ne _ hs] at hm
      norm_num [pinching,Sbtq.recordPinch,Matrix.single_apply] at hm
    letI := hsub
    exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice inferInstance,fun _ => Subsingleton.elim _ _⟩
  · intro hc
    funext M
    ext ⟨a,i⟩ ⟨b,j⟩
    rw [center,centerLift_diagonal]
    by_cases hab : a=b
    · subst b
      letI : Subsingleton (H a) := Fintype.card_le_one_iff_subsingleton.mp (hc a).le
      have hji : j=i := Subsingleton.elim _ _
      subst j
      have hs : (∑ x : H a, M ⟨a,x⟩ ⟨a,x⟩)=M ⟨a,i⟩ ⟨a,i⟩ := by
        letI : Unique (H a) := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
        have hd : (default : H a)=i := Subsingleton.elim _ _
        simp only [Fintype.sum_unique,hd]
      simpa [pinching,Sbtq.recordPinch,weights,observe,Matrix.trace,hc] using hs.symm
    · have hs : (⟨a,i⟩ : Space H) ≠ ⟨b,j⟩ := fun h => hab (congrArg Sigma.fst h)
      rw [Matrix.diagonal_apply_ne _ hs]
      simp [pinching,Sbtq.recordPinch,hab]

end SixBirdsQGGR.SectorExpectations
