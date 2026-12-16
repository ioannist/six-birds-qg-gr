import SixBirdsQGGR.Operational.TrustedFilterWords
import SixBirdsQGGR.Process.SelectiveFilterCompression
import SixBirdsQGGR.Process.TraceProbability

/-! Complete finite-word event returns at the represented interface. The
trusted word/event syntax is fixed before this matrix interpretation. This
module does not define the independent geometry carrier or its preparations. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Kronecker
namespace SixBirdsQGGR.Operational.TrustedFilter
open Process Process.SelectiveFilter

def finalEffect (o : Qubit) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  if o=0 then FilterControl.selectedEffect else FilterControl.complementaryEffect

theorem final_positive (o : Qubit) : (finalEffect o).PosSemidef := by
  unfold finalEffect
  split_ifs
  · exact FilterControl.selected_effect_positive
  · exact FilterControl.complementary_effect_positive

theorem final_complete : ∑ o : Qubit, finalEffect o = 1 := by
  simpa [Fin.sum_univ_two,finalEffect] using FilterControl.final_effects_complete

def wordProbability (P : List Symbol) (w : Outcomes P) (o : Qubit) (W : CMatrix Wire Wire) : ℂ :=
  bornFinal (wordChoi P w) FilterControl.flipChoi (finalEffect o) W

theorem lab_positive (M N : Choi) (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (labTest M N).PosSemidef := by
  change ((M ⊗ₖ N).submatrix (fun p : Lab => ((p.1,p.2.1),(p.2.2.1,p.2.2.2)))
    (fun p : Lab => ((p.1,p.2.1),(p.2.2.1,p.2.2.2)))).PosSemidef
  exact (hM.kronecker hN).submatrix _

theorem word_probability_nonnegative (P : List Symbol) (w : Outcomes P) (o : Qubit)
    (W : CMatrix Wire Wire) (hW : W.PosSemidef) : 0 ≤ wordProbability P w o W :=
  trace_psd_pairing _ _
    ((lab_positive _ _ (word_choi_positive P w) FilterControl.flip_positive).kronecker (final_positive o))
    (hW.submatrix _)

theorem born_sum_left {A : Type*} [Fintype A] (M : A → Choi) (N E : Choi)
    (W : CMatrix Wire Wire) : bornFinal (∑ a, M a) N E W = ∑ a, bornFinal (M a) N E W := by
  have he : labTest (∑ a, M a) N ⊗ₖ E = ∑ a, labTest (M a) N ⊗ₖ E := by
    ext i j
    simp [Matrix.kroneckerMap_apply,labTest,Matrix.sum_apply,Finset.sum_mul]
  rw [bornFinal,he,Finset.sum_mul,Matrix.trace_sum]
  rfl

theorem born_sum_final {A : Type*} [Fintype A] (M N : Choi) (E : A → Choi)
    (W : CMatrix Wire Wire) : bornFinal M N (∑ a, E a) W = ∑ a, bornFinal M N (E a) W := by
  have he : labTest M N ⊗ₖ (∑ a, E a) = ∑ a, labTest M N ⊗ₖ E a := by
    ext i j
    simp [Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [bornFinal,he,Finset.sum_mul,Matrix.trace_sum]
  rfl

theorem word_probability_normalized (P : List Symbol) (ψ : Qubit → ℂ)
    (hψ : Normalized ψ) (ρ : Density Qubit) :
    (∑ w : Outcomes P, ∑ o : Qubit, wordProbability P w o (switch ψ ρ.matrix)) = 1 := by
  simp only [wordProbability,← born_sum_final,← born_sum_left,final_complete]
  change born (∑ w : Outcomes P, wordChoi P w) FilterControl.flipChoi (switch ψ ρ.matrix) = 1
  exact born_switch_normalized ψ hψ ρ _ _ (word_total_tp P) FilterControl.flip_tp

theorem word_probability_law (P : List Symbol) (w : Outcomes P) (o : Qubit)
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    0 ≤ wordProbability P w o (switch ψ ρ.matrix) ∧
      wordProbability P w o (switch ψ ρ.matrix) ≤ 1 := by
  have hn := fun w o => word_probability_nonnegative P w o _ (switch_positive ψ ρ)
  refine ⟨hn w o,?_⟩
  calc
    _ ≤ ∑ t : Qubit, wordProbability P w t (switch ψ ρ.matrix) :=
      Finset.single_le_sum (fun t _ => hn w t) (Finset.mem_univ o)
    _ ≤ ∑ x : Outcomes P, ∑ t : Qubit, wordProbability P x t (switch ψ ρ.matrix) :=
      Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun t _ => hn x t)) (Finset.mem_univ w)
    _ = 1 := word_probability_normalized P ψ hψ ρ

theorem word_choi_return (P : List Symbol) (w : Outcomes P) :
    wordChoi P w = selectedChoi (wordAmplitude P w) := by
  simp only [wordChoi,selectedChoi,word_diagonal]

theorem word_event_return (P : List Symbol) (w : Outcomes P) (R : CMatrix Qubit Qubit) :
    wordProbability P w 0 (switch WitnessModel.target R) =
      (1/2 : ℂ) * quadratic R (star (wordAmplitude P w)) := by
  simpa only [wordProbability,finalEffect,if_pos rfl,word_choi_return,event] using
    event_return (wordAmplitude P w) R

def eventMass (P : List Symbol) (E : Finset (Outcomes P × Qubit)) (W : CMatrix Wire Wire) : ℂ :=
  ∑ e ∈ E, wordProbability P e.1 e.2 W

theorem event_empty (P : List Symbol) (W : CMatrix Wire Wire) : eventMass P ∅ W = 0 := by
  simp [eventMass]

theorem event_disjoint_union (P : List Symbol) (E F : Finset (Outcomes P × Qubit))
    (h : Disjoint E F) (W : CMatrix Wire Wire) :
    eventMass P (E ∪ F) W = eventMass P E W + eventMass P F W :=
  Finset.sum_union h

theorem event_full (P : List Symbol) (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    eventMass P Finset.univ (switch ψ ρ.matrix) = 1 := by
  simpa [eventMass,Fintype.sum_prod_type] using word_probability_normalized P ψ hψ ρ

theorem event_complement (P : List Symbol) (E : Finset (Outcomes P × Qubit))
    (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    eventMass P E (switch ψ ρ.matrix) + eventMass P Eᶜ (switch ψ ρ.matrix) = 1 := by
  rw [← event_disjoint_union P E Eᶜ disjoint_compl_right,Finset.union_compl]
  exact event_full P ψ hψ ρ

end SixBirdsQGGR.Operational.TrustedFilter
