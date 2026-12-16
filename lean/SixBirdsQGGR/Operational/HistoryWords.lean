import SixBirdsQGGR.Operational.HistoryRules
import SixBirdsQGGR.Operational.TrustedFilterWords

/-! Native probabilities for the explicitly declared scalar history rules and
the complete six-symbol trusted alphabet. Positivity is imposed on actual
finite events, without naming a geometry matrix or a spin-factor cone.
This is a candidate rule construction; full switch-alphabet applicability,
higher-order wiring and actual preparation availability remain separate. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Operational.History
open TrustedFilter

def probability (s : Data) (P : List Symbol) (w : Outcomes P) (o : Fin 2) : ℝ :=
  response s (if o=0 then wordAmplitude P w else signFlip (wordAmplitude P w))

def Positive (s : Data) : Prop :=
  ∀ (P : List Symbol) (w : Outcomes P) (o : Fin 2), 0 ≤ probability s P w o

def Normalized (s : Data) : Prop := mass s = 1

theorem probability_add (s t : Data) (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    probability (s+t) P w o = probability s P w o + probability t P w o :=
  response_add _ _ _

theorem probability_smul (r : ℝ) (s : Data) (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    probability (r • s) P w o = r * probability s P w o := response_smul _ _ _

theorem probability_sub (s t : Data) (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    probability (s-t) P w o = probability s P w o - probability t P w o := by
  rw [sub_eq_add_neg,probability_add]
  have he := probability_smul (-1) t P w o
  simp only [neg_one_smul,neg_one_mul] at he
  rw [he,sub_eq_add_neg]

theorem probability_final_sum (s : Data) (P : List Symbol) (w : Outcomes P) :
    (∑ o : Fin 2, probability s P w o) = diagonalMass s (wordAmplitude P w) := by
  simpa [probability,Fin.sum_univ_two] using final_complete s (wordAmplitude P w)

theorem word_mass_complete (P : List Symbol) (i : Fin 2) :
    (∑ w : Outcomes P, Complex.normSq (wordAmplitude P w i)) = 1 := by
  have he := congrArg (fun M => M i i) (word_complete P)
  simp only [Matrix.sum_apply,word_diagonal,Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,Pi.star_apply,
    Matrix.one_apply_eq] at he
  have hr := congrArg Complex.re he
  simpa only [map_star,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum,Complex.ofReal_re,Complex.one_re] using hr

theorem probability_total (s : Data) (P : List Symbol) :
    (∑ w : Outcomes P, ∑ o : Fin 2, probability s P w o) = mass s := by
  simp only [probability_final_sum,diagonalMass,Finset.sum_add_distrib,
    ← Finset.sum_mul,word_mass_complete,one_mul,mass]

theorem probability_normalized (s : Data) (hs : Normalized s) (P : List Symbol) :
    (∑ w : Outcomes P, ∑ o : Fin 2, probability s P w o) = 1 := by
  rw [probability_total]
  exact hs

theorem probability_law (s : Data) (hs : Positive s) (hn : Normalized s)
    (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    0 ≤ probability s P w o ∧ probability s P w o ≤ 1 := by
  refine ⟨hs P w o,?_⟩
  calc
    _ ≤ ∑ t : Fin 2, probability s P w t :=
      Finset.single_le_sum (fun t _ => hs P w t) (Finset.mem_univ o)
    _ ≤ ∑ x : Outcomes P, ∑ t : Fin 2, probability s P x t :=
      Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun t _ => hs P x t))
        (Finset.mem_univ w)
    _ = 1 := probability_normalized s hn P

theorem amplitude_append (P Q : List Symbol) (x : Outcomes P) (y : Outcomes Q) :
    wordAmplitude (P ++ Q) (appendOutcome x y) =
      fun i => wordAmplitude Q y i * wordAmplitude P x i := by
  induction P with
  | nil => funext i; simp [appendOutcome,wordAmplitude]
  | cons s P ih =>
    rcases x with ⟨o,x⟩
    funext i
    simp [appendOutcome,wordAmplitude,ih x]
    ring

/-- An unnormalized selected prefix is retained even at zero mass. This
equation is proved directly from scalar word composition, before recognition. -/
theorem probability_after_word (s : Data) (P Q : List Symbol)
    (x : Outcomes P) (y : Outcomes Q) (o : Fin 2) :
    probability (update (wordAmplitude P x) s) Q y o =
      probability s (P ++ Q) (appendOutcome x y) o := by
  unfold probability
  rw [response_update,amplitude_append]
  congr 1
  funext i
  by_cases ho : o=0
  · simp [ho]
  · simp only [ho,if_false,signFlip]
    split_ifs <;> ring

theorem positive_after_word (s : Data) (hs : Positive s) (P : List Symbol) (x : Outcomes P) :
    Positive (update (wordAmplitude P x) s) := by
  intro Q y o
  rw [probability_after_word]
  exact hs _ _ _

theorem positive_zero : Positive 0 := by
  intro P w o
  simp [probability,zero_response]

theorem positive_add (s t : Data) (hs : Positive s) (ht : Positive t) : Positive (s+t) := by
  intro P w o
  rw [probability_add]
  exact add_nonneg (hs P w o) (ht P w o)

theorem positive_smul (r : ℝ) (hr : 0 ≤ r) (s : Data) (hs : Positive s) :
    Positive (r • s) := by
  intro P w o
  rw [probability_smul]
  exact mul_nonneg hr (hs P w o)

theorem positive_mass_nonnegative (s : Data) (hs : Positive s) : 0 ≤ mass s := by
  rw [← probability_total s []]
  exact Finset.sum_nonneg (fun w _ => Finset.sum_nonneg (fun o _ => hs [] w o))

def condition (s : Data) : Data := if mass s = 0 then 0 else (mass s)⁻¹ • s

theorem condition_zero_mass (s : Data) (hs : mass s = 0) : condition s = 0 := by
  simp [condition,hs]

theorem condition_positive (s : Data) (hs : Positive s) : Positive (condition s) := by
  unfold condition
  split_ifs
  · exact positive_zero
  · exact positive_smul _ (inv_nonneg.mpr (positive_mass_nonnegative s hs)) s hs

theorem condition_normalized (s : Data) (hs : 0 < mass s) : Normalized (condition s) := by
  unfold condition Normalized
  rw [if_neg hs.ne',mass_smul,inv_mul_cancel₀ hs.ne']

theorem conditional_probability (s : Data) (hs : 0 < mass s)
    (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    probability (condition s) P w o = probability s P w o / mass s := by
  rw [condition,if_neg hs.ne',probability_smul,div_eq_mul_inv,mul_comm]

def eventMass (s : Data) (P : List Symbol) (E : Finset (Outcomes P × Fin 2)) : ℝ :=
  ∑ e ∈ E, probability s P e.1 e.2

theorem event_disjoint_union (s : Data) (P : List Symbol)
    (E F : Finset (Outcomes P × Fin 2)) (h : Disjoint E F) :
    eventMass s P (E ∪ F) = eventMass s P E + eventMass s P F := Finset.sum_union h

theorem event_complement (s : Data) (P : List Symbol) (E : Finset (Outcomes P × Fin 2)) :
    eventMass s P E + eventMass s P Eᶜ = mass s := by
  rw [← event_disjoint_union s P E Eᶜ disjoint_compl_right,Finset.union_compl]
  simpa [eventMass,Fintype.sum_prod_type] using probability_total s P

end SixBirdsQGGR.Operational.History
