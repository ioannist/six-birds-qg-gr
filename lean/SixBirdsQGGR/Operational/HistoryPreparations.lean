import SixBirdsQGGR.Operational.HistorySources

/-! Finite preparation procedures for the declared scalar-history candidate.
The only source primitive is balancedSource. Postselection specifies an actual
word and reported outcome; finite classical randomization has its own code.
No constructor accepts a geometry matrix, arbitrary positive data or a pure
amplitude ray. Lawful postselection requires positive measured branch mass.
Zero branches remain zero data and are not accepted as normalized sources. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Operational.History
open TrustedFilter

abbrev Coin := {r : ℝ // 0 ≤ r ∧ r ≤ 1}

inductive Preparation
  | balanced
  | postselect (P : List Symbol) (w : Outcomes P) (previous : Preparation)
  | randomize (r : Coin) (left right : Preparation)

def evaluate : Preparation → Data
  | .balanced => balancedSource
  | .postselect P w p => condition (update (wordAmplitude P w) (evaluate p))
  | .randomize r p q => r.val • evaluate p + (1-r.val) • evaluate q

inductive Lawful : Preparation → Prop
  | balanced : Lawful .balanced
  | postselect (p : Preparation) (hp : Lawful p) (P : List Symbol) (w : Outcomes P)
      (hs : 0 < mass (update (wordAmplitude P w) (evaluate p))) :
      Lawful (.postselect P w p)
  | randomize (r : Coin) (p q : Preparation) (hp : Lawful p) (hq : Lawful q) :
      Lawful (.randomize r p q)

theorem evaluate_positive (p : Preparation) : Positive (evaluate p) := by
  induction p with
  | balanced => exact balanced_positive
  | postselect P w p ih => exact condition_positive _ (positive_after_word _ ih P w)
  | randomize r p q hp hq =>
    exact positive_add _ _ (positive_smul _ r.property.1 _ hp)
      (positive_smul _ (sub_nonneg.mpr r.property.2) _ hq)

theorem mass_add (s t : Data) : mass (s+t) = mass s + mass t := by
  simp [mass]
  ring

theorem evaluate_normalized (p : Preparation) (hp : Lawful p) : Normalized (evaluate p) := by
  induction hp with
  | balanced => exact balanced_normalized
  | postselect p hp P w hs ih => exact condition_normalized _ hs
  | randomize r p q hp hq ihp ihq =>
    change mass (r.val • evaluate p + (1-r.val) • evaluate q) = 1
    rw [mass_add,mass_smul,mass_smul,ihp,ihq]
    ring

theorem preparation_probability_law (p : Preparation) (hp : Lawful p)
    (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    0 ≤ probability (evaluate p) P w o ∧ probability (evaluate p) P w o ≤ 1 :=
  probability_law _ (evaluate_positive p) (evaluate_normalized p hp) P w o

theorem branch_success_mass (p : Preparation) (P : List Symbol) (w : Outcomes P) :
    mass (update (wordAmplitude P w) (evaluate p)) =
      ∑ o : Fin 2, probability (evaluate p) P w o := by
  rw [update_mass,probability_final_sum]

theorem postselected_probability (p : Preparation) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (o : Fin 2)
    (hs : 0 < mass (update (wordAmplitude P w) (evaluate p))) :
    probability (evaluate (.postselect P w p)) Q v o =
      probability (evaluate p) (P++Q) (appendOutcome w v) o /
        mass (update (wordAmplitude P w) (evaluate p)) := by
  rw [evaluate,conditional_probability _ hs,probability_after_word]

theorem randomization_probability (r : Coin) (p q : Preparation)
    (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    probability (evaluate (.randomize r p q)) P w o =
      r.val * probability (evaluate p) P w o + (1-r.val) * probability (evaluate q) P w o := by
  rw [evaluate,probability_add,probability_smul,probability_smul]

def selectedPreparation (P : List Symbol) : Preparation := .postselect P (selected P) .balanced

theorem selected_preparation_lawful (P : List Symbol) : Lawful (selectedPreparation P) :=
  .postselect .balanced .balanced P (selected P) (selected_source_mass_positive P)

theorem selected_preparation_return (P : List Symbol) :
    evaluate (selectedPreparation P) = condition (pureData (selectedAmplitude P)) := by
  change condition (update (selectedAmplitude P) balancedSource) = _
  rw [balanced_update,condition_scale (1/2) (by norm_num)]

theorem zero_branch_not_lawful (p : Preparation) (P : List Symbol) (w : Outcomes P)
    (hs : mass (update (wordAmplitude P w) (evaluate p)) = 0) :
    ¬ Lawful (.postselect P w p) := by
  intro h
  cases h with
  | postselect _ _ _ _ hpos => exact (ne_of_gt hpos) hs

theorem zero_branch_retained (p : Preparation) (P : List Symbol) (w : Outcomes P)
    (hs : mass (update (wordAmplitude P w) (evaluate p)) = 0) :
    evaluate (.postselect P w p) = 0 := condition_zero_mass _ hs

end SixBirdsQGGR.Operational.History
