import SixBirdsQGGR.Operational.ExperimentCarrier

/-! Readouts on the actual prepared experiment carrier. Every public laboratory
outcome and final report has its own positive, unnormalized output. The full
process returns retain every lab word and final protocol label. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments
open Process History TrustedLab InstrumentTrees

abbrev LeftReports (e : Experiment) := Outcomes e.schedule.left
abbrev RightReports (e : Experiment) := Outcomes e.schedule.right
abbrev FinalReports (e : Experiment) := Leaves e.schedule.final

def output (e : Experiment) (w : LeftReports e) (v : RightReports e) (l : FinalReports e) :
    History.Output.Raw := History.Output.treeLeaf e.schedule.final l
      (History.Output.word e.preparation.data e.preparation.target e.schedule.left e.schedule.right w v)

def totalOutput (e : Experiment) (w : LeftReports e) (v : RightReports e) : History.Output.Raw :=
  History.Output.treeTotal e.schedule.final
    (History.Output.word e.preparation.data e.preparation.target e.schedule.left e.schedule.right w v)

theorem output_return (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) :
    History.Output.processOutput (wordChoi e.schedule.left w) (wordChoi e.schedule.right v)
      (selected e l) = output e w v l := by
  exact History.Output.tree_word_return _ _ _ _ _ _ w v

theorem total_output_return (e : Experiment) (w : LeftReports e) (v : RightReports e) :
    History.Output.processOutput (wordChoi e.schedule.left w) (wordChoi e.schedule.right v)
      (process e) = totalOutput e w v := by
  rw [process,History.Output.tree_total_return]
  change History.Output.treeTotal e.schedule.final
    (History.Output.processOutput (wordChoi e.schedule.left w) (wordChoi e.schedule.right v)
      (switch e.preparation.target (History.matrix e.preparation.data))) = _
  rw [History.Output.process_output_word]
  rfl

theorem output_positive (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) : (output e w v l).PosSemidef :=
  History.Output.tree_leaf_positive _ _ _ (History.Output.word_positive _
    (canonical_native_positive e.preparation.geometry) _ _ _ w v)

theorem output_forget (e : Experiment) (w : LeftReports e) (v : RightReports e) :
    (∑ l, output e w v l) = totalOutput e w v := History.Output.tree_forget _ _

def probability (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) (E : CMatrix Final Final) : ℝ :=
  (Matrix.trace (E * output e w v l)).re

theorem probability_return (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) (E : CMatrix Final Final) :
    probability e w v l E = (bornFinal (wordChoi e.schedule.left w)
      (wordChoi e.schedule.right v) E (selected e l)).re := by
  rw [History.Output.process_output_pairing,output_return]
  rfl

theorem probability_normalized {α : Type*} [Fintype α] (e : Experiment)
    (E : α → CMatrix Final Final) (hE : ∑ a, E a = 1) :
    (∑ w : LeftReports e, ∑ v : RightReports e, ∑ l : FinalReports e, ∑ a,
      probability e w v l (E a)) = 1 :=
  History.Output.tree_word_probability_sum _ _ hE _
    (canonical_native_positive e.preparation.geometry)
    (canonical_native_normalized e.preparation.geometry) _ e.preparation.normalized _ _

theorem probability_bounds {α : Type*} [Fintype α] (e : Experiment)
    (E : α → CMatrix Final Final) (hpE : ∀ a, (E a).PosSemidef) (hE : ∑ a, E a = 1)
    (w : LeftReports e) (v : RightReports e) (l : FinalReports e) (a : α) :
    0 ≤ probability e w v l (E a) ∧ probability e w v l (E a) ≤ 1 :=
  History.Output.tree_word_probability_bounds _ _ hpE hE _
    (canonical_native_positive e.preparation.geometry)
    (canonical_native_normalized e.preparation.geometry) _ e.preparation.normalized _ _ w v l a

def mass (e : Experiment) (w : LeftReports e) (v : RightReports e) (l : FinalReports e) : ℝ :=
  (Matrix.trace (output e w v l)).re

theorem mass_return (e : Experiment) (w : LeftReports e) (v : RightReports e) (l : FinalReports e) :
    mass e w v l = (born (wordChoi e.schedule.left w) (wordChoi e.schedule.right v) (selected e l)).re :=
  History.Output.tree_mass_return _ _ _ _ _ _ w v

theorem zero_mass_output (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) (hm : mass e w v l = 0) : output e w v l = 0 :=
  (psd_real_trace_zero_iff _ (output_positive e w v l)).mp hm

theorem continue_output (e : Experiment) (U : Leaves e.schedule.final → Protocol)
    (w : LeftReports e) (v : RightReports e) (l : FinalReports e) (m : Leaves (U l)) :
    output (extendExperiment e U) w v (graftLeaf e.schedule.final U l m) =
      History.Output.treeLeaf (U l) m (output e w v l) :=
  History.Output.tree_leaf_graft _ _ _ _ _

theorem continue_mass_sum (e : Experiment) (U : Leaves e.schedule.final → Protocol)
    (w : LeftReports e) (v : RightReports e) (l : FinalReports e) :
    (∑ m : Leaves (U l), mass (extendExperiment e U) w v (graftLeaf e.schedule.final U l m)) =
      mass e w v l := History.Output.prefix_mass_sum _ _ _ _

def posterior (e : Experiment) (w : LeftReports e) (v : RightReports e)
    (l : FinalReports e) (hm : 0 < mass e w v l) : Density Final where
  matrix := (mass e w v l)⁻¹ • output e w v l
  positive := (output_positive e w v l).smul (le_of_lt (inv_pos.mpr hm))
  trace_one := by
    rw [Matrix.trace_smul,hermitian_trace_real _ (output_positive e w v l).isHermitian,
      Complex.real_smul,← Complex.ofReal_mul]
    change (((mass e w v l)⁻¹ * mass e w v l : ℝ) : ℂ) = 1
    rw [inv_mul_cancel₀ (ne_of_gt hm),Complex.ofReal_one]

theorem conditional_continue (e : Experiment) (U : Leaves e.schedule.final → Protocol)
    (w : LeftReports e) (v : RightReports e) (l : FinalReports e) (m : Leaves (U l))
    (hm : 0 < mass e w v l) (E : CMatrix Final Final) :
    History.Output.treeProbability (U l) m E (posterior e w v l hm).matrix =
      probability (extendExperiment e U) w v (graftLeaf e.schedule.final U l m) E / mass e w v l := by
  exact History.Output.conditional_graft_probability _ _ _ _ _
    (History.Output.word_positive _ (canonical_native_positive e.preparation.geometry) _ _ _ w v) hm E

end SixBirdsQGGR.Operational.Experiments
