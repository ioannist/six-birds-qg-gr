import SixBirdsQGGR.Operational.HistoryPreparationLimits

/-! Actual postselection on completed procedures: discard a finite prefix
until the measured branch mass is positive, then postselect that same word
on every remaining finite procedure. No source for the returned data is chosen
by inverse representation. The limit-mass positivity hypothesis is essential. -/
noncomputable section
open Filter
namespace SixBirdsQGGR.Operational.History
open TrustedFilter

theorem eventually_positive_branch (p : CauchyPreparation) (P : List Symbol) (w : Outcomes P)
    (hp : 0 < mass (update (wordAmplitude P w) (evaluateLimit p))) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < mass (update (wordAmplitude P w) (evaluate (p.code n))) := by
  have ht := mass_continuous.continuousAt.tendsto.comp (limit_update p (wordAmplitude P w))
  exact eventually_atTop.mp (ht.eventually (lt_mem_nhds hp))

def postselectThreshold (p : CauchyPreparation) (P : List Symbol) (w : Outcomes P)
    (hp : 0 < mass (update (wordAmplitude P w) (evaluateLimit p))) : ℕ :=
  Classical.choose (eventually_positive_branch p P w hp)

theorem postselect_threshold_positive (p : CauchyPreparation) (P : List Symbol) (w : Outcomes P)
    (hp : 0 < mass (update (wordAmplitude P w) (evaluateLimit p))) (n : ℕ) :
    0 < mass (update (wordAmplitude P w)
      (evaluate (p.code (n+postselectThreshold p P w hp)))) := by
  apply Classical.choose_spec (eventually_positive_branch p P w hp)
  dsimp [postselectThreshold]
  omega

theorem postselect_code_limit (p : CauchyPreparation) (P : List Symbol) (w : Outcomes P)
    (hp : 0 < mass (update (wordAmplitude P w) (evaluateLimit p))) :
    Tendsto (fun n => evaluate (.postselect P w (p.code (n+postselectThreshold p P w hp))))
      atTop (nhds (condition (update (wordAmplitude P w) (evaluateLimit p)))) :=
  (limit_conditioned_update p (wordAmplitude P w) hp).comp
    (tendsto_add_atTop_nat (postselectThreshold p P w hp))

def postselectLimits (p : CauchyPreparation) (P : List Symbol) (w : Outcomes P)
    (hp : 0 < mass (update (wordAmplitude P w) (evaluateLimit p))) : CauchyPreparation where
  code n := .postselect P w (p.code (n+postselectThreshold p P w hp))
  lawful n := .postselect _ (p.lawful _) P w (postselect_threshold_positive p P w hp n)
  cauchy := (postselect_code_limit p P w hp).cauchySeq

theorem postselect_limit_return (p : CauchyPreparation) (P : List Symbol) (w : Outcomes P)
    (hp : 0 < mass (update (wordAmplitude P w) (evaluateLimit p))) :
    evaluateLimit (postselectLimits p P w hp) =
      condition (update (wordAmplitude P w) (evaluateLimit p)) :=
  evaluate_limit_unique _ _ (postselect_code_limit p P w hp)

theorem postselect_limit_probability (p : CauchyPreparation) (P Q : List Symbol)
    (w : Outcomes P) (v : Outcomes Q) (o : Fin 2)
    (hp : 0 < mass (update (wordAmplitude P w) (evaluateLimit p))) :
    probability (evaluateLimit (postselectLimits p P w hp)) Q v o =
      probability (evaluateLimit p) (P++Q) (appendOutcome w v) o /
        mass (update (wordAmplitude P w) (evaluateLimit p)) := by
  rw [postselect_limit_return,conditional_probability _ hp,probability_after_word]

end SixBirdsQGGR.Operational.History
