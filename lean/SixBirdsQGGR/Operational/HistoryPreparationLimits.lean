import SixBirdsQGGR.Operational.HistoryPreparationDensity

/-! An explicit mathematical completion rule for the native preparation
calculus: a lawful finite-procedure sequence whose native data are Cauchy.
Its returned value is obtained from completeness, not supplied as a field.
This adds a declared infinite-procedure rule; it is not a proof that physical
QG sources implement it, nor a bound on success costs or completion resources. -/
noncomputable section
open Filter
namespace SixBirdsQGGR.Operational.History
open TrustedFilter

theorem mass_continuous : Continuous mass := by unfold mass; fun_prop

theorem response_continuous (a : Amplitudes) : Continuous (fun s : Data => response s a) := by
  unfold response diagonalMass
  fun_prop

theorem probability_continuous (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    Continuous (fun s : Data => probability s P w o) := response_continuous _

theorem update_continuous (a : Amplitudes) : Continuous (update a) := by
  unfold update
  fun_prop

theorem condition_continuousAt (s : Data) (hs : mass s ≠ 0) : ContinuousAt condition s := by
  have hc : ContinuousAt (fun t : Data => (mass t)⁻¹ • t) s :=
    (mass_continuous.continuousAt.inv₀ hs).smul continuousAt_id
  apply hc.congr_of_eventuallyEq
  filter_upwards [mass_continuous.continuousAt.eventually_ne hs] with t ht
  simp [condition,ht]

structure CauchyPreparation where
  code : ℕ → Preparation
  lawful : ∀ n, Lawful (code n)
  cauchy : CauchySeq (fun n => evaluate (code n))

def evaluateLimit (p : CauchyPreparation) : Data :=
  Classical.choose (cauchySeq_tendsto_of_complete p.cauchy)

theorem evaluate_limit_tendsto (p : CauchyPreparation) :
    Tendsto (fun n => evaluate (p.code n)) atTop (nhds (evaluateLimit p)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete p.cauchy)

theorem evaluate_limit_unique (p : CauchyPreparation) (s : Data)
    (hs : Tendsto (fun n => evaluate (p.code n)) atTop (nhds s)) : evaluateLimit p = s :=
  tendsto_nhds_unique (evaluate_limit_tendsto p) hs

theorem evaluate_limit_positive (p : CauchyPreparation) : Positive (evaluateLimit p) := by
  intro P w o
  have ht := (probability_continuous P w o).continuousAt.tendsto.comp (evaluate_limit_tendsto p)
  exact isClosed_Ici.mem_of_tendsto ht
    (Eventually.of_forall (fun n => evaluate_positive (p.code n) P w o))

theorem evaluate_limit_normalized (p : CauchyPreparation) : Normalized (evaluateLimit p) := by
  have hc : IsClosed {s : Data | Normalized s} :=
    isClosed_eq mass_continuous continuous_const
  exact hc.mem_of_tendsto (evaluate_limit_tendsto p)
    (Eventually.of_forall (fun n => evaluate_normalized _ (p.lawful n)))

theorem limit_probability (p : CauchyPreparation) (P : List Symbol) (w : Outcomes P) (o : Fin 2) :
    Tendsto (fun n => probability (evaluate (p.code n)) P w o) atTop
      (nhds (probability (evaluateLimit p) P w o)) :=
  (probability_continuous P w o).continuousAt.tendsto.comp (evaluate_limit_tendsto p)

theorem limit_update (p : CauchyPreparation) (a : Amplitudes) :
    Tendsto (fun n => update a (evaluate (p.code n))) atTop
      (nhds (update a (evaluateLimit p))) :=
  (update_continuous a).continuousAt.tendsto.comp (evaluate_limit_tendsto p)

theorem limit_conditioned_update (p : CauchyPreparation) (a : Amplitudes)
    (ha : 0 < mass (update a (evaluateLimit p))) :
    Tendsto (fun n => condition (update a (evaluate (p.code n)))) atTop
      (nhds (condition (update a (evaluateLimit p)))) :=
  (condition_continuousAt _ ha.ne').tendsto.comp (limit_update p a)

def constantPreparation (p : Preparation) (hp : Lawful p) : CauchyPreparation where
  code := fun _ => p
  lawful := fun _ => hp
  cauchy := cauchySeq_const _

theorem constant_preparation_return (p : Preparation) (hp : Lawful p) :
    evaluateLimit (constantPreparation p hp) = evaluate p :=
  evaluate_limit_unique _ _ tendsto_const_nhds

theorem ray_limit_preparation (z : ℂ) :
    ∃ p : CauchyPreparation, evaluateLimit p = ray z := by
  obtain ⟨p,hp,ht⟩ := ray_preparation_sequence z
  let q : CauchyPreparation := ⟨p,hp,ht.cauchySeq⟩
  exact ⟨q,evaluate_limit_unique q _ ht⟩

theorem endpoint_limit_preparation (c : Fin 2) :
    ∃ p : CauchyPreparation, evaluateLimit p = endpoint c := by
  refine ⟨constantPreparation (endpointPreparation c) (endpoint_preparation_lawful c),?_⟩
  rw [constant_preparation_return,endpoint_preparation_return]

theorem pure_limit_preparation (a : Amplitudes) (ha : ∃ i, a i ≠ 0) :
    ∃ p : CauchyPreparation, evaluateLimit p = condition (pureData a) := by
  by_cases h1 : a 1 = 0
  · have h0 : a 0 ≠ 0 := by
      obtain ⟨i,hi⟩ := ha
      fin_cases i
      · exact hi
      · exact (hi h1).elim
    have he : condition (pureData a) = endpoint 0 := by
      rw [pure_single_sector a 0 (by intro i hi; fin_cases i <;> simp_all)]
      rw [condition_scale _ (Complex.normSq_pos.mpr h0),endpoint_condition]
    rw [he]
    exact endpoint_limit_preparation 0
  · rw [condition_pure_ratio a h1]
    exact ray_limit_preparation _

theorem mixture_limit_tendsto (r : Coin) (p q : CauchyPreparation) :
    Tendsto (fun n => evaluate (.randomize r (p.code n) (q.code n))) atTop
      (nhds (r.val • evaluateLimit p + (1-r.val) • evaluateLimit q)) := by
  exact ((evaluate_limit_tendsto p).const_smul r.val).add
    ((evaluate_limit_tendsto q).const_smul (1-r.val))

def randomizeLimits (r : Coin) (p q : CauchyPreparation) : CauchyPreparation where
  code := fun n => .randomize r (p.code n) (q.code n)
  lawful := fun n => .randomize r _ _ (p.lawful n) (q.lawful n)
  cauchy := (mixture_limit_tendsto r p q).cauchySeq

theorem randomize_limits_return (r : Coin) (p q : CauchyPreparation) :
    evaluateLimit (randomizeLimits r p q) = r.val • evaluateLimit p + (1-r.val) • evaluateLimit q :=
  evaluate_limit_unique _ _ (mixture_limit_tendsto r p q)

end SixBirdsQGGR.Operational.History
