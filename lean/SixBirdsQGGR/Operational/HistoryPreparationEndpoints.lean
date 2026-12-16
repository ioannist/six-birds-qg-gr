import SixBirdsQGGR.Operational.HistoryPreparations

/-! The complementary outcomes are substantive preparation operations: they
reach both exact one-sector endpoints in one finite step. Neither endpoint is
inserted as a primitive source. Scope is the declared scalar-history calculus. -/
noncomputable section
namespace SixBirdsQGGR.Operational.History
open TrustedFilter Process.SelectiveFilter

def endpoint (c : Fin 2) : Data := (fun i => if i=c then 1 else 0, 0)
def endpointSymbol (c : Fin 2) : Symbol := if c=0 then .leftOne else .rightOne

def endpointAmplitude : ℝ := Real.sqrt (1-Real.exp (-1)*Real.exp (-1))

theorem endpoint_amplitude_positive : 0 < endpointAmplitude := by
  have hp := Real.exp_pos (-1)
  have hb : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  apply Real.sqrt_pos.mpr
  nlinarith

theorem endpoint_branch (c i : Fin 2) :
    branchAmplitude (endpointSymbol c) 1 i =
      if i=c then (endpointAmplitude : ℂ) else 0 := by
  have he : Complex.normSq (Complex.exp (-1)) = Real.exp (-1)*Real.exp (-1) := by
    have hx : Complex.exp (-1) = (Real.exp (-1) : ℂ) := by
      simpa using (Complex.ofReal_exp (-1)).symm
    rw [hx,Complex.normSq_ofReal]
  fin_cases c <;> fin_cases i <;>
    norm_num [endpointSymbol,branchAmplitude,amplitude,damping,
      complementAmplitude,Complex.normSq_ofReal,endpointAmplitude] <;> rw [he]

theorem endpoint_mass (c : Fin 2) : mass (endpoint c) = 1 := by
  fin_cases c <;> norm_num [mass,endpoint]

theorem endpoint_condition (c : Fin 2) : condition (endpoint c) = endpoint c := by
  simp [condition,endpoint_mass]

theorem pure_single_sector (a : Amplitudes) (c : Fin 2)
    (ha : ∀ i, i ≠ c → a i = 0) : pureData a = Complex.normSq (a c) • endpoint c := by
  apply Prod.ext
  · funext i
    by_cases hi : i=c
    · simp [pureData,endpoint,hi]
    · simp [pureData,endpoint,hi,ha i hi]
  · change a 0 * star (a 1) = Complex.normSq (a c) • (0 : ℂ)
    fin_cases c
    · have he := ha 1 (by decide)
      simp [he]
    · have he := ha 0 (by decide)
      simp [he]

def endpointPreparation (c : Fin 2) : Preparation :=
  .postselect [endpointSymbol c] (1,()) .balanced

theorem endpoint_word_amplitude (c i : Fin 2) :
    wordAmplitude [endpointSymbol c] (1,()) i =
      if i=c then (endpointAmplitude : ℂ) else 0 := by
  simpa only [wordAmplitude,one_mul] using endpoint_branch c i

theorem endpoint_success_mass_positive (c : Fin 2) :
    0 < mass (update (wordAmplitude [endpointSymbol c] (1,())) balancedSource) := by
  rw [balanced_update,mass_smul]
  apply mul_pos (by norm_num)
  apply pure_mass_positive _ c
  rw [endpoint_word_amplitude,if_pos rfl]
  exact_mod_cast endpoint_amplitude_positive.ne'

theorem endpoint_preparation_lawful (c : Fin 2) : Lawful (endpointPreparation c) :=
  .postselect .balanced .balanced _ _ (endpoint_success_mass_positive c)

theorem endpoint_preparation_return (c : Fin 2) :
    evaluate (endpointPreparation c) = endpoint c := by
  change condition (update (wordAmplitude [endpointSymbol c] (1,())) balancedSource) = _
  rw [balanced_update,condition_scale (1/2) (by norm_num)]
  have he := pure_single_sector (wordAmplitude [endpointSymbol c] (1,())) c (by
    intro i hi
    simp [endpoint_word_amplitude,hi])
  rw [he]
  have hn : 0 < Complex.normSq (wordAmplitude [endpointSymbol c] (1,()) c) := by
    rw [endpoint_word_amplitude,if_pos rfl]
    exact Complex.normSq_pos.mpr (by exact_mod_cast endpoint_amplitude_positive.ne')
  rw [condition_scale _ hn,endpoint_condition]

end SixBirdsQGGR.Operational.History
