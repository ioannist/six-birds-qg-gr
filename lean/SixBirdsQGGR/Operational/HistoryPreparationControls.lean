import SixBirdsQGGR.Operational.HistoryPreparedStates
import SixBirdsQGGR.Operational.HistoryPreparationUpdates
import SixBirdsQGGR.Operational.TrustedFilterControls

/-! Controls distinguish finite selected reachability, complementary outcome
reachability, zero postselection, mixtures and completion of procedures. -/
noncomputable section
namespace SixBirdsQGGR.Operational.History
open TrustedFilter Process.SelectiveFilter

theorem selected_sector_positive (P : List Symbol) (i : Fin 2) :
    0 < (evaluate (selectedPreparation P)).1 i := by
  rw [selected_preparation_return]
  have hm := pure_mass_positive (selectedAmplitude P) i (selected_nonzero P i)
  rw [condition,if_neg hm.ne']
  change 0 < (mass (pureData (selectedAmplitude P)))⁻¹ * Complex.normSq (selectedAmplitude P i)
  exact mul_pos (inv_pos.mpr hm) (Complex.normSq_pos.mpr (selected_nonzero P i))

theorem selected_ne_endpoint (P : List Symbol) (c : Fin 2) :
    evaluate (selectedPreparation P) ≠ endpoint c := by
  intro h
  fin_cases c
  · have hp := selected_sector_positive P 1
    rw [h] at hp
    norm_num [endpoint] at hp
  · have hp := selected_sector_positive P 0
    rw [h] at hp
    norm_num [endpoint] at hp

theorem complementary_endpoint_available (c : Fin 2) :
    ∃ p : Preparation, Lawful p ∧ evaluate p = endpoint c :=
  ⟨endpointPreparation c,endpoint_preparation_lawful c,endpoint_preparation_return c⟩

theorem endpoint_success_mass_formula (c : Fin 2) :
    mass (update (wordAmplitude [endpointSymbol c] (1,())) balancedSource) =
      (1-Real.exp (-1)*Real.exp (-1))/2 := by
  have hp := Real.exp_pos (-1)
  have hb : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs : endpointAmplitude*endpointAmplitude = 1-Real.exp (-1)*Real.exp (-1) :=
    Real.mul_self_sqrt (by nlinarith)
  rw [update_mass]
  fin_cases c <;>
    norm_num [diagonalMass,balancedSource,endpoint_word_amplitude,Complex.normSq_ofReal]
    <;> rw [hs]
    <;> ring

theorem endpoint_success_mass_lt_one (c : Fin 2) :
    mass (update (wordAmplitude [endpointSymbol c] (1,())) balancedSource) < 1 := by
  rw [endpoint_success_mass_formula]
  nlinarith [Real.exp_pos (-1),sq_nonneg (Real.exp (-1))]

def zeroPreparation : Preparation := .postselect [.phase] (1,()) .balanced

theorem phase_word_zero_amplitude : wordAmplitude [.phase] (1,()) = fun _ => 0 := by
  funext i
  simp [wordAmplitude,branchAmplitude,amplitude,phase_complement]

theorem zero_preparation_return : evaluate zeroPreparation = 0 := by
  unfold zeroPreparation evaluate
  rw [phase_word_zero_amplitude]
  simp [update,condition,mass]

theorem zero_preparation_not_lawful : ¬ Lawful zeroPreparation := by
  apply zero_branch_not_lawful
  rw [phase_word_zero_amplitude]
  simp [mass,update]

def halfCoin : Coin := ⟨1/2,by norm_num,by norm_num⟩

theorem mixture_preparation_lawful :
    Lawful (.randomize halfCoin .balanced (endpointPreparation 0)) :=
  .randomize _ _ _ .balanced (endpoint_preparation_lawful 0)

theorem mixture_preparation_return :
    evaluate (.randomize halfCoin .balanced (endpointPreparation 0)) =
      ((fun i => if i=0 then 3/4 else 1/4),1/4) := by
  rw [evaluate,endpoint_preparation_return]
  apply Prod.ext
  · funext i
    fin_cases i <;> norm_num [halfCoin,evaluate,balancedSource,endpoint]
  · norm_num [halfCoin,evaluate,balancedSource,endpoint,Complex.real_smul]

theorem imaginary_rays_empty_agree (w : Outcomes []) (o : Fin 2) :
    probability (ray Complex.I) [] w o = probability (ray (-Complex.I)) [] w o := by
  fin_cases o <;> norm_num [probability,response,diagonalMass,wordAmplitude,signFlip,
    ray,Complex.normSq_apply,Complex.div_re,Complex.div_im]

theorem imaginary_rays_distinct : ray Complex.I ≠ ray (-Complex.I) := by
  intro h
  have hc := congrArg Prod.snd h
  norm_num [ray,Complex.normSq_apply,Complex.ext_iff] at hc

end SixBirdsQGGR.Operational.History
