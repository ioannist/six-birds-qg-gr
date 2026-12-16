import SixBirdsQGGR.Operational.HistoryWords
import SixBirdsQGGR.Operational.TrustedFilterRatios

/-! A declared balanced source for the scalar-history rule candidate and its
actual selective-word returns. The source is one primitive procedure, not a
declaration that every positive geometry state is available. All definitions
here are native scalar data; no geometry matrix or Density is used. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Operational.History
open TrustedFilter

def pureData (a : Amplitudes) : Data :=
  (fun i => Complex.normSq (a i), a 0 * star (a 1))

def balancedSource : Data := (fun _ => 1/2, 1/2)

theorem pure_response (a b : Amplitudes) :
    response (pureData a) b = Complex.normSq (a 0 * b 0 + a 1 * b 1) / 2 := by
  simp [response,diagonalMass,pureData,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]
  ring

theorem pure_positive (a : Amplitudes) : Positive (pureData a) := by
  intro P w o
  unfold probability
  rw [pure_response]
  exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)

theorem balanced_pure : balancedSource = (1/2 : ℝ) • pureData (fun _ => 1) := by
  apply Prod.ext
  · funext i; simp [balancedSource,pureData]
  · norm_num [balancedSource,pureData,Complex.real_smul]

theorem balanced_positive : Positive balancedSource := by
  rw [balanced_pure]
  exact positive_smul _ (by norm_num) _ (pure_positive _)

theorem balanced_normalized : Normalized balancedSource := by
  norm_num [Normalized,mass,balancedSource]

theorem balanced_update (a : Amplitudes) :
    update a balancedSource = (1/2 : ℝ) • pureData a := by
  apply Prod.ext
  · funext i
    simp [update,balancedSource,pureData]
    ring
  · simp [update,balancedSource,pureData,Complex.real_smul]
    ring

theorem pure_smul (c : ℂ) (a : Amplitudes) :
    pureData (fun i => c * a i) = Complex.normSq c • pureData a := by
  apply Prod.ext
  · funext i; simp [pureData,Complex.normSq_mul]
  · change c * a 0 * star (c * a 1) = (Complex.normSq c : ℂ) * (a 0 * star (a 1))
    simp only [star_mul,Complex.normSq_eq_conj_mul_self,Complex.star_def]
    ring

theorem condition_scale (r : ℝ) (hr : 0 < r) (s : Data) :
    condition (r • s) = condition s := by
  unfold condition
  rw [mass_smul]
  by_cases hs : mass s = 0
  · simp [hs]
  · rw [if_neg (mul_ne_zero hr.ne' hs),if_neg hs,smul_smul]
    congr 1
    field_simp

theorem pure_mass_positive (a : Amplitudes) (i : Fin 2) (hi : a i ≠ 0) :
    0 < mass (pureData a) := by
  have hp := Complex.normSq_pos.mpr hi
  fin_cases i <;>
    dsimp [mass,pureData] at * <;>
    linarith [Complex.normSq_nonneg (a 0),Complex.normSq_nonneg (a 1)]

theorem selected_source_mass_positive (P : List Symbol) :
    0 < mass (update (selectedAmplitude P) balancedSource) := by
  rw [balanced_update,mass_smul]
  exact mul_pos (by norm_num) (pure_mass_positive _ 1 (selected_nonzero P 1))

theorem selected_source_normalized (P : List Symbol) :
    Normalized (condition (update (selectedAmplitude P) balancedSource)) :=
  condition_normalized _ (selected_source_mass_positive P)

theorem selected_source_positive (P : List Symbol) :
    Positive (condition (update (selectedAmplitude P) balancedSource)) :=
  condition_positive _ (positive_after_word _ balanced_positive P (selected P))

end SixBirdsQGGR.Operational.History
