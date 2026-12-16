import SixBirdsQGGR.Operational.HistoryRecognition
import SixBirdsQGGR.Process.SelectiveFilterControls
import SixBirdsQGGR.Operational.TrustedFilterConeControls

/-! Discriminating controls for the declared scalar-history rule construction.
Native positive data are not equated with available preparation procedures. -/
noncomputable section
open scoped ComplexOrder
namespace SixBirdsQGGR.Operational.History
open Process Process.SelectiveFilter TrustedFilter

def imaginaryData : Data := (fun _ => 1/2, -Complex.I)
def dephasedData : Data := (fun _ => 1/2, 0)
def rationalData : Data := (fun i => if i=0 then 1 else 0, 1/4)

theorem imaginary_normalized : Normalized imaginaryData := by
  norm_num [Normalized,mass,imaginaryData]

theorem empty_misses_imaginary (w : Outcomes []) (o : Fin 2) :
    probability imaginaryData [] w o = probability dephasedData [] w o := by
  fin_cases o <;>
    norm_num [probability,response,diagonalMass,wordAmplitude,signFlip,
      imaginaryData,dephasedData]

theorem imaginary_matrix : matrix imaginaryData = imaginaryCandidate := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrix,imaginaryData,imaginaryCandidate]

theorem imaginary_not_native_positive : ¬ Positive imaginaryData := by
  rw [positive_iff_matrix,imaginary_matrix]
  exact imaginary_not_positive

theorem imaginary_fails_selected_word : ∃ P : List Symbol,
    ¬ 0 ≤ probability imaginaryData P (selected P) 0 := by
  obtain ⟨P,hP⟩ := imaginary_fails_word
  refine ⟨P,?_⟩
  intro hp
  apply hP
  rw [← imaginary_matrix,← selected_event_return]
  exact Complex.nonneg_iff.mpr ⟨hp,by simp⟩

theorem rational_native_negative_event :
    response rationalData (fun i => if i=0 then 5/13 else -1) = -(15/676) := by
  norm_num [response,diagonalMass,rationalData,Complex.normSq_apply]

theorem zero_condition_not_normalized : ¬ Normalized (condition 0) := by
  norm_num [condition,Normalized,mass]

theorem selected_final_alone_incomplete :
    probability dephasedData [] () 0 ≠ mass dephasedData := by
  norm_num [probability,response,diagonalMass,wordAmplitude,dephasedData,mass]

theorem native_half_factor :
    response ((fun _ => 1),0) (fun _ => 1) = 1 := by
  norm_num [response,diagonalMass]

theorem sign_update_keeps_mass_changes_interference :
    mass (update (fun i => if i=0 then 1 else -1) ((fun _ => 1/2),1/2)) = 1 ∧
    (update (fun i => if i=0 then 1 else -1) ((fun _ => 1/2),1/2)).2 = -(1/2) := by
  norm_num [mass,update]

end SixBirdsQGGR.Operational.History
