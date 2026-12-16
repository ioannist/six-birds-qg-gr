import SixBirdsQGGR.Certificates.Q5PurityData
import SixBirdsQGGR.Tensors.Q5CoherentMaskPurity

/-! The complete generated value table returned to the actual original
physical density matrix at zero. This includes all 254 proper regions and
both endpoint masks, and separates rational values from analytic entropy. -/
noncomputable section
open scoped BigOperators Matrix
open SixBirdsQGGR.Certificates
namespace SixBirdsQGGR.Q5

theorem formPurityNumerator_eq_data (T : Finset (Fin 4)) :
    formPurityNumerator T=q5FormNumeratorData (encodedForms T) := by
  have hc := q5FormNumeratorData_eq (encodedForms T)
  rw [serialForms_encoded] at hc
  exact hc

theorem nonexceptional_original_purity_table (m : Fin 256) (hm : serialMask m∉exceptionalMasks) :
    matrixPurity (regionalState (maskRegion (serialMask m)) 0).marginalRight.matrix=
      (q5PurityNumeratorData m : ℝ)/(sourceDenominator : ℝ)^2 := by
  rw [nonexceptional_mask_purity_rational _ hm,maskPurityNumerator_forms,formPurityNumerator_eq_data,
    q5PurityNumeratorData_nonexceptional m hm]

theorem coherent_purity_table_value (j : Fin 3) (opposite : Bool) :
    (∑ h,coherentProbabilityZero j h^2)=
      (q5PurityNumeratorData (coherentMaskNumber j opposite) : ℝ)/(sourceDenominator : ℝ)^2 := by
  rw [q5PurityNumeratorData_coherent]
  fin_cases j <;> norm_num [q5CoherentNumeratorData,coherentProbabilityZero,sourceDenominator,
    Fin.sum_univ_succ,Matrix.cons_val_two]

theorem original_purity_table (m : Fin 256) :
    matrixPurity (regionalState (maskRegion (serialMask m)) 0).marginalRight.matrix=
      (q5PurityNumeratorData m : ℝ)/(sourceDenominator : ℝ)^2 := by
  by_cases hm : serialMask m∈exceptionalMasks
  · obtain ⟨⟨j,opposite⟩,_,he⟩ := Finset.mem_image.mp hm
    have hi : m=coherentMaskNumber j opposite :=
      serialMaskEquiv.injective (he.symm.trans (serialMask_coherent j opposite).symm)
    rw [hi,serialMask_coherent,sixCoherent_mask_purity_zero]
    exact coherent_purity_table_value j opposite
  · exact nonexceptional_original_purity_table m hm

theorem original_purity_table_all_masks (S : Finset (Fin 8)) :
    matrixPurity (regionalState (maskRegion S) 0).marginalRight.matrix=
      (q5PurityNumeratorData (encodedMask S) : ℝ)/(sourceDenominator : ℝ)^2 := by
  have hc := original_purity_table (encodedMask S)
  rw [serialMask_encoded] at hc
  exact hc

def properMaskNumber (i : Fin 254) : Fin 256 := ⟨i.val+1,by omega⟩

theorem properMaskNumber_proper (i : Fin 254) :
    serialMask (properMaskNumber i)≠∅ ∧ serialMask (properMaskNumber i)≠Finset.univ := by
  simp only [ne_eq,serialMask_empty_iff,serialMask_full_iff]
  constructor <;> intro he <;> have hv := congrArg Fin.val he <;> simp [properMaskNumber] at hv <;> omega

theorem properMaskNumber_covers (S : Finset (Fin 8)) (hne : S≠∅) (hproper : S≠Finset.univ) :
    ∃ i : Fin 254,serialMask (properMaskNumber i)=S := by
  let m := encodedMask S
  have hm0 : m≠0 := by
    intro he
    apply hne
    have hh := (serialMask_empty_iff m).mpr he
    simpa only [m,serialMask_encoded] using hh
  have hm255 : m≠255 := by
    intro he
    apply hproper
    have hh := (serialMask_full_iff m).mpr he
    simpa only [m,serialMask_encoded] using hh
  have hv0 : m.val≠0 := fun h => hm0 (Fin.ext h)
  have hv255 : m.val≠255 := fun h => hm255 (Fin.ext h)
  refine ⟨⟨m.val-1,by omega⟩,?_⟩
  have hh : properMaskNumber ⟨m.val-1,by omega⟩=m := by apply Fin.ext; simp [properMaskNumber]; omega
  rw [hh]
  exact serialMask_encoded S

theorem original_purity_all_254 (i : Fin 254) :
    matrixPurity (regionalState (maskRegion (serialMask (properMaskNumber i))) 0).marginalRight.matrix=
      (q5PurityNumeratorData (properMaskNumber i) : ℝ)/(sourceDenominator : ℝ)^2 :=
  original_purity_table _

end SixBirdsQGGR.Q5
