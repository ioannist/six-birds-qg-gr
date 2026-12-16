import SixBirdsQGGR.Foundation.SparseDiagonal
import SixBirdsQGGR.Tensors.Q5MaskClassification
import SixBirdsQGGR.Tensors.Q5MaskProbabilities

/-! An actual diagonal-entry witness for every nonempty terminal side of
size at most four, including coherent regions. No diagonal-reduction or
single-side injectivity hypothesis is used for this witness. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5

theorem sum_bridge_real (f : Bridge → ℝ) : ∑ u,f u=∑ i,∑ j,∑ k,f ![i,j,k] := by
  simpa [Fintype.sum_prod_type,tripleEquiv] using (Equiv.sum_comp tripleEquiv.symm f).symm

theorem mask_curve_diagonal_entry (S : Finset (Fin 8)) (t : ℝ) (a : MaskCoordinates S) :
    (regionalState (maskRegion S) t).marginalRight.matrix a a=(maskProbability S t a : ℂ) := by
  rw [regionalState_reduction,regional_reduction_return,mask_sparse_synthesis,
    sparse_reduction_diagonal_entry _ _ (mask_projection_joint_injective S),mask_amplitude_pushforward]

theorem maskProjection_zero (S : Finset (Fin 8)) : maskProjection S (0 : Bridge)=0 := by
  have hz (i : Fin 8) : physicalCoordinates (placement (0 : Bridge),placement 0) i=0 := by
    fin_cases i <;> rfl
  funext i
  exact hz i.val

theorem maskProbability_zero_ge_source (S : Finset (Fin 8)) (t : ℝ) :
    productProbability t (0 : Bridge) ≤ maskProbability S t 0 := by
  have hl := fiberSum_single_le (maskProjection S) (productProbability t) (productProbability_nonneg t) (0 : Bridge)
  simpa only [maskProjection_zero,maskProbability] using hl

theorem source_zero_probability_gt_ninth : (1/9 : ℝ) < productProbability 0 (0 : Bridge) := by
  norm_num [productProbability,Curve.probability,Curve.amplitude_zero,Curve.initial,Fin.prod_univ_succ]

theorem singleton_projection_zero_iff (i : Fin 8) (u : Bridge) :
    maskProjection {i} u=0 ↔ physicalCoordinates (placement u,placement u) i=0 := by
  constructor
  · intro he
    exact congrFun he ⟨i,by simp⟩
  · intro hi
    funext j
    have hj : j.val=i := Finset.mem_singleton.mp j.property
    change physicalCoordinates (placement u,placement u) j.val=0
    rw [hj]
    exact hi

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem singleton_zero_probability_gt_third (i : Fin 8) :
    (1/3 : ℝ) < maskProbability {i} 0 0 := by
  unfold maskProbability fiberSum
  simp_rw [singleton_projection_zero_iff,physicalLabel_form]
  have hf (m : Fin 4) : (1/3 : ℝ) <
      ∑ u : Bridge,if formValue u m=0 then productProbability 0 u else 0 := by
    fin_cases m
    · change (1/3 : ℝ) < ∑ u : Bridge,if u 0=0 then productProbability 0 u else 0
      rw [sum_bridge_real]
      norm_num [Fin.sum_univ_succ,productProbability,Fin.prod_univ_succ,
        Curve.probability,Curve.amplitude_zero,Curve.initial,Matrix.cons_val_two]
    · change (1/3 : ℝ) < ∑ u : Bridge,if u 1=0 then productProbability 0 u else 0
      rw [sum_bridge_real]
      norm_num [Fin.sum_univ_succ,productProbability,Fin.prod_univ_succ,
        Curve.probability,Curve.amplitude_zero,Curve.initial,Matrix.cons_val_two]
    · change (1/3 : ℝ) < ∑ u : Bridge,if u 2=0 then productProbability 0 u else 0
      rw [sum_bridge_real]
      norm_num [Fin.sum_univ_succ,productProbability,Fin.prod_univ_succ,
        Curve.probability,Curve.amplitude_zero,Curve.initial,Matrix.cons_val_two]
    · change (1/3 : ℝ) < ∑ u : Bridge,if u 0+u 1+u 2=0 then productProbability 0 u else 0
      rw [sum_bridge_real]
      norm_num [Fin.sum_univ_succ,productProbability,Fin.prod_univ_succ,
        Curve.probability,Curve.amplitude_zero,Curve.initial,Matrix.cons_val_two,
        Fin.ext_iff,Fin.add_def]
  exact hf (terminalForm i)

theorem small_side_zero_probability_nonflat (S : Finset (Fin 8)) (hne : S≠∅) (hsmall : S.card ≤ 4) :
    1 < (3 : ℝ)^S.card*maskProbability S 0 0 := by
  have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  by_cases hs : S.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    simpa using (show 1 < (3 : ℝ)*maskProbability {i} 0 0 by
      linarith [singleton_zero_probability_gt_third i])
  · have hk : 2 ≤ S.card := by omega
    have hd : (9 : ℝ) ≤ (3 : ℝ)^S.card := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 3) hk)
    have hq : (1/9 : ℝ) < maskProbability S 0 0 :=
      source_zero_probability_gt_ninth.trans_le (maskProbability_zero_ge_source S 0)
    have hm := mul_le_mul_of_nonneg_right hd (le_of_lt (by linarith : 0 < maskProbability S 0 0))
    linarith

end SixBirdsQGGR.Q5
