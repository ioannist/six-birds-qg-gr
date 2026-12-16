import SixBirdsQGGR.Mediation.NativeGPTProcessApplication

/-! An exact collision for a diagonal product preparation with free matter
and mediator probabilities. The symmetric pair cancels the bilinear term. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical

namespace SixBirdsQGGR.Mediation.DiagonalPreparationFibre
open FiniteGPTMediation

variable {A M : Type*} [Fintype A] [Fintype M] [Nonempty A] [Nonempty M]

private def total (I : Type*) [Fintype I] : (I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : I, LinearMap.proj i

private theorem total_apply (I : Type*) [Fintype I] (v : I → ℝ) :
    total I v = ∑ i, v i := by simp [total]

private def tangent : ((A → ℝ) × (M → ℝ)) →ₗ[ℝ] (A × M → ℝ) where
  toFun v i := v.1 i.1 + v.2 i.2
  map_add' x y := by
    ext i
    change (x.1 i.1 + y.1 i.1) + (x.2 i.2 + y.2 i.2) =
      (x.1 i.1 + x.2 i.2) + (y.1 i.1 + y.2 i.2)
    ring
  map_smul' r x := by
    ext i
    change r * x.1 i.1 + r * x.2 i.2 = r * (x.1 i.1 + x.2 i.2)
    ring

omit [Nonempty A] [Nonempty M] in
private theorem kernel_direction (hA : 3 < Fintype.card A)
    (P : (A × M → ℝ) →ₗ[ℝ] (M → ℝ)) (s : (M → ℝ) →ₗ[ℝ] ℝ) :
    ∃ v : (A → ℝ) × (M → ℝ), v ≠ 0 ∧
      (∑ i, v.1 i) = 0 ∧ (∑ j, v.2 j) = 0 ∧ P (tangent v) = 0 ∧ s v.2 = 0 := by
  let fst : ((A → ℝ) × (M → ℝ)) →ₗ[ℝ] (A → ℝ) := LinearMap.fst ℝ _ _
  let snd : ((A → ℝ) × (M → ℝ)) →ₗ[ℝ] (M → ℝ) := LinearMap.snd ℝ _ _
  let F := (P.comp tangent).prod ((s.comp snd).prod ((total A).comp fst |>.prod ((total M).comp snd)))
  have hn : ¬ Function.Injective F := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at h
    omega
  obtain ⟨x,y,he,hne⟩ := Function.not_injective_iff.mp hn
  have hk : F (x-y) = 0 := by rw [map_sub, he, sub_self]
  change (P (tangent (x-y)), s (x-y).2, total A (x-y).1, total M (x-y).2) = (0,0,0,0) at hk
  have hp := congrArg Prod.fst hk
  have hs := congrArg (fun t => t.2.1) hk
  have ha := congrArg (fun t => t.2.2.1) hk
  have hm := congrArg (fun t => t.2.2.2) hk
  exact ⟨x-y, sub_ne_zero.mpr hne, by simpa only [total_apply] using ha,
    by simpa only [total_apply] using hm, hp, hs⟩

private def chart {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) (t : ℝ)
    (zero : (∑ i, v i) = 0) (small : ∀ i, |t * v i| < 1) : ClassicalState I where
  weight i := (1 + t * v i) / Fintype.card I
  nonnegative i := by
    have h := (abs_lt.mp (small i)).1
    apply div_nonneg (by linarith) (Nat.cast_nonneg _)
  normalized := by
    change (∑ i : I, (1 + t * v i) / (Fintype.card I : ℝ)) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum, zero, mul_zero, add_zero]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem chart_positive {I : Type*} [Fintype I] [Nonempty I] (v : I → ℝ) (t : ℝ)
    (zero : (∑ i, v i) = 0) (small : ∀ i, |t * v i| < 1) (i : I) :
    0 < (chart v t zero small).weight i := by
  change 0 < (1 + t * v i) / Fintype.card I
  have h := (abs_lt.mp (small i)).1
  exact div_pos (by linarith) (Nat.cast_pos.mpr Fintype.card_pos)

private theorem equal_signs_zero {I : Type*} [Fintype I] [Nonempty I] (t : ℝ)
    (ht : t ≠ 0) (value : ℝ)
    (he : (1+t*value)/(Fintype.card I : ℝ) = (1+(-t)*value)/Fintype.card I) : value = 0 := by
  have hnum := (div_left_inj' (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card I : ℝ) ≠ 0)).mp he
  exact (mul_eq_zero.mp (show t*value = 0 by linarith)).resolve_left ht

/-- A two-factor probability preparation can have equal terminal populations
and equal first order weight, with at least one source population changed. -/
theorem exists_same_readout (hA : 3 < Fintype.card A)
    (P : (A × M → ℝ) →ₗ[ℝ] (M → ℝ)) (s : (M → ℝ) →ₗ[ℝ] ℝ) :
    ∃ (a b : ClassicalState A) (g h : ClassicalState M),
      (∀ i, 0 < g.weight i) ∧ (∀ i, 0 < h.weight i) ∧
      (a.weight ≠ b.weight ∨ g.weight ≠ h.weight) ∧
      P (fun i => a.weight i.1 * g.weight i.2) =
        P (fun i => b.weight i.1 * h.weight i.2) ∧
      s g.weight = s h.weight := by
  obtain ⟨v, hv, ha, hm, hP, hs⟩ := kernel_direction hA P s
  let C := 1 + (∑ i, |v.1 i|) + (∑ j, |v.2 j|)
  have asum : 0 ≤ ∑ i, |v.1 i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have msum : 0 ≤ ∑ j, |v.2 j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have Cpos : 0 < C := by dsimp [C]; linarith
  let t := 1 / C
  have ht : 0 < t := one_div_pos.mpr Cpos
  have small (r : ℝ) (bound : |r| < C) : |t*r| < 1 := by
    rw [abs_mul, abs_of_pos ht]
    change (1/C)*|r| < 1
    rw [one_div, inv_mul_eq_div]
    exact (div_lt_one Cpos).mpr bound
  have aSmall (i : A) : |t * v.1 i| < 1 := by
    apply small
    have hi : |v.1 i| ≤ ∑ j, |v.1 j| :=
      Finset.single_le_sum (f := fun j : A => |v.1 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [C]
    linarith
  have mSmall (i : M) : |t * v.2 i| < 1 := by
    apply small
    have hi : |v.2 i| ≤ ∑ j, |v.2 j| :=
      Finset.single_le_sum (f := fun j : M => |v.2 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [C]
    linarith
  have aSmall' (i : A) : |(-t) * v.1 i| < 1 := by simpa only [neg_mul, abs_neg] using aSmall i
  have mSmall' (i : M) : |(-t) * v.2 i| < 1 := by simpa only [neg_mul, abs_neg] using mSmall i
  let a := chart v.1 t ha aSmall
  let b := chart v.1 (-t) ha aSmall'
  let g := chart v.2 t hm mSmall
  let h := chart v.2 (-t) hm mSmall'
  refine ⟨a,b,g,h, chart_positive _ _ _ _, chart_positive _ _ _ _, ?_, ?_, ?_⟩
  · by_contra hn
    push_neg at hn
    apply hv
    apply Prod.ext
    · funext i
      change v.1 i = 0
      exact equal_signs_zero (I := A) t ht.ne' (v.1 i) (congrFun hn.1 i)
    · funext i
      change v.2 i = 0
      exact equal_signs_zero (I := M) t ht.ne' (v.2 i) (congrFun hn.2 i)
  · have diff : (fun i : A × M => a.weight i.1 * g.weight i.2) -
        (fun i : A × M => b.weight i.1 * h.weight i.2) =
          ((2*t)/(Fintype.card A)/(Fintype.card M) : ℝ) • tangent v := by
      ext i
      change (1+t*v.1 i.1)/Fintype.card A * ((1+t*v.2 i.2)/Fintype.card M) -
        (1+(-t)*v.1 i.1)/Fintype.card A * ((1+(-t)*v.2 i.2)/Fintype.card M) =
        (2*t)/Fintype.card A/Fintype.card M * (v.1 i.1 + v.2 i.2)
      ring
    apply sub_eq_zero.mp
    rw [← map_sub, diff, map_smul, hP, smul_zero]
  · have diff : g.weight - h.weight = ((2*t)/Fintype.card M : ℝ) • v.2 := by
      ext i
      change (1+t*v.2 i)/Fintype.card M - (1+(-t)*v.2 i)/Fintype.card M =
        (2*t)/Fintype.card M * v.2 i
      ring
    apply sub_eq_zero.mp
    rw [← map_sub, diff, map_smul, hs, smul_zero]

end SixBirdsQGGR.Mediation.DiagonalPreparationFibre
