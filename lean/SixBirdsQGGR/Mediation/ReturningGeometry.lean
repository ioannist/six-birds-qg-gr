import Mathlib.Data.Complex.Basic

/-! The rank-one obstruction for the population orbits of a returning
mediator unitary. Work on the common nonzero support of the two rows. -/

namespace SixBirdsQGGR.Mediation.ReturningGeometry

private theorem ratios_equal {ι : Type*} (r : ι → ℂ) (scale : ℂ) (hscale : scale ≠ 0)
    (hthird : ∀ i j : ι, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k)
    (h : ∀ i j : ι, i ≠ j → r i * star (r j) = scale) (i j : ι) : r i = r j := by
  by_cases hij : i = j
  · rw [hij]
  · obtain ⟨k, hik, hjk⟩ := hthird i j hij
    have hne : star (r k) ≠ 0 := by
      intro hz
      exact hscale (by simpa [hz] using (h i k hik).symm)
    exact mul_right_cancel₀ hne ((h i k hik).trans (h j k hjk).symm)

/-- On at least three nonzero support indices, allowing only one shared
off-diagonal direction makes two rank-one rows proportional. -/
theorem proportional_of_shared_offdiag {ι : Type*} (anchor : ι) (x y : ι → ℂ)
    (hx : ∀ i, x i ≠ 0) (scale : ℂ) (hscale : scale ≠ 0)
    (hthird : ∀ i j : ι, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k)
    (h : ∀ i j : ι, i ≠ j → y i * star (y j) = scale * (x i * star (x j))) :
    ∀ i, y i = (y anchor / x anchor) * x i := by
  let r : ι → ℂ := fun i => y i / x i
  have hr (i j : ι) (hij : i ≠ j) : r i * star (r j) = scale := by
    have hden : x i * star (x j) ≠ 0 := mul_ne_zero (hx i) (star_ne_zero.mpr (hx j))
    simp only [r, star_div₀, div_mul_div_comm]
    exact (div_eq_iff hden).mpr (h i j hij)
  intro i
  calc
    y i = r i * x i := (div_mul_cancel₀ _ (hx i)).symm
    _ = (y anchor / x anchor) * x i := by rw [ratios_equal r scale hscale hthird hr i anchor]

end SixBirdsQGGR.Mediation.ReturningGeometry
