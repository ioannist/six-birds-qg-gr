import SixBirdsQGGR.Tensors.Q5MaskPurity

/-! Integer source weights for the actual initial rational curve. Their
finite collision sum evaluates original diagonal readout purities without
enumerating a larger physical carrier or dropping its zero modes. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsQGGR.Q5

def initialProbabilityNumerator : Fin 3 → Fin 3 → ℕ :=
  ![![1296,576,529],![2304,1296,121],![8100,5625,6724]]

def bondProbabilityDenominator : Fin 3 → ℕ := ![2401,3721,20449]
def sourceDenominator : ℕ := 182693840329
def sourceWeight (u : Bridge) : ℕ := ∏ e,initialProbabilityNumerator e (u e)

theorem probability_zero_rational (e i : Fin 3) :
    Curve.probability e 0 i=(initialProbabilityNumerator e i : ℝ)/(bondProbabilityDenominator e : ℝ) := by
  fin_cases e <;> fin_cases i <;>
    norm_num [Curve.probability,Curve.amplitude_zero,Curve.initial,initialProbabilityNumerator,
      bondProbabilityDenominator,Matrix.cons_val_two]

theorem productProbability_zero_rational (u : Bridge) :
    productProbability 0 u=(sourceWeight u : ℝ)/(sourceDenominator : ℝ) := by
  unfold productProbability
  simp_rw [probability_zero_rational]
  rw [Finset.prod_div_distrib]
  have hn : (∏ e,(initialProbabilityNumerator e (u e) : ℝ))=(sourceWeight u : ℝ) := by
    simp [sourceWeight]
  rw [hn]
  norm_num [bondProbabilityDenominator,sourceDenominator,Fin.prod_univ_succ]

def sourceCollision (S : Finset (Fin 8)) (u v : Bridge) : Prop :=
  ∀ i : Fin 8,i∈S → formValue u (terminalForm i)=formValue v (terminalForm i)

instance sourceCollision_decidable (S : Finset (Fin 8)) (u v : Bridge) : Decidable (sourceCollision S u v) :=
  inferInstanceAs (Decidable (∀ i : Fin 8,i∈S → formValue u (terminalForm i)=formValue v (terminalForm i)))

theorem maskProjection_eq_sourceCollision (S : Finset (Fin 8)) (u v : Bridge) :
    maskProjection S u=maskProjection S v ↔ sourceCollision S u v := by
  constructor
  · intro he i hi
    have hh := congrFun he ⟨i,hi⟩
    simpa only [maskProjection,physicalLabel_form] using hh
  · intro he
    funext i
    change physicalCoordinates (placement u,placement u) i.val=
      physicalCoordinates (placement v,placement v) i.val
    simpa only [physicalLabel_form] using he i.val i.property

def maskPurityNumerator (S : Finset (Fin 8)) : ℕ :=
  ∑ u : Bridge,∑ v : Bridge,if sourceCollision S u v then sourceWeight u*sourceWeight v else 0

theorem maskProbabilityPurity_rational (S : Finset (Fin 8)) :
    maskProbabilityPurity S 0=(maskPurityNumerator S : ℝ)/(sourceDenominator : ℝ)^2 := by
  have hn : (maskPurityNumerator S : ℝ)=
      ∑ u : Bridge,∑ v : Bridge,if sourceCollision S u v then (sourceWeight u : ℝ)*(sourceWeight v : ℝ) else 0 := by
    simp only [maskPurityNumerator,Nat.cast_sum,apply_ite,Nat.cast_mul,Nat.cast_zero]
  rw [hn]
  simp only [maskProbabilityPurity,maskProjection_eq_sourceCollision,productProbability_zero_rational]
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : sourceCollision S u v
  · simp only [if_pos h]
    rw [div_mul_div_comm,pow_two]
  · simp [h]

theorem nonexceptional_mask_purity_rational (S : Finset (Fin 8)) (hS : S∉exceptionalMasks) :
    matrixPurity (regionalState (maskRegion S) 0).marginalRight.matrix=
      (maskPurityNumerator (diagonalReadoutMask S) : ℝ)/(sourceDenominator : ℝ)^2 := by
  rw [nonexceptional_mask_purity S hS,maskProbabilityPurity_rational]

end SixBirdsQGGR.Q5
