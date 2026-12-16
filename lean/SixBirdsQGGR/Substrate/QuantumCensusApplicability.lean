import SixBirdsQGGR.Dynamics.TrackAEventPackage

/-! P3173 Source-only consumer. The imported full41 scientific Source is already
checked (P2407/P2416); its first genuine owning object/import qualification is a
separate prerequisite. This module does not reprove its quantum fibre law.
The finite assertions used below are dyadic arithmetic, a modular left inverse,
and integer entry positivity, rather than quantum conclusions as fields.
-/

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.QuantumCensusApplicability
open SixBirdsQGGR.Substrate
open TrackAContinuation

def rawKernel (k : Fin 1304) : Retained.Kernel :=
  fun i j => InputCode.coefficient (InputCode.allCode k i) j

def selectorCode (a : Fin 2122) : Fin 1304 :=
  InputCode.caseIndices[a.val]'(by rw [InputCode.case_indices_size]; exact a.isLt)

theorem actual_kernel_return (a : Fin 2122) :
    InputCode.retainedK a = rawKernel (selectorCode a) := rfl

theorem selected_kernel_return (a : Fin 2122) (k : Fin 1304)
    (ha : selectorCode a = k) : InputCode.retainedK a = rawKernel k := by
  rw [actual_kernel_return, ha]

/-- Exact dyadic certificate arithmetic returns to the current original kernel. -/
theorem integer_scale_return (k : Fin 1304) (d : ℕ)
    (A : Matrix (Fin 32) (Fin 32) ℤ)
    (hscale : ∀ i j, (A i j : ℚ) =
      (2 : ℚ)^d * NativeKernel.coefficientQ (InputCode.allCode k i) j) :
    rawKernel k = ((2 : ℝ)^d)⁻¹ • A.map (Int.castRingHom ℝ) := by
  ext i j
  have h := congrArg (fun q : ℚ => (q : ℝ)) (hscale i j)
  have hs : (A i j : ℝ) = (2 : ℝ)^d * rawKernel k i j := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      NativeKernel.coefficientQ_return] using h
  change rawKernel k i j = ((2 : ℝ)^d)⁻¹ * (A i j : ℝ)
  rw [hs]
  field_simp [pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]

/-- No primality assumption is needed: the supplied left inverse is checked in
the nontrivial ring ZMod 65521, then returned through the exact integer scale. -/
theorem raw_determinant_of_certificate (k : Fin 1304) (d : ℕ)
    (A : Matrix (Fin 32) (Fin 32) ℤ)
    (B : Matrix (Fin 32) (Fin 32) (ZMod 65521))
    (hscale : ∀ i j, (A i j : ℚ) =
      (2 : ℚ)^d * NativeKernel.coefficientQ (InputCode.allCode k i) j)
    (hleft : B * A.map (Int.castRingHom (ZMod 65521)) = 1) :
    (rawKernel k).det ≠ 0 := by
  letI : Fact (1 < (65521 : ℕ)) := ⟨by decide⟩
  rw [integer_scale_return k d A hscale]
  exact QuantumPowerSupport.scaled_real_determinant_ne_zero_of_modular_left_inverse
    A 65521 B hleft _ (inv_ne_zero (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)))

theorem raw_entry_positive_of_certificate (k : Fin 1304) (d : ℕ)
    (A : Matrix (Fin 32) (Fin 32) ℤ)
    (hscale : ∀ i j, (A i j : ℚ) =
      (2 : ℚ)^d * NativeKernel.coefficientQ (InputCode.allCode k i) j)
    (i j : Fin 32) (hpositive : 0 < A i j) : 0 < rawKernel k i j := by
  rw [integer_scale_return k d A hscale]
  change 0 < ((2 : ℝ)^d)⁻¹ * (A i j : ℝ)
  exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) _))
    (by exact_mod_cast hpositive)

/-- Selector repetition changes the original frame, not the raw-code input
certificate. Every frame is handled by the checked universal quantum theorem. -/
theorem selected_positive_power_properties
    (a : Fin 2122) (k : Fin 1304) (ha : selectorCode a = k)
    (hdet : (rawKernel k).det ≠ 0)
    (hdiag : ∀ i, 0 < rawKernel k i i)
    (hoff : ∃ i j, i ≠ j ∧ 0 < rawKernel k i j) (m : ℕ) :
    (InputCode.retainedK a ^ (m+1)).det ≠ 0 ∧
      (∀ i, 0 < (InputCode.retainedK a ^ (m+1)) i i) ∧
      (∃ i j, i ≠ j ∧ 0 < (InputCode.retainedK a ^ (m+1)) i j) := by
  have heq := selected_kernel_return a k ha
  have hd : (InputCode.retainedK a).det ≠ 0 := by rw [heq]; exact hdet
  have hp : ∀ i, 0 < InputCode.retainedK a i i := by rw [heq]; exact hdiag
  obtain ⟨i, j, hij, hpos⟩ := hoff
  have he : 0 < InputCode.retainedK a i j := by rw [heq]; exact hpos
  exact ⟨QuantumPowerSupport.determinant_power_ne_zero _ hd (m+1),
    QuantumPowerSupport.diagonal_power_positive _ (InputCode.retained_nonnegative a) hp (m+1),
    ⟨i, j, hij, QuantumPowerSupport.positive_entry_persists _
      (InputCode.retained_nonnegative a) hp he m⟩⟩

theorem selected_all_positive_qQ_no_factor
    (a : Fin 2122) (k : Fin 1304) (ha : selectorCode a = k)
    (hdet : (rawKernel k).det ≠ 0)
    (hdiag : ∀ i, 0 < rawKernel k i i)
    (hoff : ∃ i j, i ≠ j ∧ 0 < rawKernel k i j) (m : ℕ) :
    ¬ ∃ g : Set.range (InputFamily.qQ a) → BornCalculus.M2,
      ∀ p : BornCalculus.Simplex32,
        InputFamily.qQ a (retainedDynamics a (m+1) p) =
          g ⟨InputFamily.qQ a p, ⟨p, rfl⟩⟩ := by
  obtain ⟨hd, hp, he⟩ := selected_positive_power_properties a k ha hdet hdiag hoff m
  exact NativeQuantum.retained_qQ_no_factor_of_power_properties a (m+1) hd hp he

theorem selected_all_positive_qQ_split
    (a : Fin 2122) (k : Fin 1304) (ha : selectorCode a = k)
    (hdet : (rawKernel k).det ≠ 0)
    (hdiag : ∀ i, 0 < rawKernel k i i)
    (hoff : ∃ i j, i ≠ j ∧ 0 < rawKernel k i j) (m : ℕ) :
    ∃ p q : BornCalculus.Simplex32, InputFamily.qQ a p = InputFamily.qQ a q ∧
      InputFamily.qQ a (retainedDynamics a (m+1) p) ≠
        InputFamily.qQ a (retainedDynamics a (m+1) q) := by
  obtain ⟨hd, hp, he⟩ := selected_positive_power_properties a k ha hdet hdiag hoff m
  exact NativeQuantum.retained_qQ_split_of_power_properties a (m+1) hd hp he

/-- The zero-power control uses the existing actual raw-power normalization law. -/
theorem zero_power_factors (a : Fin 2122) :
    ∃ g : Set.range (InputFamily.qQ a) → BornCalculus.M2,
      ∀ p : BornCalculus.Simplex32,
        InputFamily.qQ a (retainedDynamics a 0 p) =
          g ⟨InputFamily.qQ a p, ⟨p, rfl⟩⟩ := by
  refine ⟨fun y => y.val, ?_⟩
  intro p
  change InputFamily.qQ a (retainedDynamics a 0 p) = InputFamily.qQ a p
  rw [retainedDynamics_zero]

end SixBirdsQGGR.Substrate.QuantumCensusApplicability

#print axioms SixBirdsQGGR.Substrate.QuantumCensusApplicability.actual_kernel_return
#print axioms SixBirdsQGGR.Substrate.QuantumCensusApplicability.selected_kernel_return
#print axioms SixBirdsQGGR.Substrate.QuantumCensusApplicability.integer_scale_return
#print axioms SixBirdsQGGR.Substrate.QuantumCensusApplicability.raw_determinant_of_certificate
#print axioms SixBirdsQGGR.Substrate.QuantumCensusApplicability.raw_entry_positive_of_certificate
#print axioms SixBirdsQGGR.Substrate.QuantumCensusApplicability.selected_positive_power_properties
#print axioms SixBirdsQGGR.Substrate.QuantumCensusApplicability.selected_all_positive_qQ_no_factor
#print axioms SixBirdsQGGR.Substrate.QuantumCensusApplicability.selected_all_positive_qQ_split
#print axioms SixBirdsQGGR.Substrate.QuantumCensusApplicability.zero_power_factors
