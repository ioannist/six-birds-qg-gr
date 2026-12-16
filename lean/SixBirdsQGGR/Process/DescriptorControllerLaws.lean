import SixBirdsQGGR.Process.DescriptorController

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
open LocalOperation
variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem first_at_most_one (p : Source) (I : Instrument A) (a : A) :
    first p (I.operation a)≤1 := by
  have h := Finset.single_le_sum (s:=Finset.univ)
    (fun j _ => first_nonnegative p (I.operation j)) (Finset.mem_univ a)
  rw [first_normalized] at h
  exact h

theorem second_at_most_one (p : Source) (M : Descriptor) (J : Instrument B) (b : B) :
    second p M J b≤1 := by
  have h := Finset.single_le_sum (s:=Finset.univ)
    (fun j _ => second_nonnegative p M J j) (Finset.mem_univ b)
  rw [second_normalized] at h
  exact h

theorem runAB_trace (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    (Matrix.trace (runAB p I J a b)).re=first p (I.operation a)*second p (I.operation a) J b := by
  rw [runAB_formula,Matrix.trace_smul,(finish p true (I.operation a) (J.operation b)).finalState.trace_one]
  simp [Complex.real_smul]

theorem runBA_trace (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    (Matrix.trace (runBA p I J a b)).re=first p (J.operation b)*second p (J.operation b) I a := by
  rw [runBA_formula,Matrix.trace_smul,(finish p false (I.operation a) (J.operation b)).finalState.trace_one]
  simp [Complex.real_smul]

theorem runAB_normalized (p : Source) (I : Instrument A) (J : Instrument B) :
    (∑ a,∑ b,(Matrix.trace (runAB p I J a b)).re)=1 := by
  simp only [runAB_trace,← Finset.mul_sum,second_normalized,mul_one,first_normalized]

theorem runBA_normalized (p : Source) (I : Instrument A) (J : Instrument B) :
    (∑ a,∑ b,(Matrix.trace (runBA p I J a b)).re)=1 := by
  rw [Finset.sum_comm]
  simp only [runBA_trace,← Finset.mul_sum,second_normalized,mul_one,first_normalized]

/-- The actual order-report marginal equals the source coin for every pair of
instrument inputs. This derives setting independence from the complete run. -/
def orderedOutput (p : Source) (ab : Bool) (I : Instrument A) (J : Instrument B)
    (a : A) (b : B) : CMatrix Final Final :=
  orderWeight p ab • (if ab then runAB p I J a b else runBA p I J a b)

theorem actual_order_marginal (p : Source) (ab : Bool) (I : Instrument A) (J : Instrument B) :
    (∑ a,∑ b,(Matrix.trace (orderedOutput p ab I J a b)).re)=orderWeight p ab := by
  cases ab <;>
    simp only [orderedOutput,Bool.false_eq_true,if_false,if_true,Matrix.trace_smul,
      Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · simp only [← Finset.mul_sum,runBA_normalized,mul_one]
  · simp only [← Finset.mul_sum,runAB_normalized,mul_one]

theorem erase_order_return (p : Source) (I : Instrument A) (J : Instrument B) (a : A) (b : B) :
    (∑ ab:Bool,orderedOutput p ab I J a b)=execute p I J a b := by
  simp [orderedOutput,execute,add_comm]

theorem final_mass_bounds (s : Memory) (G : A → History Final Final)
    (hc : (forget G).complete) (a : A) : 0≤finalMass s (G a) ∧ finalMass s (G a)≤1 := by
  refine ⟨finalMass_nonnegative _ _,?_⟩
  have h := Finset.single_le_sum (s:=Finset.univ)
    (fun j _ => finalMass_nonnegative s (G j)) (Finset.mem_univ a)
  rw [final_complete_sum s G hc] at h
  exact h

end SixBirdsQGGR.Process.CausalCompletion.DescriptorDevice
