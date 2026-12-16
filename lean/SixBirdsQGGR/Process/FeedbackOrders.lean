import SixBirdsQGGR.Process.FeedbackContext

/-! Both chronological lab orders for physical outcome-feedback contexts.
The first physical slot is B when reverse=true. External setting and outcome
labels are exchanged explicitly; the final measurement is unchanged. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Feedback
open LocalOperation UnitaryPorts

theorem born_exchange (M N G : Choi) (W : CMatrix Wire Wire) :
    bornFinal M N G (Comb.exchange W)=bornFinal N M G W := by
  let e : Wire ≃ Wire := ⟨Comb.exchangeWire,Comb.exchangeWire,fun _ => rfl,fun _ => rfl⟩
  have ht : ProductFrame.test M N G=(ProductFrame.test N M G).submatrix e e := by
    ext i j
    simp only [ProductFrame.test_apply,Matrix.submatrix_apply,e,Equiv.coe_fn_mk,
      Comb.exchangeWire,ProductFrame.atA,ProductFrame.atB,finalIndex]
    ring
  rw [ProductFrame.born_return,ProductFrame.born_return,ht]
  exact trace_relabel_pair e _ _

def swapSettings (r : ProductFrame.Settings) : ProductFrame.Settings := (r.2.1,r.1,r.2.2)

variable {A₀ A₁ B₀ B₁ F E D : Type}
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁] [Fintype F] [Fintype E] [Fintype D]
  [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁] [DecidableEq F]
  [DecidableEq E] [DecidableEq D]
  (C : Context A₀ A₁ B₀ B₁ F E D)
  (da : History Qubit Qubit → History A₀ A₁) (db : History Qubit Qubit → History B₀ B₁)

def orderedProbability (reverse : Bool) (r : ProductFrame.Settings) (a b f : Qubit) : ℂ :=
  if reverse then probability C da db (swapSettings r) b a f else probability C da db r a b f

def orderedMatrix (reverse : Bool) (a b : Qubit) : CMatrix Wire Wire :=
  if reverse then Comb.exchange (matrix (frozen C b a)) else matrix (frozen C a b)

def orderedStatistic (reverse : Bool) (H : CMatrix Wire Wire) : ℂ := ∑ r : ProductFrame.Settings,
  ((8*(ProductFrame.coefficient H r).re:ℝ):ℂ)*orderedProbability C da db reverse r 0 0 0

theorem ordered_probability_return (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (reverse : Bool)
    (r : ProductFrame.Settings) (a b f : Qubit) :
    orderedProbability C da db reverse r a b f=
      MeasurementReturn.probability r a b f (orderedMatrix C reverse a b) := by
  cases reverse
  · exact probability_return C da db ha hb r a b f
  · simp only [orderedProbability,orderedMatrix,if_true,probability_return C da db ha hb,
      MeasurementReturn.probability,born_exchange,swapSettings]

theorem ordered_positive (reverse : Bool) (a b : Qubit) :
    (orderedMatrix C reverse a b).PosSemidef := by
  cases reverse
  · exact frozen_positive C a b
  · exact Comb.exchange_positive _ (frozen_positive C b a)

theorem ordered_order (reverse : Bool) (a b : Qubit) :
    OrderedAB (orderedMatrix C reverse a b) ∨ OrderedBA (orderedMatrix C reverse a b) := by
  cases reverse
  · exact Or.inl (frozen_ordered C a b)
  · exact Or.inr (Comb.exchange_order _ (frozen_ordered C b a))

theorem ordered_trace (reverse : Bool) (a b : Qubit) :
    Matrix.trace (orderedMatrix C reverse a b)=4 := by
  cases reverse
  · exact frozen_trace C a b
  · exact (Comb.exchange_trace _).trans (frozen_trace C b a)

theorem ordered_cone (reverse : Bool) (a b : Qubit) : CausalCone (orderedMatrix C reverse a b) := by
  cases reverse
  · exact frozen_cone C a b
  · exact ⟨0,orderedMatrix C true a b,Matrix.PosSemidef.zero,Comb.ordered_zero.1,
      ordered_positive C true a b,Comb.exchange_order _ (frozen_ordered C b a),by simp⟩

theorem ordered_statistic_return (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (reverse : Bool) (H : CMatrix Wire Wire) :
    orderedStatistic C da db reverse H=MeasurementReturn.measured H (orderedMatrix C reverse 0 0) := by
  simp only [orderedStatistic,MeasurementReturn.measured,ordered_probability_return C da db ha hb]

theorem ordered_witness_nonnegative (ha : DeclaredTrusted C.aIn C.aOut da)
    (hb : DeclaredTrusted C.bIn C.bOut db) (reverse : Bool) :
    0 ≤ orderedStatistic C da db reverse WitnessModel.witness := by
  rw [ordered_statistic_return C da db ha hb]
  exact MeasurementReturn.measured_cone_bound _ (ordered_cone C reverse 0 0)

end SixBirdsQGGR.Process.Feedback
