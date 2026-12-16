import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMultiFrame

/-! Frame-free exclusions using the comparison sign on the bus phase graph. -/

noncomputable section

set_option autoImplicit false

open scoped Matrix Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossComposite

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeR12ActiveClose

/-- A bus edge records a nonzero phase entry in either physical order. -/
def busPhaseEdge {B : Type} (H : CMatrix (Qubit × B) (Qubit × B)) (b c : B) : Prop :=
  ∃ a : Qubit, H (a, b) (a, c) ≠ 0

/-- Exact strict comparison separates two bus labels even after taking
paths that can use phase edges from either physical order. -/
theorem ctx_strict_no_cross_bus_phase_disconnected
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hd : ∀ i, H i i = 0)
    (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ b c, ¬ Relation.ReflTransGen (busPhaseEdge H) b c := by
  obtain ⟨f, _, hOpp, hMixed, hEdge⟩ :=
    ctx_strict_reached_comparison_mixed_order_signs kappa m hB hG hBg e hOrder ctx hω hT
      H hd hn hk
  have hEdgeSign (b c : Fin rest) (h : busPhaseEdge H b c) : f (0, b) = f (0, c) := by
    obtain ⟨a, ha⟩ := h
    fin_cases a
    · exact hEdge _ _ ha
    · change H (1, b) (1, c) ≠ 0 at ha
      rw [hOpp b, hOpp c, hEdge _ _ ha]
  have hPathSign (b c : Fin rest) (hPath : Relation.ReflTransGen (busPhaseEdge H) b c) :
      f (0, b) = f (0, c) := by
    induction hPath with
    | refl => rfl
    | tail _ hEdgeNext ih => exact ih.trans (hEdgeSign _ _ hEdgeNext)
  obtain ⟨b, c, hbc⟩ := hMixed 0
  exact ⟨b, c, fun hPath => hbc (hPathSign b c hPath)⟩

/-- A connected union of the two same-order phase supports excludes
strictness on any finite nonempty bus, for arbitrary literal words. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_connected_bus_phase
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hd : ∀ i, H i i = 0)
    (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hConnected : ∀ b c, Relation.ReflTransGen (busPhaseEdge H) b c) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨b, c, hbc⟩ :=
    ctx_strict_no_cross_bus_phase_disconnected kappa m hB hG hBg e hOrder ctx hω hT H hd hn hk
  exact (hbc (hConnected b c)).elim

/-- Strict no-cross order phases are excluded on buses of size at most
two, with the exact comparison and no restriction on the circuit word. -/
theorem quantum_strict_b2_r2_iggi_nocross_not_gie_of_bus_le_two
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    {rest : ℕ} [Nonempty (Fin rest)] (hSmall : rest ≤ 2)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest) (hOrder : m.core.order = .shared rest e)
    (ctx : QuantumContext (Fin rest)) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)) (hd : ∀ i, H i i = 0)
    (hn : H ≠ 0)
    (hk : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, i.1 ≠ j.1 → H i j = 0) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  exfalso
  by_cases hTwo : rest = 2
  · subst rest
    have hOnlyCross := quantum_model_strict_two_bus_only_cross_order_edges kappa m hB hG hBg
      e hOrder ctx hω hT H hd hn hk
    apply hn
    ext i j
    change H i j = 0
    by_contra hij
    exact hij (hCross i j (hOnlyCross i j hij))
  · apply hn
    ext i j
    change H i j = 0
    by_cases hOrderEq : i.1 = j.1
    · have hBusEq : i.2 = j.2 := Fin.ext (by
        have hi := i.2.isLt
        have hj := j.2.isLt
        omega)
      have hEq : i = j := Prod.ext hOrderEq hBusEq
      rw [hEq, hd]
    · exact hCross i j hOrderEq

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossComposite
