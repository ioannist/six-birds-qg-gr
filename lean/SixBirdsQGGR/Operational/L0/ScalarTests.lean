import SixBirdsQGGR.Operational.L0.ExportedTotals

/-! Supporting trusted joint readouts are described by their actual complete
finite outcome operators. Geometry admission remains the old operational
WordPositive condition. No geometry Density or PSD-admission field is added.
The added laws are scalar report probabilities derived from that old rule. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedScalar
open Process History.ExportedMemory
universe u v

structure Test (A B : LocalMemory.Alphabet) (i : Fin A.states) (j : Fin B.states)
    (γ : Type u) (C : Type v) [Fintype γ] [DecidableEq γ] [Fintype C] where
  target : Qubit → ℂ
  targetNormalized : Process.Normalized target
  left : LocalMemory.Program A i
  right : LocalMemory.Program B j
  source : Density ((A.memory i × B.memory j) × γ)
  effect : (l : LocalMemory.Leaves left) → (m : LocalMemory.Leaves right) → C →
    CMatrix (Out (A.memory (LocalMemory.terminal left l)) (B.memory (LocalMemory.terminal right m)) γ)
      (Out (A.memory (LocalMemory.terminal left l)) (B.memory (LocalMemory.terminal right m)) γ)
  effectPositive : ∀ l m c, (effect l m c).PosSemidef
  effectComplete : ∀ l m, ∑ c, effect l m c = 1

variable {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}
  {γ : Type u} {C : Type v} [Fintype γ] [DecidableEq γ] [Fintype C]

def probability (s : Data) (t : Test A B i j γ C)
    (l : LocalMemory.Leaves t.left) (m : LocalMemory.Leaves t.right) (c : C) : ℝ :=
  (Matrix.trace (t.effect l m c *
    LocalMemory.Exported.output s t.target t.left t.right l m t.source.matrix)).re

def Law (s : Data) (t : Test A B i j γ C) : Prop :=
  (∑ l, ∑ m, ∑ c, probability s t l m c) = 1 ∧
  ∀ l m c, 0 ≤ probability s t l m c ∧ probability s t l m c ≤ 1

theorem operational_probability_law (s : Data) (hs : Protocols.WordPositive s)
    (hn : History.Normalized s) (t : Test A B i j γ C) : Law s t :=
  LocalMemory.Exported.complete_probability_law s ((Protocols.word_positive_iff s).mp hs)
    hn t.target t.targetNormalized t.left t.right t.source t.effect t.effectPositive t.effectComplete

/-- Matrix PSD is a proved consequence of old operational tests, never an
admission assumption on the unknown geometry state. -/
theorem output_psd_from_old_tests (s : Data) (hs : Protocols.WordPositive s)
    (t : Test A B i j γ C) (l : LocalMemory.Leaves t.left) (m : LocalMemory.Leaves t.right) :
    (LocalMemory.Exported.output s t.target t.left t.right l m t.source.matrix).PosSemidef :=
  LocalMemory.Exported.output_positive s ((Protocols.word_positive_iff s).mp hs)
    t.target t.left t.right l m t.source.matrix t.source.positive

theorem zero_report_probability (s : Data) (t : Test A B i j γ C)
    (l : LocalMemory.Leaves t.left) (m : LocalMemory.Leaves t.right)
    (hz : LocalMemory.Exported.output s t.target t.left t.right l m t.source.matrix = 0) (c : C) :
    probability s t l m c = 0 := by simp [probability,hz]

def Valid (s : Data) : Prop := Protocols.WordPositive s ∧ History.Normalized s ∧
  ∀ (A B : LocalMemory.Alphabet) (i : Fin A.states) (j : Fin B.states)
    (γ : Type u) (C : Type v) [Fintype γ] [DecidableEq γ] [Fintype C]
    (t : Test A B i j γ C), Law s t

theorem scalar_valid_iff (s : Data) : Valid.{u,v} s ↔ Positive s ∧ History.Normalized s := by
  constructor
  · intro h
    exact ⟨(Protocols.word_positive_iff s).mp h.1,h.2.1⟩
  · rintro ⟨hs,hn⟩
    refine ⟨(Protocols.word_positive_iff s).mpr hs,hn,?_⟩
    intro A B i j γ C _ _ _ t
    exact operational_probability_law s ((Protocols.word_positive_iff s).mpr hs) hn t

theorem scalar_preparation_exact_range (s : Data) :
    (∃ p : CauchyPreparation, evaluateLimit p = s) ↔ Valid.{u,v} s := by
  rw [scalar_valid_iff,completed_preparation_exact_range]

end SixBirdsQGGR.Operational.History.ExportedScalar
