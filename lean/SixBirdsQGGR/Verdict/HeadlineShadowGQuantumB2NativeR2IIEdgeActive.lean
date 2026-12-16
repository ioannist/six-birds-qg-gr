import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IISector
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IICloseAll
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossMonomial

/-! The first chronological prefix that activates a strict phase edge. -/

noncomputable section

set_option autoImplicit false

open scoped Classical Kronecker Matrix

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIEdgeActive

open FrozenCarrier Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeR2NoCrossMonomial

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Every nonzero strict phase edge has a first activating prefix. The prefixes
immediately before and at activation belong to the context group, and all
population effects of the preceding prefix are diagonal. -/
theorem ctx_r2_ii_min_edge_prefix (ctx : QuantumContext B)
    (hStrict : ¬ IsDiagonalB1 ctx)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKernel : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (a b : Qubit × B) (hEdge : H a b ≠ 0)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hLetters : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    let P := fun k => localCircuit (word.take k)
    ∃ k : ℕ, 0 < k ∧ k ≤ word.length ∧
      (∀ i < k, ∀ m, compressedEffect ctx.ω.matrix (P i) m a b = 0) ∧
      P (k - 1) ∈ ctx.G ∧ P k ∈ ctx.G ∧
      (∀ m i j, i ≠ j → compressedEffect ctx.ω.matrix (P (k - 1)) m i j = 0) ∧
      (∃ m, compressedEffect ctx.ω.matrix (P k) m a b ≠ 0) ∧
      ∃ l ∈ word, word[k - 1]? = some l ∧ P k = l.toMatrix * P (k - 1) := by
  dsimp only
  let P (k : ℕ) := localCircuit (word.take k)
  let active (k : ℕ) : Prop := ∃ m, compressedEffect ctx.ω.matrix (P k) m a b ≠ 0
  have hHne : H ≠ 0 := fun h => hEdge (by simp [h])
  have hab : a ≠ b := by
    rintro rfl
    exact hEdge (hDiag a)
  have hLast : active word.length := by
    change ∃ m, compressedEffect ctx.ω.matrix (localCircuit (word.take word.length)) m a b ≠ 0
    rw [List.take_length, ← hT]
    by_contra! hZero
    exact hStrict (ctx_strict_isDiagonalB1_of_edge_coeff_zero ctx H hH hDiag hKernel
      a b hEdge hZero)
  have hEmpty : ¬ active 0 := by
    rintro ⟨m, hm⟩
    apply hm
    simp only [P, List.take_zero, localCircuit, compressedEffect_one _ ctx.ω.trace_one]
    exact Matrix.single_apply_of_ne m m 1 a b (fun h => hab (h.1.symm.trans h.2))
  have hExists : ∃ k, active k := ⟨word.length, hLast⟩
  let k := Nat.find hExists
  have hActive : active k := Nat.find_spec hExists
  have hPositive : 0 < k := Nat.pos_of_ne_zero fun h => hEmpty (h ▸ hActive)
  have hLength : k ≤ word.length := Nat.find_min' hExists hLast
  have hEarlier (i : ℕ) (hi : i < k) (m : Qubit × B) :
      compressedEffect ctx.ω.matrix (P i) m a b = 0 := by
    by_contra hn
    exact Nat.find_min hExists hi ⟨m, hn⟩
  have hCircuitMem (letters : List (LocalLetter B))
      (hLetters : ∀ l ∈ letters, l.toMatrix ∈ ctx.G) : localCircuit letters ∈ ctx.G := by
    induction letters with
    | nil => exact ctx.hG_one
    | cons l rest ih =>
      exact ctx.hG_mul _ (ih fun x hx => hLetters x (List.mem_cons_of_mem l hx)) _
        (hLetters l List.mem_cons_self)
  have hMem (i : ℕ) : P i ∈ ctx.G :=
    hCircuitMem (word.take i) (fun l hl => hLetters l (List.mem_of_mem_take hl))
  have hPrevious : k - 1 < k := by omega
  refine ⟨k, hPositive, hLength, hEarlier, hMem _, hMem _, ?_, hActive, ?_⟩
  · intro m i j hij
    obtain ⟨d, c, hE⟩ :=
      ctx_strict_effects_collinear_H ctx H hH hDiag hHne hKernel (P (k - 1)) (hMem _) m
    have h := hEarlier (k - 1) hPrevious m
    rw [hE, Matrix.add_apply, Matrix.diagonal_apply_ne _ hab, Matrix.smul_apply,
      smul_eq_mul, zero_add] at h
    have hc : (c : ℂ) = 0 := (mul_eq_zero.mp h).resolve_right hEdge
    rw [hE, hc, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hij]
  · have hIndex : k - 1 < word.length := hPrevious.trans_le hLength
    let l := word[k - 1]'hIndex
    have hTake : word.take k = word.take (k - 1) ++ [l] := by
      rw [List.take_concat_get' word (k - 1) hIndex]
      congr 1
      omega
    refine ⟨l, List.getElem_mem hIndex, List.getElem?_eq_getElem hIndex, ?_⟩
    change localCircuit (word.take k) = l.toMatrix * localCircuit (word.take (k - 1))
    rw [hTake, localCircuit_append]
    simp [localCircuit]

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIEdgeActive
