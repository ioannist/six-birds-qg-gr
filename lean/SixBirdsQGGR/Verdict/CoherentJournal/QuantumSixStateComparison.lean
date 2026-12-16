import SixBirdsQGGR.Verdict.CoherentJournal.QuantumSixStateTerminal
import SixBirdsQGGR.Mediation.MixedComparison

/-! One lawfully re-prepared source realizes both components of the
original comparison on the actual six-state terminal. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 1500
open scoped Matrix Kronecker ComplexOrder Classical BigOperators

namespace SixBirdsQGGR.Verdict.QuantumSixStateComparison
open Mediation FixedMediatorWords ProcessEmbedding ConcreteSemantics
open MixedComparison (signPinch tensor_pinching)
open QuantumSixStatePopulation (M layout matter)
open QuantumSixStateTerminal
  (Joint terminalWord outputSign outputSignValue output_sign_actual_order
   sourceSign sourceSignValue matterSign bSignValue inputSign terminal_sign_transport)

def orderLabel (m : M) : Qubit := (layout m).1

def sourceLabel (m : M) : Qubit := if m.val % 2 = 0 then 0 else 1

def compareSource (ρ : Density M) : Density M := ρ.pinch sourceLabel

private def binarySign (c : Qubit) : ℂ := if c = 0 then 1 else -1

private theorem sign_adjoint {I : Type*} [DecidableEq I] (label : I → Qubit) :
    (Matrix.diagonal (fun i => binarySign (label i)))ᴴ =
      Matrix.diagonal (fun i => binarySign (label i)) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases h : label i = 0 <;> simp [binarySign, h]

private theorem binary_sign_pinching {I : Type*} [Fintype I] [DecidableEq I]
    (label : I → Qubit) (X : CMatrix I I) :
    signPinch (Matrix.diagonal (fun i => binarySign (label i))) X = pinching label X := by
  ext i j
  change (1 / 2 : ℂ) * (X i j +
      (Matrix.diagonal (fun k => binarySign (label k)) *
        X * Matrix.diagonal (fun k => binarySign (label k))) i j) =
    if label i = label j then X i j else 0
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  generalize label i = c
  generalize label j = d
  fin_cases c <;> fin_cases d <;> simp [binarySign] <;> ring

private theorem source_sign_diagonal :
    sourceSign = Matrix.diagonal (fun i => binarySign (sourceLabel i)) := by
  unfold sourceSign
  congr 1
  funext i
  by_cases h : i.val % 2 = 0 <;> simp [sourceSignValue, sourceLabel, binarySign, h]

private theorem output_sign_diagonal :
    outputSign = Matrix.diagonal (fun i : Joint => binarySign (orderLabel i.2)) := by
  unfold outputSign
  congr 1
  funext i
  exact output_sign_actual_order i.2

private theorem matter_sign_diagonal :
    matterSign = Matrix.diagonal (fun i : Path => binarySign i.2) := by
  unfold matterSign
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  simp only [one_mul]
  rfl

private theorem input_sign_adjoint : inputSignᴴ = inputSign := by
  unfold inputSign
  rw [Matrix.conjTranspose_kronecker, matter_sign_diagonal, source_sign_diagonal,
    sign_adjoint, sign_adjoint]

private theorem matter_sign_invariant :
    matterSign * matter.matrix * matterSign = matter.matrix := by
  let l : Density Qubit :=
    Density.mix (49/50) (by norm_num) (by norm_num)
      Classification.plusDensity Classification.mixedEnvironment
  let r : Density Qubit :=
    Density.mix (99/100) (by norm_num) (by norm_num) (Density.basis 0) (Density.basis 1)
  change ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal bSignValue) *
      (l.matrix ⊗ₖ r.matrix) * ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal bSignValue) =
    l.matrix ⊗ₖ r.matrix
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [bSignValue, r, Density.mix, Density.basis_matrix, Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, Complex.real_smul, smul_eq_mul]

private abbrev T := circuit QuantumSixStateTerminal.alphabet terminalWord

private theorem terminal_pullback (Y : CMatrix Joint Joint) :
    signPinch outputSign (T * Y * Tᴴ) = T * signPinch inputSign Y * Tᴴ := by
  have adjoint : Tᴴ * outputSign = inputSign * Tᴴ := by
    have self : outputSignᴴ = outputSign := by
      rw [output_sign_diagonal, sign_adjoint]
    simpa only [Matrix.conjTranspose_mul, self, input_sign_adjoint] using
      congrArg Matrix.conjTranspose terminal_sign_transport
  have signed : outputSign * (T * Y * Tᴴ) * outputSign = T * (inputSign * Y * inputSign) * Tᴴ := by
    calc
      _ = (outputSign * T) * Y * (Tᴴ * outputSign) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [terminal_sign_transport, adjoint]; simp only [Matrix.mul_assoc]
  simp only [signPinch, signed, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

/-- Entrywise on every complex source matrix, using the actual native terminal. -/
theorem actual_native_comparison (X : CMatrix M M) :
    T * (matter.matrix ⊗ₖ pinching sourceLabel X) * Tᴴ =
      pinching (fun i : Joint => orderLabel i.2) (T * (matter.matrix ⊗ₖ X) * Tᴴ) := by
  have hs : signPinch sourceSign X = pinching sourceLabel X := by
    rw [source_sign_diagonal, binary_sign_pinching]
  rw [← hs, ← tensor_pinching matterSign matter.matrix sourceSign X matter_sign_invariant]
  change T * signPinch inputSign (matter.matrix ⊗ₖ X) * Tᴴ = _
  rw [← terminal_pullback, output_sign_diagonal, binary_sign_pinching]

private theorem source_labels_same_bus (c d : Qubit) (s : Fin 3) :
    sourceLabel (layout.symm (c,s)) = sourceLabel (layout.symm (d,s)) ↔ c = d := by
  fin_cases c <;> fin_cases d <;> fin_cases s <;> decide

/-- Tracing the original shared bus sends the same source preparation
comparison to exactly the original control dephasing. -/
theorem actual_shared_control_comparison (ρ : Density M) :
    ((compareSource ρ).reindex layout).marginalRight.matrix =
      Process.diagonalControl (ρ.reindex layout).marginalRight.matrix := by
  ext c d
  change (∑ s : Fin 3, if sourceLabel (layout.symm (c,s)) = sourceLabel (layout.symm (d,s))
      then ρ.matrix (layout.symm (c,s)) (layout.symm (d,s)) else 0) =
    Process.diagonalControl (ρ.reindex layout).marginalRight.matrix c d
  by_cases h : c = d
  · subst d
    simp [Process.diagonalControl, Density.marginalRight, partialTraceRight, Density.reindex]
  · simp [source_labels_same_bus, Process.diagonalControl, h]

theorem actual_shared_weight_preserved (ρ : Density M) (c : Qubit) :
    ((compareSource ρ).reindex layout).marginalRight.matrix c c =
      (ρ.reindex layout).marginalRight.matrix c c := by
  rw [actual_shared_control_comparison]
  exact Matrix.diagonal_apply_eq _ _

theorem actual_process_comparison (target : Qubit → ℂ) (ρ : Density M) :
    Process.switch target ((compareSource ρ).reindex layout).marginalRight.matrix =
      Process.dephase (Process.switch target (ρ.reindex layout).marginalRight.matrix) := by
  rw [actual_shared_control_comparison, Process.dephase_switch]

/-- These are the exact raw core fields needed by the comparison. The
ambient alphabet may contain the remaining original local letters. -/
abbrev core {n : ℕ} (A : NativeAlphabet (Fin n) M) (word : List (Fin n)) : FrozenCarrier.Theory where
  mediatorSize := 6
  mediator_positive := by decide
  primitiveCount := n
  alphabet := A
  word := word
  direct := none
  order := .shared 3 layout
  background := .quantum

/-- Specialization to a chosen native enumeration of the original gates
and its unchanged exact terminal. Both components use the same preparation. -/
theorem joint_core_comparison {n : ℕ} (A : NativeAlphabet (Fin n) M) (word : List (Fin n))
    (hw : circuit A word = T)
    (p : FrozenCarrier.Preparation (core A word)) (hm : p.matter = matter) :
    FrozenCarrier.jointReadout (core A word) {p with mediator := compareSource p.mediator} =
      (pinching (fun i : Joint => orderLabel i.2) (FrozenCarrier.jointReadout (core A word) p).1,
       Process.dephase (FrozenCarrier.jointReadout (core A word) p).2) := by
  apply Prod.ext
  · change circuit A word * (p.matter.matrix ⊗ₖ (compareSource p.mediator).matrix) *
        (circuit A word)ᴴ =
      pinching (fun i : Joint => orderLabel i.2)
        (circuit A word * (p.matter.matrix ⊗ₖ p.mediator.matrix) * (circuit A word)ᴴ)
    rw [hm, hw]
    exact actual_native_comparison p.mediator.matrix
  · exact actual_process_comparison p.target p.mediator

/-- Literal range closure used by the declared Matching action. The domain
conditions select the fixed matter and allow arbitrary source densities with
the model's required shared positive order weights. The target never changes. -/
theorem matching_comparison_reached {n : ℕ} (m : Model)
    (A : NativeAlphabet (Fin n) M) (word : List (Fin n))
    (hc : m.core = core A word) (hw : circuit A word = T)
    (hm : m.domain.matter = some matter)
    (hs : m.domain.mediator = none) (j : State m) :
    ∃ k : State m, represented m k = dephaseObject m (represented m j) := by
  cases m with
  | mk C point D reference temporal temporalWord force spectral access sectorCount sector generator
      gravityCode duration contextCount contexts menu capacity =>
    change C = core A word at hc
    subst C
    let model : Model := ⟨core A word, point, D, reference, temporal, temporalWord, force, spectral,
      access, sectorCount, sector, generator, gravityCode, duration, contextCount, contexts,
      menu, capacity⟩
    obtain ⟨x, p, hp⟩ := j
    have matter_fixed : p.val.matter = matter := by
      have hsel : selected D.matter p.val.matter := p.property.1
      rw [show D.matter = some matter from hm] at hsel
      exact hsel
    let q : FrozenCarrier.Preparation (core A word) :=
      {p.val with mediator := compareSource p.val.mediator}
    have hq : allowed model q := by
      refine ⟨p.property.1, p.property.2.1, ?_, trivial, ?_⟩
      · change selected D.mediator q.mediator
        rw [show D.mediator = none from hs]
        trivial
      · intro h c
        have hpos := p.property.2.2.2.2 h c
        change 0 < (((compareSource p.val.mediator).reindex layout).marginalRight.matrix c c).re
        rw [actual_shared_weight_preserved]
        exact hpos
    refine ⟨actualState model ⟨q, hq⟩, ?_⟩
    change FrozenCarrier.jointReadout (core A word) q = dephaseObject model x
    rw [← hp]
    exact joint_core_comparison A word hw p.val matter_fixed

/-- The action and both parent returns that feed the original Matching
comparison fields. This instantiates neither the complete package nor its signals. -/
theorem matching_comparison_action {n : ℕ} (m : Model)
    (A : NativeAlphabet (Fin n) M) (word : List (Fin n))
    (hc : m.core = core A word) (hw : circuit A word = T)
    (hm : m.domain.matter = some matter)
    (hs : m.domain.mediator = none) :
    ∃ action : Unit → State m → State m, ∀ j : State m,
      represented m (action () j) = dephaseObject m (represented m j) ∧
      quantum m (action () j) = quantum m j ∧ geometry m (action () j) = geometry m j := by
  have reached := matching_comparison_reached m A word hc hw hm hs
  refine ⟨fun _ j => Classical.choose (reached j), fun j => ?_⟩
  have h := Classical.choose_spec (reached j)
  refine ⟨h, ?_, ?_⟩
  · change quantumObject m (represented m (Classical.choose (reached j))) = quantum m j
    rw [h]
    exact (comparison_parent_return m j).1
  · change geometryObject m (represented m (Classical.choose (reached j))) = geometry m j
    rw [h]
    exact (comparison_parent_return m j).2

#print axioms actual_native_comparison
#print axioms actual_shared_control_comparison
#print axioms actual_shared_weight_preserved
#print axioms actual_process_comparison
#print axioms joint_core_comparison
#print axioms matching_comparison_reached
#print axioms matching_comparison_action

end SixBirdsQGGR.Verdict.QuantumSixStateComparison
end
