import SixBirdsQGGR.Verdict.RowWitnesses

/-!
Test the input on the experimental preparation and the direct primitive
on an independent product probe. The latter is a test of entangling power.
A positive GIE reading concerns the full output on the first preparation.
-/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Earned
open Verdict Process Mediation Packages Verdict.ConcreteSemantics Mediation.FixedMediatorWords

def entangles (d : FrozenCarrier.DirectPrimitive) : Prop :=
  ∃ x y : Density (Fin 2),
    ¬ Classification.SeparableMatrix ((x.tensor y).encode d.operation d.unitary).matrix

def tests (r : Row) (m : Model) : Prop :=
  Classification.SeparableMatrix m.point.matter.matrix ∧
  (r.mechanism = .direct → ∃ d, m.core.direct = some d ∧ entangles d)

/-- Keep the original semantics as a separate comparator. The independent
checks on a direct primitive apply only where a direct mechanism is asserted. -/
def audited : Semantics Row Model :=
  {semantics with hypotheses := fun r m => hypotheses r m ∧ tests r m}

theorem passes (r : Row) (m : Model) :
    audited.Compatible r m ↔ m ∈ B r ∧ tests r m := by
  constructor
  · rintro ⟨a, ⟨b,t⟩, c⟩
    exact ⟨⟨a,b,c⟩, t⟩
  · rintro ⟨⟨a,b,c⟩, t⟩
    exact ⟨a,⟨b,t⟩,c⟩

theorem generated (r : Row) (m : Model) (hm : audited.Compatible r m) (hg : r.gie = .pos) :
    Classification.SeparableMatrix m.point.matter.matrix ∧
    ¬ Classification.SeparableMatrix (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  obtain ⟨hb, ht⟩ := (passes r m).mp hm
  refine ⟨ht.1, ?_⟩
  intro hsep
  have hp : thresholdCompatible r.gie (entanglementSignal m) (1/100) (1/1000) := hb.2.2.2.1
  rw [hg] at hp
  change (1/100 : ℝ) + 1/1000 < entanglementSignal m at hp
  rw [entanglementSignal, RowWitnesses.negativity_zero_of_separable _ hsep] at hp
  norm_num at hp

abbrev phase := RowWitnesses.BlockDiagShadowG.czDirect

theorem phase_entangles : entangles phase :=
  ⟨Classification.plusDensity, Classification.plusDensity,
    (PositiveBusBridge.actual_entangling_core (Density.basis 0)).2⟩

def flip : FrozenCarrier.DirectPrimitive where
  operation := SharedShadowQNative.matterPermutation.permMatrix ℂ
  unitary := by
    unfold IsEncoding
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp

private theorem flip_entry (R : CMatrix Classification.Path Classification.Path)
    (i j : Classification.Path) :
    (flip.operation * R * flip.operationᴴ) i j =
      R (SharedShadowQNative.matterFlip i) (SharedShadowQNative.matterFlip j) := by
  let P := SharedShadowQNative.matterPermutation.permMatrix ℂ
  have h (S : CMatrix Classification.Path Classification.Path) (a b : Classification.Path) :
      (P * S) a b = S (SharedShadowQNative.matterFlip a) b := by
    rw [show P = SharedShadowQNative.matterPermutation.permMatrix ℂ from rfl,
      PEquiv.toMatrix_mul_apply, Equiv.toPEquiv_apply]
    rfl
  change (P * R * Pᴴ) i j = _
  rw [← Matrix.conjTranspose_conjTranspose (P * R * Pᴴ), Matrix.conjTranspose_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h,
    Matrix.conjTranspose_apply, h, star_star]

theorem flip_fixes_plus :
    flip.operation * Classification.productInput.matrix * flip.operationᴴ =
      Classification.productInput.matrix := by
  ext i j
  rw [flip_entry, Classification.productInput_matrix]

theorem flip_entangles : entangles flip := by
  refine ⟨Classification.plusDensity, Density.basis 0, ?_⟩
  let v : Classification.Path → ℂ := fun i =>
    if i = (0,1) then 1 else if i = (1,0) then -1 else 0
  apply Classification.negative_partialTranspose_not_separable _ v
  have h : (0 : Process.Qubit) = 1 + 1 := by decide
  norm_num [h.symm, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Classification.partialTranspose, Density.encode, flip_entry,
    SharedShadowQNative.matterFlip, Density.tensor, Matrix.kroneckerMap_apply,
    Classification.plusDensity, Density.basis_matrix, Matrix.single_apply, v]

end SixBirdsQGGR.Completion.Earned
