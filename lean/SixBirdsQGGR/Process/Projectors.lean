import SixBirdsQGGR.Process.Replacement

/-! The seven full-space Araújo projector constraints for a final party with
trivial output. Definitions are the actual products of normalized replacements,
not a reduced-validity premise or a supplied certificate. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

def removeAO (W : CMatrix Wire Wire) := W - wireAO W
def removeBO (W : CMatrix Wire Wire) := W - wireBO W
def removeFO (W : CMatrix Wire Wire) := W - wireFO W

def projectorA (W : CMatrix Wire Wire) := W - removeAO (wireB (wireF W))
def projectorB (W : CMatrix Wire Wire) := W - removeBO (wireA (wireF W))
def projectorF (W : CMatrix Wire Wire) := W - removeFO (wireA (wireB W))
def projectorAB (W : CMatrix Wire Wire) := W - removeAO (removeBO (wireF W))
def projectorAF (W : CMatrix Wire Wire) := W - removeAO (removeFO (wireB W))
def projectorBF (W : CMatrix Wire Wire) := W - removeBO (removeFO (wireA W))
def projectorABF (W : CMatrix Wire Wire) := W - removeAO (removeBO (removeFO W))

def FullConstraints (W : CMatrix Wire Wire) : Prop :=
  projectorA W = W ∧ projectorB W = W ∧ projectorF W = W ∧
  projectorAB W = W ∧ projectorAF W = W ∧ projectorBF W = W ∧ projectorABF W = W

theorem wireAO_zero : wireAO 0 = 0 := by ext i j; simp [wireAO]
theorem wireBO_zero : wireBO 0 = 0 := by ext i j; simp [wireBO]
theorem removeAO_zero : removeAO 0 = 0 := by simp [removeAO,wireAO_zero]
theorem removeBO_zero : removeBO 0 = 0 := by simp [removeBO,wireBO_zero]
theorem removeFO_zero (W : CMatrix Wire Wire) : removeFO W = 0 := by simp [removeFO,wireFO]

theorem removeAO_inflate (M : CMatrix Lab Lab) :
    removeAO (inflateFinal M) = inflateFinal (M-replaceAO M) := by
  rw [removeAO, wireAO_inflate, inflate_sub]

theorem removeBO_inflate (M : CMatrix Lab Lab) :
    removeBO (inflateFinal M) = inflateFinal (M-replaceBO M) := by
  rw [removeBO, wireBO_inflate, inflate_sub]

theorem projectorA_iff (W : CMatrix Wire Wire) :
    projectorA W = W ↔ replaceAO (replaceB (discardFinal W)) = replaceB (discardFinal W) := by
  simp only [projectorA, wireF_formula, wireB_inflate, removeAO_inflate, sub_eq_self]
  rw [← inflate_zero, inflate_injective.eq_iff, sub_eq_zero, eq_comm]

theorem projectorB_iff (W : CMatrix Wire Wire) :
    projectorB W = W ↔ replaceBO (replaceA (discardFinal W)) = replaceA (discardFinal W) := by
  simp only [projectorB, wireF_formula, wireA_inflate, removeBO_inflate, sub_eq_self]
  rw [← inflate_zero, inflate_injective.eq_iff, sub_eq_zero, eq_comm]

theorem projectorAB_iff (W : CMatrix Wire Wire) :
    projectorAB W = W ↔ discardFinal W =
      replaceAO (discardFinal W) + replaceBO (discardFinal W) -
      replaceAO (replaceBO (discardFinal W)) := by
  simp only [projectorAB, wireF_formula, removeBO_inflate, removeAO_inflate,
    sub_eq_self, ← inflate_zero, inflate_injective.eq_iff]
  have hs (M N : CMatrix Lab Lab) : replaceAO (M-N) = replaceAO M - replaceAO N := by
    have he := replaceAO_linear (1:ℂ) (-1) M N
    simpa using he
  rw [hs]
  have he : discardFinal W - replaceBO (discardFinal W) -
      (replaceAO (discardFinal W) - replaceAO (replaceBO (discardFinal W))) =
      discardFinal W - (replaceAO (discardFinal W) + replaceBO (discardFinal W) -
        replaceAO (replaceBO (discardFinal W))) := by abel
  rw [he, sub_eq_zero]

theorem final_output_projectors (W : CMatrix Wire Wire) :
    projectorF W = W ∧ projectorAF W = W ∧ projectorBF W = W ∧ projectorABF W = W := by
  simp [projectorF,projectorAF,projectorBF,projectorABF,removeFO_zero,
    removeAO_zero,removeBO_zero]

/-- Exact full-space/reduced equivalence over all complex matrices. -/
theorem fullConstraints_iff (W : CMatrix Wire Wire) :
    FullConstraints W ↔ LabConstraints (discardFinal W) := by
  rcases final_output_projectors W with ⟨hf,haf,hbf,habf⟩
  simp only [FullConstraints, hf,haf,hbf,habf, and_true, true_and,
    projectorA_iff,projectorB_iff,projectorAB_iff,LabConstraints]

theorem switch_full_constraints (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    FullConstraints (switch ψ ρ) :=
  (fullConstraints_iff _).mpr (switch_lab_constraints ψ ρ)

/-- Positivity, ordinary trace4 and all seven actual projector equations. -/
def ProjectorValid (W : CMatrix Wire Wire) : Prop :=
  W.PosSemidef ∧ Matrix.trace W = 4 ∧ FullConstraints W

theorem switch_projector_valid (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ProjectorValid (switch ψ ρ.matrix) :=
  ⟨switch_positive ψ ρ, switch_trace ψ hψ ρ, switch_full_constraints ψ ρ.matrix⟩

/-- Actual full-space ordered constraints, final output being trivial. -/
def OrderedAB (W : CMatrix Wire Wire) : Prop :=
  wireFO W = W ∧ wireBO (wireF W) = wireF W ∧
    wireAO (wireB (wireF W)) = wireB (wireF W)

def OrderedBA (W : CMatrix Wire Wire) : Prop :=
  wireFO W = W ∧ wireAO (wireF W) = wireF W ∧
    wireBO (wireA (wireF W)) = wireA (wireF W)

theorem orderedAB_iff (W : CMatrix Wire Wire) : OrderedAB W ↔ ReducedOrderedAB W := by
  simp only [OrderedAB,ReducedOrderedAB,wireFO, true_and,wireF_formula,
    wireBO_inflate,wireB_inflate,wireAO_inflate,inflate_injective.eq_iff]

theorem orderedBA_iff (W : CMatrix Wire Wire) : OrderedBA W ↔ ReducedOrderedBA W := by
  simp only [OrderedBA,ReducedOrderedBA,wireFO, true_and,wireF_formula,
    wireAO_inflate,wireA_inflate,wireBO_inflate,inflate_injective.eq_iff]

theorem branchAB_ordered (ψ : Qubit → ℂ) : OrderedAB (branchAB ψ) :=
  (orderedAB_iff _).mpr (branchAB_reduced_order ψ)

theorem branchBA_ordered (ψ : Qubit → ℂ) : OrderedBA (branchBA ψ) :=
  (orderedBA_iff _).mpr (branchBA_reduced_order ψ)

theorem branchAB_projector_valid (ψ : Qubit → ℂ) (hψ : Normalized ψ) : ProjectorValid (branchAB ψ) :=
  switch_projector_valid ψ hψ _

theorem branchBA_projector_valid (ψ : Qubit → ℂ) (hψ : Normalized ψ) : ProjectorValid (branchBA ψ) :=
  switch_projector_valid ψ hψ _

theorem dephase_projector_valid (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ProjectorValid (dephase (switch ψ ρ.matrix)) := by
  rw [dephase_switch]
  exact switch_projector_valid ψ hψ (diagonalDensity ρ)

/-- Composition of the seven source projectors in the declared order. -/
def validityProjection (W : CMatrix Wire Wire) :=
  projectorA (projectorB (projectorF (projectorAB (projectorAF (projectorBF (projectorABF W))))))

theorem fullConstraints_projection_fixed (W : CMatrix Wire Wire) (h : FullConstraints W) :
    validityProjection W = W := by
  rcases h with ⟨ha,hb,hf,hab,haf,hbf,habf⟩
  simp only [validityProjection,habf,hbf,haf,hab,hf,hb,ha]

theorem switch_validityProjection_fixed (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    validityProjection (switch ψ ρ) = switch ψ ρ :=
  fullConstraints_projection_fixed _ (switch_full_constraints ψ ρ)

end SixBirdsQGGR.Process
