import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Disjointed

/-!
P5566, original V2.C2.FAMILY. Actual proof implementation, UNCOMPILED.
Stable module: SixBirdsQGGR.Continuum.CountableLocalMeasureDescent.
Parent owns compiler/import/axiom qualification. No checked credit is claimed.

Countably many actual local measures descend by a measurable disjoint cover.
No finiteness hypothesis, endpoint-valued record field, or geometric surrogate.
This generic law alone does not construct native Kerr chart compatibility.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

noncomputable section

open Set MeasureTheory

namespace SixBirdsQGGR.Continuum.C2CountableLocalMeasureDescent

variable {M : Type*} [MeasurableSpace M]

/-- A point belongs to the first member of the Nat-indexed cover containing it. -/
def cell (U : ℕ → Set M) (i : ℕ) : Set M := disjointed U i

/-- The cell is literally the cover member minus all preceding members. -/
theorem cell_eq_diff (U : ℕ → Set M) (i : ℕ) :
    cell U i = U i \ (⋃ j < i, U j) := by
  ext x
  simp (config := {congrConsts := false}) [cell, disjointed_eq_inter_compl]

theorem cell_subset (U : ℕ → Set M) (i : ℕ) : cell U i ⊆ U i :=
  disjointed_subset U i

theorem cell_measurable (U : ℕ → Set M)
    (hU : ∀ i, MeasurableSet (U i)) (i : ℕ) : MeasurableSet (cell U i) :=
  MeasurableSet.disjointed hU i

theorem cell_pairwise_disjoint (U : ℕ → Set M) :
    Pairwise (fun i j => Disjoint (cell U i) (cell U j)) :=
  disjoint_disjointed U

theorem cell_iUnion (U : ℕ → Set M) :
    (⋃ i, cell U i) = ⋃ i, U i :=
  iUnion_disjointed

theorem cell_cover (U : ℕ → Set M) (hcover : (⋃ i, U i) = univ) :
    (⋃ i, cell U i) = univ :=
  (cell_iUnion U).trans hcover

/-- Actual sum of actual local measures restricted to the disjoint cells. -/
def descendedMeasure (U : ℕ → Set M) (ν : ℕ → Measure M) : Measure M :=
  Measure.sum fun i => (ν i).restrict (cell U i)

/-- The overlap identity needed for descent is derived from compatibility.
No global measure or global restriction equation is an input. -/
theorem restricted_cell_overlap (U : ℕ → Set M) (ν : ℕ → Measure M)
    (hU : ∀ i, MeasurableSet (U i))
    (hcompat : ∀ i j, (ν i).restrict (U j) = (ν j).restrict (U i))
    (i j : ℕ) :
    ((ν j).restrict (cell U j)).restrict (U i) =
      (ν i).restrict (cell U j) := by
  calc
    ((ν j).restrict (cell U j)).restrict (U i) =
        ((ν j).restrict (U i)).restrict (cell U j) :=
      (Measure.restrict_comm (μ := ν j) (s := cell U j) (t := U i)
        (cell_measurable U hU j)).symm
    _ = ((ν i).restrict (U j)).restrict (cell U j) :=
      congrArg (fun η : Measure M => η.restrict (cell U j)) (hcompat j i)
    _ = (ν i).restrict (cell U j) :=
      Measure.restrict_restrict_of_subset (cell_subset U j)

/-- Every prescribed local measure is the literal restriction of the sum.
The proof uses countable additivity, with no finite or sigma-finite premise. -/
theorem descendedMeasure_restrict (U : ℕ → Set M) (ν : ℕ → Measure M)
    (hU : ∀ i, MeasurableSet (U i))
    (hcover : (⋃ i, U i) = univ)
    (hsupport : ∀ i, (ν i).restrict (U i) = ν i)
    (hcompat : ∀ i j, (ν i).restrict (U j) = (ν j).restrict (U i))
    (i : ℕ) :
    (descendedMeasure U ν).restrict (U i) = ν i := by
  have hterm (j : ℕ) :
      ((ν j).restrict (cell U j)).restrict (U i) =
        ((ν i).restrict (U i)).restrict (cell U j) := by
    calc
      ((ν j).restrict (cell U j)).restrict (U i) =
          (ν i).restrict (cell U j) :=
        restricted_cell_overlap U ν hU hcompat i j
      _ = ((ν i).restrict (U i)).restrict (cell U j) := by
        rw [hsupport i]
  calc
    (descendedMeasure U ν).restrict (U i) =
        Measure.sum (fun j => ((ν j).restrict (cell U j)).restrict (U i)) :=
      Measure.restrict_sum _ (hU i)
    _ = Measure.sum (fun j => ((ν i).restrict (U i)).restrict (cell U j)) :=
      congrArg (fun f : ℕ → Measure M => Measure.sum f) (funext hterm)
    _ = ((ν i).restrict (U i)).restrict (⋃ j, cell U j) :=
      (Measure.restrict_iUnion (μ := (ν i).restrict (U i))
        (cell_pairwise_disjoint U) (cell_measurable U hU)).symm
    _ = ν i := by
      rw [cell_cover U hcover, Measure.restrict_univ, hsupport i]

/-- The existing countable-cover extensionality theorem gives uniqueness
after the actual restrictions of the constructed sum have been proved. -/
theorem unique_of_restrict (U : ℕ → Set M) (ν : ℕ → Measure M)
    (hU : ∀ i, MeasurableSet (U i))
    (hcover : (⋃ i, U i) = univ)
    (hsupport : ∀ i, (ν i).restrict (U i) = ν i)
    (hcompat : ∀ i j, (ν i).restrict (U j) = (ν j).restrict (U i))
    (η : Measure M) (hη : ∀ i, η.restrict (U i) = ν i) :
    η = descendedMeasure U ν := by
  apply Measure.ext_of_iUnion_eq_univ hcover
  intro i
  exact (hη i).trans
    (descendedMeasure_restrict U ν hU hcover hsupport hcompat i).symm

/-- Existence and uniqueness for the actual countable local-measure data. -/
theorem existsUnique_descent (U : ℕ → Set M) (ν : ℕ → Measure M)
    (hU : ∀ i, MeasurableSet (U i))
    (hcover : (⋃ i, U i) = univ)
    (hsupport : ∀ i, (ν i).restrict (U i) = ν i)
    (hcompat : ∀ i j, (ν i).restrict (U j) = (ν j).restrict (U i)) :
    ∃! η : Measure M, ∀ i, η.restrict (U i) = ν i := by
  refine ⟨descendedMeasure U ν, ?_, ?_⟩
  · intro i
    exact descendedMeasure_restrict U ν hU hcover hsupport hcompat i
  · intro η hη
    exact unique_of_restrict U ν hU hcover hsupport hcompat η hη

end SixBirdsQGGR.Continuum.C2CountableLocalMeasureDescent

end
