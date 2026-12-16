import SixBirdsQGGR.Moves.NativeFingerprintCells

/-!
P4232 SOURCE ONLY. Full source proper-region/semantic-guard specialization.
Only label/endpoint/terminal structure and explicit source-capacity coordinates
are hypotheses. Positivity, native equality, uniqueness and computed guard
acceptance are earned. No execute?/choice or grammar completeness is inferred.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.SourceFingerprintCells
open SixBirdsQGGR
open SixBirdsQGGR.Moves.AffineWordCells
open SixBirdsQGGR.Moves NativeFingerprintCells SourceGraphDecoding

def properLabels (labels : List String) : List (List String) :=
  (GraphAcceptance.subsets labels).filter (fun R => R != [] && R != labels)

theorem regions_eq_proper (g : Data) (labels : List String) (hl : g.boundaries = labels) :
    GraphAcceptance.regions g = properLabels labels := by
  unfold GraphAcceptance.regions
  rw [hl]
  rfl

def OrdinaryStructure (g : Data) : Prop :=
  TerminalValid g ∧ (∀ row ∈ g.weighted_edges, row.left < row.right) ∧
    (g.weighted_edges.map (fun row => (row.left,row.right))).Nodup ∧ g.weighted_edges ≠ []

def realPoint {N : ℕ} (q : Fin N → ℚ) : Fin N → ℝ := fun l => (q l : ℝ)

section Stages
variable {S : Type*} [Fintype S] {N : ℕ}
variable (g : S → Data) (labels : List String)

abbrev regionCount : ℕ := (properLabels labels).length
def regionAt (s : S) (i : Fin (regionCount labels)) : Finset (Vertex (g s)) :=
  GraphAcceptance.region (g s) ((properLabels labels).get i)
def chosenAt (s : S) (i : Fin (regionCount labels)) : CutGraph.Cut (boundary (g s)) (regionAt g labels s i) :=
  GraphAcceptance.selectedCut (g s) ((properLabels labels).get i)

/-- Every ordered pair of stages and every proper label region is represented;
no reference-stage choice/nonempty-stage restriction is introduced. -/
abbrev Comparisons := S × S × Fin (regionCount labels)
def leftStage (b : Comparisons (S := S) labels) : S := b.1
def rightStage (b : Comparisons (S := S) labels) : S := b.2.1
def regionIndex (b : Comparisons (S := S) labels) : Fin (regionCount labels) := b.2.2

def cell (F : ∀ s, Affine N (g s).weighted_edges.length) :=
  NativeFingerprintCells.cell (fun s => graph (g s)) (fun s => boundary (g s))
    (regionAt g labels) (chosenAt g labels) F (leftStage labels) (rightStage labels)
      (regionIndex labels) (regionIndex labels)

theorem cell_iff_native (F : ∀ s, Affine N (g s).weighted_edges.length) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell g labels F) x ↔
      (∀ s, ActiveCutCells.PositiveStrictRealization (graph (g s)) (boundary (g s))
        (regionAt g labels s) (chosenAt g labels s) ((F s).evalReal x)) ∧
      ∀ s t i,
        CutGraph.minCut (graph (g s)) (boundary (g s)) (regionAt g labels s i) ((F s).evalReal x) =
        CutGraph.minCut (graph (g t)) (boundary (g t)) (regionAt g labels t i) ((F t).evalReal x) := by
  rw [cell,NativeFingerprintCells.cell_iff_native]
  constructor
  · rintro ⟨hs,he⟩
    exact ⟨hs,fun s t i => he (s,t,i)⟩
  · rintro ⟨hs,he⟩
    refine ⟨hs,?_⟩
    rintro ⟨s,t,i⟩
    exact he s t i

theorem stage_chamber (F : ∀ s, Affine N (g s).weighted_edges.length) (x : Fin N → ℝ)
    (h : Motzkin.RealSolution (cell g labels F) x) (s : S) :
    Motzkin.RealSolution (ActiveCutCells.cell (graph (g s)) (boundary (g s))
      (regionAt g labels s) (chosenAt g labels s)) ((F s).evalReal x) := by
  exact (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mpr
    (((cell_iff_native g labels F x).mp h).1 s)

variable (hl : ∀ s, (g s).boundaries = labels)
variable (F : ∀ s, Affine N (g s).weighted_edges.length) (q : Fin N → ℚ)
/- Exact ordinary source coordinates, not an equality of fingerprints or a
desired output formula. The SAME source point is used by every stage row. -/
variable (hcoord : ∀ s, (F s).evalReal (realPoint q) = capacity (g s))
include hcoord

theorem source_positive (h : Motzkin.RealSolution (cell g labels F) (realPoint q)) (s : S) :
    Positive (g s) := by
  have hp := (((cell_iff_native g labels F (realPoint q)).mp h).1 s).1
  rw [hcoord s] at hp
  intro row hrow
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hrow
  have hc := hp j
  change 0 < (((g s).weighted_edges.get j).weight : ℝ) at hc
  have hr : 0 < ((g s).weighted_edges.get j).weight := by exact_mod_cast hc
  simpa only [hj] using hr

theorem source_valid (hs : ∀ s, OrdinaryStructure (g s))
    (h : Motzkin.RealSolution (cell g labels F) (realPoint q)) (s : S) :
    GraphAcceptance.Valid (g s) := by
  exact ⟨(hs s).1,source_positive g labels F q hcoord h s,(hs s).2.1,(hs s).2.2.1,(hs s).2.2.2⟩

include hl

theorem source_unique_proper (h : Motzkin.RealSolution (cell g labels F) (realPoint q))
    (s : S) (R : List String) (hR : R ∈ GraphAcceptance.regions (g s)) :
    ∃! cut : CutGraph.Cut (boundary (g s)) (GraphAcceptance.region (g s) R),
      DeltaStar.IsMinimum (graph (g s)) (capacity (g s)) cut := by
  have hm : R ∈ properLabels labels := by simpa only [regions_eq_proper (g s) labels (hl s)] using hR
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  change (properLabels labels).get i = R at hi
  have hu := NativeFingerprintCells.chamber_unique_native (graph (g s)) (boundary (g s))
    (regionAt g labels s) (chosenAt g labels s) ((F s).evalReal (realPoint q))
    (stage_chamber g labels F (realPoint q) h s) i
  rw [hcoord s] at hu
  exact Eq.mp (congrArg (fun R : List String =>
    ∃! cut : CutGraph.Cut (boundary (g s)) (GraphAcceptance.region (g s) R),
      DeltaStar.IsMinimum (graph (g s)) (capacity (g s)) cut) hi) hu

theorem source_native_proper (h : Motzkin.RealSolution (cell g labels F) (realPoint q))
    (s t : S) (R : List String) (hR : R ∈ GraphAcceptance.regions (g s)) :
    FreshEquivariantGenerators.native (g s) R = FreshEquivariantGenerators.native (g t) R := by
  have hm : R ∈ properLabels labels := by simpa only [regions_eq_proper (g s) labels (hl s)] using hR
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
  change (properLabels labels).get i = R at hi
  have he := ((cell_iff_native g labels F (realPoint q)).mp h).2 s t i
  rw [hcoord s,hcoord t] at he
  dsimp only [FreshEquivariantGenerators.native]
  simpa only [regionAt,hi] using he

/-- Actual recomputed source guard, not an assumed native or cache law. Source
execute?/proposal membership is deliberately not inferred from this result. -/
theorem source_semanticGuard (hs : ∀ s, OrdinaryStructure (g s))
    (h : Motzkin.RealSolution (cell g labels F) (realPoint q)) (s t : S) :
    FreshEquivariantGenerators.semanticGuardB (g s) (g t) = true := by
  apply (FreshEquivariantGenerators.semanticGuard_native_iff (g s) (g t)
    ((hl s).trans (hl t).symm)).mpr
  exact ⟨source_valid g labels F q hcoord hs h s,source_valid g labels F q hcoord hs h t,
    source_unique_proper g labels hl F q hcoord h s,
    source_unique_proper g labels hl F q hcoord h t,
    source_native_proper g labels hl F q hcoord h s t⟩

/-- Converse at the original point for the ACTUAL computed selected full cuts.
This earns exact source guard iff block feasibility without assuming that an
arbitrary selected pattern is the source-selected minimizer. -/
theorem source_semanticGuard_iff (hs : ∀ s, OrdinaryStructure (g s)) :
    Motzkin.RealSolution (cell g labels F) (realPoint q) ↔
      ∀ s t, FreshEquivariantGenerators.semanticGuardB (g s) (g t) = true := by
  constructor
  · intro h s t
    exact source_semanticGuard g labels hl F q hcoord hs h s t
  · intro hg
    have admission (s t : S) : FreshEquivariantGenerators.NativeAdmission (g s) (g t) :=
      (FreshEquivariantGenerators.semanticGuard_native_iff (g s) (g t)
        ((hl s).trans (hl t).symm)).mp (hg s t)
    apply (cell_iff_native g labels F (realPoint q)).mpr
    constructor
    · intro s
      obtain ⟨vs,_,unique,_,_⟩ := admission s s
      apply (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mp
      rw [hcoord s]
      apply (NativeFingerprintCells.chamber_iff_positive_strict_native _ _ _ _ _).mpr
      refine ⟨SourceGraphDecoding.capacity_positive (g s) vs.2.1,?_⟩
      intro i
      let R := (properLabels labels).get i
      have hR : R ∈ GraphAcceptance.regions (g s) := by
        rw [regions_eq_proper (g s) labels (hl s)]
        exact List.get_mem _ _
      obtain ⟨cut,hmin,huniq⟩ := unique R hR
      have chosenMin := GraphAcceptance.selectedCut_minimum (g s) R
      apply (DeltaStar.strict_iff_unique_minimum (graph (g s)) (capacity (g s))
        (chosenAt g labels s i)).mpr
      refine ⟨chosenMin,?_⟩
      intro other ho
      exact (huniq other ho).trans (huniq _ chosenMin).symm
    · intro s t i
      rw [hcoord s,hcoord t]
      let R := (properLabels labels).get i
      have hR : R ∈ GraphAcceptance.regions (g s) := by
        rw [regions_eq_proper (g s) labels (hl s)]
        exact List.get_mem _ _
      exact (admission s t).2.2.2.2 R hR
end Stages

end SixBirdsQGGR.Moves.SourceFingerprintCells
