import SixBirdsQGGR.Moves.SourceFingerprintCells
import SixBirdsQGGR.Moves.T7LegalSymmetricWords

/-! P4232 written controls only; no compiler/IR/generator run. The accepted
actual source series witness is reused without reviewing its generator proof.
The new coordinate maps, fingerprint cells and rejection returns are constructed
here. Pure graph controls use actual full CutGraph.Cut assignment carriers. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.Moves.NativeFingerprintControls
open SixBirdsQGGR
open SixBirdsQGGR.Moves.AffineWordCells
open SixBirdsQGGR.Moves SourceGraphDecoding

namespace Series
open LegalSymmetricWords

def data : Bool → Data
  | false => tinySeriesSource
  | true => tinySeriesTarget
def point : Fin 3 → ℚ := ![1,2,1]
def maps : ∀ s, Affine 3 (data s).weighted_edges.length
  | false => ⟨fun i l => if l.val = i.val then 1 else 0,fun _ => 0⟩
  | true => ⟨fun _ l => if l = 2 then 1 else 0,fun _ => 0⟩
def selectedSeriesMove : Affine 2 1 := ⟨fun _ e => if e = 0 then 1 else 0,fun _ => 0⟩

theorem actual_capacity_equation : (maps true).evalReal (SourceFingerprintCells.realPoint point) =
    selectedSeriesMove.evalReal ((maps false).evalReal (SourceFingerprintCells.realPoint point)) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  funext e
  fin_cases e
  dsimp only [SourceFingerprintCells.realPoint,Affine.evalReal,Motzkin.rowValue]
  norm_num [selectedSeriesMove,maps,point,
    Affine.evalReal,Motzkin.rowValue,Fin.sum_univ_succ,h02,h12,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem selected_min_branch : (point 0 : ℝ) < (point 1 : ℝ) ∧
    min (point 0 : ℝ) (point 1 : ℝ) = (point 2 : ℝ) := by
  norm_num [point,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem labels (s : Bool) : (data s).boundaries = ["L","R"] := by cases s <;> rfl

theorem coordinates : ∀ s, (maps s).evalReal (SourceFingerprintCells.realPoint point) = capacity (data s) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  intro s
  cases s <;> funext i <;> fin_cases i <;>
    (dsimp only [SourceFingerprintCells.realPoint,Affine.evalReal,Motzkin.rowValue,maps,
      SourceGraphDecoding.capacity,
      SourceGraphDecoding.rationalCapacity,data,tinySeriesSource,tinySeriesTarget] <;>
    norm_num [maps,point,Affine.evalReal,Motzkin.rowValue,
      Fin.sum_univ_succ,h02,h12,data,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons])

theorem ordinary (s : Bool) : SourceFingerprintCells.OrdinaryStructure (data s) := by
  have hv : GraphAcceptance.Valid (data s) := by
    cases s
    · exact TinySeriesProof.source_valid
    · exact TinySeriesProof.target_valid
  exact ⟨hv.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2⟩

theorem computed_guards : ∀ s t, FreshEquivariantGenerators.semanticGuardB (data s) (data t) = true := by
  have original : GraphAcceptance.guardB tinySeriesSource tinySeriesTarget = true := TinySeriesProof.cached_guard
  obtain ⟨us,ut,hfp⟩ := (FreshEquivariantGenerators.guardB_iff _ _).mp original
  have hu (s : Bool) : GraphAcceptance.uniqueB (GraphAcceptance.analyze (data s)) = true := by
    cases s
    · exact us
    · exact ut
  have hf (s : Bool) : GraphAcceptance.fingerprint (GraphAcceptance.analyze (data s)) =
      GraphAcceptance.fingerprint (GraphAcceptance.analyze tinySeriesSource) := by
    cases s
    · rfl
    · exact hfp.symm
  have hs (s : Bool) : GraphAcceptance.structuralB (data s) = true := by
    cases s
    · exact TinySeriesProof.source_structural
    · exact TinySeriesProof.target_structural
  intro s t
  simp only [FreshEquivariantGenerators.semanticGuardB,Bool.and_eq_true]
  exact ⟨⟨hs s,hs t⟩,(FreshEquivariantGenerators.guardB_iff _ _).mpr
    ⟨hu s,hu t,(hf s).trans (hf t).symm⟩⟩

/-- Same vector (1,2,1), source two occurrences and target one, with the complete
proper label-region family. This is not a fitted one-region response test. -/
theorem actual_series_cell : Motzkin.RealSolution
    (SourceFingerprintCells.cell data ["L","R"] maps) (SourceFingerprintCells.realPoint point) := by
  exact (SourceFingerprintCells.source_semanticGuard_iff data ["L","R"] labels maps point coordinates ordinary).mpr
    computed_guards

theorem all_proper_native (R : List String) (hR : R ∈ GraphAcceptance.regions tinySeriesSource) :
    FreshEquivariantGenerators.native tinySeriesSource R = FreshEquivariantGenerators.native tinySeriesTarget R := by
  exact SourceFingerprintCells.source_native_proper data ["L","R"] labels maps point coordinates
    actual_series_cell false true R hR
end Series

namespace Tie
def graph : CutGraph.Graph (Fin 3) (Fin 2) where
  source := ![0,1]
  target := ![1,2]
def terminal : Finset (Fin 3) := {0,2}
def region : Finset (Fin 3) := {0}
def selected : CutGraph.Cut terminal region :=
  ⟨fun v => decide (v = 0),by intro v hv; fin_cases v <;> simp_all [terminal,region]⟩
def other : CutGraph.Cut terminal region :=
  ⟨fun v => decide (v ≠ 2),by intro v hv; fin_cases v <;> simp_all [terminal,region]⟩
def point : Fin 2 → ℝ := ![1,1]

theorem other_ne : other ≠ selected := by
  intro h
  have he := congrArg (fun s : CutGraph.Cut terminal region => s.val 1) h
  change true = false at he
  cases he

theorem tied_cost : FiniteCuts.cost (CutGraph.incidence graph terminal region selected) point =
    FiniteCuts.cost (CutGraph.incidence graph terminal region other) point := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  norm_num [FiniteCuts.cost_apply,CutGraph.incidence,graph,selected,other,point,Fin.sum_univ_succ,h02,h12,h20,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

def cells := NativeFingerprintCells.cell (fun _ : Unit => graph) (fun _ => terminal)
  (fun _ (_ : Fin 1) => region) (fun _ _ => selected) (fun _ => Affine.identity 2)
  (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1))

/-- Even though the self-fingerprint equation is automatic, the actual two
distinct minimizing assignments in a (1,1) series path make the cell infeasible. -/
theorem rejects : ¬ Motzkin.RealSolution cells point := by
  apply NativeFingerprintCells.cell_rejects_selected_tie (fun _ : Unit => graph) (fun _ => terminal)
    (fun _ (_ : Fin 1) => region) (fun _ _ => selected) (fun _ => Affine.identity 2)
    (fun _ : Unit => ()) (fun _ : Unit => ()) (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1))
    point () 0 other other_ne
  simpa only [Affine.evalReal_identity] using tied_cost
end Tie

namespace Mismatch
def graph : CutGraph.Graph (Fin 2) (Fin 1) := ⟨fun _ => 0,fun _ => 1⟩
def terminal : Finset (Fin 2) := Finset.univ
def region : Finset (Fin 2) := {0}
def selected : CutGraph.Cut terminal region := ⟨fun v => decide (v ∈ region),by intros; rfl⟩
def point : Fin 2 → ℝ := ![1,2]
def maps (s : Bool) : Affine 2 1 where
  coeff := fun _ l => if l = (if s then 1 else 0) then 1 else 0
  bias := fun _ => 0
def scalingMove : Affine 1 1 := ⟨fun _ _ => 2,fun _ => 0⟩

theorem only_cut (s : CutGraph.Cut terminal region) : s = selected := by
  apply Subtype.ext
  funext v
  exact s.property v (Finset.mem_univ v)

theorem both_chambers (s : Bool) : Motzkin.RealSolution
    (ActiveCutCells.cell graph terminal (fun _ : Fin 1 => region) (fun _ => selected))
      ((maps s).evalReal point) := by
  apply (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mpr
  constructor
  · intro e
    fin_cases e
    cases s <;> norm_num [maps,point,Affine.evalReal,Motzkin.rowValue,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  · intro i other hne
    exact (hne (only_cut other)).elim

/-- The old generic graph-cell interface can satisfy an explicitly supplied
matrix update while native values differ. Scaling is a diagnostic affine map,
not asserted to be any actual source primitive. -/
theorem old_graph_cell_feasible : Motzkin.RealSolution
    (graphCell (fun _ : Bool => graph) (fun _ => terminal) (fun _ (_ : Fin 1) => region)
      (fun _ _ => selected) maps (fun _ : Unit => false) (fun _ : Unit => true)
      (fun _ => scalingMove)) point := by
  apply (graphCell_realSolution_iff _ _ _ _ _ _ _ _ point).mpr
  refine ⟨fun s => (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mp (both_chambers s),?_⟩
  intro q
  funext e
  fin_cases e
  norm_num [scalingMove,maps,point,Affine.evalReal,Motzkin.rowValue,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem selected_values :
    FiniteCuts.cost (CutGraph.incidence graph terminal region selected) ((maps false).evalReal point) = 1 ∧
    FiniteCuts.cost (CutGraph.incidence graph terminal region selected) ((maps true).evalReal point) = 2 := by
  constructor <;> norm_num [FiniteCuts.cost_apply,CutGraph.incidence,graph,selected,region,maps,point,
    Affine.evalReal,Motzkin.rowValue,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem native_values : CutGraph.minCut graph terminal region ((maps false).evalReal point) = 1 ∧
    CutGraph.minCut graph terminal region ((maps true).evalReal point) = 2 := by
  constructor
  · rw [ActiveCutCells.original_minCut_return graph terminal (fun _ : Fin 1 => region)
      (fun _ => selected) _ (both_chambers false) 0]
    exact selected_values.1
  · rw [ActiveCutCells.original_minCut_return graph terminal (fun _ : Fin 1 => region)
      (fun _ => selected) _ (both_chambers true) 0]
    exact selected_values.2

def cells := NativeFingerprintCells.cell (fun _ : Bool => graph) (fun _ => terminal)
  (fun _ (_ : Fin 1) => region) (fun _ _ => selected) maps
  (fun _ : Unit => false) (fun _ : Unit => true) (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1))

/-- Both positive unique-min stage chambers pass; only the new actual native
fingerprint row rejects the same global point (1,2). -/
theorem rejects : ¬ Motzkin.RealSolution cells point := by
  apply NativeFingerprintCells.cell_rejects_native_mismatch (fun _ : Bool => graph) (fun _ => terminal)
    (fun _ (_ : Fin 1) => region) (fun _ _ => selected) maps
    (fun _ : Unit => false) (fun _ : Unit => true) (fun _ => (0 : Fin 1)) (fun _ => (0 : Fin 1)) point ()
  rw [native_values.1,native_values.2]
  norm_num
end Mismatch

end SixBirdsQGGR.Moves.NativeFingerprintControls
