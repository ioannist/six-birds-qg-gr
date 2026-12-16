import SixBirdsQGGR.Moves.ModuleUniqueBranches
import SixBirdsQGGR.Moves.NormalizedSourceCells
import SixBirdsQGGR.Moves.FreshEquivariantGenerators

/-!
P4246 SOURCE ONLY. Data-only six-family schemas on the ORIGINAL source
occurrence carrier. All affine maps are the six P4204 constructors, never
constant maps of a pre-known output. Generic branch/normalization semantics
quantify over the same arbitrary REAL vector. Actual rational returns are
separate. This owner makes no whole-grammar or finite inverse-census claim.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.FreshAffineSchema
open SixBirdsQGGR.Moves SourceGraphDecoding
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TemplateSizeCaps

/-- Only choices of combinatorial parameters; there are no assumed laws. -/
inductive Schema (g : Data) where
  | series (center : String) (first second : Occurrence g) (chooseSecond : Bool)
  | module (interior : List String) (left right : String)
      (chosen : Fin (moduleAssignments interior).length)
  | zeroColumn (occurrence : Occurrence g) (merged : String)
  | inseparable (left right merged : String)
  | delta (first second third center : String) (a b c : Occurrence g)
  | star (center first second third : String) (a b c : Occurrence g)

namespace Schema
variable {g : Data}

def move : Schema g → FreshEquivariantGenerators.Move
  | .series z _ _ _ => .series z
  | .module M _ _ _ => .module M
  | .zeroColumn i z => .zeroColumn i.val z
  | .inseparable u v z => .inseparable u v z
  | .delta u v w z _ _ _ => .delta u v w z
  | .star z _ _ _ _ _ _ => .star z

def rawSize : Schema g → ℕ
  | .series z _ _ _ => ((actualFrame g).outside z).length + 1
  | .module M _ _ _ => ((actualFrame g).moduleOutside M).length + 1
  | .zeroColumn i z => (contractionKeep (actualFrame g)
      ((actualFrame g).left i) ((actualFrame g).right i) z).length
  | .inseparable u v z => (contractionKeep (actualFrame g) u v z).length
  | .delta u v w _ _ _ _ => ((actualFrame g).deltaOutside u v w).length + 3
  | .star z _ _ _ _ _ _ => ((actualFrame g).outside z).length + 3

def rawFrame : (s : Schema g) → ConcreteAffineMoves.Frame s.rawSize
  | .series z i j _ => seriesFrame (actualFrame g) z i j
  | .module M u v _ => moduleFrame (actualFrame g) M u v
  | .zeroColumn i z => contractionFrame (actualFrame g)
      ((actualFrame g).left i) ((actualFrame g).right i) z
  | .inseparable u v z => contractionFrame (actualFrame g) u v z
  | .delta u v w z _ _ _ => deltaFrame (actualFrame g) u v w z
  | .star z u v w _ _ _ => starFrame (actualFrame g) z u v w

def rawMap : (s : Schema g) → Affine g.weighted_edges.length s.rawSize
  | .series z i j b => seriesMap (actualFrame g) z i j b
  | .module M _ v j => moduleMap (actualFrame g) M v j
  | .zeroColumn i z => zeroColumnMap (actualFrame g) i z
  | .inseparable u v z => inseparableMap (actualFrame g) u v z
  | .delta u v w _ a b c => deltaMap (actualFrame g) u v w a b c
  | .star z _ _ _ a b c => starMap (actualFrame g) z a b c

def suffix : Schema g → String
  | .series z _ _ _ => "_series_" ++ z
  | .module .. => "_two_terminal"
  | .zeroColumn i _ => FreshEquivariantGenerators.mergeSuffix g (g.weighted_edges.get i)
  | .inseparable .. => "_inseparable"
  | .delta .. => "_delta_y"
  | .star .. => "_y_delta"

def mapping : Schema g → List (String × String)
  | .zeroColumn i z => FreshEquivariantGenerators.mergeTerminals g (g.weighted_edges.get i).left (g.weighted_edges.get i).right z
  | .inseparable u v z => FreshEquivariantGenerators.mergeTerminals g u v z
  | _ => g.boundary_nodes

def postcheck (s : Schema g) (h : Data) : Prop :=
  match s with
  | .module .. => h.weighted_edges.length < g.weighted_edges.length
  | _ => True

/-- The actual unnormalized source row constructor; this definition is not a
record field and contains no desired target graph or target weights. -/
def sourceRows : Schema g → List Row
  | .series z i j _ => GraphAcceptance.outside g z ++
      [⟨GraphAcceptance.other z (g.weighted_edges.get i),
        GraphAcceptance.other z (g.weighted_edges.get j),
        min (actualWeights g i) (actualWeights g j)⟩]
  | .module M u v _ =>
      g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right) ++
        [⟨u,v,GraphAcceptance.moduleMinimum g M u v⟩]
  | .zeroColumn i z => FreshEquivariantGenerators.mergeRows g (g.weighted_edges.get i).left (g.weighted_edges.get i).right z
  | .inseparable u v z => FreshEquivariantGenerators.mergeRows g u v z
  | .delta u v w z a b c => FreshEquivariantGenerators.deltaRows g u v w z
      (actualWeights g a) (actualWeights g b) (actualWeights g c)
  | .star z u v w a b c => GraphAcceptance.outside g z ++
      [⟨u,v,(actualWeights g a+actualWeights g b-actualWeights g c)/2⟩,
       ⟨u,w,(actualWeights g a+actualWeights g c-actualWeights g b)/2⟩,
       ⟨v,w,(actualWeights g b+actualWeights g c-actualWeights g a)/2⟩]

def weakCount : Schema g → ℕ
  | .module .. | .star .. => 0
  | _ => 1
def strictCount : Schema g → ℕ
  | .module _ _ _ j => Fintype.card (Others j)
  | .star .. => 3
  | _ => 0
def branch : (s : Schema g) → Motzkin.Cell g.weighted_edges.length s.weakCount s.strictCount 0
  | .series _ i j b => seriesBranch i j b
  | .module M _ v j => moduleBranch (actualFrame g) M v j
  | .star _ _ _ _ a b c => starBranch a b c
  | .zeroColumn .. | .inseparable .. | .delta .. => gateCell _ True

def branchMeaning (s : Schema g) (x : Fin g.weighted_edges.length → ℝ) : Prop :=
  match s with
  | .series _ i j b => x (seriesChosen i j b) ≤ x (seriesOther i j b)
  | .module M _ v chosen => ∀ j, j ≠ chosen →
      Motzkin.rowValue (moduleRows (actualFrame g) M v chosen) x <
        Motzkin.rowValue (moduleRows (actualFrame g) M v j) x
  | .star _ _ _ _ a b c =>
      0 < (x a+x b-x c)/2 ∧ 0 < (x a+x c-x b)/2 ∧ 0 < (x b+x c-x a)/2
  | _ => True

theorem branch_iff (s : Schema g) (x : Fin g.weighted_edges.length → ℝ) :
    Motzkin.RealSolution s.branch x ↔ s.branchMeaning x := by
  cases s with
  | series z i j b => exact seriesBranch_iff i j b x
  | module M u v j => exact strictMinBranch_iff _ j x
  | zeroColumn i z => exact gateCell_iff _ True x
  | inseparable u v z => exact gateCell_iff _ True x
  | delta u v w z a b c => exact gateCell_iff _ True x
  | star z u v w a b c => exact starBranch_iff a b c x

/-- Exact computed selector facts, stated separately from the data-only schema.
The extraction theorem proves these; they are never inputs to that theorem. -/
def Selectors : Schema g → Prop
  | .series z i j _ => (GraphAcceptance.nodes g).contains z = true ∧
      GraphAcceptance.nonterminalB g z = true ∧
      GraphAcceptance.incident g z = [g.weighted_edges.get i,g.weighted_edges.get j]
  | .module M u v _ => M ∈ GraphAcceptance.subsets (GraphAcceptance.freeNodes g) ∧
      M ≠ [] ∧ GraphAcceptance.internalEdgeB g M = true ∧
      GraphAcceptance.moduleGateways g M = [u,v] ∧ GraphAcceptance.moduleUniqueB g M u v = true
  | .zeroColumn i z => GraphAcceptance.zeroColumnB g (g.weighted_edges.get i) = true ∧ FreshEquivariantGenerators.freshB g z = true
  | .inseparable u v z => GraphAcceptance.inseparableB g u v = true ∧ FreshEquivariantGenerators.freshB g z = true
  | .delta u v w z a b c => u < v ∧ v < w ∧
      GraphAcceptance.pairRow? g u v = some (g.weighted_edges.get a) ∧
      GraphAcceptance.pairRow? g u w = some (g.weighted_edges.get b) ∧
      GraphAcceptance.pairRow? g v w = some (g.weighted_edges.get c) ∧ FreshEquivariantGenerators.freshB g z = true
  | .star z u v w a b c => (GraphAcceptance.nodes g).contains z = true ∧
      GraphAcceptance.nonterminalB g z = true ∧
      ((GraphAcceptance.incident g z).map (fun r => (GraphAcceptance.other z r,r.weight))).mergeSort
        (fun p q => decide (p.1 ≤ q.1)) =
          [(u,actualWeights g a),(v,actualWeights g b),(w,actualWeights g c)] ∧
      GraphAcceptance.other z (g.weighted_edges.get a) = u ∧
      GraphAcceptance.other z (g.weighted_edges.get b) = v ∧
      GraphAcceptance.other z (g.weighted_edges.get c) = w ∧
      g.weighted_edges.get a ∈ GraphAcceptance.incident g z ∧
      g.weighted_edges.get b ∈ GraphAcceptance.incident g z ∧
      g.weighted_edges.get c ∈ GraphAcceptance.incident g z ∧ (u ≠ v ∧ u ≠ w ∧ v ≠ w)

def freshNames : Schema g → Prop
  | .zeroColumn _ z | .inseparable _ _ z | .delta _ _ _ z _ _ _ => z ∉ support g
  | _ => True

theorem selectors_fresh_names (s : Schema g) (hs : s.Selectors) : s.freshNames := by
  cases s with
  | series z i j b => trivial
  | module M u v j => trivial
  | star z u v w a b c => trivial
  | zeroColumn i z => exact (FreshEquivariantGenerators.freshB_iff g z).mp hs.2
  | inseparable u v z => exact (FreshEquivariantGenerators.freshB_iff g z).mp hs.2
  | delta u v w z a b c =>
    obtain ⟨_,_,_,_,_,hf⟩ := hs
    exact (FreshEquivariantGenerators.freshB_iff g z).mp hf

/-- The six raw affine dictionaries are proved at the ORIGINAL rational input
coordinates. No assumed row/output equality occurs in this theorem's inputs. -/
theorem raw_dictionary (s : Schema g)
    (hb : Motzkin.RealSolution s.branch (actualRealPoint g)) :
    s.rawFrame.rows (rationalEval s.rawMap (actualWeights g)) = s.sourceRows := by
  have hg := (actualFrame_rows g).symm
  cases s with
  | series z i j b =>
    have hr := (seriesBranch_iff i j b (actualRealPoint g)).mp hb
    have hq : actualWeights g (seriesChosen i j b) ≤ actualWeights g (seriesOther i j b) := by
      dsimp only [actualRealPoint] at hr
      exact_mod_cast hr
    exact series_source_raw_rows (actualFrame g) (actualWeights g) g hg z i j b hq
  | module M u v chosen =>
    exact module_source_raw_rows_of_branch (actualFrame g) (actualWeights g) g hg M u v chosen hb
  | zeroColumn i z =>
    exact contraction_source_raw_rows (actualFrame g) (actualWeights g) g hg
      ((actualFrame g).left i) ((actualFrame g).right i) z
  | inseparable u v z =>
    exact contraction_source_raw_rows (actualFrame g) (actualWeights g) g hg u v z
  | delta u v w z a b c =>
    exact delta_source_raw_rows (actualFrame g) (actualWeights g) g hg u v w z a b c
  | star z u v w a b c =>
    exact star_source_raw_rows (actualFrame g) (actualWeights g) g hg z u v w a b c

def retained (s : Schema g) : Fin (sourceKeys s.rawFrame).length → Bool :=
  sourceRetained s.rawFrame (rationalEval s.rawMap (actualWeights g))
def normalizedMap (s : Schema g) := NormalizedSourceCells.outputMap s.rawMap s.rawFrame s.retained
def normalizedFrame (s : Schema g) := NormalizedSourceCells.outputFrame s.rawFrame s.retained
def normalizedData (s : Schema g) :=
  NormalizedSourceCells.outputData g s.suffix s.mapping s.rawMap s.rawFrame s.retained (actualWeights g)

/-- Arbitrary-real same-vector semantics for an affine input stage. The two
displayed rational cells may be stacked by P4183 without changing coordinates. -/
theorem global_cells_iff {N : ℕ} (s : Schema g) (input : Affine N g.weighted_edges.length)
    (retained : Fin (sourceKeys s.rawFrame).length → Bool) (x : Fin N → ℝ) :
    (Motzkin.RealSolution (pullback input s.branch) x ∧
      Motzkin.RealSolution (NormalizedSourceCells.cell (s.rawMap.comp input) s.rawFrame retained) x) ↔
    s.branchMeaning (input.evalReal x) ∧
      (∀ j, if retained j then
        0 < ∑ i, if s.rawFrame.key i = (sourceKeys s.rawFrame).get j then
          (s.rawMap.comp input).evalReal x i else 0
      else (∑ i, if s.rawFrame.key i = (sourceKeys s.rawFrame).get j then
          (s.rawMap.comp input).evalReal x i else 0) ≤ 0) ∧ NormalizedSourceCells.NoLoops s.rawFrame := by
  rw [pullback_realSolution_iff,branch_iff,NormalizedSourceCells.cell_iff]

/-- Earn the actual normalizer cell, ordered output and SAME target from an
actual raw constructor execution; no output-law field is supplied. -/
theorem normalize_return (s : Schema g) (h : Data)
    (hb : Motzkin.RealSolution s.branch (actualRealPoint g))
    (hex : FreshEquivariantGenerators.Builds g h s.suffix s.sourceRows s.mapping) :
    Motzkin.RealSolution (NormalizedSourceCells.cell s.rawMap s.rawFrame s.retained) (actualRealPoint g) ∧
      h = s.normalizedData ∧
      GraphAcceptance.normalizeRows s.sourceRows =
        s.normalizedFrame.rows (rationalEval s.normalizedMap (actualWeights g)) := by
  have hr := s.raw_dictionary hb
  have he : GraphAcceptance.makeGraph? g s.suffix
      (s.rawFrame.rows (NormalizedSourceCells.rawWeights s.rawMap (actualWeights g))) s.mapping = some h := by
    rw [NormalizedSourceCells.rawWeights,hr]
    exact hex
  obtain ⟨hc,hh⟩ := NormalizedSourceCells.every_actual_call g h s.suffix s.mapping s.rawMap s.rawFrame
    (actualWeights g) he
  have hs := ((appendGate_iff _ _ _).mp hc).1
  refine ⟨hc,hh,?_⟩
  rw [← hr]
  exact NormalizedSourceCells.normalized_rows_return s.rawMap s.rawFrame s.retained (actualWeights g) hs

/-- The selected module's true computed minimum and new capacity are earned;
all assignment positions (including equal row vectors) remain competitors. -/
theorem module_minimum_return (M : List String) (u v : String)
    (chosen : Fin (moduleAssignments M).length)
    (hb : Motzkin.RealSolution (Schema.module (g := g) M u v chosen).branch (actualRealPoint g)) :
    GraphAcceptance.moduleMinimum g M u v = sourceCostAt g M u v chosen ∧
      (moduleMap (actualFrame g) M v chosen).evalReal (actualRealPoint g)
        (finSumFinEquiv (Sum.inr 0)) = (GraphAcceptance.moduleMinimum g M u v : ℝ) := by
  exact ⟨moduleBranch_source_value (actualFrame g) (actualWeights g) g
      (actualFrame_rows g).symm M u v chosen hb,
    moduleBranch_source_new_capacity (actualFrame g) (actualWeights g) g
      (actualFrame_rows g).symm M u v chosen hb⟩

end Schema
end SixBirdsQGGR.Moves.FreshAffineSchema
