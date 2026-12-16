import SixBirdsQGGR.Moves.NormalizedSourceCells

/-!
P4238 SOURCE ONLY. The six P4204 PROVED raw occurrence dictionaries are
instantiated into actual GraphAcceptance.makeGraph? calls. The affine source
stage may itself depend on an arbitrary finite global vector. These are exact
raw-constructor/normalizer returns, not executor-selection or native-guard
theorems. Endpoint incidence/order/freshness and computed admission remain
separate applicability obligations of the caller.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.ConcreteNormalizedMoves
open SixBirdsQGGR.Moves.AffineWordCells
open SixBirdsQGGR.Moves.ConcreteAffineMoves
open SixBirdsQGGR.Moves.TemplateSizeCaps
open SixBirdsQGGR.Moves.NormalizedSourceCells
open SixBirdsQGGR.Moves SourceGraphDecoding

/-- The common affine-stage instantiation. `hraw` is a raw occurrence equality,
not a normalized output equation. This theorem EARNS the latter. -/
theorem stage_raw_normalizes {N n r : ℕ} (g : Data) (suffix : String)
    (mapping : List (String × String)) (A : Affine N n) (B : Affine n r)
    (f : ConcreteAffineMoves.Frame r) (q : Fin N → ℚ) (w : Fin n → ℚ)
    (retained : Fin (sourceKeys f).length → Bool) (raw : List Row)
    (hinput : rationalEval A q = w) (hraw : f.rows (rationalEval B w) = raw)
    (hc : Motzkin.RealSolution (cell (B.comp A) f retained) (realPoint q)) :
    GraphAcceptance.makeGraph? g suffix raw mapping =
      some (outputData g suffix mapping (B.comp A) f retained q) := by
  exact normalize_raw_dictionary g suffix mapping (B.comp A) f retained q raw
    (raw_dictionary_comp B A f q w raw hinput hraw) hc

/-- Series, retaining the selected-min branch including ties. The source's
incident-list and center tests decide whether it invokes this raw constructor. -/
theorem series_raw_normalizes {N n : ℕ} (A : Affine N n) (q : Fin N → ℚ)
    (w : Fin n → ℚ) (g : Data) (f : ConcreteAffineMoves.Frame n)
    (hinput : rationalEval A q = w) (hg : g.weighted_edges = f.rows w)
    (center : String) (i j : Fin n) (second : Bool)
    (hb : w (seriesChosen i j second) ≤ w (seriesOther i j second))
    (retained : Fin (sourceKeys (seriesFrame f center i j)).length → Bool)
    (hc : Motzkin.RealSolution
      (cell ((seriesMap f center i j second).comp A) (seriesFrame f center i j) retained)
      (realPoint q)) :
    GraphAcceptance.makeGraph? g ("_series_" ++ center)
      (GraphAcceptance.outside g center ++
        [⟨otherEndpoint f center i,otherEndpoint f center j,min (w i) (w j)⟩]) g.boundary_nodes =
      some (outputData g ("_series_" ++ center) g.boundary_nodes
        ((seriesMap f center i j second).comp A) (seriesFrame f center i j) retained q) := by
  exact stage_raw_normalizes g ("_series_" ++ center) g.boundary_nodes A
    (seriesMap f center i j second) (seriesFrame f center i j) q w retained _ hinput
    (series_source_raw_rows f w g hg center i j second hb) hc

/-- Two-terminal module. The actual strict all-assignment branch proves the
returned minimum; no minimum value is supplied as an assumed output law. -/
theorem module_raw_normalizes {N n : ℕ} (A : Affine N n) (q : Fin N → ℚ)
    (w : Fin n → ℚ) (g : Data) (f : ConcreteAffineMoves.Frame n)
    (hinput : rationalEval A q = w) (hg : g.weighted_edges = f.rows w)
    (M : List String) (u v : String) (chosen : Fin (moduleAssignments M).length)
    (hm : Motzkin.RealSolution (moduleBranch f M v chosen) (fun i => (w i : ℝ)))
    (retained : Fin (sourceKeys (moduleFrame f M u v)).length → Bool)
    (hc : Motzkin.RealSolution
      (cell ((moduleMap f M v chosen).comp A) (moduleFrame f M u v) retained) (realPoint q)) :
    GraphAcceptance.makeGraph? g "_two_terminal"
      (g.weighted_edges.filter (fun r => !M.contains r.left && !M.contains r.right) ++
        [⟨u,v,GraphAcceptance.moduleMinimum g M u v⟩]) g.boundary_nodes =
      some (outputData g "_two_terminal" g.boundary_nodes
        ((moduleMap f M v chosen).comp A) (moduleFrame f M u v) retained q) := by
  exact stage_raw_normalizes g "_two_terminal" g.boundary_nodes A
    (moduleMap f M v chosen) (moduleFrame f M u v) q w retained _ hinput
    (module_source_raw_rows_of_branch f w g hg M u v chosen hm) hc

/-- Common contraction output, with the exact caller-chosen name z. Loop
removal is already part of the P4204 raw frame before the normalizer loop gate.
This retains ambient edges and literal collisions, and also applies to fresh z. -/
theorem contraction_raw_normalizes {N n : ℕ} (A : Affine N n) (q : Fin N → ℚ)
    (w : Fin n → ℚ) (g : Data) (f : ConcreteAffineMoves.Frame n)
    (hinput : rationalEval A q = w) (hg : g.weighted_edges = f.rows w)
    (u v z suffix : String)
    (retained : Fin (sourceKeys (contractionFrame f u v z)).length → Bool)
    (hc : Motzkin.RealSolution
      (cell ((contractionMap f u v z).comp A) (contractionFrame f u v z) retained) (realPoint q)) :
    GraphAcceptance.makeGraph? g suffix
      ((g.weighted_edges.map (fun r =>
        (⟨mergeName u v z r.left,mergeName u v z r.right,r.weight⟩ : Row))).filter
          (fun r => r.left != r.right)) (mergeTerminals g.boundary_nodes u v z) =
      some (outputData g suffix (mergeTerminals g.boundary_nodes u v z)
        ((contractionMap f u v z).comp A) (contractionFrame f u v z) retained q) := by
  exact stage_raw_normalizes g suffix (mergeTerminals g.boundary_nodes u v z) A
    (contractionMap f u v z) (contractionFrame f u v z) q w retained _ hinput
    (contraction_source_raw_rows f w g hg u v z) hc

/-- Actual historical contractionAction?, not merely an unspecified row call.
Its literal mergedName and exact terminal transport are retained. -/
theorem historical_contraction_normalizes {N n : ℕ} (A : Affine N n) (q : Fin N → ℚ)
    (w : Fin n → ℚ) (g : Data) (f : ConcreteAffineMoves.Frame n)
    (hinput : rationalEval A q = w) (hg : g.weighted_edges = f.rows w)
    (u v suffix : String)
    (retained : Fin (sourceKeys (contractionFrame f u v (GraphAcceptance.mergedName u v))).length → Bool)
    (hc : Motzkin.RealSolution
      (cell ((contractionMap f u v (GraphAcceptance.mergedName u v)).comp A)
        (contractionFrame f u v (GraphAcceptance.mergedName u v)) retained) (realPoint q)) :
    GraphAcceptance.contractionAction? g u v suffix =
      some (outputData g suffix
        (mergeTerminals g.boundary_nodes u v (GraphAcceptance.mergedName u v))
        ((contractionMap f u v (GraphAcceptance.mergedName u v)).comp A)
        (contractionFrame f u v (GraphAcceptance.mergedName u v)) retained q) := by
  dsimp only [GraphAcceptance.contractionAction?]
  simpa only [historical_mergeName,historical_mergeTerminals]
    using contraction_raw_normalizes A q w g f hinput hg u v
      (GraphAcceptance.mergedName u v) suffix retained hc

/-- Zero-column family uses its actual terminal-dependent suffix. This theorem
does not assert zeroColumnB: that selected-cut guard is a separate block. -/
theorem zero_column_raw_normalizes {N n : ℕ} (A : Affine N n) (q : Fin N → ℚ)
    (w : Fin n → ℚ) (g : Data) (f : ConcreteAffineMoves.Frame n)
    (hinput : rationalEval A q = w) (hg : g.weighted_edges = f.rows w)
    (occurrence : Fin n) (z : String)
    (retained : Fin (sourceKeys (contractionFrame f (f.left occurrence) (f.right occurrence) z)).length → Bool)
    (hc : Motzkin.RealSolution
      (cell ((zeroColumnMap f occurrence z).comp A)
        (contractionFrame f (f.left occurrence) (f.right occurrence) z) retained) (realPoint q)) :
    let u := f.left occurrence
    let v := f.right occurrence
    let suffix := if (GraphAcceptance.terminalNodes g).contains u ||
      (GraphAcceptance.terminalNodes g).contains v then "_saturated" else "_zero"
    GraphAcceptance.makeGraph? g suffix
      ((g.weighted_edges.map (fun r =>
        (⟨mergeName u v z r.left,mergeName u v z r.right,r.weight⟩ : Row))).filter
          (fun r => r.left != r.right)) (mergeTerminals g.boundary_nodes u v z) =
      some (outputData g suffix (mergeTerminals g.boundary_nodes u v z)
        ((zeroColumnMap f occurrence z).comp A) (contractionFrame f u v z) retained q) := by
  dsimp only
  exact contraction_raw_normalizes A q w g f hinput hg (f.left occurrence)
    (f.right occurrence) z _ retained hc

/-- Inseparable family has the same contraction algebra and its own suffix.
The endpoint order/nonterminal/equal-selected-side tests are not inferred here. -/
theorem inseparable_raw_normalizes {N n : ℕ} (A : Affine N n) (q : Fin N → ℚ)
    (w : Fin n → ℚ) (g : Data) (f : ConcreteAffineMoves.Frame n)
    (hinput : rationalEval A q = w) (hg : g.weighted_edges = f.rows w) (u v z : String)
    (retained : Fin (sourceKeys (contractionFrame f u v z)).length → Bool)
    (hc : Motzkin.RealSolution
      (cell ((inseparableMap f u v z).comp A) (contractionFrame f u v z) retained) (realPoint q)) :
    GraphAcceptance.makeGraph? g "_inseparable"
      ((g.weighted_edges.map (fun r =>
        (⟨mergeName u v z r.left,mergeName u v z r.right,r.weight⟩ : Row))).filter
          (fun r => r.left != r.right)) (mergeTerminals g.boundary_nodes u v z) =
      some (outputData g "_inseparable" (mergeTerminals g.boundary_nodes u v z)
        ((inseparableMap f u v z).comp A) (contractionFrame f u v z) retained q) := by
  exact contraction_raw_normalizes A q w g f hinput hg u v z "_inseparable" retained hc

/-- Delta -> star: ALL other occurrences remain in the raw list. Sorting ports,
pairRow? selection and legal fresh-name admission belong to executor binding. -/
theorem delta_raw_normalizes {N n : ℕ} (A : Affine N n) (q : Fin N → ℚ)
    (weight : Fin n → ℚ) (g : Data) (f : ConcreteAffineMoves.Frame n)
    (hinput : rationalEval A q = weight) (hg : g.weighted_edges = f.rows weight)
    (u v w z : String) (a b c : Fin n)
    (retained : Fin (sourceKeys (deltaFrame f u v w z)).length → Bool)
    (hc : Motzkin.RealSolution
      (cell ((deltaMap f u v w a b c).comp A) (deltaFrame f u v w z) retained) (realPoint q)) :
    GraphAcceptance.makeGraph? g "_delta_y"
      (g.weighted_edges.filter (fun e => !(GraphAcceptance.rowKey e == (u,v) ||
        GraphAcceptance.rowKey e == (u,w) || GraphAcceptance.rowKey e == (v,w))) ++
        [⟨u,z,weight a+weight b⟩,⟨v,z,weight a+weight c⟩,⟨w,z,weight b+weight c⟩]) g.boundary_nodes =
      some (outputData g "_delta_y" g.boundary_nodes
        ((deltaMap f u v w a b c).comp A) (deltaFrame f u v w z) retained q) := by
  exact stage_raw_normalizes g "_delta_y" g.boundary_nodes A (deltaMap f u v w a b c)
    (deltaFrame f u v w z) q weight retained _ hinput
    (delta_source_raw_rows f weight g hg u v w z a b c) hc

/-- Star -> delta: ambient port-pair occurrences remain and group with the
new half sums. The algebra remains valid even on a rejected strict-sign branch;
actual starAction? additionally requires P4204.starBranch and sorted legs. -/
theorem star_raw_normalizes {N n : ℕ} (A : Affine N n) (q : Fin N → ℚ)
    (weight : Fin n → ℚ) (g : Data) (f : ConcreteAffineMoves.Frame n)
    (hinput : rationalEval A q = weight) (hg : g.weighted_edges = f.rows weight)
    (center u v w : String) (a b c : Fin n)
    (retained : Fin (sourceKeys (starFrame f center u v w)).length → Bool)
    (hc : Motzkin.RealSolution
      (cell ((starMap f center a b c).comp A) (starFrame f center u v w) retained) (realPoint q)) :
    GraphAcceptance.makeGraph? g "_y_delta"
      (GraphAcceptance.outside g center ++
        [⟨u,v,(weight a+weight b-weight c)/2⟩,
         ⟨u,w,(weight a+weight c-weight b)/2⟩,
         ⟨v,w,(weight b+weight c-weight a)/2⟩]) g.boundary_nodes =
      some (outputData g "_y_delta" g.boundary_nodes
        ((starMap f center a b c).comp A) (starFrame f center u v w) retained q) := by
  exact stage_raw_normalizes g "_y_delta" g.boundary_nodes A (starMap f center a b c)
    (starFrame f center u v w) q weight retained _ hinput
    (star_source_raw_rows f weight g hg center u v w a b c) hc

end SixBirdsQGGR.Moves.ConcreteNormalizedMoves
