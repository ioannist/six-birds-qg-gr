import SixBirdsQGGR.Moves.SchemaTopology

/-!
P4283 SOURCE ONLY. Uniform REAL six-family eligibility/normalization leaf.
The retained mask is independent input data, never s.retained at a cached q.
Weight-sensitive eligibility is earned from full chosen-cut chambers/sides and
the actual all-assignment module branch. Module output decrease counts exactly
the retained normalized occurrences. No target graph/output-law field occurs.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.UniformSchemaEligibility
open SixBirdsQGGR.Moves SourceGraphDecoding FreshAffineSchema
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TemplateSizeCaps
open RealSignatureCells SourceSignatureCells

/-- A finite retention branch fixes the normalized edge count. The sign block
ties THIS branch to the same arbitrary real capacities as all other blocks. -/
def OutputCount {g : Data} (s : Schema g)
    (retained : Fin (sourceKeys s.rawFrame).length → Bool) : Prop :=
  match s with
  | .module .. => (kept retained).length < g.weighted_edges.length
  | _ => True

def Signs {g : Data} (s : Schema g) (retained : Fin (sourceKeys s.rawFrame).length → Bool)
    (y : Fin g.weighted_edges.length → ℝ) : Prop :=
  ∀ j, if retained j then
    0 < ∑ i, if s.rawFrame.key i = (sourceKeys s.rawFrame).get j then s.rawMap.evalReal y i else 0
  else (∑ i, if s.rawFrame.key i = (sourceKeys s.rawFrame).get j then s.rawMap.evalReal y i else 0) ≤ 0

/-- Heterogeneous existing row blocks, with no assumed evaluation laws. -/
structure Rows (n : ℕ) where
  weak : ℕ
  strict : ℕ
  equal : ℕ
  cell : Motzkin.Cell n weak strict equal
def pack {n m k e : ℕ} (C : Motzkin.Cell n m k e) : Rows n := ⟨m,k,e,C⟩

def blocks {g : Data} (s : Schema g) (p : Cuts g)
    (retained : Fin (sourceKeys s.rawFrame).length → Bool) : Fin 3 → Rows g.weighted_edges.length
  | 0 => pack s.branch
  | 1 => pack (NormalizedSourceCells.cell s.rawMap s.rawFrame retained)
  | 2 => pack (ActiveCutCells.cell (graph g) (boundary g) (query g g.boundaries) p)

def cell {g : Data} {N : ℕ} (s : Schema g) (p : Cuts g)
    (F : Affine N g.weighted_edges.length) (retained : Fin (sourceKeys s.rawFrame).length → Bool) :=
  appendGate (stack (fun j => (blocks s p retained j).cell) (fun _ => F))
    (Structural s ∧ PatternTest p s ∧ OutputCount s retained)

private theorem rows_iff {g : Data} {N : ℕ} (s : Schema g) (p : Cuts g)
    (F : Affine N g.weighted_edges.length) (retained : Fin (sourceKeys s.rawFrame).length → Bool)
    (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell s p F retained) x ↔
      (Motzkin.RealSolution s.branch (F.evalReal x) ∧
        Motzkin.RealSolution (NormalizedSourceCells.cell s.rawMap s.rawFrame retained) (F.evalReal x) ∧
        Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
          (query g g.boundaries) p) (F.evalReal x)) ∧
      Structural s ∧ PatternTest p s ∧ OutputCount s retained := by
  rw [cell,appendGate_iff,stack_realSolution_iff]
  constructor
  · rintro ⟨h,hgate⟩
    exact ⟨⟨h 0,h 1,h 2⟩,hgate⟩
  · rintro ⟨⟨hb,hn,hc⟩,hgate⟩
    refine ⟨?_,hgate⟩
    intro j
    fin_cases j
    · exact hb
    · exact hn
    · exact hc

/-- Both directions on the SAME arbitrary REAL global vector. NativeTest is
agreement of endpoint SIDES in every original full minimum at every proper
source query; it is never a cached source Boolean or a minCut-value equality. -/
theorem cell_iff {g : Data} {N : ℕ} (s : Schema g) (p : Cuts g)
    (F : Affine N g.weighted_edges.length) (retained : Fin (sourceKeys s.rawFrame).length → Bool)
    (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell s p F retained) x ↔
      ActiveCutCells.PositiveStrictRealization (graph g) (boundary g)
        (query g g.boundaries) p (F.evalReal x) ∧
      s.branchMeaning (F.evalReal x) ∧
      (Signs s retained (F.evalReal x) ∧ NormalizedSourceCells.NoLoops s.rawFrame) ∧
      Structural s ∧ NativeTest (F.evalReal x) s ∧ OutputCount s retained := by
  rw [rows_iff]
  constructor
  · rintro ⟨⟨hb,hn,hc⟩,ht,hp,hcount⟩
    exact ⟨(ActiveCutCells.realSolution_iff_original _ _ _ _ _).mp hc,
      (s.branch_iff _).mp hb,(NormalizedSourceCells.cell_iff _ _ _ _).mp hn,
      ht,(patternTest_iff_native s p _ hc).mp hp,hcount⟩
  · rintro ⟨hc,hb,hn,ht,hp,hcount⟩
    have hch := (ActiveCutCells.realSolution_iff_original _ _ _ _ _).mpr hc
    exact ⟨⟨(s.branch_iff _).mpr hb,(NormalizedSourceCells.cell_iff _ _ _ _).mpr hn,hch⟩,
      ht,(patternTest_iff_native s p _ hch).mpr hp,hcount⟩

/-- The retained output is exactly the real source normalizer's ordered rows.
The six raw maps are P4204 maps evaluated at F*x, not constant target maps. -/
theorem real_normalized_return {g : Data} {N : ℕ} (s : Schema g) (p : Cuts g)
    (F : Affine N g.weighted_edges.length) (retained : Fin (sourceKeys s.rawFrame).length → Bool)
    (x : Fin N → ℝ) (hc : Motzkin.RealSolution (cell s p F retained) x) :
    NormalizedSourceCells.realNormalize s.rawMap s.rawFrame (F.evalReal x) =
      List.ofFn (fun i : Fin (kept retained).length =>
        (((NormalizedSourceCells.outputFrame s.rawFrame retained).left i,
          (NormalizedSourceCells.outputFrame s.rawFrame retained).right i),
          (NormalizedSourceCells.outputMap s.rawMap s.rawFrame retained).evalReal (F.evalReal x) i)) := by
  have hn := ((rows_iff s p F retained x).mp hc).1.2.1
  have hs := ((appendGate_iff _ _ _).mp hn).1
  exact (NormalizedSourceCells.real_normalize_return s.rawMap s.rawFrame retained (F.evalReal x) hs).trans
    (NormalizedSourceCells.real_output_get s.rawMap s.rawFrame retained (F.evalReal x))

/-- Source output at original weights, with caller-selected normalization mask.
No equality to a desired h or any assumed constructor law occurs here. -/
def sourceOutput {g : Data} (s : Schema g)
    (retained : Fin (sourceKeys s.rawFrame).length → Bool) : Data :=
  NormalizedSourceCells.outputData g s.suffix s.mapping s.rawMap s.rawFrame retained (actualWeights g)

theorem source_postcheck_iff {g : Data} (s : Schema g)
    (retained : Fin (sourceKeys s.rawFrame).length → Bool) :
    s.postcheck (sourceOutput s retained) ↔ OutputCount s retained := by
  cases s <;>
    dsimp only [Schema.postcheck,sourceOutput,NormalizedSourceCells.outputData,
      ConcreteAffineMoves.Frame.rows,OutputCount] <;>
    simp only [List.length_ofFn]

/-- Original-source iff. The only extra topology premise is the EXISTING
canonical endpoint-pair Nodup condition, already required by legal sources.
Retained remains arbitrary on both sides; no equality to s.retained is assumed.
Cached source Booleans occur only on this rational specialization's RHS. -/
theorem source_cell_iff {g : Data} {N : ℕ} (s : Schema g) (p : Cuts g)
    (F : Affine N g.weighted_edges.length) (retained : Fin (sourceKeys s.rawFrame).length → Bool)
    (q : Fin N → ℚ)
    (hi : F.evalReal (SourceFingerprintCells.realPoint q) = capacity g) (hnd : NoParallel g) :
    Motzkin.RealSolution (cell s p F retained) (SourceFingerprintCells.realPoint q) ↔
      Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
        (query g g.boundaries) p) (capacity g) ∧
      Motzkin.RealSolution s.branch (actualRealPoint g) ∧
      Motzkin.RealSolution (NormalizedSourceCells.cell s.rawMap s.rawFrame retained) (actualRealPoint g) ∧
      s.Selectors ∧ s.postcheck (sourceOutput s retained) := by
  have hi' : F.evalReal (SourceFingerprintCells.realPoint q) = actualRealPoint g := hi
  rw [rows_iff,hi']
  constructor
  · rintro ⟨⟨hb,hn,hc⟩,ht,hp,hcount⟩
    have hc' : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
        (query g g.boundaries) p) (F.evalReal (SourceFingerprintCells.realPoint q)) := by
      rw [hi']
      exact hc
    exact ⟨hc,hb,hn,(source_selectors_iff s p F q hi hnd hc' hb).mp ⟨ht,hp⟩,
      (source_postcheck_iff s retained).mpr hcount⟩
  · rintro ⟨hc,hb,hn,hsel,hpost⟩
    have hc' : Motzkin.RealSolution (ActiveCutCells.cell (graph g) (boundary g)
        (query g g.boundaries) p) (F.evalReal (SourceFingerprintCells.realPoint q)) := by
      rw [hi]
      exact hc
    obtain ⟨ht,hp⟩ := (source_selectors_iff s p F q hi hnd hc' hb).mpr hsel
    exact ⟨⟨hb,hn,hc⟩,ht,hp,(source_postcheck_iff s retained).mp hpost⟩

/-- Earn the ACTUAL original source dispatcher return, its exact selected
retention mask and postcheck. This is rational runtime specialization, separate
from cell_iff's arbitrary-real semantics. No admission/native-output equality
is inferred from this eligibility leaf alone. -/
theorem source_execution {g : Data} {N : ℕ} (s : Schema g) (p : Cuts g)
    (F : Affine N g.weighted_edges.length) (retained : Fin (sourceKeys s.rawFrame).length → Bool)
    (q : Fin N → ℚ)
    (hi : F.evalReal (SourceFingerprintCells.realPoint q) = capacity g) (hnd : NoParallel g)
    (hc : Motzkin.RealSolution (cell s p F retained) (SourceFingerprintCells.realPoint q)) :
    retained = s.retained ∧ s.Selectors ∧ s.postcheck (sourceOutput s retained) ∧
      FreshEquivariantGenerators.execute? g s.move = some (sourceOutput s retained) := by
  obtain ⟨_,hb,hn,hsel,hpost⟩ := (source_cell_iff s p F retained q hi hnd).mp hc
  have hnorm := (NormalizedSourceCells.source_cell_iff s.rawMap s.rawFrame retained (actualWeights g)).mp hn
  have hr : retained = s.retained := hnorm.1
  have heq : sourceOutput s retained = s.normalizedData := by
    rw [hr]
    rfl
  have hp : s.postcheck s.normalizedData := heq ▸ hpost
  refine ⟨hr,hsel,hpost,?_⟩
  rw [heq]
  exact s.execute_normalizedData hsel hb hnorm.2 hp

end SixBirdsQGGR.Moves.UniformSchemaEligibility
