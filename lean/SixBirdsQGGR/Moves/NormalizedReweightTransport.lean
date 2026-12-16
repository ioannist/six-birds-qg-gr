import SixBirdsQGGR.Moves.SchemaReweightTransport
import SixBirdsQGGR.Moves.NormalizedSourceCells

/-!
P4363 SOURCE ONLY. Original T7.COVERAGE: chosen-mask grouping/normalization
transport across capacity-reweighted snapshots of the same ordered topology.

All grouping, sign cells and output constructors are the actual existing
NormalizedSourceCells definitions. A retained mask is EXPLICIT DATA; it is
transported along an earned key-count equality. No claim is made that either
snapshot's nominal source-derived Schema.retained equals this mask.

Nominal w : Occurrence g -> Q and every real input vector are independent.
No selector/admission, native/cut, arbitrary renaming, whole-word enumeration or
full-coverage law is assumed or claimed. No compiler/lake/object/axiom audit,
review or delegation was performed. Root owns the pending parent compilation.
-/
noncomputable section
open scoped Classical
namespace SixBirdsQGGR.Moves.NormalizedReweightTransport
open SourceGraphDecoding FixedInverseTemplates FreshAffineSchema
open AffineWordCells ConcreteAffineMoves TemplateSizeCaps
open SchemaReweightTransport

/-- h goes from the TARGET count to the SOURCE count. -/
def maskCast {a b : ℕ} (h : b = a) (mask : Fin a → Bool) : Fin b → Bool :=
  fun j => mask (Fin.cast h j)

theorem maskCast_at_key {a b : ℕ} (h : b = a) (mask : Fin a → Bool) (i : Fin a) :
    maskCast h mask (Fin.cast h.symm i) = mask i := rfl

theorem kept_length_cast {a b : ℕ} (h : b = a) (mask : Fin a → Bool) :
    (kept (maskCast h mask)).length = (kept mask).length := by
  cases h
  rfl

/-- Exact filtered-key order, including the empty and all-false masks. -/
theorem kept_get_cast {a b : ℕ} (h : b = a) (mask : Fin a → Bool)
    (i : Fin (kept mask).length) :
    (kept (maskCast h mask)).get (Fin.cast (kept_length_cast h mask).symm i) =
      Fin.cast h.symm ((kept mask).get i) := by
  cases h
  rfl

theorem list_get_cast {α : Type*} {xs ys : List α} (h : ys = xs) (i : Fin xs.length) :
    ys.get (Fin.cast (congrArg List.length h).symm i) = xs.get i := by
  cases h
  rfl

def keys {n : ℕ} (P : Raw n) : List (String × String) := sourceKeys P.frame

/-- Full grouping on the actual complete sorted/deduplicated source-key list. -/
def group {n : ℕ} (P : Raw n) : Raw n :=
  ⟨(keys P).length,
   ⟨fun j => ((keys P).get j).1, fun j => ((keys P).get j).2⟩,
   NormalizedSourceCells.groupMap P.map P.frame⟩

/-- Actual chosen-mask outputMap/outputFrame, with no proof fields. -/
def normalize {n : ℕ} (P : Raw n) (mask : Fin (keys P).length → Bool) : Raw n :=
  ⟨(kept mask).length, NormalizedSourceCells.outputFrame P.frame mask,
    NormalizedSourceCells.outputMap P.map P.frame mask⟩

theorem keys_eq {n : ℕ} {P Q : Raw n} (h : Q = P) : keys Q = keys P :=
  congrArg keys h

theorem group_castInput {n m : ℕ} (e : n = m) (P : Raw n) :
    group (Raw.castInput e P) = Raw.castInput e (group P) := by
  cases e
  rfl

theorem normalize_castInput {n m : ℕ} (e : n = m) (P : Raw n)
    (mask : Fin (keys P).length → Bool) :
    normalize (Raw.castInput e P) mask = Raw.castInput e (normalize P mask) := by
  cases e
  rfl

theorem normalize_eq {n : ℕ} {P Q : Raw n} (h : Q = P)
    (mask : Fin (keys P).length → Bool) :
    normalize Q (maskCast (congrArg (fun R : Raw n => (keys R).length) h) mask) =
      normalize P mask := by
  cases h
  rfl

theorem sign_eq {n : ℕ} {P Q : Raw n} (h : Q = P)
    (mask : Fin (keys P).length → Bool) (x : Fin n → ℝ) :
    Motzkin.RealSolution (NormalizedSourceCells.signCell Q.map Q.frame
      (maskCast (congrArg (fun R : Raw n => (keys R).length) h) mask)) x ↔
    Motzkin.RealSolution (NormalizedSourceCells.signCell P.map P.frame mask) x := by
  cases h
  rfl

theorem cell_eq {n : ℕ} {P Q : Raw n} (h : Q = P)
    (mask : Fin (keys P).length → Bool) (x : Fin n → ℝ) :
    Motzkin.RealSolution (NormalizedSourceCells.cell Q.map Q.frame
      (maskCast (congrArg (fun R : Raw n => (keys R).length) h) mask)) x ↔
    Motzkin.RealSolution (NormalizedSourceCells.cell P.map P.frame mask) x := by
  cases h
  rfl

theorem sign_castInput {n m : ℕ} (e : n = m) (P : Raw n)
    (mask : Fin (keys P).length → Bool) (x : Fin n → ℝ) :
    Motzkin.RealSolution (NormalizedSourceCells.signCell (inputCast e P.map) P.frame mask)
      (vectorCast e x) ↔
    Motzkin.RealSolution (NormalizedSourceCells.signCell P.map P.frame mask) x := by
  cases e
  rfl

theorem cell_castInput {n m : ℕ} (e : n = m) (P : Raw n)
    (mask : Fin (keys P).length → Bool) (x : Fin n → ℝ) :
    Motzkin.RealSolution (NormalizedSourceCells.cell (inputCast e P.map) P.frame mask)
      (vectorCast e x) ↔
    Motzkin.RealSolution (NormalizedSourceCells.cell P.map P.frame mask) x := by
  cases e
  rfl

/-- Exact list equality, stronger than an unordered pair-key correspondence. -/
theorem schema_keys_eq (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    sourceKeys (transport g w s).rawFrame = sourceKeys s.rawFrame :=
  keys_eq (sourceRaw_transport g w s)

theorem schema_keyCount_eq (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    (sourceKeys (transport g w s).rawFrame).length = (sourceKeys s.rawFrame).length :=
  congrArg List.length (schema_keys_eq g w s)

def keyEquiv (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    Fin (sourceKeys s.rawFrame).length ≃ Fin (sourceKeys (transport g w s).rawFrame).length :=
  finCongr (schema_keyCount_eq g w s).symm

theorem keyEquiv_val (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (j : Fin (sourceKeys s.rawFrame).length) : (keyEquiv g w s j).val = j.val := rfl

theorem schema_key_get (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (j : Fin (sourceKeys s.rawFrame).length) :
    (sourceKeys (transport g w s).rawFrame).get (keyEquiv g w s j) =
      (sourceKeys s.rawFrame).get j :=
  list_get_cast (schema_keys_eq g w s) j

def chosenMask (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) :
    Fin (sourceKeys (transport g w s).rawFrame).length → Bool :=
  maskCast (schema_keyCount_eq g w s) mask

theorem chosenMask_at_key (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool)
    (j : Fin (sourceKeys s.rawFrame).length) : chosenMask g w s mask (keyEquiv g w s j) = mask j :=
  maskCast_at_key (schema_keyCount_eq g w s) mask j

theorem schema_group_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g) :
    group (sourceRaw (transport g w s)) =
      Raw.castInput (edgeCount_eq g w) (group (sourceRaw s)) := by
  exact (congrArg group (sourceRaw_transport g w s)).trans
    (group_castInput (edgeCount_eq g w) (sourceRaw s))

theorem groupMap_evalReal_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (x : Occurrence g → ℝ) (j : Fin (sourceKeys s.rawFrame).length) :
    (NormalizedSourceCells.groupMap (transport g w s).rawMap (transport g w s).rawFrame).evalReal
      (realTransport g w x) (keyEquiv g w s j) =
    (NormalizedSourceCells.groupMap s.rawMap s.rawFrame).evalReal x j := by
  exact (Raw.eq_eval (schema_group_transport g w s) (realTransport g w x) j).trans
    (inputCast_eval (edgeCount_eq g w) (group (sourceRaw s)).map x j)

/-- Full actual normalized package equality for an explicitly chosen mask.
No use is made of either snapshot's source-derived retained mask. -/
theorem schema_normalized_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) :
    normalize (sourceRaw (transport g w s)) (chosenMask g w s mask) =
      Raw.castInput (edgeCount_eq g w) (normalize (sourceRaw s) mask) := by
  exact (normalize_eq (sourceRaw_transport g w s) mask).trans
    (normalize_castInput (edgeCount_eq g w) (sourceRaw s) mask)

theorem chosen_keptCount_eq (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) :
    (kept (chosenMask g w s mask)).length = (kept mask).length :=
  kept_length_cast (schema_keyCount_eq g w s) mask

def normalizedOutputEquiv (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) :
    Fin (kept mask).length ≃ Fin (kept (chosenMask g w s mask)).length :=
  finCongr (chosen_keptCount_eq g w s mask).symm

theorem normalizedOutputEquiv_val (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) (i : Fin (kept mask).length) :
    (normalizedOutputEquiv g w s mask i).val = i.val := rfl

theorem chosen_kept_get (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) (i : Fin (kept mask).length) :
    (kept (chosenMask g w s mask)).get (normalizedOutputEquiv g w s mask i) =
      keyEquiv g w s ((kept mask).get i) :=
  kept_get_cast (schema_keyCount_eq g w s) mask i

theorem outputFrame_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) (i : Fin (kept mask).length) :
    (NormalizedSourceCells.outputFrame (transport g w s).rawFrame (chosenMask g w s mask)).left
      (normalizedOutputEquiv g w s mask i) = (NormalizedSourceCells.outputFrame s.rawFrame mask).left i ∧
    (NormalizedSourceCells.outputFrame (transport g w s).rawFrame (chosenMask g w s mask)).right
      (normalizedOutputEquiv g w s mask i) = (NormalizedSourceCells.outputFrame s.rawFrame mask).right i := by
  exact ⟨Raw.eq_left (schema_normalized_transport g w s mask) i,
    Raw.eq_right (schema_normalized_transport g w s mask) i⟩

theorem outputMap_evalReal_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) (x : Occurrence g → ℝ)
    (i : Fin (kept mask).length) :
    (NormalizedSourceCells.outputMap (transport g w s).rawMap (transport g w s).rawFrame
      (chosenMask g w s mask)).evalReal (realTransport g w x) (normalizedOutputEquiv g w s mask i) =
    (NormalizedSourceCells.outputMap s.rawMap s.rawFrame mask).evalReal x i := by
  exact (Raw.eq_eval (schema_normalized_transport g w s mask) (realTransport g w x) i).trans
    (inputCast_eval (edgeCount_eq g w) (normalize (sourceRaw s) mask).map x i)

/-- Arbitrary-real sign-pattern semantics at corresponding capacity vectors. -/
theorem signCell_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (NormalizedSourceCells.signCell (transport g w s).rawMap
      (transport g w s).rawFrame (chosenMask g w s mask)) (realTransport g w x) ↔
    Motzkin.RealSolution (NormalizedSourceCells.signCell s.rawMap s.rawFrame mask) x := by
  exact (sign_eq (sourceRaw_transport g w s) mask (realTransport g w x)).trans
    (sign_castInput (edgeCount_eq g w) (sourceRaw s) mask x)

/-- The actual raw-loop gate is preserved along with the sign cell. -/
theorem cell_transport (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (NormalizedSourceCells.cell (transport g w s).rawMap
      (transport g w s).rawFrame (chosenMask g w s mask)) (realTransport g w x) ↔
    Motzkin.RealSolution (NormalizedSourceCells.cell s.rawMap s.rawFrame mask) x := by
  exact (cell_eq (sourceRaw_transport g w s) mask (realTransport g w x)).trans
    (cell_castInput (edgeCount_eq g w) (sourceRaw s) mask x)

/-- Reindex ONLY an affine stage's codomain; the global Fin N carrier stays
literal and unchanged. This is data, not an assumed commuting square. -/
def codomainCast {N n m : ℕ} (e : n = m) (A : Affine N n) : Affine N m where
  coeff := fun j k => A.coeff (Fin.cast e.symm j) k
  bias := fun j => A.bias (Fin.cast e.symm j)

theorem codomainCast_eval {N n m : ℕ} (e : n = m) (A : Affine N n) (x : Fin N → ℝ) :
    (codomainCast e A).evalReal x = vectorCast e (A.evalReal x) := by
  cases e
  rfl

def precompose {N n : ℕ} (P : Raw n) (A : Affine N n) : Raw N :=
  ⟨P.outputs, P.frame, P.map.comp A⟩

theorem precompose_castInput {N n m : ℕ} (e : n = m) (P : Raw n) (A : Affine N n) :
    precompose (Raw.castInput e P) (codomainCast e A) = precompose P A := by
  cases e
  rfl

/-- Same global affine input carrier and SAME global x, with the source-stage
codomain explicitly cast rather than changing any global variable. -/
theorem global_normalized_transport {N : ℕ} (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) (A : Affine N g.weighted_edges.length) :
    precompose (normalize (sourceRaw (transport g w s)) (chosenMask g w s mask))
      (codomainCast (edgeCount_eq g w) A) = precompose (normalize (sourceRaw s) mask) A := by
  exact (congrArg (fun P : Raw (reweight g w).weighted_edges.length =>
    precompose P (codomainCast (edgeCount_eq g w) A))
      (schema_normalized_transport g w s mask)).trans
    (precompose_castInput (edgeCount_eq g w) (normalize (sourceRaw s) mask) A)

theorem global_outputMap_evalReal_transport {N : ℕ} (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) (A : Affine N g.weighted_edges.length)
    (x : Fin N → ℝ) (i : Fin (kept mask).length) :
    ((NormalizedSourceCells.outputMap (transport g w s).rawMap (transport g w s).rawFrame
      (chosenMask g w s mask)).comp (codomainCast (edgeCount_eq g w) A)).evalReal x
        (normalizedOutputEquiv g w s mask i) =
    ((NormalizedSourceCells.outputMap s.rawMap s.rawFrame mask).comp A).evalReal x i :=
  Raw.eq_eval (global_normalized_transport g w s mask A) x i

theorem global_signCell_transport {N : ℕ} (g : Data) (w : Occurrence g → ℚ) (s : Schema g)
    (mask : Fin (sourceKeys s.rawFrame).length → Bool) (A : Affine N g.weighted_edges.length)
    (x : Fin N → ℝ) :
    Motzkin.RealSolution (pullback (codomainCast (edgeCount_eq g w) A)
      (NormalizedSourceCells.signCell (transport g w s).rawMap (transport g w s).rawFrame
        (chosenMask g w s mask))) x ↔
    Motzkin.RealSolution (pullback A (NormalizedSourceCells.signCell s.rawMap s.rawFrame mask)) x := by
  rw [pullback_realSolution_iff, pullback_realSolution_iff, codomainCast_eval]
  exact signCell_transport g w s mask (A.evalReal x)

end SixBirdsQGGR.Moves.NormalizedReweightTransport
