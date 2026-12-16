import SixBirdsQGGR.Moves.PhysicalPathChecker
import SixBirdsQGGR.Certificates.MotzkinRecordEncoding

/-! P4530 SOURCE ONLY / UNQUALIFIED. Four ORIGINAL physical T7 constructors.
CONNECT ends by terminal-fixed WeightedIso, not literal Data equality. A global
invariant preserves BOTH actual generator Spans and structural WeightedIso.
Bounded separation certifies EVERY SAME original fixed-pair query r.cell and
uses P4524 physical coverage. Query-census native execution is not claimed. -/
noncomputable section
open scoped Classical
namespace SixBirdsQGGR.Moves.PhysicalBoundedDecision
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
namespace P
export SpanWordCoverage (SpanPath)
end P
attribute [local instance 2000] SpanWordCoverage.spanQuiver
universe u

/-- Supplied LOCAL physical preservation, never a global no-path field.
In particular name/family metadata alone cannot be a physical invariant. -/
structure LocalInvariant (α : Type u) where
  readout : Data → α
  spans : ∀ {a b : Data},FreshEquivariantGenerators.Span a b → readout a=readout b
  isomorphisms : ∀ {a b : Data},WeightedIso a b → readout a=readout b

def PhysicalConnection (g h : Data) : Prop :=
  ∃ (k : Data) (p : P.SpanPath g k),Nonempty (WeightedIso k h)

theorem path_readout {α : Type u} (I : LocalInvariant α) {g k : Data} (p : P.SpanPath g k) :
    I.readout g=I.readout k := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change (FreshEquivariantGenerators.Span b c ⊕ FreshEquivariantGenerators.Span c b) at e
    cases e with
    | inl f => exact ih.trans (I.spans f)
    | inr f => exact ih.trans (I.spans f).symm

theorem invariant_separates {α : Type u} (I : LocalInvariant α) {g h : Data}
    (different : I.readout g≠I.readout h) : ¬ PhysicalConnection g h := by
  rintro ⟨k,p,⟨i⟩⟩
  exact different ((path_readout I p).trans (I.isomorphisms i))

/-- Ordered terminal labels are a correctly scoped physical local invariant. -/
def boundaryInvariant : LocalInvariant (List String) :=
  ⟨Data.boundaries,fun {_ _} f => f.labels,fun {_ _} i => i.ordered_labels⟩

theorem distinct_boundaries_separate {g h : Data} (different : g.boundaries≠h.boundaries) :
    ¬ PhysicalConnection g h := invariant_separates boundaryInvariant different

abbrev QueryCell (g h : Data) (K V E : ℕ) := ↥(BoundedCoverageQuery.queryCells g h K V E)

/-- Data for every ACTUAL endpoint-filtered, capacity-pinned query package.
No alternative cell or assumed infeasibility proof is a data field. -/
structure AllCellMultipliers (g h : Data) (K V E : ℕ) where
  weights : (r : QueryCell g h K V E) → Motzkin.Multipliers r.val.weak r.val.strict r.val.equal

/-- Finite traversal relative to the accepted mathematical query census. It
checks encode of THAT exact original indexed cell, including its dimensions. -/
def allCellsCheck {g h : Data} {K V E : ℕ} (B : AllCellMultipliers g h K V E) : Bool :=
  (Finset.univ : Finset (QueryCell g h K V E)).toList.all (fun r =>
    Certificate.MotzkinRecord.accepts (Certificate.MotzkinRecordEncoding.encode r.val.cell (B.weights r)))

theorem allCellsCheck_iff {g h : Data} {K V E : ℕ} (B : AllCellMultipliers g h K V E) :
    allCellsCheck B=true ↔ ∀ r : QueryCell g h K V E,
      Certificate.MotzkinRecord.accepts (Certificate.MotzkinRecordEncoding.encode r.val.cell (B.weights r))=true := by
  simp [allCellsCheck,List.all_eq_true]

/-- This is the legal physical path domain covered by P4524: initial and final
requested legality are separate premises; every chronological graph is Valid;
actual Span uniqueness supplies the remaining stage uniqueness. -/
def BoundedSeparation (g h : Data) (K V E : ℕ) : Prop :=
  ¬ ∃ (k : Data) (p : P.SpanPath g k),Nonempty (WeightedIso k h) ∧
    (∀ v∈p.vertices,GraphAcceptance.Valid v) ∧ PhysicalPathChecker.WithinBounds p K V E

theorem checked_bounded_separation {g h : Data} (K V E : ℕ)
    (hg : LegalSymmetricWords.legalB g=true) (hh : LegalSymmetricWords.legalB h=true)
    (B : AllCellMultipliers g h K V E) (hc : allCellsCheck B=true) :
    BoundedSeparation g h K V E := by
  exact SpanWordCoverage.checked_query_certificates_exclude_span_paths hg hh K V E
    (fun r hr => B.weights ⟨r,hr⟩) (fun r hr => (allCellsCheck_iff B).mp hc ⟨r,hr⟩)

inductive Tag where
  | CONNECT | SEPARATE | SEPARATE_WITHIN_BOUNDS | UNRESOLVED
  deriving DecidableEq, Repr

/-- Rational CONNECT is explicitly checked against its declared bounds. Other
runs may use different bounds. UNRESOLVED carries a reason, without a claim. -/
inductive Decision (g h : Data) : Type (u+1) where
  | CONNECT (K V E : ℕ) (record : PathChecker.Record)
      (checked : PhysicalPathChecker.boundedCheck g h record K V E=true)
  | SEPARATE {α : Type u} (invariant : LocalInvariant α)
      (different : invariant.readout g≠invariant.readout h)
  | SEPARATE_WITHIN_BOUNDS (K V E : ℕ)
      (initialLegal : LegalSymmetricWords.legalB g=true) (targetLegal : LegalSymmetricWords.legalB h=true)
      (multipliers : AllCellMultipliers g h K V E) (checked : allCellsCheck multipliers=true)
  | UNRESOLVED (reason : String)

def Decision.tag {g h : Data} : Decision g h → Tag
  | .CONNECT _ _ _ _ _ => .CONNECT
  | .SEPARATE _ _ => .SEPARATE
  | .SEPARATE_WITHIN_BOUNDS _ _ _ _ _ _ _ => .SEPARATE_WITHIN_BOUNDS
  | .UNRESOLVED _ => .UNRESOLVED

def Sound {g h : Data} : Decision g h → Prop
  | .CONNECT K V E r _ => PhysicalPathChecker.BoundedConnectedBy g h r K V E
  | .SEPARATE _ _ => ¬ PhysicalConnection g h
  | .SEPARATE_WITHIN_BOUNDS K V E _ _ _ _ => BoundedSeparation g h K V E
  | .UNRESOLVED _ => True

theorem sound {g h : Data} (d : Decision g h) : Sound d := by
  cases d with
  | CONNECT K V E r hc => exact PhysicalPathChecker.bounded_checked_path hc
  | SEPARATE I hne => exact invariant_separates I hne
  | SEPARATE_WITHIN_BOUNDS K V E hg hh B hc => exact checked_bounded_separation K V E hg hh B hc
  | UNRESOLVED reason => trivial

/-- Genuine physical global separation contradicts ANY successful physical
record check, independently of its length or declared resource context. -/
theorem global_rejects_checked_connect {g h : Data} {α : Type u} (I : LocalInvariant α)
    (different : I.readout g≠I.readout h) (r : PathChecker.Record)
    (hc : PhysicalPathChecker.check g h r=true) : False := by
  obtain ⟨p,hi,_⟩ := PhysicalPathChecker.checked_path hc
  exact invariant_separates I different ⟨PathChecker.endpoint g r.steps,p,hi⟩

/-- Bounded separation contradicts only records fitting THOSE SAME independent
bounds; physical paths outside them can remain connected. -/
theorem bounded_excludes_checked_record {g h : Data} (K V E : ℕ)
    (hg : LegalSymmetricWords.legalB g=true) (hh : LegalSymmetricWords.legalB h=true)
    (B : AllCellMultipliers g h K V E) (hb : allCellsCheck B=true)
    (r : PathChecker.Record) (hc : PhysicalPathChecker.check g h r=true) :
    ¬ (r.steps.length≤K ∧ ∀ v∈PathChecker.vertices g r,
      (GraphAcceptance.nodes v).length≤V ∧ v.weighted_edges.length≤E) := by
  rintro ⟨hd,hcaps⟩
  obtain ⟨p,hi,hl,hv,_,_,hlegal,_⟩ := PhysicalPathChecker.checked_path hc
  apply checked_bounded_separation K V E hg hh B hb
  refine ⟨PathChecker.endpoint g r.steps,p,hi,?_,?_,?_⟩
  · intro v hm
    exact LegalSymmetricWords.legal_valid v (hlegal v hm)
  · simpa only [hl] using hd
  · simpa only [hv] using hcaps

end SixBirdsQGGR.Moves.PhysicalBoundedDecision
