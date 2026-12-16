import Lean
import Lean.Util.CollectAxioms

/-! P6015, original V2.V.REPORT. General ordered reporting law over EVERY
frozen semantics; no physical certificate or model coverage is supplied.
The three Fable source bodies below are unchanged apart from own imports.
ROOT adds the executable result with labels and all secondary flags. -/
set_option maxHeartbeats 200000
set_option maxRecDepth 1000

/-!
FABLE P6010 SOURCE (core Lean only; no Mathlib, no project import).

Original rows addressed: V2.V.REPORT, and the generic (model-independent) halves of
V2.V.SEMANTICS and V2.V.COVERAGE. Frozen text: FINAL_PROPOSAL.md §2.2 (line 130) and §6.2.

Everything a Stage-4 row freezes before evaluation is a FIELD of `Semantics`; nothing
below reads a desired label. `Supported` is existential membership, `Covered` is
coverage of compatible models by label predicates; they are different statements and
the two-model control at the end separates them.
-/
set_option autoImplicit false

namespace SixBirdsQGGR.Verdict

inductive Label where
  | join | shadowQ | shadowG | foreclosure
  deriving DecidableEq, Repr

inductive Reason where
  | inconsistentRow | noContact | unclassifiedModel | multipleLabels
  | missingObservation | uncheckedHypothesis
  deriving DecidableEq, Repr

inductive Report where
  | undetermined (reason : Reason)
  | conclusive (label : Label)
  deriving DecidableEq, Repr

/-- Priority of the ordered primary report; `conclusive` is last. -/
def Reason.rank : Reason → Nat
  | .inconsistentRow => 0
  | .noContact => 1
  | .unclassifiedModel => 2
  | .multipleLabels => 3
  | .missingObservation => 4
  | .uncheckedHypothesis => 5

/-- All data frozen for the rows BEFORE any row is evaluated. -/
structure Semantics (Row Model : Type) where
  /-- frozen admissible model class `M_r` -/
  admitted : Row → Model → Prop
  /-- row-specific independently audited hypothesis bundle `H_r` -/
  hypotheses : Row → Model → Prop
  /-- observation relation `ObsCompatible(m,r)` -/
  obsCompatible : Model → Row → Prop
  /-- semantic certificate predicate `P_ℓ`, relative to the row's comparator triple -/
  certificate : Row → Label → Model → Prop
  /-- the row requires interacting mediated refinements -/
  requiresInteracting : Row → Prop
  /-- independently classified product/null-interaction description -/
  nullDescription : Row → Model → Prop
  /-- a relevant observation of the row is `?` -/
  missingRelevant : Row → Prop
  /-- a declared hypothesis or observation-to-certificate adequacy guard is unchecked -/
  uncheckedGuard : Row → Prop

namespace Semantics
variable {Row Model : Type} (S : Semantics Row Model)

/-- `m ∈ B_r`. -/
def Compatible (r : Row) (m : Model) : Prop :=
  S.admitted r m ∧ S.hypotheses r m ∧ S.obsCompatible m r

/-- `ℓ ∈ V(r)`: existential membership. -/
def Supported (r : Row) (ℓ : Label) : Prop :=
  ∃ m, S.Compatible r m ∧ S.certificate r ℓ m

def RowNonempty (r : Row) : Prop := ∃ m, S.Compatible r m

def NullCompatible (r : Row) : Prop :=
  S.requiresInteracting r ∧ ∃ m, S.Compatible r m ∧ S.nullDescription r m

/-- Semantic-label coverage of `B_r`: a statement about MODELS, not about labels. -/
def Covered (r : Row) : Prop :=
  ∀ m, S.Compatible r m → ∃ ℓ, S.certificate r ℓ m

def UniqueLabel (r : Row) (ℓ : Label) : Prop := ∀ k, S.Supported r k ↔ k = ℓ

def Singleton (r : Row) : Prop := ∃ ℓ, S.UniqueLabel r ℓ

/-- The single ordered primary report, as mutually exclusive branch conditions. -/
def Primary (r : Row) : Report → Prop
  | .undetermined .inconsistentRow => ¬ S.RowNonempty r
  | .undetermined .noContact => S.RowNonempty r ∧ S.NullCompatible r
  | .undetermined .unclassifiedModel =>
      S.RowNonempty r ∧ ¬ S.NullCompatible r ∧ ¬ S.Covered r
  | .undetermined .multipleLabels =>
      S.RowNonempty r ∧ ¬ S.NullCompatible r ∧ S.Covered r ∧ ¬ S.Singleton r
  | .undetermined .missingObservation =>
      S.RowNonempty r ∧ ¬ S.NullCompatible r ∧ S.Covered r ∧ S.Singleton r ∧
        S.missingRelevant r
  | .undetermined .uncheckedHypothesis =>
      S.RowNonempty r ∧ ¬ S.NullCompatible r ∧ S.Covered r ∧ S.Singleton r ∧
        ¬ S.missingRelevant r ∧ S.uncheckedGuard r
  | .conclusive ℓ =>
      S.RowNonempty r ∧ ¬ S.NullCompatible r ∧ S.Covered r ∧ S.UniqueLabel r ℓ ∧
        ¬ S.missingRelevant r ∧ ¬ S.uncheckedGuard r

/-! ### Existential soundness (both directions) and the nonemptiness lemma -/

theorem supported_iff (r : Row) (ℓ : Label) :
    S.Supported r ℓ ↔ ∃ m, S.Compatible r m ∧ S.certificate r ℓ m := Iff.rfl

theorem compatible_certified_supports {r : Row} {ℓ : Label} {m : Model}
    (hm : S.Compatible r m) (hc : S.certificate r ℓ m) : S.Supported r ℓ := ⟨m, hm, hc⟩

theorem nullCompatible_nonempty {r : Row} (h : S.NullCompatible r) : S.RowNonempty r :=
  let ⟨m, hm, _⟩ := h.2
  ⟨m, hm⟩

/-- Under nonemptiness and coverage `V(r)` is nonempty. -/
theorem supported_of_nonempty_covered {r : Row} (hne : S.RowNonempty r)
    (hcov : S.Covered r) : ∃ ℓ, S.Supported r ℓ :=
  let ⟨m, hm⟩ := hne
  let ⟨ℓ, hℓ⟩ := hcov m hm
  ⟨ℓ, m, hm, hℓ⟩

theorem uniqueLabel_supported {r : Row} {ℓ : Label} (h : S.UniqueLabel r ℓ) :
    S.Supported r ℓ := (h ℓ).mpr rfl

theorem uniqueLabel_unique {r : Row} {ℓ k : Label} (h : S.UniqueLabel r ℓ)
    (h' : S.UniqueLabel r k) : ℓ = k := (h' ℓ).mp (S.uniqueLabel_supported h)

/-! ### Totality, exclusivity, order -/

open Classical in
theorem primary_total (r : Row) : ∃ ρ, S.Primary r ρ := by
  by_cases hne : S.RowNonempty r
  · by_cases hnull : S.NullCompatible r
    · exact ⟨.undetermined .noContact, hne, hnull⟩
    · by_cases hcov : S.Covered r
      · by_cases hs : S.Singleton r
        · by_cases hm : S.missingRelevant r
          · exact ⟨.undetermined .missingObservation, hne, hnull, hcov, hs, hm⟩
          · by_cases hu : S.uncheckedGuard r
            · exact ⟨.undetermined .uncheckedHypothesis, hne, hnull, hcov, hs, hm, hu⟩
            · exact hs.elim (fun ℓ hℓ => ⟨.conclusive ℓ, hne, hnull, hcov, hℓ, hm, hu⟩)
        · exact ⟨.undetermined .multipleLabels, hne, hnull, hcov, hs⟩
      · exact ⟨.undetermined .unclassifiedModel, hne, hnull, hcov⟩
  · exact ⟨.undetermined .inconsistentRow, hne⟩

/-- The six guards read by the rule, with their priority. -/
structure Guards (r : Row) : Prop where
  nonempty : S.RowNonempty r
  notNull : ¬ S.NullCompatible r
  covered : S.Covered r
  singleton : S.Singleton r
  observed : ¬ S.missingRelevant r
  checked : ¬ S.uncheckedGuard r

/-- Conclusive reporting is EQUIVALENT to all guards. -/
theorem conclusive_iff_guards (r : Row) :
    (∃ ℓ, S.Primary r (.conclusive ℓ)) ↔ S.Guards r := by
  constructor
  · intro ⟨ℓ, hne, hnull, hcov, hℓ, hm, hu⟩
    exact ⟨hne, hnull, hcov, ⟨ℓ, hℓ⟩, hm, hu⟩
  · intro ⟨hne, hnull, hcov, hs, hm, hu⟩
    exact hs.elim (fun ℓ hℓ => ⟨ℓ, hne, hnull, hcov, hℓ, hm, hu⟩)

/-- A conclusive label always carries an existence witness in `B_r`. -/
theorem conclusive_has_witness {r : Row} {ℓ : Label} (h : S.Primary r (.conclusive ℓ)) :
    ∃ m, S.Compatible r m ∧ S.certificate r ℓ m :=
  S.uniqueLabel_supported h.2.2.2.1

/-- First failing guard of an undetermined report, in priority order. -/
def FirstFailure (r : Row) : Reason → Prop
  | .inconsistentRow => ¬ S.RowNonempty r
  | .noContact => S.NullCompatible r
  | .unclassifiedModel => ¬ S.Covered r
  | .multipleLabels => ¬ S.Singleton r
  | .missingObservation => S.missingRelevant r
  | .uncheckedHypothesis => S.uncheckedGuard r

/-- Secondary diagnostic flags: every raw failure is retained, whatever the primary. -/
def SecondaryFlag (r : Row) (a : Reason) : Prop := S.FirstFailure r a

theorem primary_reason_flagged {r : Row} {a : Reason}
    (h : S.Primary r (.undetermined a)) : S.SecondaryFlag r a := by
  cases a
  · exact h
  · exact h.2
  · exact h.2.2
  · exact h.2.2.2
  · exact h.2.2.2.2
  · exact h.2.2.2.2.2

theorem primary_unique {r : Row} {ρ τ : Report} (h : S.Primary r ρ) (k : S.Primary r τ) :
    ρ = τ := by
  cases ρ with
  | undetermined a =>
    cases τ with
    | undetermined b =>
      cases a <;> cases b <;> first
        | rfl
        | exact absurd k.1 h
        | exact absurd h.1 k
        | exact absurd h.2 k.2.1
        | exact absurd k.2 h.2.1
        | exact absurd k.2.2.1 h.2.2
        | exact absurd h.2.2.1 k.2.2
        | exact absurd k.2.2.2.1 h.2.2.2
        | exact absurd h.2.2.2.1 k.2.2.2
        | exact absurd h.2.2.2.2 k.2.2.2.2.1
        | exact absurd k.2.2.2.2 h.2.2.2.2.1
    | conclusive ℓ =>
      cases a
      · exact absurd k.1 h
      · exact absurd h.2 k.2.1
      · exact absurd k.2.2.1 h.2.2
      · exact absurd ⟨ℓ, k.2.2.2.1⟩ h.2.2.2
      · exact absurd h.2.2.2.2 k.2.2.2.2.1
      · exact absurd h.2.2.2.2.2 k.2.2.2.2.2
  | conclusive ℓ =>
    cases τ with
    | undetermined b =>
      cases b
      · exact absurd h.1 k
      · exact absurd k.2 h.2.1
      · exact absurd h.2.2.1 k.2.2
      · exact absurd ⟨ℓ, h.2.2.2.1⟩ k.2.2.2
      · exact absurd k.2.2.2.2 h.2.2.2.2.1
      · exact absurd k.2.2.2.2.2 h.2.2.2.2.2
    | conclusive j =>
      exact congrArg Report.conclusive (S.uniqueLabel_unique h.2.2.2.1 k.2.2.2.1)

/-- TOTAL and EXCLUSIVE: every row has exactly one primary report. -/
theorem primary_existsUnique (r : Row) :
    ∃ ρ, S.Primary r ρ ∧ ∀ τ, S.Primary r τ → τ = ρ :=
  let ⟨ρ, hρ⟩ := S.primary_total r
  ⟨ρ, hρ, fun _ hτ => S.primary_unique hτ hρ⟩

/-- The reporting FUNCTION of the frozen semantics. -/
noncomputable def report (r : Row) : Report := Classical.choose (S.primary_total r)

theorem report_primary (r : Row) : S.Primary r (S.report r) :=
  Classical.choose_spec (S.primary_total r)

theorem report_eq_iff (r : Row) (ρ : Report) : S.report r = ρ ↔ S.Primary r ρ :=
  ⟨fun h => h ▸ S.report_primary r, fun h => S.primary_unique (S.report_primary r) h⟩

/-- ORDER: an undetermined primary reason is the first failing guard: no guard of
strictly higher priority fails. -/
theorem primary_is_first_failure {r : Row} {a b : Reason}
    (h : S.Primary r (.undetermined a)) (hb : b.rank < a.rank) : ¬ S.FirstFailure r b := by
  cases a <;> cases b <;> first
    | exact absurd hb (by decide)
    | exact fun k => k h.1
    | exact h.2.1
    | exact fun k => k h.2.2.1
    | exact fun k => k h.2.2.2.1
    | exact h.2.2.2.2.1

/-- Each undetermined reason is reported exactly when it is the first failure. -/
theorem primary_undetermined_iff (r : Row) (a : Reason) :
    S.Primary r (.undetermined a) ↔
      S.FirstFailure r a ∧ ∀ b : Reason, b.rank < a.rank → ¬ S.FirstFailure r b := by
  constructor
  · intro h
    exact ⟨S.primary_reason_flagged h, fun b hb => S.primary_is_first_failure h hb⟩
  · intro ⟨hf, hall⟩
    have ne0 : Reason.rank .inconsistentRow < a.rank → S.RowNonempty r :=
      fun hb => Classical.byContradiction (fun hn => hall .inconsistentRow hb hn)
    cases a
    · exact hf
    · exact ⟨ne0 (by decide), hf⟩
    · exact ⟨ne0 (by decide), hall .noContact (by decide), hf⟩
    · exact ⟨ne0 (by decide), hall .noContact (by decide),
        Classical.byContradiction (hall .unclassifiedModel (by decide)), hf⟩
    · exact ⟨ne0 (by decide), hall .noContact (by decide),
        Classical.byContradiction (hall .unclassifiedModel (by decide)),
        Classical.byContradiction (hall .multipleLabels (by decide)), hf⟩
    · exact ⟨ne0 (by decide), hall .noContact (by decide),
        Classical.byContradiction (hall .unclassifiedModel (by decide)),
        Classical.byContradiction (hall .multipleLabels (by decide)),
        hall .missingObservation (by decide), hf⟩

end Semantics
end SixBirdsQGGR.Verdict



/-!
FABLE P6010 SOURCE (core Lean only). Original rows addressed: V2.V.COVERAGE (finite
table half) and V2.V.REPORT (executable classifier and its soundness bridge).

`classify` is the computable rule of `reviews/round3_codex_checks.py::report_checks`.
`classify_sound` is the missing theorem that script could not supply: whenever a
Boolean summary REFLECTS the frozen semantics of a row, the computed output IS the
semantic primary report. The summary never certifies semantic coverage by itself.
-/
set_option autoImplicit false

namespace SixBirdsQGGR.Verdict

/-- Boolean summary of one row. `labels k = true` means `k ∈ V(r)`. -/
structure Summary where
  nonempty : Bool
  null : Bool
  covered : Bool
  labels : Label → Bool
  missing : Bool
  unchecked : Bool

/-- The unique supported label, if `V(r)` is a singleton. -/
def uniqueOf (f : Label → Bool) : Option Label :=
  match f .join, f .shadowQ, f .shadowG, f .foreclosure with
  | true, false, false, false => some .join
  | false, true, false, false => some .shadowQ
  | false, false, true, false => some .shadowG
  | false, false, false, true => some .foreclosure
  | _, _, _, _ => none

theorem uniqueOf_eq_some_iff (f : Label → Bool) (ℓ : Label) :
    uniqueOf f = some ℓ ↔ ∀ k, f k = true ↔ k = ℓ := by
  unfold uniqueOf
  constructor
  · intro h k
    cases hj : f .join <;> cases hq : f .shadowQ <;> cases hg : f .shadowG <;>
      cases hf : f .foreclosure <;> simp [hj, hq, hg, hf] at h <;> subst h <;>
      cases k <;> simp [hj, hq, hg, hf]
  · intro h
    have hj := h .join
    have hq := h .shadowQ
    have hg := h .shadowG
    have hf := h .foreclosure
    cases ℓ <;> simp at hj hq hg hf <;> simp [hj, hq, hg, hf]

/-- The single total ordered reporting rule, executable. -/
def classify (σ : Summary) : Report :=
  if σ.nonempty = false then .undetermined .inconsistentRow
  else if σ.null = true then .undetermined .noContact
  else if σ.covered = false then .undetermined .unclassifiedModel
  else match uniqueOf σ.labels with
    | none => .undetermined .multipleLabels
    | some ℓ =>
      if σ.missing = true then .undetermined .missingObservation
      else if σ.unchecked = true then .undetermined .uncheckedHypothesis
      else .conclusive ℓ

/-- A summary reflects the frozen semantics of a row. Each field is a separate
obligation of the row's owner; none is implied by the others. -/
structure Reflects {Row Model : Type} (S : Semantics Row Model) (r : Row) (σ : Summary) :
    Prop where
  nonempty : σ.nonempty = true ↔ S.RowNonempty r
  null : σ.null = true ↔ S.NullCompatible r
  covered : σ.covered = true ↔ S.Covered r
  labels : ∀ k, σ.labels k = true ↔ S.Supported r k
  missing : σ.missing = true ↔ S.missingRelevant r
  unchecked : σ.unchecked = true ↔ S.uncheckedGuard r

theorem Reflects.unique_iff {Row Model : Type} {S : Semantics Row Model} {r : Row}
    {σ : Summary} (h : Reflects S r σ) (ℓ : Label) :
    uniqueOf σ.labels = some ℓ ↔ S.UniqueLabel r ℓ := by
  rw [uniqueOf_eq_some_iff]
  constructor
  · intro hu k
    exact (h.labels k).symm.trans (hu k)
  · intro hu k
    exact (h.labels k).trans (hu k)

/-- SOUNDNESS BRIDGE: the executable rule computes the semantic primary report. -/
theorem classify_sound {Row Model : Type} (S : Semantics Row Model) (r : Row)
    (σ : Summary) (h : Reflects S r σ) : S.Primary r (classify σ) := by
  unfold classify
  cases hne : σ.nonempty with
  | false =>
    have : ¬ S.RowNonempty r := fun k => by
      have := h.nonempty.mpr k
      rw [hne] at this
      exact Bool.noConfusion this
    simpa using this
  | true =>
    have ne : S.RowNonempty r := h.nonempty.mp hne
    cases hnull : σ.null with
    | true =>
      have : S.NullCompatible r := h.null.mp hnull
      simpa using ⟨ne, this⟩
    | false =>
      have nn : ¬ S.NullCompatible r := fun k => by
        have := h.null.mpr k
        rw [hnull] at this
        exact Bool.noConfusion this
      cases hcov : σ.covered with
      | false =>
        have nc : ¬ S.Covered r := fun k => by
          have := h.covered.mpr k
          rw [hcov] at this
          exact Bool.noConfusion this
        simpa using ⟨ne, nn, nc⟩
      | true =>
        have cov : S.Covered r := h.covered.mp hcov
        cases hu : uniqueOf σ.labels with
        | none =>
          have ns : ¬ S.Singleton r := fun ⟨ℓ, hℓ⟩ => by
            have := (h.unique_iff ℓ).mpr hℓ
            rw [hu] at this
            cases this
          simpa using ⟨ne, nn, cov, ns⟩
        | some ℓ =>
          have ul : S.UniqueLabel r ℓ := (h.unique_iff ℓ).mp hu
          cases hm : σ.missing with
          | true =>
            have : S.missingRelevant r := h.missing.mp hm
            simpa using ⟨ne, nn, cov, ⟨ℓ, ul⟩, this⟩
          | false =>
            have nm : ¬ S.missingRelevant r := fun k => by
              have := h.missing.mpr k
              rw [hm] at this
              exact Bool.noConfusion this
            cases hc : σ.unchecked with
            | true =>
              have : S.uncheckedGuard r := h.unchecked.mp hc
              simpa using ⟨ne, nn, cov, ⟨ℓ, ul⟩, nm, this⟩
            | false =>
              have nu : ¬ S.uncheckedGuard r := fun k => by
                have := h.unchecked.mpr k
                rw [hc] at this
                exact Bool.noConfusion this
              simpa using ⟨ne, nn, cov, ul, nm, nu⟩

theorem report_eq_classify {Row Model : Type} (S : Semantics Row Model) (r : Row)
    (σ : Summary) (h : Reflects S r σ) : S.report r = classify σ :=
  (S.report_eq_iff r _).mpr (classify_sound S r σ h)

/-- Feasibility of a summary is FORCED by the semantics (the two filters used by the
executed check are theorems, not conventions). -/
theorem Reflects.feasible {Row Model : Type} {S : Semantics Row Model} {r : Row}
    {σ : Summary} (h : Reflects S r σ) :
    (σ.nonempty = false → σ.null = false ∧ σ.covered = true ∧ ∀ k, σ.labels k = false) ∧
    (σ.nonempty = true → σ.covered = true → ∃ k, σ.labels k = true) := by
  constructor
  · intro hne
    have nne : ¬ S.RowNonempty r := fun k => by
      have := h.nonempty.mpr k
      rw [hne] at this
      exact Bool.noConfusion this
    refine ⟨?_, ?_, ?_⟩
    · cases hn : σ.null with
      | false => rfl
      | true => exact absurd (S.nullCompatible_nonempty (h.null.mp hn)) nne
    · exact h.covered.mpr (fun m hm => absurd ⟨m, hm⟩ nne)
    · intro k
      cases hk : σ.labels k with
      | false => rfl
      | true =>
        have ⟨m, hm, _⟩ := (h.labels k).mp hk
        exact absurd ⟨m, hm⟩ nne
  · intro hne hcov
    have ⟨k, hk⟩ := S.supported_of_nonempty_covered (h.nonempty.mp hne) (h.covered.mp hcov)
    exact ⟨k, (h.labels k).mpr hk⟩

/-! ### The frozen Stage-4 row alphabet (FINAL_PROPOSAL §6.1–6.2) -/

inductive Tri where
  | pos | neg | unknown
  deriving DecidableEq, Repr

inductive Mechanism where
  | seqAGBG | direct | unresolved
  deriving DecidableEq, Repr

inductive Comparator where
  | gpt | alg | sec | nc | qft
  deriving DecidableEq, Repr

/-- `r = (e0, a_med, e1, e2, e3, κ)`. -/
structure Row where
  med : Tri
  mechanism : Mechanism
  gie : Tri
  order : Tri
  hybrid : Tri
  comparator : Comparator
  deriving DecidableEq, Repr

def allTri : List Tri := [.pos, .neg, .unknown]
def allMechanism : List Mechanism := [.seqAGBG, .direct, .unresolved]
def allComparator : List Comparator := [.gpt, .alg, .sec, .nc, .qft]

def allRows : List Row :=
  allTri.flatMap fun e0 => allMechanism.flatMap fun a => allTri.flatMap fun e1 =>
    allTri.flatMap fun e2 => allTri.flatMap fun e3 => allComparator.map fun κ =>
      ⟨e0, a, e1, e2, e3, κ⟩

theorem mem_allTri (t : Tri) : t ∈ allTri := by cases t <;> simp [allTri]
theorem mem_allMechanism (a : Mechanism) : a ∈ allMechanism := by
  cases a <;> simp [allMechanism]
theorem mem_allComparator (κ : Comparator) : κ ∈ allComparator := by
  cases κ <;> simp [allComparator]

/-- FINITE TABLE COVERAGE: the enumeration contains every row. -/
theorem mem_allRows (r : Row) : r ∈ allRows := by
  cases r with
  | mk e0 a e1 e2 e3 κ =>
    simp only [allRows, List.mem_flatMap, List.mem_map]
    exact ⟨e0, mem_allTri e0, a, mem_allMechanism a, e1, mem_allTri e1, e2, mem_allTri e2,
      e3, mem_allTri e3, κ, mem_allComparator κ, rfl⟩

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, h a, ih, Nat.succ_mul, Nat.add_comm]

/-- 3·3·3·3·3·5 rows. -/
theorem allRows_length : allRows.length = 1215 :=
  (length_flatMap_const allTri _ 405 fun _ =>
    (length_flatMap_const allMechanism _ 135 fun _ =>
      (length_flatMap_const allTri _ 45 fun _ =>
        (length_flatMap_const allTri _ 15 fun _ =>
          (length_flatMap_const allTri _ 5 fun _ => by simp [allComparator]).trans
            rfl).trans rfl).trans rfl).trans rfl).trans rfl

/-- Every one of the 1215 frozen rows receives exactly one primary report, for EVERY
frozen semantics over EVERY model universe. This is finite table coverage and
exclusivity; it asserts nothing about which report a physical row receives. -/
theorem table_total_exclusive {Model : Type} (S : Semantics Row Model) :
    ∀ r ∈ allRows, ∃ ρ, S.Primary r ρ ∧ ∀ τ, S.Primary r τ → τ = ρ :=
  fun r _ => S.primary_existsUnique r

end SixBirdsQGGR.Verdict



/-!
FABLE P6010 SOURCE (core Lean only). Discriminating controls for V2.V.REPORT and
V2.V.COVERAGE, each named in FINAL_PROPOSAL §2.2 / §6.2 (mandatory can-fail controls).
-/
set_option autoImplicit false

namespace SixBirdsQGGR.Verdict
namespace Semantics
variable {Row Model : Type} (S : Semantics Row Model)

/-- A singleton union of labels never conceals an unclassified compatible model. -/
theorem uncovered_blocks_conclusive {r : Row} {m : Model} (hm : S.Compatible r m)
    (hnone : ∀ ℓ, ¬ S.certificate r ℓ m) (ℓ : Label) : ¬ S.Primary r (.conclusive ℓ) :=
  fun h => (h.2.2.1 m hm).elim (fun k hk => hnone k hk)

/-- A compatible null description blocks EVERY conclusive label, foreclosure included:
a classified null model does not establish interacting-family foreclosure. -/
theorem null_blocks_conclusive {r : Row} (h : S.NullCompatible r) (ℓ : Label) :
    ¬ S.Primary r (.conclusive ℓ) := fun k => k.2.1 h

theorem null_reports_noContact {r : Row} (h : S.NullCompatible r) :
    S.report r = .undetermined .noContact :=
  (S.report_eq_iff r _).mpr ⟨S.nullCompatible_nonempty h, h⟩

/-- Control (vi): a missing observation is the PRIMARY reason only when branches
(1)–(4) do not apply; otherwise it is retained as a secondary flag. -/
theorem missing_primary_iff (r : Row) :
    S.Primary r (.undetermined .missingObservation) ↔
      S.missingRelevant r ∧ S.RowNonempty r ∧ ¬ S.NullCompatible r ∧ S.Covered r ∧
        S.Singleton r :=
  ⟨fun h => ⟨h.2.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
   fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.1⟩⟩

theorem missing_stays_secondary {r : Row} (h : S.missingRelevant r) :
    S.SecondaryFlag r .missingObservation := h

/-- An empty compatible set gives `inconsistentRow` and no physical inference. -/
theorem empty_reports_inconsistent {r : Row} (h : ¬ S.RowNonempty r) :
    S.report r = .undetermined .inconsistentRow := (S.report_eq_iff r _).mpr h

end Semantics

/-! ### Control (viii): the two-model control -/

/-- One row, two compatible models: `true` carries a JOIN certificate, `false` carries
no label. Nothing is null, missing or unchecked. -/
def twoModel : Semantics Unit Bool where
  admitted := fun _ _ => True
  hypotheses := fun _ _ => True
  obsCompatible := fun _ _ => True
  certificate := fun _ ℓ m => ℓ = .join ∧ m = true
  requiresInteracting := fun _ => False
  nullDescription := fun _ _ => False
  missingRelevant := fun _ => False
  uncheckedGuard := fun _ => False

/-- The label union is exactly `{JOIN}` … -/
theorem twoModel_supported (ℓ : Label) : twoModel.Supported () ℓ ↔ ℓ = .join :=
  ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨true, ⟨trivial, trivial, trivial⟩, h, rfl⟩⟩

theorem twoModel_singleton : twoModel.Singleton () := ⟨.join, twoModel_supported⟩

/-- … yet JOIN is unwarranted: the primary report is `unclassifiedModel`. -/
theorem twoModel_report : twoModel.report () = .undetermined .unclassifiedModel := by
  refine (twoModel.report_eq_iff () _).mpr ⟨⟨true, trivial, trivial, trivial⟩, ?_, ?_⟩
  · intro h
    exact h.1
  · intro h
    have ⟨ℓ, _, hf⟩ := h false ⟨trivial, trivial, trivial⟩
    exact Bool.noConfusion hf

theorem twoModel_not_join : twoModel.report () ≠ .conclusive .join := by
  rw [twoModel_report]
  intro h
  cases h

/-! ### The Round-2 defect: a compatible null product model carrying a shadow label -/

/-- One compatible model that is BOTH a null/product description and carries a
`SHADOW_Q` certificate; the row requires interacting mediated refinements. -/
def nullShadow : Semantics Unit Unit where
  admitted := fun _ _ => True
  hypotheses := fun _ _ => True
  obsCompatible := fun _ _ => True
  certificate := fun _ ℓ _ => ℓ = .shadowQ
  requiresInteracting := fun _ => True
  nullDescription := fun _ _ => True
  missingRelevant := fun _ => False
  uncheckedGuard := fun _ => False

/-- Nonempty, covered, singleton `V = {SHADOW_Q}`, all guards checked … -/
theorem nullShadow_old_rule_inputs :
    nullShadow.RowNonempty () ∧ nullShadow.Covered () ∧ nullShadow.UniqueLabel () .shadowQ :=
  ⟨⟨(), trivial, trivial, trivial⟩, fun _ _ => ⟨.shadowQ, rfl⟩,
    fun _ => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨(), ⟨trivial, trivial, trivial⟩, h⟩⟩⟩

/-- … and the ordered rule still reports `noContact`, never `SHADOW_Q`. -/
theorem nullShadow_report : nullShadow.report () = .undetermined .noContact :=
  nullShadow.null_reports_noContact ⟨trivial, (), ⟨trivial, trivial, trivial⟩, trivial⟩

/-! ### Overlap and exclusion facts -/

/-- Exclusive certificate predicates (JOIN against SHADOW_Q: strictness is
non-factorization) can both lie in `V(r)` only through two DISTINCT compatible models. -/
theorem Semantics.exclusive_labels_need_two_models {Row Model : Type} (S : Semantics Row Model)
    {r : Row} {ℓ k : Label} (hex : ∀ m, ¬ (S.certificate r ℓ m ∧ S.certificate r k m))
    (hℓ : S.Supported r ℓ) (hk : S.Supported r k) :
    ∃ m n, m ≠ n ∧ S.Compatible r m ∧ S.Compatible r n ∧ S.certificate r ℓ m ∧
      S.certificate r k n :=
  let ⟨m, hm, hcm⟩ := hℓ
  let ⟨n, hn, hcn⟩ := hk
  ⟨m, n, fun h => hex m ⟨hcm, h ▸ hcn⟩, hm, hn, hcm, hcn⟩

/-- Two different supported labels always report `multipleLabels` or an earlier branch,
never a conclusive label. -/
theorem Semantics.two_labels_block_conclusive {Row Model : Type} (S : Semantics Row Model)
    {r : Row} {ℓ k : Label} (hne : ℓ ≠ k) (hℓ : S.Supported r ℓ) (hk : S.Supported r k)
    (j : Label) : ¬ S.Primary r (.conclusive j) := fun h =>
  hne (((h.2.2.2.1 ℓ).mp hℓ).trans ((h.2.2.2.1 k).mp hk).symm)

/-- Degenerate parents: ONE compatible model carries both shadow certificates. -/
def degenerateShadows : Semantics Unit Unit where
  admitted := fun _ _ => True
  hypotheses := fun _ _ => True
  obsCompatible := fun _ _ => True
  certificate := fun _ ℓ _ => ℓ = .shadowQ ∨ ℓ = .shadowG
  requiresInteracting := fun _ => False
  nullDescription := fun _ _ => False
  missingRelevant := fun _ => False
  uncheckedGuard := fun _ => False

/-- Overlapping proved shadow predicates are listed under `multipleLabels`. -/
theorem degenerateShadows_report :
    degenerateShadows.report () = .undetermined .multipleLabels := by
  refine (degenerateShadows.report_eq_iff () _).mpr
    ⟨⟨(), trivial, trivial, trivial⟩, fun h => h.1, fun _ _ => ⟨.shadowQ, Or.inl rfl⟩, ?_⟩
  intro ⟨ℓ, hℓ⟩
  have hq : Label.shadowQ = ℓ := (hℓ .shadowQ).mp ⟨(), ⟨trivial, trivial, trivial⟩, Or.inl rfl⟩
  have hg : Label.shadowG = ℓ := (hℓ .shadowG).mp ⟨(), ⟨trivial, trivial, trivial⟩, Or.inr rfl⟩
  have : Label.shadowQ = Label.shadowG := hq.trans hg.symm
  cases this

/-! ### Executed cross-check of `reviews/round3_codex_checks.py::report_checks` -/

def prefixLabels : Nat → Label → Bool
  | 0, _ => false
  | 1, ℓ => decide (ℓ = .join)
  | 2, ℓ => decide (ℓ = .join ∨ ℓ = .shadowQ)
  | 3, ℓ => decide (ℓ ≠ .foreclosure)
  | _, _ => true

/-- The Boolean/count summaries enumerated by the executed proposal check. -/
def enumerated : List (Bool × Bool × Bool × Nat × Bool × Bool) :=
  [false, true].flatMap fun ne => [false, true].flatMap fun null =>
    [false, true].flatMap fun cov => [0, 1, 2, 3, 4].flatMap fun n =>
      [false, true].flatMap fun missing => [false, true].map fun unchecked =>
        (ne, null, cov, n, missing, unchecked)

def feasible : Bool × Bool × Bool × Nat × Bool × Bool → Bool
  | (ne, null, cov, n, _, _) =>
    !((!ne && (null || !cov || n != 0)) || (ne && cov && n == 0))

def toSummary : Bool × Bool × Bool × Nat × Bool × Bool → Summary
  | (ne, null, cov, n, missing, unchecked) => ⟨ne, null, cov, prefixLabels n, missing, unchecked⟩

def feasibleReports : List Report := (enumerated.filter feasible).map (classify ∘ toSummary)

def countReport (ρ : Report) : Nat := (feasibleReports.filter (· == ρ)).length

/-- 76 feasible summaries, with the recorded result counts. -/
theorem executed_counts :
    feasibleReports.length = 76 ∧
    countReport (.undetermined .inconsistentRow) = 4 ∧
    countReport (.undetermined .noContact) = 36 ∧
    countReport (.undetermined .unclassifiedModel) = 20 ∧
    countReport (.undetermined .multipleLabels) = 12 ∧
    countReport (.undetermined .missingObservation) = 2 ∧
    countReport (.undetermined .uncheckedHypothesis) = 1 ∧
    countReport (.conclusive .join) = 1 := by decide

end SixBirdsQGGR.Verdict


/-! P6015: the executable result retains all flags and supported labels. -/
namespace SixBirdsQGGR.Verdict

structure DiagnosticReport where
  primary : Report
  labels : Label → Bool
  flags : Reason → Bool

/-- Raw failures survive even if another failure has higher priority. -/
def failureFlags (σ : Summary) : Reason → Bool
  | .inconsistentRow => !σ.nonempty
  | .noContact => σ.null
  | .unclassifiedModel => !σ.covered
  | .multipleLabels => (uniqueOf σ.labels).isNone
  | .missingObservation => σ.missing
  | .uncheckedHypothesis => σ.unchecked

def classifyWithDiagnostics (σ : Summary) : DiagnosticReport :=
  ⟨classify σ, σ.labels, failureFlags σ⟩

theorem failureFlags_reflects {R M : Type} (S : Semantics R M) (r : R)
    (σ : Summary) (h : Reflects S r σ) (a : Reason) :
    failureFlags σ a = true ↔ S.SecondaryFlag r a := by
  cases a with
  | inconsistentRow =>
    change (!σ.nonempty) = true ↔ ¬ S.RowNonempty r
    rw [← h.nonempty]
    cases σ.nonempty <;> decide
  | noContact => exact h.null
  | unclassifiedModel =>
    change (!σ.covered) = true ↔ ¬ S.Covered r
    rw [← h.covered]
    cases σ.covered <;> decide
  | multipleLabels =>
    change (uniqueOf σ.labels).isNone = true ↔ ¬ S.Singleton r
    cases hu : uniqueOf σ.labels with
    | none =>
      constructor
      · intro _ ⟨ℓ, hℓ⟩
        have he := (h.unique_iff ℓ).mpr hℓ
        rw [hu] at he
        cases he
      · intro _
        rfl
    | some ℓ =>
      constructor
      · intro hf
        cases hf
      · intro hs
        exact False.elim (hs ⟨ℓ, (h.unique_iff ℓ).mp hu⟩)
  | missingObservation => exact h.missing
  | uncheckedHypothesis => exact h.unchecked

/-- Original REPORT return: primary, labels, and ALL secondary flags are correct. -/
theorem classifyWithDiagnostics_sound {R M : Type} (S : Semantics R M) (r : R)
    (σ : Summary) (h : Reflects S r σ) :
    S.Primary r (classifyWithDiagnostics σ).primary ∧
    (∀ ℓ, (classifyWithDiagnostics σ).labels ℓ = true ↔ S.Supported r ℓ) ∧
    (∀ a, (classifyWithDiagnostics σ).flags a = true ↔ S.SecondaryFlag r a) :=
  ⟨classify_sound S r σ h, h.labels, failureFlags_reflects S r σ h⟩

/-- Equality of the reporting FUNCTIONS, not only their values at a selected row. -/
theorem report_function_eq_classify {R M : Type} (S : Semantics R M)
    (σ : R → Summary) (h : ∀ r, Reflects S r (σ r)) :
    S.report = fun r => classify (σ r) :=
  funext (fun r => report_eq_classify S r (σ r) (h r))

/-- An earlier primary reason does not suppress a later missing-observation flag. -/
theorem noContact_retains_missing :
    (classifyWithDiagnostics
      ⟨true, true, true, prefixLabels 1, true, false⟩).primary =
        .undetermined .noContact ∧
    (classifyWithDiagnostics
      ⟨true, true, true, prefixLabels 1, true, false⟩).flags .missingObservation = true :=
  ⟨rfl, rfl⟩

end SixBirdsQGGR.Verdict
