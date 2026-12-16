import SixBirdsQGGR.Join.F51Structure

/-! v2 A0 semantic packages. A common regime is the actual source type J; updates
are endomorphisms of that regime. Data do not contain a package-validity proof.
Source independence means separately variable preparation inputs with actual
parent noninterference and full preparation coverage, not statistical independence.
Payment is tied to the executed test word in declared primitive-cost units. -/
noncomputable section
namespace SixBirdsQGGR.Packages

/-- Chronological execution, including the empty word. -/
def runWord {J O : Type*} (action : O → J → J) : List O → J → J
  | [], j => j
  | o :: rest, j => runWord action rest (action o j)

theorem runWord_append {J O : Type*} (action : O → J → J) (a b : List O) (j : J) :
    runWord action (a ++ b) j = runWord action b (runWord action a j) := by
  induction a generalizing j with
  | nil => rfl
  | cons o rest ih => exact ih (action o j)

/-- A generated nonselective alphabet cannot create a missing marginal action. -/
theorem runWord_observation_invariant {J O Y : Type*} (action : O → J → J) (q : J → Y)
    (h : ∀ o j, q (action o j) = q j) (word : List O) (j : J) :
    q (runWord action word j) = q j := by
  induction word generalizing j with
  | nil => rfl
  | cons o rest ih => exact (ih (action o j)).trans (h o j)

theorem word_cannot_connect_distinct_marginals {J O Y : Type*}
    (action : O → J → J) (q : J → Y) (h : ∀ o j, q (action o j) = q j)
    (j k : J) (hne : q j ≠ q k) (word : List O) : runWord action word j ≠ k := by
  intro he
  exact hne ((runWord_observation_invariant action q h word j).symm.trans (congrArg q he))

structure PackageData (J R A B O KA KB KU SA SB SU C : Type*) where
  laws : F51Data J R J A J B KA KB KU SA SB SU C
  liftA : Set.range (laws.observeA ∘ laws.interpretA) → J
  liftB : Set.range (laws.observeB ∘ laws.interpretB) → J
  liftR : Set.range laws.qU → J
  formedA : Set J
  formedB : Set J
  formedR : Set J
  action : O → J → J
  routeWordA : List O
  routeWordB : List O
  regimeDescription : String
  auditEntries : List Nat

namespace PackageData
variable {J R A B O KA KB KU SA SB SU C : Type*}
variable (d : PackageData J R A B O KA KB KU SA SB SU C)

abbrev qA : J → A := d.laws.observeA ∘ d.laws.interpretA
abbrev qB : J → B := d.laws.observeB ∘ d.laws.interpretB
abbrev L : J → R := d.laws.qU

def EA (j : J) : J := d.liftA ⟨d.qA j,j,rfl⟩
def EB (j : J) : J := d.liftB ⟨d.qB j,j,rfl⟩
def ER (j : J) : J := d.liftR ⟨d.L j,j,rfl⟩

def Sections : Prop :=
  (∀ a, d.qA (d.liftA a) = a.val) ∧
  (∀ b, d.qB (d.liftB b) = b.val) ∧ (∀ r, d.L (d.liftR r) = r.val)

def Declared : Prop := d.regimeDescription ≠ "" ∧ d.auditEntries ≠ []

def Formed : Prop :=
  (∀ j ∈ d.formedA, d.EA j = j) ∧
  (∀ j ∈ d.formedB, d.EB j = j) ∧ (∀ j ∈ d.formedR, d.ER j = j)

/-- The abstract F51 routes must also return to the actual declared update words. -/
def ProtocolRoutes : Prop :=
  (∀ j, d.laws.routeUA (d.L j) = d.L (runWord d.action d.routeWordA j)) ∧
  (∀ j, d.laws.routeUB (d.L j) = d.L (runWord d.action d.routeWordB j))

def ParentSections : Prop :=
  (∀ a, d.qA (d.liftA a) = a.val) ∧ (∀ b, d.qB (d.liftB b) = b.val)

def ParentFormed : Prop :=
  (∀ j ∈ d.formedA, d.EA j = j) ∧ (∀ j ∈ d.formedB, d.EB j = j)

def SiblingClosures : Prop :=
  SiblingReadouts d.qA d.qB ∧ d.ParentSections ∧ d.ParentFormed ∧ d.Declared ∧
    CommonRefinement d.qA d.qB d.L

/-- Full law, not a stored certification flag. Retention/idempotence are derived. -/
def PackageJoin : Prop :=
  d.Sections ∧ d.Formed ∧ d.laws.Exact ∧ d.ProtocolRoutes ∧ d.SiblingClosures

def sectionA (h : d.Sections) : ReachedSection d.qA := ⟨d.liftA,h.1⟩
def sectionB (h : d.Sections) : ReachedSection d.qB := ⟨d.liftB,h.2.1⟩
def sectionR (h : d.Sections) : ReachedSection d.L := ⟨d.liftR,h.2.2⟩

theorem reconstructions_idempotent (h : d.Sections) (j : J) :
    d.EA (d.EA j) = d.EA j ∧ d.EB (d.EB j) = d.EB j ∧ d.ER (d.ER j) = d.ER j :=
  ⟨(d.sectionA h).reconstruct_idempotent j,
    (d.sectionB h).reconstruct_idempotent j,(d.sectionR h).reconstruct_idempotent j⟩

theorem parent_retention (h : d.PackageJoin) (j : J) :
    d.qA (d.ER j) = d.qA j ∧ d.qB (d.ER j) = d.qB j := by
  exact ⟨Packages.parent_retained (d.sectionR h.1) d.laws.πA h.2.2.1.1.1 j,
    Packages.parent_retained (d.sectionR h.1) d.laws.πB h.2.2.1.1.2 j⟩

theorem parent_reconstruction_retention (h : d.PackageJoin) (j : J) :
    d.EA (d.ER j) = d.EA j ∧ d.EB (d.ER j) = d.EB j := by
  exact ⟨Packages.parent_reconstruction_retained (d.sectionR h.1)
      (d.sectionA h.1) d.laws.πA h.2.2.1.1.1 j,
    Packages.parent_reconstruction_retained (d.sectionR h.1)
      (d.sectionB h.1) d.laws.πB h.2.2.1.1.2 j⟩

theorem commonRefinement (h : d.PackageJoin) : CommonRefinement d.qA d.qB d.L :=
  d.laws.commonRefinement_of_squares h.2.2.1.1

theorem route_parent_returns (h : d.PackageJoin) (j : J) :
    d.qA (runWord d.action d.routeWordA j) = d.laws.routeA (d.qA j) ∧
    d.qB (runWord d.action d.routeWordB j) = d.laws.routeB (d.qB j) := by
  constructor
  · calc
      d.qA (runWord d.action d.routeWordA j) =
          d.laws.πA (d.L (runWord d.action d.routeWordA j)) := (h.2.2.1.1.1 _).symm
      _ = d.laws.πA (d.laws.routeUA (d.L j)) := congrArg d.laws.πA (h.2.2.2.1.1 j).symm
      _ = d.laws.routeA (d.laws.πA (d.L j)) := h.2.2.1.2.2.1.1 _
      _ = d.laws.routeA (d.qA j) := congrArg d.laws.routeA (h.2.2.1.1.1 j)
  · calc
      d.qB (runWord d.action d.routeWordB j) =
          d.laws.πB (d.L (runWord d.action d.routeWordB j)) := (h.2.2.1.1.2 _).symm
      _ = d.laws.πB (d.laws.routeUB (d.L j)) := congrArg d.laws.πB (h.2.2.2.1.2 j).symm
      _ = d.laws.routeB (d.laws.πB (d.L j)) := h.2.2.1.2.2.1.2 _
      _ = d.laws.routeB (d.qB j) := congrArg d.laws.routeB (h.2.2.1.1.2 j)

end PackageData

/-- Full Cartesian preparation access is a declared operational criterion. The
actual equations below audit it; a provenance tag alone does not establish it. -/
structure SourcePlan (J A B P Q Z : Type*) where
  prepare : P → Q → Z → J
  readA : P → A
  readB : Q → B

namespace SourcePlan
variable {J A B P Q Z : Type*}

def Independent (s : SourcePlan J A B P Q Z) (qA : J → A) (qB : J → B) : Prop :=
  Function.Surjective (fun p : P × Q × Z => s.prepare p.1 p.2.1 p.2.2) ∧
    (∀ p q z, qA (s.prepare p q z) = s.readA p) ∧
    (∀ p q z, qB (s.prepare p q z) = s.readB q)

theorem preparation_noninterference (s : SourcePlan J A B P Q Z) {qA : J → A} {qB : J → B}
    (h : s.Independent qA qB) (p : P) (q q' : Q) (z z' : Z) :
    qA (s.prepare p q z) = qA (s.prepare p q' z') := (h.2.1 _ _ _).trans (h.2.1 _ _ _).symm

end SourcePlan

structure StrictPackageData (J R A B O S X Y P Q Z KA KB KU SA SB SU C : Type*) where
  package : PackageData J R A B O KA KB KU SA SB SU C
  namedRefinement : J → Y
  schedule : J → S
  program : S → List O
  probe : J → X
  sources : SourcePlan J A B P Q Z
  preparationCost : Nat
  readoutCost : Nat
  unitCost : O → Nat
  paid : S → Nat
  allowance : S → Nat
  costUnit : String

namespace StrictPackageData
variable {J R A B O S X Y P Q Z KA KB KU SA SB SU C : Type*}
variable (d : StrictPackageData J R A B O S X Y P Q Z KA KB KU SA SB SU C)

def observable (j : J) : X := d.probe (runWord d.package.action (d.program (d.schedule j)) j)
def cost (s : S) : Nat := d.preparationCost + ((d.program s).map d.unitCost).sum + d.readoutCost

def BudgetPaid : Prop := d.costUnit ≠ "" ∧
  ∀ j, d.cost (d.schedule j) ≤ d.paid (d.schedule j) ∧ d.paid (d.schedule j) ≤ d.allowance (d.schedule j)

def AntiProduct : Prop :=
  CommonRefinement d.package.qA d.package.qB d.namedRefinement ∧
    StrictObservable d.package.qA d.package.qB d.observable ∧
    ¬ FactorsOnImage d.namedRefinement d.observable ∧ ¬ FactorsOnImage d.schedule d.observable

/-- No desired certificate is a data field: all law, source and cost gates must be proved. -/
def Certificate : Prop := d.package.PackageJoin ∧ d.AntiProduct ∧
  d.sources.Independent d.package.qA d.package.qB ∧ d.BudgetPaid

/-- Freeze the actual comparison maps rather than silently changing them per candidate. -/
def atComparison (q : J → Y) (s : J → S) :
    StrictPackageData J R A B O S X Y P Q Z KA KB KU SA SB SU C :=
  { d with namedRefinement := q, schedule := s }

theorem certificate_has_full_package (h : d.Certificate) : d.package.PackageJoin := h.1
theorem certificate_has_antiProduct (h : d.Certificate) : d.AntiProduct := h.2.1
theorem unpaid_not_certificate (h : ¬ d.BudgetPaid) : ¬ d.Certificate := fun hc => h hc.2.2.2

theorem source_failure_not_certificate (h : ¬ d.sources.Independent d.package.qA d.package.qB) :
    ¬ d.Certificate := fun hc => h hc.2.2.1

theorem certificate_returns_parents (h : d.Certificate) (j : J) :
    d.package.qA (d.package.ER j) = d.package.qA j ∧
      d.package.qB (d.package.ER j) = d.package.qB j := d.package.parent_retention h.1 j

theorem certificate_schedule_split (h : d.Certificate) : SplitPair d.schedule d.observable :=
  (not_factorsOnImage_iff_split _ _).mp h.2.1.2.2.2

end StrictPackageData
end SixBirdsQGGR.Packages
