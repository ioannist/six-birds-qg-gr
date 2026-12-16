import SixBirdsQGGR.Join.PackageSemantics
import SixBirdsQGGR.Join.PackageControls

/-! Constructed v2 package instance on three independently prepared Boolean bits.
Every claim/residual carrier is inhabited. The test executes one hidden-bit flip;
its declared preparation, update and readout costs are one tick each. No physical
quantum/geometric recognition or machine-runtime estimate is inferred. -/
noncomputable section
namespace SixBirdsQGGR.Packages.PackageExample
open Controls

/-- Two actual primitive update operations on the common regime. -/
def action (o : Bool) (j : Cube) : Cube :=
  if o then (!j.1,j.2.1,j.2.2) else (j.1,j.2.1,!j.2.2)

abbrev ExampleF51 := F51Data Cube Cube Cube Bool Cube Bool Bool Bool Bool Bool Bool Bool Bool

def laws : ExampleF51 where
  qU := id
  interpretA := id
  observeA := left
  interpretB := id
  observeB := right
  πA := left
  πB := right
  routeUA := action false
  routeUB := action true
  routeA := id
  routeB := id
  claimA := id
  claimB := id
  statusA := id
  statusB := id
  statusU := id
  translateA := id
  translateB := id
  parentFormed := ∀ j : Cube, joinSection.reconstruct j = j
  rolePreserved := ∀ j : Cube, left (joinSection.reconstruct j) = left j ∧
    right (joinSection.reconstruct j) = right j
  residualPasses := fun _ : Bool => ∀ j : Cube,
    leftSection.reconstruct (rightSection.reconstruct j) =
      rightSection.reconstruct (leftSection.reconstruct j)

theorem full_f51_laws : laws.Exact :=
  ⟨⟨fun _ => rfl,fun _ => rfl⟩,fun _ => rfl,
    ⟨fun _ => rfl,fun _ => rfl⟩,⟨fun _ => rfl,fun _ => rfl⟩,
    fun _ => ⟨rfl,rfl⟩,fun _ _ => rfl⟩

abbrev ExamplePackage := PackageData Cube Cube Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool

def package : ExamplePackage where
  laws := laws
  liftA := leftSection.lift
  liftB := rightSection.lift
  liftR := Subtype.val
  formedA := Set.range leftSection.lift
  formedB := Set.range rightSection.lift
  formedR := Set.univ
  action := action
  routeWordA := [false]
  routeWordB := [true]
  regimeDescription := "three independently prepared Boolean sources"
  auditEntries := [0,1,2]

theorem package_sections : package.Sections := ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem package_formed : package.Formed := by
  refine ⟨?_,?_,fun _ _ => rfl⟩
  · rintro j ⟨a,rfl⟩
    rfl
  · rintro j ⟨b,rfl⟩
    rfl

theorem package_protocol_routes : package.ProtocolRoutes := ⟨fun _ => rfl,fun _ => rfl⟩

theorem full_package_join : package.PackageJoin := by
  refine ⟨package_sections,package_formed,full_f51_laws,package_protocol_routes,?_⟩
  exact ⟨cube_siblings,⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨package_formed.1,package_formed.2.1⟩,⟨by decide,by decide⟩,
    ⟨pair Controls.left Controls.right,fun _ => rfl⟩⟩

def sources : SourcePlan Cube Bool Bool Bool Bool Bool where
  prepare p q z := (p,q,z)
  readA := id
  readB := id

theorem independent_preparations : sources.Independent package.qA package.qB :=
  ⟨fun j => ⟨j,rfl⟩,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

abbrev Candidate := StrictPackageData Cube Cube Bool Bool Bool Unit Bool (Bool × Bool)
  Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool

def candidate (n : Nat) : Candidate where
  package := package
  namedRefinement := pair left right
  schedule := fun _ => ()
  program := fun _ => [false]
  probe := Controls.hidden
  sources := sources
  preparationCost := 1
  readoutCost := 1
  unitCost := fun _ => 1
  paid := fun _ => n
  allowance := fun _ => n
  costUnit := "declared primitive tick"

theorem actual_test_return (n : Nat) (j : Cube) : (candidate n).observable j = !Controls.hidden j := rfl

theorem actual_test_cost (n : Nat) : (candidate n).cost () = 3 := rfl

theorem anti_product (n : Nat) : (candidate n).AntiProduct := by
  refine ⟨⟨id,fun _ => rfl⟩,?_,?_,?_⟩
  · apply (strict_iff_pair_split _ _ _).mpr
    exact ⟨(false,false,false),(false,false,true),rfl,by change true ≠ false; decide⟩
  · apply (not_factorsOnImage_iff_split _ _).mpr
    exact ⟨(false,false,false),(false,false,true),rfl,by change true ≠ false; decide⟩
  · apply (not_factorsOnImage_iff_split _ _).mpr
    exact ⟨(false,false,false),(false,false,true),rfl,by change true ≠ false; decide⟩

theorem budget_paid_iff (n : Nat) : (candidate n).BudgetPaid ↔ 3 ≤ n := by
  constructor
  · intro h
    exact (h.2 (false,false,false)).1
  · intro h
    exact ⟨by change "declared primitive tick" ≠ ""; decide,fun _ => ⟨h,Nat.le_refl _⟩⟩

theorem certificate_iff_budget (n : Nat) : (candidate n).Certificate ↔ 3 ≤ n := by
  constructor
  · exact fun h => (budget_paid_iff n).mp h.2.2.2
  · exact fun h => ⟨full_package_join,anti_product n,independent_preparations,
      (budget_paid_iff n).mpr h⟩

theorem fully_paid_strict_package : (candidate 3).Certificate :=
  (certificate_iff_budget 3).mpr (Nat.le_refl _)

theorem unpaid_anti_product_control :
    (candidate 0).package.PackageJoin ∧ (candidate 0).AntiProduct ∧ ¬ (candidate 0).Certificate :=
  ⟨full_package_join,anti_product 0,by rw [certificate_iff_budget]; decide⟩

/-- Coupling the parental preparation knobs is not an independent source. -/
def coupledSources : SourcePlan Cube Bool Bool Bool Bool Bool where
  prepare p _ z := (p,p,z)
  readA := id
  readB := id

def coupledCandidate : Candidate := { candidate 3 with sources := coupledSources }

theorem coupled_source_not_independent :
    ¬ coupledSources.Independent package.qA package.qB := by
  intro h
  have he := h.2.2 false true false
  change false = true at he
  cases he

theorem paid_anti_product_not_source_independence :
    coupledCandidate.package.PackageJoin ∧ coupledCandidate.AntiProduct ∧
      coupledCandidate.BudgetPaid ∧ ¬ coupledCandidate.Certificate :=
  ⟨full_package_join,anti_product 3,(budget_paid_iff 3).mpr (Nat.le_refl _),
    coupledCandidate.source_failure_not_certificate coupled_source_not_independent⟩

/-- A failed join section is an actual object-level obstruction, not a false flag. -/
def brokenPackage : ExamplePackage :=
  { package with liftR := fun _ => (false,false,false) }

theorem broken_section_not_package : ¬ brokenPackage.PackageJoin := by
  intro h
  have he := h.1.2.2 ⟨(true,false,false),⟨(true,false,false),rfl⟩⟩
  have hf := congrArg Prod.fst he
  change false = true at hf
  cases hf

def brokenCandidate (n : Nat) : Candidate := { candidate n with package := brokenPackage }

theorem anti_and_paid_do_not_supply_objecthood :
    (brokenCandidate 3).AntiProduct ∧ (brokenCandidate 3).BudgetPaid ∧
      ¬ (brokenCandidate 3).Certificate :=
  ⟨anti_product 3,(budget_paid_iff 3).mpr (Nat.le_refl _),
    fun h => broken_section_not_package h.1⟩

def overAllowance : Candidate := { candidate 3 with allowance := fun _ => 2 }

theorem available_budget_is_separate :
    overAllowance.cost () ≤ overAllowance.paid () ∧ ¬ overAllowance.BudgetPaid ∧
      ¬ overAllowance.Certificate := by
  have hn : ¬ overAllowance.BudgetPaid := by
    intro h
    have he := (h.2 (false,false,false)).2
    change 3 ≤ 2 at he
    omega
  exact ⟨Nat.le_refl _,hn,overAllowance.unpaid_not_certificate hn⟩

/-- Replacing the actual hidden-bit readout by a constant destroys the witness. -/
def flatProbeCandidate (n : Nat) : Candidate := { candidate n with probe := fun _ => false }

theorem flat_probe_has_no_anti_product (n : Nat) : ¬ (flatProbeCandidate n).AntiProduct := by
  intro h
  exact h.2.1.1 ⟨fun _ => false,fun _ => rfl⟩

end SixBirdsQGGR.Packages.PackageExample
