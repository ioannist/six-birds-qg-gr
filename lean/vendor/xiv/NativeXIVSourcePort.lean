import Lean.Util.CollectAxioms
import Mathlib.Tactic
import Mathlib.Data.ENat.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Setoid.Basic


/- BEGIN P715 SixBirdsIII.FiniteMaps; original import prefix removed only. -/
namespace SixBirdsIII

def ImageOf {X Y : Type} (q : X -> Y) : Type :=
  { y : Y // ∃ x : X, q x = y }

def qImage {X Y : Type} (q : X -> Y) (x : X) : ImageOf q :=
  ⟨q x, ⟨x, rfl⟩⟩

def DescendsToImage {X Y : Type} (q : X -> Y) (F : X -> X) : Prop :=
  ∃ Fs : ImageOf q -> ImageOf q, ∀ x : X, Fs (qImage q x) = qImage q (F x)

def FiberConst {X Y : Type} (q : X -> Y) (F : X -> X) : Prop :=
  ∀ x x' : X, q x = q x' -> q (F x) = q (F x')

theorem descent_through_quotient {X Y : Type} (q : X -> Y) (F : X -> X) :
    DescendsToImage q F ↔ FiberConst q F := by
  constructor
  · rintro ⟨Fs, hFs⟩ x x' hx
    have harg : qImage q x = qImage q x' := by
      apply Subtype.ext
      exact hx
    have himage : qImage q (F x) = qImage q (F x') := by
      calc
        qImage q (F x) = Fs (qImage q x) := (hFs x).symm
        _ = Fs (qImage q x') := by rw [harg]
        _ = qImage q (F x') := hFs x'
    exact congrArg Subtype.val himage
  · intro hconst
    refine ⟨fun y => qImage q (F (Classical.choose y.property)), ?_⟩
    intro x
    apply Subtype.ext
    dsimp [qImage]
    have hrep : q (Classical.choose (qImage q x).property) = q x :=
      Classical.choose_spec (qImage q x).property
    exact hconst (Classical.choose (qImage q x).property) x hrep

end SixBirdsIII

/- BEGIN P715 LessMore.Factorization; original import prefix removed only. -/

/-!
# LessMore.Factorization

Generic finite-map factorization through the reachable image of a lens.

The key design choice is that the descended map is defined on `ImageOf q`, not
on an arbitrary ambient codomain.  This makes the factor unique without a
surjectivity hypothesis on `q`.
-/

namespace LessMore

open SixBirdsIII

/-- A readout `p` factors through the reachable image of the lens `q`. -/
def FactorsThrough {X Q Y : Type} (q : X → Q) (p : X → Y) : Prop :=
  ∃ pbar : ImageOf q → Y, ∀ x : X, pbar (qImage q x) = p x

/-- A readout is constant on every fiber of the lens. -/
def FiberConstant {X Q Y : Type} (q : X → Q) (p : X → Y) : Prop :=
  ∀ x x' : X, q x = q x' → p x = p x'

/-- A coarsening witness from `q₁` to `q₂`, both on the same carrier. -/
def Coarsens {X Q₁ Q₂ : Type} (q₁ : X → Q₁) (q₂ : X → Q₂) : Prop :=
  ∃ collapse : ImageOf q₁ → ImageOf q₂,
    ∀ x : X, collapse (qImage q₁ x) = qImage q₂ x

/-- Relation-level form of the fine-to-coarse order. -/
def KernelRefines {X Q₁ Q₂ : Type} (q₁ : X → Q₁) (q₂ : X → Q₂) : Prop :=
  ∀ x x' : X, q₁ x = q₁ x' → q₂ x = q₂ x'

/-- Every lens coarsens to itself. -/
theorem coarsens_refl {X Q : Type} (q : X → Q) : Coarsens q q := by
  exact ⟨fun y => y, fun _ => rfl⟩

/-- Coarsenings compose. -/
theorem coarsens_trans {X Q₁ Q₂ Q₃ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) (q₃ : X → Q₃) :
    Coarsens q₁ q₂ → Coarsens q₂ q₃ → Coarsens q₁ q₃ := by
  rintro ⟨collapse₁₂, h₁₂⟩ ⟨collapse₂₃, h₂₃⟩
  refine ⟨fun y => collapse₂₃ (collapse₁₂ y), ?_⟩
  intro x
  change collapse₂₃ (collapse₁₂ (qImage q₁ x)) = qImage q₃ x
  rw [h₁₂ x, h₂₃ x]

/-- Kernel refinement is reflexive. -/
theorem kernelRefines_refl {X Q : Type} (q : X → Q) : KernelRefines q q := by
  intro _ _ h
  exact h

/-- Kernel refinements compose. -/
theorem kernelRefines_trans {X Q₁ Q₂ Q₃ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) (q₃ : X → Q₃) :
    KernelRefines q₁ q₂ → KernelRefines q₂ q₃ → KernelRefines q₁ q₃ := by
  intro h₁₂ h₂₃ x x' h
  exact h₂₃ x x' (h₁₂ x x' h)

/-- A factorization is necessarily constant on lens fibers. -/
theorem factorsThrough_implies_fiberConstant {X Q Y : Type}
    (q : X → Q) (p : X → Y) :
    FactorsThrough q p → FiberConstant q p := by
  rintro ⟨pbar, hpbar⟩ x x' hq
  have hImage : qImage q x = qImage q x' := by
    apply Subtype.ext
    exact hq
  calc
    p x = pbar (qImage q x) := (hpbar x).symm
    _ = pbar (qImage q x') := by rw [hImage]
    _ = p x' := hpbar x'

/-- Fiber constancy constructs a factor on the reachable image. -/
theorem fiberConstant_implies_factorsThrough {X Q Y : Type}
    (q : X → Q) (p : X → Y) :
    FiberConstant q p → FactorsThrough q p := by
  intro hconstant
  let pbar : ImageOf q → Y :=
    fun y => p (Classical.choose y.property)
  refine ⟨pbar, ?_⟩
  intro x
  unfold pbar
  have hRepresentative :
      q (Classical.choose (qImage q x).property) = q x :=
    Classical.choose_spec (qImage q x).property
  exact hconstant (Classical.choose (qImage q x).property) x hRepresentative

/-- LDML-T1: factorization through the reachable image is exactly fiber constancy. -/
theorem fiberConstant_iff_factorsThrough {X Q Y : Type}
    (q : X → Q) (p : X → Y) :
    FiberConstant q p ↔ FactorsThrough q p := by
  constructor
  · exact fiberConstant_implies_factorsThrough q p
  · exact factorsThrough_implies_fiberConstant q p

/-- The factor is unique on the reachable image. -/
theorem factor_unique_on_image {X Q Y : Type}
    (q : X → Q) (p : X → Y)
    (pbar pbar' : ImageOf q → Y)
    (hpbar : ∀ x : X, pbar (qImage q x) = p x)
    (hpbar' : ∀ x : X, pbar' (qImage q x) = p x) :
    pbar = pbar' := by
  funext y
  rcases y.property with ⟨x, hx⟩
  have hy : qImage q x = y := by
    apply Subtype.ext
    exact hx
  calc
    pbar y = pbar (qImage q x) := by rw [hy]
    _ = p x := hpbar x
    _ = pbar' (qImage q x) := (hpbar' x).symm
    _ = pbar' y := by rw [hy]

/-- The map-based coarsening order implies inclusion of kernel relations. -/
theorem coarsens_implies_kernelRefines {X Q₁ Q₂ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) :
    Coarsens q₁ q₂ → KernelRefines q₁ q₂ := by
  rintro ⟨collapse, hcollapse⟩ x x' hq
  have hImage : qImage q₁ x = qImage q₁ x' := by
    apply Subtype.ext
    exact hq
  have hCoarseImage : qImage q₂ x = qImage q₂ x' := by
    calc
      qImage q₂ x = collapse (qImage q₁ x) := (hcollapse x).symm
      _ = collapse (qImage q₁ x') := by rw [hImage]
      _ = qImage q₂ x' := hcollapse x'
  exact congrArg Subtype.val hCoarseImage

/-- Kernel inclusion constructs the unique collapse on reachable classes. -/
theorem kernelRefines_implies_coarsens {X Q₁ Q₂ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) :
    KernelRefines q₁ q₂ → Coarsens q₁ q₂ := by
  intro hkernel
  let collapse : ImageOf q₁ → ImageOf q₂ :=
    fun y => qImage q₂ (Classical.choose y.property)
  refine ⟨collapse, ?_⟩
  intro x
  apply Subtype.ext
  unfold collapse
  have hRepresentative :
      q₁ (Classical.choose (qImage q₁ x).property) = q₁ x :=
    Classical.choose_spec (qImage q₁ x).property
  exact hkernel (Classical.choose (qImage q₁ x).property) x hRepresentative

/-- The factor-map and relation presentations of coarsening agree. -/
theorem coarsens_iff_kernelRefines {X Q₁ Q₂ : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) :
    Coarsens q₁ q₂ ↔ KernelRefines q₁ q₂ := by
  constructor
  · exact coarsens_implies_kernelRefines q₁ q₂
  · exact kernelRefines_implies_coarsens q₁ q₂

/-- Finite shadow of the pure-processing boundary: factorization composes. -/
theorem factorsThrough_of_coarsens {X Q₁ Q₂ Y : Type}
    (q₁ : X → Q₁) (q₂ : X → Q₂) (p : X → Y)
    (hcoarse : Coarsens q₁ q₂)
    (hp : FactorsThrough q₂ p) :
    FactorsThrough q₁ p := by
  rcases hcoarse with ⟨collapse, hcollapse⟩
  rcases hp with ⟨pbar, hpbar⟩
  refine ⟨fun y => pbar (collapse y), ?_⟩
  intro x
  change pbar (collapse (qImage q₁ x)) = p x
  rw [hcollapse x]
  exact hpbar x

end LessMore

/- BEGIN P715 PublicObjectivity.Core; original import prefix removed only. -/

namespace PublicObjectivity

universe u v w x

/-- D4-D2: a finite public record has explicitly typed fields. -/
structure PublicRecord where
  count : ℕ
  fieldType : Fin count → Type

/-- D4-D1 and D4-D2: a declared test occurrence has an instrument/intervention
kind, a raw report, a declared measurand, a supplied decoder, and a separate
report-only public bridge agreeing with that decoder on reached reports. The
field type is identified with the measurand type by construction. -/
structure LawfulTests (W : Type u) (I : Type v) (U : I → Type w)
    (Test : Type x) where
  finiteWorlds : Finite W
  inhabitedWorlds : Nonempty W
  finiteInterventions : ∀ i, Finite (U i)
  kind : Test → Σ i : I, U i
  Report : Test → Type
  Value : Test → Type
  raw : (t : Test) → W → Report t
  measurand : (t : Test) → W → Value t
  decode : (t : Test) → Report t → Value t
  calibrated : ∀ t w, decode t (raw t w) = measurand t w
  record : PublicRecord
  field : Test → Fin record.count
  fieldIdentification : ∀ t, record.fieldType (field t) = Value t
  bridge : (t : Test) → Report t → record.fieldType (field t)
  export_agrees : ∀ t w,
    Eq.mp (fieldIdentification t) (bridge t (raw t w)) = decode t (raw t w)

/-- D4-D2: every recorded public field equals the calibrated measurand on
each admitted world. -/
theorem LawfulTests.recorded_eq_measurand {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} (D : LawfulTests W I U Test)
    (t : Test) (a : W) :
    Eq.mp (D.fieldIdentification t) (D.bridge t (D.raw t a)) =
      D.measurand t a := by
  rw [D.export_agrees, D.calibrated]

/-- D4-D2: only lawfully exported tests can enter a public test set. -/
structure PublicTestSet {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test]
    (D : LawfulTests W I U Test) where
  tests : Finset Test

/-- D4-D1: at a fixed stage the declared instrument type is finite; the
test set itself remains a finite set of distinct occurrence identities. -/
structure FixedStage {W : Type u} {I : Type v} [Fintype I]
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    (D : LawfulTests W I U Test) where
  publicTests : PublicTestSet D

/-- D4-D2: the pooled calibrated readout, indexed by admitted occurrences. -/
def pooled {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) (w : W) : (t : ↑F.tests) → D.Value t.1 :=
  fun t => D.measurand t.1 w

/-- D4-D2: public kernel of the calibrated pooled readout. -/
def publicKernel {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) (a b : W) : Prop :=
  ∀ t ∈ F.tests, D.measurand t a = D.measurand t b

/-- D4-D2: target identifiability is kernel inclusion. -/
def Identifiable {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) {T : Type*} (p : W → T) : Prop :=
  ∀ a b, publicKernel F a b → p a = p b

/-- D4-D3: test occurrences separating two admitted worlds. -/
noncomputable def TSep {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) (a b : W) : Finset Test := by
  classical
  exact F.tests.filter (fun t => D.measurand t a ≠ D.measurand t b)

/-- D4-D3: the image of test separators under a declared group assignment. -/
noncomputable def GSep {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [DecidableEq G] (F : PublicTestSet D) (group : Test → G)
    (a b : W) : Finset G := (TSep F a b).image group

/-- D4-D3: prospectively declared common-mode failure scopes. -/
structure FailureScope (G : Type*) [DecidableEq G] where
  allowed : Finset G → Prop

/-- D4-D4: historical source independence is separate from separation and
from any probability law. -/
structure SourceIndependence (I : Type*) where
  independentRoots : I → I → Prop

/-- D4-D4: statistical independence requires a supplied joint law; it is not
inferred from the source or separator predicates. -/
structure StatisticalIndependence (Ω I : Type*) where
  jointLaw : Ω → ℚ≥0
  independent : I → I → Prop

/-- D4-D5: a known erasure removes all coordinates in a declared scope. -/
structure Erasure {G : Type*} [DecidableEq G] (scope : FailureScope G) where
  failed : Finset G
  allowed : scope.allowed failed

/-- D4-D5: the decoder sees `none` exactly at known erased groups. -/
def Erasure.report {G : Type*} [DecidableEq G] {scope : FailureScope G}
    (E : Erasure scope) {Code : G → Type*}
    (original : (g : G) → Code g) (g : G) : Option (Code g) :=
  if g ∈ E.failed then none else some (original g)

/-- D4-D5: an unknown corruption changes values only in a bounded group set. -/
def Corruption {G : Type*} [DecidableEq G] (b : ℕ)
    {Code : G → Type*} (original report : (g : G) → Code g) : Prop :=
  ∃ failed : Finset G, failed.card ≤ b ∧ ∀ g ∉ failed, report g = original g

/-- D4-D6: the dependent transcript of one source group. -/
def Transcript {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [DecidableEq G] (F : PublicTestSet D) (group : Test → G)
    (γ : G) : Type x :=
  (t : {t : Test // t ∈ F.tests ∧ group t = γ}) → D.Value t.1

/-- D4-D6: the codeword has one dependent transcript per group. -/
def codeword {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [DecidableEq G] (F : PublicTestSet D) (group : Test → G)
    (a : W) : (γ : G) → Transcript F group γ :=
  fun _ t => D.measurand t.1 a

/-- D4-D6: Hamming distance counts differing group coordinates. -/
noncomputable def groupDistance {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (a b : W) : ℕ := by
  classical
  exact hammingDist (codeword F group a) (codeword F group b)

/-- D4-D6: target distance in `ℕ∞`; an empty set of target-different pairs
has infimum `⊤`. -/
noncomputable def targetDistance {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) {T : Type*} (p : W → T) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ a b : W, p a ≠ p b ∧ d = groupDistance F group a b }

/-- D4-D6: the target distance of a constant target is `⊤`. -/
theorem targetDistance_constant_top {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    {G : Type*} [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) {T : Type*} (p : W → T)
    (h : ∀ a b, p a = p b) : targetDistance F group p = ⊤ := by
  have hempty : {d : ℕ∞ | ∃ a b : W, p a ≠ p b ∧
      d = groupDistance F group a b} = ∅ := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
      not_exists]
    intro a b hab
    exact (hab.1 (h a b)).elim
  change sInf {d : ℕ∞ | ∃ a b : W, p a ≠ p b ∧
    d = groupDistance F group a b} = ⊤
  rw [hempty]
  simp

end PublicObjectivity

/- BEGIN P715 PublicObjectivity.Structures; original import prefix removed only. -/

namespace PublicObjectivity

universe u v w x

/-- D4-D7: an increasing schedule of finite, lawful public test sets. -/
structure TestSchedule {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] (D : LawfulTests W I U Test) where
  stage : ℕ → PublicTestSet D
  increasing : ∀ n, (stage n).tests ⊆ (stage (n + 1)).tests

/-- D4-D8: a public transport is a bijection of reached pooled images that
commutes with the two readouts. Receipts are separate data. -/
structure PublicTransport {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F G : PublicTestSet D) where
  map : _root_.Equiv {v // v ∈ Set.range (pooled F)}
    {v // v ∈ Set.range (pooled G)}
  commutes : ∀ w, map ⟨pooled F w, ⟨w, rfl⟩⟩ =
    ⟨pooled G w, ⟨w, rfl⟩⟩

/-- D4-D9: a decision has a fixed target, finite read set, and decoding rule. -/
structure Decision (W : Type u) (Test : Type x) [DecidableEq Test]
    (Value : Test → Type) where
  Target : Type
  target : W → Target
  read : Finset Test
  rule : ((t : ↑read) → Value t.1) → Target

/-- D4-D9: verification quantifies over every admitted world. -/
def Verified {W : Type u} {Test : Type x} [DecidableEq Test]
    {Value : Test → Type} (measurand : (t : Test) → W → Value t)
    (d : Decision W Test Value) : Prop :=
  ∀ w, d.rule (fun t => measurand t.1 w) = d.target w

/-- D4-D9: a finite execution record logs each executed test's reading. -/
structure ExecutionRecord (W : Type u) (Test : Type x) [DecidableEq Test]
    (Value : Test → Type) (measurand : (t : Test) → W → Value t) where
  actualWorld : W
  executed : Finset Test
  reading : (t : ↑executed) → Value t.1
  faithful : ∀ t, reading t = measurand t.1 actualWorld

/-- D4-D9: coverage demands that each decision reads only executed tests. -/
def Covered {W : Type u} {Test : Type x} [DecidableEq Test]
    {Value : Test → Type} {measurand : (t : Test) → W → Value t}
    (panel : List (Decision W Test Value))
    (record : ExecutionRecord W Test Value measurand) : Prop :=
  ∀ d ∈ panel, d.read ⊆ record.executed

/-- D4-D9: operational sufficiency is verification plus executed coverage. -/
def OperationallySufficient {W : Type u} {Test : Type x}
    [DecidableEq Test] {Value : Test → Type}
    (measurand : (t : Test) → W → Value t)
    (panel : List (Decision W Test Value))
    (record : ExecutionRecord W Test Value measurand) : Prop :=
  (∀ d ∈ panel, Verified measurand d) ∧ Covered panel record

/-- D4-D10: a certificate lists required test occurrences and adapters. -/
structure Certificate (Test Adapter : Type*) [DecidableEq Test]
    [DecidableEq Adapter] where
  tests : Finset Test
  adapters : Finset Adapter

/-- D4-D10: per-item nonnegative rational costs. -/
structure CostModel (Test Adapter : Type*) where
  testCost : Test → ℚ≥0
  adapterCost : Adapter → ℚ≥0
  reverificationUnit : ℚ≥0

/-- D4-D10: one certificate pays each item once. -/
def certificateCost {Test Adapter : Type*} [DecidableEq Test]
    [DecidableEq Adapter] (C : CostModel Test Adapter)
    (c : Certificate Test Adapter) : ℚ≥0 :=
  (∑ t ∈ c.tests, C.testCost t) + (∑ a ∈ c.adapters, C.adapterCost a)

/-- D4-D10: a family pays the union of its test and adapter items once. -/
def sharedCost {Test Adapter : Type*} [DecidableEq Test]
    [DecidableEq Adapter] (C : CostModel Test Adapter)
    (cs : List (Certificate Test Adapter)) : ℚ≥0 :=
  (∑ t ∈ cs.foldl (fun s c => s ∪ c.tests) ∅, C.testCost t) +
    ∑ a ∈ cs.foldl (fun s c => s ∪ c.adapters) ∅, C.adapterCost a

/-- D4-D10: the individual cost counts each certificate separately. -/
def individualCost {Test Adapter : Type*} [DecidableEq Test]
    [DecidableEq Adapter] (C : CostModel Test Adapter)
    (cs : List (Certificate Test Adapter)) : ℚ≥0 :=
  (cs.map (certificateCost C)).sum

/-- D4-D10: transport pays for its declared adapters. -/
def transportCost {Test Adapter : Type*} [DecidableEq Adapter]
    (C : CostModel Test Adapter) (adapters : Finset Adapter) : ℚ≥0 :=
  ∑ a ∈ adapters, C.adapterCost a

/-- D4-D10: withdrawal causes one re-verification charge per certificate
containing the withdrawn occurrence. -/
noncomputable def withdrawalCost {Test Adapter : Type*} [DecidableEq Test]
    [DecidableEq Adapter] (C : CostModel Test Adapter)
    (cs : List (Certificate Test Adapter)) (t : Test) : ℚ≥0 := by
  classical
  exact (cs.filter (fun c => t ∈ c.tests)).length * C.reverificationUnit

/-- D4-D10: a budget schedule and its inclusive cumulative budget. -/
structure BudgetSchedule where
  increment : ℕ → ℚ≥0

def BudgetSchedule.cumulative (B : BudgetSchedule) (n : ℕ) : ℚ≥0 :=
  ∑ k ∈ Finset.range (n + 1), B.increment k

/-- D4-D11: a growing system keeps one world and one occurrence universe.
Every stage has finite active instruments and execution records. -/
structure GrowingSystem (W : Type u) (I : Type v) (U : I → Type w)
    (Test : Type x) [DecidableEq I] [DecidableEq Test]
    (D : LawfulTests W I U Test) (Adapter : Type*)
    [DecidableEq Adapter] where
  decision : ℕ → Decision W Test D.Value
  decision_verified : ∀ n, Verified D.measurand (decision n)
  active : ℕ → Finset I
  execution : ℕ → ExecutionRecord W Test D.Value D.measurand
  stageAdapters : ℕ → Finset Adapter
  active_mono : ∀ n, active n ⊆ active (n + 1)
  execution_mono : ∀ n, (execution n).executed ⊆ (execution (n + 1)).executed
  active_of_read : ∀ n t, t ∈ (decision n).read → (D.kind t).1 ∈ active n
  covered : ∀ n k, 1 ≤ k → k ≤ n → (decision k).read ⊆ (execution n).executed
  permittedRead : ℕ → Finset Test → Prop
  currentPermitted : ∀ n, permittedRead n (decision n).read
  pairAdapter : Finset I → Adapter
  pairAdapter_injective : Function.Injective pairAdapter

/-- D4-D10/D4-D11: the stage certificate has exactly the decision's read set
and its declared stage adapters. -/
def GrowingSystem.stageCertificate {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) :
    Certificate Test Adapter :=
  ⟨(S.decision n).read, S.stageAdapters n⟩

/-- D4-D10/D4-D11: cumulative acquired tests are the union of read sets. -/
def GrowingSystem.acquired {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) : Finset Test :=
  (Finset.Icc 1 n).biUnion (fun k => (S.decision k).read)

/-- D4-D10: cumulative acquired adapters are the union of the stage
certificates' adapters. Each adapter is retained and paid only once. -/
def GrowingSystem.cumulativeAdapters {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) : Finset Adapter :=
  (Finset.Icc 1 n).biUnion S.stageAdapters

/-- D4-D10: the cumulative ledger pays each acquired test and adapter once. -/
def GrowingSystem.requiredCost {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (C : CostModel Test Adapter)
    (n : ℕ) : ℚ≥0 :=
  (∑ t ∈ S.acquired n, C.testCost t) +
    ∑ a ∈ S.cumulativeAdapters n, C.adapterCost a

/-- D4-D11: a necessary fresh occurrence is in this read set, outside the
cumulative previous acquisition, and absent from no permitted verified rule. -/
def GrowingSystem.FreshForcing {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ t ∈ (S.decision n).read, t ∉ S.acquired (n - 1) ∧
    ∀ (R : Finset Test) (rule : ((s : ↑R) → D.Value s.1) → (S.decision n).Target),
      S.permittedRead n R → t ∉ R →
      ¬ ∀ w, rule (fun s => D.measurand s.1 w) = (S.decision n).target w

/-- D4-D11: pairwise validation requires an adapter for every unordered
active pair and at least `n` active instruments. -/
def GrowingSystem.PairwiseForcing {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq I] [DecidableEq Test]
    {D : LawfulTests W I U Test} {Adapter : Type*} [DecidableEq Adapter]
    (S : GrowingSystem W I U Test D Adapter) (n : ℕ) : Prop :=
  n ≤ (S.active n).card ∧
    ∀ i ∈ S.active n, ∀ j ∈ S.active n, i ≠ j →
      S.pairAdapter {i,j} ∈ S.stageAdapters n

end PublicObjectivity

/- BEGIN P715 PublicObjectivity.General.Access; original import prefix removed only. -/

namespace PublicObjectivity.General

universe u v w x

theorem pooled_eq_iff {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) (a b : W) :
    pooled F a = pooled F b ↔ publicKernel F a b := by
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    funext t
    exact h t.1 t.2

/-- D4-T0.1: target identifiability is exactly separation of every
target-different pair by a lawful public test. -/
theorem T0_1_identifiable_iff_separators {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} (F : PublicTestSet D)
    {T : Type*} (p : W → T) :
    Identifiable F p ↔
      ∀ a b, p a ≠ p b → (TSep F a b).Nonempty := by
  classical
  constructor
  · intro h a b hp
    by_contra hnone
    have hker : publicKernel F a b := by
      intro t ht
      by_contra hne
      exact hnone ⟨t, Finset.mem_filter.mpr ⟨ht, hne⟩⟩
    exact hp (h a b hker)
  · intro h a b hker
    by_contra hp
    obtain ⟨t, ht⟩ := h a b hp
    exact (Finset.mem_filter.mp ht).2 (hker t (Finset.mem_filter.mp ht).1)

/-- D4-T0.1: the target factors uniquely through the reached pooled
readouts. -/
theorem T0_1_unique_factor {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) {T : Type*} (p : W → T)
    (hident : Identifiable F p) :
    _root_.ExistsUnique (fun h : Set.range (pooled F) → T =>
      ∀ a : W, h ⟨pooled F a, ⟨a, rfl⟩⟩ = p a) := by
  classical
  let h : Set.range (pooled F) → T :=
    fun y => p (Classical.choose y.2)
  have hfac : ∀ a : W, h ⟨pooled F a, ⟨a, rfl⟩⟩ = p a := by
    intro a
    apply hident
    exact (pooled_eq_iff F _ _).mp (Classical.choose_spec
      (show pooled F a ∈ Set.range (pooled F) from ⟨a, rfl⟩))
  refine ⟨h, hfac, ?_⟩
  intro h' hh'
  funext y
  obtain ⟨a, ha⟩ := y.2
  have hy : y = ⟨pooled F a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
  rw [hy, hh' a, hfac a]

/-- D4-T0.1/L1: D4's public kernel is P1's fiber-constancy predicate,
so the imported factorization theorem applies to the dependent readout. -/
theorem T0_1_L1_adapter {W I Test : Type} {U : I → Type}
    [DecidableEq Test] {D : LawfulTests W I U Test}
    (F : PublicTestSet D) {T : Type} (p : W → T) :
    Identifiable F p ↔ LessMore.FactorsThrough (pooled F) p := by
  have h : Identifiable F p ↔ LessMore.FiberConstant (pooled F) p := by
    constructor
    · intro hi a b heq
      exact hi a b ((pooled_eq_iff F a b).mp heq)
    · intro hi a b hker
      exact hi a b ((pooled_eq_iff F a b).mpr hker)
  exact h.trans (LessMore.fiberConstant_iff_factorsThrough (pooled F) p)

/-- D4-T0.2: the pooled readout is the vector of lawful public record
values, after each declared field identification. -/
theorem T0_2_recorded_pooled {W : Type u} {I : Type v} {U : I → Type w}
    {Test : Type x} [DecidableEq Test] (D : LawfulTests W I U Test)
    (F : PublicTestSet D) (a : W) :
    (fun t : ↑F.tests =>
      Eq.mp (D.fieldIdentification t.1) (D.bridge t.1 (D.raw t.1 a))) =
      pooled F a := by
  funext t
  exact D.recorded_eq_measurand t.1 a

end PublicObjectivity.General

/- BEGIN P715 PublicObjectivity.General.Faults; original import prefix removed only. -/

namespace PublicObjectivity.General

universe u v w x y

/-- D4-T1.1: retain precisely the public occurrences outside the erased
source groups. -/
noncomputable def surviving {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (failed : Finset G) :
    PublicTestSet D := by
  classical
  exact ⟨F.tests.filter (fun t => group t ∉ failed)⟩

/-- D4-T1.1: robustness quantifies over every prospectively allowed group
failure set. -/
def RobustIdentifiable {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (scope : FailureScope G) : Prop :=
  ∀ Φ : Finset G, scope.allowed Φ → Identifiable (surviving F group Φ) p

/-- D4-T1.1: robust identifiability is exactly the existence of a
surviving group separator for every target-different pair and allowed loss. -/
theorem T1_1_robust_iff_surviving_separator {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (scope : FailureScope G) :
    RobustIdentifiable F group p scope ↔
      ∀ a b : W, p a ≠ p b → ∀ Φ : Finset G,
        scope.allowed Φ → ¬ GSep F group a b ⊆ Φ := by
  classical
  constructor
  · intro h a b hp Φ hΦ hsubset
    apply hp (h Φ hΦ a b ?_)
    intro t ht
    have hmem := Finset.mem_filter.mp ht
    by_contra hne
    have hsep : t ∈ TSep F a b := Finset.mem_filter.mpr ⟨hmem.1, hne⟩
    exact hmem.2 (hsubset (Finset.mem_image.mpr ⟨t, hsep, rfl⟩))
  · intro h Φ hΦ a b hker
    by_contra hp
    have hnot := h a b hp Φ hΦ
    apply hnot
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨t, ht, rfl⟩
    have htF := Finset.mem_filter.mp ht
    by_contra hnotΦ
    exact htF.2 (hker t (Finset.mem_filter.mpr ⟨htF.1, hnotΦ⟩))

/-- D4-T1.2: the cardinal failure scope consists of all group sets of
size at most `b`. -/
def cardinalScope (G : Type*) [DecidableEq G] (b : ℕ) : FailureScope G where
  allowed Φ := Φ.card ≤ b

private theorem group_coord_ne_iff_sep {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (a b : W) (γ : G) :
    codeword F group a γ ≠ codeword F group b γ ↔
      γ ∈ GSep F group a b := by
  classical
  constructor
  · intro h
    by_contra hnot
    apply h
    funext t
    by_contra hne
    have hsep : t.1 ∈ TSep F a b :=
      Finset.mem_filter.mpr ⟨t.2.1, hne⟩
    exact hnot (Finset.mem_image.mpr ⟨t.1, hsep, t.2.2⟩)
  · intro hγ heq
    rcases Finset.mem_image.mp hγ with ⟨t, ht, htg⟩
    have hvalue : D.measurand t a = D.measurand t b := by
      simpa only [codeword] using congrFun heq
        (⟨t, (Finset.mem_filter.mp ht).1, htg⟩ :
          {s : Test // s ∈ F.tests ∧ group s = γ})
    exact (Finset.mem_filter.mp ht).2 hvalue

/-- D4-T1.2: group Hamming distance is the number of distinct separating
source groups, even when several tests share a group. -/
theorem T1_2_groupDistance_eq_GSep_card {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G) (a b : W) :
    groupDistance F group a b = (GSep F group a b).card := by
  classical
  change (Finset.univ.filter (fun γ : G =>
    codeword F group a γ ≠ codeword F group b γ)).card = _
  congr 1
  ext γ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact group_coord_ne_iff_sep F group a b γ

/-- D4-T1.2: a lower bound on target distance is equivalent to that bound
on every target-different pair. -/
theorem T1_2_le_targetDistance_iff {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (k : ℕ∞) :
    k ≤ targetDistance F group p ↔
      ∀ a b : W, p a ≠ p b → k ≤ groupDistance F group a b := by
  constructor
  · intro h a b hab
    exact h.trans (sInf_le (show (groupDistance F group a b : ℕ∞) ∈
      {d : ℕ∞ | ∃ x y : W, p x ≠ p y ∧ d = groupDistance F group x y}
      from ⟨a, b, hab, rfl⟩))
  · intro h
    apply le_sInf
    rintro d ⟨a, b, hab, rfl⟩
    exact h a b hab

/-- D4-T1.2: robust erasure identifiability, group separator count, and
target-distance threshold are equivalent for the cardinal failure scope. -/
theorem T1_2_cardinal_robust_iff {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    RobustIdentifiable F group p (cardinalScope G b) ↔
      (∀ a c : W, p a ≠ p c → b + 1 ≤ (GSep F group a c).card) := by
  rw [T1_1_robust_iff_surviving_separator]
  constructor
  · intro h a c hac
    by_contra hlt
    have hcard : (GSep F group a c).card ≤ b := by omega
    exact h a c hac (GSep F group a c) hcard Finset.Subset.rfl
  · intro h a c hac Φ hΦ hsub
    change Φ.card ≤ b at hΦ
    have hle := Finset.card_le_card hsub
    have hmin := h a c hac
    omega

/-- D4-T1.2: the cardinal erasure condition is precisely the lower bound
`b + 1` on D4's `ℕ∞` target distance. -/
theorem T1_2_robust_iff_targetDistance {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    RobustIdentifiable F group p (cardinalScope G b) ↔
      (b + 1 : ℕ∞) ≤ targetDistance F group p := by
  rw [T1_2_cardinal_robust_iff, T1_2_le_targetDistance_iff]
  simp only [T1_2_groupDistance_eq_GSep_card]
  exact forall_congr' (fun a => forall_congr' (fun c =>
    imp_congr_right (fun _ => by exact_mod_cast Iff.rfl)))

end PublicObjectivity.General

/- BEGIN P715 PublicObjectivity.Witnesses.Codes; original import prefix removed only. -/

namespace PublicObjectivity.Witnesses

/-- Three lawfully calibrated display occurrences, one per instrument, all
measuring the admitted Boolean world. -/
def displayTests : LawfulTests Bool (Fin 3) (fun _ => Unit) (Fin 3) where
  finiteWorlds := inferInstance
  inhabitedWorlds := inferInstance
  finiteInterventions := fun _ => inferInstance
  kind t := ⟨t, ()⟩
  Report _ := Bool
  Value _ := Bool
  raw _ w := w
  measurand _ w := w
  decode _ b := b
  calibrated _ _ := rfl
  record := { count := 1, fieldType := fun _ => Bool }
  field _ := 0
  fieldIdentification _ := rfl
  bridge _ b := b
  export_agrees _ _ := rfl

def displaySet : PublicTestSet displayTests := ⟨Finset.univ⟩

def independentGroup : Fin 3 → Fin 3 := id
def sharedGroup : Fin 3 → Unit := fun _ => ()

private theorem display_group_ne (a b : Bool) (hab : a ≠ b)
    (g : Fin 3) :
    codeword displaySet independentGroup a g ≠
      codeword displaySet independentGroup b g := by
  intro h
  have hv := congrFun h ⟨g, ⟨Finset.mem_univ _, rfl⟩⟩
  exact hab hv

private theorem shared_group_ne (a b : Bool) (hab : a ≠ b)
    (g : Unit) :
    codeword displaySet sharedGroup a g ≠
      codeword displaySet sharedGroup b g := by
  intro h
  have hv := congrFun h ⟨0, ⟨Finset.mem_univ _, rfl⟩⟩
  exact hab hv

/-- The D4-D6 group distance counts all three independent source groups. -/
theorem W_D4_2_group_distance_three :
    groupDistance displaySet independentGroup false true = 3 := by
  classical
  change ((Finset.univ.filter (fun g : Fin 3 =>
    codeword displaySet independentGroup false g ≠
    codeword displaySet independentGroup true g)).card) = 3
  simp [display_group_ne]

/-- The same three displays collapse to one shared failure group. -/
theorem W_D4_2_group_distance_one :
    groupDistance displaySet sharedGroup false true = 1 := by
  classical
  change ((Finset.univ.filter (fun g : Unit =>
    codeword displaySet sharedGroup false g ≠
    codeword displaySet sharedGroup true g)).card) = 1
  simp [shared_group_ne]

private theorem boolean_target_distance {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin 3 → G) :
    targetDistance displaySet group (id : Bool → Bool) =
      groupDistance displaySet group false true := by
  classical
  have hset : {d : ℕ∞ | ∃ a b : Bool, (id : Bool → Bool) a ≠ id b ∧
      d = groupDistance displaySet group a b} =
      {((groupDistance displaySet group false true : ℕ) : ℕ∞)} := by
    ext d
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      cases a <;> cases b <;> simp at hab ⊢
      · exact hammingDist_comm
          (codeword displaySet group true) (codeword displaySet group false)
    · intro hd
      have heq : d = groupDistance displaySet group false true := by simpa using hd
      exact ⟨false, true, by decide, heq⟩
  change sInf {d : ℕ∞ | ∃ a b : Bool, (id : Bool → Bool) a ≠ id b ∧
    d = groupDistance displaySet group a b} = _
  rw [hset]
  simp

/-- Exact D4-D6 target distances for the two group assignments. -/
theorem W_D4_2_D4_target_distances :
    targetDistance displaySet independentGroup (id : Bool → Bool) = 3 ∧
    targetDistance displaySet sharedGroup (id : Bool → Bool) = 1 := by
  constructor
  · rw [boolean_target_distance, W_D4_2_group_distance_three]
    rfl
  · rw [boolean_target_distance, W_D4_2_group_distance_one]
    rfl

/-- Three independently scoped group coordinates encode one Boolean target. -/
def tripleCode (b : Bool) : Fin 3 → Bool := fun _ => b

/-- All three displays share one corruptible upstream group coordinate. -/
def sharedCode (b : Bool) : Unit → (Fin 3 → Bool) := fun _ _ => b

/-- Known erasure uniquely recovers the target from surviving coordinates. -/
def ErasureUnique {G : Type*} [Fintype G] [DecidableEq G]
    {V : G → Type*} (c : Bool → (g : G) → V g) (b : ℕ) : Prop :=
  ∀ (E : Finset G), E.card ≤ b → ∀ a a' : Bool,
    (∀ g ∉ E, c a g = c a' g) → a = a'

/-- Unknown corruption uniquely decodes every report within the budget. -/
def CorruptionUnique {G : Type*} [Fintype G] [DecidableEq G]
    {V : G → Type*} [∀ g, DecidableEq (V g)]
    (c : Bool → (g : G) → V g) (b : ℕ) : Prop :=
  ∀ r : (g : G) → V g, ∀ a a' : Bool,
    hammingDist (c a) r ≤ b → hammingDist (c a') r ≤ b → a = a'

/-- W-D4-2: the independent triple has group distance three and exactly
the stated erasure and corruption thresholds. -/
theorem W_D4_2_triple_thresholds :
    hammingDist (tripleCode false) (tripleCode true) = 3 ∧
    ErasureUnique tripleCode 2 ∧ ¬ ErasureUnique tripleCode 3 ∧
    CorruptionUnique tripleCode 1 ∧ ¬ CorruptionUnique tripleCode 2 := by
  classical
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro E hE a a' hmatch
    by_contra hne
    have hall : ∀ g : Fin 3, g ∈ E := by
      intro g
      by_contra hg
      have hv := hmatch g hg
      cases a <;> cases a' <;> simp [tripleCode] at hv hne
    have hsubset : (Finset.univ : Finset (Fin 3)) ⊆ E := by
      intro g _; exact hall g
    have hc : 3 ≤ E.card := by
      simpa using Finset.card_le_card hsubset
    omega
  · intro h
    have hv := h Finset.univ (by decide) false true (by simp)
    exact Bool.false_ne_true hv
  · intro r a a' ha ha'
    by_contra hne
    have hd : hammingDist (tripleCode a) (tripleCode a') = 3 := by
      cases a <;> cases a' <;> simp at hne <;> decide
    have htri := hammingDist_triangle (tripleCode a) r (tripleCode a')
    rw [hammingDist_comm r] at htri
    omega
  · intro h
    let r : Fin 3 → Bool := fun i => decide (i = 0)
    have h0 : hammingDist (tripleCode false) r ≤ 2 := by decide
    have h1 : hammingDist (tripleCode true) r ≤ 2 := by decide
    exact Bool.false_ne_true (h r false true h0 h1)

/-- W-D4-2: one shared source gives one group coordinate, distance one,
and cannot tolerate one arbitrary corruption. -/
theorem W_D4_2_shared_source :
    hammingDist (sharedCode false) (sharedCode true) = 1 ∧
    ¬ CorruptionUnique sharedCode 1 := by
  classical
  refine ⟨by decide, ?_⟩
  intro h
  have h0 : hammingDist (sharedCode false) (sharedCode false) ≤ 1 := by simp
  have h1 : hammingDist (sharedCode true) (sharedCode false) ≤ 1 := by decide
  exact Bool.false_ne_true (h (sharedCode false) false true h0 h1)

end PublicObjectivity.Witnesses

namespace PublicObjectivity.Witnesses

/-- All group failures are prospectively admitted; cardinal budgets are
imposed separately by the decoding claim. -/
def allGroupFailures (G : Type*) [DecidableEq G] : FailureScope G where
  allowed _ := True

/-- One decoder must recover every world after every known erasure of at most
`b` D4 group coordinates. -/
def D4ErasureDecodable {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin 3 → G) (b : ℕ) : Prop :=
  ∃ decode : (E : Erasure (allGroupFailures G)) →
      ((g : G) → Option (Transcript displaySet group g)) → Bool,
    ∀ E, E.failed.card ≤ b → ∀ w : Bool,
      decode E (E.report (codeword displaySet group w)) = w

/-- One decoder must recover every world from every D4 corruption report of
at most `b` unknown group coordinates. -/
def D4CorruptionDecodable {G : Type*} [Fintype G] [DecidableEq G]
    (group : Fin 3 → G) (b : ℕ) : Prop :=
  ∃ decode : ((g : G) → Transcript displaySet group g) → Bool,
    ∀ (r : (g : G) → Transcript displaySet group g) (w : Bool),
      Corruption b (codeword displaySet group w) r → decode r = w

private theorem erasure_decoder_of_unique {G : Type*} [Fintype G]
    [DecidableEq G] (group : Fin 3 → G) (b : ℕ)
    (hunique : ∀ (E : Erasure (allGroupFailures G)), E.failed.card ≤ b →
      ∀ a a' : Bool,
        E.report (codeword displaySet group a) =
          E.report (codeword displaySet group a') → a = a') :
    D4ErasureDecodable group b := by
  classical
  let decode : (E : Erasure (allGroupFailures G)) →
      ((g : G) → Option (Transcript displaySet group g)) → Bool :=
    fun E r => if h : ∃ w : Bool, E.report (codeword displaySet group w) = r
      then Classical.choose h else false
  refine ⟨decode, ?_⟩
  intro E hE w
  have hex : ∃ w' : Bool, E.report (codeword displaySet group w') =
      E.report (codeword displaySet group w) := ⟨w, rfl⟩
  change (if h : ∃ w' : Bool, E.report (codeword displaySet group w') =
      E.report (codeword displaySet group w) then Classical.choose h else false) = w
  rw [dif_pos hex]
  exact hunique E hE _ w (Classical.choose_spec hex)

private theorem corruption_decoder_of_unique {G : Type*} [Fintype G]
    [DecidableEq G] (group : Fin 3 → G) (b : ℕ)
    (hunique : ∀ r : (g : G) → Transcript displaySet group g,
      ∀ a a' : Bool, Corruption b (codeword displaySet group a) r →
        Corruption b (codeword displaySet group a') r → a = a') :
    D4CorruptionDecodable group b := by
  classical
  let decode : ((g : G) → Transcript displaySet group g) → Bool :=
    fun r => if h : ∃ w : Bool, Corruption b (codeword displaySet group w) r
      then Classical.choose h else false
  refine ⟨decode, ?_⟩
  intro r w hw
  have hex : ∃ w' : Bool, Corruption b (codeword displaySet group w') r :=
    ⟨w, hw⟩
  change (if h : ∃ w' : Bool, Corruption b (codeword displaySet group w') r
    then Classical.choose h else false) = w
  rw [dif_pos hex]
  exact hunique r _ w (Classical.choose_spec hex) hw

private def independentProjection
    (r : (g : Fin 3) → Transcript displaySet independentGroup g) :
    Fin 3 → Bool :=
  fun g => r g ⟨g, ⟨Finset.mem_univ _, rfl⟩⟩

private theorem projected_corruption (b : ℕ) (w : Bool)
    (r : (g : Fin 3) → Transcript displaySet independentGroup g)
    (h : Corruption b (codeword displaySet independentGroup w) r) :
    hammingDist (tripleCode w) (independentProjection r) ≤ b := by
  classical
  rcases h with ⟨failed, hcard, hagree⟩
  change (Finset.univ.filter (fun g : Fin 3 =>
    tripleCode w g ≠ independentProjection r g)).card ≤ b
  have hsub : (Finset.univ.filter (fun g : Fin 3 =>
      tripleCode w g ≠ independentProjection r g)) ⊆ failed := by
    intro g hg
    by_contra hnot
    have heq := congrFun (hagree g hnot)
      ⟨g, ⟨Finset.mem_univ _, rfl⟩⟩
    exact (Finset.mem_filter.mp hg).2 (by
      simpa [independentProjection, tripleCode] using heq.symm)
  exact (Finset.card_le_card hsub).trans hcard

/-- W-D4-2: the actual D4 grouped code has a decoder after two known
erasures, and none after three known erasures. -/
theorem W_D4_2_D4_erasure_threshold :
    D4ErasureDecodable independentGroup 2 ∧
      ¬ D4ErasureDecodable independentGroup 3 := by
  constructor
  · apply erasure_decoder_of_unique
    intro E hE a a' hreport
    apply W_D4_2_triple_thresholds.2.1 E.failed hE a a'
    intro g hg
    have hgroup := congrFun hreport g
    have htrans : codeword displaySet independentGroup a g =
        codeword displaySet independentGroup a' g := by
      simpa [Erasure.report, hg] using hgroup
    exact congrFun htrans ⟨g, ⟨Finset.mem_univ _, rfl⟩⟩
  · intro h
    let E : Erasure (allGroupFailures (Fin 3)) := ⟨Finset.univ, trivial⟩
    obtain ⟨decode, hdecode⟩ := h
    have hE : E.failed.card ≤ 3 := by decide
    have hsame : E.report (codeword displaySet independentGroup false) =
        E.report (codeword displaySet independentGroup true) := by
      funext g
      simp [Erasure.report, E]
    have hfalse := hdecode E hE false
    have htrue := hdecode E hE true
    rw [hsame] at hfalse
    exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- W-D4-2: the actual D4 grouped code corrects one unknown corruption,
but no decoder can correct two. -/
theorem W_D4_2_D4_corruption_threshold :
    D4CorruptionDecodable independentGroup 1 ∧
      ¬ D4CorruptionDecodable independentGroup 2 := by
  constructor
  · apply corruption_decoder_of_unique
    intro r a a' ha ha'
    exact W_D4_2_triple_thresholds.2.2.2.1
      (independentProjection r) a a'
      (projected_corruption 1 a r ha)
      (projected_corruption 1 a' r ha')
  · intro h
    let r : (g : Fin 3) → Transcript displaySet independentGroup g :=
      fun g => if g = 0 then codeword displaySet independentGroup true g
        else codeword displaySet independentGroup false g
    have hfalse : Corruption 2 (codeword displaySet independentGroup false) r := by
      refine ⟨{0}, by decide, ?_⟩
      intro g hg
      have hneq : g ≠ 0 := by simpa using hg
      simp [r, hneq]
    have htrue : Corruption 2 (codeword displaySet independentGroup true) r := by
      refine ⟨{1, 2}, by decide, ?_⟩
      intro g hg
      have hg0 : g = 0 := by fin_cases g <;> simp_all
      subst g
      simp [r]
    obtain ⟨decode, hdecode⟩ := h
    exact Bool.false_ne_true ((hdecode r false hfalse).symm.trans
      (hdecode r true htrue))

/-- W-D4-2: one shared upstream group cannot correct even one D4
corruption, since both worlds admit the same corrupted report. -/
theorem W_D4_2_D4_shared_corruption_failure :
    ¬ D4CorruptionDecodable sharedGroup 1 := by
  intro h
  let r := codeword displaySet sharedGroup false
  have hfalse : Corruption 1 (codeword displaySet sharedGroup false) r := by
    refine ⟨Finset.univ, by decide, ?_⟩
    intro g hg
    simp at hg
  have htrue : Corruption 1 (codeword displaySet sharedGroup true) r := by
    refine ⟨Finset.univ, by decide, ?_⟩
    intro g hg
    simp at hg
  obtain ⟨decode, hdecode⟩ := h
  exact Bool.false_ne_true ((hdecode r false hfalse).symm.trans
    (hdecode r true htrue))

end PublicObjectivity.Witnesses

namespace PublicObjectivity.Witnesses

/-- The D4-D6 target-distance formula for a binary target code. -/
noncomputable def binaryTargetDistance {G : Type*} [Fintype G]
    [DecidableEq G] {V : G → Type*} [∀ g, DecidableEq (V g)]
    (c : Bool → (g : G) → V g) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ a b : Bool, a ≠ b ∧ d = hammingDist (c a) (c b)}

private theorem binary_target_distance_eq {G : Type*} [Fintype G]
    [DecidableEq G] {V : G → Type*} [∀ g, DecidableEq (V g)]
    (c : Bool → (g : G) → V g) :
    binaryTargetDistance c = hammingDist (c false) (c true) := by
  classical
  have hset : {d : ℕ∞ | ∃ a b : Bool, a ≠ b ∧
      d = hammingDist (c a) (c b)} =
      {((hammingDist (c false) (c true) : ℕ) : ℕ∞)} := by
    ext d
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      cases a <;> cases b <;> simp at hab ⊢
      · exact hammingDist_comm (c true) (c false)
    · intro hd
      have heq : d = hammingDist (c false) (c true) := by simpa using hd
      exact ⟨false, true, by decide, heq⟩
  change sInf {d : ℕ∞ | ∃ a b : Bool, a ≠ b ∧
    d = hammingDist (c a) (c b)} = _
  rw [hset]
  simp

/-- W-D4-2: the exact target distances are three independent groups and
one shared-source group; these use the `ℕ∞` constant-target convention. -/
theorem W_D4_2_target_distances :
    binaryTargetDistance tripleCode = 3 ∧
    binaryTargetDistance sharedCode = 1 := by
  constructor
  · rw [binary_target_distance_eq]
    decide
  · rw [binary_target_distance_eq]
    decide

end PublicObjectivity.Witnesses

/- BEGIN P715 PublicObjectivity.General.Decoding; original import prefix removed only. -/

namespace PublicObjectivity.General

universe u v w x y z

/-- D4-T2.1: D4's corruption relation is exactly the Hamming-distance
ball of the declared radius. -/
theorem corruption_iff_hamming_le {G : Type y} [Fintype G]
    [DecidableEq G] {Code : G → Type z}
    [∀ g, DecidableEq (Code g)]
    (original report : (g : G) → Code g) (b : ℕ) :
    Corruption b original report ↔ hammingDist original report ≤ b := by
  classical
  constructor
  · rintro ⟨failed, hcard, hagree⟩
    change (Finset.univ.filter (fun g : G =>
      original g ≠ report g)).card ≤ b
    have hsub : (Finset.univ.filter (fun g : G =>
        original g ≠ report g)) ⊆ failed := by
      intro g hg
      by_contra hnot
      exact (Finset.mem_filter.mp hg).2 (hagree g hnot).symm
    exact (Finset.card_le_card hsub).trans hcard
  · intro h
    change (Finset.univ.filter (fun g : G =>
      original g ≠ report g)).card ≤ b at h
    refine ⟨Finset.univ.filter (fun g : G => original g ≠ report g), h, ?_⟩
    intro g hg
    by_contra hne
    exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩)

/-- At distance at most `2b`, two dependent-product codewords have one
common report within `b` corruptions of each. -/
private theorem common_corrupted_report {G : Type y} [Fintype G]
    [DecidableEq G] {Code : G → Type z}
    [∀ g, DecidableEq (Code g)]
    (x y : (g : G) → Code g) (b : ℕ)
    (hxy : hammingDist x y ≤ 2 * b) :
    ∃ r : (g : G) → Code g,
      Corruption b x r ∧ Corruption b y r := by
  classical
  let D : Finset G := Finset.univ.filter (fun g => x g ≠ y g)
  have hD : D.card ≤ 2 * b := by simpa [D, hammingDist] using hxy
  by_cases hsmall : D.card ≤ b
  · refine ⟨x, ?_, ?_⟩
    · refine ⟨∅, by simp, ?_⟩
      intro g hg
      rfl
    · refine ⟨D, hsmall, ?_⟩
      intro g hg
      have heq : x g = y g := by
        by_contra hne
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact heq
  · have hb : b ≤ D.card := by omega
    obtain ⟨A, hAD, hAcard⟩ := Finset.exists_subset_card_eq hb
    let r : (g : G) → Code g := fun g => if g ∈ A then x g else y g
    have hrest : (D \ A).card ≤ b := by
      rw [Finset.card_sdiff_of_subset hAD]
      omega
    refine ⟨r, ?_, ?_⟩
    · refine ⟨D \ A, hrest, ?_⟩
      intro g hg
      by_cases hga : g ∈ A
      · simp [r, hga]
      · have hgD : g ∉ D := by
          intro hmem
          exact hg (Finset.mem_sdiff.mpr ⟨hmem, hga⟩)
        have heq : x g = y g := by
          by_contra hne
          exact hgD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [r, hga, heq]
    · refine ⟨A, by omega, ?_⟩
      intro g hg
      simp [r, hg]

/-- D4-T2.1: one report within `b` corruptions of two codewords can carry
only one target value exactly at the `2b+1` target-distance threshold. -/
theorem T2_1_pairwise_uniqueness_iff {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    (∀ (r : (γ : G) → Transcript F group γ) (a c : W),
      Corruption b (codeword F group a) r →
      Corruption b (codeword F group c) r → p a = p c) ↔
      (2 * b + 1 : ℕ∞) ≤ targetDistance F group p := by
  classical
  constructor
  · intro hunique
    apply (T1_2_le_targetDistance_iff F group p _).mpr
    intro a c hac
    by_contra hnot
    have hnat : groupDistance F group a c ≤ 2 * b := by
      have hlt : (groupDistance F group a c : ℕ∞) < (2 * b + 1 : ℕ∞) :=
        lt_of_not_ge hnot
      have hltNat : groupDistance F group a c < 2 * b + 1 := by
        exact_mod_cast hlt
      omega
    obtain ⟨r, ha, hc⟩ := common_corrupted_report
      (codeword F group a) (codeword F group c) b (by
        simpa only [groupDistance] using hnat)
    exact hac (hunique r a c ha hc)
  · intro hdist r a c ha hc
    by_contra hac
    have hmin := (T1_2_le_targetDistance_iff F group p _).mp hdist a c hac
    have hminNat : 2 * b + 1 ≤ groupDistance F group a c := by
      exact_mod_cast hmin
    have htri := hammingDist_triangle
      (codeword F group a) r (codeword F group c)
    have ha' := (corruption_iff_hamming_le _ _ b).mp ha
    have hc' := (corruption_iff_hamming_le _ _ b).mp hc
    rw [hammingDist_comm r] at htri
    have heq : groupDistance F group a c =
        hammingDist (codeword F group a) (codeword F group c) := rfl
    rw [heq] at hminNat
    omega

/-- D4-T2.1: a single decoder for every bounded corruption report exists
exactly at the target-relative `2b+1` threshold. The default value outside
the admissible report set comes from D4's nonempty admitted world carrier. -/
theorem T2_1_corruption_decoder_iff {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    (∃ dec : ((γ : G) → Transcript F group γ) → T,
      ∀ (a : W) (r : (γ : G) → Transcript F group γ),
        Corruption b (codeword F group a) r → dec r = p a) ↔
      (2 * b + 1 : ℕ∞) ≤ targetDistance F group p := by
  classical
  rw [← T2_1_pairwise_uniqueness_iff]
  constructor
  · rintro ⟨dec, hdec⟩ r a c ha hc
    exact (hdec a r ha).symm.trans (hdec c r hc)
  · intro hunique
    let w0 : W := Classical.choice D.inhabitedWorlds
    let dec : ((γ : G) → Transcript F group γ) → T :=
      fun r => if h : ∃ a : W, Corruption b (codeword F group a) r
        then p (Classical.choose h) else p w0
    refine ⟨dec, ?_⟩
    intro a r ha
    have hex : ∃ c : W, Corruption b (codeword F group c) r := ⟨a, ha⟩
    change (if h : ∃ c : W, Corruption b (codeword F group c) r
      then p (Classical.choose h) else p w0) = p a
    rw [dif_pos hex]
    exact hunique r _ a (Classical.choose_spec hex) ha

end PublicObjectivity.General

namespace PublicObjectivity.General

universe u v w x y

/-- Two erased dependent-product reports agree exactly when their worlds
have the same readings on every surviving public test. -/
theorem erasure_report_eq_iff_kernel {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {scope : FailureScope G} (E : Erasure scope) (a c : W) :
    E.report (codeword F group a) = E.report (codeword F group c) ↔
      publicKernel (surviving F group E.failed) a c := by
  classical
  constructor
  · intro heq t ht
    have hsurv := Finset.mem_filter.mp ht
    have hgroup := congrFun heq (group t)
    have htrans : codeword F group a (group t) =
        codeword F group c (group t) := by
      simpa [Erasure.report, hsurv.2] using hgroup
    have hvalue : D.measurand t a = D.measurand t c := by
      simpa only [codeword] using congrFun htrans
        (⟨t, hsurv.1, rfl⟩ :
          {s : Test // s ∈ F.tests ∧ group s = group t})
    exact hvalue
  · intro hker
    funext γ
    by_cases hfailed : γ ∈ E.failed
    · simp [Erasure.report, hfailed]
    · simp only [Erasure.report, if_neg hfailed, Option.some.injEq]
      funext t
      have ht : t.1 ∈ (surviving F group E.failed).tests := by
        apply Finset.mem_filter.mpr
        refine ⟨t.2.1, ?_⟩
        simpa [t.2.2] using hfailed
      exact hker t.1 ht

/-- D4-T2.2: a decoder receives both the known allowed erasure and its
dependent-product report. -/
def ErasureDecodable {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (scope : FailureScope G) : Prop :=
  ∃ dec : (E : Erasure scope) →
      ((γ : G) → Option (Transcript F group γ)) → T,
    ∀ (E : Erasure scope) (a : W),
      dec E (E.report (codeword F group a)) = p a

/-- D4-T2.2: decoding every allowed known erasure is equivalent to robust
identifiability through the surviving public tests. -/
theorem T2_2_erasure_decoder_iff_robust {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y} [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (scope : FailureScope G) :
    ErasureDecodable F group p scope ↔
      RobustIdentifiable F group p scope := by
  classical
  constructor
  · rintro ⟨dec, hdec⟩ Φ hΦ a c hker
    let E : Erasure scope := ⟨Φ, hΦ⟩
    have heq : E.report (codeword F group a) =
        E.report (codeword F group c) :=
      (erasure_report_eq_iff_kernel F group E a c).mpr hker
    exact (hdec E a).symm.trans (heq ▸ hdec E c)
  · intro hrobust
    let w0 : W := Classical.choice D.inhabitedWorlds
    let dec : (E : Erasure scope) →
        ((γ : G) → Option (Transcript F group γ)) → T :=
      fun E r => if h : ∃ a : W, E.report (codeword F group a) = r
        then p (Classical.choose h) else p w0
    refine ⟨dec, ?_⟩
    intro E a
    have hex : ∃ c : W, E.report (codeword F group c) =
        E.report (codeword F group a) := ⟨a, rfl⟩
    change (if h : ∃ c : W, E.report (codeword F group c) =
      E.report (codeword F group a) then p (Classical.choose h) else p w0) = p a
    rw [dif_pos hex]
    exact hrobust E.failed E.allowed _ a
      ((erasure_report_eq_iff_kernel F group E _ a).mp
        (Classical.choose_spec hex))

/-- D4-T2.2: at cardinal failure level `b`, a known-erasure decoder
exists exactly when D4 target distance is at least `b+1`. -/
theorem T2_2_erasure_decoder_iff_distance {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ) :
    ErasureDecodable F group p (cardinalScope G b) ↔
      (b + 1 : ℕ∞) ≤ targetDistance F group p := by
  exact (T2_2_erasure_decoder_iff_robust F group p _).trans
    (T1_2_robust_iff_targetDistance F group p b)

/-- D4-T2.3: between the two target-distance thresholds, known erasures
decode at level `b` and unknown corruptions do not. -/
theorem T2_3_erasure_without_corruption {W : Type u} {I : Type v}
    {U : I → Type w} {Test : Type x} [DecidableEq Test]
    {D : LawfulTests W I U Test} {G : Type y}
    [Fintype G] [DecidableEq G]
    (F : PublicTestSet D) (group : Test → G)
    {T : Type*} (p : W → T) (b : ℕ)
    (hlow : (b + 1 : ℕ∞) ≤ targetDistance F group p)
    (hhigh : targetDistance F group p < (2 * b + 1 : ℕ∞)) :
    ErasureDecodable F group p (cardinalScope G b) ∧
      ¬ (∃ dec : ((γ : G) → Transcript F group γ) → T,
        ∀ (a : W) (r : (γ : G) → Transcript F group γ),
          Corruption b (codeword F group a) r → dec r = p a) := by
  constructor
  · exact (T2_2_erasure_decoder_iff_distance F group p b).mpr hlow
  · intro hdec
    have hbound := (T2_1_corruption_decoder_iff F group p b).mp hdec
    exact (not_le_of_gt hhigh) hbound

/-- W-D4-2 instantiates T2.3 at `b = 2`: distance three tolerates two
known erasures but cannot correct two unknown corruptions. -/
theorem T2_3_triple_instance :
    ErasureDecodable Witnesses.displaySet Witnesses.independentGroup
      (id : Bool → Bool) (cardinalScope (Fin 3) 2) ∧
      ¬ (∃ dec : ((γ : Fin 3) →
          Transcript Witnesses.displaySet Witnesses.independentGroup γ) → Bool,
        ∀ (a : Bool) (r : (γ : Fin 3) →
            Transcript Witnesses.displaySet Witnesses.independentGroup γ),
          Corruption 2 (codeword Witnesses.displaySet
            Witnesses.independentGroup a) r → dec r = a) := by
  apply T2_3_erasure_without_corruption Witnesses.displaySet
    Witnesses.independentGroup (id : Bool → Bool) 2
  · rw [Witnesses.W_D4_2_D4_target_distances.1]
    norm_num
  · rw [Witnesses.W_D4_2_D4_target_distances.1]
    norm_num

end PublicObjectivity.General

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `NativeXIVSourcePort do throwError "P718 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[(`SixBirdsIII.ImageOf, "DEFINITION"),
    (`SixBirdsIII.qImage, "DEFINITION"),
    (`SixBirdsIII.DescendsToImage, "DEFINITION"),
    (`SixBirdsIII.FiberConst, "DEFINITION"),
    (`SixBirdsIII.descent_through_quotient, "THEOREM"),
    (`LessMore.FactorsThrough, "DEFINITION"),
    (`LessMore.FiberConstant, "DEFINITION"),
    (`LessMore.Coarsens, "DEFINITION"),
    (`LessMore.KernelRefines, "DEFINITION"),
    (`LessMore.coarsens_refl, "THEOREM"),
    (`LessMore.coarsens_trans, "THEOREM"),
    (`LessMore.kernelRefines_refl, "THEOREM"),
    (`LessMore.kernelRefines_trans, "THEOREM"),
    (`LessMore.factorsThrough_implies_fiberConstant, "THEOREM"),
    (`LessMore.fiberConstant_implies_factorsThrough, "THEOREM"),
    (`LessMore.fiberConstant_iff_factorsThrough, "THEOREM"),
    (`LessMore.factor_unique_on_image, "THEOREM"),
    (`LessMore.coarsens_implies_kernelRefines, "THEOREM"),
    (`LessMore.kernelRefines_implies_coarsens, "THEOREM"),
    (`LessMore.coarsens_iff_kernelRefines, "THEOREM"),
    (`LessMore.factorsThrough_of_coarsens, "THEOREM"),
    (`PublicObjectivity.PublicRecord, "INDUCTIVE"),
    (`PublicObjectivity.PublicRecord.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.LawfulTests, "INDUCTIVE"),
    (`PublicObjectivity.LawfulTests.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.LawfulTests.recorded_eq_measurand, "THEOREM"),
    (`PublicObjectivity.PublicTestSet, "INDUCTIVE"),
    (`PublicObjectivity.PublicTestSet.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.FixedStage, "INDUCTIVE"),
    (`PublicObjectivity.FixedStage.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.pooled, "DEFINITION"),
    (`PublicObjectivity.publicKernel, "DEFINITION"),
    (`PublicObjectivity.Identifiable, "DEFINITION"),
    (`PublicObjectivity.TSep, "DEFINITION"),
    (`PublicObjectivity.GSep, "DEFINITION"),
    (`PublicObjectivity.FailureScope, "INDUCTIVE"),
    (`PublicObjectivity.FailureScope.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.SourceIndependence, "INDUCTIVE"),
    (`PublicObjectivity.SourceIndependence.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.StatisticalIndependence, "INDUCTIVE"),
    (`PublicObjectivity.StatisticalIndependence.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.Erasure, "INDUCTIVE"),
    (`PublicObjectivity.Erasure.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.Erasure.report, "DEFINITION"),
    (`PublicObjectivity.Corruption, "DEFINITION"),
    (`PublicObjectivity.Transcript, "DEFINITION"),
    (`PublicObjectivity.codeword, "DEFINITION"),
    (`PublicObjectivity.groupDistance, "DEFINITION"),
    (`PublicObjectivity.targetDistance, "DEFINITION"),
    (`PublicObjectivity.targetDistance_constant_top, "THEOREM"),
    (`PublicObjectivity.TestSchedule, "INDUCTIVE"),
    (`PublicObjectivity.TestSchedule.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.PublicTransport, "INDUCTIVE"),
    (`PublicObjectivity.PublicTransport.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.Decision, "INDUCTIVE"),
    (`PublicObjectivity.Decision.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.Verified, "DEFINITION"),
    (`PublicObjectivity.ExecutionRecord, "INDUCTIVE"),
    (`PublicObjectivity.ExecutionRecord.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.Covered, "DEFINITION"),
    (`PublicObjectivity.OperationallySufficient, "DEFINITION"),
    (`PublicObjectivity.Certificate, "INDUCTIVE"),
    (`PublicObjectivity.Certificate.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.CostModel, "INDUCTIVE"),
    (`PublicObjectivity.CostModel.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.certificateCost, "DEFINITION"),
    (`PublicObjectivity.sharedCost, "DEFINITION"),
    (`PublicObjectivity.individualCost, "DEFINITION"),
    (`PublicObjectivity.transportCost, "DEFINITION"),
    (`PublicObjectivity.withdrawalCost, "DEFINITION"),
    (`PublicObjectivity.BudgetSchedule, "INDUCTIVE"),
    (`PublicObjectivity.BudgetSchedule.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.BudgetSchedule.cumulative, "DEFINITION"),
    (`PublicObjectivity.GrowingSystem, "INDUCTIVE"),
    (`PublicObjectivity.GrowingSystem.mk, "CONSTRUCTOR"),
    (`PublicObjectivity.GrowingSystem.stageCertificate, "DEFINITION"),
    (`PublicObjectivity.GrowingSystem.acquired, "DEFINITION"),
    (`PublicObjectivity.GrowingSystem.cumulativeAdapters, "DEFINITION"),
    (`PublicObjectivity.GrowingSystem.requiredCost, "DEFINITION"),
    (`PublicObjectivity.GrowingSystem.FreshForcing, "DEFINITION"),
    (`PublicObjectivity.GrowingSystem.PairwiseForcing, "DEFINITION"),
    (`PublicObjectivity.General.pooled_eq_iff, "THEOREM"),
    (`PublicObjectivity.General.T0_1_identifiable_iff_separators, "THEOREM"),
    (`PublicObjectivity.General.T0_1_unique_factor, "THEOREM"),
    (`PublicObjectivity.General.T0_1_L1_adapter, "THEOREM"),
    (`PublicObjectivity.General.T0_2_recorded_pooled, "THEOREM"),
    (`PublicObjectivity.General.surviving, "DEFINITION"),
    (`PublicObjectivity.General.RobustIdentifiable, "DEFINITION"),
    (`PublicObjectivity.General.T1_1_robust_iff_surviving_separator, "THEOREM"),
    (`PublicObjectivity.General.cardinalScope, "DEFINITION"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.General.group_coord_ne_iff_sep, "THEOREM"),
    (`PublicObjectivity.General.T1_2_groupDistance_eq_GSep_card, "THEOREM"),
    (`PublicObjectivity.General.T1_2_le_targetDistance_iff, "THEOREM"),
    (`PublicObjectivity.General.T1_2_cardinal_robust_iff, "THEOREM"),
    (`PublicObjectivity.General.T1_2_robust_iff_targetDistance, "THEOREM"),
    (`PublicObjectivity.Witnesses.displayTests, "DEFINITION"),
    (`PublicObjectivity.Witnesses.displaySet, "DEFINITION"),
    (`PublicObjectivity.Witnesses.independentGroup, "DEFINITION"),
    (`PublicObjectivity.Witnesses.sharedGroup, "DEFINITION"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.Witnesses.display_group_ne, "THEOREM"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.Witnesses.shared_group_ne, "THEOREM"),
    (`PublicObjectivity.Witnesses.W_D4_2_group_distance_three, "THEOREM"),
    (`PublicObjectivity.Witnesses.W_D4_2_group_distance_one, "THEOREM"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.Witnesses.boolean_target_distance, "THEOREM"),
    (`PublicObjectivity.Witnesses.W_D4_2_D4_target_distances, "THEOREM"),
    (`PublicObjectivity.Witnesses.tripleCode, "DEFINITION"),
    (`PublicObjectivity.Witnesses.sharedCode, "DEFINITION"),
    (`PublicObjectivity.Witnesses.ErasureUnique, "DEFINITION"),
    (`PublicObjectivity.Witnesses.CorruptionUnique, "DEFINITION"),
    (`PublicObjectivity.Witnesses.W_D4_2_triple_thresholds, "THEOREM"),
    (`PublicObjectivity.Witnesses.W_D4_2_shared_source, "THEOREM"),
    (`PublicObjectivity.Witnesses.allGroupFailures, "DEFINITION"),
    (`PublicObjectivity.Witnesses.D4ErasureDecodable, "DEFINITION"),
    (`PublicObjectivity.Witnesses.D4CorruptionDecodable, "DEFINITION"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.Witnesses.erasure_decoder_of_unique, "THEOREM"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.Witnesses.corruption_decoder_of_unique, "THEOREM"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.Witnesses.independentProjection, "DEFINITION"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.Witnesses.projected_corruption, "THEOREM"),
    (`PublicObjectivity.Witnesses.W_D4_2_D4_erasure_threshold, "THEOREM"),
    (`PublicObjectivity.Witnesses.W_D4_2_D4_corruption_threshold, "THEOREM"),
    (`PublicObjectivity.Witnesses.W_D4_2_D4_shared_corruption_failure, "THEOREM"),
    (`PublicObjectivity.Witnesses.binaryTargetDistance, "DEFINITION"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.Witnesses.binary_target_distance_eq, "THEOREM"),
    (`PublicObjectivity.Witnesses.W_D4_2_target_distances, "THEOREM"),
    (`PublicObjectivity.General.corruption_iff_hamming_le, "THEOREM"),
    (mkPrivateNameCore env.mainModule `PublicObjectivity.General.common_corrupted_report, "THEOREM"),
    (`PublicObjectivity.General.T2_1_pairwise_uniqueness_iff, "THEOREM"),
    (`PublicObjectivity.General.T2_1_corruption_decoder_iff, "THEOREM"),
    (`PublicObjectivity.General.erasure_report_eq_iff_kernel, "THEOREM"),
    (`PublicObjectivity.General.ErasureDecodable, "DEFINITION"),
    (`PublicObjectivity.General.T2_2_erasure_decoder_iff_robust, "THEOREM"),
    (`PublicObjectivity.General.T2_2_erasure_decoder_iff_distance, "THEOREM"),
    (`PublicObjectivity.General.T2_3_erasure_without_corruption, "THEOREM"),
    (`PublicObjectivity.General.T2_3_triple_instance, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P718 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P718 wrong kind {n}: {actual}, wanted {wanted}"
    if info.isUnsafe || info.isPartial then throwError "P718 unsafe/partial {n}"
    logInfo m!"P718_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P718 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P718 unexpected axiom {n}"
  logInfo m!"P718_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P718_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

#print axioms PublicObjectivity.General.T0_1_L1_adapter
#print axioms PublicObjectivity.General.T1_2_robust_iff_targetDistance
#print axioms PublicObjectivity.General.T2_2_erasure_decoder_iff_distance
#print axioms PublicObjectivity.General.T2_1_corruption_decoder_iff
