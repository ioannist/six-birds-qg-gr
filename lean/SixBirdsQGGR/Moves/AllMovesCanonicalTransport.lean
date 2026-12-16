import SixBirdsQGGR.Moves.ModuleCanonicalAffine
import SixBirdsQGGR.Moves.TriangleCanonicalAffine
import SixBirdsQGGR.Moves.CanonicalNormalization

/-!
P4405 SOURCE ONLY. Original T7.COVERAGE: full MODULE ambient/new-row assembly,
all SIX actual schema dictionaries, and their chosen-mask normalizer returns
on the SAME arbitrary global affine input stage. No desired transport law is
a record field or a premise of the actual schema/Primitive/admission returns.

The source rational capacities are replayed only to earn actual target
selectors. Every coefficient identity and every arbitrary-REAL return is
independent of that rational point. Native/admission runtime, output metadata,
whole-word synchronization/enumeration and full COVERAGE remain separate.
No Lean/lake/objects/tests/reviews/subagents/canonical edits were performed.
-/
noncomputable section
open scoped BigOperators Classical List
namespace SixBirdsQGGR.Moves.AllMovesCanonicalTransport
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey FixedInverseTemplates
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open FiniteTopologyKey RawCanonicalTransport RawCanonicalIndexGeometry
open ModuleCanonicalAffine TriangleCanonicalAffine
variable {g h out : Data}

def schemaFamily {g : Data} : Schema g → Family
  | .series .. => .series
  | .module .. => .module
  | .zeroColumn .. => .zeroColumn
  | .inseparable .. => .inseparable
  | .delta .. => .delta
  | .star .. => .star

/-! FULL MODULE: the target interior order is the actual source algorithm order.
All ambient occurrences and the single new output coordinate are retained. -/
def modulePositions (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (hM : M <+ GraphAcceptance.freeNodes g) :
    Fin (((actualFrame g).moduleOutside M).length + 1) ≃
      Fin (((actualFrame (representative i)).moduleOutside (targetInterior i M)).length + 1) :=
  appendPositions (moduleOutsidePositions (representative_geometry i) M (targetInterior i M)
    (interior_contains i M hM))

theorem module_coeff (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v)
    (swap : Bool) (chosen : Fin (moduleAssignments M).length)
    (j : Fin (Schema.module (g := g) M u v chosen).rawSize) (k : Occurrence g) :
    (targetSchema i M u v d.sublist swap chosen).rawMap.coeff (modulePositions i M d.sublist j)
      (sourceOccurrences i k) = (Schema.module (g := g) M u v chosen).rawMap.coeff j k := by
  dsimp only [targetSchema,Schema.rawMap,moduleMap,modulePositions]
  exact replaceMap_coeff (sourceOccurrences i) ((actualFrame g).moduleOutside M)
      ((actualFrame (representative i)).moduleOutside (targetInterior i M))
      (moduleOutsidePositions (representative_geometry i) M (targetInterior i M)
        (interior_contains i M d.sublist))
      (moduleOutsidePositions_get (representative_geometry i) M (targetInterior i M)
        (interior_contains i M d.sublist))
      (fun _ : Fin 1 => moduleRows (actualFrame g) M v chosen)
      (fun _ : Fin 1 => moduleRows (actualFrame (representative i)) (targetInterior i M)
        (rightPort i u v swap) (assignmentIndexEquiv i M d.sublist swap chosen))
      (fun _ k => moduleRows_coeff i M u v d swap chosen k) j k

theorem module_bias (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v)
    (swap : Bool) (chosen : Fin (moduleAssignments M).length)
    (j : Fin (Schema.module (g := g) M u v chosen).rawSize) :
    (targetSchema i M u v d.sublist swap chosen).rawMap.bias (modulePositions i M d.sublist j) =
      (Schema.module (g := g) M u v chosen).rawMap.bias j := rfl

theorem module_eval (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v)
    (swap : Bool) (chosen : Fin (moduleAssignments M).length) (x : Occurrence g → ℝ)
    (j : Fin (Schema.module (g := g) M u v chosen).rawSize) :
    (targetSchema i M u v d.sublist swap chosen).rawMap.evalReal (vector (sourceOccurrences i) x)
      (modulePositions i M d.sublist j) = (Schema.module (g := g) M u v chosen).rawMap.evalReal x j := by
  have hz : (targetSchema i M u v d.sublist swap chosen).rawMap.bias
      (modulePositions i M d.sublist j) = 0 := rfl
  have hz' : (Schema.module (g := g) M u v chosen).rawMap.bias j = 0 := rfl
  dsimp only [Affine.evalReal,Motzkin.rowValue]
  simp only [hz,hz',Rat.cast_zero,add_zero]
  rw [← (sourceOccurrences i).sum_comp (fun k =>
    ((targetSchema i M u v d.sublist swap chosen).rawMap.coeff (modulePositions i M d.sublist j) k : ℝ) *
      vector (sourceOccurrences i) x k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [module_coeff i M u v d swap chosen j k,vector_at]

theorem module_geometry (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (hM : M <+ GraphAcceptance.freeNodes g) (swap : Bool)
    (chosen : Fin (moduleAssignments M).length) :
    Geometry (Schema.module (g := g) M u v chosen).rawFrame
      (targetSchema i M u v hM swap chosen).rawFrame (modulePositions i M hM) (nameEquiv i) := by
  intro j
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j =>
    dsimp only [targetSchema,Schema.rawFrame,moduleFrame,modulePositions]
    erw [appendPositions_old (p := 1) (moduleOutsidePositions (representative_geometry i) M (targetInterior i M) (interior_contains i M hM)) j]
    dsimp only [Frame.append,Frame.restrict]
    repeat' rw [Equiv.symm_apply_apply]
    dsimp only [Sum.elim]
    rw [moduleOutsidePositions_get (representative_geometry i) M (targetInterior i M)
      (interior_contains i M hM) j]
    exact representative_geometry i (((actualFrame g).moduleOutside M).get j)
  | inr j =>
    dsimp only [targetSchema,Schema.rawFrame,moduleFrame,modulePositions]
    erw [appendPositions_new (p := 1) (moduleOutsidePositions (representative_geometry i) M (targetInterior i M) (interior_contains i M hM)) j]
    dsimp only [Frame.append]
    repeat' rw [Equiv.symm_apply_apply]
    dsimp only [Sum.elim]
    cases swap
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

theorem module_branch (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (M : List String)
    (u v : String) (d : FreshEquivariantGenerators.ModuleDomain g M u v)
    (swap : Bool) (chosen : Fin (moduleAssignments M).length) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (targetSchema i M u v d.sublist swap chosen).branch (vector (sourceOccurrences i) x) ↔
      Motzkin.RealSolution (Schema.module (g := g) M u v chosen).branch x :=
  moduleBranch_transport i M u v d swap chosen x

/-! The full six-case source dictionary: every law below is proved by the
actual constructor lemmas, with a single fixed target choice independent of x. -/
theorem six_family_dictionary (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (s : Schema g) (hs : s.Selectors) :
    ∃ (t : Schema (representative i)) (d : Fin s.rawSize ≃ Fin t.rawSize),
      schemaFamily t = schemaFamily s ∧ t.Selectors ∧ Geometry s.rawFrame t.rawFrame d (nameEquiv i) ∧
      (∀ j k, t.rawMap.coeff (d j) (sourceOccurrences i k) = s.rawMap.coeff j k) ∧
      (∀ j, t.rawMap.bias (d j) = s.rawMap.bias j) ∧
      ∀ x : Occurrence g → ℝ,
        Motzkin.RealSolution t.branch (vector (sourceOccurrences i) x) ↔ Motzkin.RealSolution s.branch x := by
  cases s with
  | series z a b c =>
    obtain ⟨r,ht⟩ := targetSeries_selectors i vg z a b c hs
    exact ⟨targetSeries i z a b r c,appendPositions (outsidePositions (representative_geometry i) z),
      rfl,ht,targetSeries_geometry i z a b r c hs,targetSeries_coeff i z a b r c,
      targetSeries_bias i z a b r c,targetSeries_branch i z a b r c⟩
  | module M u v chosen =>
    let d := sourceDomain M u v chosen hs
    let swap := swapGateways i u v
    exact ⟨targetSchema i M u v d.sublist swap chosen,modulePositions i M d.sublist,
      rfl,targetSchema_selectors i vg M u v chosen hs,module_geometry i M u v d.sublist swap chosen,
      module_coeff i M u v d swap chosen,module_bias i M u v d swap chosen,module_branch i M u v d swap chosen⟩
  | zeroColumn a z =>
    exact ⟨targetZero i a z,zeroPositions i a z,rfl,targetZero_selectors i ug a z hs,
      targetZero_geometry i a z,targetZero_coeff i a z,targetZero_bias i a z,targetZero_branch i a z⟩
  | inseparable u v z =>
    exact ⟨targetInseparable i u v z,inseparablePositions i u v z,rfl,targetInseparable_selectors i ug u v z hs,
      targetInseparable_geometry i u v z,targetInseparable_coeff i u v z,targetInseparable_bias i u v z,
      targetInseparable_branch i u v z⟩
  | delta u v w z a b c =>
    obtain ⟨o,hT,ht⟩ := actual_delta_choice i vg u v w z a b c hs
    have hS : u < v ∧ v < w := ⟨hs.1,hs.2.1⟩
    exact ⟨deltaSchema i u v w z a b c o,deltaOutputPositions (representative_geometry i) u v w o hS hT,
      rfl,ht,deltaSchema_geometry i u v w z a b c o hS hT,deltaSchema_coeff i u v w z a b c o hS hT,
      deltaSchema_bias i u v w z a b c o hS hT,deltaSchema_branch i u v w z a b c o⟩
  | star z u v w a b c =>
    obtain ⟨o,hT,ht⟩ := actual_star_choice i vg z u v w a b c hs
    exact ⟨starSchema i z u v w a b c o,starOutputPositions (representative_geometry i) z o,
      rfl,ht,starSchema_geometry i z u v w a b c o,starSchema_coeff i z u v w a b c o,
      starSchema_bias i z u v w a b c o,starSchema_branch i z u v w a b c o⟩

/-- A conclusion predicate only, never an assumed-law record or theorem premise.
The existential witnesses are chosen before either the real input or the mask. -/
def CompleteReturn (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (s : Schema g) : Prop :=
  ∃ (t : Schema (representative i)) (d : Fin s.rawSize ≃ Fin t.rawSize)
      (H : Geometry s.rawFrame t.rawFrame d (nameEquiv i)),
    schemaFamily t = schemaFamily s ∧ t.Selectors ∧
    (∀ j k, t.rawMap.coeff (d j) (sourceOccurrences i k) = s.rawMap.coeff j k) ∧
    (∀ j, t.rawMap.bias (d j) = s.rawMap.bias j) ∧
    (∀ (x : Occurrence g → ℝ) j,
      t.rawMap.evalReal (vector (sourceOccurrences i) x) (d j) = s.rawMap.evalReal x j) ∧
    (∀ x : Occurrence g → ℝ,
      Motzkin.RealSolution t.branch (vector (sourceOccurrences i) x) ↔ Motzkin.RealSolution s.branch x) ∧
    ∀ (N : ℕ) (C : Affine N g.weighted_edges.length),
      CanonicalNormalization.Returns H (s.rawMap.comp C)
        (t.rawMap.comp (CanonicalNormalization.inputStage (sourceOccurrences i) C)) ∧
      ∀ x : Fin N → ℝ,
        Motzkin.RealSolution
          (pullback (CanonicalNormalization.inputStage (sourceOccurrences i) C) t.branch) x ↔
        Motzkin.RealSolution (pullback C s.branch) x

/-- Actual all-six return; the source uniqueness premise is explicit here and
is earned from actual Primitive/admission below, not added there as a premise. -/
theorem all_schema_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (s : Schema g) (hs : s.Selectors) : CompleteReturn i s := by
  obtain ⟨t,d,hfamily,ht,H,hc,hb,hbranch⟩ := six_family_dictionary i vg ug s hs
  refine ⟨t,d,H,hfamily,ht,hc,hb,?_,hbranch,?_⟩
  · intro x j
    dsimp only [Affine.evalReal,Motzkin.rowValue]
    rw [hb]
    congr 1
    rw [← (sourceOccurrences i).sum_comp (fun k => (t.rawMap.coeff (d j) k : ℝ) *
      vector (sourceOccurrences i) x k)]
    apply Finset.sum_congr rfl
    intro k _
    rw [hc,vector_at]
  · intro N C
    refine ⟨CanonicalNormalization.composed_return (sourceOccurrences i) d (nameEquiv i)
      H s.rawMap t.rawMap hc hb C,?_⟩
    intro x
    rw [pullback_realSolution_iff,pullback_realSolution_iff,CanonicalNormalization.inputStage_eval]
    exact hbranch (C.evalReal x)

/-- Original accepted Primitive entry point. Structural validity and global
proper-query uniqueness are earned from its ACTUAL acceptance guard. The
original source/move/output are retained, independently of the real return. -/
theorem primitive_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (p : FreshEquivariantGenerators.Primitive g out) :
    ∃ s : Schema g, s.move = p.move ∧ s.Selectors ∧ out = s.normalizedData ∧ CompleteReturn i s := by
  obtain ⟨s,hm,hs,hbranch,hpost,hraw,hbuild,hcell,hout,hrows⟩ :=
    FreshAffineSchema.primitive_affine_extraction p
  exact ⟨s,hm,hs,hout,all_schema_return i p.structural.1 p.unique.1 s hs⟩

/-- Actual admitB entry point, with no supplied schema, selectors, validity,
uniqueness, branch, raw dictionary or normalizer law. -/
theorem admission_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (m : FreshEquivariantGenerators.Move) (ha : FreshEquivariantGenerators.admitB g m out = true) :
    ∃ s : Schema g, s.move = m ∧ s.Selectors ∧ out = s.normalizedData ∧ CompleteReturn i s := by
  obtain ⟨hc,he,vg,vout,hguard⟩ :=
    (FreshEquivariantGenerators.admitB_iff g out m).mp ha
  let p : FreshEquivariantGenerators.Primitive g out := ⟨m,hc,he,by
    dsimp only [FreshEquivariantGenerators.semanticGuardB]
    simp only [Bool.and_eq_true,GraphAcceptance.structuralB_iff]
    exact ⟨⟨vg,vout⟩,hguard⟩⟩
  exact primitive_return i p

end SixBirdsQGGR.Moves.AllMovesCanonicalTransport
