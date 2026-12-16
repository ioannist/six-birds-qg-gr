import SixBirdsQGGR.Moves.FreshAffineSchema

/-!
P4246 SOURCE ONLY. Every accepted actual fresh Primitive supplies a six-family
affine schema on g's ORIGINAL occurrence carrier and ORIGINAL rational weights,
derived selectors/branch/raw dictionary and normalized return to the SAME h.
No selector, output equation, min law or admission law is a theorem input apart
from the given actual Primitive. Compilation/axiom checks remain root-owned.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.FreshAffineSchema
open SixBirdsQGGR.Moves SourceGraphDecoding
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TemplateSizeCaps

/-- Return an actual original list position, never a weight-value quotient. -/
theorem occurrence_of_member (g : Data) (r : Row) (hr : r ∈ g.weighted_edges) :
    ∃ i : Occurrence g, g.weighted_edges.get i = r := by
  obtain ⟨i,hi⟩ := FreshEquivariantGenerators.member_index g.weighted_edges r hr
  refine ⟨i,?_⟩
  simpa only [List.getElem?_eq_getElem i.isLt,Option.some.injEq] using hi

/-- Preserve the exact Nat selector of zeroAt?, even when weights repeat. -/
theorem occurrence_of_lookup (g : Data) (j : ℕ) (r : Row)
    (hr : g.weighted_edges[j]? = some r) :
    ∃ i : Occurrence g, i.val = j ∧ g.weighted_edges.get i = r := by
  obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp hr
  exact ⟨⟨j,hj⟩,rfl,he⟩

/-- Pull a WHOLE neighbor/weight pair back through the actual sort and map.
Thus all six original incident orders, and duplicate weight values at distinct
ports, retain the correct association. No all-order case census is assumed. -/
theorem sorted_leg_occurrence (g : Data) (z u : String) (a : ℚ)
    (hp : (u,a) ∈ ((GraphAcceptance.incident g z).map
      (fun r => (GraphAcceptance.other z r,r.weight))).mergeSort
        (fun p q => decide (p.1 ≤ q.1))) :
    ∃ i : Occurrence g, g.weighted_edges.get i ∈ GraphAcceptance.incident g z ∧
      GraphAcceptance.other z (g.weighted_edges.get i) = u ∧ actualWeights g i = a := by
  have hm := List.mem_mergeSort.mp hp
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  obtain ⟨i,hi⟩ := occurrence_of_member g r ((FreshEquivariantGenerators.incident_mem g z r).mp hr).1
  refine ⟨i,?_,?_,?_⟩
  · rw [hi]; exact hr
  · rw [hi]; exact congrArg Prod.fst he
  · dsimp only [actualWeights]
    simpa only [hi] using congrArg Prod.snd he

theorem series_source_branch_iff (g : Data) (i j : Occurrence g) (b : Bool) :
    Motzkin.RealSolution (seriesBranch i j b) (actualRealPoint g) ↔
      actualWeights g (seriesChosen i j b) ≤ actualWeights g (seriesOther i j b) := by
  rw [seriesBranch_iff]
  dsimp only [actualRealPoint]
  simp only [Rat.cast_le]

/-- Source series minima allow ties. A tie may use either existing weak cell;
the construction here chooses false when the first capacity is <= the second. -/
theorem series_branch_exists (g : Data) (i j : Occurrence g) :
    ∃ b : Bool, Motzkin.RealSolution (seriesBranch i j b) (actualRealPoint g) := by
  by_cases h : actualWeights g i ≤ actualWeights g j
  · refine ⟨false,(series_source_branch_iff g i j false).mpr ?_⟩
    simpa only [seriesChosen,seriesOther,if_false] using h
  · refine ⟨true,(series_source_branch_iff g i j true).mpr ?_⟩
    simpa only [seriesChosen,seriesOther,if_true] using (le_of_not_ge h)

/-- All selector, branch and raw constructor facts are earned directly from
the actual accepted Primitive's execution pattern. No Intrinsic row permutation
or target isomorphism replaces the SAME original source/target graphs here. -/
theorem primitive_schema {g h : Data} (p : FreshEquivariantGenerators.Primitive g h) :
    ∃ s : Schema g, s.move = p.move ∧ s.Selectors ∧
      Motzkin.RealSolution s.branch (actualRealPoint g) ∧ s.postcheck h ∧
      FreshEquivariantGenerators.Builds g h s.suffix s.sourceRows s.mapping := by
  have hp := (FreshEquivariantGenerators.execute_iff_pattern g h p.move).mp p.executed
  cases hm : p.move with
  | series z =>
    rw [hm] at hp
    obtain ⟨hn,hnt,r,t,hi,hbuild⟩ := hp
    have hr : r ∈ GraphAcceptance.incident g z := by rw [hi]; simp
    have ht : t ∈ GraphAcceptance.incident g z := by rw [hi]; simp
    obtain ⟨i,hri⟩ := occurrence_of_member g r ((FreshEquivariantGenerators.incident_mem g z r).mp hr).1
    obtain ⟨j,htj⟩ := occurrence_of_member g t ((FreshEquivariantGenerators.incident_mem g z t).mp ht).1
    obtain ⟨b,hb⟩ := series_branch_exists g i j
    refine ⟨.series z i j b,by dsimp only [Schema.move],?_,hb,True.intro,?_⟩
    · exact ⟨hn,hnt,by simpa only [hri,htj] using hi⟩
    · dsimp only [Schema.suffix,Schema.sourceRows,Schema.mapping,actualWeights]
      simpa only [hri,htj] using hbuild
  | module M =>
    rw [hm] at hp
    obtain ⟨hM,hne,hin,u,v,hgate,huniq,hbuild,hdec⟩ := hp
    obtain ⟨chosen,hbranch,hminimum,hcapacity⟩ :=
      actual_moduleUniqueB_coverage_return g M u v huniq
    exact ⟨.module M u v chosen,by dsimp only [Schema.move],⟨hM,hne,hin,hgate,huniq⟩,
      hbranch,hdec,hbuild⟩
  | zeroColumn j z =>
    rw [hm] at hp
    obtain ⟨r,hr,hzero,hfresh,hbuild⟩ := hp
    obtain ⟨i,hij,hi⟩ := occurrence_of_lookup g j r hr
    refine ⟨.zeroColumn i z,?_,?_,?_,True.intro,?_⟩
    · dsimp only [Schema.move]
      simpa only [hij] using hm.symm
    · exact ⟨by simpa only [hi] using hzero,hfresh⟩
    · exact (gateCell_iff _ True _).mpr True.intro
    · dsimp only [Schema.suffix,Schema.sourceRows,Schema.mapping]
      simpa only [hi] using hbuild
  | inseparable u v z =>
    rw [hm] at hp
    obtain ⟨hin,hfresh,hbuild⟩ := hp
    exact ⟨.inseparable u v z,by dsimp only [Schema.move],⟨hin,hfresh⟩,
      (gateCell_iff _ True _).mpr True.intro,True.intro,hbuild⟩
  | delta u v w z =>
    rw [hm] at hp
    obtain ⟨huv,hvw,r,t,k,hr,ht,hk,hfresh,hbuild⟩ := hp
    obtain ⟨a,ha⟩ := occurrence_of_member g r (FreshEquivariantGenerators.pairRow_some g u v r hr).1
    obtain ⟨b,hb⟩ := occurrence_of_member g t (FreshEquivariantGenerators.pairRow_some g u w t ht).1
    obtain ⟨c,hc⟩ := occurrence_of_member g k (FreshEquivariantGenerators.pairRow_some g v w k hk).1
    refine ⟨.delta u v w z a b c,by dsimp only [Schema.move],?_,?_,True.intro,?_⟩
    · exact ⟨huv,hvw,by simpa only [ha] using hr,by simpa only [hb] using ht,
        by simpa only [hc] using hk,hfresh⟩
    · exact (gateCell_iff _ True _).mpr True.intro
    · dsimp only [Schema.suffix,Schema.sourceRows,Schema.mapping,actualWeights]
      simpa only [ha,hb,hc] using hbuild
  | star z =>
    rw [hm] at hp
    obtain ⟨hn,hnt,u,a,v,b,w,c,hns,ha,hb,hc,hbuild⟩ := hp
    obtain ⟨ia,hia,hua,hqa⟩ := sorted_leg_occurrence g z u a (by rw [hns]; simp)
    obtain ⟨ib,hib,hub,hqb⟩ := sorted_leg_occurrence g z v b (by rw [hns]; simp)
    obtain ⟨ic,hic,huc,hqc⟩ := sorted_leg_occurrence g z w c (by rw [hns]; simp)
    have hports := (FreshEquivariantGenerators.star_incident_decomposition g p.structural.1
      z u v w a b c hns).2.1
    refine ⟨.star z u v w ia ib ic,by dsimp only [Schema.move],?_,?_,True.intro,?_⟩
    · exact ⟨hn,hnt,by simpa only [hqa,hqb,hqc] using hns,hua,hub,huc,hia,hib,hic,hports⟩
    · apply (starBranch_iff ia ib ic (actualRealPoint g)).mpr
      have hq : 0 < (actualWeights g ia+actualWeights g ib-actualWeights g ic)/2 ∧
          0 < (actualWeights g ia+actualWeights g ic-actualWeights g ib)/2 ∧
          0 < (actualWeights g ib+actualWeights g ic-actualWeights g ia)/2 := by
        simpa only [hqa,hqb,hqc] using (show 0 < (a+b-c)/2 ∧ 0 < (a+c-b)/2 ∧
          0 < (b+c-a)/2 from ⟨ha,hb,hc⟩)
      change 0 < ((actualWeights g ia : ℝ)+(actualWeights g ib : ℝ)-(actualWeights g ic : ℝ))/2 ∧
        0 < ((actualWeights g ia : ℝ)+(actualWeights g ic : ℝ)-(actualWeights g ib : ℝ))/2 ∧
        0 < ((actualWeights g ib : ℝ)+(actualWeights g ic : ℝ)-(actualWeights g ia : ℝ))/2
      exact_mod_cast hq
    · dsimp only [Schema.suffix,Schema.sourceRows,Schema.mapping]
      simpa only [hqa,hqb,hqc] using hbuild

/-- Public full forward extraction. The only input is the ACTUAL accepted
Primitive. Every source selector, min/sign branch, raw row equation, actual
normalization cell, source call and SAME h return is proved in the body. -/
theorem primitive_affine_extraction {g h : Data} (p : FreshEquivariantGenerators.Primitive g h) :
    ∃ s : Schema g, s.move = p.move ∧ s.Selectors ∧
      Motzkin.RealSolution s.branch (actualRealPoint g) ∧ s.postcheck h ∧
      s.rawFrame.rows (rationalEval s.rawMap (actualWeights g)) = s.sourceRows ∧
      FreshEquivariantGenerators.Builds g h s.suffix s.sourceRows s.mapping ∧
      Motzkin.RealSolution (NormalizedSourceCells.cell s.rawMap s.rawFrame s.retained)
        (actualRealPoint g) ∧
      h = s.normalizedData ∧
      GraphAcceptance.normalizeRows s.sourceRows =
        s.normalizedFrame.rows (rationalEval s.normalizedMap (actualWeights g)) := by
  obtain ⟨s,hm,hsel,hb,hpost,hex⟩ := primitive_schema p
  obtain ⟨hcell,hh,hrows⟩ := s.normalize_return h hb hex
  exact ⟨s,hm,hsel,hb,hpost,s.raw_dictionary hb,hex,hcell,hh,hrows⟩

/-- Explicit affine coordinate output on the original target occurrence list.
The index equivalence is the P4238 literal length cast in actual source order. -/
theorem primitive_affine_coordinates {g h : Data} (p : FreshEquivariantGenerators.Primitive g h) :
    ∃ s : Schema g, s.move = p.move ∧ s.Selectors ∧
      ∃ e : Fin (kept s.retained).length ≃ Occurrence h,
        ∀ i, h.weighted_edges.get (e i) =
          ⟨s.normalizedFrame.left i,s.normalizedFrame.right i,
            rationalEval s.normalizedMap (actualWeights g) i⟩ ∧
          capacity h (e i) = s.normalizedMap.evalReal (actualRealPoint g) i := by
  obtain ⟨s,hm,hsel,hb,hpost,hraw,hex,hcell,hh,hrows⟩ := primitive_affine_extraction p
  have he : GraphAcceptance.makeGraph? g s.suffix
      (s.rawFrame.rows (NormalizedSourceCells.rawWeights s.rawMap (actualWeights g))) s.mapping = some h := by
    rw [NormalizedSourceCells.rawWeights,hraw]
    exact hex
  let e := NormalizedSourceCells.outputIndex g h s.suffix s.mapping s.rawMap s.rawFrame
    s.retained (actualWeights g) hcell he
  refine ⟨s,hm,hsel,e,fun i => ⟨?_,?_⟩⟩
  · exact NormalizedSourceCells.actual_output_get g h s.suffix s.mapping s.rawMap s.rawFrame
      s.retained (actualWeights g) hcell he i
  · exact NormalizedSourceCells.actual_capacity_return g h s.suffix s.mapping s.rawMap s.rawFrame
      s.retained (actualWeights g) hcell he i

/-- A direct admission-facing entry point, with no supplied selector/frame. -/
theorem admission_affine_extraction (g h : Data) (m : FreshEquivariantGenerators.Move)
    (ha : FreshEquivariantGenerators.admitB g m h = true) :
    ∃ s : Schema g, s.move = m ∧ s.Selectors ∧
      Motzkin.RealSolution s.branch (actualRealPoint g) ∧
      Motzkin.RealSolution (NormalizedSourceCells.cell s.rawMap s.rawFrame s.retained)
        (actualRealPoint g) ∧ h = s.normalizedData := by
  have parts := ha
  dsimp only [FreshEquivariantGenerators.admitB,FreshEquivariantGenerators.choiceB] at parts
  simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at parts
  let p : FreshEquivariantGenerators.Primitive g h := ⟨m,parts.1.1,parts.1.2,parts.2⟩
  obtain ⟨s,hm,hsel,hb,hpost,hraw,hex,hcell,hh,hrows⟩ := primitive_affine_extraction p
  exact ⟨s,hm,hsel,hb,hcell,hh⟩

end SixBirdsQGGR.Moves.FreshAffineSchema
