import SixBirdsQGGR.Moves.AllMovesCanonicalTransport
import SixBirdsQGGR.Moves.ActualSchemaAdmission

/-!
P4414 SOURCE ONLY. Original T7.COVERAGE: actual nominal retained mask, full
terminal-fixed weighted output isomorphism and SAME chosen target schema
execution/Primitive/admitB. Rational replay is specialized only at the original
source point; arbitrary nominal reweight invariance is not asserted.
All raw/branch/normalizer identities are reused from the actual parent owners.
No desired retained/output/metadata/admission law is a record field.
No Lean/lake/objects/tests/reviews/subagents/canonical edits were performed.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.CanonicalSchemaSourceReturn
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey FixedInverseTemplates
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches FreshAffineSchema
open FiniteTopologyKey RawCanonicalTransport RawCanonicalIndexGeometry
open ModuleCanonicalAffine TriangleCanonicalAffine AllMovesCanonicalTransport
open TemplateSizeCaps NormalizedSourceCells
variable {g h out : Data}

def terminalMap (ρ : String ≃ String) (p : String × String) : String × String := (p.1,ρ p.2)

theorem terminal_perm (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    (g.boundary_nodes.map (terminalMap (nameEquiv i))).Perm (representative i).boundary_nodes := by
  have he : g.boundary_nodes.map (terminalMap (nameEquiv i)) = mapTerminals g (representativeIso i).map := by
    apply List.map_congr_left
    intro p hp
    change (p.1,nameEquiv i p.2) = (p.1,(representativeIso i).map p.2)
    dsimp only [nameEquiv]
    rw [FreshEquivariantGenerators.globalExtension_apply (representativeIso i) p.2
      (terminal_endpoint_mem g p hp)]
  rw [he]
  exact (representativeIso i).terminal_rows

theorem mergeAt_pair (ρ : String ≃ String) (u v U V z x : String)
    (hp : PairGeometry ρ u v U V) :
    FreshEquivariantGenerators.mergeAt U V (ρ z) (ρ x) = ρ (FreshEquivariantGenerators.mergeAt u v z x) := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (FreshEquivariantGenerators.map_mergeAt ρ u v z x).symm
  · have hs : FreshEquivariantGenerators.mergeAt (ρ v) (ρ u) (ρ z) (ρ x) =
        FreshEquivariantGenerators.mergeAt (ρ u) (ρ v) (ρ z) (ρ x) := by
      dsimp only [FreshEquivariantGenerators.mergeAt]
      simp only [or_comm]
    exact hs.trans (FreshEquivariantGenerators.map_mergeAt ρ u v z x).symm

theorem merge_mapping (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v U V z : String) (hp : PairGeometry (nameEquiv i) u v U V) :
    ((FreshEquivariantGenerators.mergeTerminals g u v z).map (terminalMap (nameEquiv i))).Perm
      (FreshEquivariantGenerators.mergeTerminals (representative i) U V (nameEquiv i z)) := by
  have hh := (terminal_perm i).map
    (fun p => (p.1,FreshEquivariantGenerators.mergeAt U V (nameEquiv i z) p.2))
  dsimp only [FreshEquivariantGenerators.mergeTerminals]
  rw [List.map_map]
  have he : (fun p : String × String => terminalMap (nameEquiv i)
      (p.1,FreshEquivariantGenerators.mergeAt u v z p.2)) =
      (fun p => (p.1,FreshEquivariantGenerators.mergeAt U V (nameEquiv i z) ((terminalMap (nameEquiv i) p).2))) := by
    funext p
    dsimp only [terminalMap]
    rw [mergeAt_pair (nameEquiv i) u v U V z p.2 hp]
  dsimp only [Function.comp_def]
  rw [he]
  simpa only [List.map_map,Function.comp_def] using hh

/-- Enrich the SAME explicit constructor choices with the previously omitted
terminal tuple dictionary. No raw/branch/normalizer proof is reimplemented. -/
theorem dictionary_with_mapping (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (s : Schema g) (hs : s.Selectors) :
    ∃ (t : Schema (representative i)) (d : Fin s.rawSize ≃ Fin t.rawSize),
      schemaFamily t = schemaFamily s ∧ t.Selectors ∧ Geometry s.rawFrame t.rawFrame d (nameEquiv i) ∧
      (∀ j k, t.rawMap.coeff (d j) (sourceOccurrences i k) = s.rawMap.coeff j k) ∧
      (∀ j, t.rawMap.bias (d j) = s.rawMap.bias j) ∧
      (∀ x : Occurrence g → ℝ,
        Motzkin.RealSolution t.branch (vector (sourceOccurrences i) x) ↔ Motzkin.RealSolution s.branch x) ∧
      (s.mapping.map (terminalMap (nameEquiv i))).Perm t.mapping := by
  cases s with
  | series z a b c =>
    obtain ⟨r,ht⟩ := targetSeries_selectors i vg z a b c hs
    exact ⟨targetSeries i z a b r c,appendPositions (outsidePositions (representative_geometry i) z),
      rfl,ht,targetSeries_geometry i z a b r c hs,targetSeries_coeff i z a b r c,
      targetSeries_bias i z a b r c,targetSeries_branch i z a b r c,terminal_perm i⟩
  | module M u v j =>
    let D := sourceDomain M u v j hs
    let swap := swapGateways i u v
    exact ⟨targetSchema i M u v D.sublist swap j,modulePositions i M D.sublist,rfl,
      targetSchema_selectors i vg M u v j hs,module_geometry i M u v D.sublist swap j,
      AllMovesCanonicalTransport.module_coeff i M u v D swap j,
      AllMovesCanonicalTransport.module_bias i M u v D swap j,module_branch i M u v D swap j,terminal_perm i⟩
  | zeroColumn a z =>
    exact ⟨targetZero i a z,zeroPositions i a z,rfl,targetZero_selectors i ug a z hs,
      targetZero_geometry i a z,targetZero_coeff i a z,targetZero_bias i a z,targetZero_branch i a z,
      merge_mapping i ((actualFrame g).left a) ((actualFrame g).right a)
        ((actualFrame (representative i)).left (sourceOccurrences i a))
        ((actualFrame (representative i)).right (sourceOccurrences i a)) z (representative_geometry i a)⟩
  | inseparable u v z =>
    exact ⟨targetInseparable i u v z,inseparablePositions i u v z,rfl,targetInseparable_selectors i ug u v z hs,
      targetInseparable_geometry i u v z,targetInseparable_coeff i u v z,targetInseparable_bias i u v z,
      targetInseparable_branch i u v z,merge_mapping i u v (min (nameEquiv i u) (nameEquiv i v))
        (max (nameEquiv i u) (nameEquiv i v)) z (minmax_pair (nameEquiv i) u v)⟩
  | delta u v w z a b c =>
    obtain ⟨o,hT,ht⟩ := actual_delta_choice i vg u v w z a b c hs
    have hS : u < v ∧ v < w := ⟨hs.1,hs.2.1⟩
    exact ⟨deltaSchema i u v w z a b c o,deltaOutputPositions (representative_geometry i) u v w o hS hT,
      rfl,ht,deltaSchema_geometry i u v w z a b c o hS hT,deltaSchema_coeff i u v w z a b c o hS hT,
      deltaSchema_bias i u v w z a b c o hS hT,deltaSchema_branch i u v w z a b c o,terminal_perm i⟩
  | star z u v w a b c =>
    obtain ⟨o,hT,ht⟩ := actual_star_choice i vg z u v w a b c hs
    exact ⟨starSchema i z u v w a b c o,starOutputPositions (representative_geometry i) z o,rfl,
      ht,starSchema_geometry i z u v w a b c o,starSchema_coeff i z u v w a b c o,
      starSchema_bias i z u v w a b c o,starSchema_branch i z u v w a b c o,terminal_perm i⟩

theorem actual_point (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    actualRealPoint (representative i) = vector (sourceOccurrences i) (actualRealPoint g) := by
  funext k
  obtain ⟨j,rfl⟩ := (sourceOccurrences i).surjective k
  rw [vector_at]
  exact congrArg (fun q : ℚ => (q : ℝ)) (representative_weight i j)

theorem group_comp {N n r : ℕ} (A : Affine n r) (f : ConcreteAffineMoves.Frame r) (C : Affine N n) :
    groupMap (A.comp C) f = (groupMap A f).comp C := by
  dsimp only [groupMap,grouped]
  exact (Affine.comp_assoc _ _ _).symm

section Nominal
variable (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
  (s : Schema g) (t : Schema (representative i)) (d : Fin s.rawSize ≃ Fin t.rawSize)
  (H : Geometry s.rawFrame t.rawFrame d (nameEquiv i))
  (hc : ∀ j k, t.rawMap.coeff (d j) (sourceOccurrences i k) = s.rawMap.coeff j k)
  (hb : ∀ j, t.rawMap.bias (d j) = s.rawMap.bias j)

include hc hb

/-- Specialization of the already-uniform coefficient transport to the ACTUAL
replayed rational point. No nominal source point is substituted for arbitrary x. -/
theorem nominal_group (j : Fin (sourceKeys s.rawFrame).length) :
    (groupMap t.rawMap t.rawFrame).evalReal (actualRealPoint (representative i))
      (CanonicalNormalization.keyPositions H j) =
      (groupMap s.rawMap s.rawFrame).evalReal (actualRealPoint g) j := by
  have hh := CanonicalNormalization.group_eval H
    (s.rawMap.comp (Affine.identity _))
    (t.rawMap.comp (CanonicalNormalization.inputStage (sourceOccurrences i) (Affine.identity _)))
    (CanonicalNormalization.comp_coeff (sourceOccurrences i) d s.rawMap t.rawMap hc (Affine.identity _))
    (CanonicalNormalization.comp_bias (sourceOccurrences i) d s.rawMap t.rawMap hc hb (Affine.identity _))
    (actualRealPoint g) j
  simpa only [group_comp,Affine.evalReal_comp,CanonicalNormalization.inputStage_eval,
    Affine.evalReal_identity,← actual_point i] using hh

omit hc hb in
theorem retained_at (a : Schema g) (j : Fin (sourceKeys a.rawFrame).length) :
    a.retained j = decide (0 < (groupMap a.rawMap a.rawFrame).evalReal (actualRealPoint g) j) := by
  change decide (0 < sourceGroupSum a.rawFrame (rationalEval a.rawMap (actualWeights g))
    ((sourceKeys a.rawFrame).get j)) = _
  change decide (0 < sourceGroupSum a.rawFrame (rationalEval a.rawMap (actualWeights g))
    ((sourceKeys a.rawFrame).get j)) =
      decide (0 < (groupMap a.rawMap a.rawFrame).evalReal (realPoint (actualWeights g)) j)
  rw [group_point_cast a.rawMap a.rawFrame (actualWeights g) j]
  simp only [Rat.cast_pos]
  rfl

theorem retained_eq : t.retained = CanonicalNormalization.chosenMask H s.retained := by
  funext j
  obtain ⟨j,rfl⟩ := (CanonicalNormalization.keyPositions H).surjective j
  rw [CanonicalNormalization.chosenMask_at,retained_at,retained_at,nominal_group i s t d H hc hb]

theorem nominal_capacity (j : Fin s.rawSize) :
    rationalEval t.rawMap (actualWeights (representative i)) (d j) = rationalEval s.rawMap (actualWeights g) j := by
  have hh := CanonicalNormalization.raw_eval
    (s.rawMap.comp (Affine.identity _))
    (t.rawMap.comp (CanonicalNormalization.inputStage (sourceOccurrences i) (Affine.identity _)))
    (CanonicalNormalization.comp_coeff (sourceOccurrences i) d s.rawMap t.rawMap hc (Affine.identity _))
    (CanonicalNormalization.comp_bias (sourceOccurrences i) d s.rawMap t.rawMap hc hb (Affine.identity _))
    (actualRealPoint g) j
  have he : t.rawMap.evalReal (actualRealPoint (representative i)) (d j) =
      s.rawMap.evalReal (actualRealPoint g) j := by
    simpa only [Affine.evalReal_comp,CanonicalNormalization.inputStage_eval,Affine.evalReal_identity,
      ← actual_point i] using hh
  apply Rat.cast_injective (α := ℝ)
  exact (rationalEval_cast _ _ _).trans (he.trans (rationalEval_cast _ _ _).symm)

include H in
theorem nominal_raw_rows
    (bs : Motzkin.RealSolution s.branch (actualRealPoint g))
    (bt : Motzkin.RealSolution t.branch (actualRealPoint (representative i))) :
    (s.sourceRows.map (mapRow (nameEquiv i))).Perm (t.sourceRows.map normRow) := by
  rw [← s.raw_dictionary bs,← t.raw_dictionary bt]
  have hp := ofFn_comp_equiv d (fun k => normRow
    (⟨t.rawFrame.left k,t.rawFrame.right k,rationalEval t.rawMap (actualWeights (representative i)) k⟩ : Row))
  have he : (fun j => normRow
      (⟨t.rawFrame.left (d j),t.rawFrame.right (d j),rationalEval t.rawMap (actualWeights (representative i)) (d j)⟩ : Row)) =
      (fun j => mapRow (nameEquiv i)
        (⟨s.rawFrame.left j,s.rawFrame.right j,rationalEval s.rawMap (actualWeights g) j⟩ : Row)) := by
    funext j
    rw [nominal_capacity i s t d hc hb j]
    rcases H j with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · dsimp only [normRow,mapRow]
      rw [hl,hr]
    · dsimp only [normRow,mapRow]
      rw [hl,hr,min_comm,max_comm]
  rw [he] at hp
  simpa only [ConcreteAffineMoves.Frame.rows,List.map_ofFn] using hp

end Nominal

theorem mapping_length (s : Schema g) : s.mapping.length = g.boundary_nodes.length := by
  cases s <;> dsimp only [Schema.mapping,FreshEquivariantGenerators.mergeTerminals] <;>
    simp only [List.length_map]

theorem mapping_nonempty (s : Schema g) (vg : GraphAcceptance.Valid g) : s.mapping ≠ [] ∨ g.boundaries = [] := by
  by_cases hm : s.mapping = []
  · right
    have hl : g.boundary_nodes.length = 0 := by rw [← mapping_length s,hm]; rfl
    have he : g.boundary_nodes = [] := List.length_eq_zero_iff.mp hl
    exact (FreshEquivariantGenerators.presented_mapping_nonempty g g.boundary_nodes vg (List.Perm.refl _)).resolve_left
      (fun hn => hn he)
  · exact Or.inl hm

theorem output_mapping_perm (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (s : Schema g) (t : Schema (representative i)) (vg : GraphAcceptance.Valid g)
    (hm : (s.mapping.map (terminalMap (nameEquiv i))).Perm t.mapping) :
    ((sourceOutputMapping g s.mapping).map (terminalMap (nameEquiv i))).Perm
      (sourceOutputMapping (representative i) t.mapping) := by
  have hf : ((if s.mapping.isEmpty then g.boundaries.map (fun z => (z,z)) else s.mapping).map
      (terminalMap (nameEquiv i))).Perm
      (if t.mapping.isEmpty then (representative i).boundaries.map (fun z => (z,z)) else t.mapping) := by
    by_cases hs : s.mapping = []
    · have ht : t.mapping = [] := by simpa only [hs,List.map_nil,List.perm_nil] using hm.symm
      have hl : g.boundaries = [] := (mapping_nonempty s vg).resolve_left (fun hn => hn hs)
      have hl' : (representative i).boundaries = [] := (representativeIso i).ordered_labels.symm.trans hl
      simp only [hs,ht,hl,hl',List.isEmpty_nil,if_true,List.map_nil]
      exact List.Perm.refl _
    · have ht : t.mapping ≠ [] := by
        intro he
        have hn : s.mapping.map (terminalMap (nameEquiv i)) = [] := by simpa only [he,List.perm_nil] using hm
        exact hs (List.map_eq_nil_iff.mp hn)
      simpa only [List.isEmpty_eq_false_iff.mpr hs,List.isEmpty_eq_false_iff.mpr ht,if_false] using hm
  exact ((List.mergeSort_perm _ _).map (terminalMap (nameEquiv i))).trans
    (hf.trans (List.mergeSort_perm _ _).symm)

/-- Exact actual metadata values; name/family equality is not an invariant of
WeightedIso. The target constructor uses ITS actual suffix and mapping. -/
theorem normalized_metadata (s : Schema g) :
    s.normalizedData.name = g.name ++ s.suffix ∧ s.normalizedData.family = g.family ∧
      s.normalizedData.boundaries = g.boundaries ∧
      s.normalizedData.boundary_nodes = sourceOutputMapping g s.mapping := ⟨rfl,rfl,rfl,rfl⟩

def outputIso (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (s : Schema g) (t : Schema (representative i))
    (d : Fin s.rawSize ≃ Fin t.rawSize) (H : Geometry s.rawFrame t.rawFrame d (nameEquiv i))
    (hc : ∀ j k, t.rawMap.coeff (d j) (sourceOccurrences i k) = s.rawMap.coeff j k)
    (hb : ∀ j, t.rawMap.bias (d j) = s.rawMap.bias j)
    (hm : (s.mapping.map (terminalMap (nameEquiv i))).Perm t.mapping)
    (bs : Motzkin.RealSolution s.branch (actualRealPoint g))
    (bt : Motzkin.RealSolution t.branch (actualRealPoint (representative i)))
    (ns : NoLoops s.rawFrame) (nt : NoLoops t.rawFrame) : WeightedIso s.normalizedData t.normalizedData := by
  have hsbuild := s.builds_normalizedData bs ns
  have htbuild := t.builds_normalizedData bt nt
  have hrs := (FreshEquivariantGenerators.Builds_payload g s.normalizedData s.suffix s.sourceRows s.mapping hsbuild).2.2.2
  have hrt := (FreshEquivariantGenerators.Builds_payload (representative i) t.normalizedData t.suffix t.sourceRows t.mapping htbuild).2.2.2
  apply FreshEquivariantGenerators.isoOfRowPerm s.normalizedData t.normalizedData (nameEquiv i)
    (representativeIso i).ordered_labels
  · exact output_mapping_perm i s t vg hm
  · rw [FreshEquivariantGenerators.rows_norm_of_lt t.normalizedData
      (FreshEquivariantGenerators.Builds_canonical _ _ _ _ _ htbuild)]
    change (s.normalizedData.weighted_edges.map (mapRow (nameEquiv i))).Perm t.normalizedData.weighted_edges
    rw [hrs,hrt]
    have hp := FreshEquivariantGenerators.normalizeRows_perm (nominal_raw_rows i s t d H hc hb bs bt)
    rw [FreshEquivariantGenerators.normalizeRows_norm] at hp
    exact (FreshEquivariantGenerators.normalizeRows_covariant (nameEquiv i) s.sourceRows).trans hp

theorem postcheck_iff (s : Schema g) (k : Data) :
    s.postcheck k ↔ (schemaFamily s = .module → k.weighted_edges.length < g.weighted_edges.length) := by
  cases s <;> dsimp only [Schema.postcheck,schemaFamily] <;>
    simp only [reduceCtorEq,false_implies,true_implies]

/-- All returned data and laws concern ONE chosen actual target schema. This
is a conclusion-only predicate, not a source law or an assumed record. -/
def SourceReturn (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (s : Schema g) (out : Data) : Prop :=
  ∃ (t : Schema (representative i)) (d : Fin s.rawSize ≃ Fin t.rawSize)
      (H : Geometry s.rawFrame t.rawFrame d (nameEquiv i)),
    schemaFamily t = schemaFamily s ∧ t.Selectors ∧
    (∀ j k, t.rawMap.coeff (d j) (sourceOccurrences i k) = s.rawMap.coeff j k) ∧
    (∀ j, t.rawMap.bias (d j) = s.rawMap.bias j) ∧
    (∀ x : Occurrence g → ℝ,
      Motzkin.RealSolution t.branch (vector (sourceOccurrences i) x) ↔ Motzkin.RealSolution s.branch x) ∧
    t.retained = CanonicalNormalization.chosenMask H s.retained ∧
    Nonempty (WeightedIso out t.normalizedData) ∧
    t.SourceRealization t.normalizedData ∧
    FreshEquivariantGenerators.execute? (representative i) t.move = some t.normalizedData ∧
    FreshEquivariantGenerators.admitB (representative i) t.move t.normalizedData = true ∧
    ∃ p : FreshEquivariantGenerators.Primitive (representative i) t.normalizedData, p.move = t.move

theorem source_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (s : Schema g)
    (hs : s.SourceRealization out) (ha : FreshEquivariantGenerators.semanticGuardB g out = true) : SourceReturn i s out := by
  let p := s.primitiveOfSourceRealizationGuard hs ha
  have vg := p.structural.1
  obtain ⟨hsel,bs,ns,hpost,hout⟩ := hs
  obtain ⟨t,d,hfam,ht,H,hc,hb,hbranch,hm⟩ := dictionary_with_mapping i vg p.unique.1 s hsel
  have bt : Motzkin.RealSolution t.branch (actualRealPoint (representative i)) := by
    rw [actual_point i]
    exact (hbranch (actualRealPoint g)).mpr bs
  have nt : NoLoops t.rawFrame := (CanonicalNormalization.noLoops_transport H).mpr ns
  let j := outputIso i vg s t d H hc hb hm bs bt ns nt
  have hpost' : s.postcheck s.normalizedData := hout ▸ hpost
  have htpost : t.postcheck t.normalizedData := by
    apply (postcheck_iff t _).mpr
    intro htm
    have hsm : schemaFamily s = .module := hfam.symm.trans htm
    exact FreshEquivariantGenerators.strict_edge_decrease_transport (representativeIso i) j
      ((postcheck_iff s _).mp hpost' hsm)
  have ts : t.SourceRealization t.normalizedData := ⟨ht,bt,nt,htpost,rfl⟩
  have vs : GraphAcceptance.Valid s.normalizedData := hout ▸ p.structural.2
  have vt : GraphAcceptance.Valid t.normalizedData := FreshEquivariantGenerators.valid_transport j vs
    (FreshEquivariantGenerators.Builds_canonical _ _ _ _ _ (t.builds_normalizedData bt nt))
  have has : FreshEquivariantGenerators.semanticGuardB g s.normalizedData = true := hout ▸ ha
  have hat : FreshEquivariantGenerators.semanticGuardB (representative i) t.normalizedData = true :=
    (FreshEquivariantGenerators.semanticGuard_transport (representativeIso i) j vg vs
      (representative_valid i vg) vt).mp has
  have adm := t.admit_of_sourceRealization_guard ts hat
  have ji : Nonempty (WeightedIso out t.normalizedData) := by rw [hout]; exact ⟨j⟩
  obtain ⟨p,hp⟩ :=
    (Schema.primitive_move_iff_exists_sourceRealization (representative i) t.normalizedData t.move).mpr
      ((Schema.admission_iff_exists_sourceRealization (representative i) t.normalizedData t.move).mp adm)
  exact ⟨t,d,H,hfam,ht,hc,hb,hbranch,retained_eq i s t d H hc hb,ji,ts,
    t.sourceRealization_execute _ ts,adm,p,hp⟩

theorem primitive_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (p : FreshEquivariantGenerators.Primitive g out) :
    ∃ s : Schema g, s.move = p.move ∧ s.SourceRealization out ∧ SourceReturn i s out := by
  obtain ⟨s,hm,hs⟩ := Schema.primitive_sourceRealization p
  exact ⟨s,hm,hs,source_return i s hs p.accepted⟩

theorem admission_return (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (m : FreshEquivariantGenerators.Move) (ha : FreshEquivariantGenerators.admitB g m out = true) :
    ∃ s : Schema g, s.move = m ∧ s.SourceRealization out ∧ SourceReturn i s out := by
  obtain ⟨p,hp⟩ := (Schema.primitive_move_iff_exists_sourceRealization g out m).mpr
    ((Schema.admission_iff_exists_sourceRealization g out m).mp ha)
  obtain ⟨s,hm,hs,hr⟩ := primitive_return i p
  exact ⟨s,hm.trans hp,hs,hr⟩

end SixBirdsQGGR.Moves.CanonicalSchemaSourceReturn
