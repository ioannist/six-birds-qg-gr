import SixBirdsQGGR.Moves.FixedInverseTemplates
import SixBirdsQGGR.Moves.T7LegalSymmetricWords

/-!
P4261 SOURCE ONLY. Add a globally FIXED finite local-template gate to the
frozen P4252 assembled cell, without reimplementing any scientific block.
Option ID makes all-forward words meaningful even when ID is empty.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.FixedInverseWordCells
open SixBirdsQGGR.Moves SourceGraphDecoding
open AffineWordCells ConcreteAffineMoves ModuleUniqueBranches TemplateSizeCaps
open FixedInverseTemplates

/-- Global protocol argument, fixed across every graph, stage and word.
There is no g or scalar vector in Template data, and no match-law field. -/
structure Protocol (ID : Type*) [Fintype ID] where
  allowed : Finset ID
  templates : ID → FixedInverseTemplates.Template

section Wrapper
variable {N depth : ℕ} {ID : Type*} [Fintype ID]

/-- Compatibility repair for the OLD per-stage gate only. Its registry equality
becomes reflexivity, and membership becomes univ membership. Actual inverse
eligibility is the separately defined global structural matcher below. -/
def carry (D : BoundedWordCells.Word N depth (Option ID)) :=
  { D with inverseIDs := Finset.univ, inverseRegistry := fun j _ => (D.step j).raw }
def Structure (D : BoundedWordCells.Word N depth (Option ID)) : Prop :=
  (∀ s, (D.graph s).boundaries = D.labels ∧ BoundedWordCells.NormalShape (D.graph s)) ∧
    BoundedWordCells.NormalShape D.target ∧ depth ≤ D.maxDepth
def Carried (D : BoundedWordCells.Word N depth (Option ID)) (x : Fin N → ℝ) : Prop :=
  D.Chambers x ∧ D.Native x ∧ D.Branches x ∧ D.Signs x ∧ D.Moves x ∧
    D.Endpoint x ∧ D.Caps ∧ Structure D

theorem carry_protocol_iff (D : BoundedWordCells.Word N depth (Option ID)) :
    (carry D).Protocol ↔ Structure D := by
  constructor
  · rintro ⟨hs,ht,hd,_⟩; exact ⟨hs,ht,hd⟩
  · rintro ⟨hs,ht,hd⟩
    exact ⟨hs,ht,hd,fun j _ => ⟨Finset.mem_univ _,rfl⟩⟩
theorem carry_cell_iff (D : BoundedWordCells.Word N depth (Option ID)) (x : Fin N → ℝ) :
    Motzkin.RealSolution (carry D).cell x ↔ Carried D x := by
  rw [BoundedWordCells.Word.cell_iff]
  change (D.Chambers x ∧ D.Native x ∧ D.Branches x ∧ D.Signs x ∧ D.Moves x ∧
    D.Endpoint x ∧ D.Caps ∧ (carry D).Protocol) ↔ Carried D x
  rw [carry_protocol_iff]
  rfl

/-- A fixed local observation, with no weights or affine/sign/cut/retention data.
Names appear only on the SOURCE patch; templates use finite abstract vertices.
-/
def observation (D : BoundedWordCells.Word N depth (Option ID)) (j : Fin depth) :=
  (D.reverse j,D.inverseID j,erase (D.graph (D.src j)),eraseSchema (D.step j).raw.schema)
def AllowedAt (P : Protocol ID) (o : Bool × Option ID × Shape × Choice) : Prop :=
  if o.1 then ∃ i, o.2.1 = some i ∧ i ∈ P.allowed ∧ Matches (P.templates i) o.2.2.1 o.2.2.2
  else o.2.1 = none
def GlobalTest (P : Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) : Prop :=
  ∀ j, AllowedAt P (observation D j)

/-- THE repaired assembled cell: every old scientific row is carried verbatim,
plus one exact constant structural gate for this global finite protocol. -/
def cell (P : Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) :=
  appendGate (carry D).cell (GlobalTest P D)
theorem cell_iff (P : Protocol ID) (D : BoundedWordCells.Word N depth (Option ID)) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell P D) x ↔ Carried D x ∧ GlobalTest P D := by
  rw [cell,appendGate_iff,carry_cell_iff]

/-- Structural observations may be equal even for unequal, signed or zero
capacity data and unequal min/sign choices. No equality of weights is a premise.
-/
theorem global_weight_independent (P : Protocol ID)
    (D E : BoundedWordCells.Word N depth (Option ID))
    (hobs : ∀ j, observation D j = observation E j) : GlobalTest P D ↔ GlobalTest P E := by
  unfold GlobalTest
  simp only [hobs]

theorem reverse_return (P : Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (x : Fin N → ℝ) (hc : Motzkin.RealSolution (cell P D) x) (j : Fin depth) (hj : D.reverse j = true) :
    ∃ i ∈ P.allowed, D.inverseID j = some i ∧
      Matches (P.templates i) (erase (D.graph (D.src j))) (eraseSchema (D.step j).raw.schema) := by
  have h := ((cell_iff P D x).mp hc).2 j
  change (if D.reverse j then _ else _) at h
  rw [hj] at h
  obtain ⟨i,hi,ha,hm⟩ := h
  exact ⟨i,ha,hi,hm⟩

/-- Membership of an inhabited ID carrier is never required of forward steps.
In particular this holds at depth one or any larger positive depth. -/
theorem all_forward_iff (P : Protocol ID) (D : BoundedWordCells.Word N depth (Option ID))
    (hf : ∀ j, D.reverse j = false) (hi : ∀ j, D.inverseID j = none) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell P D) x ↔ Carried D x := by
  rw [cell_iff]
  have ht : GlobalTest P D := by
    intro j
    change (if D.reverse j then _ else D.inverseID j = none)
    rw [hf j]
    exact hi j
  exact and_iff_left ht

theorem rejects_reverse_empty (P : Protocol ID) (hp : P.allowed = ∅)
    (D : BoundedWordCells.Word N depth (Option ID)) (x : Fin N → ℝ)
    (j : Fin depth) (hj : D.reverse j = true) : ¬ Motzkin.RealSolution (cell P D) x := by
  intro hc
  obtain ⟨i,hi,_,_⟩ := reverse_return P D x hc j hj
  rw [hp] at hi
  simpa only [Finset.notMem_empty] using hi

end Wrapper

def emptyProtocol : Protocol (Fin 0) := ⟨∅,fun i => Fin.elim0 i⟩
theorem empty_id_forward_iff {N depth : ℕ}
    (D : BoundedWordCells.Word N depth (Option (Fin 0)))
    (hf : ∀ j, D.reverse j = false) (x : Fin N → ℝ) :
    Motzkin.RealSolution (cell emptyProtocol D) x ↔ Carried D x := by
  apply all_forward_iff emptyProtocol D hf
  intro j
  cases hi : D.inverseID j with
  | none => rfl
  | some i => exact Fin.elim0 i

/-- Fixed rational stage coordinates for the concrete control only. Raw MOVE
maps remain P4246's six actual maps, not constant maps of a known target. -/
def constantCoordinates (g : Data) : Affine 0 g.weighted_edges.length where
  coeff := fun _ _ => 0
  bias := actualWeights g
theorem constantCoordinates_eval (g : Data) (x : Fin 0 → ℝ) :
    (constantCoordinates g).evalReal x = capacity g := by
  funext i
  change (∑ l : Fin 0, ((0 : ℚ) : ℝ) * x l) + (actualWeights g i : ℝ) = (actualWeights g i : ℝ)
  simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_add]

/-- A genuine accepted forward primitive constructs a feasible depth-one word
with EMPTY inverse-ID carrier. No forward step is deleted to satisfy the fix.
-/
theorem primitive_forward_empty_ids {g h : Data} (p : FreshEquivariantGenerators.Primitive g h) :
    ∃ D : BoundedWordCells.Word 0 1 (Option (Fin 0)),
      D.graph 0 = g ∧ D.graph 1 = h ∧ (D.step 0).raw.schema.move = p.move ∧
      (∀ j, D.reverse j = false) ∧
      Motzkin.RealSolution (cell emptyProtocol D) (fun i => Fin.elim0 i) := by
  let q : Fin 0 → ℚ := fun i => Fin.elim0 i
  let x : Fin 0 → ℝ := NormalizedSourceCells.realPoint q
  have hx : x = (fun i : Fin 0 => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
  obtain ⟨a,hm,hsel,hb,hs,he,hout⟩ := BoundedWordCells.primitive_step p
    (constantCoordinates g) (constantCoordinates h) q
    (constantCoordinates_eval _ _) (constantCoordinates_eval _ _)
  let graphs : Fin 2 → Data := ![g,h]
  let coords : ∀ s, Affine 0 (graphs s).weighted_edges.length := by
    intro s
    refine Fin.cases ?_ ?_ s
    · exact constantCoordinates g
    · intro t
      refine Fin.cases ?_ ?_ t
      · exact constantCoordinates h
      · intro i
        exact Fin.elim0 i
  let D : BoundedWordCells.Word 0 1 (Option (Fin 0)) :=
    { graph := graphs, labels := g.boundaries, coordinates := coords
      chosen := SourceFingerprintCells.chosenAt graphs g.boundaries
      reverse := fun _ => false
      step := Fin.cases a (fun i => Fin.elim0 i)
      target := h, targetCoordinates := constantCoordinates h
      endpoint := BoundedWordCells.identityMatching (BoundedWordCells.stageTemplate h)
      maxDepth := 1
      maxVertices := max (totalVertices (BoundedWordCells.stageTemplate g))
        (totalVertices (BoundedWordCells.stageTemplate h))
      maxEdges := max g.weighted_edges.length h.weighted_edges.length
      inverseIDs := ∅, inverseID := fun _ => none
      inverseRegistry := Fin.cases (fun _ => a.raw) (fun i => Fin.elim0 i) }
  have hl : ∀ s, (D.graph s).boundaries = g.boundaries := by
    intro s; fin_cases s
    · rfl
    · exact p.labels.symm
  have hc : ∀ s, (D.coordinates s).evalReal (SourceFingerprintCells.realPoint q) = capacity (D.graph s) := by
    intro s; fin_cases s <;> exact constantCoordinates_eval _ _
  have ordinary (k : Data) (vk : GraphAcceptance.Valid k) : SourceFingerprintCells.OrdinaryStructure k :=
    ⟨vk.1,vk.2.2.1,vk.2.2.2.1,vk.2.2.2.2⟩
  have vo : ∀ s, SourceFingerprintCells.OrdinaryStructure (D.graph s) := by
    intro s; fin_cases s
    · exact ordinary g p.structural.1
    · exact ordinary h p.structural.2
  obtain ⟨vg,vh,ug,uh,hn⟩ := (FreshEquivariantGenerators.semanticGuard_native_iff g h p.labels).mp p.accepted
  have hregions : GraphAcceptance.regions g = GraphAcceptance.regions h :=
    (SourceFingerprintCells.regions_eq_proper g g.boundaries rfl).trans
      (SourceFingerprintCells.regions_eq_proper h g.boundaries p.labels.symm).symm
  have hgg := (FreshEquivariantGenerators.semanticGuard_native_iff g g rfl).mpr
    ⟨vg,vg,ug,ug,fun _ _ => rfl⟩
  have hhh := (FreshEquivariantGenerators.semanticGuard_native_iff h h rfl).mpr
    ⟨vh,vh,uh,uh,fun _ _ => rfl⟩
  have hhg := (FreshEquivariantGenerators.semanticGuard_native_iff h g p.labels.symm).mpr
    ⟨vh,vg,uh,ug,fun R hR => (hn R (hregions.symm ▸ hR)).symm⟩
  have hall : ∀ s t, FreshEquivariantGenerators.semanticGuardB (D.graph s) (D.graph t) = true := by
    intro s t
    fin_cases s <;> fin_cases t
    · exact hgg
    · exact p.accepted
    · exact hhg
    · exact hhh
  have hf := (SourceFingerprintCells.source_semanticGuard_iff D.graph D.labels hl D.coordinates q hc vo).mpr hall
  have hnative := (SourceFingerprintCells.cell_iff_native D.graph D.labels D.coordinates x).mp hf
  have hcarried : Carried D x := by
    refine ⟨hnative.1,hnative.2,?_,?_,?_,?_,?_,?_⟩
    · intro j; fin_cases j
      exact (a.raw.schema.branch_iff _).mp ((pullback_realSolution_iff _ _ x).mp hb)
    · intro j; fin_cases j
      exact (NormalizedSourceCells.cell_iff _ _ _ x).mp hs
    · intro j; fin_cases j
      simpa only [Affine.evalReal_comp] using (TerminalIsoCells.cell_realSolution_iff _ _ _ x).mp he
    · intro i; rfl
    · intro s; fin_cases s
      · exact ⟨Nat.le_max_left _ _,Nat.le_max_left _ _⟩
      · exact ⟨Nat.le_max_right _ _,Nat.le_max_right _ _⟩
    · refine ⟨?_,?_,Nat.le_refl 1⟩
      · intro s
        refine ⟨hl s,?_⟩
        have vk : GraphAcceptance.Valid (D.graph s) := by
          fin_cases s
          · exact p.structural.1
          · exact p.structural.2
        exact ⟨vk.1,vk.2.2.1,vk.2.2.2.1⟩
      · exact ⟨vh.1,vh.2.2.1,vh.2.2.2.1⟩
  refine ⟨D,rfl,rfl,hm,(fun _ => rfl),?_⟩
  simpa only [hx] using (empty_id_forward_iff D (fun _ => rfl) x).mpr hcarried

/-- Concrete nontrivial control: accepted (1,2)->1 series action, distinct
physical endpoints and positive depth, with EMPTY inverse repertoire. -/
theorem nontrivial_empty_forward_control :
    ∃ D : BoundedWordCells.Word 0 1 (Option (Fin 0)),
      D.graph 0 ≠ D.graph 1 ∧ (D.step 0).raw.schema.move = FreshEquivariantGenerators.Move.series "m" ∧
      (∀ j, D.reverse j = false) ∧
      Motzkin.RealSolution (cell emptyProtocol D) (fun i => Fin.elim0 i) := by
  obtain ⟨vg,vh,hchoice,hex,hguard⟩ :=
    (GraphAcceptance.admitB_iff _ _ _ _).mp LegalSymmetricWords.tinySeries_admitted
  let p : FreshEquivariantGenerators.Primitive LegalSymmetricWords.tinySeriesSource
      LegalSymmetricWords.tinySeriesTarget :=
    ⟨FreshEquivariantGenerators.Move.series "m",hchoice,hex,by
      dsimp only [FreshEquivariantGenerators.semanticGuardB]
      simp only [Bool.and_eq_true,GraphAcceptance.structuralB_iff]
      exact ⟨⟨vg,vh⟩,hguard⟩⟩
  obtain ⟨D,hg,hh,hm,hf,hc⟩ := primitive_forward_empty_ids p
  refine ⟨D,?_,hm,hf,hc⟩
  rw [hg,hh]
  exact LegalSymmetricWords.tinySeries_distinct

theorem empty_id_reverse_rejected {N depth : ℕ}
    (D : BoundedWordCells.Word N depth (Option (Fin 0))) (x : Fin N → ℝ)
    (j : Fin depth) (hj : D.reverse j = true) : ¬ Motzkin.RealSolution (cell emptyProtocol D) x :=
  rejects_reverse_empty emptyProtocol rfl D x j hj

end SixBirdsQGGR.Moves.FixedInverseWordCells
