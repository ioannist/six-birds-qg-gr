import SixBirdsQGGR.Cuts.PathPolynomialControl

/-! P441 SOURCE ONLY. Complete the stated path Control1 context: actual
full-cut strict chamber and native real minimum, actual active incidence/kernel,
and underlying terminal-fixed path rigidity. No automorphism triviality,
minimum, fingerprint or comparison conclusion is a supplied data field.
The imported path/polynomial provider is literal accepted P269; this new module
requires separate elaboration, full contracts and an exported-axiom audit. -/
noncomputable section
open scoped BigOperators Classical Matrix
namespace SixBirdsQGGR.CutPartition.PathControlCompleteness
open CutGraph

abbrev region : Finset (Fin 4) := {0}
abbrev capacity123 : Fin 3 → ℝ := fun e => (PathControl.weights123 e : ℝ)
abbrev capacity132 : Fin 3 → ℝ := fun e => (PathControl.weights132 e : ℝ)

/-- The full vertex side B0=true and all remaining vertices=false. -/
def selected : Cut PathControl.terminals region :=
  ⟨fun i => decide (i = 0), by
    intro i hi
    have h03 : (3 : Fin 4) ≠ 0 := by decide
    have hmem : i = 0 ∨ i = 3 := by
      simpa only [PathControl.terminals, Finset.mem_insert, Finset.mem_singleton] using hi
    rcases hmem with rfl | rfl
    · simp [region]
    · simp [region, h03]⟩

theorem region_legal_proper :
    region ⊆ PathControl.terminals ∧ region ≠ ∅ ∧ region ≠ PathControl.terminals := by
  decide

/-- All three actual labelled crossing indicators, not an assumed active row. -/
theorem selected_incidence :
    incidence PathControl.graph PathControl.terminals region selected = ![(1 : ℝ), 0, 0] := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  funext e
  fin_cases e <;>
    norm_num [incidence, PathControl.graph, selected, h10, h20, h30,
      Matrix.cons_val_two, Matrix.cons_val_three]

theorem selected_cost (c : Fin 3 → ℝ) :
    FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region selected) c = c 0 := by
  rw [selected_incidence]
  simp [FiniteCuts.cost_apply, Fin.sum_univ_succ, Matrix.cons_val_two]

/-- Literal cost over every compatible FULL assignment of the four vertices. -/
theorem assignment_cost (c : Fin 3 → ℝ) (s : Cut PathControl.terminals region) :
    FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region s) c =
      (if s.val 0 ≠ s.val 1 then c 0 else 0) +
      (if s.val 1 ≠ s.val 2 then c 1 else 0) +
      (if s.val 2 ≠ s.val 3 then c 2 else 0) := by
  simp [FiniteCuts.cost_apply, incidence, PathControl.graph, Fin.sum_univ_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, add_assoc]

theorem boundary_bits (s : Cut PathControl.terminals region) :
    s.val 0 = true ∧ s.val 3 = false := by
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  constructor
  · simpa [region] using s.property 0 (by simp [PathControl.terminals])
  · simpa [region, h30] using s.property 3 (by simp [PathControl.terminals])

/-- A genuine open strict chamber on the complete Cut subtype. Other cuts have
costs c0+c1+c2,c1,c2; no row-uniqueness surrogate is used. -/
theorem selected_strict_chamber (c : Fin 3 → ℝ)
    (hc0 : 0 < c 0) (hc1 : c 0 < c 1) (hc2 : c 0 < c 2) :
    c ∈ FiniteCuts.chamber (incidence PathControl.graph PathControl.terminals region) selected := by
  intro s hs
  obtain ⟨h0, h3⟩ := boundary_bits s
  rw [selected_cost c, assignment_cost c s]
  cases h1 : s.val 1 <;> cases h2 : s.val 2
  · exfalso
    apply hs
    apply Subtype.ext
    funext i
    have hn10 : (1 : Fin 4) ≠ 0 := by decide
    have hn20 : (2 : Fin 4) ≠ 0 := by decide
    have hn30 : (3 : Fin 4) ≠ 0 := by decide
    fin_cases i <;> simp [selected, h0, h1, h2, h3, hn10, hn20, hn30]
  · simp [h0, h1, h2, h3]
    linarith
  · simpa [h0, h1, h2, h3] using hc1
  · simpa [h0, h1, h2, h3] using hc2

theorem chamber123 :
    capacity123 ∈ FiniteCuts.chamber (incidence PathControl.graph PathControl.terminals region) selected := by
  apply selected_strict_chamber <;>
    norm_num [capacity123, PathControl.weights123, Matrix.cons_val_two]

theorem chamber132 :
    capacity132 ∈ FiniteCuts.chamber (incidence PathControl.graph PathControl.terminals region) selected := by
  apply selected_strict_chamber <;>
    norm_num [capacity132, PathControl.weights132, Matrix.cons_val_two]

theorem native_minimum123 : minCut PathControl.graph PathControl.terminals region capacity123 = 1 := by
  calc
    minCut PathControl.graph PathControl.terminals region capacity123 =
        FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region selected) capacity123 :=
      FiniteCuts.value_eq_on_chamber _ selected capacity123 chamber123
    _ = capacity123 0 := selected_cost capacity123
    _ = 1 := by norm_num [capacity123, PathControl.weights123]

theorem native_minimum132 : minCut PathControl.graph PathControl.terminals region capacity132 = 1 := by
  calc
    minCut PathControl.graph PathControl.terminals region capacity132 =
        FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region selected) capacity132 :=
      FiniteCuts.value_eq_on_chamber _ selected capacity132 chamber132
    _ = capacity132 0 := selected_cost capacity132
    _ = 1 := by norm_num [capacity132, PathControl.weights132]

theorem strict_chamber_unique {c : Fin 3 → ℝ}
    (hc : c ∈ FiniteCuts.chamber (incidence PathControl.graph PathControl.terminals region) selected)
    (s : Cut PathControl.terminals region)
    (hs : ∀ t : Cut PathControl.terminals region,
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region s) c ≤
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region t) c) : s = selected := by
  by_contra hne
  exact (not_lt_of_ge (hs selected)) (hc s hne)

theorem unique_minimum123 (s : Cut PathControl.terminals region)
    (hs : ∀ t : Cut PathControl.terminals region,
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region s) capacity123 ≤
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region t) capacity123) : s = selected :=
  strict_chamber_unique chamber123 s hs

theorem unique_minimum132 (s : Cut PathControl.terminals region)
    (hs : ∀ t : Cut PathControl.terminals region,
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region s) capacity132 ≤
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals region t) capacity132) : s = selected :=
  strict_chamber_unique chamber132 s hs

/-- Complementary proper region and the complementary FULL assignment. -/
abbrev rightRegion : Finset (Fin 4) := {3}

def rightSelected : Cut PathControl.terminals rightRegion :=
  ⟨fun i => !(decide (i = 0)), by
    intro i hi
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have hmem : i = 0 ∨ i = 3 := by
      simpa only [PathControl.terminals, Finset.mem_insert, Finset.mem_singleton] using hi
    rcases hmem with rfl | rfl
    · simp [rightRegion, h03]
    · simp [rightRegion, h30]⟩

theorem right_region_legal_proper :
    rightRegion ⊆ PathControl.terminals ∧ rightRegion ≠ ∅ ∧ rightRegion ≠ PathControl.terminals := by
  decide

/-- These are ALL proper nonempty terminal subsets, not a selected row family. -/
theorem proper_regions_exhaustive : ∀ A : Finset (Fin 4),
    A ⊆ PathControl.terminals → A ≠ ∅ → A ≠ PathControl.terminals →
      A = region ∨ A = rightRegion := by
  decide

def complementToLeft (s : Cut PathControl.terminals rightRegion) :
    Cut PathControl.terminals region :=
  ⟨fun i => !(s.val i), by
    intro i hi
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    have h03 : (0 : Fin 4) ≠ 3 := by decide
    have hmem : i = 0 ∨ i = 3 := by
      simpa only [PathControl.terminals, Finset.mem_insert, Finset.mem_singleton] using hi
    rcases hmem with rfl | rfl
    · have h0 : s.val 0 = false := by
        simpa [rightRegion, h03] using s.property 0 (by simp [PathControl.terminals])
      simp [region, h0]
    · have h3 : s.val 3 = true := by
        simpa [rightRegion] using s.property 3 (by simp [PathControl.terminals])
      simp [region, h30, h3]⟩

theorem complement_incidence (s : Cut PathControl.terminals rightRegion) :
    incidence PathControl.graph PathControl.terminals region (complementToLeft s) =
      incidence PathControl.graph PathControl.terminals rightRegion s := by
  funext e
  unfold incidence
  dsimp only [complementToLeft]
  cases hs : s.val (PathControl.graph.source e) <;>
    cases ht : s.val (PathControl.graph.target e) <;> simp [hs, ht]

theorem complement_right_selected : complementToLeft rightSelected = selected := by
  apply Subtype.ext
  funext i
  simp [complementToLeft, rightSelected, selected]

theorem right_selected_incidence :
    incidence PathControl.graph PathControl.terminals rightRegion rightSelected = ![(1 : ℝ), 0, 0] := by
  rw [← complement_incidence rightSelected, complement_right_selected]
  exact selected_incidence

theorem complement_ne_selected (s : Cut PathControl.terminals rightRegion) (hs : s ≠ rightSelected) :
    complementToLeft s ≠ selected := by
  intro he
  apply hs
  apply Subtype.ext
  funext i
  have hi := congrArg (fun t : Cut PathControl.terminals region => t.val i) he
  change Bool.not (s.val i) = decide (i = 0) at hi
  simpa [rightSelected] using congrArg Bool.not hi

theorem right_selected_strict_chamber (c : Fin 3 → ℝ)
    (hc0 : 0 < c 0) (hc1 : c 0 < c 1) (hc2 : c 0 < c 2) :
    c ∈ FiniteCuts.chamber (incidence PathControl.graph PathControl.terminals rightRegion) rightSelected := by
  intro s hs
  have hlt := selected_strict_chamber c hc0 hc1 hc2 (complementToLeft s) (complement_ne_selected s hs)
  simpa only [selected_incidence, right_selected_incidence, complement_incidence] using hlt

theorem right_chamber123 :
    capacity123 ∈ FiniteCuts.chamber (incidence PathControl.graph PathControl.terminals rightRegion) rightSelected := by
  apply right_selected_strict_chamber <;>
    norm_num [capacity123, PathControl.weights123, Matrix.cons_val_two]

theorem right_chamber132 :
    capacity132 ∈ FiniteCuts.chamber (incidence PathControl.graph PathControl.terminals rightRegion) rightSelected := by
  apply right_selected_strict_chamber <;>
    norm_num [capacity132, PathControl.weights132, Matrix.cons_val_two]

theorem right_selected_cost (c : Fin 3 → ℝ) :
    FiniteCuts.cost (incidence PathControl.graph PathControl.terminals rightRegion rightSelected) c = c 0 := by
  rw [right_selected_incidence]
  simp [FiniteCuts.cost_apply, Fin.sum_univ_succ, Matrix.cons_val_two]

theorem right_native_minimum123 : minCut PathControl.graph PathControl.terminals rightRegion capacity123 = 1 := by
  calc
    minCut PathControl.graph PathControl.terminals rightRegion capacity123 =
        FiniteCuts.cost (incidence PathControl.graph PathControl.terminals rightRegion rightSelected) capacity123 :=
      FiniteCuts.value_eq_on_chamber _ rightSelected capacity123 right_chamber123
    _ = capacity123 0 := right_selected_cost capacity123
    _ = 1 := by norm_num [capacity123, PathControl.weights123]

theorem right_native_minimum132 : minCut PathControl.graph PathControl.terminals rightRegion capacity132 = 1 := by
  calc
    minCut PathControl.graph PathControl.terminals rightRegion capacity132 =
        FiniteCuts.cost (incidence PathControl.graph PathControl.terminals rightRegion rightSelected) capacity132 :=
      FiniteCuts.value_eq_on_chamber _ rightSelected capacity132 right_chamber132
    _ = capacity132 0 := right_selected_cost capacity132
    _ = 1 := by norm_num [capacity132, PathControl.weights132]

theorem right_unique_minimum123 (s : Cut PathControl.terminals rightRegion)
    (hs : ∀ t : Cut PathControl.terminals rightRegion,
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals rightRegion s) capacity123 ≤
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals rightRegion t) capacity123) : s = rightSelected := by
  by_contra hne
  exact (not_lt_of_ge (hs rightSelected)) (right_chamber123 s hne)

theorem right_unique_minimum132 (s : Cut PathControl.terminals rightRegion)
    (hs : ∀ t : Cut PathControl.terminals rightRegion,
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals rightRegion s) capacity132 ≤
      FiniteCuts.cost (incidence PathControl.graph PathControl.terminals rightRegion t) capacity132) : s = rightSelected := by
  by_contra hne
  exact (not_lt_of_ge (hs rightSelected)) (right_chamber132 s hne)

/-- BOTH actual active rows, ordered as {B0},{B1}; the preceding exhaustiveness
lemma identifies this family with every proper nonempty terminal region. -/
def activeY : Matrix (Fin 2) (Fin 3) ℝ :=
  ![incidence PathControl.graph PathControl.terminals region selected,
    incidence PathControl.graph PathControl.terminals rightRegion rightSelected]

def delta : Fin 3 → ℝ := fun e => capacity132 e - capacity123 e

theorem activeY_row (r : Fin 2) : activeY r = ![(1 : ℝ), 0, 0] := by
  fin_cases r <;> simp [activeY, selected_incidence, right_selected_incidence]

theorem delta_explicit : delta = ![(0 : ℝ), 1, -1] := by
  funext e
  fin_cases e <;>
    norm_num [delta, capacity123, capacity132, PathControl.weights123, PathControl.weights132,
      Matrix.cons_val_two, Matrix.cons_val_three]

theorem delta_nonzero : delta ≠ 0 := by
  intro h
  have he := congrFun h (1 : Fin 3)
  rw [delta_explicit] at he
  norm_num at he

theorem activeY_mulVec_delta : activeY *ᵥ delta = 0 := by
  funext r
  simp [Matrix.mulVec, dotProduct, activeY_row, delta_explicit,
    Fin.sum_univ_succ, Matrix.cons_val_two]

theorem delta_mem_kernel : delta ∈ LinearMap.ker activeY.mulVecLin := by
  change activeY.mulVecLin delta = 0
  rw [Matrix.mulVecLin_apply]
  exact activeY_mulVec_delta

/-- Primitive adjacency of the ACTUAL unweighted path, retaining both
orientations and every actual edge occurrence as its witness. -/
def Adj (i j : Fin 4) : Prop := ∃ e : Fin 3,
  (PathControl.graph.source e = i ∧ PathControl.graph.target e = j) ∨
  (PathControl.graph.source e = j ∧ PathControl.graph.target e = i)

theorem adj_zero_iff (x : Fin 4) : Adj 0 x ↔ x = 1 := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  simp [Adj, Fin.exists_fin_succ, PathControl.graph, Matrix.cons_val_two,
    Matrix.cons_val_three, h10, h20, h30, eq_comm]

theorem adj_three_iff (x : Fin 4) : Adj 3 x ↔ x = 2 := by
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  simp [Adj, Fin.exists_fin_succ, PathControl.graph, Matrix.cons_val_two,
    Matrix.cons_val_three, h03, h13, h23, eq_comm]

/-- Terminal-fixed underlying graph automorphisms are trivial. Even forward
adjacency preservation suffices; capacity preservation is not assumed. -/
theorem terminal_fixed_vertex_equiv_trivial (σ : Fin 4 ≃ Fin 4)
    (h0 : σ 0 = 0) (h3 : σ 3 = 3)
    (ha : ∀ i j, Adj i j → Adj (σ i) (σ j)) : σ = Equiv.refl (Fin 4) := by
  have h1 : σ 1 = 1 := (adj_zero_iff (σ 1)).mp (by
    simpa only [h0] using ha 0 1 ((adj_zero_iff 1).mpr rfl))
  have h2 : σ 2 = 2 := (adj_three_iff (σ 2)).mp (by
    simpa only [h3] using ha 3 2 ((adj_three_iff 2).mpr rfl))
  apply Equiv.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Ordinary comparison-map endpoint condition, not an automorphism-triviality
or fingerprint axiom. Both possible edge orientations are admitted. -/
def EndpointMap (σ : Fin 4 ≃ Fin 4) (τ : Fin 3 ≃ Fin 3) : Prop := ∀ e,
  (PathControl.graph.source (τ e) = σ (PathControl.graph.source e) ∧
    PathControl.graph.target (τ e) = σ (PathControl.graph.target e)) ∨
  (PathControl.graph.source (τ e) = σ (PathControl.graph.target e) ∧
    PathControl.graph.target (τ e) = σ (PathControl.graph.source e))

theorem endpointMap_adj (σ : Fin 4 ≃ Fin 4) (τ : Fin 3 ≃ Fin 3) (hm : EndpointMap σ τ) :
    ∀ i j, Adj i j → Adj (σ i) (σ j) := by
  intro i j he
  obtain ⟨e, he⟩ := he
  refine ⟨τ e, ?_⟩
  rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hm e with ⟨hms, hmt⟩ | ⟨hms, hmt⟩
  · exact Or.inl ⟨hms.trans (congrArg σ hs), hmt.trans (congrArg σ ht)⟩
  · exact Or.inr ⟨hms.trans (congrArg σ ht), hmt.trans (congrArg σ hs)⟩
  · exact Or.inr ⟨hms.trans (congrArg σ hs), hmt.trans (congrArg σ ht)⟩
  · exact Or.inl ⟨hms.trans (congrArg σ ht), hmt.trans (congrArg σ hs)⟩

theorem unordered_endpoints_injective (e f : Fin 3)
    (h : (PathControl.graph.source e = PathControl.graph.source f ∧
          PathControl.graph.target e = PathControl.graph.target f) ∨
         (PathControl.graph.source e = PathControl.graph.target f ∧
          PathControl.graph.target e = PathControl.graph.source f)) : e = f := by
  fin_cases e <;> fin_cases f <;> revert h <;> decide

theorem terminal_fixed_edge_equiv_trivial (σ : Fin 4 ≃ Fin 4) (τ : Fin 3 ≃ Fin 3)
    (h0 : σ 0 = 0) (h3 : σ 3 = 3) (hm : EndpointMap σ τ) : τ = Equiv.refl (Fin 3) := by
  have hσ := terminal_fixed_vertex_equiv_trivial σ h0 h3 (endpointMap_adj σ τ hm)
  apply Equiv.ext
  intro e
  apply unordered_endpoints_injective (τ e) e
  simpa only [hσ, Equiv.refl_apply] using hm e

theorem no_terminal_fixed_capacity_preserving_iso (σ : Fin 4 ≃ Fin 4) (τ : Fin 3 ≃ Fin 3)
    (h0 : σ 0 = 0) (h3 : σ 3 = 3) (hm : EndpointMap σ τ)
    (hc : ∀ e, capacity132 (τ e) = capacity123 e) : False := by
  have hτ := terminal_fixed_edge_equiv_trivial σ τ h0 h3 hm
  have he := hc (1 : Fin 3)
  rw [hτ] at he
  norm_num [capacity123, capacity132, PathControl.weights123, PathControl.weights132] at he

/-- Existing accepted polynomial/ratio coincidence is retained for EVERY
boundary mask; the new native/strict/kernel/topology proofs add its missing context. -/
theorem all_boundary_polynomial_and_ratio_coincide (A : Finset (Fin 4)) :
    polynomial PathControl.graph PathControl.terminals A PathControl.weights123 =
      polynomial PathControl.graph PathControl.terminals A PathControl.weights132 ∧
    Ratio.normalized PathControl.graph PathControl.terminals A PathControl.weights123 =
      Ratio.normalized PathControl.graph PathControl.terminals A PathControl.weights132 :=
  ⟨PathControl.polynomial_coincide A, PathControl.normalized_coincide A⟩

theorem positive_distinct_capacities :
    (∀ e, 0 < PathControl.weights123 e) ∧ (∀ e, 0 < PathControl.weights132 e) ∧
      PathControl.weights123 ≠ PathControl.weights132 :=
  ⟨PathControl.capacities_positive.1, PathControl.capacities_positive.2, PathControl.capacities_distinct⟩

end SixBirdsQGGR.CutPartition.PathControlCompleteness
