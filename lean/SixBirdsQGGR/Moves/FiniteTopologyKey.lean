import SixBirdsQGGR.Moves.TerminalFixedWeightedKey
import SixBirdsQGGR.Moves.FixedInverseTemplates
import SixBirdsQGGR.Moves.TerminalIsoCells
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-!
P4377 SOURCE ONLY. Original T7.COVERAGE: finite complete topology-key bank
under independent source vertex/raw-edge caps and fixed ordered terminal labels.

The accepted weighted codec is applied to actual zero-reweighted snapshots.
The ordinary weighted key, its order, and its isomorphism semantics are unchanged.
The finite bank consists of actual bounded lists over finite palettes; its
coverage is earned from Naming, TerminalValid, and canonical-minimum membership.

An earned full occurrence equivalence preserves mapped NORMALIZED UNORDERED
endpoints. Raw orientation/order and original capacities are not invariants of
this topology key. Arbitrary-real affine transport across the canonical NAME
change remains a separate obligation. No selector/admission/native/cell/word
coverage law is assumed. No Lean/lake/object/audit/review/delegation was run.
-/
noncomputable section
open scoped Classical
namespace SixBirdsQGGR.Moves.FiniteTopologyKey
open SourceGraphDecoding FixedInverseTemplates TerminalFixedWeightedKey
open ConcreteAffineMoves ModuleUniqueBranches
open Prod.Lex

/-- Zero capacities are used only to request the accepted codec's topology quotient.
All stored edge occurrences remain present; no normalizer is called. -/
def zeroSnapshot (g : Data) : Data := reweight g (fun _ => 0)

def topologyKey (g : Data) : Key := canonicalKey (zeroSnapshot g)

theorem terminalValid_zero (g : Data) (hg : TerminalValid g) : TerminalValid (zeroSnapshot g) :=
  hg

theorem zero_edgeCount (g : Data) : (zeroSnapshot g).weighted_edges.length = g.weighted_edges.length := by
  change ((actualFrame g).rows (fun _ => 0)).length = g.weighted_edges.length
  simp only [Frame.rows, List.length_ofFn]

theorem zero_nodes (g : Data) : GraphAcceptance.nodes (zeroSnapshot g) = GraphAcceptance.nodes g := by
  have he := congrArg (fun s : Shape => s.edges.flatMap (fun p => [p.1, p.2]))
    (erase_reweight g (fun _ => 0))
  have hf : (zeroSnapshot g).weighted_edges.flatMap (fun r => [r.left, r.right]) =
      g.weighted_edges.flatMap (fun r => [r.left, r.right]) := by
    simpa only [zeroSnapshot, erase, List.flatMap_map, Function.comp_def] using he
  simp only [GraphAcceptance.nodes, GraphAcceptance.terminalNodes, hf]
  rfl

theorem zero_weights (g : Data) (r : Row) (hr : r ∈ (zeroSnapshot g).weighted_edges) : r.weight = 0 := by
  change r ∈ List.ofFn (fun i : Occurrence g =>
    (⟨(actualFrame g).left i, (actualFrame g).right i, 0⟩ : Row)) at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  rfl

/-- Derived exact metadata bound; no tuple-count/coverage hypothesis is added. -/
theorem terminal_tuple_length (g : Data) (hg : TerminalValid g) :
    g.boundary_nodes.length = g.boundaries.length :=
  ((terminal_count_guard_iff g).mpr hg).2.1

theorem tuple_label_mem (g : Data) (hg : TerminalValid g) (p : String × String)
    (hp : p ∈ g.boundary_nodes) : p.1 ∈ g.boundaries := by
  have hm : p.1 ∈ (g.boundary_nodes.map Prod.fst).toFinset :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [hg.2.2.1] at hm
  exact List.mem_toFinset.mp hm

def namePalette (labels : List String) (V : ℕ) : Finset String :=
  (labels.map terminalToken).toFinset ∪ (interiorNames V).toFinset

def mapPalette (labels : List String) (V : ℕ) : Finset MapCode :=
  (labels.toFinset.product (namePalette labels V)).image mapCode

def rowPalette (labels : List String) (V : ℕ) : Finset RowCode :=
  ((namePalette labels V).product (namePalette labels V)).image
    (fun p => rowCode (normRow (⟨p.1, p.2, 0⟩ : Row)))

theorem interiorNames_mono {n V : ℕ} (hn : n ≤ V) : interiorNames n ⊆ interiorNames V := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (interiorNames_mem n x).mp hx
  exact (interiorNames_mem V (interiorName i)).mpr ⟨i, hi.trans_le hn, rfl⟩

/-- The accepted Naming law has finite range on the ENTIRE source support. -/
theorem naming_mem_palette (g : Data) (hg : TerminalValid g) (labels : List String)
    (hl : g.boundaries = labels) (V : ℕ) (hv : (GraphAcceptance.nodes g).length ≤ V)
    (f : String → String) (hf : Naming g f) (x : String) (hx : x ∈ support g) :
    f x ∈ namePalette labels V := by
  by_cases ht : x ∈ GraphAcceptance.terminalNodes g
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    apply Finset.mem_union.mpr
    left
    apply List.mem_toFinset.mpr
    rw [hf.1 p hp]
    exact List.mem_map.mpr ⟨p.1, hl ▸ tuple_label_mem g hg p hp, rfl⟩
  · have hfree : (GraphAcceptance.freeNodes g).length ≤ V :=
      (List.length_filter_le _ (GraphAcceptance.nodes g)).trans hv
    have hm : f x ∈ interiorNames (GraphAcceptance.freeNodes g).length :=
      hf.2.subset (List.mem_map.mpr ⟨x, (GraphAcceptance.free_mem g x).mpr ⟨hx, ht⟩, rfl⟩)
    exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr (interiorNames_mono hfree hm)))

/-- A real finite carrier for bounded lists: length index and a finite function
to the palette subtype. It is not a finiteness/coverage proof field. -/
abbrev BoundedList {α : Type*} (A : Finset α) (B : ℕ) :=
  Σ k : Fin (B + 1), Fin k.val → A

instance boundedListFintype {α : Type*} (A : Finset α) (B : ℕ) : Fintype (BoundedList A B) := by
  classical
  unfold BoundedList
  infer_instance

def decodeList {α : Type*} {A : Finset α} {B : ℕ} (s : BoundedList A B) : List α :=
  List.ofFn (fun i => (s.2 i).val)

theorem boundedList_complete {α : Type*} (A : Finset α) (B : ℕ) (xs : List α)
    (hlen : xs.length ≤ B) (hm : ∀ x ∈ xs, x ∈ A) :
    ∃ s : BoundedList A B, decodeList s = xs := by
  refine ⟨⟨⟨xs.length, Nat.lt_succ_of_le hlen⟩,
    fun i => ⟨xs.get i, hm _ (List.get_mem _ _)⟩⟩, ?_⟩
  exact List.ofFn_get xs

abbrev Syntax (labels : List String) (V E : ℕ) :=
  BoundedList (mapPalette labels V) labels.length × BoundedList (rowPalette labels V) E

instance syntaxFintype (labels : List String) (V E : ℕ) : Fintype (Syntax labels V E) := by
  unfold Syntax
  infer_instance

def decodeKey {labels : List String} {V E : ℕ} (s : Syntax labels V E) : Key :=
  toLex (labels, toLex (decodeList s.1, decodeList s.2))

/-- Globally fixed by the ordered label signature and INDEPENDENT graph caps.
Conservative extra list codes need not represent a valid or canonical source. -/
def bank (labels : List String) (V E : ℕ) : Finset Key :=
  Finset.univ.image (decodeKey (labels := labels) (V := V) (E := E))

theorem key_mem_bank (labels : List String) (V E : ℕ) (ms : List MapCode) (rs : List RowCode)
    (hmLen : ms.length ≤ labels.length) (hm : ∀ c ∈ ms, c ∈ mapPalette labels V)
    (hrLen : rs.length ≤ E) (hr : ∀ c ∈ rs, c ∈ rowPalette labels V) :
    toLex (labels, toLex (ms, rs)) ∈ bank labels V E := by
  obtain ⟨m, hmd⟩ := boundedList_complete (mapPalette labels V) labels.length ms hmLen hm
  obtain ⟨r, hrd⟩ := boundedList_complete (rowPalette labels V) E rs hrLen hr
  apply Finset.mem_image.mpr
  exact ⟨(m, r), Finset.mem_univ _, by simp only [decodeKey, hmd, hrd]⟩

/-- Every actual zero-weight Naming encoding enters the finite bank. The tuple
length bound is DERIVED from TerminalValid, not assumed as a bank-coverage law. -/
theorem encode_mem_bank (g : Data) (hg : TerminalValid g) (labels : List String)
    (hl : g.boundaries = labels) (V E : ℕ) (hv : (GraphAcceptance.nodes g).length ≤ V)
    (he : g.weighted_edges.length ≤ E) (hz : ∀ r ∈ g.weighted_edges, r.weight = 0)
    (f : String → String) (hf : Naming g f) : encode g f ∈ bank labels V E := by
  unfold encode
  rw [hl]
  apply key_mem_bank labels V E
  · simpa only [List.length_mergeSort, List.length_map, mapTerminals,
      terminal_tuple_length g hg, hl] using (le_refl labels.length)
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hc)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    apply Finset.mem_image.mpr
    refine ⟨(q.1, f q.2), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_toFinset.mpr (hl ▸ tuple_label_mem g hg q hq)
    · exact naming_mem_palette g hg labels hl V hv f hf q.2 (terminal_endpoint_mem g q hq)
  · simpa only [List.length_mergeSort, List.length_map, mapRows] using he
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hc)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    apply Finset.mem_image.mpr
    refine ⟨(f q.left, f q.right), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact naming_mem_palette g hg labels hl V hv f hf q.left (row_endpoint_mem g q hq).1
    · exact naming_mem_palette g hg labels hl V hv f hf q.right (row_endpoint_mem g q hq).2
    · simp only [mapRow, hz q hq]

theorem canonical_zeroKey_mem_bank (g : Data) (hg : TerminalValid g) (labels : List String)
    (hl : g.boundaries = labels) (V E : ℕ) (hv : (GraphAcceptance.nodes g).length ≤ V)
    (he : g.weighted_edges.length ≤ E) (hz : ∀ r ∈ g.weighted_edges, r.weight = 0) :
    canonicalKey g ∈ bank labels V E := by
  have hc : canonicalKey g ∈ encodingSet g := Finset.min'_mem _ _
  obtain ⟨f, hf, hfc⟩ := (mem_encodingSet_iff g hg _).mp hc
  rw [← hfc]
  exact encode_mem_bank g hg labels hl V E hv he hz f hf

/-- Every capped terminal-valid source topology has a key in ONE fixed finite
bank. Depth plays no role in either independent source-size hypothesis. -/
theorem topologyKey_mem_bank (g : Data) (hg : TerminalValid g) (labels : List String)
    (hl : g.boundaries = labels) (V E : ℕ) (hv : (GraphAcceptance.nodes g).length ≤ V)
    (he : g.weighted_edges.length ≤ E) : topologyKey g ∈ bank labels V E := by
  apply canonical_zeroKey_mem_bank (zeroSnapshot g) (terminalValid_zero g hg) labels hl V E
  · simpa only [zero_nodes] using hv
  · simpa only [zero_edgeCount] using he
  · exact zero_weights g

/-- EXACT accepted isomorphism semantics, applied to actual zero snapshots.
No assertion about equality of the original ordinary weighted keys is made. -/
theorem topologyKey_eq_iff (g h : Data) (hg : TerminalValid g) (hh : TerminalValid h) :
    topologyKey g = topologyKey h ↔ Nonempty (WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :=
  canonicalKey_eq_iff (zeroSnapshot g) (zeroSnapshot h) (terminalValid_zero g hg) (terminalValid_zero h hh)

theorem topologyKey_ordered_labels {g h : Data} (he : topologyKey g = topologyKey h) :
    g.boundaries = h.boundaries := by
  have hl := canonicalKey_ordered_labels (g := zeroSnapshot g) (h := zeroSnapshot h) he
  exact hl

theorem topologyKey_eq_iff_checker (g h : Data) (hg : TerminalValid g) (hh : TerminalValid h) :
    topologyKey g = topologyKey h ↔ weightedIsoB (zeroSnapshot g) (zeroSnapshot h) = true :=
  canonicalKey_eq_iff_checker (zeroSnapshot g) (zeroSnapshot h)
    (terminalValid_zero g hg) (terminalValid_zero h hh)

theorem ofFn_get_map {α β : Type*} (xs : List α) (f : α → β) :
    List.ofFn (fun i : Fin xs.length => f (xs.get i)) = xs.map f := by
  change List.ofFn (f ∘ xs.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem mappedRowPermutation {g h : Data} (i : WeightedIso g h) :
    (List.ofFn (fun j : Occurrence g => mapRow i.map (g.weighted_edges.get j))).Perm
      (List.ofFn (fun k : Occurrence h => normRow (h.weighted_edges.get k))) := by
  rw [ofFn_get_map, ofFn_get_map]
  exact i.edge_rows

/-- Full occurrence bijection from the actual mapped-row permutation. Distinct
positions remain distinct even when normalized endpoint/weight rows coincide. -/
def isoOccurrences {g h : Data} (i : WeightedIso g h) : Occurrence g ≃ Occurrence h :=
  TerminalIsoCells.ofFnPermEquiv (mappedRowPermutation i)

theorem isoOccurrence_row {g h : Data} (i : WeightedIso g h) (j : Occurrence g) :
    normRow (h.weighted_edges.get (isoOccurrences i j)) = mapRow i.map (g.weighted_edges.get j) :=
  TerminalIsoCells.ofFnPermEquiv_value (mappedRowPermutation i) j

def zeroOccurrenceEquiv (g : Data) : Occurrence g ≃ Occurrence (zeroSnapshot g) :=
  finCongr (zero_edgeCount g).symm

theorem zero_get (g : Data) (j : Occurrence g) :
    (zeroSnapshot g).weighted_edges.get (zeroOccurrenceEquiv g j) =
      ⟨(g.weighted_edges.get j).left, (g.weighted_edges.get j).right, 0⟩ := by
  change (List.ofFn (fun i : Occurrence g =>
    (⟨(actualFrame g).left i, (actualFrame g).right i, 0⟩ : Row))).get _ = _
  rw [List.get_ofFn]
  rfl

/-- Explicit equivalence of the ORIGINAL source occurrence Fin carriers. -/
def topologyOccurrences {g h : Data} (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    Occurrence g ≃ Occurrence h :=
  (zeroOccurrenceEquiv g).trans ((isoOccurrences i).trans (zeroOccurrenceEquiv h).symm)

theorem target_zero_occurrence {g h : Data} (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (j : Occurrence g) : zeroOccurrenceEquiv h (topologyOccurrences i j) =
      isoOccurrences i (zeroOccurrenceEquiv g j) :=
  (zeroOccurrenceEquiv h).apply_symm_apply _

/-- Normalized UNORDERED endpoint correspondence. The raw orientation may flip
per occurrence; the ordinary source capacity is intentionally absent. -/
theorem topologyOccurrence_endpoints {g h : Data}
    (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) (j : Occurrence g) :
    (min (h.weighted_edges.get (topologyOccurrences i j)).left (h.weighted_edges.get (topologyOccurrences i j)).right,
     max (h.weighted_edges.get (topologyOccurrences i j)).left (h.weighted_edges.get (topologyOccurrences i j)).right) =
    (min (i.map (g.weighted_edges.get j).left) (i.map (g.weighted_edges.get j).right),
     max (i.map (g.weighted_edges.get j).left) (i.map (g.weighted_edges.get j).right)) := by
  have hr := isoOccurrence_row i (zeroOccurrenceEquiv g j)
  rw [← target_zero_occurrence i j, zero_get, zero_get] at hr
  exact congrArg (fun r : Row => (r.left, r.right)) hr

theorem topologyKey_occurrence_return (g h : Data) (hg : TerminalValid g) (hh : TerminalValid h)
    (he : topologyKey g = topologyKey h) :
    ∃ i : WeightedIso (zeroSnapshot g) (zeroSnapshot h),
      ∃ e : Occurrence g ≃ Occurrence h, ∀ j,
        (min (h.weighted_edges.get (e j)).left (h.weighted_edges.get (e j)).right,
         max (h.weighted_edges.get (e j)).left (h.weighted_edges.get (e j)).right) =
        (min (i.map (g.weighted_edges.get j).left) (i.map (g.weighted_edges.get j).right),
         max (i.map (g.weighted_edges.get j).left) (i.map (g.weighted_edges.get j).right)) := by
  obtain ⟨i⟩ := (topologyKey_eq_iff g h hg hh).mp he
  exact ⟨i, topologyOccurrences i, topologyOccurrence_endpoints i⟩

end SixBirdsQGGR.Moves.FiniteTopologyKey
