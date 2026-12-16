import SixBirdsQGGR.Moves.CommonGraphGuard
import Mathlib.Combinatorics.Quiver.Symmetric
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.CategoryTheory.Category.Basic

open scoped List

/-!
P4149 SOURCE ONLY: concrete legal objects and finite symmetric source words.
The checked CommonGraphGuard004 laws are reused unchanged. A forward edge
contains the actual Move, execute equation and computed admission equation.
An inverse edge is precisely the converse of one such forward edge. Native
fingerprint/uniqueness preservation is proved, never stored as an edge field.
Library Quiver.Path supplies finite word operations; no new handwritten runtime
recursion, inverse enumeration, bounded-census or unrestricted P1 claim occurs.
-/
namespace SixBirdsQGGR.Moves.LegalSymmetricWords
open CutGraph SourceGraphDecoding

def legalB (g : Data) : Bool :=
  GraphAcceptance.structuralB g && GraphAcceptance.uniqueB (GraphAcceptance.analyze g)

theorem legalB_iff (g : Data) : legalB g = true ↔
    GraphAcceptance.structuralB g = true ∧
      GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true := by
  simp only [legalB,Bool.and_eq_true]

theorem legal_valid (g : Data) (hg : legalB g = true) : GraphAcceptance.Valid g :=
  (GraphAcceptance.structuralB_iff g).mp ((legalB_iff g).mp hg).1

theorem legal_analysis_unique (g : Data) (hg : legalB g = true) :
    GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true := ((legalB_iff g).mp hg).2

/-- Only actual source computation equations are fields. No native minCut,
minimum, fingerprint, source-cache correctness or target preservation is stored. -/
structure Forward (g h : Data) where
  move : GraphAcceptance.Move
  executed : GraphAcceptance.execute? g move = some h
  admitted : GraphAcceptance.admitB g (GraphAcceptance.analyze g) move h = true

namespace Forward
variable {g h : Data}

def ofAdmission (m : GraphAcceptance.Move)
    (ha : GraphAcceptance.admitB g (GraphAcceptance.analyze g) m h = true) : Forward g h :=
  ⟨m,((GraphAcceptance.admitB_iff g h (GraphAcceptance.analyze g) m).mp ha).2.2.2.1,ha⟩

theorem legal (f : Forward g h) : legalB g = true ∧ legalB h = true := by
  obtain ⟨vg,vh,_,_,hc⟩ := (GraphAcceptance.admitB_iff g h (GraphAcceptance.analyze g) f.move).mp f.admitted
  obtain ⟨_,ug,uh,_,_⟩ := GraphAcceptance.cachedGuardB_earns g h (GraphAcceptance.analyze g) hc
  exact ⟨(legalB_iff g).mpr ⟨(GraphAcceptance.structuralB_iff g).mpr vg,ug⟩,
    (legalB_iff h).mpr ⟨(GraphAcceptance.structuralB_iff h).mpr vh,uh⟩⟩

theorem labels (f : Forward g h) : g.boundaries = h.boundaries :=
  (GraphAcceptance.execute_boundaries g h f.move f.executed).symm

theorem actual_proposal (f : Forward g h) : (f.move,h) ∈ GraphAcceptance.proposals g :=
  (GraphAcceptance.admitted_structure g h (GraphAcceptance.analyze g) f.move f.admitted).2.2.2

end Forward

theorem forward_iff_source (g h : Data) :
    Nonempty (Forward g h) ↔ GraphAcceptance.SourceStep g h := by
  change Nonempty (Forward g h) ↔ ∃ m, GraphAcceptance.admitB g (GraphAcceptance.analyze g) m h = true
  constructor
  · rintro ⟨f⟩
    exact ⟨f.move,f.admitted⟩
  · rintro ⟨m,hm⟩
    exact ⟨Forward.ofAdmission m hm⟩

/-- Exact converse, not an inverse search function or a list of templates. -/
abbrev Inverse (g h : Data) := Forward h g

theorem inverse_iff_source_converse (g h : Data) :
    Nonempty (Inverse g h) ↔ GraphAcceptance.GuardedInverse g h := by
  change Nonempty (Forward h g) ↔ GraphAcceptance.SourceStep h g
  exact forward_iff_source h g

/-- Every letter retains its orientation and actual admitted source action. -/
abbrev Step (g h : Data) := Forward g h ⊕ Forward h g

namespace Step
variable {g h : Data}

def reverse (e : Step g h) : Step h g := e.swap

theorem reverse_reverse (e : Step g h) : reverse (reverse e) = e := by cases e <;> rfl

theorem legal (e : Step g h) : legalB g = true ∧ legalB h = true := by
  cases e with
  | inl f => exact f.legal
  | inr f => exact ⟨f.legal.2,f.legal.1⟩

theorem labels (e : Step g h) : g.boundaries = h.boundaries := by
  cases e with
  | inl f => exact f.labels
  | inr f => exact f.labels.symm

end Step

instance sourceDataQuiver : Quiver Data where
  Hom := Step

instance sourceDataReverse : Quiver.HasInvolutiveReverse Data where
  toHasReverse := ⟨fun e => Step.reverse e⟩
  inv' e := Step.reverse_reverse e

/-- A word is a finite library path with the actual graph at every vertex. -/
abbrev RawWord (g h : Data) := @Quiver.Path Data sourceDataQuiver g h

namespace RawWord
variable {g h k l : Data}

def identity (g : Data) : RawWord g g := Quiver.Path.nil
def single (e : Step g h) : RawWord g h := Quiver.Hom.toPath e
def compose (p : RawWord g h) (q : RawWord h k) : RawWord g k := Quiver.Path.comp p q
def reverse (p : RawWord g h) : RawWord h g := Quiver.Path.reverse p
def length (p : RawWord g h) : ℕ := Quiver.Path.length p
def vertices (p : RawWord g h) : List Data := Quiver.Path.vertices p

theorem identity_comp (p : RawWord g h) : compose (identity g) p = p := Quiver.Path.nil_comp p
theorem comp_identity (p : RawWord g h) : compose p (identity h) = p := Quiver.Path.comp_nil p
theorem comp_assoc (p : RawWord g h) (q : RawWord h k) (r : RawWord k l) :
    compose (compose p q) r = compose p (compose q r) := Quiver.Path.comp_assoc p q r
theorem reverse_reverse (p : RawWord g h) : reverse (reverse p) = p := Quiver.Path.reverse_reverse p
theorem reverse_comp (p : RawWord g h) (q : RawWord h k) :
    reverse (compose p q) = compose (reverse q) (reverse p) := Quiver.Path.reverse_comp p q
theorem length_identity (g : Data) : length (identity g) = 0 := rfl
theorem length_single (e : Step g h) : length (single e) = 1 := rfl
theorem length_comp (p : RawWord g h) (q : RawWord h k) :
    length (compose p q) = length p + length q := Quiver.Path.length_comp p q

theorem length_reverse (p : RawWord g h) : length (reverse p) = length p := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change ((Quiver.reverse e).toPath.comp p.reverse).length = p.length + 1
    rw [Quiver.Path.length_comp,Quiver.Path.length_toPath]
    change 1 + length (reverse p) = length p + 1
    rw [ih,Nat.add_comm]

theorem vertices_length (p : RawWord g h) : (vertices p).length = length p + 1 :=
  Quiver.Path.vertices_length p
theorem start_mem (p : RawWord g h) : g ∈ vertices p := Quiver.Path.start_mem_vertices p
theorem vertices_comp (p : RawWord g h) (q : RawWord h k) :
    vertices (compose p q) = (vertices p).dropLast ++ vertices q := Quiver.Path.vertices_comp p q

theorem labels (p : RawWord g h) : g.boundaries = h.boundaries := by
  induction p with
  | nil => rfl
  | @cons b c p e ih => exact ih.trans (Step.labels e)

theorem target_legal (p : RawWord g h) (hg : legalB g = true) : legalB h = true := by
  induction p with
  | nil => exact hg
  | @cons b c p e ih => exact (Step.legal e).2

theorem vertex_legal (p : RawWord g h) (hg : legalB g = true) :
    ∀ v ∈ vertices p, legalB v = true := by
  induction p with
  | nil =>
    intro v hv
    have hv' : v = g := List.mem_singleton.mp hv
    subst v
    exact hg
  | @cons b c p e ih =>
    intro v hv
    rcases (Quiver.Path.mem_vertices_cons p e).mp hv with hv | hv
    · exact ih v hv
    · subst v
      exact (Step.legal e).2

theorem vertex_labels (p : RawWord g h) : ∀ v ∈ vertices p, g.boundaries = v.boundaries := by
  induction p with
  | nil =>
    intro v hv
    have hv' : v = g := List.mem_singleton.mp hv
    subst v
    rfl
  | @cons b c p e ih =>
    intro v hv
    rcases (Quiver.Path.mem_vertices_cons p e).mp hv with hv | hv
    · exact ih v hv
    · subst v
      exact (labels p).trans (Step.labels e)

end RawWord

/-- Membership in the category is a computed boolean test, plus the declared
ordered terminal-label list. No native correctness goals are fields. -/
structure Object (labels : List String) where
  data : Data
  ordered_labels : data.boundaries = labels
  checked : legalB data = true

namespace Forward
variable {g h : Data}

def sourceObject (f : Forward g h) : Object g.boundaries := ⟨g,rfl,f.legal.1⟩
def targetObject (f : Forward g h) : Object g.boundaries := ⟨h,f.labels.symm,f.legal.2⟩

def oneStep (f : Forward g h) : RawWord f.sourceObject.data f.targetObject.data :=
  RawWord.single (Sum.inl f)
def inverseOneStep (f : Forward g h) : RawWord f.targetObject.data f.sourceObject.data :=
  RawWord.single (Sum.inr f)

end Forward

abbrev Word {labels : List String} (P Q : Object labels) := RawWord P.data Q.data

/-- The concrete category's morphisms are finite words of actual guarded
forward actions and their exact converses. No cancellation quotient is imposed. -/
instance legalCategory (labels : List String) : CategoryTheory.Category.{0} (Object labels) where
  Hom P Q := Word P Q
  id P := RawWord.identity P.data
  comp p q := RawWord.compose p q
  id_comp := by intros; exact Quiver.Path.nil_comp _
  comp_id := by intros; exact Quiver.Path.comp_nil _
  assoc := by intros; exact Quiver.Path.comp_assoc _ _ _

theorem checked_forward (raw : Lean.Json) (m : GraphAcceptance.Move) (h : Data)
    (hc : GraphAcceptance.checkedMove? raw m = some h) :
    ∃ g, SourceGraphDecoding.GraphDenotes raw g ∧ ∃ f : Forward g h, f.move = m := by
  obtain ⟨g,hg,ha⟩ := (GraphAcceptance.checkedMove_iff raw m h).mp hc
  exact ⟨g,SourceGraphDecoding.graph_sound hg,Forward.ofAdmission m ha,rfl⟩

noncomputable section
open scoped Classical

def native (g : Data) (R : List String) : ℝ :=
  minCut (SourceGraphDecoding.graph g) (boundary g) (GraphAcceptance.region g R) (SourceGraphDecoding.capacity g)

theorem legal_unique_region (g : Data) (hg : legalB g = true) (R : List String)
    (hR : R ∈ GraphAcceptance.regions g) :
    ∃! s : Cut (boundary g) (GraphAcceptance.region g R),
      DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s :=
  (GraphAcceptance.uniqueB_iff g).mp (legal_analysis_unique g hg) R hR

theorem legal_unique_vertices (g : Data) (hg : legalB g = true)
    (A : Finset (Vertex g)) (hA : A ⊆ boundary g) (h0 : A ≠ ∅) (hf : A ≠ boundary g) :
    ∃! s : Cut (boundary g) A,
      DeltaStar.IsMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s := by
  have hv := legal_valid g hg
  obtain ⟨R,hR,he⟩ := GraphAcceptance.region_surjective g hv.1 A hA
  have hn : R ≠ [] := by
    intro hr
    apply h0
    rw [← he,hr,GraphAcceptance.region_nil]
  have ht : R ≠ g.boundaries := by
    intro hr
    apply hf
    rw [← he,hr,GraphAcceptance.region_full g hv.1]
  have hu := legal_unique_region g hg R ((GraphAcceptance.mem_regions g R).mpr ⟨hR,hn,ht⟩)
  rw [he] at hu
  exact hu

namespace Forward
variable {g h : Data}

theorem native (f : Forward g h) (R : List String) (hR : R <+ g.boundaries) :
    LegalSymmetricWords.native g R = LegalSymmetricWords.native h R := by
  obtain ⟨vg,vh,_,_,hc⟩ := (GraphAcceptance.admitB_iff g h (GraphAcceptance.analyze g) f.move).mp f.admitted
  exact GraphAcceptance.guard_native_all_labels g h (GraphAcceptance.analyze g) vg vh f.labels hc R hR

end Forward

namespace Step
variable {g h : Data}

theorem native (e : Step g h) (R : List String) (hR : R <+ g.boundaries) :
    LegalSymmetricWords.native g R = LegalSymmetricWords.native h R := by
  cases e with
  | inl f => exact f.native R hR
  | inr f =>
    have hRh : R <+ h.boundaries := by rw [f.labels]; exact hR
    exact (f.native R hRh).symm

end Step

namespace RawWord
variable {g h : Data}

theorem native (p : RawWord g h) (R : List String) (hR : R <+ g.boundaries) :
    LegalSymmetricWords.native g R = LegalSymmetricWords.native h R := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    have hRb : R <+ b.boundaries := by rw [← labels p]; exact hR
    exact ih.trans (Step.native e R hRb)

theorem vertex_native (p : RawWord g h) (R : List String) (hR : R <+ g.boundaries) :
    ∀ v ∈ vertices p, LegalSymmetricWords.native g R = LegalSymmetricWords.native v R := by
  induction p with
  | nil =>
    intro v hv
    have hv' : v = g := List.mem_singleton.mp hv
    subst v
    rfl
  | @cons b c p e ih =>
    intro v hv
    rcases (Quiver.Path.mem_vertices_cons p e).mp hv with hv | hv
    · exact ih v hv
    · subst v
      exact (native p R hR).trans (Step.native e R (by rw [← labels p]; exact hR))

/-- One source label subset represents ANY actual native source region, and
the same subset returns the same true minCut at EVERY intermediate graph. -/
theorem all_native_regions (p : RawWord g h) (hg : legalB g = true)
    (A : Finset (Vertex g)) (hA : A ⊆ boundary g) :
    ∃ R : List String, R <+ g.boundaries ∧ GraphAcceptance.region g R = A ∧
      ∀ v ∈ vertices p,
        minCut (SourceGraphDecoding.graph g) (boundary g) A (SourceGraphDecoding.capacity g) =
          LegalSymmetricWords.native v R := by
  obtain ⟨R,hR,he⟩ := GraphAcceptance.region_surjective g (legal_valid g hg).1 A hA
  refine ⟨R,hR,he,?_⟩
  intro v hv
  have hm := vertex_native p R hR v hv
  change minCut (SourceGraphDecoding.graph g) (boundary g) (GraphAcceptance.region g R)
    (SourceGraphDecoding.capacity g) = LegalSymmetricWords.native v R at hm
  rw [he] at hm
  exact hm

theorem complete_native_return (p : RawWord g h) (hg : legalB g = true)
    (A : Finset (Vertex g)) (hA : A ⊆ boundary g) :
    ∃ R : List String, R <+ g.boundaries ∧ GraphAcceptance.region g R = A ∧
      minCut (SourceGraphDecoding.graph g) (boundary g) A (SourceGraphDecoding.capacity g) =
        LegalSymmetricWords.native h R := by
  obtain ⟨R,hR,he⟩ := GraphAcceptance.region_surjective g (legal_valid g hg).1 A hA
  refine ⟨R,hR,he,?_⟩
  have hm := native p R hR
  change minCut (SourceGraphDecoding.graph g) (boundary g) (GraphAcceptance.region g R)
    (SourceGraphDecoding.capacity g) = LegalSymmetricWords.native h R at hm
  rw [he] at hm
  exact hm

theorem reverse_complete_native_return (p : RawWord g h) (hg : legalB g = true)
    (B : Finset (Vertex h)) (hB : B ⊆ boundary h) :
    ∃ R : List String, R <+ h.boundaries ∧ GraphAcceptance.region h R = B ∧
      minCut (SourceGraphDecoding.graph h) (boundary h) B (SourceGraphDecoding.capacity h) =
        LegalSymmetricWords.native g R :=
  complete_native_return (reverse p) (target_legal p hg) B hB

theorem vertex_unique (p : RawWord g h) (hg : legalB g = true)
    (v : Data) (hv : v ∈ vertices p) (A : Finset (Vertex v))
    (hA : A ⊆ boundary v) (h0 : A ≠ ∅) (hf : A ≠ boundary v) :
    ∃! s : Cut (boundary v) A,
      DeltaStar.IsMinimum (SourceGraphDecoding.graph v) (SourceGraphDecoding.capacity v) s :=
  legal_unique_vertices v (vertex_legal p hg v hv) A hA h0 hf

end RawWord

namespace Object
variable {labels : List String}

theorem valid (P : Object labels) : GraphAcceptance.Valid P.data := legal_valid P.data P.checked
theorem terminal_valid (P : Object labels) : TerminalValid P.data := P.valid.1
theorem labels_nodup (P : Object labels) : labels.Nodup := by
  have hn := ((SourceGraphDecoding.terminal_valid_iff P.data).mp P.terminal_valid).1
  simpa only [P.ordered_labels] using hn
theorem capacity_positive (P : Object labels) : ∀ e, 0 < SourceGraphDecoding.capacity P.data e :=
  SourceGraphDecoding.capacity_positive P.data P.valid.2.1

theorem unique_minimum (P : Object labels) (A : Finset (Vertex P.data))
    (hA : A ⊆ boundary P.data) (h0 : A ≠ ∅) (hf : A ≠ boundary P.data) :
    ∃! s : Cut (boundary P.data) A,
      DeltaStar.IsMinimum (SourceGraphDecoding.graph P.data) (SourceGraphDecoding.capacity P.data) s :=
  legal_unique_vertices P.data P.checked A hA h0 hf

end Object

abbrev Query (labels : List String) := {R : List String // R <+ labels}
def nativeReadout {labels : List String} (P : Object labels) : Query labels → ℝ :=
  fun R => native P.data R.val

theorem word_fingerprint {labels : List String} {P Q : Object labels} (w : Word P Q) :
    nativeReadout P = nativeReadout Q := by
  funext R
  exact RawWord.native w R.val (by rw [P.ordered_labels]; exact R.property)

def Reachable {labels : List String} (P Q : Object labels) : Prop := Nonempty (Word P Q)

theorem reachable_refl {labels : List String} (P : Object labels) : Reachable P P :=
  ⟨RawWord.identity P.data⟩
theorem reachable_symm {labels : List String} {P Q : Object labels} (h : Reachable P Q) : Reachable Q P := by
  obtain ⟨w⟩ := h
  exact ⟨RawWord.reverse w⟩
theorem reachable_trans {labels : List String} {P Q R : Object labels}
    (hPQ : Reachable P Q) (hQR : Reachable Q R) : Reachable P R := by
  obtain ⟨p⟩ := hPQ
  obtain ⟨q⟩ := hQR
  exact ⟨RawWord.compose p q⟩

instance reachabilitySetoid (labels : List String) : Setoid (Object labels) where
  r := Reachable
  iseqv := ⟨reachable_refl,fun h => reachable_symm h,fun h₁ h₂ => reachable_trans h₁ h₂⟩

theorem reachable_fingerprint {labels : List String} {P Q : Object labels} (h : Reachable P Q) :
    nativeReadout P = nativeReadout Q := by
  obtain ⟨w⟩ := h
  exact word_fingerprint w

end

/- P4162 source-only replacement for the tiny-instance block of Root003.
Paste inside SixBirdsQGGR.Moves.LegalSymmetricWords, after its universal part.
No imports, options, accepted-body edits, new recursion or native evaluation.
Original arbitrary metadata labels and actual (1,2) -> 1 action are retained.
All reflection equations below expose one definitional layer with change/rfl;
immutable imported definitions are not passed to simp/unfold. -/

def tinySeriesSource : Data :=
  ⟨"P4157_series","constructed_source_word",["L","R"],[("L","L"),("R","R")],
    [⟨"L","m",1⟩,⟨"R","m",2⟩]⟩
def tinySeriesTarget : Data :=
  ⟨"P4157_series_series_m","constructed_source_word",["L","R"],[("L","L"),("R","R")],
    [⟨"L","R",1⟩]⟩

namespace TinySeriesProof
open GraphAcceptance

theorem L_lt_R : ("L" : String) < "R" := String.lt_iff_toList_lt.mpr (by decide +kernel)
theorem L_lt_m : ("L" : String) < "m" := String.lt_iff_toList_lt.mpr (by decide +kernel)
theorem R_lt_m : ("R" : String) < "m" := String.lt_iff_toList_lt.mpr (by decide +kernel)

theorem source_terminal : TerminalValid tinySeriesSource := by
  apply (terminal_valid_iff _).mpr
  change (["L","R"] : List String).Nodup ∧ ["L","R"].Nodup ∧
    (["L","R"] : List String).toFinset = ["L","R"].toFinset ∧ ["L","R"].Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

theorem target_terminal : TerminalValid tinySeriesTarget := by
  apply (terminal_valid_iff _).mpr
  change (["L","R"] : List String).Nodup ∧ ["L","R"].Nodup ∧
    (["L","R"] : List String).toFinset = ["L","R"].toFinset ∧ ["L","R"].Nodup
  exact ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

theorem source_terminal_count : terminalCountGuardB tinySeriesSource = true :=
  (terminalCountGuardB_iff _).mpr ((terminal_count_guard_iff _).mpr source_terminal)

theorem target_terminal_count : terminalCountGuardB tinySeriesTarget = true :=
  (terminalCountGuardB_iff _).mpr ((terminal_count_guard_iff _).mpr target_terminal)

theorem source_positive : Positive tinySeriesSource := by
  intro r hr
  change r ∈ [⟨"L","m",1⟩,⟨"R","m",2⟩] at hr
  rcases List.mem_cons.mp hr with h | h
  · subst r; norm_num
  · have he := List.mem_singleton.mp h
    subst r; norm_num

theorem target_positive : Positive tinySeriesTarget := by
  intro r hr
  change r ∈ [⟨"L","R",1⟩] at hr
  have he := List.mem_singleton.mp hr
  subst r; norm_num

theorem source_valid : Valid tinySeriesSource := by
  refine ⟨source_terminal,source_positive,?_,?_,?_⟩
  · intro r hr
    change r ∈ [⟨"L","m",1⟩,⟨"R","m",2⟩] at hr
    rcases List.mem_cons.mp hr with h | h
    · subst r; exact L_lt_m
    · have he := List.mem_singleton.mp h
      subst r; exact R_lt_m
  · change ([("L","m"),("R","m")] : List (String × String)).Nodup
    all_goals decide +kernel
  · exact List.cons_ne_nil _ _

theorem target_valid : Valid tinySeriesTarget := by
  refine ⟨target_terminal,target_positive,?_,?_,?_⟩
  · intro r hr
    change r ∈ [⟨"L","R",1⟩] at hr
    have he := List.mem_singleton.mp hr
    subst r; exact L_lt_R
  · change ([("L","R")] : List (String × String)).Nodup
    all_goals decide +kernel
  · exact List.cons_ne_nil _ _

theorem source_structural : structuralB tinySeriesSource = true :=
  (structuralB_iff _).mpr source_valid
theorem target_structural : structuralB tinySeriesTarget = true :=
  (structuralB_iff _).mpr target_valid

theorem source_terminals : terminalNodes tinySeriesSource = ["L","R"] := rfl
theorem target_terminals : terminalNodes tinySeriesTarget = ["L","R"] := rfl

theorem source_nodes : nodes tinySeriesSource = ["L","R","m"] := by
  change (terminalNodes tinySeriesSource ++ ["L","m","R","m"]).dedup.mergeSort (· ≤ ·) = _
  rewrite [source_terminals]
  have hd : (["L","R"] ++ ["L","m","R","m"]).dedup = (["L","R","m"] : List String) := by decide +kernel
  rewrite [hd]
  apply List.mergeSort_eq_self
  simp [String.le_iff_toList_le] <;> decide +kernel

theorem target_nodes : nodes tinySeriesTarget = ["L","R"] := by
  change (terminalNodes tinySeriesTarget ++ ["L","R"]).dedup.mergeSort (· ≤ ·) = _
  rewrite [target_terminals]
  have hd : (["L","R"] ++ ["L","R"]).dedup = (["L","R"] : List String) := by decide +kernel
  rewrite [hd]
  apply List.mergeSort_eq_self
  simp [String.le_iff_toList_le] <;> decide +kernel

theorem source_free : freeNodes tinySeriesSource = ["m"] := by
  change (nodes tinySeriesSource).filter (fun x => !((terminalNodes tinySeriesSource).contains x)) = _
  rewrite [source_nodes,source_terminals]
  all_goals decide +kernel

theorem target_free : freeNodes tinySeriesTarget = [] := by
  change (nodes tinySeriesTarget).filter (fun x => !((terminalNodes tinySeriesTarget).contains x)) = _
  rewrite [target_nodes,target_terminals]
  all_goals decide +kernel

theorem source_subsets : freeSubsets tinySeriesSource = [[],["m"]] := by
  change (freeNodes tinySeriesSource).sublists = _
  rewrite [source_free]
  all_goals rfl
theorem target_subsets : freeSubsets tinySeriesTarget = [[]] := by
  change (freeNodes tinySeriesTarget).sublists = _
  rewrite [target_free]
  all_goals rfl

theorem source_regions : regions tinySeriesSource = [["L"],["R"]] := by
  change (["L","R"] : List String).sublists.filter
    (fun R => R != [] && R != ["L","R"]) = _
  all_goals decide +kernel
theorem target_regions : regions tinySeriesTarget = [["L"],["R"]] := by
  change (["L","R"] : List String).sublists.filter
    (fun R => R != [] && R != ["L","R"]) = _
  all_goals decide +kernel

theorem source_fixed_L : fixedNodes tinySeriesSource ["L"] = ["L"] := by decide +kernel
theorem source_fixed_R : fixedNodes tinySeriesSource ["R"] = ["R"] := by decide +kernel
theorem target_fixed_L : fixedNodes tinySeriesTarget ["L"] = ["L"] := by decide +kernel
theorem target_fixed_R : fixedNodes tinySeriesTarget ["R"] = ["R"] := by decide +kernel

theorem bits_eq (g : Data) (R U : List String) (x : String) :
    bits g R U x = ((fixedNodes g R).contains x || U.contains x) := rfl

theorem source_cost_L0 : qcost tinySeriesSource ["L"] [] = 1 := by
  change ((if bits tinySeriesSource ["L"] [] "L" ≠ bits tinySeriesSource ["L"] [] "m" then (1:ℚ) else 0) +
    ((if bits tinySeriesSource ["L"] [] "R" ≠ bits tinySeriesSource ["L"] [] "m" then 2 else 0) + 0)) = 1
  simp only [bits_eq,source_fixed_L]
  all_goals decide +kernel
theorem source_cost_Lm : qcost tinySeriesSource ["L"] ["m"] = 2 := by
  change ((if bits tinySeriesSource ["L"] ["m"] "L" ≠ bits tinySeriesSource ["L"] ["m"] "m" then (1:ℚ) else 0) +
    ((if bits tinySeriesSource ["L"] ["m"] "R" ≠ bits tinySeriesSource ["L"] ["m"] "m" then 2 else 0) + 0)) = 2
  simp only [bits_eq,source_fixed_L]
  all_goals decide +kernel
theorem source_cost_R0 : qcost tinySeriesSource ["R"] [] = 2 := by
  change ((if bits tinySeriesSource ["R"] [] "L" ≠ bits tinySeriesSource ["R"] [] "m" then (1:ℚ) else 0) +
    ((if bits tinySeriesSource ["R"] [] "R" ≠ bits tinySeriesSource ["R"] [] "m" then 2 else 0) + 0)) = 2
  simp only [bits_eq,source_fixed_R]
  all_goals decide +kernel
theorem source_cost_Rm : qcost tinySeriesSource ["R"] ["m"] = 1 := by
  change ((if bits tinySeriesSource ["R"] ["m"] "L" ≠ bits tinySeriesSource ["R"] ["m"] "m" then (1:ℚ) else 0) +
    ((if bits tinySeriesSource ["R"] ["m"] "R" ≠ bits tinySeriesSource ["R"] ["m"] "m" then 2 else 0) + 0)) = 1
  simp only [bits_eq,source_fixed_R]
  all_goals decide +kernel
theorem target_cost_L0 : qcost tinySeriesTarget ["L"] [] = 1 := by
  change ((if bits tinySeriesTarget ["L"] [] "L" ≠ bits tinySeriesTarget ["L"] [] "R" then (1:ℚ) else 0) + 0) = 1
  simp only [bits_eq,target_fixed_L]
  all_goals decide +kernel
theorem target_cost_R0 : qcost tinySeriesTarget ["R"] [] = 1 := by
  change ((if bits tinySeriesTarget ["R"] [] "L" ≠ bits tinySeriesTarget ["R"] [] "R" then (1:ℚ) else 0) + 0) = 1
  simp only [bits_eq,target_fixed_R]
  all_goals decide +kernel

theorem source_costs_L : costs tinySeriesSource ["L"] = [1,2] := by
  change (freeSubsets tinySeriesSource).map (qcost tinySeriesSource ["L"]) = _
  rewrite [source_subsets]
  simp only [List.map_cons,List.map_nil,source_cost_L0,source_cost_Lm]
theorem source_costs_R : costs tinySeriesSource ["R"] = [2,1] := by
  change (freeSubsets tinySeriesSource).map (qcost tinySeriesSource ["R"]) = _
  rewrite [source_subsets]
  simp only [List.map_cons,List.map_nil,source_cost_R0,source_cost_Rm]
theorem target_costs_L : costs tinySeriesTarget ["L"] = [1] := by
  change (freeSubsets tinySeriesTarget).map (qcost tinySeriesTarget ["L"]) = _
  rewrite [target_subsets]
  simp only [List.map_cons,List.map_nil,target_cost_L0]
theorem target_costs_R : costs tinySeriesTarget ["R"] = [1] := by
  change (freeSubsets tinySeriesTarget).map (qcost tinySeriesTarget ["R"]) = _
  rewrite [target_subsets]
  simp only [List.map_cons,List.map_nil,target_cost_R0]

theorem source_min_L : qminimum tinySeriesSource ["L"] = 1 := by
  change (costs tinySeriesSource ["L"]).min _ = 1
  simp only [source_costs_L]
  all_goals decide +kernel
theorem source_min_R : qminimum tinySeriesSource ["R"] = 1 := by
  change (costs tinySeriesSource ["R"]).min _ = 1
  simp only [source_costs_R]
  all_goals decide +kernel
theorem target_min_L : qminimum tinySeriesTarget ["L"] = 1 := by
  change (costs tinySeriesTarget ["L"]).min _ = 1
  simp only [target_costs_L]
  all_goals decide +kernel
theorem target_min_R : qminimum tinySeriesTarget ["R"] = 1 := by
  change (costs tinySeriesTarget ["R"]).min _ = 1
  simp only [target_costs_R]
  all_goals decide +kernel

theorem source_active_L : active tinySeriesSource ["L"] = [[]] := by
  change (freeSubsets tinySeriesSource).filter
    (fun U => qcost tinySeriesSource ["L"] U == qminimum tinySeriesSource ["L"]) = _
  rewrite [source_subsets,source_min_L]
  simp only [List.filter_cons,List.filter_nil,source_cost_L0,source_cost_Lm]
  all_goals decide +kernel
theorem source_active_R : active tinySeriesSource ["R"] = [["m"]] := by
  change (freeSubsets tinySeriesSource).filter
    (fun U => qcost tinySeriesSource ["R"] U == qminimum tinySeriesSource ["R"]) = _
  rewrite [source_subsets,source_min_R]
  simp only [List.filter_cons,List.filter_nil,source_cost_R0,source_cost_Rm]
  all_goals decide +kernel
theorem target_active_L : active tinySeriesTarget ["L"] = [[]] := by
  change (freeSubsets tinySeriesTarget).filter
    (fun U => qcost tinySeriesTarget ["L"] U == qminimum tinySeriesTarget ["L"]) = _
  rewrite [target_subsets,target_min_L]
  simp only [List.filter_cons,List.filter_nil,target_cost_L0]
  all_goals decide +kernel
theorem target_active_R : active tinySeriesTarget ["R"] = [[]] := by
  change (freeSubsets tinySeriesTarget).filter
    (fun U => qcost tinySeriesTarget ["R"] U == qminimum tinySeriesTarget ["R"]) = _
  rewrite [target_subsets,target_min_R]
  simp only [List.filter_cons,List.filter_nil,target_cost_R0]
  all_goals decide +kernel

theorem source_region_L : analyzeRegion tinySeriesSource ["L"] = ⟨["L"],1,[[]]⟩ := by
  change (⟨["L"],qminimum tinySeriesSource ["L"],active tinySeriesSource ["L"]⟩ : RegionResult) = _
  rewrite [source_min_L,source_active_L]
  all_goals rfl
theorem source_region_R : analyzeRegion tinySeriesSource ["R"] = ⟨["R"],1,[["m"]]⟩ := by
  change (⟨["R"],qminimum tinySeriesSource ["R"],active tinySeriesSource ["R"]⟩ : RegionResult) = _
  rewrite [source_min_R,source_active_R]
  all_goals rfl
theorem target_region_L : analyzeRegion tinySeriesTarget ["L"] = ⟨["L"],1,[[]]⟩ := by
  change (⟨["L"],qminimum tinySeriesTarget ["L"],active tinySeriesTarget ["L"]⟩ : RegionResult) = _
  rewrite [target_min_L,target_active_L]
  all_goals rfl
theorem target_region_R : analyzeRegion tinySeriesTarget ["R"] = ⟨["R"],1,[[]]⟩ := by
  change (⟨["R"],qminimum tinySeriesTarget ["R"],active tinySeriesTarget ["R"]⟩ : RegionResult) = _
  rewrite [target_min_R,target_active_R]
  all_goals rfl

def sourceAnalysis : List RegionResult := [⟨["L"],1,[[]]⟩,⟨["R"],1,[["m"]]⟩]
def targetAnalysis : List RegionResult := [⟨["L"],1,[[]]⟩,⟨["R"],1,[[]]⟩]

theorem source_analysis : analyze tinySeriesSource = sourceAnalysis := by
  change (regions tinySeriesSource).map (analyzeRegion tinySeriesSource) = _
  rewrite [source_regions]
  simp only [List.map_cons,List.map_nil,source_region_L,source_region_R]
  all_goals rfl
theorem target_analysis : analyze tinySeriesTarget = targetAnalysis := by
  change (regions tinySeriesTarget).map (analyzeRegion tinySeriesTarget) = _
  rewrite [target_regions]
  simp only [List.map_cons,List.map_nil,target_region_L,target_region_R]
  all_goals rfl
theorem source_unique : uniqueB sourceAnalysis = true := by decide +kernel
theorem target_unique : uniqueB targetAnalysis = true := by decide +kernel

theorem same_fingerprint : sameFingerprintUnique sourceAnalysis tinySeriesTarget = some targetAnalysis := by
  apply (sameFingerprintUnique_iff _ _ _).mpr
  exact ⟨target_analysis.symm,target_unique,rfl,rfl⟩

theorem cached_guard : cachedGuardB tinySeriesSource (analyze tinySeriesSource) tinySeriesTarget = true := by
  change ((analyze tinySeriesSource == analyze tinySeriesSource) &&
    uniqueB (analyze tinySeriesSource) &&
    (sameFingerprintUnique (analyze tinySeriesSource) tinySeriesTarget).isSome) = true
  rewrite [source_analysis,source_unique,same_fingerprint]
  have hself : (sourceAnalysis == sourceAnalysis) = true := (beq_iff_eq).mpr rfl
  rewrite [hself]
  all_goals rfl

theorem center_present : (nodes tinySeriesSource).contains "m" = true := by
  rewrite [source_nodes]
  all_goals decide +kernel
theorem center_nonterminal : nonterminalB tinySeriesSource "m" = true := by
  change !((terminalNodes tinySeriesSource).contains "m") = true
  rewrite [source_terminals]
  all_goals decide +kernel
theorem center_incident : incident tinySeriesSource "m" = [⟨"L","m",1⟩,⟨"R","m",2⟩] := by
  all_goals decide +kernel
theorem center_outside : outside tinySeriesSource "m" = [] := by decide +kernel
theorem other_left : other "m" ⟨"L","m",1⟩ = "L" := by decide +kernel
theorem other_right : other "m" ⟨"R","m",2⟩ = "R" := by decide +kernel

theorem singleton_key : rowKey ⟨"L","R",1⟩ = ("L","R") := by
  change (min "L" "R",max "L" "R") = ("L","R")
  simp only [min_eq_left L_lt_R.le,max_eq_right L_lt_R.le]
theorem singleton_sum : sumFor [⟨"L","R",1⟩] ("L","R") = 1 := by
  change ((if rowKey ⟨"L","R",1⟩ = ("L","R") then (1:ℚ) else 0) + 0) = 1
  rewrite [singleton_key]
  all_goals decide +kernel
theorem normalized_singleton : normalizeRows [⟨"L","R",1⟩] = [⟨"L","R",1⟩] := by
  change ([rowKey ⟨"L","R",1⟩].dedup.mergeSort pairLe).filterMap
    (fun p => let q := sumFor [⟨"L","R",1⟩] p
      if 0 < q then some (⟨p.1,p.2,q⟩ : Row) else none) = _
  rewrite [singleton_key]
  have hd : ([("L","R")] : List (String × String)).dedup = [("L","R")] := by decide +kernel
  rewrite [hd,List.mergeSort_singleton]
  change [("L","R")].filterMap
    (fun p => let q := sumFor [⟨"L","R",1⟩] p
      if 0 < q then some (⟨p.1,p.2,q⟩ : Row) else none) = _
  have heval : (fun p : String × String => let q := sumFor [⟨"L","R",1⟩] p
      if 0 < q then some (⟨p.1,p.2,q⟩ : Row) else none) ("L","R") = some ⟨"L","R",1⟩ := by
    change (if 0 < sumFor [⟨"L","R",1⟩] ("L","R") then
      some (⟨"L","R",sumFor [⟨"L","R",1⟩] ("L","R")⟩ : Row) else none) = _
    rewrite [singleton_sum]
    all_goals decide +kernel
  simpa only [List.filterMap_nil] using (List.filterMap_cons_some (l := []) heval)
theorem sorted_mapping : tinySeriesSource.boundary_nodes.mergeSort
    (fun p q => decide (p.1 ≤ q.1)) = tinySeriesSource.boundary_nodes := by
  apply List.mergeSort_of_pairwise
  change ([("L","L"),("R","R")] : List (String × String)).Pairwise (fun p q => decide (p.1 ≤ q.1) = true)
  simp [String.le_iff_toList_le] <;> decide +kernel
theorem no_self_edge : ([⟨"L","R",1⟩] : List Row).any (fun r => r.left == r.right) = false := by
  all_goals decide +kernel

theorem make_series_graph : makeGraph? tinySeriesSource "_series_m" [⟨"L","R",1⟩]
    tinySeriesSource.boundary_nodes = some tinySeriesTarget := by
  change (if ([⟨"L","R",1⟩] : List Row).any (fun r => r.left == r.right) then none else
    some ⟨tinySeriesSource.name ++ "_series_m",tinySeriesSource.family,tinySeriesSource.boundaries,
      (if tinySeriesSource.boundary_nodes.isEmpty then
        tinySeriesSource.boundaries.map (fun s => (s,s)) else tinySeriesSource.boundary_nodes).mergeSort
          (fun p q => decide (p.1 ≤ q.1)),normalizeRows [⟨"L","R",1⟩]⟩) = some tinySeriesTarget
  rewrite [no_self_edge]
  change some ⟨tinySeriesSource.name ++ "_series_m",tinySeriesSource.family,tinySeriesSource.boundaries,
    tinySeriesSource.boundary_nodes.mergeSort (fun p q => decide (p.1 ≤ q.1)),
    normalizeRows [⟨"L","R",1⟩]⟩ = some tinySeriesTarget
  rewrite [sorted_mapping,normalized_singleton]
  all_goals rfl

theorem executed : execute? tinySeriesSource (.series "m") = some tinySeriesTarget := by
  change (if !((nodes tinySeriesSource).contains "m") || !nonterminalB tinySeriesSource "m" then none else
    match incident tinySeriesSource "m" with
    | [r,s] => makeGraph? tinySeriesSource ("_series_" ++ "m")
        (outside tinySeriesSource "m" ++ [⟨other "m" r,other "m" s,min r.weight s.weight⟩])
          tinySeriesSource.boundary_nodes
    | _ => none) = some tinySeriesTarget
  rewrite [center_present,center_nonterminal]
  change (match incident tinySeriesSource "m" with
    | [r,s] => makeGraph? tinySeriesSource ("_series_" ++ "m")
        (outside tinySeriesSource "m" ++ [⟨other "m" r,other "m" s,min r.weight s.weight⟩])
          tinySeriesSource.boundary_nodes
    | _ => none) = some tinySeriesTarget
  rewrite [center_incident,center_outside]
  change makeGraph? tinySeriesSource "_series_m"
    [⟨other "m" ⟨"L","m",1⟩,other "m" ⟨"R","m",2⟩,min (1:ℚ) 2⟩]
    tinySeriesSource.boundary_nodes = some tinySeriesTarget
  rewrite [other_left,other_right]
  have hmin : min (1:ℚ) 2 = 1 := min_eq_left (by norm_num)
  rewrite [hmin]
  exact make_series_graph

theorem proposed : Move.series "m" ∈ potentialMoves tinySeriesSource := by
  apply series_choice
  rewrite [source_nodes]
  all_goals decide +kernel

end TinySeriesProof

theorem tinySeries_admitted :
    GraphAcceptance.admitB tinySeriesSource (GraphAcceptance.analyze tinySeriesSource)
      (.series "m") tinySeriesTarget = true := by
  apply (GraphAcceptance.admitB_iff _ _ _ _).mpr
  exact ⟨TinySeriesProof.source_valid,TinySeriesProof.target_valid,TinySeriesProof.proposed,
    TinySeriesProof.executed,TinySeriesProof.cached_guard⟩

def tinySeriesForward : Forward tinySeriesSource tinySeriesTarget :=
  Forward.ofAdmission (.series "m") tinySeries_admitted
def tinySeriesWord : Word tinySeriesForward.sourceObject tinySeriesForward.targetObject :=
  tinySeriesForward.oneStep
def tinySeriesRoundTrip : Word tinySeriesForward.sourceObject tinySeriesForward.sourceObject :=
  RawWord.compose tinySeriesWord tinySeriesForward.inverseOneStep
theorem tinySeries_edge_counts : tinySeriesSource.weighted_edges.length = 2 ∧
    tinySeriesTarget.weighted_edges.length = 1 := ⟨rfl,rfl⟩
theorem tinySeries_distinct : tinySeriesSource ≠ tinySeriesTarget := by
  intro he
  have hc := congrArg (fun g : Data => g.weighted_edges.length) he
  change 2 = 1 at hc
  omega
theorem tinySeriesWord_length : RawWord.length tinySeriesWord = 1 := rfl
theorem tinySeriesRoundTrip_length : RawWord.length tinySeriesRoundTrip = 2 := rfl
theorem tinySeries_native :
    nativeReadout tinySeriesForward.sourceObject = nativeReadout tinySeriesForward.targetObject :=
  word_fingerprint tinySeriesWord

end SixBirdsQGGR.Moves.LegalSymmetricWords
