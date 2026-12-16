import SixBirdsQGGR.Moves.FixedInverseTemplates
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
P4317 SOURCE ONLY; no compiler or axiom check has been run for this packet.

A globally fixed, capacity-free inverse-template bank for explicit vertex,
input-occurrence and output-occurrence bounds. The finite syntax records every
field of `FixedInverseTemplates.Template`, with exact ordered occurrence indices.
It neither assumes a coverage law nor stores proofs of any target property.

This is one bounded combinatorial component of original T7.COVERAGE. It does not
prove label canonicalization, actual inverse admission, or full path/cell/sign
coverage. In particular, depth is not used as a graph-size bound.
-/
noncomputable section
open scoped Classical
namespace SixBirdsQGGR.Moves.BoundedInverseTemplateBank
open FixedInverseTemplates

/-- The six-family alphabet is encoded on an actual six-element carrier. -/
def encodeFamily : Family → Fin 6
  | .series => 0
  | .module => 1
  | .zeroColumn => 2
  | .inseparable => 3
  | .delta => 4
  | .star => 5

def decodeFamily (f : Fin 6) : Family :=
  match f.val with
  | 0 => .series
  | 1 => .module
  | 2 => .zeroColumn
  | 3 => .inseparable
  | 4 => .delta
  | _ => .star

theorem decodeFamily_encodeFamily (f : Family) : decodeFamily (encodeFamily f) = f := by
  cases f <;> rfl

/-- All seven non-family fields, without deletion, permutation or quotienting.
The two occurrence alphabets are indexed separately. Optional colors include
both wildcard `none` and the two explicit Boolean colors. -/
abbrev Body (v i o : ℕ) :=
  Fin 6 ×
  (Fin i → Fin v) × (Fin i → Fin v) ×
  (Fin o → Fin v) × (Fin o → Fin v) ×
  (Role → Finset (Fin v)) ×
  (Fin v → Option Bool) × (Fin v → Option Bool)

/-- The bounds are fixed before choosing a patch, graph, weights or move.
Every factor is an actual finite carrier; the dependent fibres enforce endpoint
types even for zero vertices and zero occurrences. -/
abbrev Syntax (V I O : ℕ) :=
  Σ v : Fin (V + 1), Σ i : Fin (I + 1), Σ o : Fin (O + 1), Body v.val i.val o.val

instance bodyFintype (v i o : ℕ) : Fintype (Body v i o) := by
  unfold Body
  infer_instance

instance syntaxFintype (V I O : ℕ) : Fintype (Syntax V I O) := by
  unfold Syntax
  infer_instance

/-- Decode all fields literally; endpoint occurrence order and multiplicity
are retained because the input/output functions are copied on the same Fin. -/
def decode {V I O : ℕ} : Syntax V I O → Template
  | ⟨v, i, o, f, il, ir, ol, oright, r, tb, ta⟩ =>
    { family := decodeFamily f
      vertices := v.val
      inputs := i.val
      outputs := o.val
      inputLeft := il
      inputRight := ir
      outputLeft := ol
      outputRight := oright
      roles := r
      terminalBefore := tb
      terminalAfter := ta }

/-- Encode any template at its literal three counts, under precisely those
three bounds. The proof arguments only form bounded indices. -/
def encode {V I O : ℕ} (T : Template)
    (hv : T.vertices ≤ V) (hi : T.inputs ≤ I) (ho : T.outputs ≤ O) : Syntax V I O :=
  ⟨⟨T.vertices, Nat.lt_succ_of_le hv⟩,
   ⟨T.inputs, Nat.lt_succ_of_le hi⟩,
   ⟨T.outputs, Nat.lt_succ_of_le ho⟩,
   encodeFamily T.family, T.inputLeft, T.inputRight, T.outputLeft, T.outputRight,
   T.roles, T.terminalBefore, T.terminalAfter⟩

/-- Exact equality of the full original structure, including every function
and role set, rather than equivalence of a reduced comparison readout. -/
theorem decode_encode {V I O : ℕ} (T : Template)
    (hv : T.vertices ≤ V) (hi : T.inputs ≤ I) (ho : T.outputs ≤ O) :
    decode (encode T hv hi ho) = T := by
  cases T with
  | mk f v i o il ir ol oright r tb ta =>
    cases f <;> rfl

theorem encode_eq_iff {V I O : ℕ} (T U : Template)
    (hTv : T.vertices ≤ V) (hTi : T.inputs ≤ I) (hTo : T.outputs ≤ O)
    (hUv : U.vertices ≤ V) (hUi : U.inputs ≤ I) (hUo : U.outputs ≤ O) :
    encode T hTv hTi hTo = encode U hUv hUi hUo ↔ T = U := by
  constructor
  · intro h
    simpa only [decode_encode] using congrArg (decode (V := V) (I := I) (O := O)) h
  · intro h
    subst U
    rfl

theorem decode_bounds {V I O : ℕ} (s : Syntax V I O) :
    (decode s).vertices ≤ V ∧ (decode s).inputs ≤ I ∧ (decode s).outputs ≤ O := by
  rcases s with ⟨v, i, o, f, il, ir, ol, oright, r, tb, ta⟩
  exact ⟨Nat.le_of_lt_succ v.isLt, Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ o.isLt⟩

/-- A single finite bank chosen from V/I/O alone. It contains all decoded
syntax, including syntactically possible templates that have no legal match. -/
def bank (V I O : ℕ) : Finset Template :=
  Finset.univ.image (decode (V := V) (I := I) (O := O))

theorem mem_bank_iff (V I O : ℕ) (T : Template) :
    T ∈ bank V I O ↔ T.vertices ≤ V ∧ T.inputs ≤ I ∧ T.outputs ≤ O := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨s, _, hs⟩
    subst T
    exact decode_bounds s
  · rintro ⟨hv, hi, ho⟩
    exact Finset.mem_image.mpr ⟨encode T hv hi ho, Finset.mem_univ _, decode_encode T hv hi ho⟩

theorem bank_mono {V I O V' I' O' : ℕ}
    (hv : V ≤ V') (hi : I ≤ I') (ho : O ≤ O') : bank V I O ⊆ bank V' I' O' := by
  intro T hT
  rcases (mem_bank_iff V I O T).mp hT with ⟨hTv, hTi, hTo⟩
  exact (mem_bank_iff V' I' O' T).mpr ⟨hTv.trans hv, hTi.trans hi, hTo.trans ho⟩

/-- The vertex bound concerns the complete local support, including role-only
vertices. Terminal status is retained as colors on that support. -/
theorem abstractPatch_mem_bank (V I O : ℕ) (p : Patch)
    (hv : p.support.card ≤ V) (hi : p.before.length ≤ I) (ho : p.after.length ≤ O) :
    abstractPatch p ∈ bank V I O := by
  apply (mem_bank_iff V I O (abstractPatch p)).mpr
  refine ⟨?_, hi, ho⟩
  change Fintype.card p.Vertex ≤ V
  simpa only [Patch.Vertex, Fintype.card_coe] using hv

/-- Actual bounded patch inclusion in the fixed bank, using the already
constructed exact occurrence/role/color matching from P4261. -/
theorem boundedPatch_covered (V I O : ℕ) (p : Patch)
    (hv : p.support.card ≤ V) (hi : p.before.length ≤ I) (ho : p.after.length ≤ O) :
    ∃ T ∈ bank V I O, MatchesPatch T p := by
  exact ⟨abstractPatch p, abstractPatch_mem_bank V I O p hv hi ho, abstractPatch_matches p⟩

/-- Even when starting from an arbitrary matching template, its endpoint,
family, role and color conditions are unchanged on inclusion in this bank. -/
theorem boundedMatch_in_bank (V I O : ℕ) (T : Template) (p : Patch)
    (hv : T.vertices ≤ V) (hi : T.inputs ≤ I) (ho : T.outputs ≤ O)
    (hm : MatchesPatch T p) : ∃ U ∈ bank V I O, U = T ∧ MatchesPatch U p := by
  exact ⟨T, (mem_bank_iff V I O T).mpr ⟨hv, hi, ho⟩, rfl, hm⟩

/-- Renaming never increases the raw occurrence count; loops can disappear. -/
theorem renamed_length_le (rs : List Pair) (u v z : String) :
    (renamed rs u v z).length ≤ rs.length := by
  dsimp only [renamed]
  simpa only [List.length_map] using
    (List.length_filter_le (fun p : Pair => p.1 != p.2)
      (rs.map (fun p => (rename u v z p.1, rename u v z p.2))))

theorem splitPatch_occurrence_bounds (s : Shape) (f : Family) (u v z : String) :
    (splitPatch s f u v z).before.length ≤ s.edges.length ∧
    (splitPatch s f u v z).after.length ≤ s.edges.length := by
  constructor
  · exact List.length_filter_le (pairPatch u v) s.edges
  · exact (renamed_length_le (s.edges.filter (pairPatch u v)) u v z).trans
      (List.length_filter_le (pairPatch u v) s.edges)

/-- Every successfully extracted raw footprint has at most the source's raw
edge count as input, and at most max(source edges,3) as output. This is not a
bound on role-only support vertices, normalized executor size, or word depth. -/
theorem footprint_occurrence_bounds (s : Shape) (q : Choice) (p : Patch)
    (h : footprint s q = some p) :
    p.before.length ≤ s.edges.length ∧ p.after.length ≤ max s.edges.length 3 := by
  cases q with
  | series z i j =>
    cases hi : s.edges[i]? with
    | none => simp [footprint, hi] at h
    | some a =>
      cases hj : s.edges[j]? with
      | none => simp [footprint, hi, hj] at h
      | some b =>
        simp only [footprint, hi, hj, Option.bind_some] at h
        cases h
        constructor
        · exact List.length_filter_le (incident z) s.edges
        · exact (by decide : 1 ≤ 3).trans (le_max_right s.edges.length 3)
  | module M u v =>
    simp only [footprint] at h
    cases h
    constructor
    · exact List.length_filter_le (touches M) s.edges
    · exact (by decide : 1 ≤ 3).trans (le_max_right s.edges.length 3)
  | zeroColumn i z =>
    cases hi : s.edges[i]? with
    | none => simp [footprint, hi] at h
    | some a =>
      simp only [footprint, hi, Option.bind_some] at h
      cases h
      exact ⟨(splitPatch_occurrence_bounds s .zeroColumn a.1 a.2 z).1,
        (splitPatch_occurrence_bounds s .zeroColumn a.1 a.2 z).2.trans
          (le_max_left s.edges.length 3)⟩
  | inseparable u v z =>
    simp only [footprint] at h
    cases h
    exact ⟨(splitPatch_occurrence_bounds s .inseparable u v z).1,
      (splitPatch_occurrence_bounds s .inseparable u v z).2.trans
        (le_max_left s.edges.length 3)⟩
  | delta u v w z =>
    simp only [footprint] at h
    cases h
    exact ⟨List.length_filter_le (triangle u v w) s.edges, le_max_right s.edges.length 3⟩
  | star z u v w =>
    simp only [footprint] at h
    cases h
    exact ⟨List.length_filter_le (incident z) s.edges, le_max_right s.edges.length 3⟩

/-- The raw occurrence estimates can discharge both occurrence bounds in a
single fixed source-edge-budget bank; a separate support-cardinality premise
is still essential. All families and choices remain universally quantified. -/
theorem footprint_covered (V E : ℕ) (s : Shape) (q : Choice) (p : Patch)
    (hp : footprint s q = some p) (hv : p.support.card ≤ V) (he : s.edges.length ≤ E) :
    ∃ T ∈ bank V E (max E 3), MatchesPatch T p := by
  obtain ⟨hi, ho⟩ := footprint_occurrence_bounds s q p hp
  apply boundedPatch_covered V E (max E 3) p hv (hi.trans he)
  exact ho.trans (max_le_max he (le_refl 3))

end SixBirdsQGGR.Moves.BoundedInverseTemplateBank
