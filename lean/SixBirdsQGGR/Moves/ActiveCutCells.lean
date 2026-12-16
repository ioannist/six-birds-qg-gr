import SixBirdsQGGR.Cuts.Graph
import SixBirdsQGGR.Moves.Motzkin

/-! SOURCE ONLY. Exact active-cut rows on the SAME real capacity vector.
The literal accepted Motzkin provider is pinned in preparation; this consumer is uncompiled.
No graph-word, move-equation, isomorphism, size-cap or JSON interpreter is assumed. -/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.ActiveCutCells
open SixBirdsQGGR

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {n r : ℕ}

/-- Literal Bool crossing, stored as rational0/1. Every occurrence is retained. -/
def incidenceQ (G : CutGraph.Graph V (Fin n)) {T A : Finset V}
    (s : CutGraph.Cut T A) (e : Fin n) : ℚ :=
  if s.val (G.source e) ≠ s.val (G.target e) then 1 else 0

theorem incidenceQ_binary (G : CutGraph.Graph V (Fin n)) {T A : Finset V}
    (s : CutGraph.Cut T A) (e : Fin n) :
    incidenceQ G s e = 0 ∨ incidenceQ G s e = 1 := by
  by_cases h : s.val (G.source e) ≠ s.val (G.target e) <;> simp [incidenceQ, h]

theorem incidenceQ_cast (G : CutGraph.Graph V (Fin n)) {T A : Finset V}
    (s : CutGraph.Cut T A) (e : Fin n) :
    (incidenceQ G s e : ℝ) = CutGraph.incidence G T A s e := by
  by_cases h : s.val (G.source e) ≠ s.val (G.target e) <;>
    simp [incidenceQ, CutGraph.incidence, h]

/-- Explicit complete finite carrier: remove only the selected ASSIGNMENT. -/
def competitors {T A : Finset V} (s : CutGraph.Cut T A) :
    Finset (CutGraph.Cut T A) := Finset.univ.erase s

def Competitor {T A : Finset V} (s : CutGraph.Cut T A) : Type u :=
  {t : CutGraph.Cut T A // t ≠ s}

instance competitorFintype {T A : Finset V} (s : CutGraph.Cut T A) :
    Fintype (Competitor s) := by
  unfold Competitor
  infer_instance

theorem mem_competitors {T A : Finset V} (s t : CutGraph.Cut T A) :
    t ∈ competitors s ↔ t ≠ s := by simp [competitors]

def competitorEquiv {T A : Finset V} (s : CutGraph.Cut T A) :
    Competitor s ≃ {t : CutGraph.Cut T A // t ∈ competitors s} where
  toFun t := ⟨t.val, (mem_competitors s t.val).mpr t.property⟩
  invFun t := ⟨t.val, (mem_competitors s t.val).mp t.property⟩
  left_inv t := Subtype.ext rfl
  right_inv t := Subtype.ext rfl

theorem card_competitors {T A : Finset V} (s : CutGraph.Cut T A) :
    (competitors s).card = Fintype.card (CutGraph.Cut T A) - 1 := by
  simpa only [competitors, Finset.card_univ] using
    (Finset.card_erase_of_mem (Finset.mem_univ s))

theorem card_Competitor {T A : Finset V} (s : CutGraph.Cut T A) :
    Fintype.card (Competitor s) = Fintype.card (CutGraph.Cut T A) - 1 := by
  calc
    Fintype.card (Competitor s) = (competitors s).card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr (competitorEquiv s)
    _ = _ := card_competitors s

/-- Either one positivity row, or one region and one actual competitor cut. -/
def RowIndex (n : ℕ) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) : Type u :=
  Fin n ⊕ (Σ i : Fin r, Competitor (chosen i))

instance rowIndexFintype (n : ℕ) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) : Fintype (RowIndex n T A chosen) := by
  unfold RowIndex
  infer_instance

def rowCount (n : ℕ) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) : ℕ :=
  Fintype.card (RowIndex n T A chosen)

theorem rowCount_eq (n : ℕ) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) :
    rowCount n T A chosen = n + ∑ i, (Fintype.card (CutGraph.Cut T (A i)) - 1) := by
  change Fintype.card (Fin n ⊕ (Σ i : Fin r, Competitor (chosen i))) = _
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => card_Competitor (chosen i))

/-- A finite equivalence, not a recognition record or a table correspondence premise. -/
def rowEquiv (n : ℕ) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) :
    Fin (rowCount n T A chosen) ≃ RowIndex n T A chosen :=
  (Fintype.equivFin (RowIndex n T A chosen)).symm

theorem enumeration_complete (n : ℕ) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) (q : RowIndex n T A chosen) :
    ∃ j : Fin (rowCount n T A chosen), rowEquiv n T A chosen j = q :=
  (rowEquiv n T A chosen).surjective q

theorem enumeration_injective (n : ℕ) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) :
    Function.Injective (rowEquiv n T A chosen) := (rowEquiv n T A chosen).injective

def coefficients (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i)) :
    RowIndex n T A chosen → Fin n → ℚ
  | Sum.inl e, l => if l = e then -1 else 0
  | Sum.inr ⟨i, t⟩, l => incidenceQ G (chosen i) l - incidenceQ G t.val l

/-- No weak/equality rows; all bounds are zero, all constraints are strict. -/
def cell (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i)) :
    Motzkin.Cell n 0 (rowCount n T A chosen) 0 where
  weakCoeffs := fun i => Fin.elim0 i
  weakBounds := fun i => Fin.elim0 i
  strictCoeffs := fun j => coefficients G T A chosen (rowEquiv n T A chosen j)
  strictBounds := fun _ => 0
  eqCoeffs := fun i => Fin.elim0 i
  eqBounds := fun i => Fin.elim0 i

theorem positivity_row_present (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i)) (e : Fin n) :
    ∃ j : Fin (rowCount n T A chosen),
      (cell G T A chosen).strictCoeffs j = fun l => if l = e then -1 else 0 := by
  refine ⟨(rowEquiv n T A chosen).symm (Sum.inl e), ?_⟩
  simp only [cell, Equiv.apply_symm_apply, coefficients]
  funext l
  rfl

theorem competitor_row_present (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (i : Fin r) (t : CutGraph.Cut T (A i)) (ht : t ≠ chosen i) :
    ∃ j : Fin (rowCount n T A chosen),
      (cell G T A chosen).strictCoeffs j =
        fun e => incidenceQ G (chosen i) e - incidenceQ G t e := by
  refine ⟨(rowEquiv n T A chosen).symm (Sum.inr ⟨i, ⟨t, ht⟩⟩), ?_⟩
  simp only [cell, Equiv.apply_symm_apply, coefficients]
  funext l
  rfl

theorem coefficients_ternary (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (q : RowIndex n T A chosen) (e : Fin n) :
    coefficients G T A chosen q e = -1 ∨ coefficients G T A chosen q e = 0 ∨
      coefficients G T A chosen q e = 1 := by
  rcases q with j | ⟨i, t⟩
  · by_cases h : e = j <;> simp [coefficients, h]
  · rcases incidenceQ_binary G (chosen i) e with hs | hs <;>
      rcases incidenceQ_binary G t.val e with ht | ht <;>
      norm_num [coefficients, hs, ht]

theorem positivity_row_value (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (e : Fin n) (c : Fin n → ℝ) :
    Motzkin.rowValue (coefficients G T A chosen (Sum.inl e)) c = -c e := by
  unfold Motzkin.rowValue
  rw [Finset.sum_eq_single e]
  · simp [coefficients]
  · intro b _ hbe
    simp [coefficients, hbe]
  · simp

theorem competitor_row_value (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (i : Fin r) (t : Competitor (chosen i)) (c : Fin n → ℝ) :
    Motzkin.rowValue (coefficients G T A chosen (Sum.inr ⟨i, t⟩)) c =
      FiniteCuts.cost (CutGraph.incidence G T (A i) (chosen i)) c -
        FiniteCuts.cost (CutGraph.incidence G T (A i) t.val) c := by
  simp only [Motzkin.rowValue, coefficients, Rat.cast_sub, incidenceQ_cast,
    sub_mul, Finset.sum_sub_distrib, FiniteCuts.cost_apply]

/-- The semantic target is written independently of the encoded rows. -/
def PositiveStrictRealization (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (c : Fin n → ℝ) : Prop :=
  (∀ e, 0 < c e) ∧ ∀ i, ∀ t : CutGraph.Cut T (A i), t ≠ chosen i →
    FiniteCuts.cost (CutGraph.incidence G T (A i) (chosen i)) c <
      FiniteCuts.cost (CutGraph.incidence G T (A i) t) c

theorem realSolution_iff_all_rows (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i)) (c : Fin n → ℝ) :
    Motzkin.RealSolution (cell G T A chosen) c ↔
      ∀ q : RowIndex n T A chosen, Motzkin.rowValue (coefficients G T A chosen q) c < 0 := by
  constructor
  · rintro ⟨_, hs, _⟩ q
    have h := hs ((rowEquiv n T A chosen).symm q)
    change Motzkin.rowValue
      (coefficients G T A chosen (rowEquiv n T A chosen ((rowEquiv n T A chosen).symm q))) c <
      ((0 : ℚ) : ℝ) at h
    simpa only [Equiv.apply_symm_apply, Rat.cast_zero] using h
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro j
      change Motzkin.rowValue (coefficients G T A chosen (rowEquiv n T A chosen j)) c < ((0 : ℚ) : ℝ)
      simpa only [Rat.cast_zero] using h (rowEquiv n T A chosen j)
    · intro i
      exact Fin.elim0 i

theorem all_rows_iff_positive_strict (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i)) (c : Fin n → ℝ) :
    (∀ q : RowIndex n T A chosen, Motzkin.rowValue (coefficients G T A chosen q) c < 0) ↔
      PositiveStrictRealization G T A chosen c := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro e
      have he := h (Sum.inl e)
      rw [positivity_row_value] at he
      linarith
    · intro i t ht
      have hrow := h (Sum.inr ⟨i, ⟨t, ht⟩⟩)
      rw [competitor_row_value] at hrow
      linarith
  · rintro ⟨hp, hs⟩ q
    rcases q with e | ⟨i, t⟩
    · rw [positivity_row_value]
      exact neg_lt_zero.mpr (hp e)
    · rw [competitor_row_value]
      exact sub_neg.mpr (hs i t.val t.property)

/-- Exact same-vector graph-to-affine applicability leaf. No real point is assumed. -/
theorem realSolution_iff_original (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i)) (c : Fin n → ℝ) :
    Motzkin.RealSolution (cell G T A chosen) c ↔ PositiveStrictRealization G T A chosen c :=
  (realSolution_iff_all_rows G T A chosen c).trans (all_rows_iff_positive_strict G T A chosen c)

theorem selected_in_actual_chamber (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i)) (c : Fin n → ℝ)
    (h : Motzkin.RealSolution (cell G T A chosen) c) (i : Fin r) :
    c ∈ FiniteCuts.chamber (CutGraph.incidence G T (A i)) (chosen i) := by
  exact ((realSolution_iff_original G T A chosen c).mp h).2 i

theorem original_minCut_return (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i)) (c : Fin n → ℝ)
    (h : Motzkin.RealSolution (cell G T A chosen) c) (i : Fin r) :
    CutGraph.minCut G T (A i) c = FiniteCuts.cost (CutGraph.incidence G T (A i) (chosen i)) c := by
  exact FiniteCuts.value_eq_on_chamber (CutGraph.incidence G T (A i)) (chosen i) c
    (selected_in_actual_chamber G T A chosen c h i)

/-- Region legality is explicit; the stronger encoding identity did not need it. -/
theorem legal_region_return (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (hA : ∀ i, A i ⊆ T)
    (chosen : ∀ i, CutGraph.Cut T (A i)) (c : Fin n → ℝ)
    (h : Motzkin.RealSolution (cell G T A chosen) c) :
    (∀ i, A i ⊆ T) ∧ PositiveStrictRealization G T A chosen c ∧
      ∀ i, CutGraph.minCut G T (A i) c = FiniteCuts.cost (CutGraph.incidence G T (A i) (chosen i)) c :=
  ⟨hA, (realSolution_iff_original G T A chosen c).mp h,
    original_minCut_return G T A chosen c h⟩

theorem checked_excludes_original (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (M : Motzkin.Multipliers 0 (rowCount n T A chosen) 0)
    (hcheck : Motzkin.certificateCheck (cell G T A chosen) M = true) :
    ¬ ∃ c : Fin n → ℝ, PositiveStrictRealization G T A chosen c := by
  rintro ⟨c, hc⟩
  exact (Motzkin.checked_excludes_real_solution (cell G T A chosen) M hcheck)
    ⟨c, (realSolution_iff_original G T A chosen c).mpr hc⟩

/-- A nonterminal may have loops, but no incident NONLOOP edge. -/
def NoNonloopIncident (G : CutGraph.Graph V (Fin n)) (v : V) : Prop :=
  ∀ e, G.source e = v ∨ G.target e = v → G.source e = G.target e

def flipAt {T A : Finset V} (s : CutGraph.Cut T A) (v : V) (hv : v ∉ T) :
    CutGraph.Cut T A :=
  ⟨fun u => if u = v then !(s.val v) else s.val u, by
    intro u hu
    have hne : u ≠ v := fun he => hv (he ▸ hu)
    simpa only [if_neg hne] using s.property u hu⟩

theorem flipAt_ne {T A : Finset V} (s : CutGraph.Cut T A) (v : V) (hv : v ∉ T) :
    flipAt s v hv ≠ s := by
  intro h
  have he := congrArg (fun t : CutGraph.Cut T A => t.val v) h
  have hnot : Bool.not (s.val v) = s.val v := by
    simpa only [flipAt, if_pos rfl] using he
  exact (Bool.not_eq_self (s.val v)).mp hnot

theorem incidenceQ_flipAt (G : CutGraph.Graph V (Fin n)) {T A : Finset V}
    (s : CutGraph.Cut T A) (v : V) (hv : v ∉ T) (hisol : NoNonloopIncident G v) (e : Fin n) :
    incidenceQ G (flipAt s v hv) e = incidenceQ G s e := by
  by_cases hloop : G.source e = G.target e
  · simp [incidenceQ, hloop]
  · have hs : G.source e ≠ v := fun h => hloop (hisol e (Or.inl h))
    have ht : G.target e ≠ v := fun h => hloop (hisol e (Or.inr h))
    simp [incidenceQ, flipAt, hs, ht]

def obstructionIndex (n : ℕ) (T : Finset V) (A : Fin r → Finset V)
    (chosen : ∀ i, CutGraph.Cut T (A i)) (i : Fin r) (v : V) (hv : v ∉ T) :
    Fin (rowCount n T A chosen) :=
  (rowEquiv n T A chosen).symm (Sum.inr ⟨i, ⟨flipAt (chosen i) v hv, flipAt_ne (chosen i) v hv⟩⟩)

theorem obstruction_row_zero (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (i : Fin r) (v : V) (hv : v ∉ T) (hisol : NoNonloopIncident G v) :
    (cell G T A chosen).strictCoeffs (obstructionIndex n T A chosen i v hv) = 0 := by
  funext e
  simp only [cell, obstructionIndex, Equiv.apply_symm_apply, coefficients]
  rw [incidenceQ_flipAt G (chosen i) v hv hisol e]
  exact sub_self _

theorem free_no_nonloop_no_solution (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (i : Fin r) (v : V) (hv : v ∉ T) (hisol : NoNonloopIncident G v) :
    ¬ ∃ c : Fin n → ℝ, Motzkin.RealSolution (cell G T A chosen) c := by
  rintro ⟨c, _, hs, _⟩
  have bad := hs (obstructionIndex n T A chosen i v hv)
  rw [obstruction_row_zero G T A chosen i v hv hisol] at bad
  have impossible : (0 : ℝ) < 0 := by
    simpa [Motzkin.rowValue, cell] using bad
  exact (lt_irrefl (0 : ℝ)) impossible

theorem all_terminal_cuts_equal (A : Finset V)
    (s t : CutGraph.Cut (Finset.univ : Finset V) A) : s = t := by
  apply Subtype.ext
  funext v
  exact (s.property v (Finset.mem_univ v)).trans (t.property v (Finset.mem_univ v)).symm

theorem all_terminal_realSolution_iff (G : CutGraph.Graph V (Fin n))
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut (Finset.univ : Finset V) (A i))
    (c : Fin n → ℝ) :
    Motzkin.RealSolution (cell G Finset.univ A chosen) c ↔ ∀ e, 0 < c e := by
  rw [realSolution_iff_original]
  constructor
  · exact fun h => h.1
  · intro hp
    refine ⟨hp, ?_⟩
    intro i t ht
    exact False.elim (ht (all_terminal_cuts_equal (A i) t (chosen i)))

theorem no_edge_all_terminal_feasible (G : CutGraph.Graph V (Fin 0))
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut (Finset.univ : Finset V) (A i)) :
    Motzkin.RealSolution (cell G Finset.univ A chosen) (fun e => Fin.elim0 e) := by
  apply (all_terminal_realSolution_iff G A chosen _).mpr
  intro e
  exact Fin.elim0 e

/-- One terminal vertex, one actual loop, positive capacity, no free bit. -/
def loopGraph : CutGraph.Graph (Fin 1) (Fin 1) where
  source := fun _ => 0
  target := fun _ => 0

def loopRegions : Fin 1 → Finset (Fin 1) := fun _ => ∅

def loopChosen (i : Fin 1) : CutGraph.Cut (Finset.univ : Finset (Fin 1)) (loopRegions i) :=
  ⟨fun _ => false, by intro v _; simp [loopRegions]⟩

theorem loop_cell_feasible :
    Motzkin.RealSolution (cell loopGraph Finset.univ loopRegions loopChosen) (fun _ => 1) := by
  apply (all_terminal_realSolution_iff loopGraph loopRegions loopChosen _).mpr
  intro e
  norm_num

theorem loop_minCut_zero :
    CutGraph.minCut loopGraph Finset.univ (loopRegions 0) (fun _ => 1) = 0 := by
  have h := original_minCut_return loopGraph Finset.univ loopRegions loopChosen (fun _ => 1)
    loop_cell_feasible (0 : Fin 1)
  simpa [loopGraph, loopRegions, loopChosen, CutGraph.incidence, FiniteCuts.cost_apply] using h

/-- Loop columns vanish in comparison rows, while their positive capacities
still have their own -c_e<0 rows. -/
theorem comparison_coefficient_loop (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (i : Fin r) (t : Competitor (chosen i)) (e : Fin n)
    (hloop : G.source e = G.target e) :
    coefficients G T A chosen (Sum.inr ⟨i, t⟩) e = 0 := by
  simp [coefficients, incidenceQ, hloop]

theorem strict_bounds_zero (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (j : Fin (rowCount n T A chosen)) : (cell G T A chosen).strictBounds j = 0 := rfl

theorem cell_coefficients_ternary (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i))
    (j : Fin (rowCount n T A chosen)) (e : Fin n) :
    (cell G T A chosen).strictCoeffs j e = -1 ∨
      (cell G T A chosen).strictCoeffs j e = 0 ∨
      (cell G T A chosen).strictCoeffs j e = 1 :=
  coefficients_ternary G T A chosen (rowEquiv n T A chosen j) e

/-- With an empty region family there is no hidden selected-minimizer demand. -/
theorem no_regions_realSolution_iff (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin 0 → Finset V) (chosen : ∀ i, CutGraph.Cut T (A i)) (c : Fin n → ℝ) :
    Motzkin.RealSolution (cell G T A chosen) c ↔ ∀ e, 0 < c e := by
  rw [realSolution_iff_original]
  constructor
  · exact fun h => h.1
  · intro hp
    refine ⟨hp, ?_⟩
    intro i
    exact Fin.elim0 i

end SixBirdsQGGR.Moves.ActiveCutCells
