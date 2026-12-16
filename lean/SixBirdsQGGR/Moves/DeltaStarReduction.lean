import SixBirdsQGGR.Cuts.Graph

/-! P363 SOURCE ONLY. Generic tropical triangle--star substitution with a
structurally fresh, nonterminal center. All existing multigraph edge labels,
loops and parallel ambient occurrences are retained. No fingerprint law,
minimum or strictness of the target is assumed as a structure field. -/

noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.Moves.DeltaStar
open CutGraph

/-- Edge order is xy, xz, yz. -/
def triangleResponse (a b c : ℝ) (x y z : Bool) : ℝ :=
  (if x ≠ y then a else 0) + (if x ≠ z then b else 0) +
    (if y ≠ z then c else 0)

/-- Spoke order is center--x, center--y, center--z. -/
def starCost (s0 s1 s2 : ℝ) (x y z w : Bool) : ℝ :=
  (if w ≠ x then s0 else 0) + (if w ≠ y then s1 else 0) +
    (if w ≠ z then s2 else 0)

def majority (x y z : Bool) : Bool := if x = y then x else z

/-- Eight Boolean assignments; the equality does not need sign assumptions. -/
theorem cost_at_majority (a b c : ℝ) (x y z : Bool) :
    starCost (a+b) (a+c) (b+c) x y z (majority x y z) =
      triangleResponse a b c x y z := by
  cases x <;> cases y <;> cases z <;>
    simp [starCost, triangleResponse, majority] <;> ring

/-- Sixteen Boolean assignments. Ambient costs are irrelevant to this bound. -/
theorem response_lower (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x y z w : Bool) :
    triangleResponse a b c x y z ≤ starCost (a+b) (a+c) (b+c) x y z w := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [starCost, triangleResponse] <;> linarith

/-- Positive triangle weights make the center minimizer unique, even for
constant port assignments. -/
theorem response_strict (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y z w : Bool) (hw : w ≠ majority x y z) :
    triangleResponse a b c x y z < starCost (a+b) (a+c) (b+c) x y z w := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp_all [starCost, triangleResponse, majority] <;> linarith

theorem response_min (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x y z : Bool) :
    min (starCost (a+b) (a+c) (b+c) x y z false)
        (starCost (a+b) (a+c) (b+c) x y z true) = triangleResponse a b c x y z := by
  apply le_antisymm
  · rw [← cost_at_majority a b c x y z]
    cases h : majority x y z
    · exact min_le_left _ _
    · exact min_le_right _ _
  · exact le_min (response_lower a b c ha hb hc x y z false)
      (response_lower a b c ha hb hc x y z true)

theorem unique_local_center (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y z : Bool) :
    ∃! w : Bool, starCost (a+b) (a+c) (b+c) x y z w = triangleResponse a b c x y z := by
  refine ⟨majority x y z, cost_at_majority a b c x y z, ?_⟩
  intro w hw
  by_contra hne
  have hs := response_strict a b c ha hb hc x y z w hne
  rw [hw] at hs
  exact (lt_irrefl _) hs

section Ambient
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- A completely arbitrary ambient finite multigraph. Three NEW edge labels
select the triangle occurrences, so an ambient parallel edge is not removed. -/
def triangleGraph (H : CutGraph.Graph V E) (p : Fin 3 → V) :
    CutGraph.Graph V (E ⊕ Fin 3) where
  source := Sum.elim H.source ![p 0, p 0, p 1]
  target := Sum.elim H.target ![p 1, p 2, p 2]

/-- `none` is the fresh center; every old vertex is `some v`. There is no
ambient incidence at `none`, including when the ambient graph has loops. -/
def starGraph (H : CutGraph.Graph V E) (p : Fin 3 → V) :
    CutGraph.Graph (Option V) (E ⊕ Fin 3) where
  source := Sum.elim (fun e => some (H.source e)) (fun _ => none)
  target := Sum.elim (fun e => some (H.target e)) (fun i => some (p i))

def triangleCapacity (d : E → ℝ) (a b c : ℝ) : E ⊕ Fin 3 → ℝ :=
  Sum.elim d ![a, b, c]

def starCapacity (d : E → ℝ) (s0 s1 s2 : ℝ) : E ⊕ Fin 3 → ℝ :=
  Sum.elim d ![s0, s1, s2]

def liftedSet (S : Finset V) : Finset (Option V) := S.image some

@[simp] theorem some_mem_liftedSet (S : Finset V) (v : V) :
    some v ∈ liftedSet S ↔ v ∈ S := by
  simp [liftedSet]

@[simp] theorem fresh_center_not_terminal (T : Finset V) : none ∉ liftedSet T := by
  simp [liftedSet]

/-- Every target terminal region is represented, including empty/full.
The fresh center is never allowed to become an extra terminal label. -/
theorem target_region_image (T : Finset V) (B : Finset (Option V))
    (hB : B ⊆ liftedSet T) : ∃ A : Finset V, A ⊆ T ∧ liftedSet A = B := by
  refine ⟨T.filter (fun v => some v ∈ B), ?_, ?_⟩
  · intro v hv
    exact (Finset.mem_filter.mp hv).1
  · ext v
    cases v with
    | none =>
      have hn : none ∉ B := fun h => fresh_center_not_terminal T (hB h)
      simp [hn]
    | some v =>
      rw [some_mem_liftedSet, Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(some_mem_liftedSet T v).mp (hB h), h⟩⟩

/-- Literal full finite real cut cost, definitionally matching Graph.minCut's
incidence sum. It is not the value readout itself. -/
def cost {U F : Type*} [Fintype F] (G : CutGraph.Graph U F) (d : F → ℝ)
    (s : U → Bool) : ℝ := ∑ e, if s (G.source e) ≠ s (G.target e) then d e else 0

def IsMinimum {U F : Type*} [Fintype U] [DecidableEq U] [Fintype F]
    (G : CutGraph.Graph U F) (d : F → ℝ) {T A : Finset U} (s : Cut T A) : Prop :=
  ∀ t : Cut T A, cost G d s.val ≤ cost G d t.val

def IsStrictMinimum {U F : Type*} [Fintype U] [DecidableEq U] [Fintype F]
    (G : CutGraph.Graph U F) (d : F → ℝ) {T A : Finset U} (s : Cut T A) : Prop :=
  ∀ t : Cut T A, t ≠ s → cost G d s.val < cost G d t.val

theorem strict_is_minimum {U F : Type*} [Fintype U] [DecidableEq U] [Fintype F]
    (G : CutGraph.Graph U F) (d : F → ℝ) {T A : Finset U} (s : Cut T A)
    (hs : IsStrictMinimum G d s) : IsMinimum G d s := by
  intro t
  by_cases h : t = s
  · simp [h]
  · exact (hs t h).le

/-- Strictness is exactly uniqueness among actual global minimum assignments,
not merely uniqueness of an incidence row or of a chosen source label. -/
theorem strict_iff_unique_minimum {U F : Type*} [Fintype U] [DecidableEq U] [Fintype F]
    (G : CutGraph.Graph U F) (d : F → ℝ) {T A : Finset U} (s : Cut T A) :
    IsStrictMinimum G d s ↔ IsMinimum G d s ∧
      ∀ t : Cut T A, IsMinimum G d t → t = s := by
  constructor
  · intro hs
    refine ⟨strict_is_minimum G d s hs, ?_⟩
    intro t ht
    by_contra hne
    exact (not_lt_of_ge (ht s)) (hs t hne)
  · rintro ⟨hs, hu⟩ t hne
    by_contra hnot
    have hts : cost G d t.val ≤ cost G d s.val := le_of_not_gt hnot
    have ht : IsMinimum G d t := fun u => hts.trans (hs u)
    exact hne (hu t ht)

theorem exists_unique_minimum_iff_exists_strict {U F : Type*}
    [Fintype U] [DecidableEq U] [Fintype F]
    (G : CutGraph.Graph U F) (d : F → ℝ) (T A : Finset U) :
    (∃! s : Cut T A, IsMinimum G d s) ↔ ∃ s : Cut T A, IsStrictMinimum G d s := by
  constructor
  · rintro ⟨s, hs, hu⟩
    exact ⟨s, (strict_iff_unique_minimum G d s).mpr ⟨hs, hu⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨hm, hu⟩ := (strict_iff_unique_minimum G d s).mp hs
    exact ⟨s, hm, hu⟩

theorem minimum_cost_eq_minCut {U F : Type*} [Fintype U] [DecidableEq U] [Fintype F]
    (G : CutGraph.Graph U F) (d : F → ℝ) {T A : Finset U} (s : Cut T A)
    (hs : IsMinimum G d s) : cost G d s.val = minCut G T A d := by
  apply le_antisymm
  · exact (le_minCut_iff G T A d _).mpr hs
  · simpa only [cost] using minCut_le G T A d s

def restrictCut (T A : Finset V) (t : Cut (liftedSet T) (liftedSet A)) : Cut T A :=
  ⟨fun v => t.val (some v), by
    intro v hv
    have h := t.property (some v) ((some_mem_liftedSet T v).mpr hv)
    simpa only [some_mem_liftedSet] using h⟩

def extendAssignment (s : V → Bool) (w : Bool) : Option V → Bool
  | none => w
  | some v => s v

def extendCut (T A : Finset V) (s : Cut T A) (w : Bool) :
    Cut (liftedSet T) (liftedSet A) :=
  ⟨extendAssignment s.val w, by
    intro v hv
    cases v with
    | none => exact (fresh_center_not_terminal T hv).elim
    | some v =>
      have hv' := (some_mem_liftedSet T v).mp hv
      simpa only [extendAssignment, some_mem_liftedSet] using s.property v hv'⟩

def optimalLift (T A : Finset V) (p : Fin 3 → V) (s : Cut T A) :
    Cut (liftedSet T) (liftedSet A) :=
  extendCut T A s (majority (s.val (p 0)) (s.val (p 1)) (s.val (p 2)))

@[simp] theorem restrict_extend (T A : Finset V) (s : Cut T A) (w : Bool) :
    restrictCut T A (extendCut T A s w) = s := by
  apply Subtype.ext
  rfl

@[simp] theorem restrict_optimalLift (T A : Finset V) (p : Fin 3 → V) (s : Cut T A) :
    restrictCut T A (optimalLift T A p s) = s :=
  restrict_extend T A s _

theorem optimalLift_injective (T A : Finset V) (p : Fin 3 → V) :
    Function.Injective (optimalLift T A p) := by
  intro s t h
  simpa only [restrict_optimalLift] using congrArg (restrictCut T A) h

theorem optimalLift_restrict (T A : Finset V) (p : Fin 3 → V)
    (t : Cut (liftedSet T) (liftedSet A))
    (hcenter : t.val none = majority (t.val (some (p 0)))
      (t.val (some (p 1))) (t.val (some (p 2)))) :
    optimalLift T A p (restrictCut T A t) = t := by
  apply Subtype.ext
  funext v
  cases v with
  | none => exact hcenter.symm
  | some v => rfl

/-- Same ambient edge occurrences and cost on both sides, with a literal
three-term local splitting. No ambient sign assumption is needed. -/
theorem triangle_cost_split (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (s : V → Bool) :
    cost (triangleGraph H p) (triangleCapacity d a b c) s =
      cost H d s + triangleResponse a b c (s (p 0)) (s (p 1)) (s (p 2)) := by
  simp [cost, triangleGraph, triangleCapacity, triangleResponse,
    Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_assoc]

theorem star_cost_split (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (s0 s1 s2 : ℝ) (t : Option V → Bool) :
    cost (starGraph H p) (starCapacity d s0 s1 s2) t =
      cost H d (fun v => t (some v)) +
        starCost s0 s1 s2 (t (some (p 0))) (t (some (p 1))) (t (some (p 2))) (t none) := by
  simp [cost, starGraph, starCapacity, starCost,
    Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_assoc]

theorem optimalLift_cost (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (T A : Finset V) (s : Cut T A) :
    cost (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) (optimalLift T A p s).val =
      cost (triangleGraph H p) (triangleCapacity d a b c) s.val := by
  rw [star_cost_split, triangle_cost_split]
  simp only [optimalLift, extendCut, extendAssignment]
  rw [cost_at_majority]

theorem restrict_cost_le (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (T A : Finset V) (t : Cut (liftedSet T) (liftedSet A)) :
    cost (triangleGraph H p) (triangleCapacity d a b c) (restrictCut T A t).val ≤
      cost (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t.val := by
  rw [triangle_cost_split, star_cost_split]
  have hlocal := response_lower a b c ha hb hc
    (t.val (some (p 0))) (t.val (some (p 1))) (t.val (some (p 2))) (t.val none)
  dsimp only [restrictCut]
  linarith

theorem restrict_cost_lt_of_wrong_center (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (T A : Finset V) (t : Cut (liftedSet T) (liftedSet A))
    (hw : t.val none ≠ majority (t.val (some (p 0)))
      (t.val (some (p 1))) (t.val (some (p 2)))) :
    cost (triangleGraph H p) (triangleCapacity d a b c) (restrictCut T A t).val <
      cost (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t.val := by
  rw [triangle_cost_split, star_cost_split]
  have hlocal := response_strict a b c ha hb hc
    (t.val (some (p 0))) (t.val (some (p 1))) (t.val (some (p 2))) (t.val none) hw
  dsimp only [restrictCut]
  linarith

/-- Complete real terminal min-cut return, including empty and full regions.
The ambient capacities may even be signed: they cancel in the local comparison. -/
theorem complete_fingerprint (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (T A : Finset V) :
    minCut (triangleGraph H p) T A (triangleCapacity d a b c) =
      minCut (starGraph H p) (liftedSet T) (liftedSet A)
        (starCapacity d (a+b) (a+c) (b+c)) := by
  apply le_antisymm
  · apply (le_minCut_iff _ _ _ _ _).mpr
    intro t
    calc
      minCut (triangleGraph H p) T A (triangleCapacity d a b c) ≤
          cost (triangleGraph H p) (triangleCapacity d a b c) (restrictCut T A t).val := by
        simpa only [cost] using minCut_le (triangleGraph H p) T A
          (triangleCapacity d a b c) (restrictCut T A t)
      _ ≤ cost (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t.val :=
        restrict_cost_le H p d a b c ha hb hc T A t
  · apply (le_minCut_iff _ _ _ _ _).mpr
    intro s
    calc
      minCut (starGraph H p) (liftedSet T) (liftedSet A)
          (starCapacity d (a+b) (a+c) (b+c)) ≤
          cost (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) (optimalLift T A p s).val := by
        simpa only [cost] using minCut_le (starGraph H p) (liftedSet T) (liftedSet A)
          (starCapacity d (a+b) (a+c) (b+c)) (optimalLift T A p s)
      _ = cost (triangleGraph H p) (triangleCapacity d a b c) s.val :=
        optimalLift_cost H p d a b c T A s

theorem minimum_lift (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {T A : Finset V} (s : Cut T A)
    (hs : IsMinimum (triangleGraph H p) (triangleCapacity d a b c) s) :
    IsMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) (optimalLift T A p s) := by
  intro t
  rw [optimalLift_cost]
  exact (hs (restrictCut T A t)).trans (restrict_cost_le H p d a b c ha hb hc T A t)

theorem minimum_restrict (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {T A : Finset V} (t : Cut (liftedSet T) (liftedSet A))
    (ht : IsMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t) :
    IsMinimum (triangleGraph H p) (triangleCapacity d a b c) (restrictCut T A t) := by
  intro s
  calc
    cost (triangleGraph H p) (triangleCapacity d a b c) (restrictCut T A t).val ≤
        cost (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t.val :=
      restrict_cost_le H p d a b c ha hb hc T A t
    _ ≤ cost (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) (optimalLift T A p s).val :=
      ht (optimalLift T A p s)
    _ = cost (triangleGraph H p) (triangleCapacity d a b c) s.val :=
      optimalLift_cost H p d a b c T A s

theorem minimum_center (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {T A : Finset V} (t : Cut (liftedSet T) (liftedSet A))
    (ht : IsMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t) :
    t.val none = majority (t.val (some (p 0))) (t.val (some (p 1))) (t.val (some (p 2))) := by
  by_contra hw
  have hs := restrict_cost_lt_of_wrong_center H p d a b c ha hb hc T A t hw
  have hl := ht (optimalLift T A p (restrictCut T A t))
  rw [optimalLift_cost] at hl
  exact (not_lt_of_ge hl) hs

/-- Restriction and the derived unique local lift give an explicit bijection of
all global minimizing assignments, retaining ambient ties and empty/full regions. -/
def minimizingCutEquiv (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (T A : Finset V) :
    {s : Cut T A // IsMinimum (triangleGraph H p) (triangleCapacity d a b c) s} ≃
      {t : Cut (liftedSet T) (liftedSet A) //
        IsMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t} where
  toFun s := ⟨optimalLift T A p s.val, minimum_lift H p d a b c ha.le hb.le hc.le s.val s.property⟩
  invFun t := ⟨restrictCut T A t.val, minimum_restrict H p d a b c ha.le hb.le hc.le t.val t.property⟩
  left_inv s := by apply Subtype.ext; exact restrict_optimalLift T A p s.val
  right_inv t := by
    apply Subtype.ext
    exact optimalLift_restrict T A p t.val (minimum_center H p d a b c ha hb hc t.val t.property)

theorem strict_lift (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {T A : Finset V} (s : Cut T A)
    (hs : IsStrictMinimum (triangleGraph H p) (triangleCapacity d a b c) s) :
    IsStrictMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) (optimalLift T A p s) := by
  intro t hne
  rw [optimalLift_cost]
  by_cases hr : restrictCut T A t = s
  · have hw : t.val none ≠ majority (t.val (some (p 0)))
        (t.val (some (p 1))) (t.val (some (p 2))) := by
      intro hw
      apply hne
      calc
        t = optimalLift T A p (restrictCut T A t) := (optimalLift_restrict T A p t hw).symm
        _ = optimalLift T A p s := congrArg (optimalLift T A p) hr
    have hlocal := restrict_cost_lt_of_wrong_center H p d a b c ha hb hc T A t hw
    simpa only [hr] using hlocal
  · exact (hs (restrictCut T A t) hr).trans_le
      (restrict_cost_le H p d a b c ha.le hb.le hc.le T A t)

theorem strict_reflect (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) {T A : Finset V} (s : Cut T A)
    (hs : IsStrictMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c))
      (optimalLift T A p s)) :
    IsStrictMinimum (triangleGraph H p) (triangleCapacity d a b c) s := by
  intro t ht
  have hne : optimalLift T A p t ≠ optimalLift T A p s :=
    fun h => ht (optimalLift_injective T A p h)
  have h := hs (optimalLift T A p t) hne
  simpa only [optimalLift_cost] using h

theorem strict_iff (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {T A : Finset V} (s : Cut T A) :
    IsStrictMinimum (triangleGraph H p) (triangleCapacity d a b c) s ↔
      IsStrictMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) (optimalLift T A p s) :=
  ⟨strict_lift H p d a b c ha hb hc s, strict_reflect H p d a b c s⟩

theorem exists_strict_iff (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (T A : Finset V) :
    (∃ s : Cut T A, IsStrictMinimum (triangleGraph H p) (triangleCapacity d a b c) s) ↔
      ∃ t : Cut (liftedSet T) (liftedSet A),
        IsStrictMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨optimalLift T A p s, strict_lift H p d a b c ha hb hc s hs⟩
  · rintro ⟨t, ht⟩
    have hcenter := minimum_center H p d a b c ha hb hc t (strict_is_minimum _ _ t ht)
    have heq := optimalLift_restrict T A p t hcenter
    refine ⟨restrictCut T A t, strict_reflect H p d a b c (restrictCut T A t) ?_⟩
    simpa only [heq] using ht

theorem unique_minimum_iff (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (T A : Finset V) :
    (∃! s : Cut T A, IsMinimum (triangleGraph H p) (triangleCapacity d a b c) s) ↔
      ∃! t : Cut (liftedSet T) (liftedSet A),
        IsMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t := by
  simp only [exists_unique_minimum_iff_exists_strict]
  exact exists_strict_iff H p d a b c ha hb hc T A

/-- Full all-region legality, on the entire source AND target terminal
powersets; target_region_image pays the target-region surjectivity bridge. -/
theorem all_regions_unique_iff (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (d : E → ℝ) (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (T : Finset V) :
    (∀ A : Finset V, A ⊆ T →
      ∃! s : Cut T A, IsMinimum (triangleGraph H p) (triangleCapacity d a b c) s) ↔
    (∀ B : Finset (Option V), B ⊆ liftedSet T →
      ∃! t : Cut (liftedSet T) B,
        IsMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t) := by
  constructor
  · intro hs B hB
    obtain ⟨A, hA, hAB⟩ := target_region_image T B hB
    subst B
    exact (unique_minimum_iff H p d a b c ha hb hc T A).mp (hs A hA)
  · intro ht A hA
    apply (unique_minimum_iff H p d a b c ha hb hc T A).mpr
    apply ht (liftedSet A)
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨u, hA hu, rfl⟩

theorem triangle_capacity_positive (d : E → ℝ) (hd : ∀ e, 0 < d e)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ e, 0 < triangleCapacity d a b c e := by
  intro e
  cases e with
  | inl e => exact hd e
  | inr i =>
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

theorem star_capacity_positive (d : E → ℝ) (hd : ∀ e, 0 < d e)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ e, 0 < starCapacity d (a+b) (a+c) (b+c) e := by
  intro e
  cases e with
  | inl e => exact hd e
  | inr i =>
    fin_cases i
    · exact add_pos ha hb
    · exact add_pos ha hc
    · exact add_pos hb hc

theorem selected_triangle_nonloop (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (hp : Function.Injective p) (i : Fin 3) :
    (triangleGraph H p).source (Sum.inr i) ≠ (triangleGraph H p).target (Sum.inr i) := by
  fin_cases i
  · change p 0 ≠ p 1
    intro h
    have h' : (0 : Fin 3) = 1 := hp h
    exact (by decide : (0 : Fin 3) ≠ 1) h'
  · change p 0 ≠ p 2
    intro h
    have h' : (0 : Fin 3) = 2 := hp h
    exact (by decide : (0 : Fin 3) ≠ 2) h'
  · change p 1 ≠ p 2
    intro h
    have h' : (1 : Fin 3) = 2 := hp h
    exact (by decide : (1 : Fin 3) ≠ 2) h'

/-- The inverse center has precisely the three selected incident labels;
no other ambient edge can be silently removed by the inverse substitution. -/
theorem star_center_incident_iff (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (e : E ⊕ Fin 3) :
    ((starGraph H p).source e = none ∨ (starGraph H p).target e = none) ↔
      ∃ i : Fin 3, e = Sum.inr i := by
  cases e with
  | inl e => simp [starGraph]
  | inr i => simp [starGraph]

theorem selected_star_nonloop (H : CutGraph.Graph V E) (p : Fin 3 → V) (i : Fin 3) :
    (starGraph H p).source (Sum.inr i) ≠ (starGraph H p).target (Sum.inr i) := by
  simp [starGraph]

/-- Forward generator family on distinct ports. The formula proves both the
complete min-cut readout and existence of a unique active cut in BOTH directions.
The latter is an equivalence, not an assumed target legality predicate. -/
theorem delta_to_star_generator (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (hp : Function.Injective p) (d : E → ℝ) (hd : ∀ e, 0 < d e)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ e, 0 < triangleCapacity d a b c e) ∧
    (∀ e, 0 < starCapacity d (a+b) (a+c) (b+c) e) ∧
    (∀ i, (triangleGraph H p).source (Sum.inr i) ≠ (triangleGraph H p).target (Sum.inr i)) ∧
    (∀ i, (starGraph H p).source (Sum.inr i) ≠ (starGraph H p).target (Sum.inr i)) ∧
    ∀ (T A : Finset V), A ⊆ T →
      minCut (triangleGraph H p) T A (triangleCapacity d a b c) =
        minCut (starGraph H p) (liftedSet T) (liftedSet A)
          (starCapacity d (a+b) (a+c) (b+c)) ∧
      ((∃ s : Cut T A, IsStrictMinimum (triangleGraph H p) (triangleCapacity d a b c) s) ↔
        ∃ t : Cut (liftedSet T) (liftedSet A),
          IsStrictMinimum (starGraph H p) (starCapacity d (a+b) (a+c) (b+c)) t) := by
  refine ⟨triangle_capacity_positive d hd a b c ha hb hc,
    star_capacity_positive d hd a b c ha hb hc,
    selected_triangle_nonloop H p hp, selected_star_nonloop H p, ?_⟩
  intro T A _hA
  exact ⟨complete_fingerprint H p d a b c ha.le hb.le hc.le T A,
    exists_strict_iff H p d a b c ha hb hc T A⟩

end Ambient

/-- Strict triangle inequalities are exactly the positivity branch for Y→Delta. -/
def inverseA (s0 s1 s2 : ℝ) : ℝ := (s0+s1-s2)/2
def inverseB (s0 s1 s2 : ℝ) : ℝ := (s0+s2-s1)/2
def inverseC (s0 s1 s2 : ℝ) : ℝ := (s1+s2-s0)/2

theorem inverse_positive (s0 s1 s2 : ℝ)
    (h2 : s2 < s0+s1) (h1 : s1 < s0+s2) (h0 : s0 < s1+s2) :
    0 < inverseA s0 s1 s2 ∧ 0 < inverseB s0 s1 s2 ∧ 0 < inverseC s0 s1 s2 := by
  dsimp [inverseA, inverseB, inverseC]
  constructor
  · linarith
  constructor <;> linarith

theorem inverse_recombination (s0 s1 s2 : ℝ) :
    inverseA s0 s1 s2 + inverseB s0 s1 s2 = s0 ∧
    inverseA s0 s1 s2 + inverseC s0 s1 s2 = s1 ∧
    inverseB s0 s1 s2 + inverseC s0 s1 s2 = s2 := by
  dsimp [inverseA, inverseB, inverseC]
  constructor
  · ring
  constructor <;> ring

theorem forward_strict_triangles (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    b+c < (a+b)+(a+c) ∧ a+c < (a+b)+(b+c) ∧ a+b < (a+c)+(b+c) := by
  constructor
  · linarith
  constructor <;> linarith

theorem inverse_local_response (s0 s1 s2 : ℝ)
    (h2 : s2 < s0+s1) (h1 : s1 < s0+s2) (h0 : s0 < s1+s2) (x y z : Bool) :
    min (starCost s0 s1 s2 x y z false) (starCost s0 s1 s2 x y z true) =
      triangleResponse (inverseA s0 s1 s2) (inverseB s0 s1 s2) (inverseC s0 s1 s2) x y z := by
  obtain ⟨ha, hb, hc⟩ := inverse_positive s0 s1 s2 h2 h1 h0
  obtain ⟨hA, hB, hC⟩ := inverse_recombination s0 s1 s2
  have h := response_min _ _ _ ha.le hb.le hc.le x y z
  simpa only [hA, hB, hC] using h

section InverseAmbient
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Inverse family, on the EXACT same graph/terminal/cut carriers. The chosen
center has no ambient incident edges by the starGraph construction. -/
theorem star_to_delta_generator (H : CutGraph.Graph V E) (p : Fin 3 → V)
    (hp : Function.Injective p) (d : E → ℝ) (hd : ∀ e, 0 < d e)
    (s0 s1 s2 : ℝ) (h2 : s2 < s0+s1) (h1 : s1 < s0+s2) (h0 : s0 < s1+s2) :
    (∀ e, 0 < triangleCapacity d (inverseA s0 s1 s2) (inverseB s0 s1 s2) (inverseC s0 s1 s2) e) ∧
    (∀ e, 0 < starCapacity d s0 s1 s2 e) ∧
    ∀ (T A : Finset V), A ⊆ T →
      minCut (starGraph H p) (liftedSet T) (liftedSet A) (starCapacity d s0 s1 s2) =
        minCut (triangleGraph H p) T A
          (triangleCapacity d (inverseA s0 s1 s2) (inverseB s0 s1 s2) (inverseC s0 s1 s2)) ∧
      ((∃ t : Cut (liftedSet T) (liftedSet A), IsStrictMinimum (starGraph H p) (starCapacity d s0 s1 s2) t) ↔
        ∃ s : Cut T A, IsStrictMinimum (triangleGraph H p)
          (triangleCapacity d (inverseA s0 s1 s2) (inverseB s0 s1 s2) (inverseC s0 s1 s2)) s) := by
  obtain ⟨ha, hb, hc⟩ := inverse_positive s0 s1 s2 h2 h1 h0
  obtain ⟨hA, hB, hC⟩ := inverse_recombination s0 s1 s2
  have h := delta_to_star_generator H p hp d hd
    (inverseA s0 s1 s2) (inverseB s0 s1 s2) (inverseC s0 s1 s2) ha hb hc
  rw [hA, hB, hC] at h
  refine ⟨h.1, h.2.1, ?_⟩
  intro T A hAT
  obtain ⟨hcost, hstrict⟩ := h.2.2.2.2 T A hAT
  exact ⟨hcost.symm, hstrict.symm⟩

end InverseAmbient

/-- Meaningful boundary control: at equality in one spoke triangle inequality,
response equality can survive but two different center assignments tie. -/
theorem zero_triangle_weight_center_tie :
    starCost 1 1 2 false false true false = starCost 1 1 2 false false true true := by
  norm_num [starCost]

theorem zero_triangle_weight_not_unique :
    ¬ ∃! w : Bool, starCost 1 1 2 false false true w = 2 := by
  rintro ⟨w, _hw, hu⟩
  have hf : false = w := hu false (by norm_num [starCost])
  have ht : true = w := hu true (by norm_num [starCost])
  have h : (false : Bool) = true := hf.trans ht.symm
  cases h

theorem inverse_boundary_not_positive : inverseA 1 1 2 = 0 := by
  norm_num [inverseA]

end SixBirdsQGGR.Moves.DeltaStar
