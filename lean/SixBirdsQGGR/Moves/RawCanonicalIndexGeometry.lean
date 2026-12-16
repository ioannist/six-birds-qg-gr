import SixBirdsQGGR.Moves.RawCanonicalTransport
import SixBirdsQGGR.Moves.CanonicalTopologyTransport
import Mathlib.Data.List.NodupEquivFin

/-!
P4393 SOURCE ONLY. Original T7.COVERAGE: occurrence geometry, SERIES and
CONTRACTION. No compiler, object or axiom qualification is supplied here.
Every real vector below is independent of the replayed rational source point.
Filtered position equivalences are constructed from input indices and their
predicates; rational weighted-row coincidences play no part in this construction.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.RawCanonicalIndexGeometry
open SixBirdsQGGR SourceGraphDecoding TerminalFixedWeightedKey
open AffineWordCells ConcreteAffineMoves FreshAffineSchema FixedInverseTemplates ModuleUniqueBranches

/-- Raw endpoint order may reverse independently at each input occurrence. -/
def Geometry {n m : ℕ} (f : Frame n) (q : Frame m)
    (e : Fin n ≃ Fin m) (ρ : String ≃ String) : Prop :=
  ∀ k, (q.left (e k) = ρ (f.left k) ∧ q.right (e k) = ρ (f.right k)) ∨
    (q.left (e k) = ρ (f.right k) ∧ q.right (e k) = ρ (f.left k))

/-- No capacity appears in this generic list-index construction. -/
def memberEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (L : List α) (K : List β)
    (h : ∀ a, e a ∈ K ↔ a ∈ L) : {a // a ∈ L} ≃ {b // b ∈ K} where
  toFun a := ⟨e a.val, (h a.val).mpr a.property⟩
  invFun b := ⟨e.symm b.val, (h (e.symm b.val)).mp (by simpa using b.property)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

def listPositions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (L : List α) (K : List β) (hL : L.Nodup) (hK : K.Nodup)
    (h : ∀ a, e a ∈ K ↔ a ∈ L) : Fin L.length ≃ Fin K.length :=
  ((hL.getEquiv L).trans (memberEquiv e L K h)).trans (hK.getEquiv K).symm

theorem listPositions_get {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (L : List α) (K : List β) (hL : L.Nodup) (hK : K.Nodup)
    (h : ∀ a, e a ∈ K ↔ a ∈ L) (j : Fin L.length) :
    K.get (listPositions e L K hL hK h j) = e (L.get j) := by
  have hh := (hK.getEquiv K).apply_symm_apply
    (memberEquiv e L K h ((hL.getEquiv L) j))
  exact congrArg Subtype.val hh

/-- Both lists are actual filtered finRange lists, retaining all occurrences. -/
def filteredPositions {n m : ℕ} (e : Fin n ≃ Fin m)
    (P : Fin n → Bool) (Q : Fin m → Bool) (h : ∀ k, Q (e k) = P k) :
    Fin ((List.finRange n).filter P).length ≃ Fin ((List.finRange m).filter Q).length :=
  listPositions e _ _ ((List.nodup_finRange n).filter P)
    ((List.nodup_finRange m).filter Q) (fun a => by simp [h])

theorem filteredPositions_get {n m : ℕ} (e : Fin n ≃ Fin m)
    (P : Fin n → Bool) (Q : Fin m → Bool) (h : ∀ k, Q (e k) = P k)
    (j : Fin ((List.finRange n).filter P).length) :
    ((List.finRange m).filter Q).get (filteredPositions e P Q h j) =
      e (((List.finRange n).filter P).get j) :=
  listPositions_get e _ _ _ _ _ j

def vector {n m : ℕ} (e : Fin n ≃ Fin m) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun k => x (e.symm k)

@[simp] theorem vector_at {n m : ℕ} (e : Fin n ≃ Fin m)
    (x : Fin n → ℝ) (k : Fin n) : vector e x (e k) = x k := by simp [vector]

theorem unitRow_coeff {n m : ℕ} (e : Fin n ≃ Fin m) (a k : Fin n) :
    unitRow (e a) (e k) = unitRow a k := by simp [unitRow]

/-- Common reindexing of the retained block; the new block keeps its positions. -/
def appendPositions {a b p : ℕ} (r : Fin a ≃ Fin b) : Fin (a+p) ≃ Fin (b+p) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr r (Equiv.refl (Fin p))).trans finSumFinEquiv)

@[simp] theorem appendPositions_old {a b p : ℕ} (r : Fin a ≃ Fin b) (j : Fin a) :
    appendPositions (p := p) r (finSumFinEquiv (Sum.inl j)) =
      finSumFinEquiv (Sum.inl (r j)) := by simp [appendPositions]
@[simp] theorem appendPositions_new {a b p : ℕ} (r : Fin a ≃ Fin b) (j : Fin p) :
    appendPositions r (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr j) := by
  simp [appendPositions]

theorem replaceMap_coeff {n m p : ℕ} (e : Fin n ≃ Fin m)
    (L : List (Fin n)) (K : List (Fin m)) (r : Fin L.length ≃ Fin K.length)
    (hr : ∀ j, K.get (r j) = e (L.get j))
    (a : Fin p → RowVector n) (b : Fin p → RowVector m)
    (hab : ∀ j k, b j (e k) = a j k) (j : Fin (L.length+p)) (k : Fin n) :
    (replaceMap K b).coeff (appendPositions r j) (e k) = (replaceMap L a).coeff j k := by
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j =>
    rw [appendPositions_old]
    simp only [replaceMap, linear, Equiv.symm_apply_apply, Sum.elim_inl, hr, unitRow_coeff]
  | inr j =>
    rw [appendPositions_new]
    simpa only [replaceMap, linear, Equiv.symm_apply_apply, Sum.elim_inr] using hab j k

theorem replaceMap_eval {n m p : ℕ} (e : Fin n ≃ Fin m)
    (L : List (Fin n)) (K : List (Fin m)) (r : Fin L.length ≃ Fin K.length)
    (hr : ∀ j, K.get (r j) = e (L.get j))
    (a : Fin p → RowVector n) (b : Fin p → RowVector m)
    (hab : ∀ j k, b j (e k) = a j k) (x : Fin n → ℝ) (j : Fin (L.length+p)) :
    (replaceMap K b).evalReal (vector e x) (appendPositions r j) =
      (replaceMap L a).evalReal x j := by
  have hz : (replaceMap K b).bias (appendPositions r j) = 0 := rfl
  have hz' : (replaceMap L a).bias j = 0 := rfl
  simp only [Affine.evalReal, Motzkin.rowValue, hz, hz', Rat.cast_zero, add_zero]
  rw [← e.sum_comp (fun k => ((replaceMap K b).coeff (appendPositions r j) k : ℝ) * vector e x k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [replaceMap_coeff e L K r hr a b hab j k, vector_at]

theorem outside_predicate {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z : String) (k : Fin n) :
    (q.left (e k) != ρ z && q.right (e k) != ρ z) =
      (f.left k != z && f.right k != z) := by
  apply Bool.eq_iff_iff.mpr
  rcases H k with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> simp [hl,hr,and_comm]

def outsidePositions {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ) (z : String) :
    Fin (f.outside z).length ≃ Fin (q.outside (ρ z)).length :=
  filteredPositions e _ _ (outside_predicate H z)

theorem outsidePositions_get {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z : String) (j : Fin (f.outside z).length) :
    (q.outside (ρ z)).get (outsidePositions H z j) = e ((f.outside z).get j) :=
  filteredPositions_get e _ _ (outside_predicate H z) j

/-- This helper is shared with MODULE, without constructing its assignments. -/
theorem moduleOutside_predicate {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (M N : List String) (hN : ∀ x, N.contains (ρ x) = M.contains x) (k : Fin n) :
    (!N.contains (q.left (e k)) && !N.contains (q.right (e k))) =
      (!M.contains (f.left k) && !M.contains (f.right k)) := by
  rcases H k with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> simp only [hl,hr,hN,Bool.and_comm]

def moduleOutsidePositions {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (M N : List String) (hN : ∀ x, N.contains (ρ x) = M.contains x) :
    Fin (f.moduleOutside M).length ≃ Fin (q.moduleOutside N).length :=
  filteredPositions e _ _ (moduleOutside_predicate H M N hN)

theorem moduleOutsidePositions_get {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (M N : List String) (hN : ∀ x, N.contains (ρ x) = M.contains x)
    (j : Fin (f.moduleOutside M).length) :
    (q.moduleOutside N).get (moduleOutsidePositions H M N hN j) =
      e ((f.moduleOutside M).get j) :=
  filteredPositions_get e _ _ (moduleOutside_predicate H M N hN) j

/-- Reversal acts on BOTH incident indices and the min-branch Boolean. -/
def firstIndex {n m : ℕ} (e : Fin n ≃ Fin m) (a b : Fin n) (reverse : Bool) :=
  if reverse then e b else e a
def secondIndex {n m : ℕ} (e : Fin n ≃ Fin m) (a b : Fin n) (reverse : Bool) :=
  if reverse then e a else e b
def seriesChoice (reverse chosen : Bool) : Bool := if reverse then !chosen else chosen

@[simp] theorem seriesChosen_return {n m : ℕ} (e : Fin n ≃ Fin m)
    (a b : Fin n) (r c : Bool) :
    seriesChosen (firstIndex e a b r) (secondIndex e a b r) (seriesChoice r c) =
      e (seriesChosen a b c) := by cases r <;> cases c <;> rfl
@[simp] theorem seriesOther_return {n m : ℕ} (e : Fin n ≃ Fin m)
    (a b : Fin n) (r c : Bool) :
    seriesOther (firstIndex e a b r) (secondIndex e a b r) (seriesChoice r c) =
      e (seriesOther a b c) := by cases r <;> cases c <;> rfl

/-- Coefficient equality, before any source-point or REAL evaluation. -/
theorem series_coeff {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z : String) (a b : Fin n) (r c : Bool)
    (j : Fin ((f.outside z).length+1)) (k : Fin n) :
    (seriesMap q (ρ z) (firstIndex e a b r) (secondIndex e a b r) (seriesChoice r c)).coeff
      (appendPositions (outsidePositions H z) j) (e k) =
      (seriesMap f z a b c).coeff j k := by
  apply replaceMap_coeff e _ _ (outsidePositions H z) (outsidePositions_get H z)
  intro j k
  simp only [seriesChosen_return]
  exact unitRow_coeff e _ k

theorem series_eval {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z : String) (a b : Fin n) (r c : Bool) (x : Fin n → ℝ)
    (j : Fin ((f.outside z).length+1)) :
    (seriesMap q (ρ z) (firstIndex e a b r) (secondIndex e a b r) (seriesChoice r c)).evalReal
      (vector e x) (appendPositions (outsidePositions H z) j) =
      (seriesMap f z a b c).evalReal x j := by
  apply replaceMap_eval e _ _ (outsidePositions H z) (outsidePositions_get H z)
  intro j k
  simp only [seriesChosen_return]
  exact unitRow_coeff e _ k

theorem series_branch {n m : ℕ} (e : Fin n ≃ Fin m)
    (a b : Fin n) (r c : Bool) (x : Fin n → ℝ) :
    Motzkin.RealSolution
      (seriesBranch (firstIndex e a b r) (secondIndex e a b r) (seriesChoice r c))
      (vector e x) ↔ Motzkin.RealSolution (seriesBranch a b c) x := by
  simp only [seriesBranch_iff, seriesChosen_return, seriesOther_return, vector_at]

/-- The other endpoint is equivariant even when this occurrence is reversed. -/
theorem otherEndpoint_return {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z : String) (k : Fin n) (hi : f.left k = z ∨ f.right k = z) :
    otherEndpoint q (ρ z) (e k) = ρ (otherEndpoint f z k) := by
  dsimp only [otherEndpoint]
  rcases H k with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · by_cases hz : f.left k = z <;> simp [hl,hr,hz]
  · rcases hi with hz | hz
    · subst z
      by_cases hh : f.right k = f.left k
      · simp [hl,hr,hh]
      · simp [hl,hr,hh]
    · subst z
      by_cases hh : f.left k = f.right k
      · simp [hl,hr,hh]
      · simp [hl,hr,hh]

theorem series_geometry {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z : String) (a b : Fin n) (r : Bool)
    (ha : f.left a = z ∨ f.right a = z) (hb : f.left b = z ∨ f.right b = z) :
    Geometry (seriesFrame f z a b)
      (seriesFrame q (ρ z) (firstIndex e a b r) (secondIndex e a b r))
      (appendPositions (outsidePositions H z)) ρ := by
  intro j
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j with
  | inl j =>
    simpa only [appendPositions_old,seriesFrame,Frame.append,Frame.restrict,
      Equiv.symm_apply_apply,Sum.elim_inl,outsidePositions_get] using H ((f.outside z).get j)
  | inr j =>
    rw [appendPositions_new]
    have h1 := otherEndpoint_return H z a ha
    have h2 := otherEndpoint_return H z b hb
    cases r
    · exact Or.inl (by simpa [seriesFrame,Frame.append,firstIndex,secondIndex] using And.intro h1 h2)
    · exact Or.inr (by simpa [seriesFrame,Frame.append,firstIndex,secondIndex] using And.intro h2 h1)

/-- Contraction is symmetric in the pair to be identified. -/
theorem mergeName_swap (u v z x : String) : mergeName v u z x = mergeName u v z x := by
  dsimp only [mergeName]
  simp only [or_comm]

theorem mergeName_return (ρ : String ≃ String) (u v z x : String) :
    mergeName (ρ u) (ρ v) (ρ z) (ρ x) = ρ (mergeName u v z x) := by
  dsimp only [mergeName]
  simp only [Equiv.apply_eq_iff_eq]
  split_ifs <;> rfl

theorem merge_geometry {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v z : String) : Geometry (mergeFrame f u v z)
      (mergeFrame q (ρ u) (ρ v) (ρ z)) e ρ := by
  intro k
  rcases H k with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · left; dsimp only [mergeFrame]; simp only [hl,hr,mergeName_return] <;> trivial
  · right; dsimp only [mergeFrame]; simp only [hl,hr,mergeName_return] <;> trivial

theorem contraction_predicate {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v z : String) (k : Fin n) :
    ((mergeFrame q (ρ u) (ρ v) (ρ z)).left (e k) !=
      (mergeFrame q (ρ u) (ρ v) (ρ z)).right (e k)) =
    ((mergeFrame f u v z).left k != (mergeFrame f u v z).right k) := by
  apply Bool.eq_iff_iff.mpr
  rcases merge_geometry H u v z k with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> simp [hl,hr,ne_comm]

def contractionPositions {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v z : String) :
    Fin (contractionKeep f u v z).length ≃ Fin (contractionKeep q (ρ u) (ρ v) (ρ z)).length :=
  filteredPositions e _ _ (contraction_predicate H u v z)

theorem contractionPositions_get {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v z : String) (j : Fin (contractionKeep f u v z).length) :
    (contractionKeep q (ρ u) (ρ v) (ρ z)).get (contractionPositions H u v z j) =
      e ((contractionKeep f u v z).get j) :=
  filteredPositions_get e _ _ (contraction_predicate H u v z) j

theorem contraction_coeff {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v z : String) (j : Fin (contractionKeep f u v z).length) (k : Fin n) :
    (contractionMap q (ρ u) (ρ v) (ρ z)).coeff (contractionPositions H u v z j) (e k) =
      (contractionMap f u v z).coeff j k := by
  simp only [contractionMap,linear,contractionPositions_get,unitRow_coeff]

theorem contraction_eval {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v z : String) (x : Fin n → ℝ) (j : Fin (contractionKeep f u v z).length) :
    (contractionMap q (ρ u) (ρ v) (ρ z)).evalReal (vector e x) (contractionPositions H u v z j) =
      (contractionMap f u v z).evalReal x j := by
  simp only [contractionMap_eval,contractionPositions_get,vector_at]

theorem contraction_geometry {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v z : String) : Geometry (contractionFrame f u v z)
      (contractionFrame q (ρ u) (ρ v) (ρ z)) (contractionPositions H u v z) ρ := by
  intro j
  simpa only [contractionFrame,Frame.restrict,contractionPositions_get] using
    merge_geometry H u v z ((contractionKeep f u v z).get j)

/-- Selected contraction endpoints themselves can be reversed in the target. -/
def PairGeometry (ρ : String ≃ String) (u v u' v' : String) : Prop :=
  (u' = ρ u ∧ v' = ρ v) ∨ (u' = ρ v ∧ v' = ρ u)

theorem pairMerge_geometry {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v u' v' z : String) (hp : PairGeometry ρ u v u' v') :
    Geometry (mergeFrame f u v z) (mergeFrame q u' v' (ρ z)) e ρ := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact merge_geometry H u v z
  · have hh := merge_geometry H u v z
    dsimp only [Geometry,mergeFrame] at hh ⊢
    simpa only [mergeName_swap] using hh

theorem pairContraction_predicate {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v u' v' z : String) (hp : PairGeometry ρ u v u' v') (k : Fin n) :
    ((mergeFrame q u' v' (ρ z)).left (e k) != (mergeFrame q u' v' (ρ z)).right (e k)) =
      ((mergeFrame f u v z).left k != (mergeFrame f u v z).right k) := by
  apply Bool.eq_iff_iff.mpr
  rcases pairMerge_geometry H u v u' v' z hp k with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;>
    simp [hl,hr,ne_comm]

def pairContractionPositions {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v u' v' z : String) (hp : PairGeometry ρ u v u' v') :
    Fin (contractionKeep f u v z).length ≃ Fin (contractionKeep q u' v' (ρ z)).length :=
  filteredPositions e _ _ (pairContraction_predicate H u v u' v' z hp)

theorem pairContractionPositions_get {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v u' v' z : String) (hp : PairGeometry ρ u v u' v')
    (j : Fin (contractionKeep f u v z).length) :
    (contractionKeep q u' v' (ρ z)).get (pairContractionPositions H u v u' v' z hp j) =
      e ((contractionKeep f u v z).get j) :=
  filteredPositions_get e _ _ (pairContraction_predicate H u v u' v' z hp) j

theorem pairContraction_coeff {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v u' v' z : String) (hp : PairGeometry ρ u v u' v')
    (j : Fin (contractionKeep f u v z).length) (k : Fin n) :
    (contractionMap q u' v' (ρ z)).coeff (pairContractionPositions H u v u' v' z hp j) (e k) =
      (contractionMap f u v z).coeff j k := by
  simp only [contractionMap,linear,pairContractionPositions_get,unitRow_coeff]

theorem pairContraction_eval {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v u' v' z : String) (hp : PairGeometry ρ u v u' v')
    (x : Fin n → ℝ) (j : Fin (contractionKeep f u v z).length) :
    (contractionMap q u' v' (ρ z)).evalReal (vector e x)
      (pairContractionPositions H u v u' v' z hp j) = (contractionMap f u v z).evalReal x j := by
  simp only [contractionMap_eval,pairContractionPositions_get,vector_at]

theorem pairContraction_geometry {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (u v u' v' z : String) (hp : PairGeometry ρ u v u' v') :
    Geometry (contractionFrame f u v z) (contractionFrame q u' v' (ρ z))
      (pairContractionPositions H u v u' v' z hp) ρ := by
  intro j
  simpa only [contractionFrame,Frame.restrict,pairContractionPositions_get] using
    pairMerge_geometry H u v u' v' z hp ((contractionKeep f u v z).get j)

/-! Actual representative frame: these endpoint alternatives are EARNED. -/
variable {g h : Data}
open RawCanonicalTransport FiniteTopologyKey

theorem representative_geometry (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h)) :
    Geometry (actualFrame g) (actualFrame (representative i)) (sourceOccurrences i) (nameEquiv i) := by
  intro k
  have he := source_row_return i k
  have hm := row_endpoint_mem g (g.weighted_edges.get k) (List.get_mem _ _)
  have hl := congrArg Row.left he
  have hr := congrArg Row.right he
  change ((representative i).weighted_edges.get (sourceOccurrences i k)).left = _ at hl
  change ((representative i).weighted_edges.get (sourceOccurrences i k)).right = _ at hr
  have hnl := nameEquiv_apply i (g.weighted_edges.get k).left hm.1
  have hnr := nameEquiv_apply i (g.weighted_edges.get k).right hm.2
  change ((representative i).weighted_edges.get (sourceOccurrences i k)).left =
    min (i.map (g.weighted_edges.get k).left) (i.map (g.weighted_edges.get k).right) at hl
  change ((representative i).weighted_edges.get (sourceOccurrences i k)).right =
    max (i.map (g.weighted_edges.get k).left) (i.map (g.weighted_edges.get k).right) at hr
  rw [← hnl,← hnr] at hl hr
  rcases le_total (nameEquiv i (g.weighted_edges.get k).left)
      (nameEquiv i (g.weighted_edges.get k).right) with hh | hh
  · exact Or.inl ⟨by simpa only [min_eq_left hh] using hl,
      by simpa only [max_eq_right hh] using hr⟩
  · exact Or.inr ⟨by simpa only [min_eq_right hh] using hl,
      by simpa only [max_eq_left hh] using hr⟩

/-- Actual incident list positions, with no dependency on rational weights. -/
def incidentIndices {n : ℕ} (f : Frame n) (z : String) : List (Fin n) :=
  (List.finRange n).filter fun k => f.left k == z || f.right k == z

theorem incident_predicate {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ)
    (z : String) (k : Fin n) :
    (q.left (e k) == ρ z || q.right (e k) == ρ z) =
      (f.left k == z || f.right k == z) := by
  apply Bool.eq_iff_iff.mpr
  rcases H k with ⟨hl,hr⟩ | ⟨hl,hr⟩ <;> simp [hl,hr,or_comm]

theorem incidentIndices_mem {n : ℕ} (f : Frame n) (z : String) (k : Fin n) :
    k ∈ incidentIndices f z ↔ f.left k = z ∨ f.right k = z := by
  simp [incidentIndices]

theorem incidentIndices_perm {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ) (z : String) :
    ((incidentIndices f z).map e).Perm (incidentIndices q (ρ z)) := by
  apply (List.perm_ext_iff_of_nodup
    (((List.nodup_finRange n).filter _).map e.injective)
    ((List.nodup_finRange m).filter _)).mpr
  have he : ∀ a, e a ∈ incidentIndices q (ρ z) ↔ a ∈ incidentIndices f z := by
    intro a
    simp only [incidentIndices,List.mem_filter,List.mem_finRange,true_and,
      incident_predicate H z]
  intro k
  constructor
  · intro hk
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
    exact (he a).mpr ha
  · intro hk
    refine List.mem_map.mpr ⟨e.symm k,(he (e.symm k)).mp ?_,e.apply_symm_apply k⟩
    simpa only [Equiv.apply_symm_apply] using hk

theorem incident_rows (g : Data) (z : String) :
    GraphAcceptance.incident g z = (incidentIndices (actualFrame g) z).map g.weighted_edges.get := by
  change g.weighted_edges.filter _ = _
  conv_lhs => rw [← actualFrame_rows g]
  rw [Frame.filter_rows]
  rfl

/-- Valid source rows make their positions recoverable, independently of weights. -/
theorem source_incident_indices (vg : GraphAcceptance.Valid g)
    (z : String) (a b : Occurrence g)
    (hs : (Schema.series (g := g) z a b false).Selectors) :
    incidentIndices (actualFrame g) z = [a,b] := by
  apply (List.map_injective_iff.mpr
    ((List.Nodup.of_map _ vg.2.2.2.1).injective_get))
  simpa only [← incident_rows,List.map_cons,List.map_nil] using hs.2.2

/-- The ACTUAL target incident order is either the full image or its reversal.
No order preservation of source occurrences is assumed. -/
theorem target_incident_order (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (z : String) (a b : Occurrence g)
    (hs : (Schema.series (g := g) z a b false).Selectors) :
    ∃ r : Bool, incidentIndices (actualFrame (representative i)) (nameEquiv i z) =
      [firstIndex (sourceOccurrences i) a b r,secondIndex (sourceOccurrences i) a b r] := by
  have hp := incidentIndices_perm (representative_geometry i) z
  rw [source_incident_indices vg z a b hs] at hp
  simp only [List.map_cons,List.map_nil] at hp
  have hlen : (incidentIndices (actualFrame (representative i)) (nameEquiv i z)).length = 2 := by
    simpa only [List.length_cons,List.length_nil] using hp.length_eq.symm
  obtain ⟨c,d,hcd⟩ := List.length_eq_two.mp hlen
  rw [hcd] at hp
  rcases FreshEquivariantGenerators.pair_perm_cases hp.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨false,hcd⟩
  · exact ⟨true,hcd⟩

/-- The corresponding actual FreshAffineSchema, including the corrected branch. -/
def targetSeries (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z : String) (a b : Occurrence g) (r c : Bool) : Schema (representative i) :=
  .series (nameEquiv i z) (firstIndex (sourceOccurrences i) a b r)
    (secondIndex (sourceOccurrences i) a b r) (seriesChoice r c)

theorem targetSeries_selectors (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (vg : GraphAcceptance.Valid g) (z : String) (a b : Occurrence g) (c : Bool)
    (hs : (Schema.series (g := g) z a b c).Selectors) :
    ∃ r : Bool, (targetSeries i z a b r c).Selectors := by
  have hs0 : (Schema.series (g := g) z a b false).Selectors := hs
  obtain ⟨r,hr⟩ := target_incident_order i vg z a b hs0
  refine ⟨r,?_,?_,?_⟩
  · have hz : z ∈ support g := (GraphAcceptance.mem_nodes g z).mp
      (List.contains_iff_mem.mp hs.1)
    apply List.contains_iff_mem.mpr
    apply (GraphAcceptance.mem_nodes _ _).mpr
    rw [nameEquiv_apply i z hz]
    exact (representativeIso i).map_mem _ hz
  · have hz : z ∈ support g := (GraphAcceptance.mem_nodes g z).mp
      (List.contains_iff_mem.mp hs.1)
    have hnt : z ∉ GraphAcceptance.terminalNodes g := by
      have hh := hs.2.1
      dsimp only [GraphAcceptance.nonterminalB] at hh
      simpa only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] using hh
    have hnt' : nameEquiv i z ∉ GraphAcceptance.terminalNodes (representative i) := by
      rw [nameEquiv_apply i z hz]
      exact fun hh => hnt (((representativeIso i).terminal_iff z hz).mp hh)
    change GraphAcceptance.nonterminalB (representative i) (nameEquiv i z) = true
    dsimp only [GraphAcceptance.nonterminalB]
    simpa only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] using hnt'
  · change GraphAcceptance.incident (representative i) (nameEquiv i z) = _
    rw [incident_rows,hr]
    rfl

/-- Actual schema raw affine coefficient identity under the earned full input map. -/
theorem targetSeries_coeff (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z : String) (a b : Occurrence g) (r c : Bool)
    (j : Fin (Schema.series (g := g) z a b c).rawSize) (k : Occurrence g) :
    (targetSeries i z a b r c).rawMap.coeff
      (appendPositions (outsidePositions (representative_geometry i) z) j)
      (sourceOccurrences i k) = (Schema.series (g := g) z a b c).rawMap.coeff j k :=
  series_coeff (representative_geometry i) z a b r c j k

theorem targetSeries_eval (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z : String) (a b : Occurrence g) (r c : Bool) (x : Occurrence g → ℝ)
    (j : Fin (Schema.series (g := g) z a b c).rawSize) :
    (targetSeries i z a b r c).rawMap.evalReal (vector (sourceOccurrences i) x)
      (appendPositions (outsidePositions (representative_geometry i) z) j) =
      (Schema.series (g := g) z a b c).rawMap.evalReal x j :=
  series_eval (representative_geometry i) z a b r c x j

theorem targetSeries_branch (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z : String) (a b : Occurrence g) (r c : Bool) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (targetSeries i z a b r c).branch (vector (sourceOccurrences i) x) ↔
      Motzkin.RealSolution (Schema.series (g := g) z a b c).branch x :=
  series_branch (sourceOccurrences i) a b r c x

theorem targetSeries_geometry (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z : String) (a b : Occurrence g) (r c : Bool)
    (hs : (Schema.series (g := g) z a b c).Selectors) :
    Geometry (Schema.series (g := g) z a b c).rawFrame (targetSeries i z a b r c).rawFrame
      (appendPositions (outsidePositions (representative_geometry i) z)) (nameEquiv i) := by
  have ha := (FreshEquivariantGenerators.incident_mem g z (g.weighted_edges.get a)).mp
    (hs.2.2.symm ▸ (by simp : g.weighted_edges.get a ∈ [g.weighted_edges.get a,g.weighted_edges.get b]))
  have hb := (FreshEquivariantGenerators.incident_mem g z (g.weighted_edges.get b)).mp
    (hs.2.2.symm ▸ (by simp : g.weighted_edges.get b ∈ [g.weighted_edges.get a,g.weighted_edges.get b]))
  exact series_geometry (representative_geometry i) z a b r ha.2 hb.2

/-- Geometry retains both full output directions through the inverse bijections. -/
theorem Geometry.inverse {n m : ℕ} {f : Frame n} {q : Frame m}
    {e : Fin n ≃ Fin m} {ρ : String ≃ String} (H : Geometry f q e ρ) :
    Geometry q f e.symm ρ.symm := by
  intro k
  rcases H (e.symm k) with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · left
    constructor
    · simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using (congrArg ρ.symm hl).symm
    · simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using (congrArg ρ.symm hr).symm
  · right
    constructor
    · simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using (congrArg ρ.symm hr).symm
    · simpa only [Equiv.apply_symm_apply,Equiv.symm_apply_apply] using (congrArg ρ.symm hl).symm

theorem targetSeries_bias (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (z : String) (a b : Occurrence g) (r c : Bool)
    (j : Fin (Schema.series (g := g) z a b c).rawSize) :
    (targetSeries i z a b r c).rawMap.bias
      (appendPositions (outsidePositions (representative_geometry i) z) j) =
      (Schema.series (g := g) z a b c).rawMap.bias j := rfl

/-! ZERO-COLUMN: the target uses its actual normalized row endpoints. -/
def targetZero (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (a : Occurrence g) (z : String) : Schema (representative i) :=
  .zeroColumn (sourceOccurrences i a) (nameEquiv i z)

def zeroPositions (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (a : Occurrence g) (z : String) :
    Fin (Schema.zeroColumn (g := g) a z).rawSize ≃ Fin (targetZero i a z).rawSize :=
  pairContractionPositions (representative_geometry i)
    ((actualFrame g).left a) ((actualFrame g).right a)
    ((actualFrame (representative i)).left (sourceOccurrences i a))
    ((actualFrame (representative i)).right (sourceOccurrences i a)) z
    (representative_geometry i a)

theorem targetZero_coeff (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (a : Occurrence g) (z : String) (j : Fin (Schema.zeroColumn (g := g) a z).rawSize)
    (k : Occurrence g) :
    (targetZero i a z).rawMap.coeff (zeroPositions i a z j) (sourceOccurrences i k) =
      (Schema.zeroColumn (g := g) a z).rawMap.coeff j k :=
  pairContraction_coeff (representative_geometry i) _ _ _ _ z (representative_geometry i a) j k

theorem targetZero_bias (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (a : Occurrence g) (z : String) (j : Fin (Schema.zeroColumn (g := g) a z).rawSize) :
    (targetZero i a z).rawMap.bias (zeroPositions i a z j) =
      (Schema.zeroColumn (g := g) a z).rawMap.bias j := rfl

theorem targetZero_eval (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (a : Occurrence g) (z : String) (x : Occurrence g → ℝ)
    (j : Fin (Schema.zeroColumn (g := g) a z).rawSize) :
    (targetZero i a z).rawMap.evalReal (vector (sourceOccurrences i) x) (zeroPositions i a z j) =
      (Schema.zeroColumn (g := g) a z).rawMap.evalReal x j :=
  pairContraction_eval (representative_geometry i) _ _ _ _ z (representative_geometry i a) x j

theorem targetZero_geometry (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (a : Occurrence g) (z : String) :
    Geometry (Schema.zeroColumn (g := g) a z).rawFrame (targetZero i a z).rawFrame
      (zeroPositions i a z) (nameEquiv i) :=
  pairContraction_geometry (representative_geometry i) _ _ _ _ z (representative_geometry i a)

theorem targetZero_branch (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (a : Occurrence g) (z : String) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (targetZero i a z).branch (vector (sourceOccurrences i) x) ↔
      Motzkin.RealSolution (Schema.zeroColumn (g := g) a z).branch x := by
  simp only [Schema.branch_iff]
  rfl

/-- Ordinary source uniqueness is needed ONLY for nominal selected-signature
applicability, not for any coefficient or arbitrary-REAL identity above. -/
theorem targetZero_selectors (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (a : Occurrence g) (z : String) (hs : (Schema.zeroColumn (g := g) a z).Selectors) :
    (targetZero i a z).Selectors := by
  refine ⟨?_,nameEquiv_fresh i z hs.2⟩
  apply (FreshEquivariantGenerators.zeroColumnB_iff _ _).mpr
  have hm := row_endpoint_mem g (g.weighted_edges.get a) (List.get_mem _ _)
  have hh := (FreshEquivariantGenerators.zero_signature_transport (representativeIso i) ug
    (g.weighted_edges.get a) (List.get_mem _ _)).mp hs.1
  have hsig : FreshEquivariantGenerators.SignatureAgree (representative i)
      (nameEquiv i (g.weighted_edges.get a).left) (nameEquiv i (g.weighted_edges.get a).right) := by
    rw [nameEquiv_apply i _ hm.1,nameEquiv_apply i _ hm.2]
    exact hh
  rcases representative_geometry i a with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · change FreshEquivariantGenerators.SignatureAgree (representative i)
      ((actualFrame (representative i)).left (sourceOccurrences i a))
      ((actualFrame (representative i)).right (sourceOccurrences i a))
    rw [hl,hr]
    exact hsig
  · have hsig' : FreshEquivariantGenerators.SignatureAgree (representative i)
        (nameEquiv i (g.weighted_edges.get a).right) (nameEquiv i (g.weighted_edges.get a).left) :=
      fun R hR => (hsig R hR).symm
    change FreshEquivariantGenerators.SignatureAgree (representative i)
      ((actualFrame (representative i)).left (sourceOccurrences i a))
      ((actualFrame (representative i)).right (sourceOccurrences i a))
    rw [hl,hr]
    exact hsig'

/-! INSEPARABLE: the actual nominal selector requires the ordered target pair. -/
theorem minmax_pair (ρ : String ≃ String) (u v : String) :
    PairGeometry ρ u v (min (ρ u) (ρ v)) (max (ρ u) (ρ v)) := by
  rcases le_total (ρ u) (ρ v) with hh | hh
  · exact Or.inl ⟨min_eq_left hh,max_eq_right hh⟩
  · exact Or.inr ⟨min_eq_right hh,max_eq_left hh⟩

def targetInseparable (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v z : String) : Schema (representative i) :=
  .inseparable (min (nameEquiv i u) (nameEquiv i v))
    (max (nameEquiv i u) (nameEquiv i v)) (nameEquiv i z)

def inseparablePositions (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v z : String) :
    Fin (Schema.inseparable (g := g) u v z).rawSize ≃ Fin (targetInseparable i u v z).rawSize :=
  pairContractionPositions (representative_geometry i) u v
    (min (nameEquiv i u) (nameEquiv i v)) (max (nameEquiv i u) (nameEquiv i v)) z
    (minmax_pair (nameEquiv i) u v)

theorem targetInseparable_coeff (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v z : String) (j : Fin (Schema.inseparable (g := g) u v z).rawSize) (k : Occurrence g) :
    (targetInseparable i u v z).rawMap.coeff (inseparablePositions i u v z j) (sourceOccurrences i k) =
      (Schema.inseparable (g := g) u v z).rawMap.coeff j k :=
  pairContraction_coeff (representative_geometry i) u v _ _ z (minmax_pair (nameEquiv i) u v) j k

theorem targetInseparable_bias (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v z : String) (j : Fin (Schema.inseparable (g := g) u v z).rawSize) :
    (targetInseparable i u v z).rawMap.bias (inseparablePositions i u v z j) =
      (Schema.inseparable (g := g) u v z).rawMap.bias j := rfl

theorem targetInseparable_eval (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v z : String) (x : Occurrence g → ℝ)
    (j : Fin (Schema.inseparable (g := g) u v z).rawSize) :
    (targetInseparable i u v z).rawMap.evalReal (vector (sourceOccurrences i) x)
      (inseparablePositions i u v z j) = (Schema.inseparable (g := g) u v z).rawMap.evalReal x j :=
  pairContraction_eval (representative_geometry i) u v _ _ z (minmax_pair (nameEquiv i) u v) x j

theorem targetInseparable_geometry (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v z : String) :
    Geometry (Schema.inseparable (g := g) u v z).rawFrame (targetInseparable i u v z).rawFrame
      (inseparablePositions i u v z) (nameEquiv i) :=
  pairContraction_geometry (representative_geometry i) u v _ _ z (minmax_pair (nameEquiv i) u v)

theorem targetInseparable_branch (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (u v z : String) (x : Occurrence g → ℝ) :
    Motzkin.RealSolution (targetInseparable i u v z).branch (vector (sourceOccurrences i) x) ↔
      Motzkin.RealSolution (Schema.inseparable (g := g) u v z).branch x := by
  simp only [Schema.branch_iff]
  rfl

theorem targetInseparable_selectors (i : WeightedIso (zeroSnapshot g) (zeroSnapshot h))
    (ug : GraphAcceptance.uniqueB (GraphAcceptance.analyze g) = true)
    (u v z : String) (hs : (Schema.inseparable (g := g) u v z).Selectors) :
    (targetInseparable i u v z).Selectors := by
  refine ⟨?_,nameEquiv_fresh i z hs.2⟩
  have hh := (FreshEquivariantGenerators.inseparableB_iff g u v).mp hs.1
  change GraphAcceptance.inseparableB (representative i)
    (min (nameEquiv i u) (nameEquiv i v)) (max (nameEquiv i u) (nameEquiv i v)) = true
  rw [nameEquiv_apply i u hh.2.1,nameEquiv_apply i v hh.2.2.1]
  exact FreshEquivariantGenerators.inseparable_applicability_transport (representativeIso i) ug u v hs.1

/-! Uniform SOURCE applicability is earned for these three actual families.
The same fixed schema/output equivalence then works for EVERY independent real
vector. Normalizer transport, MODULE/DELTA/STAR assembly, runtime and whole-word
COVERAGE are separate obligations. -/
end SixBirdsQGGR.Moves.RawCanonicalIndexGeometry
