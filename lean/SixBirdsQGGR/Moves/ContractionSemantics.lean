import SixBirdsQGGR.Cuts.Graph

/-! P293 SOURCE ONLY. An active source minimum that descends through a literal
vertex quotient remains a minimum in the quotient. The edge carrier and real
capacities are unchanged: quotient loops cost zero and parallel labels remain.
No target fingerprint, target minimum or orbit law is supplied as a record field.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Contraction
open CutGraph

variable {V W E : Type*} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] [Fintype E]

def quotientGraph (G : CutGraph.Graph V E) (q : V → W) : CutGraph.Graph W E where
  source e := q (G.source e)
  target e := q (G.target e)

/-- An edge made into a quotient loop has zero cost for every target cut;
its positive capacity and edge label have not been silently deleted. -/
theorem quotient_loop_zero (G : CutGraph.Graph V E) (q : V → W) (e : E)
    (he : q (G.source e) = q (G.target e)) (T A : Finset W) (t : Cut T A) :
    incidence (quotientGraph G q) T A t e = 0 := by
  simp [incidence, quotientGraph, he]

def cutCost (G : CutGraph.Graph V E) (c : E → ℝ) {T A : Finset V} (s : Cut T A) : ℝ :=
  ∑ e, if s.val (G.source e) ≠ s.val (G.target e) then c e else 0

def IsMinimum (G : CutGraph.Graph V E) (c : E → ℝ) {T A : Finset V} (s : Cut T A) : Prop :=
  ∀ t : Cut T A, cutCost G c s ≤ cutCost G c t

def IsStrictMinimum (G : CutGraph.Graph V E) (c : E → ℝ) {T A : Finset V}
    (s : Cut T A) : Prop :=
  ∀ t : Cut T A, t ≠ s → cutCost G c s < cutCost G c t

def FiberConstant (q : V → W) (f : V → Bool) : Prop :=
  ∀ x y, q x = q y → f x = f y

theorem strict_is_minimum (G : CutGraph.Graph V E) (c : E → ℝ) {T A : Finset V}
    (s : Cut T A) (hs : IsStrictMinimum G c s) : IsMinimum G c s := by
  intro t
  by_cases h : t = s
  · simpa only [h] using (le_rfl : cutCost G c s ≤ cutCost G c s)
  · exact (hs t h).le

theorem minCut_eq_cost (G : CutGraph.Graph V E) (c : E → ℝ) {T A : Finset V}
    (s : Cut T A) (hs : IsMinimum G c s) : minCut G T A c = cutCost G c s := by
  apply le_antisymm
  · simpa only [cutCost] using minCut_le G T A c s
  · exact (le_minCut_iff G T A c _).mpr hs

/-- Terminal injectivity is exactly the compatibility needed for region images. -/
theorem region_image_membership (q : V → W) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T) (v : V) (hv : v ∈ T) :
    q v ∈ A.image q ↔ v ∈ A := by
  constructor
  · intro hm
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
    have huv : u = v := hT (hA hu) hv he
    simpa only [huv] using hu
  · intro hm
    exact Finset.mem_image.mpr ⟨v, hm, rfl⟩

def pullbackCut (q : V → W) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (t : Cut (T.image q) (A.image q)) : Cut T A :=
  ⟨fun v => t.val (q v), by
    intro v hv
    have hqv : q v ∈ T.image q := Finset.mem_image.mpr ⟨v, hv, rfl⟩
    simpa only [region_image_membership q T A hT hA v hv] using t.property (q v) hqv⟩

theorem pullback_fiber_constant (q : V → W) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (t : Cut (T.image q) (A.image q)) :
    FiberConstant q (pullbackCut q T A hT hA t).val := by
  intro x y hxy
  exact congrArg t.val hxy

def quotientSection (q : V → W) (hq : Function.Surjective q) (w : W) : V :=
  Classical.choose (hq w)

theorem quotientSection_spec (q : V → W) (hq : Function.Surjective q) (w : W) :
    q (quotientSection q hq w) = w := Classical.choose_spec (hq w)

def descendCut (q : V → W) (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hf : FiberConstant q s.val) : Cut (T.image q) (A.image q) :=
  ⟨fun w => s.val (quotientSection q hq w), by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have he : s.val (quotientSection q hq (q v)) = s.val v :=
      hf _ _ (quotientSection_spec q hq (q v))
    change s.val (quotientSection q hq (q v)) = decide (q v ∈ A.image q)
    rw [he, s.property v hv]
    simp only [region_image_membership q T A hT hA v hv]⟩

theorem pullback_descend (q : V → W) (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hf : FiberConstant q s.val) :
    pullbackCut q T A hT hA (descendCut q hq T A hT hA s hf) = s := by
  apply Subtype.ext
  funext v
  exact hf _ _ (quotientSection_spec q hq (q v))

theorem descend_pullback (q : V → W) (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (t : Cut (T.image q) (A.image q)) :
    descendCut q hq T A hT hA (pullbackCut q T A hT hA t)
      (pullback_fiber_constant q T A hT hA t) = t := by
  apply Subtype.ext
  funext w
  exact congrArg t.val (quotientSection_spec q hq w)

theorem pullback_injective (q : V → W) (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T) :
    Function.Injective (pullbackCut q T A hT hA) := by
  intro t u he
  apply Subtype.ext
  funext w
  obtain ⟨v, rfl⟩ := hq w
  exact congrArg (fun s : Cut T A => s.val v) he

/-- Literal endpoint composition preserves every pulled-back target cut cost. -/
theorem cost_pullback (G : CutGraph.Graph V E) (c : E → ℝ) (q : V → W) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (t : Cut (T.image q) (A.image q)) :
    cutCost G c (pullbackCut q T A hT hA t) = cutCost (quotientGraph G q) c t := rfl

theorem cost_descend (G : CutGraph.Graph V E) (c : E → ℝ) (q : V → W)
    (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hf : FiberConstant q s.val) :
    cutCost (quotientGraph G q) c (descendCut q hq T A hT hA s hf) = cutCost G c s := by
  rw [← cost_pullback G c q T A hT hA, pullback_descend]

/-- Restricting feasible cuts cannot lower the source minimum. -/
theorem minCut_le_quotient (G : CutGraph.Graph V E) (c : E → ℝ) (q : V → W)
    (T A : Finset V) (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T) :
    minCut G T A c ≤ minCut (quotientGraph G q) (T.image q) (A.image q) c := by
  apply (le_minCut_iff (quotientGraph G q) (T.image q) (A.image q) c _).mpr
  intro t
  have hp := minCut_le G T A c (pullbackCut q T A hT hA t)
  change minCut G T A c ≤ cutCost G c (pullbackCut q T A hT hA t) at hp
  rw [cost_pullback G c q T A hT hA t] at hp
  exact hp

/-- Central sufficient law: only the source minimum must descend. There is
no equality requirement for source cuts that do not descend. -/
theorem minCut_preserved_of_minimum_descends (G : CutGraph.Graph V E) (c : E → ℝ)
    (q : V → W) (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hs : IsMinimum G c s) (hf : FiberConstant q s.val) :
    minCut (quotientGraph G q) (T.image q) (A.image q) c = minCut G T A c := by
  apply le_antisymm
  · calc
      minCut (quotientGraph G q) (T.image q) (A.image q) c ≤
          cutCost (quotientGraph G q) c (descendCut q hq T A hT hA s hf) := by
        simpa only [cutCost] using minCut_le (quotientGraph G q) (T.image q) (A.image q)
          c (descendCut q hq T A hT hA s hf)
      _ = cutCost G c s := cost_descend G c q hq T A hT hA s hf
      _ = minCut G T A c := (minCut_eq_cost G c s hs).symm
  · exact minCut_le_quotient G c q T A hT hA

theorem strict_minimum_descends (G : CutGraph.Graph V E) (c : E → ℝ)
    (q : V → W) (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hs : IsStrictMinimum G c s) (hf : FiberConstant q s.val) :
    IsStrictMinimum (quotientGraph G q) c (descendCut q hq T A hT hA s hf) := by
  intro t hne
  have hp := pullback_descend q hq T A hT hA s hf
  have hpb : pullbackCut q T A hT hA t ≠ s := by
    intro he
    exact hne ((pullback_injective q hq T A hT hA) (he.trans hp.symm))
  rw [cost_descend, ← cost_pullback G c q T A hT hA t]
  exact hs _ hpb

theorem strict_contraction_return (G : CutGraph.Graph V E) (c : E → ℝ)
    (q : V → W) (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hs : IsStrictMinimum G c s) (hf : FiberConstant q s.val) :
    minCut (quotientGraph G q) (T.image q) (A.image q) c = minCut G T A c ∧
    IsStrictMinimum (quotientGraph G q) c (descendCut q hq T A hT hA s hf) :=
  ⟨minCut_preserved_of_minimum_descends G c q hq T A hT hA s
      (strict_is_minimum G c s hs) hf,
    strict_minimum_descends G c q hq T A hT hA s hs hf⟩

/-- The terminal region map is onto every target terminal subset, not only
those encountered in one chosen mask list. -/
def unimageRegion (q : V → W) (T : Finset V) (B : Finset W) : Finset V :=
  T.filter (fun v => q v ∈ B)

theorem image_unimageRegion (q : V → W) (T : Finset V) (B : Finset W)
    (hB : B ⊆ T.image q) : (unimageRegion q T B).image q = B := by
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact (Finset.mem_filter.mp hv).2
  · intro hw
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hB hw)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, he.symm ▸ hw⟩, he⟩

theorem unimageRegion_image (q : V → W) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T) :
    unimageRegion q T (A.image q) = A := by
  ext v
  constructor
  · intro hv
    obtain ⟨hvT, hvA⟩ := Finset.mem_filter.mp hv
    exact (region_image_membership q T A hT hA v hvT).mp hvA
  · intro hv
    exact Finset.mem_filter.mpr ⟨hA hv, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

abbrev Regions (T : Finset V) := {A : Finset V // A ⊆ T}

def regionEquiv (q : V → W) (T : Finset V) (hT : Set.InjOn q (↑T : Set V)) :
    Regions T ≃ Regions (T.image q) where
  toFun A := ⟨A.val.image q, by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_image.mpr ⟨v, A.property hv, rfl⟩⟩
  invFun B := ⟨unimageRegion q T B.val, by
    intro v hv
    exact (Finset.mem_filter.mp hv).1⟩
  left_inv A := Subtype.ext (unimageRegion_image q T A.val hT A.property)
  right_inv B := Subtype.ext (image_unimageRegion q T B.val B.property)

theorem complete_fingerprint_preserved (G : CutGraph.Graph V E) (c : E → ℝ)
    (q : V → W) (hq : Function.Surjective q) (T : Finset V)
    (hT : Set.InjOn q (↑T : Set V))
    (hactive : ∀ A : Regions T, ∃ s : Cut T A.val, IsMinimum G c s ∧ FiberConstant q s.val) :
    (fun A : Regions T => minCut (quotientGraph G q) (T.image q)
        ((regionEquiv q T hT) A).val c) =
      (fun A : Regions T => minCut G T A.val c) := by
  funext A
  obtain ⟨s, hs, hf⟩ := hactive A
  exact minCut_preserved_of_minimum_descends G c q hq T A.val hT A.property s hs hf

/-- Empty/full fingerprints are zero under nonnegative capacities, so actual
source diagnostics that enumerate only proper regions need no invented masks. -/
def emptyCut (T : Finset V) : Cut T ∅ :=
  ⟨fun _ => false, by intro v hv; simp⟩
def fullCut (T : Finset V) : Cut T T :=
  ⟨fun _ => true, by intro v hv; simp [hv]⟩

theorem cost_nonnegative (G : CutGraph.Graph V E) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e)
    {T A : Finset V} (s : Cut T A) : 0 ≤ cutCost G c s := by
  apply Finset.sum_nonneg
  intro e _
  split_ifs
  · exact hc e
  · exact le_rfl

theorem empty_minCut (G : CutGraph.Graph V E) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (T : Finset V) :
    minCut G T ∅ c = 0 := by
  have hs : IsMinimum G c (emptyCut T) := by
    intro t
    simpa [cutCost, emptyCut] using cost_nonnegative G c hc t
  simpa [cutCost, emptyCut] using minCut_eq_cost G c (emptyCut T) hs

theorem full_minCut (G : CutGraph.Graph V E) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) (T : Finset V) :
    minCut G T T c = 0 := by
  have hs : IsMinimum G c (fullCut T) := by
    intro t
    simpa [cutCost, fullCut] using cost_nonnegative G c hc t
  simpa [cutCost, fullCut] using minCut_eq_cost G c (fullCut T) hs

theorem complete_fingerprint_of_proper_active (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (q : V → W) (hq : Function.Surjective q) (T : Finset V)
    (hT : Set.InjOn q (↑T : Set V))
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, IsMinimum G c s ∧ FiberConstant q s.val) :
    ∀ A : Finset V, A ⊆ T →
      minCut (quotientGraph G q) (T.image q) (A.image q) c = minCut G T A c := by
  intro A hA
  by_cases h0 : A = ∅
  · subst A
    rw [Finset.image_empty, empty_minCut (quotientGraph G q) c hc (T.image q),
      empty_minCut G c hc T]
  by_cases hfull : A = T
  · subst A
    rw [full_minCut (quotientGraph G q) c hc (T.image q), full_minCut G c hc T]
  obtain ⟨s, hs, hf⟩ := hactive A hA h0 hfull
  exact minCut_preserved_of_minimum_descends G c q hq T A hT hA s hs hf

/-- Actual quotient by one pair: retain representative u and remove v. -/
def mergeMap (u v : V) (huv : u ≠ v) (x : V) : {w : V // w ≠ v} :=
  ⟨if x = v then u else x, by
    split_ifs with hx
    · exact huv
    · exact hx⟩

theorem mergeMap_surjective (u v : V) (huv : u ≠ v) : Function.Surjective (mergeMap u v huv) := by
  intro w
  refine ⟨w.val, ?_⟩
  apply Subtype.ext
  simp only [mergeMap, if_neg w.property]

theorem mergeMap_pair_equal (u v : V) (huv : u ≠ v) :
    mergeMap u v huv u = mergeMap u v huv v := by
  apply Subtype.ext
  simp [mergeMap, huv]

theorem mergeMap_fiber (u v : V) (huv : u ≠ v) (x y : V)
    (he : mergeMap u v huv x = mergeMap u v huv y) :
    x = y ∨ ((x = u ∨ x = v) ∧ (y = u ∨ y = v)) := by
  have hh := congrArg Subtype.val he
  change (if x = v then u else x) = (if y = v then u else y) at hh
  by_cases hx : x = v
  · by_cases hy : y = v
    · exact Or.inl (hx.trans hy.symm)
    · have huy : u = y := by simpa only [if_pos hx, if_neg hy] using hh
      exact Or.inr ⟨Or.inr hx, Or.inl huy.symm⟩
  · by_cases hy : y = v
    · have hxu : x = u := by simpa only [if_neg hx, if_pos hy] using hh
      exact Or.inr ⟨Or.inl hxu, Or.inr hy⟩
    · exact Or.inl (by simpa only [if_neg hx, if_neg hy] using hh)

theorem fiber_constant_merge_iff (u v : V) (huv : u ≠ v) (f : V → Bool) :
    FiberConstant (mergeMap u v huv) f ↔ f u = f v := by
  constructor
  · intro hf
    exact hf u v (mergeMap_pair_equal u v huv)
  · intro huvf x y he
    rcases mergeMap_fiber u v huv x y he with heq | ⟨hx, hy⟩
    · exact congrArg f heq
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact huvf
      · exact huvf.symm
      · rfl

theorem mergeMap_terminal_injective (u v : V) (huv : u ≠ v) (T : Finset V)
    (hterm : u ∉ T ∨ v ∉ T) : Set.InjOn (mergeMap u v huv) (↑T : Set V) := by
  intro x hx y hy he
  rcases mergeMap_fiber u v huv x y he with heq | ⟨hxu, hyv⟩
  · exact heq
  · rcases hterm with hu | hv
    · have hxv : x = v := hxu.resolve_left (fun h => hu (h ▸ hx))
      have hyv' : y = v := hyv.resolve_left (fun h => hu (h ▸ hy))
      exact hxv.trans hyv'.symm
    · have hxu' : x = u := hxu.resolve_right (fun h => hv (h ▸ hx))
      have hyu : y = u := hyv.resolve_right (fun h => hv (h ▸ hy))
      exact hxu'.trans hyu.symm

/-- Equal active side signatures across proper regions already rule out
identification of two distinct terminal labels. No target law is assumed. -/
theorem active_signatures_avoid_two_terminals (u v : V) (huv : u ≠ v) (T : Finset V)
    (hsig : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, s.val u = s.val v) : u ∉ T ∨ v ∉ T := by
  by_cases huT : u ∈ T
  · by_cases hvT : v ∈ T
    · exfalso
      have hA : ({u} : Finset V) ⊆ T := by
        intro x hx
        have hxu : x = u := Finset.mem_singleton.mp hx
        simpa only [hxu] using huT
      have hne : ({u} : Finset V) ≠ T := by
        intro he
        have hvu : v = u := by simpa only [← he, Finset.mem_singleton] using hvT
        exact huv hvu.symm
      obtain ⟨s, he⟩ := hsig {u} hA (Finset.singleton_nonempty u).ne_empty hne
      have hu : s.val u = true := by simpa using s.property u huT
      have hv : s.val v = false := by simpa [Ne.symm huv] using s.property v hvT
      rw [hu, hv] at he
      cases he
    · exact Or.inr hvT
  · exact Or.inl huT

/-- Source-global equal active signatures instantiate the actual pair quotient
and return the complete real fingerprint, filling empty/full at nonnegative c. -/
theorem merge_fingerprint_of_active_signatures (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (u v : V) (huv : u ≠ v) (T : Finset V)
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, IsMinimum G c s ∧ s.val u = s.val v) :
    ∀ A : Finset V, A ⊆ T →
      minCut (quotientGraph G (mergeMap u v huv)) (T.image (mergeMap u v huv))
        (A.image (mergeMap u v huv)) c = minCut G T A c := by
  have hterm := active_signatures_avoid_two_terminals u v huv T (by
    intro A hA h0 hfull
    obtain ⟨s, _, he⟩ := hactive A hA h0 hfull
    exact ⟨s, he⟩)
  apply complete_fingerprint_of_proper_active G c hc (mergeMap u v huv)
    (mergeMap_surjective u v huv) T (mergeMap_terminal_injective u v huv T hterm)
  intro A hA h0 hfull
  obtain ⟨s, hs, he⟩ := hactive A hA h0 hfull
  exact ⟨s, hs, (fiber_constant_merge_iff u v huv s.val).mpr he⟩

theorem merge_strict_return (G : CutGraph.Graph V E) (c : E → ℝ) (u v : V) (huv : u ≠ v)
    (T A : Finset V) (hterm : u ∉ T ∨ v ∉ T) (hA : A ⊆ T)
    (s : Cut T A) (hs : IsStrictMinimum G c s) (he : s.val u = s.val v) :
    minCut (quotientGraph G (mergeMap u v huv)) (T.image (mergeMap u v huv))
      (A.image (mergeMap u v huv)) c = minCut G T A c ∧
    IsStrictMinimum (quotientGraph G (mergeMap u v huv)) c
      (descendCut (mergeMap u v huv) (mergeMap_surjective u v huv) T A
        (mergeMap_terminal_injective u v huv T hterm) hA s
        ((fiber_constant_merge_iff u v huv s.val).mpr he)) :=
  strict_contraction_return G c (mergeMap u v huv) (mergeMap_surjective u v huv) T A
    (mergeMap_terminal_injective u v huv T hterm) hA s hs
    ((fiber_constant_merge_iff u v huv s.val).mpr he)

theorem incidence_zero_iff (G : CutGraph.Graph V E) (T A : Finset V) (s : Cut T A) (e : E) :
    incidence G T A s e = 0 ↔ s.val (G.source e) = s.val (G.target e) := by
  by_cases he : s.val (G.source e) = s.val (G.target e)
  · simp [incidence, he]
  · simp [incidence, he]

theorem merge_fingerprint_of_zero_active_column (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (e : E) (hne : G.source e ≠ G.target e) (T : Finset V)
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, IsMinimum G c s ∧ incidence G T A s e = 0) :
    ∀ A : Finset V, A ⊆ T →
      minCut (quotientGraph G (mergeMap (G.source e) (G.target e) hne))
        (T.image (mergeMap (G.source e) (G.target e) hne))
        (A.image (mergeMap (G.source e) (G.target e) hne)) c = minCut G T A c := by
  apply merge_fingerprint_of_active_signatures G c hc (G.source e) (G.target e) hne T
  intro A hA h0 hfull
  obtain ⟨s, hs, hz⟩ := hactive A hA h0 hfull
  exact ⟨s, hs, (incidence_zero_iff G T A s e).mp hz⟩

/-- Two independent applicability controls: terminal collisions are unlawful;
a lawful nonterminal merge can still fail the active-descent hypothesis. -/
theorem opposite_terminals_not_injective :
    ¬ Set.InjOn (fun _ : Fin 2 => (0 : Fin 1)) (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) := by
  intro h
  have he : (0 : Fin 2) = 1 := h
    (by simp : (0 : Fin 2) ∈ (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)))
    (by simp : (1 : Fin 2) ∈ (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2))) rfl
  norm_num at he

def controlTerminals : Finset (Fin 3) := {0, 1}
def controlSpin (x : Fin 3) : Bool := decide (x = 0)

theorem lawful_merge_different_sides :
    Set.InjOn (mergeMap (0 : Fin 3) 2 (by decide)) (↑controlTerminals : Set (Fin 3)) ∧
    ¬ FiberConstant (mergeMap (0 : Fin 3) 2 (by decide)) controlSpin := by
  constructor
  · apply mergeMap_terminal_injective
    right
    decide +kernel
  · intro hf
    have he := hf 0 2 (mergeMap_pair_equal (0 : Fin 3) 2 (by decide))
    change true = false at he
    cases he


/-- A positive weighted path gives a genuinely active source cut whose sides
are destroyed by a terminal-lawful contraction of vertices0 and2. -/
def controlGraph : CutGraph.Graph (Fin 3) (Fin 2) where
  source := ![0, 2]
  target := ![2, 1]
def controlCapacity : Fin 2 → ℝ := ![1, 2]
def controlRegion : Finset (Fin 3) := {0}
def controlCut : Cut controlTerminals controlRegion :=
  ⟨controlSpin, by
    intro v hv
    simp only [controlTerminals, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [controlSpin, controlRegion]⟩

theorem control_capacities_positive : ∀ e, 0 < controlCapacity e := by
  intro e
  fin_cases e <;> norm_num [controlCapacity]

theorem control_cut_strict : IsStrictMinimum controlGraph controlCapacity controlCut := by
  intro s hne
  have h0 : s.val 0 = true := by
    simpa [controlRegion] using s.property 0 (by simp [controlTerminals])
  have h1 : s.val 1 = false := by
    simpa [controlRegion] using s.property 1 (by simp [controlTerminals])
  have h2 : s.val 2 = true := by
    cases he : s.val 2
    · exfalso
      apply hne
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [controlCut, controlSpin, h0, h1, he]
    · rfl
  have hcontrol : controlSpin = ![true, false, false] := by
    funext i
    fin_cases i <;> decide +kernel
  have hcontrol2 : (![true, false, false] : Fin 3 → Bool) 2 = false := rfl
  norm_num [cutCost, controlGraph, controlCapacity, controlCut, hcontrol, hcontrol2,
    Fin.sum_univ_succ, h0, h1, h2]

theorem lawful_merge_loses_active_descent :
    IsStrictMinimum controlGraph controlCapacity controlCut ∧
    Set.InjOn (mergeMap (0 : Fin 3) 2 (by decide)) (↑controlTerminals : Set (Fin 3)) ∧
    ¬ FiberConstant (mergeMap (0 : Fin 3) 2 (by decide)) controlCut.val :=
  ⟨control_cut_strict, lawful_merge_different_sides.1, lawful_merge_different_sides.2⟩

end SixBirdsQGGR.Contraction
