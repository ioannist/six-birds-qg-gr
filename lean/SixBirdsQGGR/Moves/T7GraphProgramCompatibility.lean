import SixBirdsQGGR.Cuts.Graph
import Mathlib.Data.String.Basic
import SixBirdsQGGR.Certificates.JsonScalar
import Mathlib.Data.List.Nodup
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange

/-!
P4119 NEW SCIENTIFIC COMPATIBILITY OWNER -- SOURCE ONLY, UNCOMPILED.
Intended module: SixBirdsQGGR.Moves.T7GraphProgramCompatibility.

This is a genuinely new owner of the literal scientific source bodies listed
below. It is NOT any historical ContractionSemantics, CanonicalEdges or
ProgramContraction object, replacement object identity, or acceptance receipt.
The original scientific namespaces and all statement/proof text are retained.
Only leading imports are hoisted; the absent providers are internal earlier
segments. Named SECTIONS below are scope isolation, not namespace renaming.
Original EOF-implicit noncomputable sections are closed explicitly at segment
boundaries, so Classical/scoped settings cannot contaminate the codec's
executable definitions. Original comments inside segments are historical source
comments; this header and PROVENANCE.json state this new owner's current grade.

No old object is copied or rebuilt. No axioms, sorry, native_decide or new
resource overrides are introduced. Root owns the eventual genuine kernel,
export/type/axiom and joint-consumption checks. Preserve all original full
codec/fresh-contraction and independent triangle/star generator domains.
-/

/- P4119 BEGIN exact body: lean/SixBirdsQGGR/Moves/ContractionSemantics.lean
   SHA256 4612ff90e5e246df174e50fada98aaf45c872865f73cd6276204010859b1bd23 -/
section P4119_Contraction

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

end -- P4119: original EOF-implicit noncomputable section
end P4119_Contraction
/- P4119 END exact body: Contraction -/

/- P4119 BEGIN exact body: lean/SixBirdsQGGR/Moves/CanonicalEdges.lean
   SHA256 a1b83edf466963fc0a3dfc223c0fc24b72dd37a8ce52c884eb59bbdb3d37b68d -/
section P4119_CanonicalEdges

/-! P305 SOURCE ONLY. Canonical simple edges on the SAME finite vertex carrier.
Each present unordered nonloop endpoint pair occurs once. Its real capacity is
an actual sum of every old occurrence in both orientations. No preservation
claim is an input field. The arbitrary-real cost law does not delete nonpositive
sums. For positive old capacities every target sum is positive, so the Python
make_graph positive-sum filter is inactive. Node coverage under a strict legal
minimum addresses Graph.nodes dropping isolated nonterminal vertices.
No compiler, axioms audit or original T7.GENERATORS completion is claimed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Moves.CanonicalEdges
open CutGraph

section Ordered
variable {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]

/-- Orientation-free sorted endpoint key; a loop has a diagonal key. -/
def key (G : CutGraph.Graph V E) (e : E) : V × V :=
  (min (G.source e) (G.target e), max (G.source e) (G.target e))

/-- Actual present, sorted, nonloop pairs, rather than retained old labels. -/
def Edge (G : CutGraph.Graph V E) :=
  {p : V × V // p.1 < p.2 ∧ ∃ e : E, key G e = p}

instance edgeFintype (G : CutGraph.Graph V E) : Fintype (Edge G) := by
  classical
  unfold Edge
  infer_instance

def graph (G : CutGraph.Graph V E) : CutGraph.Graph V (Edge G) where
  source p := p.val.1
  target p := p.val.2

/-- All old occurrences in this fiber, including reversed orientations. -/
def capacity (G : CutGraph.Graph V E) (c : E → ℝ) (p : Edge G) : ℝ :=
  ∑ e, if key G e = p.val then c e else 0

def edgeOf (G : CutGraph.Graph V E) (e : E) (he : G.source e ≠ G.target e) : Edge G :=
  ⟨key G e, (min_lt_max.mpr he), ⟨e, rfl⟩⟩

theorem key_endpoints (G : CutGraph.Graph V E) (e : E) :
    ((key G e).1 = G.source e ∧ (key G e).2 = G.target e) ∨
    ((key G e).1 = G.target e ∧ (key G e).2 = G.source e) := by
  rcases le_total (G.source e) (G.target e) with h | h
  · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
  · exact Or.inr ⟨min_eq_right h, max_eq_left h⟩

theorem key_reverse (u v : V) : (min u v, max u v) = (min v u, max v u) := by
  simp only [min_comm, max_comm]

theorem key_strict_iff (G : CutGraph.Graph V E) (e : E) :
    (key G e).1 < (key G e).2 ↔ G.source e ≠ G.target e := min_lt_max

theorem graph_no_loops (G : CutGraph.Graph V E) (p : Edge G) :
    (graph G).source p ≠ (graph G).target p := ne_of_lt p.property.1

theorem graph_pair_injective (G : CutGraph.Graph V E) :
    Function.Injective (fun p : Edge G => ((graph G).source p, (graph G).target p)) := by
  intro p q h
  exact Subtype.ext h

theorem fiber_nonempty (G : CutGraph.Graph V E) (p : Edge G) :
    ∃ e : E, key G e = p.val := p.property.2

theorem loop_key_ne (G : CutGraph.Graph V E) (e : E)
    (he : G.source e = G.target e) (p : Edge G) : key G e ≠ p.val := by
  intro h
  have hd : (key G e).1 = (key G e).2 := by simp [key, he]
  have hp : p.val.1 = p.val.2 := by simpa only [h] using hd
  exact (ne_of_lt p.property.1) hp

/-- Strict positivity is derived from an actual nonempty occurrence fiber. -/
theorem capacity_pos (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (p : Edge G) : 0 < capacity G c p := by
  classical
  unfold capacity
  apply Finset.sum_pos'
  · intro e _
    split_ifs
    · exact (hc e).le
    · exact le_rfl
  · obtain ⟨e, he⟩ := fiber_nonempty G p
    refine ⟨e, Finset.mem_univ e, ?_⟩
    simpa [he] using hc e

/-- Literal positive-sum filtering performed after grouping in make_graph. -/
def positivePairs (G : CutGraph.Graph V E) (c : E → ℝ) : Finset (Edge G) := by
  classical
  exact Finset.univ.filter (fun p => 0 < capacity G c p)

theorem positivePairs_eq_univ (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) : positivePairs G c = Finset.univ := by
  classical
  ext p
  simp only [positivePairs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact capacity_pos G c hc p

/-- Literal assignment cost; all assignments are allowed at this stage. -/
def cutCost (G : CutGraph.Graph V E) (c : E → ℝ) (s : V → Bool) : ℝ :=
  ∑ e, if s (G.source e) ≠ s (G.target e) then c e else 0

theorem key_cost (G : CutGraph.Graph V E) (e : E) (s : V → Bool) (r : ℝ) :
    (if s (key G e).1 ≠ s (key G e).2 then r else 0) =
      if s (G.source e) ≠ s (G.target e) then r else 0 := by
  rcases key_endpoints G e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    simp only [ne_comm]

/-- Each old occurrence contributes to exactly one canonical edge, or is a loop
and contributes zero. This is a derived finite reindexing identity. -/
theorem occurrence_cost (G : CutGraph.Graph V E) (c : E → ℝ) (s : V → Bool) (e : E) :
    (∑ p : Edge G, if s p.val.1 ≠ s p.val.2 then
      (if key G e = p.val then c e else 0) else 0) =
      if s (G.source e) ≠ s (G.target e) then c e else 0 := by
  classical
  by_cases he : G.source e = G.target e
  · have hz : (∑ p : Edge G, if s p.val.1 ≠ s p.val.2 then
        (if key G e = p.val then c e else 0) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      simp only [if_neg (loop_key_ne G e he p), ite_self]
    rw [hz]
    simp [he]
  · let p : Edge G := edgeOf G e he
    calc
      (∑ q : Edge G, if s q.val.1 ≠ s q.val.2 then
          (if key G e = q.val then c e else 0) else 0) =
          (if s p.val.1 ≠ s p.val.2 then
            (if key G e = p.val then c e else 0) else 0) := by
        apply Fintype.sum_eq_single p
        intro q hq
        have hk : key G e ≠ q.val := by
          intro h
          apply hq
          apply Subtype.ext
          exact h.symm
        simp only [if_neg hk, ite_self]
      _ = if s (G.source e) ≠ s (G.target e) then c e else 0 := by
        simpa [p, edgeOf] using key_cost G e s (c e)

/-- Main return: exact real cost equality for EVERY assignment on the same V.
No capacity-sign, terminal, active-minimum or preservation premise is used. -/
theorem cutCost_eq (G : CutGraph.Graph V E) (c : E → ℝ) (s : V → Bool) :
    cutCost (graph G) (capacity G c) s = cutCost G c s := by
  classical
  unfold cutCost graph capacity
  calc
    (∑ p : Edge G, if s p.val.1 ≠ s p.val.2 then
        (∑ e, if key G e = p.val then c e else 0) else 0) =
        ∑ p : Edge G, ∑ e : E, if s p.val.1 ≠ s p.val.2 then
          (if key G e = p.val then c e else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : s p.val.1 ≠ s p.val.2 <;> simp [h]
    _ = ∑ e : E, ∑ p : Edge G, if s p.val.1 ≠ s p.val.2 then
          (if key G e = p.val then c e else 0) else 0 := Finset.sum_comm
    _ = ∑ e : E, if s (G.source e) ≠ s (G.target e) then c e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      exact occurrence_cost G c s e

theorem actual_cost (G : CutGraph.Graph V E) (c : E → ℝ)
    (T A : Finset V) (s : Cut T A) :
    FiniteCuts.cost (incidence G T A s) c = cutCost G c s.val := by
  classical
  simp only [FiniteCuts.cost_apply, incidence, cutCost, ite_mul, one_mul, zero_mul]

theorem compatible_cost_eq (G : CutGraph.Graph V E) (c : E → ℝ)
    (T A : Finset V) (s : Cut T A) :
    FiniteCuts.cost (incidence (graph G) T A s) (capacity G c) =
      FiniteCuts.cost (incidence G T A s) c := by
  rw [actual_cost, actual_cost, cutCost_eq]

/-- Actual CutGraph minimum, including empty/full T and A, all signed real c. -/
theorem minCut_eq (G : CutGraph.Graph V E) (c : E → ℝ) (T A : Finset V) :
    minCut (graph G) T A (capacity G c) = minCut G T A c := by
  classical
  unfold CutGraph.minCut FiniteCuts.value
  apply congrArg (fun f : Cut T A → ℝ => Finset.univ.inf' Finset.univ_nonempty f)
  funext s
  exact compatible_cost_eq G c T A s

def IsMinimum (G : CutGraph.Graph V E) (c : E → ℝ) {T A : Finset V} (s : Cut T A) : Prop :=
  ∀ t : Cut T A, cutCost G c s.val ≤ cutCost G c t.val

def IsStrictMinimum (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) : Prop :=
  ∀ t : Cut T A, t ≠ s → cutCost G c s.val < cutCost G c t.val

def IsUniqueMinimum (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) : Prop :=
  IsMinimum G c s ∧ ∀ t : Cut T A, cutCost G c t.val = cutCost G c s.val → t = s

theorem minimum_iff (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    IsMinimum (graph G) (capacity G c) s ↔ IsMinimum G c s := by
  unfold IsMinimum
  simp only [cutCost_eq]

theorem strict_minimum_iff (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    IsStrictMinimum (graph G) (capacity G c) s ↔ IsStrictMinimum G c s := by
  unfold IsStrictMinimum
  simp only [cutCost_eq]

theorem unique_minimum_iff (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    IsUniqueMinimum (graph G) (capacity G c) s ↔ IsUniqueMinimum G c s := by
  unfold IsUniqueMinimum
  rw [minimum_iff]
  simp only [cutCost_eq]

theorem strict_minimum_chamber (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    c ∈ FiniteCuts.chamber (incidence G T A) s ↔ IsStrictMinimum G c s := by
  unfold FiniteCuts.chamber IsStrictMinimum
  simp only [Set.mem_setOf_eq, actual_cost]

theorem chamber_iff (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) :
    capacity G c ∈ FiniteCuts.chamber (incidence (graph G) T A) s ↔
      c ∈ FiniteCuts.chamber (incidence G T A) s := by
  rw [strict_minimum_chamber, strict_minimum_chamber, strict_minimum_iff]

/-- All regions are retained; there is no proper-region-only restriction. -/
theorem complete_fingerprint (G : CutGraph.Graph V E) (c : E → ℝ) (T : Finset V) :
    (fun A : Finset V => minCut (graph G) T A (capacity G c)) =
      fun A : Finset V => minCut G T A c := by
  funext A
  exact minCut_eq G c T A

/-- A nonterminal bit may be flipped without changing any terminal condition. -/
def flipCut {T A : Finset V} (s : Cut T A) (v : V) (hv : v ∉ T) : Cut T A :=
  ⟨fun w => if w = v then !(s.val w) else s.val w, by
    intro w hw
    have h : w ≠ v := by intro h; subst w; exact hv hw
    simp only [if_neg h]
    exact s.property w hw⟩

theorem flipCut_ne {T A : Finset V} (s : Cut T A) (v : V) (hv : v ∉ T) :
    flipCut s v hv ≠ s := by
  intro h
  have he := congrArg (fun t : Cut T A => t.val v) h
  cases hb : s.val v <;> simp [flipCut, hb] at he

theorem isolated_flip_cost (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) (v : V) (hv : v ∉ T)
    (hn : ∀ e, G.source e ≠ G.target e → G.source e ≠ v ∧ G.target e ≠ v) :
    cutCost G c (flipCut s v hv).val = cutCost G c s.val := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : G.source e = G.target e
  · simp [he]
  · obtain ⟨h1, h2⟩ := hn e he
    simp only [flipCut, if_neg h1, if_neg h2]

/-- PRIMARY's constructive vertex-carrier return: a strict legal minimizer
excludes every isolated nonterminal, even if that vertex has loops. -/
theorem strict_vertex_coverage (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) (hs : IsStrictMinimum G c s) (v : V) :
    v ∈ T ∨ ∃ e : E, G.source e ≠ G.target e ∧ (G.source e = v ∨ G.target e = v) := by
  classical
  by_cases hv : v ∈ T
  · exact Or.inl hv
  · right
    by_contra h
    have hn : ∀ e, G.source e ≠ G.target e → G.source e ≠ v ∧ G.target e ≠ v := by
      intro e he
      exact ⟨fun h1 => h ⟨e, he, Or.inl h1⟩, fun h2 => h ⟨e, he, Or.inr h2⟩⟩
    have hlt := hs (flipCut s v hv) (flipCut_ne s v hv)
    rw [isolated_flip_cost G c s v hv hn] at hlt
    exact (lt_irrefl _) hlt

theorem nonloop_incident_iff (G : CutGraph.Graph V E) (v : V) :
    (∃ e : E, G.source e ≠ G.target e ∧ (G.source e = v ∨ G.target e = v)) ↔
      ∃ p : Edge G, (graph G).source p = v ∨ (graph G).target p = v := by
  constructor
  · rintro ⟨e, he, hv⟩
    refine ⟨edgeOf G e he, ?_⟩
    change (key G e).1 = v ∨ (key G e).2 = v
    rcases key_endpoints G e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa only [h1, h2] using hv
    · simpa only [h1, h2, or_comm] using hv
  · rintro ⟨p, hv⟩
    obtain ⟨e, he⟩ := p.property.2
    have hn : G.source e ≠ G.target e := (key_strict_iff G e).mp (by rw [he]; exact p.property.1)
    refine ⟨e, hn, ?_⟩
    change p.val.1 = v ∨ p.val.2 = v at hv
    rw [← he] at hv
    rcases key_endpoints G e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa only [h1, h2] using hv
    · simpa only [h1, h2, or_comm] using hv

/-- Semantic counterpart of Python Graph.nodes: boundary vertices plus endpoints
of present canonical nonloop edges. The order of its list is irrelevant here. -/
def programNodes (G : CutGraph.Graph V E) (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∈ T ∨
    ∃ p : Edge G, (graph G).source p = v ∨ (graph G).target p = v)

theorem programNodes_eq_univ_of_strict (G : CutGraph.Graph V E) (c : E → ℝ)
    {T A : Finset V} (s : Cut T A) (hs : IsStrictMinimum G c s) :
    programNodes G T = Finset.univ := by
  classical
  ext v
  simp only [programNodes, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases strict_vertex_coverage G c s hs v with hv | hv
  · exact Or.inl hv
  · exact Or.inr ((nonloop_incident_iff G v).mp hv)

/-- Positive-capacity Python filtering and its node reconstruction are both
inactive under derived positivity and one actual strict legal minimizer. -/
theorem positive_program_return (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) {T A : Finset V} (s : Cut T A)
    (hs : IsStrictMinimum G c s) :
    (∀ p : Edge G, 0 < capacity G c p) ∧ programNodes G T = Finset.univ ∧
      IsStrictMinimum (graph G) (capacity G c) s ∧
      (∀ B : Finset V, minCut (graph G) T B (capacity G c) = minCut G T B c) := by
  exact ⟨capacity_pos G c hc, programNodes_eq_univ_of_strict G c s hs,
    (strict_minimum_iff G c s).mpr hs, fun B => minCut_eq G c T B⟩
end Ordered

/-- Every finite vertex type can be ordered explicitly; no order is assumed
from external graph data and the empty vertex type is included. -/
def finiteOrder (V : Type*) [Fintype V] : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

theorem minCut_eq_finite_order {V E : Type*} [Fintype V] [Fintype E]
    (G : CutGraph.Graph V E) (c : E → ℝ) (T A : Finset V) :
    letI : LinearOrder V := finiteOrder V
    minCut (graph G) T A (capacity G c) = minCut G T A c := by
  letI : LinearOrder V := finiteOrder V
  exact minCut_eq G c T A

section Fixture
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def fixtureGraph : CutGraph.Graph (Fin 2) (Fin 3) where
  source := ![0, 0, 1]
  target := ![0, 1, 0]

def fixtureCapacity : Fin 3 → ℝ := ![3, 2, 1]

def fixtureEdge : Edge fixtureGraph :=
  ⟨(0, 1), by decide, ⟨1, by norm_num [key, fixtureGraph]⟩⟩

theorem fixture_capacity_positive : ∀ e, 0 < fixtureCapacity e := by
  intro e
  fin_cases e <;> norm_num [fixtureCapacity]

theorem fixture_edge_unique (p : Edge fixtureGraph) : p = fixtureEdge := by
  obtain ⟨e, he⟩ := p.property.2
  fin_cases e
  · have hp := p.property.1
    rw [← he] at hp
    norm_num [key, fixtureGraph] at hp
  · apply Subtype.ext
    norm_num [key, fixtureGraph, fixtureEdge] at he ⊢
    exact he.symm
  · apply Subtype.ext
    norm_num [key, fixtureGraph, fixtureEdge] at he ⊢
    exact he.symm

def fixtureEdgeEquiv : Edge fixtureGraph ≃ Fin 1 where
  toFun _ := 0
  invFun _ := fixtureEdge
  left_inv p := (fixture_edge_unique p).symm
  right_inv i := by fin_cases i; rfl

theorem fixture_counts : Fintype.card (Fin 3) = 3 ∧ Fintype.card (Edge fixtureGraph) = 1 := by
  refine ⟨Fintype.card_fin 3, ?_⟩
  simpa only [Fintype.card_fin] using Fintype.card_congr fixtureEdgeEquiv

theorem fixture_capacity_sum : capacity fixtureGraph fixtureCapacity fixtureEdge = 3 := by
  norm_num [capacity, Fin.sum_univ_succ, fixtureGraph, fixtureCapacity, fixtureEdge, key]

/-- The capacity3 loop vanishes; the two opposite occurrences contribute2+1. -/
theorem fixture_cost (s : Fin 2 → Bool) :
    cutCost (graph fixtureGraph) (capacity fixtureGraph fixtureCapacity) s =
      if s 0 ≠ s 1 then 3 else 0 := by
  rw [cutCost_eq]
  by_cases h : s 0 = s 1
  · norm_num [cutCost, Fin.sum_univ_succ, fixtureGraph, fixtureCapacity, h]
  · norm_num [cutCost, Fin.sum_univ_succ, fixtureGraph, fixtureCapacity, h, Ne.symm h]
end Fixture
end SixBirdsQGGR.Moves.CanonicalEdges

end -- P4119: original EOF-implicit noncomputable section
end P4119_CanonicalEdges
/- P4119 END exact body: CanonicalEdges -/

/- P4119 BEGIN exact body: lean/SixBirdsQGGR/Moves/ProgramContraction.lean
   SHA256 46ac87e9d11abf3887625ba9128e056cf061b75242d95f296eb830c2b553c704 -/
section P4119_ProgramContraction

/-! P340 SOURCE ONLY: compose the source-global contraction theorem with
actual nonloop-pair aggregation. Neither provider is rebuilt here. P293 has
checked evidence; P305 and this adapter still require elaboration and audits.
The target has a NEW canonical edge carrier, not the old edge labels.
String/JSON decoding and the complete source move repertoire remain separate.
-/
noncomputable section
namespace SixBirdsQGGR.Moves.ProgramContraction
open CutGraph

variable {V W E : Type*} [Fintype V] [LinearOrder V]
  [Fintype W] [LinearOrder W] [Fintype E]

/-- Apply the vertex quotient, remove its loops, and aggregate every old
occurrence with the same unordered pair, including reversed orientations. -/
def graph (G : CutGraph.Graph V E) (q : V → W) :
    CutGraph.Graph W (CanonicalEdges.Edge (Contraction.quotientGraph G q)) :=
  CanonicalEdges.graph (Contraction.quotientGraph G q)

/-- The new capacity is the full sum over the original occurrence fiber. -/
def capacity (G : CutGraph.Graph V E) (q : V → W) (c : E → ℝ) :
    CanonicalEdges.Edge (Contraction.quotientGraph G q) → ℝ :=
  CanonicalEdges.capacity (Contraction.quotientGraph G q) c

/-- Every target assignment has the exact quotient cost, for arbitrary signed
real capacities. Deleting nonpositive sums is not part of this statement. -/
theorem target_cost (G : CutGraph.Graph V E) (q : V → W) (c : E → ℝ)
    (T A : Finset W) (t : Cut T A) :
    Contraction.cutCost (graph G q) (capacity G q c) t =
      Contraction.cutCost (Contraction.quotientGraph G q) c t := by
  change CanonicalEdges.cutCost (CanonicalEdges.graph (Contraction.quotientGraph G q))
      (CanonicalEdges.capacity (Contraction.quotientGraph G q) c) t.val =
    CanonicalEdges.cutCost (Contraction.quotientGraph G q) c t.val
  exact CanonicalEdges.cutCost_eq (Contraction.quotientGraph G q) c t.val

/-- Strictness survives the canonical edge-carrier change because every
assignment cost is equal; no new uniqueness assumption is introduced. -/
theorem target_strict_iff (G : CutGraph.Graph V E) (q : V → W) (c : E → ℝ)
    {T A : Finset W} (t : Cut T A) :
    Contraction.IsStrictMinimum (graph G q) (capacity G q c) t ↔
      Contraction.IsStrictMinimum (Contraction.quotientGraph G q) c t := by
  change CanonicalEdges.IsStrictMinimum (CanonicalEdges.graph (Contraction.quotientGraph G q))
      (CanonicalEdges.capacity (Contraction.quotientGraph G q) c) t ↔
    CanonicalEdges.IsStrictMinimum (Contraction.quotientGraph G q) c t
  exact CanonicalEdges.strict_minimum_iff (Contraction.quotientGraph G q) c t

/-- Source-global minimum descent followed by actual canonicalization.
The minimum and fiber-constancy inputs refer to the source, not a selected
subfamily of source assignments or an assumed preservation conclusion. -/
theorem minCut_of_minimum_descends (G : CutGraph.Graph V E) (c : E → ℝ)
    (q : V → W) (hq : Function.Surjective q) (T A : Finset V)
    (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hs : Contraction.IsMinimum G c s) (hf : Contraction.FiberConstant q s.val) :
    minCut (graph G q) (T.image q) (A.image q) (capacity G q c) =
      minCut G T A c := by
  exact (CanonicalEdges.minCut_eq (Contraction.quotientGraph G q) c (T.image q) (A.image q)).trans
    (Contraction.minCut_preserved_of_minimum_descends G c q hq T A hT hA s hs hf)

/-- The complete strict return also pays the program's two representation
conditions: positive-sum filtering keeps every canonical edge and rebuilding
nodes from terminals and nonloop endpoints keeps every quotient vertex. -/
theorem strict_program_return (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 < c e) (q : V → W) (hq : Function.Surjective q)
    (T A : Finset V) (hT : Set.InjOn q (↑T : Set V)) (hA : A ⊆ T)
    (s : Cut T A) (hs : Contraction.IsStrictMinimum G c s) (hf : Contraction.FiberConstant q s.val) :
    minCut (graph G q) (T.image q) (A.image q) (capacity G q c) =
        minCut G T A c ∧
      Contraction.IsStrictMinimum (graph G q) (capacity G q c)
        (Contraction.descendCut q hq T A hT hA s hf) ∧
      (∀ p, 0 < capacity G q c p) ∧
      CanonicalEdges.programNodes (Contraction.quotientGraph G q) (T.image q) = Finset.univ ∧
      CanonicalEdges.positivePairs (Contraction.quotientGraph G q) c = Finset.univ := by
  have hdesc := Contraction.strict_contraction_return G c q hq T A hT hA s hs hf
  have hstrict : CanonicalEdges.IsStrictMinimum (Contraction.quotientGraph G q) c
      (Contraction.descendCut q hq T A hT hA s hf) := hdesc.2
  exact ⟨minCut_of_minimum_descends G c q hq T A hT hA s
      (Contraction.strict_is_minimum G c s hs) hf,
    (target_strict_iff G q c _).mpr hdesc.2,
    CanonicalEdges.capacity_pos (Contraction.quotientGraph G q) c hc,
    CanonicalEdges.programNodes_eq_univ_of_strict (Contraction.quotientGraph G q) c _ hstrict,
    CanonicalEdges.positivePairs_eq_univ (Contraction.quotientGraph G q) c hc⟩

/-- Proper-region active data supplies EVERY terminal region. Nonnegative
capacities fill empty/full with zero rather than omitting those regions. -/
theorem complete_fingerprint_of_proper_active (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (q : V → W) (hq : Function.Surjective q)
    (T : Finset V) (hT : Set.InjOn q (↑T : Set V))
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, Contraction.IsMinimum G c s ∧ Contraction.FiberConstant q s.val) :
    ∀ A : Finset V, A ⊆ T →
      minCut (graph G q) (T.image q) (A.image q) (capacity G q c) =
        minCut G T A c := by
  intro A hA
  exact (CanonicalEdges.minCut_eq (Contraction.quotientGraph G q) c (T.image q) (A.image q)).trans
    (Contraction.complete_fingerprint_of_proper_active G c hc q hq T hT hactive A hA)

/-- Region images cover every target terminal subset. Thus the all-region
return above cannot hide a missing target query behind an image restriction. -/
theorem every_target_region (q : V → W) (T : Finset V)
    (B : Finset W) (hB : B ⊆ T.image q) :
    ∃ A : Finset V, A ⊆ T ∧ A.image q = B := by
  refine ⟨Contraction.unimageRegion q T B, ?_, Contraction.image_unimageRegion q T B hB⟩
  intro v hv
  exact (Finset.mem_filter.mp hv).1

/-- The actual two-vertex quotient uses active equal signatures; lawful
terminal injectivity is derived by P293 rather than supplied independently. -/
theorem merge_fingerprint_of_active_signatures (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (u v : V) (huv : u ≠ v) (T : Finset V)
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, Contraction.IsMinimum G c s ∧ s.val u = s.val v) :
    ∀ A : Finset V, A ⊆ T →
      minCut (graph G (Contraction.mergeMap u v huv)) (T.image (Contraction.mergeMap u v huv))
          (A.image (Contraction.mergeMap u v huv)) (capacity G (Contraction.mergeMap u v huv) c) =
        minCut G T A c := by
  intro A hA
  exact (CanonicalEdges.minCut_eq (Contraction.quotientGraph G (Contraction.mergeMap u v huv)) c
      (T.image (Contraction.mergeMap u v huv)) (A.image (Contraction.mergeMap u v huv))).trans
    (Contraction.merge_fingerprint_of_active_signatures G c hc u v huv T hactive A hA)

/-- A zero active incidence column is the sufficient contraction criterion
used by the source program. It now returns after loop removal and aggregation. -/
theorem merge_fingerprint_of_zero_active_column (G : CutGraph.Graph V E) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (e : E) (hne : G.source e ≠ G.target e) (T : Finset V)
    (hactive : ∀ A : Finset V, A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, Contraction.IsMinimum G c s ∧ incidence G T A s e = 0) :
    ∀ A : Finset V, A ⊆ T →
      minCut (graph G (Contraction.mergeMap (G.source e) (G.target e) hne))
          (T.image (Contraction.mergeMap (G.source e) (G.target e) hne))
          (A.image (Contraction.mergeMap (G.source e) (G.target e) hne))
          (capacity G (Contraction.mergeMap (G.source e) (G.target e) hne) c) =
        minCut G T A c := by
  intro A hA
  exact (CanonicalEdges.minCut_eq
      (Contraction.quotientGraph G (Contraction.mergeMap (G.source e) (G.target e) hne)) c
      (T.image (Contraction.mergeMap (G.source e) (G.target e) hne))
      (A.image (Contraction.mergeMap (G.source e) (G.target e) hne))).trans
    (Contraction.merge_fingerprint_of_zero_active_column G c hc e hne T hactive A hA)

end SixBirdsQGGR.Moves.ProgramContraction

end -- P4119: original EOF-implicit noncomputable section
end P4119_ProgramContraction
/- P4119 END exact body: ProgramContraction -/

/- P4119 BEGIN exact body: archived-development-record
   SHA256 70094d3dc1fbe09e2fab00554a2c3cd4d21e1d7d2026fb39c5551ba6aeac9251 -/
section P4119_FreshEncoding

/-! P437 SOURCE ONLY. Universal Lean-String fresh-name encoding of the actual
P365 pair contraction. Entire old finite support, not a reserved alphabet.
Freshness and quotient encoding do not assume or imply minimum preservation.
The latter is composed only with an explicit source-minimum descent premise. -/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.FreshContractionEncoding
open CutGraph

def baseLabel (u v : String) : String := "<" ++ u ++ "+" ++ v ++ ">"

def maximumOldLength (old : Finset String) : ℕ := old.sup String.length

def hashSuffix (n : ℕ) : String := String.ofList (List.replicate n '#')

def freshLabel (old : Finset String) (u v : String) : String :=
  let base := baseLabel u v
  if base ∈ old then base ++ hashSuffix (1 + maximumOldLength old) else base

@[simp] theorem hashSuffix_length (n : ℕ) : (hashSuffix n).length = n := by
  simp [hashSuffix]

theorem old_length_le_maximum (old : Finset String) (x : String) (hx : x ∈ old) :
    x.length ≤ maximumOldLength old := Finset.le_sup hx

theorem freshLabel_no_collision (old : Finset String) (u v : String) (hbase : baseLabel u v ∉ old) :
    freshLabel old u v = baseLabel u v := by simp [freshLabel, hbase]

theorem freshLabel_collision (old : Finset String) (u v : String) (hbase : baseLabel u v ∈ old) :
    freshLabel old u v = baseLabel u v ++ hashSuffix (1 + maximumOldLength old) := by
  simp [freshLabel, hbase]

theorem collision_length_dominates (old : Finset String) (u v x : String)
    (hbase : baseLabel u v ∈ old) (hx : x ∈ old) : x.length < (freshLabel old u v).length := by
  rw [freshLabel_collision old u v hbase, String.length_append, hashSuffix_length]
  have hlen := old_length_le_maximum old x hx
  omega

/-- Fresh outside ALL old labels, including either contracted label. -/
theorem freshLabel_not_old (old : Finset String) (u v : String) : freshLabel old u v ∉ old := by
  by_cases hb : baseLabel u v ∈ old
  · intro hf
    have hlt := collision_length_dominates old u v (freshLabel old u v) hb hf
    exact (lt_irrefl _) hlt
  · simpa only [freshLabel_no_collision old u v hb] using hb

theorem freshLabel_ne_old (old : Finset String) (u v x : String) (hx : x ∈ old) :
    freshLabel old u v ≠ x := by
  intro he
  exact freshLabel_not_old old u v (he.symm ▸ hx)

abbrev Old (old : Finset String) : Type := {x : String // x ∈ old}

def targetSupport (old : Finset String) (u v : String) : Finset String :=
  (old.erase u).erase v ∪ {freshLabel old u v}

abbrev Target (old : Finset String) (u v : String) : Type :=
  {x : String // x ∈ targetSupport old u v}

theorem mem_targetSupport (old : Finset String) (u v x : String) :
    x ∈ targetSupport old u v ↔ (x ∈ old ∧ x ≠ u ∧ x ≠ v) ∨ x = freshLabel old u v := by
  simp only [targetSupport, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (⟨hxv, hxu, hx⟩ | hf)
    · exact Or.inl ⟨hx, hxu, hxv⟩
    · exact Or.inr hf
  · rintro (⟨hx, hxu, hxv⟩ | hf)
    · exact Or.inl ⟨hxv, hxu, hx⟩
    · exact Or.inr hf

theorem fresh_mem_target (old : Finset String) (u v : String) :
    freshLabel old u v ∈ targetSupport old u v :=
  (mem_targetSupport old u v _).mpr (Or.inr rfl)

def mapLabel (old : Finset String) (u v x : String) : String :=
  if x = u ∨ x = v then freshLabel old u v else x

theorem mapLabel_of_pair (old : Finset String) (u v x : String) (hx : x = u ∨ x = v) :
    mapLabel old u v x = freshLabel old u v := if_pos hx

theorem mapLabel_of_other (old : Finset String) (u v x : String) (hx : ¬ (x = u ∨ x = v)) :
    mapLabel old u v x = x := if_neg hx

theorem mapLabel_mem_target (old : Finset String) (u v : String) (x : Old old) :
    mapLabel old u v x.val ∈ targetSupport old u v := by
  by_cases hp : x.val = u ∨ x.val = v
  · rw [mapLabel_of_pair old u v x.val hp]
    exact fresh_mem_target old u v
  · rw [mapLabel_of_other old u v x.val hp]
    exact (mem_targetSupport old u v _).mpr
      (Or.inl ⟨x.property, fun h => hp (Or.inl h), fun h => hp (Or.inr h)⟩)

def vertexMap (old : Finset String) (u v : String) (x : Old old) : Target old u v :=
  ⟨mapLabel old u v x.val, mapLabel_mem_target old u v x⟩

@[simp] theorem vertexMap_value (old : Finset String) (u v : String) (x : Old old) :
    (vertexMap old u v x).val = if x.val = u ∨ x.val = v then freshLabel old u v else x.val := rfl

theorem vertexMap_pair_equal (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old) :
    vertexMap old u v ⟨u, hu⟩ = vertexMap old u v ⟨v, hv⟩ := by
  apply Subtype.ext
  simp [vertexMap, mapLabel]

theorem vertexMap_fresh_fiber (old : Finset String) (u v : String) (x : Old old) :
    (vertexMap old u v x).val = freshLabel old u v ↔ x.val = u ∨ x.val = v := by
  constructor
  · intro he
    by_contra hn
    have hx : x.val = freshLabel old u v := by
      simpa only [vertexMap, mapLabel, if_neg hn] using he
    exact freshLabel_not_old old u v (hx ▸ x.property)
  · intro hx
    exact mapLabel_of_pair old u v x.val hx

/-- No third old label is identified with the merged pair or another label. -/
theorem vertexMap_fiber (old : Finset String) (u v : String) (x y : Old old) :
    vertexMap old u v x = vertexMap old u v y ↔
      x = y ∨ ((x.val = u ∨ x.val = v) ∧ (y.val = u ∨ y.val = v)) := by
  constructor
  · intro he
    have heq := congrArg Subtype.val he
    by_cases hx : x.val = u ∨ x.val = v
    · by_cases hy : y.val = u ∨ y.val = v
      · exact Or.inr ⟨hx, hy⟩
      · have hf : freshLabel old u v = y.val := by
          simpa only [vertexMap, mapLabel, if_pos hx, if_neg hy] using heq
        exact (freshLabel_not_old old u v (hf.symm ▸ y.property)).elim
    · by_cases hy : y.val = u ∨ y.val = v
      · have hf : x.val = freshLabel old u v := by
          simpa only [vertexMap, mapLabel, if_neg hx, if_pos hy] using heq
        exact (freshLabel_not_old old u v (hf ▸ x.property)).elim
      · exact Or.inl (Subtype.ext (by simpa only [vertexMap, mapLabel, if_neg hx, if_neg hy] using heq))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · apply Subtype.ext
      simp only [vertexMap, mapLabel, if_pos hx, if_pos hy]

theorem vertexMap_surjective (old : Finset String) (u v : String) (hu : u ∈ old) :
    Function.Surjective (vertexMap old u v) := by
  intro y
  by_cases hy : y.val = freshLabel old u v
  · refine ⟨⟨u, hu⟩, ?_⟩
    apply Subtype.ext
    exact (mapLabel_of_pair old u v u (Or.inl rfl)).trans hy.symm
  · obtain ⟨hmem, hnu, hnv⟩ := ((mem_targetSupport old u v y.val).mp y.property).resolve_right hy
    refine ⟨⟨y.val, hmem⟩, ?_⟩
    apply Subtype.ext
    simp [vertexMap, mapLabel, hnu, hnv]

abbrev Abstract (old : Finset String) (v : String) (hv : v ∈ old) : Type :=
  {x : Old old // x ≠ (⟨v, hv⟩ : Old old)}

theorem old_pair_ne (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) :
    (⟨u, hu⟩ : Old old) ≠ ⟨v, hv⟩ := fun he => huv (congrArg Subtype.val he)

def abstractMap (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) :
    Old old → Abstract old v hv := Contraction.mergeMap (⟨u, hu⟩ : Old old) (⟨v, hv⟩ : Old old) (old_pair_ne old u v hu hv huv)

def encode (old : Finset String) (u v : String) (hv : v ∈ old) (x : Abstract old v hv) : Target old u v :=
  vertexMap old u v x.val

theorem encode_abstractMap (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (x : Old old) :
    encode old u v hv (abstractMap old u v hu hv huv x) = vertexMap old u v x := by
  change vertexMap old u v (if x = (⟨v, hv⟩ : Old old) then ⟨u, hu⟩ else x) = vertexMap old u v x
  by_cases hx : x = (⟨v, hv⟩ : Old old)
  · rw [if_pos hx, hx]
    exact vertexMap_pair_equal old u v hu hv
  · rw [if_neg hx]

theorem encode_injective (old : Finset String) (u v : String) (hv : v ∈ old) :
    Function.Injective (encode old u v hv) := by
  intro x y he
  rcases (vertexMap_fiber old u v x.val y.val).mp he with hxy | ⟨hx, hy⟩
  · exact Subtype.ext hxy
  · have hxu : x.val.val = u := hx.resolve_right (fun h => x.property (Subtype.ext h))
    have hyu : y.val.val = u := hy.resolve_right (fun h => y.property (Subtype.ext h))
    exact Subtype.ext (Subtype.ext (hxu.trans hyu.symm))

theorem encode_surjective (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) :
    Function.Surjective (encode old u v hv) := by
  intro y
  obtain ⟨x, hx⟩ := vertexMap_surjective old u v hu y
  exact ⟨abstractMap old u v hu hv huv x, (encode_abstractMap old u v hu hv huv x).trans hx⟩

/-- A constructed equivalence with P293's actual representative quotient. -/
def encodingEquiv (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) :
    Abstract old v hv ≃ Target old u v :=
  Equiv.ofBijective (encode old u v hv) ⟨encode_injective old u v hv, encode_surjective old u v hu hv huv⟩

theorem vertexMap_factor (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (x : Old old) :
    encodingEquiv old u v hu hv huv (abstractMap old u v hu hv huv x) = vertexMap old u v x :=
  encode_abstractMap old u v hu hv huv x

theorem map_eq_iff_abstract (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (x y : Old old) :
    vertexMap old u v x = vertexMap old u v y ↔
      abstractMap old u v hu hv huv x = abstractMap old u v hu hv huv y := by
  rw [← vertexMap_factor old u v hu hv huv x, ← vertexMap_factor old u v hu hv huv y]
  exact ⟨fun h => (encodingEquiv old u v hu hv huv).injective h, congrArg (encodingEquiv old u v hu hv huv)⟩

theorem fiber_constant_iff_pair (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (s : Old old → Bool) :
    Contraction.FiberConstant (vertexMap old u v) s ↔ s ⟨u, hu⟩ = s ⟨v, hv⟩ := by
  have hf : Contraction.FiberConstant (vertexMap old u v) s ↔
      Contraction.FiberConstant (abstractMap old u v hu hv huv) s := by
    constructor
    · intro h x y he
      exact h x y ((map_eq_iff_abstract old u v hu hv huv x y).mpr he)
    · intro h x y he
      exact h x y ((map_eq_iff_abstract old u v hu hv huv x y).mp he)
  exact hf.trans (Contraction.fiber_constant_merge_iff (⟨u, hu⟩ : Old old) (⟨v, hv⟩ : Old old) (old_pair_ne old u v hu hv huv) s)

theorem vertexMap_terminal_injective (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (T : Finset (Old old))
    (hterm : (⟨u, hu⟩ : Old old) ∉ T ∨ (⟨v, hv⟩ : Old old) ∉ T) :
    Set.InjOn (vertexMap old u v) (↑T : Set (Old old)) := by
  intro x hx y hy he
  exact Contraction.mergeMap_terminal_injective (⟨u, hu⟩ : Old old) (⟨v, hv⟩ : Old old) (old_pair_ne old u v hu hv huv) T hterm hx hy
    ((map_eq_iff_abstract old u v hu hv huv x y).mp he)

def terminalSet {L : Type*} [Fintype L] (old : Finset String) (labels : L → Old old) : Finset (Old old) :=
  Finset.univ.image labels

def targetTerminalMap {L : Type*} (old : Finset String) (u v : String)
    (labels : L → Old old) : L → Target old u v := fun label => vertexMap old u v (labels label)

theorem terminal_decoding_square {L : Type*} (old : Finset String) (u v : String)
    (labels : L → Old old) (label : L) :
    (targetTerminalMap old u v labels label).val = mapLabel old u v (labels label).val := rfl

theorem target_terminal_set {L : Type*} [Fintype L] (old : Finset String) (u v : String)
    (labels : L → Old old) :
    (terminalSet old labels).image (vertexMap old u v) =
      terminalSet (targetSupport old u v) (targetTerminalMap old u v labels) := by
  simp only [terminalSet, Finset.image_image]
  rfl

theorem terminal_map_injective {L : Type*} [Fintype L] (old : Finset String) (u v : String)
    (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) (labels : L → Old old)
    (hinj : Function.Injective labels)
    (hterm : (⟨u, hu⟩ : Old old) ∉ terminalSet old labels ∨ (⟨v, hv⟩ : Old old) ∉ terminalSet old labels) :
    Function.Injective (targetTerminalMap old u v labels) := by
  intro a b he
  apply hinj
  apply vertexMap_terminal_injective old u v hu hv huv (terminalSet old labels) hterm
    (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩) he

universe e
variable {E : Type e} [Fintype E]

/-- Finite semantic support of the raw endpoint/terminal presentation. -/
def rawSupport (G : CutGraph.Graph String E) (T : Finset String) : Finset String :=
  T ∪ (Finset.univ.image G.source ∪ Finset.univ.image G.target)

theorem raw_source_mem (G : CutGraph.Graph String E) (T : Finset String) (i : E) :
    G.source i ∈ rawSupport G T :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))

theorem raw_target_mem (G : CutGraph.Graph String E) (T : Finset String) (i : E) :
    G.target i ∈ rawSupport G T :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))))

def boundedGraph (G : CutGraph.Graph String E) (T : Finset String) : CutGraph.Graph (Old (rawSupport G T)) E where
  source i := ⟨G.source i, raw_source_mem G T i⟩
  target i := ⟨G.target i, raw_target_mem G T i⟩

def liftSet (old T : Finset String) : Finset (Old old) := Finset.univ.filter (fun x => x.val ∈ T)

@[simp] theorem mem_liftSet (old T : Finset String) (x : Old old) : x ∈ liftSet old T ↔ x.val ∈ T := by
  simp [liftSet]

/-- Graph.nodes support is constructed from terminals and endpoints, rather
than postulated as an external coverage field. -/
theorem boundedGraph_coverage (G : CutGraph.Graph String E) (T : Finset String)
    (x : Old (rawSupport G T)) :
    x ∈ liftSet (rawSupport G T) T ∨ ∃ i : E, (boundedGraph G T).source i = x ∨ (boundedGraph G T).target i = x := by
  rcases Finset.mem_union.mp x.property with ht | he
  · exact Or.inl ((mem_liftSet _ _ x).mpr ht)
  · right
    rcases Finset.mem_union.mp he with hs | ht
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
      exact ⟨i, Or.inl (Subtype.ext hi)⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
      exact ⟨i, Or.inr (Subtype.ext hi)⟩

def freshGraph (old : Finset String) (u v : String) (G : CutGraph.Graph (Old old) E) :
    CutGraph.Graph (Target old u v) E := Contraction.quotientGraph G (vertexMap old u v)

def abstractGraph (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) : CutGraph.Graph (Abstract old v hv) E :=
  Contraction.quotientGraph G (abstractMap old u v hu hv huv)

theorem encoded_endpoints (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) (i : E) :
    encodingEquiv old u v hu hv huv ((abstractGraph old u v hu hv huv G).source i) = (freshGraph old u v G).source i ∧
      encodingEquiv old u v hu hv huv ((abstractGraph old u v hu hv huv G).target i) = (freshGraph old u v G).target i :=
  ⟨vertexMap_factor old u v hu hv huv (G.source i), vertexMap_factor old u v hu hv huv (G.target i)⟩

theorem freshGraph_is_relabel (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) :
    Contraction.quotientGraph (abstractGraph old u v hu hv huv G) (encodingEquiv old u v hu hv huv) = freshGraph old u v G := by
  change CutGraph.Graph.mk
      (fun i => encodingEquiv old u v hu hv huv (abstractMap old u v hu hv huv (G.source i)))
      (fun i => encodingEquiv old u v hu hv huv (abstractMap old u v hu hv huv (G.target i))) =
    CutGraph.Graph.mk (fun i => vertexMap old u v (G.source i)) (fun i => vertexMap old u v (G.target i))
  exact congrArg₂ CutGraph.Graph.mk
    (funext (fun i => vertexMap_factor old u v hu hv huv (G.source i)))
    (funext (fun i => vertexMap_factor old u v hu hv huv (G.target i)))

def literalCost {V H : Type*} [Fintype H] (G : CutGraph.Graph V H) (c : H → ℝ) (s : V → Bool) : ℝ :=
  ∑ i, if s (G.source i) ≠ s (G.target i) then c i else 0

theorem boundedGraph_literal_cost (G : CutGraph.Graph String E) (T : Finset String)
    (c : E → ℝ) (s : String → Bool) :
    literalCost (boundedGraph G T) c (fun x => s x.val) = literalCost G c s := rfl

/-- Naming changes no cost of ANY target assignment; it is not a source-minimum
preservation assertion. Both graphs here represent the same pair quotient. -/
theorem quotient_literal_cost (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) (c : E → ℝ) (s : Target old u v → Bool) :
    literalCost (freshGraph old u v G) c s =
      literalCost (abstractGraph old u v hu hv huv G) c (fun x => s (encodingEquiv old u v hu hv huv x)) := by
  unfold literalCost
  apply Finset.sum_congr rfl
  intro i _
  rw [← (encoded_endpoints old u v hu hv huv G i).1, ← (encoded_endpoints old u v hu hv huv G i).2]

theorem canonical_literal_cost (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) (c : E → ℝ) (s : Target old u v → Bool) :
    CanonicalEdges.cutCost (ProgramContraction.graph G (vertexMap old u v))
      (ProgramContraction.capacity G (vertexMap old u v) c) s =
      CanonicalEdges.cutCost (ProgramContraction.graph G (abstractMap old u v hu hv huv))
        (ProgramContraction.capacity G (abstractMap old u v hu hv huv) c)
        (fun x => s (encodingEquiv old u v hu hv huv x)) := by
  change CanonicalEdges.cutCost (CanonicalEdges.graph (freshGraph old u v G))
      (CanonicalEdges.capacity (freshGraph old u v G) c) s =
    CanonicalEdges.cutCost (CanonicalEdges.graph (abstractGraph old u v hu hv huv G))
      (CanonicalEdges.capacity (abstractGraph old u v hu hv huv G) c) _
  rw [CanonicalEdges.cutCost_eq, CanonicalEdges.cutCost_eq]
  exact quotient_literal_cost old u v hu hv huv G c s

theorem image_factor (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (S : Finset (Old old)) :
    (S.image (abstractMap old u v hu hv huv)).image (encodingEquiv old u v hu hv huv) = S.image (vertexMap old u v) := by
  rw [Finset.image_image]
  congr 1
  funext x
  exact vertexMap_factor old u v hu hv huv x

theorem exists_minimum {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H]
    (G : CutGraph.Graph V H) (c : H → ℝ) (T A : Finset V) :
    ∃ s : Cut T A, Contraction.IsMinimum G c s := by
  obtain ⟨s, _, hs⟩ := Finset.exists_min_image (Finset.univ : Finset (Cut T A))
    (fun t => Contraction.cutCost G c t) Finset.univ_nonempty
  exact ⟨s, fun t => hs t (Finset.mem_univ t)⟩

/-- The actual abstract quotient and fresh-named quotient have the same native
queries, independent of any source active-minimum premise. -/
theorem quotient_minCut_encoding (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old)
    (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) (c : E → ℝ) (T A : Finset (Old old)) (hA : A ⊆ T) :
    minCut (freshGraph old u v G) (T.image (vertexMap old u v)) (A.image (vertexMap old u v)) c =
      minCut (abstractGraph old u v hu hv huv G) (T.image (abstractMap old u v hu hv huv))
        (A.image (abstractMap old u v hu hv huv)) c := by
  let enc := encodingEquiv old u v hu hv huv
  let TT := T.image (abstractMap old u v hu hv huv)
  let AA := A.image (abstractMap old u v hu hv huv)
  have hAA : AA ⊆ TT := Finset.image_subset_image hA
  have hT : Set.InjOn enc (↑TT : Set (Abstract old v hv)) := fun _ _ _ _ he => enc.injective he
  obtain ⟨s, hs⟩ := exists_minimum (abstractGraph old u v hu hv huv G) c TT AA
  have hf : Contraction.FiberConstant enc s.val := fun x y he => congrArg s.val (enc.injective he)
  have hm := Contraction.minCut_preserved_of_minimum_descends (abstractGraph old u v hu hv huv G) c
    enc enc.surjective TT AA hT hAA s hs hf
  simpa only [enc, TT, AA, freshGraph_is_relabel, image_factor] using hm

/-- Genuine source-active hypothesis, kept separate from name freshness. -/
theorem canonical_minCut_of_source_minimum (old : Finset String) (u v : String)
    (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) (c : E → ℝ)
    (T A : Finset (Old old)) (hA : A ⊆ T)
    (hterm : (⟨u, hu⟩ : Old old) ∉ T ∨ (⟨v, hv⟩ : Old old) ∉ T)
    (s : Cut T A) (hs : Contraction.IsMinimum G c s) (hpair : s.val ⟨u, hu⟩ = s.val ⟨v, hv⟩) :
    minCut (ProgramContraction.graph G (vertexMap old u v)) (T.image (vertexMap old u v))
      (A.image (vertexMap old u v)) (ProgramContraction.capacity G (vertexMap old u v) c) = minCut G T A c :=
  ProgramContraction.minCut_of_minimum_descends G c (vertexMap old u v) (vertexMap_surjective old u v hu)
    T A (vertexMap_terminal_injective old u v hu hv huv T hterm) hA s hs
    ((fiber_constant_iff_pair old u v hu hv huv s.val).mpr hpair)

def descendedCut (old : Finset String) (u v : String) (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v)
    (T A : Finset (Old old)) (hA : A ⊆ T)
    (hterm : (⟨u, hu⟩ : Old old) ∉ T ∨ (⟨v, hv⟩ : Old old) ∉ T)
    (s : Cut T A) (hpair : s.val ⟨u, hu⟩ = s.val ⟨v, hv⟩) :
    Cut (T.image (vertexMap old u v)) (A.image (vertexMap old u v)) :=
  Contraction.descendCut (vertexMap old u v) (vertexMap_surjective old u v hu) T A
    (vertexMap_terminal_injective old u v hu hv huv T hterm) hA s
    ((fiber_constant_iff_pair old u v hu hv huv s.val).mpr hpair)

theorem canonical_strict_return (old : Finset String) (u v : String)
    (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) (c : E → ℝ)
    (hc : ∀ i, 0 < c i) (T A : Finset (Old old)) (hA : A ⊆ T)
    (hterm : (⟨u, hu⟩ : Old old) ∉ T ∨ (⟨v, hv⟩ : Old old) ∉ T)
    (s : Cut T A) (hs : Contraction.IsStrictMinimum G c s) (hpair : s.val ⟨u, hu⟩ = s.val ⟨v, hv⟩) :
    minCut (ProgramContraction.graph G (vertexMap old u v)) (T.image (vertexMap old u v))
        (A.image (vertexMap old u v)) (ProgramContraction.capacity G (vertexMap old u v) c) = minCut G T A c ∧
      Contraction.IsStrictMinimum (ProgramContraction.graph G (vertexMap old u v))
        (ProgramContraction.capacity G (vertexMap old u v) c) (descendedCut old u v hu hv huv T A hA hterm s hpair) ∧
      (∀ edge, 0 < ProgramContraction.capacity G (vertexMap old u v) c edge) ∧
      CanonicalEdges.programNodes (freshGraph old u v G) (T.image (vertexMap old u v)) = Finset.univ ∧
      CanonicalEdges.positivePairs (freshGraph old u v G) c = Finset.univ :=
  ProgramContraction.strict_program_return G c hc (vertexMap old u v) (vertexMap_surjective old u v hu)
    T A (vertexMap_terminal_injective old u v hu hv huv T hterm) hA s hs
    ((fiber_constant_iff_pair old u v hu hv huv s.val).mpr hpair)

def reconstructedSupport (old : Finset String) (u v : String) (G : CutGraph.Graph (Old old) E)
    (T : Finset (Old old)) : Finset String :=
  (CanonicalEdges.programNodes (freshGraph old u v G) (T.image (vertexMap old u v))).image Subtype.val

def droppedSupport (old : Finset String) (u v : String) (G : CutGraph.Graph (Old old) E)
    (T : Finset (Old old)) : Finset String := targetSupport old u v \ reconstructedSupport old u v G T

theorem target_image_univ (old : Finset String) (u v : String) :
    (Finset.univ : Finset (Target old u v)).image Subtype.val = targetSupport old u v := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  · intro hx
    exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩

theorem actual_vertex_map_image (old : Finset String) (u v : String) (hu : u ∈ old) :
    (Finset.univ : Finset (Old old)).image (fun x => (vertexMap old u v x).val) = targetSupport old u v := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact (vertexMap old u v y).property
  · intro hx
    obtain ⟨y, hy⟩ := vertexMap_surjective old u v hu (⟨x, hx⟩ : Target old u v)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, congrArg Subtype.val hy⟩

theorem reconstructed_subset_target (old : Finset String) (u v : String) (G : CutGraph.Graph (Old old) E)
    (T : Finset (Old old)) : reconstructedSupport old u v G T ⊆ targetSupport old u v := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
  exact y.property

/-- Coverage is DERIVED from positivity + an actual strict descending source
minimum, not silently inferred from naming or from an arbitrary quotient. -/
theorem reconstructedSupport_eq_target (old : Finset String) (u v : String)
    (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) (c : E → ℝ)
    (hc : ∀ i, 0 < c i) (T A : Finset (Old old)) (hA : A ⊆ T)
    (hterm : (⟨u, hu⟩ : Old old) ∉ T ∨ (⟨v, hv⟩ : Old old) ∉ T)
    (s : Cut T A) (hs : Contraction.IsStrictMinimum G c s) (hpair : s.val ⟨u, hu⟩ = s.val ⟨v, hv⟩) :
    reconstructedSupport old u v G T = targetSupport old u v := by
  obtain ⟨_, _, _, hnodes, _⟩ := canonical_strict_return old u v hu hv huv G c hc T A hA hterm s hs hpair
  rw [reconstructedSupport, hnodes]
  exact target_image_univ old u v

theorem no_dropped_support_of_strict (old : Finset String) (u v : String)
    (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) (c : E → ℝ)
    (hc : ∀ i, 0 < c i) (T A : Finset (Old old)) (hA : A ⊆ T)
    (hterm : (⟨u, hu⟩ : Old old) ∉ T ∨ (⟨v, hv⟩ : Old old) ∉ T)
    (s : Cut T A) (hs : Contraction.IsStrictMinimum G c s) (hpair : s.val ⟨u, hu⟩ = s.val ⟨v, hv⟩) :
    droppedSupport old u v G T = ∅ := by
  rw [droppedSupport, reconstructedSupport_eq_target old u v hu hv huv G c hc T A hA hterm s hs hpair]
  exact Finset.sdiff_self _

/-- All proper terminal regions supply source minima with the same pair bit.
The no-two-terminal premise is DERIVED from these actual signatures. Empty
and full regions are then covered by the accepted nonnegative-cost law. -/
theorem complete_fingerprint_of_proper_pair_minima (old : Finset String) (u v : String)
    (hu : u ∈ old) (hv : v ∈ old) (huv : u ≠ v) (G : CutGraph.Graph (Old old) E) (c : E → ℝ)
    (hc : ∀ i, 0 ≤ c i) (T : Finset (Old old))
    (hactive : ∀ A : Finset (Old old), A ⊆ T → A ≠ ∅ → A ≠ T →
      ∃ s : Cut T A, Contraction.IsMinimum G c s ∧ s.val ⟨u, hu⟩ = s.val ⟨v, hv⟩) :
    ∀ A : Finset (Old old), A ⊆ T →
      minCut (ProgramContraction.graph G (vertexMap old u v)) (T.image (vertexMap old u v))
        (A.image (vertexMap old u v)) (ProgramContraction.capacity G (vertexMap old u v) c) = minCut G T A c := by
  have hterm : (⟨u, hu⟩ : Old old) ∉ T ∨ (⟨v, hv⟩ : Old old) ∉ T :=
    Contraction.active_signatures_avoid_two_terminals ⟨u, hu⟩ ⟨v, hv⟩ (old_pair_ne old u v hu hv huv) T
      (fun A hA hne hproper => by
        obtain ⟨s, _, hpair⟩ := hactive A hA hne hproper
        exact ⟨s, hpair⟩)
  apply ProgramContraction.complete_fingerprint_of_proper_active G c hc (vertexMap old u v)
    (vertexMap_surjective old u v hu) T (vertexMap_terminal_injective old u v hu hv huv T hterm)
  intro A hA hne hproper
  obtain ⟨s, hs, hpair⟩ := hactive A hA hne hproper
  exact ⟨s, hs, (fiber_constant_iff_pair old u v hu hv huv s.val).mpr hpair⟩

/-- Dictionary for exact rational capacities embedded into the real-valued
library semantics. This is not a Python Fraction/parser correspondence. -/
def rationalCapacity (r : E → ℚ) : E → ℝ := fun i => (r i : ℝ)

theorem rationalCapacity_pos (r : E → ℚ) (hr : ∀ i, 0 < r i) :
    ∀ i, 0 < rationalCapacity r i := by
  intro i
  change (0 : ℝ) < (r i : ℝ)
  exact_mod_cast hr i

theorem rationalCapacity_nonneg (r : E → ℚ) (hr : ∀ i, 0 ≤ r i) :
    ∀ i, 0 ≤ rationalCapacity r i := by
  intro i
  change (0 : ℝ) ≤ (r i : ℝ)
  exact_mod_cast hr i

end SixBirdsQGGR.Moves.FreshContractionEncoding

end -- P4119: original EOF-implicit noncomputable section
end P4119_FreshEncoding
/- P4119 END exact body: FreshEncoding -/

/- P4119 BEGIN exact body: archived-development-record
   SHA256 5842ef0f9b3333ac989e4ee4813a6787f69693c9060eaa332f95371a52f6ea89 -/
section P4119_GraphCodec

/-!
P3962 CONSTRUCTION CANDIDATE, NOT COMPILED.

The second import is the UNCHANGED P437 Source-only provider, not an assertion
that P437 has an accepted object. Root must arrange that source dependency.
The owned JsonScalar import supplies the checked P35 rational grammar and
the checked generic list decoder; no older provider is to be rebuilt.

The explicit JSON codec has Graph's five field names and array encodings of
its tuples. Fraction values use rational TEXT. It is an AST codec, not a claim
about an unidentified historical JSON serializer or Python runtime.
Signed, zero, loop and parallel occurrence inputs are retained. The separate
FreshProgram domain is checked AFTER decoding; it is never a parser premise.
-/
open scoped BigOperators
namespace SixBirdsQGGR.Moves.SourceGraphDecoding
open Lean CutGraph

structure Row where
  left : String
  right : String
  weight : ℚ
  deriving DecidableEq, Repr

structure Data where
  name : String
  family : String
  boundaries : List String
  boundary_nodes : List (String × String)
  weighted_edges : List Row
  deriving DecidableEq, Repr

def string? : Json → Option String
  | .str s => some s
  | _ => none

theorem string_iff (raw : Json) (s : String) :
    string? raw = some s ↔ raw = .str s := by
  cases raw <;> simp [string?]

def pair? : Json → Option (String × String)
  | .arr xs => match xs.toList with
      | [.str a, .str b] => some (a,b)
      | _ => none
  | _ => none

def PairDenotes (raw : Json) (p : String × String) : Prop :=
  raw = .arr #[.str p.1, .str p.2]

theorem pair_sound {raw : Json} {p : String × String}
    (h : pair? raw = some p) : PairDenotes raw p := by
  unfold pair? at h
  split at h
  · rename_i xs
    split at h
    · rename_i a b he
      simp only [Option.some.injEq] at h
      subst p
      have hx : xs = #[.str a, .str b] := Array.toList_inj.mp he
      exact congrArg Json.arr hx
    · contradiction
  · contradiction

theorem pair_complete {raw : Json} {p : String × String}
    (h : PairDenotes raw p) : pair? raw = some p := by
  obtain rfl := h
  simp [pair?]

theorem pair_iff (raw : Json) (p : String × String) :
    pair? raw = some p ↔ PairDenotes raw p := ⟨pair_sound, pair_complete⟩

def row? : Json → Option Row
  | .arr xs => match xs.toList with
      | [.str u, .str v, .str text] => do
          let q ← RationalText.parseText text
          pure ⟨u,v,q⟩
      | _ => none
  | _ => none

/-- Independent grammar: literal endpoints, a literal Fraction string and its
P35 denotation. No sign, loop, order or duplicate restriction occurs here. -/
def RowDenotes (raw : Json) (r : Row) : Prop :=
  ∃ text, raw = .arr #[.str r.left, .str r.right, .str text] ∧
    RationalText.Denotes text r.weight

theorem row_sound {raw : Json} {r : Row}
    (h : row? raw = some r) : RowDenotes raw r := by
  unfold row? at h
  split at h
  · rename_i xs
    split at h
    · rename_i u v text he
      cases hq : RationalText.parseText text with
      | none => simp [hq] at h
      | some q =>
        simp [hq] at h
        subst r
        have hx : xs = #[.str u, .str v, .str text] := Array.toList_inj.mp he
        exact ⟨text, congrArg Json.arr hx, RationalText.parseText_sound hq⟩
    · contradiction
  · contradiction

theorem row_complete {raw : Json} {r : Row}
    (h : RowDenotes raw r) : row? raw = some r := by
  obtain ⟨text,rfl,ht⟩ := h
  simp [row?, RationalText.parseText_complete ht]

theorem row_iff (raw : Json) (r : Row) :
    row? raw = some r ↔ RowDenotes raw r := ⟨row_sound,row_complete⟩

/-- A universal boundary control: loops and every denotable signed/zero value
are accepted by the raw decoder. Positivity belongs to a move's own domain. -/
theorem row_accepts_loop (u text : String) (q : ℚ) (hq : RationalText.Denotes text q) :
    row? (.arr #[.str u,.str u,.str text]) = some ⟨u,u,q⟩ :=
  row_complete ⟨text,rfl,hq⟩

def array? {α : Type} (f : Json → Option α) : Json → Option (List α)
  | .arr xs => Certificate.decodeList f xs.toList
  | _ => none

def ArrayDenotes {α : Type} (R : Json → α → Prop) (raw : Json) (ys : List α) : Prop :=
  ∃ xs, raw = .arr xs ∧ List.Forall₂ R xs.toList ys

theorem array_iff {α : Type} (f : Json → Option α) (R : Json → α → Prop)
    (hf : ∀ raw y, f raw = some y ↔ R raw y) (raw : Json) (ys : List α) :
    array? f raw = some ys ↔ ArrayDenotes R raw ys := by
  cases raw with
  | arr xs =>
    rw [array?, Certificate.decodeList_iff]
    constructor
    · intro h
      exact ⟨xs,rfl,h.imp (fun a b hh => (hf a b).mp hh)⟩
    · rintro ⟨zs,he,h⟩
      cases he
      exact h.imp (fun a b hh => (hf a b).mpr hh)
  | _ => simp [array?,ArrayDenotes]

def field? {α : Type} (raw : Json) (key : String) (f : Json → Option α) : Option α :=
  (raw.getObjVal? key).toOption.bind f

def FieldDenotes {α : Type} (key : String) (R : Json → α → Prop)
    (raw : Json) (y : α) : Prop :=
  ∃ value, raw.getObjVal? key = .ok value ∧ R value y

theorem field_iff {α : Type} (f : Json → Option α) (R : Json → α → Prop)
    (hf : ∀ raw y, f raw = some y ↔ R raw y)
    (raw : Json) (key : String) (y : α) :
    field? raw key f = some y ↔ FieldDenotes key R raw y := by
  change (raw.getObjVal? key).toOption.bind f = some y ↔ FieldDenotes key R raw y
  cases he : raw.getObjVal? key with
  | error err =>
      change (none : Option α) = some y ↔ FieldDenotes key R raw y
      constructor
      · intro h
        cases h
      · rintro ⟨value,hv,_⟩
        rw [he] at hv
        cases hv
  | ok value =>
      change f value = some y ↔ FieldDenotes key R raw y
      constructor
      · intro h
        exact ⟨value,he,(hf value y).mp h⟩
      · rintro ⟨actual,ha,hr⟩
        rw [he] at ha
        have heq : value = actual := Except.ok.inj ha
        subst actual
        exact (hf value y).mpr hr

/-- Extra metadata keys are allowed. The five required field lookups are
literal Lean Json object lookups; no defaults or silent missing-map fallback. -/
def graph? (raw : Json) : Option Data := do
  let name ← field? raw "name" string?
  let family ← field? raw "family" string?
  let boundaries ← field? raw "boundaries" (array? string?)
  let boundary_nodes ← field? raw "boundary_nodes" (array? pair?)
  let weighted_edges ← field? raw "weighted_edges" (array? row?)
  pure ⟨name,family,boundaries,boundary_nodes,weighted_edges⟩

def GraphDenotes (raw : Json) (g : Data) : Prop :=
  FieldDenotes "name" (fun j s => j = .str s) raw g.name ∧
  FieldDenotes "family" (fun j s => j = .str s) raw g.family ∧
  FieldDenotes "boundaries" (ArrayDenotes (fun j s => j = .str s)) raw g.boundaries ∧
  FieldDenotes "boundary_nodes" (ArrayDenotes PairDenotes) raw g.boundary_nodes ∧
  FieldDenotes "weighted_edges" (ArrayDenotes RowDenotes) raw g.weighted_edges

theorem graph_sound {raw : Json} {g : Data} (h : graph? raw = some g) :
    GraphDenotes raw g := by
  unfold graph? at h
  simp only [bind,pure,Option.bind_eq_some_iff] at h
  obtain ⟨name,hn,family,hf,bs,hb,ns,hm,es,he,hg⟩ := h
  have hg' : Data.mk name family bs ns es = g := Option.some.inj hg
  subst g
  exact ⟨(field_iff string? _ string_iff _ _ _).mp hn,
    (field_iff string? _ string_iff _ _ _).mp hf,
    (field_iff (array? string?) _ (array_iff string? _ string_iff) _ _ _).mp hb,
    (field_iff (array? pair?) _ (array_iff pair? _ pair_iff) _ _ _).mp hm,
    (field_iff (array? row?) _ (array_iff row? _ row_iff) _ _ _).mp he⟩

theorem graph_complete {raw : Json} {g : Data} (h : GraphDenotes raw g) :
    graph? raw = some g := by
  obtain ⟨hn,hf,hb,hm,he⟩ := h
  have hn' := (field_iff string? _ string_iff _ _ _).mpr hn
  have hf' := (field_iff string? _ string_iff _ _ _).mpr hf
  have hb' := (field_iff (array? string?) _ (array_iff string? _ string_iff) _ _ _).mpr hb
  have hm' := (field_iff (array? pair?) _ (array_iff pair? _ pair_iff) _ _ _).mpr hm
  have he' := (field_iff (array? row?) _ (array_iff row? _ row_iff) _ _ _).mpr he
  cases g
  simp [graph?,hn',hf',hb',hm',he']

theorem graph_iff (raw : Json) (g : Data) :
    graph? raw = some g ↔ GraphDenotes raw g := ⟨graph_sound,graph_complete⟩

theorem GraphDenotes.unique {raw : Json} {g h : Data}
    (hg : GraphDenotes raw g) (hh : GraphDenotes raw h) : g = h :=
  Option.some.inj ((graph_complete hg).symm.trans (graph_complete hh))

/-! Literal finite support, occurrence indexing, and terminal-map semantics. -/
noncomputable section
open scoped Classical

abbrev Occurrence (g : Data) := Fin g.weighted_edges.length

def rawGraph (g : Data) : CutGraph.Graph String (Occurrence g) where
  source i := (g.weighted_edges.get i).left
  target i := (g.weighted_edges.get i).right

def rationalCapacity (g : Data) (i : Occurrence g) : ℚ := (g.weighted_edges.get i).weight
def capacity (g : Data) (i : Occurrence g) : ℝ := (rationalCapacity g i : ℝ)
def terminals (g : Data) : Finset String := (g.boundary_nodes.map Prod.snd).toFinset
def support (g : Data) : Finset String := FreshContractionEncoding.rawSupport (rawGraph g) (terminals g)
abbrev Vertex (g : Data) := FreshContractionEncoding.Old (support g)
def graph (g : Data) : CutGraph.Graph (Vertex g) (Occurrence g) :=
  FreshContractionEncoding.boundedGraph (rawGraph g) (terminals g)
def boundary (g : Data) : Finset (Vertex g) := FreshContractionEncoding.liftSet (support g) (terminals g)

/-- Raw map-tuple/edge occurrence support. Under TerminalValid no dictionary
entry is overwritten, so this is Graph.nodes before tuple sorting. Invalid
duplicate-key data remain representable and do not get that identification.
Occurrences, rather than distinct row values, index the mathematical graph. -/
theorem mem_support (g : Data) (x : String) : x ∈ support g ↔
    (∃ p ∈ g.boundary_nodes, p.2 = x) ∨
    ∃ r ∈ g.weighted_edges, r.left = x ∨ r.right = x := by
  simp only [support,FreshContractionEncoding.rawSupport,terminals,Finset.mem_union,List.mem_toFinset,
    List.mem_map,Finset.mem_image,Finset.mem_univ,true_and,rawGraph]
  constructor
  · rintro (ht | hs | ht)
    · exact Or.inl ht
    · obtain ⟨i,hi⟩ := hs
      exact Or.inr ⟨g.weighted_edges.get i,List.get_mem _ _,Or.inl hi⟩
    · obtain ⟨i,hi⟩ := ht
      exact Or.inr ⟨g.weighted_edges.get i,List.get_mem _ _,Or.inr hi⟩
  · rintro (ht | ⟨r,hr,hl | hr'⟩)
    · exact Or.inl ht
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
      exact Or.inr (Or.inl ⟨i,hi.symm ▸ hl⟩)
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
      exact Or.inr (Or.inr ⟨i,hi.symm ▸ hr'⟩)

theorem source_node_coverage (g : Data) (x : Vertex g) :
    x ∈ boundary g ∨ ∃ i : Occurrence g, (graph g).source i = x ∨ (graph g).target i = x :=
  FreshContractionEncoding.boundedGraph_coverage (rawGraph g) (terminals g) x

/-- All signed rational inputs return the actual sum on the actual old rows. -/
theorem literal_cost (g : Data) (s : String → Bool) :
    FreshContractionEncoding.literalCost (graph g) (capacity g) (fun x => s x.val) =
      ∑ i : Occurrence g, if s (g.weighted_edges.get i).left ≠
        s (g.weighted_edges.get i).right then ((g.weighted_edges.get i).weight : ℝ) else 0 := rfl

abbrev Terminal (g : Data) := {p : String × String // p ∈ g.boundary_nodes.toFinset}
def terminalLabel (g : Data) (p : Terminal g) : String := p.val.1

theorem terminal_node_mem (g : Data) (p : Terminal g) : p.val.2 ∈ support g :=
  (mem_support g p.val.2).mpr (Or.inl ⟨p.val,List.mem_toFinset.mp p.property,rfl⟩)

def terminalNode (g : Data) (p : Terminal g) : Vertex g := ⟨p.val.2,terminal_node_mem g p⟩

/-- Graph data validation is independent of signs or active-minimum data.
Duplicate terminal tuples/labels and functional/noninjective-map failures are
retained by graph? and explicitly rejected by this separate predicate. -/
def TerminalValid (g : Data) : Prop :=
  g.boundaries.Nodup ∧ g.boundary_nodes.Nodup ∧
  (g.boundary_nodes.map Prod.fst).toFinset = g.boundaries.toFinset ∧
  (∀ p ∈ g.boundary_nodes, ∀ q ∈ g.boundary_nodes, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ g.boundary_nodes, ∀ q ∈ g.boundary_nodes, p.2 = q.2 → p.1 = q.1)

/-- Equivalent finite-list validation with no quantification over a reduced
label universe: every declared label and every original map tuple is retained. -/
theorem terminal_valid_iff (g : Data) : TerminalValid g ↔
    g.boundaries.Nodup ∧ (g.boundary_nodes.map Prod.fst).Nodup ∧
    (g.boundary_nodes.map Prod.fst).toFinset = g.boundaries.toFinset ∧
    (g.boundary_nodes.map Prod.snd).Nodup := by
  constructor
  · rintro ⟨hb,hm,hc,hf,hi⟩
    exact ⟨hb,hm.map_on (fun p hp q hq he => Prod.ext he (hf p hp q hq he)),hc,
      hm.map_on (fun p hp q hq he => Prod.ext (hi p hp q hq he) he)⟩
  · rintro ⟨hb,hk,hc,hv⟩
    exact ⟨hb,List.Nodup.of_map Prod.fst hk,hc,
      fun _ hp _ hq he => congrArg Prod.snd (List.inj_on_of_nodup_map hk hp hq he),
      fun _ hp _ hq he => congrArg Prod.fst (List.inj_on_of_nodup_map hv hp hq he)⟩

theorem list_card_iff_nodup {α : Type} [DecidableEq α] (l : List α) :
    l.toFinset.card = l.length ↔ l.Nodup := by
  exact Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset α))

/-- The exact finite-set/count tests in FreshProgram, expressed before a
Python dictionary can silently overwrite a duplicate key. The first three
tests force keys to be distinct, so their values really are all map values. -/
def TerminalCountGuard (g : Data) : Prop :=
  g.boundaries.toFinset.card = g.boundaries.length ∧
  g.boundary_nodes.length = g.boundaries.length ∧
  (g.boundary_nodes.map Prod.fst).toFinset = g.boundaries.toFinset ∧
  (g.boundary_nodes.map Prod.snd).toFinset.card = g.boundaries.length

theorem terminal_count_guard_iff (g : Data) : TerminalCountGuard g ↔ TerminalValid g := by
  rw [terminal_valid_iff]
  constructor
  · rintro ⟨hb,hm,hc,hv⟩
    have hk : (g.boundary_nodes.map Prod.fst).toFinset.card =
        (g.boundary_nodes.map Prod.fst).length := by
      rw [hc,hb,List.length_map,hm]
    have hv' : (g.boundary_nodes.map Prod.snd).toFinset.card =
        (g.boundary_nodes.map Prod.snd).length := by
      rw [hv,List.length_map,hm]
    exact ⟨(list_card_iff_nodup _).mp hb,(list_card_iff_nodup _).mp hk,hc,
      (list_card_iff_nodup _).mp hv'⟩
  · rintro ⟨hb,hk,hc,hv⟩
    have hb' := (list_card_iff_nodup _).mpr hb
    have hk' := (list_card_iff_nodup _).mpr hk
    have hv' := (list_card_iff_nodup _).mpr hv
    have hm : g.boundary_nodes.length = g.boundaries.length := by
      calc
        g.boundary_nodes.length = (g.boundary_nodes.map Prod.fst).toFinset.card := by
          simpa only [List.length_map] using hk'.symm
        _ = g.boundaries.toFinset.card := congrArg Finset.card hc
        _ = g.boundaries.length := hb'
    exact ⟨hb',hm,hc,by simpa only [List.length_map,hm] using hv'⟩

theorem terminalLabel_injective (g : Data) (hg : TerminalValid g) :
    Function.Injective (terminalLabel g) := by
  intro p q he
  apply Subtype.ext
  exact Prod.ext he (hg.2.2.2.1 p.val (List.mem_toFinset.mp p.property)
    q.val (List.mem_toFinset.mp q.property) he)

theorem terminalNode_injective (g : Data) (hg : TerminalValid g) :
    Function.Injective (terminalNode g) := by
  intro p q he
  have hv : p.val.2 = q.val.2 := congrArg Subtype.val he
  apply Subtype.ext
  exact Prod.ext (hg.2.2.2.2 p.val (List.mem_toFinset.mp p.property)
    q.val (List.mem_toFinset.mp q.property) hv) hv

theorem declared_label_coverage (g : Data) (hg : TerminalValid g) (label : String) :
    label ∈ g.boundaries ↔ ∃ p : Terminal g, terminalLabel g p = label := by
  have he := hg.2.2.1
  constructor
  · intro hl
    have hm : label ∈ (g.boundary_nodes.map Prod.fst).toFinset :=
      he.symm ▸ List.mem_toFinset.mpr hl
    obtain ⟨p,hp,hpl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact ⟨⟨p,List.mem_toFinset.mpr hp⟩,hpl⟩
  · rintro ⟨p,hp⟩
    have hm : label ∈ (g.boundary_nodes.map Prod.fst).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨p.val,List.mem_toFinset.mp p.property,hp⟩)
    exact List.mem_toFinset.mp (he ▸ hm)

theorem terminalSet_eq_boundary (g : Data) :
    FreshContractionEncoding.terminalSet (support g) (terminalNode g) = boundary g := by
  ext x
  constructor
  · intro hx
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp hx
    apply (FreshContractionEncoding.mem_liftSet _ _ x).mpr
    have hv : p.val.2 = x.val := congrArg Subtype.val he
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨p.val,List.mem_toFinset.mp p.property,hv⟩)
  · intro hx
    have hm := (FreshContractionEncoding.mem_liftSet _ _ x).mp hx
    obtain ⟨p,hp,hv⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact Finset.mem_image.mpr ⟨⟨p,List.mem_toFinset.mpr hp⟩,Finset.mem_univ _,Subtype.ext hv⟩

def Positive (g : Data) : Prop := ∀ r ∈ g.weighted_edges, 0 < r.weight
def Nonnegative (g : Data) : Prop := ∀ r ∈ g.weighted_edges, 0 ≤ r.weight

theorem capacity_positive (g : Data) (hg : Positive g) : ∀ i, 0 < capacity g i := by
  intro i
  have hi := hg _ (List.get_mem g.weighted_edges i)
  change (0 : ℝ) < ((g.weighted_edges.get i).weight : ℝ)
  exact_mod_cast hi

theorem capacity_nonnegative (g : Data) (hg : Nonnegative g) : ∀ i, 0 ≤ capacity g i := by
  intro i
  have hi := hg _ (List.get_mem g.weighted_edges i)
  change (0 : ℝ) ≤ ((g.weighted_edges.get i).weight : ℝ)
  exact_mod_cast hi

def FreshDomain (g : Data) (u v : String) : Prop :=
  TerminalValid g ∧ Positive g ∧ u ≠ v ∧ u ∈ support g ∧ v ∈ support g ∧
    (u ∉ terminals g ∨ v ∉ terminals g)

end

/-! Executable finite guard. These definitions are outside both the
noncomputable section and the Classical scope. They use only recursive lists,
String/Nat equality and ordered rational arithmetic, never support's classical
finite presentation, an arbitrary proposition decider, or a target theorem. -/

def sameStringSetB (xs ys : List String) : Bool :=
  xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

theorem sameStringSetB_iff (xs ys : List String) :
    sameStringSetB xs ys = true ↔ xs.toFinset = ys.toFinset := by
  simp only [sameStringSetB,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨hxy,hyx⟩
    apply Finset.ext
    intro x
    simp only [List.mem_toFinset]
    exact ⟨hxy x,hyx x⟩
  · intro h
    constructor
    · intro x hx
      exact List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr hx)
    · intro x hx
      exact List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr hx)

def terminalCountGuardB (g : Data) : Bool :=
  (g.boundaries.dedup.length == g.boundaries.length) &&
  (g.boundary_nodes.length == g.boundaries.length) &&
  sameStringSetB (g.boundary_nodes.map Prod.fst) g.boundaries &&
  ((g.boundary_nodes.map Prod.snd).dedup.length == g.boundaries.length)

theorem terminalCountGuardB_iff (g : Data) :
    terminalCountGuardB g = true ↔ TerminalCountGuard g := by
  simp only [terminalCountGuardB,Bool.and_eq_true,beq_iff_eq,sameStringSetB_iff,
    TerminalCountGuard,List.card_toFinset,and_assoc]

def positiveB (g : Data) : Bool := g.weighted_edges.all (fun r => decide (0 < r.weight))

theorem positiveB_iff (g : Data) : positiveB g = true ↔ Positive g := by
  simp [positiveB,Positive]

def terminalNodeB (g : Data) (x : String) : Bool :=
  g.boundary_nodes.any (fun p => p.2 == x)

theorem terminalNodeB_iff (g : Data) (x : String) :
    terminalNodeB g x = true ↔ x ∈ terminals g := by
  simp [terminalNodeB,terminals,List.mem_map]

theorem terminalNodeB_false_iff (g : Data) (x : String) :
    terminalNodeB g x = false ↔ x ∉ terminals g := by
  have he := terminalNodeB_iff g x
  cases hb : terminalNodeB g x <;> simp_all

def nodeB (g : Data) (x : String) : Bool :=
  terminalNodeB g x || g.weighted_edges.any (fun r => r.left == x || r.right == x)

theorem nodeB_iff (g : Data) (x : String) : nodeB g x = true ↔ x ∈ support g := by
  rw [mem_support]
  simp [nodeB,terminalNodeB]

def freshGuardB (g : Data) (u v : String) : Bool :=
  terminalCountGuardB g && positiveB g && decide (u ≠ v) && nodeB g u && nodeB g v &&
    (!terminalNodeB g u || !terminalNodeB g v)

theorem freshGuardB_iff (g : Data) (u v : String) :
    freshGuardB g u v = true ↔ FreshDomain g u v := by
  have hn (x : String) : (!terminalNodeB g x) = true ↔ terminalNodeB g x = false := by
    cases terminalNodeB g x <;> decide
  simp only [freshGuardB,Bool.and_eq_true,Bool.or_eq_true,hn,
    terminalCountGuardB_iff,terminal_count_guard_iff,positiveB_iff,decide_eq_true_eq,
    nodeB_iff,terminalNodeB_false_iff,FreshDomain,and_assoc]

/-- Computable AST parser + finite guard. No source/target preservation theorem
or source active-minimum search participates in this executable definition. -/
def executableFresh? (raw : Json) (u v : String) : Option Data := do
  let g ← graph? raw
  if freshGuardB g u v then some g else none

theorem executableFresh_iff (raw : Json) (u v : String) (g : Data) :
    executableFresh? raw u v = some g ↔ GraphDenotes raw g ∧ FreshDomain g u v := by
  change (graph? raw).bind (fun h => if freshGuardB h u v then some h else none) = some g ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨h,hh,hcond⟩
    split_ifs at hcond with hv
    · have he : h = g := Option.some.inj hcond
      subst g
      exact ⟨graph_sound hh,(freshGuardB_iff h u v).mp hv⟩
  · rintro ⟨hg,hv⟩
    exact ⟨g,graph_complete hg,if_pos ((freshGuardB_iff g u v).mpr hv)⟩

noncomputable section
open scoped Classical

/-- Logical Option specification with Classical finite-predicate decidability.
It is NOT an executable Python/Boolean validator correspondence theorem.
An explicitly computational guard and its runtime dictionary are unpaid. -/
def validatedFresh? (raw : Json) (u v : String) : Option Data := do
  let g ← graph? raw
  if FreshDomain g u v then some g else none

theorem validatedFresh_iff (raw : Json) (u v : String) (g : Data) :
    validatedFresh? raw u v = some g ↔ GraphDenotes raw g ∧ FreshDomain g u v := by
  change (graph? raw).bind (fun h => if FreshDomain h u v then some h else none) = some g ↔ _
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨h,hh,hcond⟩
    split_ifs at hcond with hv
    · have he : h = g := Option.some.inj hcond
      subst g
      exact ⟨graph_sound hh,hv⟩
  · rintro ⟨hg,hv⟩
    exact ⟨g,graph_complete hg,if_pos hv⟩

theorem executableFresh_eq_validatedFresh (raw : Json) (u v : String) :
    executableFresh? raw u v = validatedFresh? raw u v := by
  apply Option.eq_of_eq_some
  intro g
  exact (executableFresh_iff raw u v g).trans (validatedFresh_iff raw u v g).symm

theorem executableFresh_reject_nonpositive (raw : Json) (g : Data) (u v : String)
    (hd : graph? raw = some g) (r : Row) (hr : r ∈ g.weighted_edges) (hz : r.weight ≤ 0) :
    executableFresh? raw u v = none := by
  have hn : ¬ FreshDomain g u v := by
    intro h
    exact (not_lt_of_ge hz) (h.2.1 r hr)
  rw [executableFresh_eq_validatedFresh]
  simp [validatedFresh?,hd,hn]

theorem executableFresh_reject_terminal_collision (raw : Json) (g : Data) (u v : String)
    (hd : graph? raw = some g) (hu : u ∈ terminals g) (hv : v ∈ terminals g) :
    executableFresh? raw u v = none := by
  have hn : ¬ FreshDomain g u v := by
    intro h
    exact h.2.2.2.2.2.elim (fun hnu => hnu hu) (fun hnv => hnv hv)
  rw [executableFresh_eq_validatedFresh]
  simp [validatedFresh?,hd,hn]

/-! Actual return through P437: no fresh names, graph equality, quotient laws,
decoding laws, minimum laws or target fingerprint are supplied as fields. -/

def quotientMap (g : Data) (u v : String) := FreshContractionEncoding.vertexMap (support g) u v
def targetGraph (g : Data) (u v : String) := ProgramContraction.graph (graph g) (quotientMap g u v)
def targetCapacity (g : Data) (u v : String) := ProgramContraction.capacity (graph g) (quotientMap g u v) (capacity g)

/-- Exact Fraction output values are constructed by rational summation over
the SAME canonical-pair fibers, not obtained by rounding the real readout. -/
def targetRationalCapacity (g : Data) (u v : String)
    (p : CanonicalEdges.Edge (FreshContractionEncoding.freshGraph (support g) u v (graph g))) : ℚ :=
  ∑ i : Occurrence g,
    if CanonicalEdges.key (FreshContractionEncoding.freshGraph (support g) u v (graph g)) i = p.val
    then rationalCapacity g i else 0

theorem targetRationalCapacity_cast (g : Data) (u v : String)
    (p : CanonicalEdges.Edge (FreshContractionEncoding.freshGraph (support g) u v (graph g))) :
    (targetRationalCapacity g u v p : ℝ) = targetCapacity g u v p := by
  unfold targetRationalCapacity targetCapacity ProgramContraction.capacity CanonicalEdges.capacity
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((if CanonicalEdges.key (FreshContractionEncoding.freshGraph (support g) u v (graph g)) i = p.val
      then rationalCapacity g i else 0 : ℚ) : ℝ) =
    if CanonicalEdges.key (FreshContractionEncoding.freshGraph (support g) u v (graph g)) i = p.val
      then (rationalCapacity g i : ℝ) else 0
  split_ifs <;> simp only [Rat.cast_zero]

theorem targetRationalCapacity_positive (g : Data) (hg : Positive g) (u v : String)
    (p : CanonicalEdges.Edge (FreshContractionEncoding.freshGraph (support g) u v (graph g))) :
    0 < targetRationalCapacity g u v p := by
  have hp : (0 : ℝ) < (targetRationalCapacity g u v p : ℝ) := by
    rw [targetRationalCapacity_cast]
    exact CanonicalEdges.capacity_pos
      (FreshContractionEncoding.freshGraph (support g) u v (graph g))
      (capacity g) (capacity_positive g hg) p
  exact_mod_cast hp

/-- A concrete unordered target-row relation, with exact rational weights.
Tuple order and rational-to-text serialization remain separate obligations. -/
def OutputRow (g : Data) (u v : String) (r : Row) : Prop :=
  ∃ p : CanonicalEdges.Edge (FreshContractionEncoding.freshGraph (support g) u v (graph g)),
    r.left = p.val.1.val ∧ r.right = p.val.2.val ∧ r.weight = targetRationalCapacity g u v p

theorem output_row_unique (g : Data) (u v : String) (r t : Row)
    (hr : OutputRow g u v r) (ht : OutputRow g u v t)
    (hl : r.left = t.left) (hrr : r.right = t.right) : r = t := by
  obtain ⟨p,hpl,hpr,hpw⟩ := hr
  obtain ⟨q,hql,hqr,hqw⟩ := ht
  have hpq : p = q := Subtype.ext (Prod.ext
    (Subtype.ext (hpl.symm.trans (hl.trans hql)))
    (Subtype.ext (hpr.symm.trans (hrr.trans hqr))))
  have hw : r.weight = t.weight := hpw.trans ((congrArg (targetRationalCapacity g u v) hpq).trans hqw.symm)
  cases r
  cases t
  cases hl
  cases hrr
  cases hw
  rfl

theorem fresh_outside_source (g : Data) (u v : String) :
    FreshContractionEncoding.freshLabel (support g) u v ∉ support g := FreshContractionEncoding.freshLabel_not_old (support g) u v

theorem target_terminal_injective (g : Data) (u v : String) (hg : FreshDomain g u v) :
    Function.Injective (FreshContractionEncoding.targetTerminalMap (support g) u v (terminalNode g)) := by
  apply FreshContractionEncoding.terminal_map_injective (support g) u v hg.2.2.2.1 hg.2.2.2.2.1 hg.2.2.1
    (terminalNode g) (terminalNode_injective g hg.1)
  rw [terminalSet_eq_boundary]
  rcases hg.2.2.2.2.2 with hu | hv
  · exact Or.inl (by simpa [boundary,FreshContractionEncoding.mem_liftSet] using hu)
  · exact Or.inr (by simpa [boundary,FreshContractionEncoding.mem_liftSet] using hv)

/-- Arbitrary signed capacities; canonicalization means loop deletion and full
parallel summation. The positive filter is justified only in positive subcases. -/
theorem target_assignment_cost (g : Data) (u v : String)
    (s : FreshContractionEncoding.Target (support g) u v → Bool) :
    CanonicalEdges.cutCost (targetGraph g u v) (targetCapacity g u v) s =
      ∑ i : Occurrence g, if s (quotientMap g u v ((graph g).source i)) ≠
        s (quotientMap g u v ((graph g).target i)) then capacity g i else 0 :=
  CanonicalEdges.cutCost_eq (FreshContractionEncoding.freshGraph (support g) u v (graph g)) (capacity g) s

/-- Proper source active minima supply EVERY label-compatible region,
including empty/full regions, at the full nonnegative original domain. -/
theorem decoded_complete_fingerprint (raw : Json) (g : Data)
    (hd : graph? raw = some g) (hvalid : TerminalValid g) (hg : Nonnegative g)
    (u v : String) (hu : u ∈ support g) (hv : v ∈ support g) (hne : u ≠ v)
    (hactive : ∀ A : Finset (Vertex g), A ⊆ boundary g → A ≠ ∅ → A ≠ boundary g →
      ∃ s : Cut (boundary g) A, Contraction.IsMinimum (graph g) (capacity g) s ∧
        s.val ⟨u,hu⟩ = s.val ⟨v,hv⟩) :
    GraphDenotes raw g ∧ TerminalValid g ∧ ∀ A : Finset (Vertex g), A ⊆ boundary g →
      minCut (targetGraph g u v) ((boundary g).image (quotientMap g u v))
        (A.image (quotientMap g u v)) (targetCapacity g u v) =
      minCut (graph g) (boundary g) A (capacity g) :=
  ⟨graph_sound hd,hvalid,
    FreshContractionEncoding.complete_fingerprint_of_proper_pair_minima (support g) u v hu hv hne (graph g)
      (capacity g) (capacity_nonnegative g hg) (boundary g) hactive⟩

/-- The checked decoder premises select the actual positive source category;
strict source minimum and pair equality pay uniqueness and full node retention.
This is the original native real readout, not a rational analytic surrogate. -/
theorem decoded_strict_return (raw : Json) (g : Data) (u v : String)
    (hd : executableFresh? raw u v = some g)
    (A : Finset (Vertex g)) (hA : A ⊆ boundary g)
    (s : Cut (boundary g) A) (hs : Contraction.IsStrictMinimum (graph g) (capacity g) s)
    (hpair : ∀ hu : u ∈ support g, ∀ hv : v ∈ support g, s.val ⟨u,hu⟩ = s.val ⟨v,hv⟩) :
    minCut (targetGraph g u v) ((boundary g).image (quotientMap g u v))
        (A.image (quotientMap g u v)) (targetCapacity g u v) =
      minCut (graph g) (boundary g) A (capacity g) ∧
    (∃ t : Cut ((boundary g).image (quotientMap g u v)) (A.image (quotientMap g u v)),
      Contraction.IsStrictMinimum (targetGraph g u v) (targetCapacity g u v) t) ∧
    (∀ e, 0 < targetCapacity g u v e) ∧
    FreshContractionEncoding.reconstructedSupport (support g) u v (graph g) (boundary g) = FreshContractionEncoding.targetSupport (support g) u v ∧
    FreshContractionEncoding.droppedSupport (support g) u v (graph g) (boundary g) = ∅ := by
  have hg := ((executableFresh_iff raw u v g).mp hd).2
  obtain ⟨hvalid,hpos,hne,hu,hv,hterm⟩ := hg
  have ht : (⟨u,hu⟩ : Vertex g) ∉ boundary g ∨ (⟨v,hv⟩ : Vertex g) ∉ boundary g := by
    simpa only [boundary,FreshContractionEncoding.mem_liftSet] using hterm
  have hp := hpair hu hv
  obtain ⟨hm,hstrict,hcapacity,_,_⟩ :=
    FreshContractionEncoding.canonical_strict_return (support g) u v hu hv hne (graph g) (capacity g)
      (capacity_positive g hpos) (boundary g) A hA ht s hs hp
  exact ⟨hm,⟨_,hstrict⟩,hcapacity,
    FreshContractionEncoding.reconstructedSupport_eq_target (support g) u v hu hv hne (graph g) (capacity g)
      (capacity_positive g hpos) (boundary g) A hA ht s hs hp,
    FreshContractionEncoding.no_dropped_support_of_strict (support g) u v hu hv hne (graph g) (capacity g)
      (capacity_positive g hpos) (boundary g) A hA ht s hs hp⟩

end
end SixBirdsQGGR.Moves.SourceGraphDecoding

end P4119_GraphCodec
/- P4119 END exact body: GraphCodec -/

/- ROOT P4123: additional absent historical DeltaStarReduction provider.
   The complete canonical scientific body is internal to this genuinely new owner. -/
section P4123_DeltaStar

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

end
end P4123_DeltaStar

/- P4119 BEGIN exact body: archived-development-record
   SHA256 13b73ed0efa56c38043507db11f0d02738313f69d94a56274bfcbcaa820187de -/
section P4119_TriangleStar

/-!
P4097 SOURCE ONLY; no elaboration or axiom check has been run.
The third import is the unchanged, SOURCE-ONLY P3962 candidate, to be supplied
by Root at this module name. This file does not replace any accepted provider.

Literal v3.delta_to_y / star_candidates / y_to_delta dictionary for a named
arbitrary finite ambient graph and an independent preexisting-star inverse.
The ambient graph may have arbitrary interior vertices and terminal labels.
Only the forward selected triangle excludes ambient rows on its three pairs;
the inverse retains and adds every preexisting ambient port-pair capacity.
Arbitrary edge-row and terminal-map permutations are included. Canonical input
rows are a structural admission condition, not a min-cut assumption.
All semantic claims use real minCut on FULL Boolean vertex assignments.
-/
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Moves.TriangleStarProgram
open CutGraph

def row (u v : String) (q : ℚ) : SourceGraphDecoding.Row := ⟨min u v, max u v, q⟩
def pair (r : SourceGraphDecoding.Row) : String × String := (min r.left r.right, max r.left r.right)
def rowCost (rs : List SourceGraphDecoding.Row) (s : String → Bool) : ℝ :=
  (rs.map (fun r => if s r.left ≠ s r.right then (r.weight : ℝ) else 0)).sum

@[simp] theorem pair_row (u v : String) (q : ℚ) :
    pair (row u v q) = (min u v, max u v) := by simp [pair, row]

theorem row_endpoints (u v x : String) (q : ℚ) :
    (row u v q).left = x ∨ (row u v q).right = x ↔ u = x ∨ v = x := by
  rcases le_total u v with h | h
  · simp [row, min_eq_left h, max_eq_right h]
  · simp [row, min_eq_right h, max_eq_left h, or_comm]

theorem row_cost (u v : String) (q : ℚ) (s : String → Bool) :
    (if s (row u v q).left ≠ s (row u v q).right then (q : ℝ) else 0) =
      if s u ≠ s v then (q : ℝ) else 0 := by
  rcases le_total u v with h | h
  · simp [row, min_eq_left h, max_eq_right h]
  · simp [row, min_eq_right h, max_eq_left h, ne_comm]

theorem row_nonloop (u v : String) (q : ℚ) (h : u ≠ v) :
    (row u v q).left ≠ (row u v q).right := ne_of_lt (min_lt_max.mpr h)

theorem pair_contains (r : SourceGraphDecoding.Row) (x : String) :
    (pair r).1 = x ∨ (pair r).2 = x ↔ r.left = x ∨ r.right = x := by
  exact row_endpoints r.left r.right x 0

theorem key_center_injective (z : String) :
    Function.Injective (fun u : String => (min u z,max u z)) := by
  intro u v h
  rcases le_total u z with hu | hu <;> rcases le_total v z with hv | hv
  · simpa only [min_eq_left hu,min_eq_left hv] using congrArg Prod.fst h
  · have h1 : u = z := by simpa only [min_eq_left hu,min_eq_right hv] using congrArg Prod.fst h
    have h2 : z = v := by simpa only [max_eq_right hu,max_eq_left hv] using congrArg Prod.snd h
    exact h1.trans h2
  · have h1 : z = v := by simpa only [min_eq_right hu,min_eq_left hv] using congrArg Prod.fst h
    have h2 : u = z := by simpa only [max_eq_left hu,max_eq_right hv] using congrArg Prod.snd h
    exact h2.trans h1
  · simpa only [max_eq_left hu,max_eq_left hv] using congrArg Prod.snd h

@[simp] theorem rowCost_append (rs ts : List SourceGraphDecoding.Row) (s : String → Bool) :
    rowCost (rs ++ ts) s = rowCost rs s + rowCost ts s := by
  simp [rowCost, List.map_append, List.sum_append]

structure Input (n m nt : ℕ) where
  graphName : String
  family : String
  ambient : CutGraph.Graph (Fin n) (Fin m)
  weight : Fin m → ℚ
  vertexName : Fin n → String
  centerLabel : String
  port : Fin 3 → Fin n
  terminal : Fin nt → Fin n
  label : Fin nt → String
  a : ℚ
  b : ℚ
  c : ℚ

variable {n m nt : ℕ}

def center (I : Input n m nt) : String := I.centerLabel

def generatedCenter (I : Input n m nt) : String :=
  "<Y:" ++ I.vertexName (I.port 0) ++ "+" ++ I.vertexName (I.port 1) ++
    "+" ++ I.vertexName (I.port 2) ++ ">"

def names (I : Input n m nt) : Finset String := Finset.univ.image I.vertexName
def terminals (I : Input n m nt) : Finset (Fin n) := Finset.univ.image I.terminal
def oldRows (I : Input n m nt) : List SourceGraphDecoding.Row := List.ofFn fun e : Fin m =>
  row (I.vertexName (I.ambient.source e)) (I.vertexName (I.ambient.target e)) (I.weight e)
def triangleRows (I : Input n m nt) : List SourceGraphDecoding.Row :=
  [row (I.vertexName (I.port 0)) (I.vertexName (I.port 1)) I.a,
   row (I.vertexName (I.port 0)) (I.vertexName (I.port 2)) I.b,
   row (I.vertexName (I.port 1)) (I.vertexName (I.port 2)) I.c]
def spokes (I : Input n m nt) : List SourceGraphDecoding.Row :=
  [row (I.vertexName (I.port 0)) (center I) (I.a + I.b),
   row (I.vertexName (I.port 1)) (center I) (I.a + I.c),
   row (I.vertexName (I.port 2)) (center I) (I.b + I.c)]

def source (I : Input n m nt) : SourceGraphDecoding.Data where
  name := I.graphName
  family := I.family
  boundaries := List.ofFn I.label
  boundary_nodes := List.ofFn fun i => (I.label i, I.vertexName (I.terminal i))
  weighted_edges := oldRows I ++ triangleRows I

/-- Rows passed to make_graph, before its ordering of canonical output tuples.
Every input row is already orientation-normalized. The exact pair sums and
positive filter are represented below, separately from list ordering. -/
def target (I : Input n m nt) : SourceGraphDecoding.Data where
  name := I.graphName ++ "_delta_y"
  family := I.family
  boundaries := (source I).boundaries
  boundary_nodes := (source I).boundary_nodes
  weighted_edges := oldRows I ++ spokes I

def selectedPairs (I : Input n m nt) : Finset (String × String) :=
  (triangleRows I).map pair |>.toFinset

def CanonicalRows (rs : List SourceGraphDecoding.Row) : Prop :=
  (∀ r ∈ rs, r.left < r.right) ∧ (rs.map pair).Nodup

/-- Entire explicit structural source domain. `old_canonical` excludes Python dict
overwrites. `fresh` is the actual v3 exception guard, with no replacement name.
`coverage` rules out invisible model vertices. `terminal_count` is the original
T7 terminal regime. All-terminal old graphs and singleton assignment carriers
are retained. The historical v2 active_cuts second-candidate indexing is a
separate runtime issue, not a premise of the mathematical generator law.
Unique minima are separate source premises. -/
structure CoreDomain (I : Input n m nt) : Prop where
  name_injective : Function.Injective I.vertexName
  ports_injective : Function.Injective I.port
  terminal_injective : Function.Injective I.terminal
  label_injective : Function.Injective I.label
  terminal_count : 2 ≤ nt
  positive : ∀ e, 0 < I.weight e
  a_positive : 0 < I.a
  b_positive : 0 < I.b
  c_positive : 0 < I.c
  old_canonical : CanonicalRows (oldRows I)
  ports_ordered : I.vertexName (I.port 0) < I.vertexName (I.port 1) ∧
    I.vertexName (I.port 1) < I.vertexName (I.port 2)
  fresh : center I ∉ names I
  coverage : ∀ v : Fin n, (∃ i, I.terminal i = v) ∨
    (∃ e, I.ambient.source e = v ∨ I.ambient.target e = v) ∨
    ∃ i : Fin 3, I.port i = v

/-- Extra forward-only conditions: the selected three pair keys are precisely
the selected triangle occurrences removed by delta_to_y. These conditions are
NOT imposed on the independently admissible inverse star input. -/
structure Domain (I : Input n m nt) : Prop extends CoreDomain I where
  literal_center : center I = generatedCenter I
  canonical : CanonicalRows (source I).weighted_edges
  ambient_avoids : ∀ r ∈ oldRows I, pair r ∉ selectedPairs I

/-- Literal source action before make_graph: remove by unordered pair, then
append the three exact Fraction sums. No electrical Y-delta formula occurs. -/
def forwardRows (I : Input n m nt) : List SourceGraphDecoding.Row :=
  (source I).weighted_edges.filter (fun r => pair r ∉ selectedPairs I) ++ spokes I

theorem forwardRows_eq (I : Input n m nt) (hI : Domain I) :
    forwardRows I = (target I).weighted_edges := by
  have ho : (oldRows I).filter (fun r => pair r ∉ selectedPairs I) = oldRows I := by
    apply List.filter_eq_self.mpr
    intro r hr
    simpa only [decide_eq_true_eq] using (hI.ambient_avoids r hr)
  have ht : (triangleRows I).filter (fun r => pair r ∉ selectedPairs I) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have hp : pair r ∈ selectedPairs I := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
    simp [hp]
  simp only [forwardRows, source, List.filter_append, ho, ht, List.append_nil, target]

theorem center_ne_name (I : Input n m nt) (hI : CoreDomain I) (v : Fin n) :
    center I ≠ I.vertexName v := by
  intro he
  apply hI.fresh
  rw [he]
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

theorem old_row_not_center (I : Input n m nt) (hI : CoreDomain I)
    (r : SourceGraphDecoding.Row) (hr : r ∈ oldRows I) : r.left ≠ center I ∧ r.right ≠ center I := by
  obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hr
  rcases le_total (I.vertexName (I.ambient.source e)) (I.vertexName (I.ambient.target e)) with h | h
  · simpa [row, min_eq_left h, max_eq_right h] using
      ⟨(center_ne_name I hI (I.ambient.source e)).symm,
       (center_ne_name I hI (I.ambient.target e)).symm⟩
  · simpa [row, min_eq_right h, max_eq_left h] using
      ⟨(center_ne_name I hI (I.ambient.target e)).symm,
       (center_ne_name I hI (I.ambient.source e)).symm⟩

/-- Literal inverse center-incidence test: degree three counts the original
row occurrences, and no ambient row is removed. -/
theorem center_incident_rows (I : Input n m nt) (hI : CoreDomain I) :
    (target I).weighted_edges.filter (fun r => r.left = center I ∨ r.right = center I) =
      spokes I := by
  have ho : (oldRows I).filter (fun r => r.left = center I ∨ r.right = center I) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨hl,hr'⟩ := old_row_not_center I hI r hr
    simp [hl,hr']
  have hs : (spokes I).filter (fun r => r.left = center I ∨ r.right = center I) = spokes I := by
    apply List.filter_eq_self.mpr
    intro r hr
    have he : r.left = center I ∨ r.right = center I := by
      simp only [spokes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact (row_endpoints _ _ _ _).mpr (Or.inr rfl)
    simpa only [decide_eq_true_eq] using he
  simp only [target, List.filter_append, ho, hs, List.nil_append]

theorem inverse_degree_three (I : Input n m nt) (hI : CoreDomain I) :
    ((target I).weighted_edges.filter
      (fun r => r.left = center I ∨ r.right = center I)).length = 3 := by
  rw [center_incident_rows I hI]
  rfl

def otherEndpoint (z : String) (r : SourceGraphDecoding.Row) : String :=
  if r.left = z then r.right else r.left

theorem otherEndpoint_row (u z : String) (q : ℚ) (h : u ≠ z) :
    otherEndpoint z (row u z q) = u := by
  rcases le_total u z with hu | hu
  · simp [otherEndpoint,row,min_eq_left hu,max_eq_right hu,h]
  · simp [otherEndpoint,row,min_eq_right hu,max_eq_left hu]

/-- Precisely the three neighbor/Fraction tuples consumed by star_candidates.
Canonical row orientation does not change which endpoint is the neighbor. -/
theorem incident_neighbors (I : Input n m nt) (hI : CoreDomain I) :
    (((target I).weighted_edges.filter (fun r => r.left = center I ∨ r.right = center I)).map
      (fun r => (otherEndpoint (center I) r,r.weight))) =
      [(I.vertexName (I.port 0),I.a+I.b),
       (I.vertexName (I.port 1),I.a+I.c),
       (I.vertexName (I.port 2),I.b+I.c)] := by
  rw [center_incident_rows I hI]
  simp only [spokes,List.map_cons,List.map_nil]
  simp only [otherEndpoint_row _ _ _ (center_ne_name I hI (I.port 0)).symm,
    otherEndpoint_row _ _ _ (center_ne_name I hI (I.port 1)).symm,
    otherEndpoint_row _ _ _ (center_ne_name I hI (I.port 2)).symm]
  rfl

theorem incident_neighbors_ordered (I : Input n m nt) (hI : CoreDomain I) :
    ([(I.vertexName (I.port 0),I.a+I.b),
      (I.vertexName (I.port 1),I.a+I.c),
      (I.vertexName (I.port 2),I.b+I.c)] : List (String × ℚ)).Pairwise
        (fun x y => x.1 < y.1) := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact hI.ports_ordered.1
    · exact hI.ports_ordered.1.trans hI.ports_ordered.2
  · intro x hx
    have he := List.mem_singleton.mp hx
    subst x
    exact hI.ports_ordered.2
  · intro x hx
    cases hx

def halfA (s0 s1 s2 : ℚ) : ℚ := (s0+s1-s2)/2
def halfB (s0 s1 s2 : ℚ) : ℚ := (s0+s2-s1)/2
def halfC (s0 s1 s2 : ℚ) : ℚ := (s1+s2-s0)/2

theorem inverse_fraction_return (a b c : ℚ) :
    halfA (a+b) (a+c) (b+c) = a ∧
    halfB (a+b) (a+c) (b+c) = b ∧
    halfC (a+b) (a+c) (b+c) = c := by
  dsimp [halfA, halfB, halfC]
  constructor
  · ring
  constructor <;> ring

/-- Every strict admissible rational star triple is in the independent inverse
family. Ambient port-pair edges do not occur in these equations. -/
theorem half_recombination (s0 s1 s2 : ℚ) :
    halfA s0 s1 s2 + halfB s0 s1 s2 = s0 ∧
    halfA s0 s1 s2 + halfC s0 s1 s2 = s1 ∧
    halfB s0 s1 s2 + halfC s0 s1 s2 = s2 := by
  dsimp [halfA,halfB,halfC]
  constructor
  · ring
  constructor <;> ring

theorem half_positive_iff (s0 s1 s2 : ℚ) :
    (0 < halfA s0 s1 s2 ∧ 0 < halfB s0 s1 s2 ∧ 0 < halfC s0 s1 s2) ↔
      s2 < s0+s1 ∧ s1 < s0+s2 ∧ s0 < s1+s2 := by
  dsimp [halfA,halfB,halfC]
  constructor
  · rintro ⟨ha,hb,hc⟩
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨ha,hb,hc⟩
    constructor
    · linarith
    constructor <;> linarith

theorem inverse_positive_branch (I : Input n m nt) (hI : CoreDomain I) :
    0 < halfA (I.a+I.b) (I.a+I.c) (I.b+I.c) ∧
    0 < halfB (I.a+I.b) (I.a+I.c) (I.b+I.c) ∧
    0 < halfC (I.a+I.b) (I.a+I.c) (I.b+I.c) := by
  obtain ⟨ha,hb,hc⟩ := inverse_fraction_return I.a I.b I.c
  rw [ha,hb,hc]
  exact ⟨hI.a_positive,hI.b_positive,hI.c_positive⟩

def inverseRows (I : Input n m nt) : List SourceGraphDecoding.Row :=
  (target I).weighted_edges.filter (fun r => r.left ≠ center I ∧ r.right ≠ center I) ++
    [row (I.vertexName (I.port 0)) (I.vertexName (I.port 1))
        (halfA (I.a+I.b) (I.a+I.c) (I.b+I.c)),
     row (I.vertexName (I.port 0)) (I.vertexName (I.port 2))
        (halfB (I.a+I.b) (I.a+I.c) (I.b+I.c)),
     row (I.vertexName (I.port 1)) (I.vertexName (I.port 2))
        (halfC (I.a+I.b) (I.a+I.c) (I.b+I.c))]

def inverseAdditions (I : Input n m nt) : List SourceGraphDecoding.Row :=
  [row (I.vertexName (I.port 0)) (I.vertexName (I.port 1))
      (halfA (I.a+I.b) (I.a+I.c) (I.b+I.c)),
   row (I.vertexName (I.port 0)) (I.vertexName (I.port 2))
      (halfB (I.a+I.b) (I.a+I.c) (I.b+I.c)),
   row (I.vertexName (I.port 1)) (I.vertexName (I.port 2))
      (halfC (I.a+I.b) (I.a+I.c) (I.b+I.c))]

theorem inverseRows_eq (I : Input n m nt) (hI : CoreDomain I) :
    inverseRows I = (source I).weighted_edges := by
  have ho : (oldRows I).filter (fun r => r.left ≠ center I ∧ r.right ≠ center I) = oldRows I := by
    apply List.filter_eq_self.mpr
    intro r hr
    simpa only [decide_eq_true_eq] using (old_row_not_center I hI r hr)
  have hs : (spokes I).filter (fun r => r.left ≠ center I ∧ r.right ≠ center I) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have he : r.left = center I ∨ r.right = center I := by
      simp only [spokes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact (row_endpoints _ _ _ _).mpr (Or.inr rfl)
    rcases he with he | he <;> simp [he]
  obtain ⟨ha,hb,hc⟩ := inverse_fraction_return I.a I.b I.c
  simp only [inverseRows, target, List.filter_append, ho, hs, List.append_nil, ha,hb,hc,
    source, triangleRows]

/-- The inverse restores weights and endpoints, while preserving the source's
actual suffix accumulation. No full Graph object/name roundtrip is asserted. -/
def inverseTarget (I : Input n m nt) : SourceGraphDecoding.Data where
  name := (target I).name ++ "_y_delta"
  family := (target I).family
  boundaries := (target I).boundaries
  boundary_nodes := (target I).boundary_nodes
  weighted_edges := inverseRows I

theorem inverse_payload (I : Input n m nt) (hI : CoreDomain I) :
    (inverseTarget I).name = I.graphName ++ "_delta_y" ++ "_y_delta" ∧
    (inverseTarget I).family = (source I).family ∧
    (inverseTarget I).boundaries = (source I).boundaries ∧
    (inverseTarget I).boundary_nodes = (source I).boundary_nodes ∧
    (inverseTarget I).weighted_edges = (source I).weighted_edges :=
  ⟨rfl,rfl,rfl,rfl,inverseRows_eq I hI⟩

def oldReal (I : Input n m nt) : Fin m → ℝ := fun e => (I.weight e : ℝ)
def triangleGraph (I : Input n m nt) := DeltaStar.triangleGraph I.ambient I.port
def triangleReal (I : Input n m nt) := DeltaStar.triangleCapacity (oldReal I) (I.a:ℝ) (I.b:ℝ) (I.c:ℝ)
def starGraph (I : Input n m nt) := DeltaStar.starGraph I.ambient I.port
def starReal (I : Input n m nt) :=
  DeltaStar.starCapacity (oldReal I) ((I.a:ℝ)+I.b) ((I.a:ℝ)+I.c) ((I.b:ℝ)+I.c)
def starName (I : Input n m nt) : Option (Fin n) → String
  | none => center I
  | some v => I.vertexName v

theorem oldRows_cost (I : Input n m nt) (s : String → Bool) :
    rowCost (oldRows I) s = DeltaStar.cost I.ambient (oldReal I) (fun v => s (I.vertexName v)) := by
  simp only [rowCost, oldRows, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro e _
  exact row_cost _ _ _ s

theorem source_rows_cost (I : Input n m nt) (s : String → Bool) :
    rowCost (source I).weighted_edges s =
      DeltaStar.cost (triangleGraph I) (triangleReal I) (fun v => s (I.vertexName v)) := by
  unfold triangleGraph triangleReal
  rw [DeltaStar.triangle_cost_split]
  simp only [source, rowCost_append, oldRows_cost]
  congr 1
  simp only [rowCost, triangleRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hw (u v : String) (q : ℚ) : (row u v q).weight = q := rfl
  simp only [hw,row_cost, DeltaStar.triangleResponse]
  ring

theorem target_rows_cost (I : Input n m nt) (s : String → Bool) :
    rowCost (target I).weighted_edges s =
      DeltaStar.cost (starGraph I) (starReal I) (fun v => s (starName I v)) := by
  unfold starGraph starReal
  rw [DeltaStar.star_cost_split]
  simp only [target, rowCost_append, oldRows_cost, starName]
  congr 1
  simp only [rowCost, spokes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hw (u v : String) (q : ℚ) : (row u v q).weight = q := rfl
  simp only [hw]
  simp only [row_cost]
  simp only [Rat.cast_add, DeltaStar.starCost, ne_comm]
  ring

/-- Exact whole-support dictionary, not a smaller selected terminal graph. -/
theorem source_support (I : Input n m nt) (hI : CoreDomain I) (x : String) :
    x ∈ SourceGraphDecoding.support (source I) ↔ ∃ v : Fin n, I.vertexName v = x := by
  rw [SourceGraphDecoding.mem_support]
  constructor
  · rintro (⟨p,hp,hx⟩ | ⟨r,hr,hx⟩)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨I.terminal i,hx⟩
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hr
        rcases (row_endpoints _ _ _ _).mp hx with h | h
        · exact ⟨I.ambient.source e,h⟩
        · exact ⟨I.ambient.target e,h⟩
      · simp only [triangleRows, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          rcases (row_endpoints _ _ _ _).mp hx with h | h
        · exact ⟨I.port 0,h⟩
        · exact ⟨I.port 1,h⟩
        · exact ⟨I.port 0,h⟩
        · exact ⟨I.port 2,h⟩
        · exact ⟨I.port 1,h⟩
        · exact ⟨I.port 2,h⟩
  · rintro ⟨v,rfl⟩
    rcases hI.coverage v with ⟨i,hi⟩ | ⟨e,he | he⟩ | ⟨i,hi⟩
    · left
      exact ⟨(I.label i,I.vertexName (I.terminal i)),List.mem_ofFn.mpr ⟨i,rfl⟩,congrArg I.vertexName hi⟩
    · right
      refine ⟨_,List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨e,rfl⟩)),?_⟩
      exact (row_endpoints _ _ _ _).mpr (Or.inl (congrArg I.vertexName he))
    · right
      refine ⟨_,List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨e,rfl⟩)),?_⟩
      exact (row_endpoints _ _ _ _).mpr (Or.inr (congrArg I.vertexName he))
    · subst v
      fin_cases i
      · exact Or.inr ⟨row (I.vertexName (I.port 0)) (I.vertexName (I.port 1)) I.a,
          by simp [source,triangleRows],(row_endpoints _ _ _ _).mpr (Or.inl rfl)⟩
      · exact Or.inr ⟨row (I.vertexName (I.port 0)) (I.vertexName (I.port 1)) I.a,
          by simp [source,triangleRows],(row_endpoints _ _ _ _).mpr (Or.inr rfl)⟩
      · exact Or.inr ⟨row (I.vertexName (I.port 0)) (I.vertexName (I.port 2)) I.b,
          by simp [source,triangleRows],(row_endpoints _ _ _ _).mpr (Or.inr rfl)⟩

theorem starName_injective (I : Input n m nt) (hI : CoreDomain I) :
    Function.Injective (starName I) := by
  intro v w h
  cases v with
  | none =>
    cases w with
    | none => rfl
    | some w => exact (center_ne_name I hI w h).elim
  | some v =>
    cases w with
    | none => exact (center_ne_name I hI v h.symm).elim
    | some w => exact congrArg some (hI.name_injective h)

theorem target_support (I : Input n m nt) (hI : CoreDomain I) (x : String) :
    x ∈ SourceGraphDecoding.support (target I) ↔ ∃ v : Option (Fin n), starName I v = x := by
  rw [SourceGraphDecoding.mem_support]
  constructor
  · rintro (⟨p,hp,hx⟩ | ⟨r,hr,hx⟩)
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨some (I.terminal i),hx⟩
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨e,rfl⟩ := List.mem_ofFn.mp hr
        rcases (row_endpoints _ _ _ _).mp hx with h | h
        · exact ⟨some (I.ambient.source e),h⟩
        · exact ⟨some (I.ambient.target e),h⟩
      · simp only [spokes, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          rcases (row_endpoints _ _ _ _).mp hx with h | h
        · exact ⟨some (I.port 0),h⟩
        · exact ⟨none,h⟩
        · exact ⟨some (I.port 1),h⟩
        · exact ⟨none,h⟩
        · exact ⟨some (I.port 2),h⟩
        · exact ⟨none,h⟩
  · rintro ⟨v,rfl⟩
    cases v with
    | none =>
      exact Or.inr ⟨row (I.vertexName (I.port 0)) (center I) (I.a+I.b),
        by simp [target,spokes],(row_endpoints _ _ _ _).mpr (Or.inr rfl)⟩
    | some v =>
      rcases hI.coverage v with ⟨i,hi⟩ | ⟨e,he | he⟩ | ⟨i,hi⟩
      · left
        exact ⟨(I.label i,I.vertexName (I.terminal i)),List.mem_ofFn.mpr ⟨i,rfl⟩,congrArg I.vertexName hi⟩
      · right
        refine ⟨_,List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨e,rfl⟩)),?_⟩
        exact (row_endpoints _ _ _ _).mpr (Or.inl (congrArg I.vertexName he))
      · right
        refine ⟨_,List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨e,rfl⟩)),?_⟩
        exact (row_endpoints _ _ _ _).mpr (Or.inr (congrArg I.vertexName he))
      · subst v
        fin_cases i
        · exact Or.inr ⟨row (I.vertexName (I.port 0)) (center I) (I.a+I.b),
            by simp [target,spokes],(row_endpoints _ _ _ _).mpr (Or.inl rfl)⟩
        · exact Or.inr ⟨row (I.vertexName (I.port 1)) (center I) (I.a+I.c),
            by simp [target,spokes],(row_endpoints _ _ _ _).mpr (Or.inl rfl)⟩
        · exact Or.inr ⟨row (I.vertexName (I.port 2)) (center I) (I.b+I.c),
            by simp [target,spokes],(row_endpoints _ _ _ _).mpr (Or.inl rfl)⟩

/-! The structural name dictionaries above now return to the ACTUAL P3962
finite graph. The following helpers contain no preservation assumptions as
stored data. Their cost hypotheses are discharged by the literal row sums. -/
def nameEquiv {W : Type*} (g : SourceGraphDecoding.Data) (f : W → String)
    (hinj : Function.Injective f) (hs : ∀ x, x ∈ SourceGraphDecoding.support g ↔ ∃ w, f w = x) :
    W ≃ SourceGraphDecoding.Vertex g := Equiv.ofBijective
  (fun w => ⟨f w,(hs _).mpr ⟨w,rfl⟩⟩)
  ⟨fun _ _ h => hinj (congrArg Subtype.val h), by
    intro x
    obtain ⟨w,hw⟩ := (hs x.val).mp x.property
    exact ⟨w,Subtype.ext hw⟩⟩

def sourceNames (I : Input n m nt) (hI : CoreDomain I) : Fin n ≃ SourceGraphDecoding.Vertex (source I) :=
  nameEquiv (source I) I.vertexName hI.name_injective (source_support I hI)
def targetNames (I : Input n m nt) (hI : CoreDomain I) : Option (Fin n) ≃ SourceGraphDecoding.Vertex (target I) :=
  nameEquiv (target I) (starName I) (starName_injective I hI) (target_support I hI)

def namedCut {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (e : U ≃ W) (T A : Finset U) : Cut T A ≃ Cut (T.image e) (A.image e) where
  toFun s := ⟨fun v => s.val (e.symm v), by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    simpa using s.property u hu⟩
  invFun t := ⟨fun v => t.val (e v), by
    intro v hv
    simpa using t.property (e v) (Finset.mem_image.mpr ⟨v,hv,rfl⟩)⟩
  left_inv s := by apply Subtype.ext; funext v; simp
  right_inv s := by apply Subtype.ext; funext v; simp

def stringBits {W : Type*} (g : SourceGraphDecoding.Data) (e : W ≃ SourceGraphDecoding.Vertex g) (s : W → Bool) (x : String) : Bool :=
  if hx : x ∈ SourceGraphDecoding.support g then s (e.symm ⟨x,hx⟩) else false

@[simp] theorem stringBits_name {W : Type*} (g : SourceGraphDecoding.Data) (e : W ≃ SourceGraphDecoding.Vertex g)
    (s : W → Bool) (w : W) : stringBits g e s (e w).val = s w := by
  simp [stringBits]

theorem actual_rows_cost (g : SourceGraphDecoding.Data) (s : String → Bool) :
    DeltaStar.cost (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) (fun x => s x.val) = rowCost g.weighted_edges s := by
  change (∑ i : Fin g.weighted_edges.length,
    if s (g.weighted_edges.get i).left ≠ s (g.weighted_edges.get i).right
      then ((g.weighted_edges.get i).weight : ℝ) else 0) = _
  simpa only [rowCost,List.map_ofFn,List.sum_ofFn] using
    congrArg (fun rs : List SourceGraphDecoding.Row => rowCost rs s) (List.ofFn_get g.weighted_edges)

theorem native_transport {U W E F : Type*}
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [Fintype E] [Fintype F]
    (G : CutGraph.Graph U E) (H : CutGraph.Graph W F) (c : E → ℝ) (d : F → ℝ)
    (e : U ≃ W) (T A : Finset U)
    (hc : ∀ s : Cut T A, DeltaStar.cost H d (namedCut e T A s).val = DeltaStar.cost G c s.val) :
    minCut H (T.image e) (A.image e) d = minCut G T A c := by
  apply le_antisymm
  · apply (le_minCut_iff _ _ _ _ _).mpr
    intro s
    exact (minCut_le H _ _ d (namedCut e T A s)).trans_eq (hc s)
  · apply (le_minCut_iff _ _ _ _ _).mpr
    intro t
    obtain ⟨s,rfl⟩ := (namedCut e T A).surjective t
    change minCut G T A c ≤ DeltaStar.cost H d (namedCut e T A s).val
    rw [hc]
    exact minCut_le G T A c s

theorem strict_transport {U W E F : Type*}
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [Fintype E] [Fintype F]
    (G : CutGraph.Graph U E) (H : CutGraph.Graph W F) (c : E → ℝ) (d : F → ℝ)
    (e : U ≃ W) (T A : Finset U)
    (hc : ∀ s : Cut T A, DeltaStar.cost H d (namedCut e T A s).val = DeltaStar.cost G c s.val)
    (s : Cut T A) :
    DeltaStar.IsStrictMinimum H d (namedCut e T A s) ↔ DeltaStar.IsStrictMinimum G c s := by
  constructor
  · intro hs t ht
    have h := hs (namedCut e T A t) (fun he => ht ((namedCut e T A).injective he))
    simpa only [hc] using h
  · intro hs t ht
    obtain ⟨u,rfl⟩ := (namedCut e T A).surjective t
    rw [hc,hc]
    exact hs u (fun he => ht (congrArg (namedCut e T A) he))

theorem source_cut_cost (I : Input n m nt) (hI : CoreDomain I)
    (T A : Finset (Fin n)) (s : Cut T A) :
    DeltaStar.cost (SourceGraphDecoding.graph (source I)) (SourceGraphDecoding.capacity (source I))
      (namedCut (sourceNames I hI) T A s).val = DeltaStar.cost (triangleGraph I) (triangleReal I) s.val := by
  let f := stringBits (source I) (sourceNames I hI) s.val
  have hf : ∀ v, f (I.vertexName v) = s.val v :=
    fun v => stringBits_name (source I) (sourceNames I hI) s.val v
  have he : (namedCut (sourceNames I hI) T A s).val =
      fun x => f x.val := by
    funext x
    simp [f,stringBits,namedCut]
  rw [he, actual_rows_cost, source_rows_cost]
  congr 1
  funext v
  exact hf v

theorem target_cut_cost (I : Input n m nt) (hI : CoreDomain I)
    (T A : Finset (Option (Fin n))) (s : Cut T A) :
    DeltaStar.cost (SourceGraphDecoding.graph (target I)) (SourceGraphDecoding.capacity (target I))
      (namedCut (targetNames I hI) T A s).val = DeltaStar.cost (starGraph I) (starReal I) s.val := by
  let f := stringBits (target I) (targetNames I hI) s.val
  have hf : ∀ v, f (starName I v) = s.val v :=
    fun v => stringBits_name (target I) (targetNames I hI) s.val v
  have he : (namedCut (targetNames I hI) T A s).val =
      fun x => f x.val := by
    funext x
    simp [f,stringBits,namedCut]
  rw [he, actual_rows_cost, target_rows_cost]
  congr 1
  funext v
  exact hf v

def sourceNative (I : Input n m nt) (hI : CoreDomain I) (A : Finset (Fin n)) : ℝ :=
  minCut (SourceGraphDecoding.graph (source I)) ((terminals I).image (sourceNames I hI))
    (A.image (sourceNames I hI)) (SourceGraphDecoding.capacity (source I))
def targetNative (I : Input n m nt) (hI : CoreDomain I) (A : Finset (Fin n)) : ℝ :=
  minCut (SourceGraphDecoding.graph (target I)) ((DeltaStar.liftedSet (terminals I)).image (targetNames I hI))
    ((DeltaStar.liftedSet A).image (targetNames I hI)) (SourceGraphDecoding.capacity (target I))

theorem source_boundary (I : Input n m nt) (hI : CoreDomain I) :
    (terminals I).image (sourceNames I hI) = SourceGraphDecoding.boundary (source I) := by
  ext x
  rw [Finset.mem_image]
  simp only [SourceGraphDecoding.boundary,FreshContractionEncoding.mem_liftSet]
  change (∃ v ∈ terminals I, sourceNames I hI v = x) ↔
    x.val ∈ SourceGraphDecoding.terminals (source I)
  constructor
  · rintro ⟨v,hv,hx⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨(I.label i,I.vertexName (I.terminal i)),List.mem_ofFn.mpr ⟨i,rfl⟩,
      congrArg Subtype.val hx⟩
  · intro hx
    obtain ⟨p,hp,hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨I.terminal i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,Subtype.ext hpx⟩

theorem target_boundary (I : Input n m nt) (hI : CoreDomain I) :
    (DeltaStar.liftedSet (terminals I)).image (targetNames I hI) = SourceGraphDecoding.boundary (target I) := by
  ext x
  rw [Finset.mem_image]
  simp only [SourceGraphDecoding.boundary,FreshContractionEncoding.mem_liftSet]
  change (∃ v ∈ DeltaStar.liftedSet (terminals I), targetNames I hI v = x) ↔
    x.val ∈ SourceGraphDecoding.terminals (target I)
  constructor
  · rintro ⟨v,hv,hx⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨(I.label i,I.vertexName (I.terminal i)),List.mem_ofFn.mpr ⟨i,rfl⟩,
      congrArg Subtype.val hx⟩
  · intro hx
    obtain ⟨p,hp,hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨some (I.terminal i),Finset.mem_image.mpr
      ⟨I.terminal i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩,Subtype.ext hpx⟩

theorem source_terminal_valid (I : Input n m nt) (hI : CoreDomain I) :
    SourceGraphDecoding.TerminalValid (source I) := by
  apply (SourceGraphDecoding.terminal_valid_iff _).mpr
  have hl : (List.ofFn I.label).Nodup := List.nodup_ofFn.mpr hI.label_injective
  have hn : (List.ofFn (fun i => I.vertexName (I.terminal i))).Nodup :=
    List.nodup_ofFn.mpr (hI.name_injective.comp hI.terminal_injective)
  simp only [source, List.map_ofFn]
  exact ⟨hl,hl,rfl,hn⟩

theorem target_terminal_valid (I : Input n m nt) (hI : CoreDomain I) :
    SourceGraphDecoding.TerminalValid (target I) := source_terminal_valid I hI

theorem center_nonterminal (I : Input n m nt) (hI : CoreDomain I) :
    center I ∉ SourceGraphDecoding.terminals (target I) := by
  intro h
  simp only [SourceGraphDecoding.terminals,target,source,List.map_ofFn,
    List.mem_toFinset,List.mem_ofFn] at h
  obtain ⟨i,hi⟩ := h
  exact center_ne_name I hI (I.terminal i) hi.symm

theorem literal_fresh_guard (I : Input n m nt) (hI : CoreDomain I) :
    center I ∉ SourceGraphDecoding.support (source I) := by
  intro h
  obtain ⟨v,hv⟩ := (source_support I hI _).mp h
  exact center_ne_name I hI v hv.symm

/-- Every target terminal subset, not just a hand-picked list, returns to an
old terminal subset. This pays the image-region applicability obligation. -/
theorem target_region_surjective (I : Input n m nt) (hI : CoreDomain I)
    (B : Finset (SourceGraphDecoding.Vertex (target I)))
    (hB : B ⊆ SourceGraphDecoding.boundary (target I)) :
    ∃ A : Finset (Fin n), A ⊆ terminals I ∧
      (DeltaStar.liftedSet A).image (targetNames I hI) = B := by
  let B' : Finset (Option (Fin n)) := Finset.univ.filter (fun v => targetNames I hI v ∈ B)
  have hb : B' ⊆ DeltaStar.liftedSet (terminals I) := by
    intro v hv
    have hv' : targetNames I hI v ∈ B := (Finset.mem_filter.mp hv).2
    have hm := hB hv'
    rw [← target_boundary I hI] at hm
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hm
    exact (targetNames I hI).injective he ▸ hw
  obtain ⟨A,hA,hAB⟩ := DeltaStar.target_region_image (terminals I) B' hb
  refine ⟨A,hA,?_⟩
  rw [hAB]
  ext x
  constructor
  · rintro hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hv).2
  · intro hx
    refine Finset.mem_image.mpr ⟨(targetNames I hI).symm x,?_,by simp⟩
    simp only [B',Finset.mem_filter,Finset.mem_univ,true_and,Equiv.apply_symm_apply]
    exact hx

/-- Main literal graph/real semantic return. Every region is covered, including
empty/full; no target fingerprint or target active-minimum field is supplied. -/
theorem complete_fingerprint (I : Input n m nt) (hI : CoreDomain I) (A : Finset (Fin n)) :
    sourceNative I hI A = targetNative I hI A := by
  have hs := native_transport (triangleGraph I) (SourceGraphDecoding.graph (source I)) (triangleReal I)
    (SourceGraphDecoding.capacity (source I)) (sourceNames I hI) (terminals I) A (source_cut_cost I hI _ _)
  have ht := native_transport (starGraph I) (SourceGraphDecoding.graph (target I)) (starReal I)
    (SourceGraphDecoding.capacity (target I)) (targetNames I hI) (DeltaStar.liftedSet (terminals I)) (DeltaStar.liftedSet A)
    (target_cut_cost I hI _ _)
  have ha : 0 < (I.a : ℝ) := Rat.cast_pos.mpr hI.a_positive
  have hb : 0 < (I.b : ℝ) := Rat.cast_pos.mpr hI.b_positive
  have hc : 0 < (I.c : ℝ) := Rat.cast_pos.mpr hI.c_positive
  exact hs.trans ((DeltaStar.complete_fingerprint I.ambient I.port (oldReal I)
    I.a I.b I.c ha.le hb.le hc.le (terminals I) A).trans ht.symm)

theorem unique_active_return (I : Input n m nt) (hI : CoreDomain I) (A : Finset (Fin n)) :
    (∃ s : Cut ((terminals I).image (sourceNames I hI)) (A.image (sourceNames I hI)),
      DeltaStar.IsStrictMinimum (SourceGraphDecoding.graph (source I)) (SourceGraphDecoding.capacity (source I)) s) ↔
    ∃ t : Cut ((DeltaStar.liftedSet (terminals I)).image (targetNames I hI))
        ((DeltaStar.liftedSet A).image (targetNames I hI)),
      DeltaStar.IsStrictMinimum (SourceGraphDecoding.graph (target I)) (SourceGraphDecoding.capacity (target I)) t := by
  have ha : 0 < (I.a : ℝ) := Rat.cast_pos.mpr hI.a_positive
  have hb : 0 < (I.b : ℝ) := Rat.cast_pos.mpr hI.b_positive
  have hc : 0 < (I.c : ℝ) := Rat.cast_pos.mpr hI.c_positive
  have hh := DeltaStar.exists_strict_iff I.ambient I.port (oldReal I) I.a I.b I.c ha hb hc (terminals I) A
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨u,rfl⟩ := (namedCut (sourceNames I hI) (terminals I) A).surjective s
    have hu := (strict_transport _ _ _ _ _ _ _ (source_cut_cost I hI _ _) u).mp hs
    obtain ⟨v,hv⟩ := hh.mp ⟨u,hu⟩
    exact ⟨namedCut (targetNames I hI) _ _ v,
      (strict_transport _ _ _ _ _ _ _ (target_cut_cost I hI _ _) v).mpr hv⟩
  · rintro ⟨t,ht⟩
    obtain ⟨v,rfl⟩ := (namedCut (targetNames I hI) (DeltaStar.liftedSet (terminals I)) (DeltaStar.liftedSet A)).surjective t
    have hv := (strict_transport _ _ _ _ _ _ _ (target_cut_cost I hI _ _) v).mp ht
    obtain ⟨u,hu⟩ := hh.mpr ⟨v,hv⟩
    exact ⟨namedCut (sourceNames I hI) _ _ u,
      (strict_transport _ _ _ _ _ _ _ (source_cut_cost I hI _ _) u).mpr hu⟩

/-- Actual make_graph endpoint grouping, exact Fraction fiber sum and positive
filter. It is a constructed output table, not a stored response law. -/
def outputQ (I : Input n m nt) (p : CanonicalEdges.Edge (SourceGraphDecoding.graph (target I))) : ℚ :=
  ∑ e : SourceGraphDecoding.Occurrence (target I),
    if CanonicalEdges.key (SourceGraphDecoding.graph (target I)) e = p.val then SourceGraphDecoding.rationalCapacity (target I) e else 0

theorem outputQ_cast (I : Input n m nt) (p : CanonicalEdges.Edge (SourceGraphDecoding.graph (target I))) :
    (outputQ I p : ℝ) = CanonicalEdges.capacity (SourceGraphDecoding.graph (target I)) (SourceGraphDecoding.capacity (target I)) p := by
  unfold outputQ CanonicalEdges.capacity SourceGraphDecoding.capacity
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp only [Rat.cast_zero]

theorem target_positive (I : Input n m nt) (hI : CoreDomain I) :
    ∀ e : SourceGraphDecoding.Occurrence (target I), 0 < SourceGraphDecoding.capacity (target I) e := by
  intro e
  have hr := List.get_mem (target I).weighted_edges e
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hr
    change 0 < (((target I).weighted_edges.get e).weight : ℝ)
    rw [← hi]
    exact Rat.cast_pos.mpr (hI.positive i)
  · simp only [spokes,List.mem_cons,List.not_mem_nil,or_false] at hr
    change 0 < (((target I).weighted_edges.get e).weight : ℝ)
    rcases hr with he | he | he <;> rw [he]
    · exact Rat.cast_pos.mpr (add_pos hI.a_positive hI.b_positive)
    · exact Rat.cast_pos.mpr (add_pos hI.a_positive hI.c_positive)
    · exact Rat.cast_pos.mpr (add_pos hI.b_positive hI.c_positive)

theorem source_positive (I : Input n m nt) (hI : CoreDomain I) :
    ∀ e : SourceGraphDecoding.Occurrence (source I), 0 < SourceGraphDecoding.capacity (source I) e := by
  intro e
  have hr := List.get_mem (source I).weighted_edges e
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨i,hi⟩ := List.mem_ofFn.mp hr
    change 0 < (((source I).weighted_edges.get e).weight : ℝ)
    rw [← hi]
    exact Rat.cast_pos.mpr (hI.positive i)
  · simp only [triangleRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    change 0 < (((source I).weighted_edges.get e).weight : ℝ)
    rcases hr with he | he | he <;> rw [he]
    · exact Rat.cast_pos.mpr hI.a_positive
    · exact Rat.cast_pos.mpr hI.b_positive
    · exact Rat.cast_pos.mpr hI.c_positive

theorem target_nonloop (I : Input n m nt) (hI : CoreDomain I)
    (e : SourceGraphDecoding.Occurrence (target I)) :
    (SourceGraphDecoding.graph (target I)).source e ≠
      (SourceGraphDecoding.graph (target I)).target e := by
  intro he
  have he' : ((target I).weighted_edges.get e).left =
      ((target I).weighted_edges.get e).right := congrArg Subtype.val he
  have hr := List.get_mem (target I).weighted_edges e
  rcases List.mem_append.mp hr with hr | hr
  · exact (ne_of_lt (hI.old_canonical.1 _ hr)) he'
  · simp only [spokes,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr | hr <;> rw [hr] at he'
    · exact row_nonloop _ _ _ (center_ne_name I hI (I.port 0)).symm he'
    · exact row_nonloop _ _ _ (center_ne_name I hI (I.port 1)).symm he'
    · exact row_nonloop _ _ _ (center_ne_name I hI (I.port 2)).symm he'

theorem target_canonical (I : Input n m nt) (hI : CoreDomain I) :
    CanonicalRows (target I).weighted_edges := by
  have hp : ∀ i j : Fin 3, i ≠ j →
      (min (I.vertexName (I.port i)) (center I),max (I.vertexName (I.port i)) (center I)) ≠
      (min (I.vertexName (I.port j)) (center I),max (I.vertexName (I.port j)) (center I)) := by
    intro i j hij h
    exact hij (hI.ports_injective (hI.name_injective (key_center_injective (center I) h)))
  have h01 := hp 0 1 (by decide)
  have h02 := hp 0 2 (by decide)
  have h12 := hp 1 2 (by decide)
  have hs : ((spokes I).map pair).Nodup := by
    simp [spokes,h01,h02,h12]
  have ho : ((oldRows I).map pair).Nodup := by
    exact hI.old_canonical.2
  have hd : List.Disjoint ((oldRows I).map pair) ((spokes I).map pair) := by
    apply List.disjoint_left.mpr
    intro p hpold hpspoke
    obtain ⟨r,hr,hrp⟩ := List.mem_map.mp hpold
    obtain ⟨s,hs',hsp⟩ := List.mem_map.mp hpspoke
    have hsc : s.left = center I ∨ s.right = center I := by
      simp only [spokes,List.mem_cons,List.not_mem_nil,or_false] at hs'
      rcases hs' with rfl | rfl | rfl <;> exact (row_endpoints _ _ _ _).mpr (Or.inr rfl)
    have hpc : (pair r).1 = center I ∨ (pair r).2 = center I := by
      rw [hrp,← hsp]
      exact (pair_contains s _).mpr hsc
    have hrc := (pair_contains r _).mp hpc
    obtain ⟨hl,hr'⟩ := old_row_not_center I hI r hr
    exact hrc.elim hl hr'
  refine ⟨?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hI.old_canonical.1 r hr
    · simp only [spokes,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        exact min_lt_max.mpr (center_ne_name I hI _).symm
  · simpa only [target,List.map_append] using (List.nodup_append'.mpr ⟨ho,hs,hd⟩)

/-- Full graph reconstruction retains every target vertex; this is derived
from the literal whole-support graph and the proved absence of loops. -/
theorem make_graph_nodes_return (I : Input n m nt) (hI : CoreDomain I) :
    CanonicalEdges.programNodes (SourceGraphDecoding.graph (target I))
      (SourceGraphDecoding.boundary (target I)) = Finset.univ := by
  ext v
  simp only [CanonicalEdges.programNodes,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  rcases SourceGraphDecoding.source_node_coverage (target I) v with hv | ⟨e,he⟩
  · exact Or.inl hv
  · exact Or.inr ((CanonicalEdges.nonloop_incident_iff _ v).mp
      ⟨e,target_nonloop I hI e,he⟩)

theorem make_graph_filter_return (I : Input n m nt) (hI : CoreDomain I) :
    (∀ p : CanonicalEdges.Edge (SourceGraphDecoding.graph (target I)), 0 < outputQ I p) ∧
    CanonicalEdges.positivePairs (SourceGraphDecoding.graph (target I)) (SourceGraphDecoding.capacity (target I)) = Finset.univ := by
  refine ⟨?_,CanonicalEdges.positivePairs_eq_univ _ _ (target_positive I hI)⟩
  intro p
  have h := CanonicalEdges.capacity_pos _ _ (target_positive I hI) p
  rw [← outputQ_cast I p] at h
  exact_mod_cast h

theorem canonical_output_fingerprint (I : Input n m nt) (hI : CoreDomain I) (A : Finset (Fin n)) :
    sourceNative I hI A = minCut (CanonicalEdges.graph (SourceGraphDecoding.graph (target I)))
      (SourceGraphDecoding.boundary (target I)) ((DeltaStar.liftedSet A).image (targetNames I hI))
      (fun p => (outputQ I p : ℝ)) := by
  rw [funext (outputQ_cast I)]
  rw [CanonicalEdges.minCut_eq, ← target_boundary I hI]
  exact complete_fingerprint I hI A

/-- Json input is linked only through the unchanged P3962 AST grammar. No JSON
byte parser, CPython interpreter or string sorting theorem is asserted. -/
theorem decoded_return (raw : Lean.Json) (I : Input n m nt) (hI : Domain I)
    (hraw : SourceGraphDecoding.graph? raw = some (source I)) (A : Finset (Fin n)) :
    SourceGraphDecoding.GraphDenotes raw (source I) ∧ forwardRows I = (target I).weighted_edges ∧
      inverseRows I = (source I).weighted_edges ∧
      sourceNative I hI.toCoreDomain A = targetNative I hI.toCoreDomain A :=
  ⟨SourceGraphDecoding.graph_sound hraw,forwardRows_eq I hI,inverseRows_eq I hI.toCoreDomain,
    complete_fingerprint I hI.toCoreDomain A⟩

/-! Arbitrary literal row orders and the independent inverse domain.
Only structural list permutations occur as premises. Cost equality, native
preservation, and target uniqueness are DERIVED, never record fields.
The inverse ambient graph can already contain any of the three port pairs.
The resulting parallel rows are really summed by make_graph below. -/

structure PresentationOf (g h : SourceGraphDecoding.Data) : Prop where
  boundaries : g.boundaries = h.boundaries
  terminal_rows : g.boundary_nodes.Perm h.boundary_nodes
  edge_rows : g.weighted_edges.Perm h.weighted_edges

theorem presentation_support (g h : SourceGraphDecoding.Data) (hp : PresentationOf g h) (x : String) :
    x ∈ SourceGraphDecoding.support g ↔ x ∈ SourceGraphDecoding.support h := by
  rw [SourceGraphDecoding.mem_support,SourceGraphDecoding.mem_support]
  constructor
  · rintro (⟨p,hp',hx⟩ | ⟨r,hr,hx⟩)
    · exact Or.inl ⟨p,hp.terminal_rows.mem_iff.mp hp',hx⟩
    · exact Or.inr ⟨r,hp.edge_rows.mem_iff.mp hr,hx⟩
  · rintro (⟨p,hp',hx⟩ | ⟨r,hr,hx⟩)
    · exact Or.inl ⟨p,hp.terminal_rows.mem_iff.mpr hp',hx⟩
    · exact Or.inr ⟨r,hp.edge_rows.mem_iff.mpr hr,hx⟩

theorem presentation_cost (g h : SourceGraphDecoding.Data) (hp : PresentationOf g h) (s : String → Bool) :
    rowCost g.weighted_edges s = rowCost h.weighted_edges s :=
  (hp.edge_rows.map (fun (r : SourceGraphDecoding.Row) => if s r.left ≠ s r.right then (r.weight : ℝ) else 0)).sum_eq

def sourceNamesOf (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (source I)) : Fin n ≃ SourceGraphDecoding.Vertex g :=
  nameEquiv g I.vertexName hI.name_injective
    (fun x => (presentation_support g (source I) hg x).trans (source_support I hI x))

def starNamesOf (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (target I)) : Option (Fin n) ≃ SourceGraphDecoding.Vertex g :=
  nameEquiv g (starName I) (starName_injective I hI)
    (fun x => (presentation_support g (target I) hg x).trans (target_support I hI x))

theorem source_cost_of (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (source I)) (T A : Finset (Fin n)) (s : Cut T A) :
    DeltaStar.cost (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g)
      (namedCut (sourceNamesOf I hI g hg) T A s).val =
        DeltaStar.cost (triangleGraph I) (triangleReal I) s.val := by
  let f := stringBits g (sourceNamesOf I hI g hg) s.val
  have hf : ∀ v, f (I.vertexName v) = s.val v :=
    fun v => stringBits_name g (sourceNamesOf I hI g hg) s.val v
  have he : (namedCut (sourceNamesOf I hI g hg) T A s).val = fun x => f x.val := by
    funext x
    simp [f,stringBits,namedCut]
  rw [he,actual_rows_cost,presentation_cost g (source I) hg,source_rows_cost]
  congr 1
  funext v
  exact hf v

theorem star_cost_of (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (target I)) (T A : Finset (Option (Fin n))) (s : Cut T A) :
    DeltaStar.cost (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g)
      (namedCut (starNamesOf I hI g hg) T A s).val =
        DeltaStar.cost (starGraph I) (starReal I) s.val := by
  let f := stringBits g (starNamesOf I hI g hg) s.val
  have hf : ∀ v, f (starName I v) = s.val v :=
    fun v => stringBits_name g (starNamesOf I hI g hg) s.val v
  have he : (namedCut (starNamesOf I hI g hg) T A s).val = fun x => f x.val := by
    funext x
    simp [f,stringBits,namedCut]
  rw [he,actual_rows_cost,presentation_cost g (target I) hg,target_rows_cost]
  congr 1
  funext v
  exact hf v

def sourceNativeOf (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (source I)) (A : Finset (Fin n)) : ℝ :=
  minCut (SourceGraphDecoding.graph g) ((terminals I).image (sourceNamesOf I hI g hg))
    (A.image (sourceNamesOf I hI g hg)) (SourceGraphDecoding.capacity g)

def starNativeOf (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (target I)) (A : Finset (Fin n)) : ℝ :=
  minCut (SourceGraphDecoding.graph g)
    ((DeltaStar.liftedSet (terminals I)).image (starNamesOf I hI g hg))
    ((DeltaStar.liftedSet A).image (starNamesOf I hI g hg)) (SourceGraphDecoding.capacity g)

theorem source_boundary_of (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (source I)) :
    (terminals I).image (sourceNamesOf I hI g hg) = SourceGraphDecoding.boundary g := by
  ext x
  rw [Finset.mem_image]
  simp only [SourceGraphDecoding.boundary,FreshContractionEncoding.mem_liftSet]
  constructor
  · rintro ⟨v,hv,hx⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨(I.label i,I.vertexName (I.terminal i)),
      hg.terminal_rows.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩),congrArg Subtype.val hx⟩
  · intro hx
    obtain ⟨p,hp,hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hg.terminal_rows.mem_iff.mp hp)
    exact ⟨I.terminal i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,Subtype.ext hpx⟩

theorem star_boundary_of (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (target I)) :
    (DeltaStar.liftedSet (terminals I)).image (starNamesOf I hI g hg) =
      SourceGraphDecoding.boundary g := by
  ext x
  rw [Finset.mem_image]
  simp only [SourceGraphDecoding.boundary,FreshContractionEncoding.mem_liftSet]
  constructor
  · rintro ⟨v,hv,hx⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨(I.label i,I.vertexName (I.terminal i)),
      hg.terminal_rows.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩),congrArg Subtype.val hx⟩
  · intro hx
    obtain ⟨p,hp,hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (hg.terminal_rows.mem_iff.mp hp)
    exact ⟨some (I.terminal i),Finset.mem_image.mpr
      ⟨I.terminal i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,rfl⟩,Subtype.ext hpx⟩

theorem source_regions_of (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (source I)) (B : Finset (SourceGraphDecoding.Vertex g))
    (hB : B ⊆ SourceGraphDecoding.boundary g) :
    ∃ A : Finset (Fin n), A ⊆ terminals I ∧ (A.image (sourceNamesOf I hI g hg)) = B := by
  apply ProgramContraction.every_target_region (sourceNamesOf I hI g hg) (terminals I) B
  rw [source_boundary_of I hI g hg]
  exact hB

theorem star_regions_of (I : Input n m nt) (hI : CoreDomain I) (g : SourceGraphDecoding.Data)
    (hg : PresentationOf g (target I)) (B : Finset (SourceGraphDecoding.Vertex g))
    (hB : B ⊆ SourceGraphDecoding.boundary g) :
    ∃ A : Finset (Fin n), A ⊆ terminals I ∧
      (DeltaStar.liftedSet A).image (starNamesOf I hI g hg) = B := by
  have hb : B ⊆ (DeltaStar.liftedSet (terminals I)).image (starNamesOf I hI g hg) := by
    rw [star_boundary_of I hI g hg]
    exact hB
  let e := starNamesOf I hI g hg
  let B' : Finset (Option (Fin n)) := B.image e.symm
  have hB' : B' ⊆ DeltaStar.liftedSet (terminals I) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u,hu,heu⟩ := Finset.mem_image.mp (hb hw)
    rw [← heu,e.symm_apply_apply]
    exact hu
  have he : B'.image e = B := by simp [B',Finset.image_image,Function.comp_def]
  obtain ⟨A,hA,hAB⟩ := DeltaStar.target_region_image (terminals I) B' hB'
  exact ⟨A,hA,by rw [hAB]; exact he⟩

/-- These are the ACTUAL source row filters on the caller's arbitrary order.
Metadata uses the caller's name, not a name forced to have a prior suffix. -/
def actionData (g : SourceGraphDecoding.Data) (suffix : String)
    (rs : List SourceGraphDecoding.Row) : SourceGraphDecoding.Data :=
  { g with name := g.name ++ suffix, weighted_edges := rs }

def forwardOutput (I : Input n m nt) (g : SourceGraphDecoding.Data) : SourceGraphDecoding.Data :=
  actionData g "_delta_y"
    (g.weighted_edges.filter (fun r => pair r ∉ selectedPairs I) ++ spokes I)

def inverseOutput (I : Input n m nt) (g : SourceGraphDecoding.Data) : SourceGraphDecoding.Data :=
  actionData g "_y_delta"
    (g.weighted_edges.filter (fun r => r.left ≠ center I ∧ r.right ≠ center I) ++ inverseAdditions I)

theorem forward_output_presentation (I : Input n m nt) (hI : Domain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (source I)) :
    PresentationOf (forwardOutput I g) (target I) := by
  refine ⟨hg.boundaries,hg.terminal_rows,?_⟩
  have h := (hg.edge_rows.filter (fun r => pair r ∉ selectedPairs I)).append
    (List.Perm.refl (spokes I))
  change (forwardOutput I g).weighted_edges.Perm (forwardRows I) at h
  rw [forwardRows_eq I hI] at h
  exact h

theorem inverse_output_presentation (I : Input n m nt) (hI : CoreDomain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (target I)) :
    PresentationOf (inverseOutput I g) (source I) := by
  refine ⟨hg.boundaries,hg.terminal_rows,?_⟩
  have h := (hg.edge_rows.filter (fun r => r.left ≠ center I ∧ r.right ≠ center I)).append
    (List.Perm.refl (inverseAdditions I))
  change (inverseOutput I g).weighted_edges.Perm (inverseRows I) at h
  rw [inverseRows_eq I hI] at h
  exact h

theorem forward_native_return (I : Input n m nt) (hI : Domain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (source I)) (A : Finset (Fin n)) :
    sourceNativeOf I hI.toCoreDomain g hg A =
      starNativeOf I hI.toCoreDomain (forwardOutput I g) (forward_output_presentation I hI g hg) A := by
  have hs := native_transport (triangleGraph I) (SourceGraphDecoding.graph g) (triangleReal I)
    (SourceGraphDecoding.capacity g) (sourceNamesOf I hI.toCoreDomain g hg) (terminals I) A
    (source_cost_of I hI.toCoreDomain g hg _ _)
  have ht := native_transport (starGraph I) (SourceGraphDecoding.graph (forwardOutput I g)) (starReal I)
    (SourceGraphDecoding.capacity (forwardOutput I g))
    (starNamesOf I hI.toCoreDomain _ (forward_output_presentation I hI g hg))
    (DeltaStar.liftedSet (terminals I)) (DeltaStar.liftedSet A)
    (star_cost_of I hI.toCoreDomain _ (forward_output_presentation I hI g hg) _ _)
  exact hs.trans ((DeltaStar.complete_fingerprint I.ambient I.port (oldReal I) I.a I.b I.c
    (Rat.cast_nonneg.mpr hI.a_positive.le) (Rat.cast_nonneg.mpr hI.b_positive.le)
    (Rat.cast_nonneg.mpr hI.c_positive.le) (terminals I) A).trans ht.symm)

/-- Independent inverse: `CoreDomain` has NO ambient_avoids condition and NO
canonical-source-triangle condition. Preexisting ambient port-pair edges are
retained, and the added triangle rows can coincide with them. -/
theorem inverse_native_return (I : Input n m nt) (hI : CoreDomain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (target I)) (A : Finset (Fin n)) :
    starNativeOf I hI g hg A =
      sourceNativeOf I hI (inverseOutput I g) (inverse_output_presentation I hI g hg) A := by
  have hs := native_transport (starGraph I) (SourceGraphDecoding.graph g) (starReal I)
    (SourceGraphDecoding.capacity g) (starNamesOf I hI g hg)
    (DeltaStar.liftedSet (terminals I)) (DeltaStar.liftedSet A) (star_cost_of I hI g hg _ _)
  have ht := native_transport (triangleGraph I) (SourceGraphDecoding.graph (inverseOutput I g)) (triangleReal I)
    (SourceGraphDecoding.capacity (inverseOutput I g))
    (sourceNamesOf I hI _ (inverse_output_presentation I hI g hg)) (terminals I) A
    (source_cost_of I hI _ (inverse_output_presentation I hI g hg) _ _)
  exact hs.trans ((DeltaStar.complete_fingerprint I.ambient I.port (oldReal I) I.a I.b I.c
    (Rat.cast_nonneg.mpr hI.a_positive.le) (Rat.cast_nonneg.mpr hI.b_positive.le)
    (Rat.cast_nonneg.mpr hI.c_positive.le) (terminals I) A).symm.trans ht.symm)

theorem forward_strict_return (I : Input n m nt) (hI : Domain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (source I)) (A : Finset (Fin n))
    (s : Cut (terminals I) A)
    (hs : DeltaStar.IsStrictMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g)
      (namedCut (sourceNamesOf I hI.toCoreDomain g hg) _ _ s)) :
    DeltaStar.IsStrictMinimum (SourceGraphDecoding.graph (forwardOutput I g))
      (SourceGraphDecoding.capacity (forwardOutput I g))
      (namedCut (starNamesOf I hI.toCoreDomain _ (forward_output_presentation I hI g hg)) _ _
        (DeltaStar.optimalLift (terminals I) A I.port s)) := by
  have hsrc := (strict_transport _ _ _ _ _ _ _ (source_cost_of I hI.toCoreDomain g hg _ _) s).mp hs
  apply (strict_transport _ _ _ _ _ _ _
    (star_cost_of I hI.toCoreDomain _ (forward_output_presentation I hI g hg) _ _) _).mpr
  exact DeltaStar.strict_lift I.ambient I.port (oldReal I) I.a I.b I.c
    (Rat.cast_pos.mpr hI.a_positive) (Rat.cast_pos.mpr hI.b_positive)
    (Rat.cast_pos.mpr hI.c_positive) s hsrc

theorem inverse_strict_return (I : Input n m nt) (hI : CoreDomain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (target I)) (A : Finset (Fin n))
    (s : Cut (DeltaStar.liftedSet (terminals I)) (DeltaStar.liftedSet A))
    (hs : DeltaStar.IsStrictMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g)
      (namedCut (starNamesOf I hI g hg) _ _ s)) :
    DeltaStar.IsStrictMinimum (SourceGraphDecoding.graph (inverseOutput I g))
      (SourceGraphDecoding.capacity (inverseOutput I g))
      (namedCut (sourceNamesOf I hI _ (inverse_output_presentation I hI g hg)) _ _
        (DeltaStar.restrictCut (terminals I) A s)) := by
  have hsrc := (strict_transport _ _ _ _ _ _ _ (star_cost_of I hI g hg _ _) s).mp hs
  have hc := DeltaStar.minimum_center I.ambient I.port (oldReal I) I.a I.b I.c
    (Rat.cast_pos.mpr hI.a_positive) (Rat.cast_pos.mpr hI.b_positive)
    (Rat.cast_pos.mpr hI.c_positive) s (DeltaStar.strict_is_minimum _ _ s hsrc)
  have he := DeltaStar.optimalLift_restrict (terminals I) A I.port s hc
  have hout := DeltaStar.strict_reflect I.ambient I.port (oldReal I) I.a I.b I.c
    (DeltaStar.restrictCut (terminals I) A s) (by simpa only [he] using hsrc)
  exact (strict_transport _ _ _ _ _ _ _
    (source_cost_of I hI _ (inverse_output_presentation I hI g hg) _ _) _).mpr hout

def canonicalQ (g : SourceGraphDecoding.Data) (p : CanonicalEdges.Edge (SourceGraphDecoding.graph g)) : ℚ :=
  ∑ e : SourceGraphDecoding.Occurrence g,
    if CanonicalEdges.key (SourceGraphDecoding.graph g) e = p.val then SourceGraphDecoding.rationalCapacity g e else 0

theorem canonicalQ_cast (g : SourceGraphDecoding.Data) (p : CanonicalEdges.Edge (SourceGraphDecoding.graph g)) :
    (canonicalQ g p : ℝ) = CanonicalEdges.capacity (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) p := by
  unfold canonicalQ CanonicalEdges.capacity SourceGraphDecoding.capacity
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp only [Rat.cast_zero]

theorem inverse_canonical_return (I : Input n m nt) (hI : CoreDomain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (target I)) (A : Finset (Fin n)) :
    starNativeOf I hI g hg A =
      minCut (CanonicalEdges.graph (SourceGraphDecoding.graph (inverseOutput I g)))
        (SourceGraphDecoding.boundary (inverseOutput I g))
        (A.image (sourceNamesOf I hI _ (inverse_output_presentation I hI g hg)))
        (fun p => (canonicalQ (inverseOutput I g) p : ℝ)) := by
  rw [funext (canonicalQ_cast (inverseOutput I g)),CanonicalEdges.minCut_eq,
    ← source_boundary_of I hI _ (inverse_output_presentation I hI g hg)]
  exact inverse_native_return I hI g hg A

theorem forward_canonical_return (I : Input n m nt) (hI : Domain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (source I)) (A : Finset (Fin n)) :
    sourceNativeOf I hI.toCoreDomain g hg A =
      minCut (CanonicalEdges.graph (SourceGraphDecoding.graph (forwardOutput I g)))
        (SourceGraphDecoding.boundary (forwardOutput I g))
        ((DeltaStar.liftedSet A).image
          (starNamesOf I hI.toCoreDomain _ (forward_output_presentation I hI g hg)))
        (fun p => (canonicalQ (forwardOutput I g) p : ℝ)) := by
  rw [funext (canonicalQ_cast (forwardOutput I g)),CanonicalEdges.minCut_eq,
    ← star_boundary_of I hI.toCoreDomain _ (forward_output_presentation I hI g hg)]
  exact forward_native_return I hI g hg A

theorem source_nonloop (I : Input n m nt) (hI : CoreDomain I)
    (e : SourceGraphDecoding.Occurrence (source I)) :
    (SourceGraphDecoding.graph (source I)).source e ≠
      (SourceGraphDecoding.graph (source I)).target e := by
  intro he
  have he' : ((source I).weighted_edges.get e).left =
      ((source I).weighted_edges.get e).right := congrArg Subtype.val he
  have hr := List.get_mem (source I).weighted_edges e
  have hinj := hI.name_injective.comp hI.ports_injective
  rcases List.mem_append.mp hr with hr | hr
  · exact (ne_of_lt (hI.old_canonical.1 _ hr)) he'
  · simp only [triangleRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr | hr <;> rw [hr] at he'
    · exact row_nonloop _ _ _ (fun h => (by decide : (0:Fin 3) ≠ 1) (hinj h)) he'
    · exact row_nonloop _ _ _ (fun h => (by decide : (0:Fin 3) ≠ 2) (hinj h)) he'
    · exact row_nonloop _ _ _ (fun h => (by decide : (1:Fin 3) ≠ 2) (hinj h)) he'

theorem presentation_positive (g h : SourceGraphDecoding.Data) (hp : PresentationOf g h)
    (hh : ∀ e : SourceGraphDecoding.Occurrence h, 0 < SourceGraphDecoding.capacity h e) :
    ∀ e : SourceGraphDecoding.Occurrence g, 0 < SourceGraphDecoding.capacity g e := by
  intro e
  have hr := hp.edge_rows.mem_iff.mp (List.get_mem g.weighted_edges e)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
  change 0 < ((g.weighted_edges.get e).weight : ℝ)
  rw [← hi]
  exact hh i

theorem presentation_nonloop (g h : SourceGraphDecoding.Data) (hp : PresentationOf g h)
    (hh : ∀ e : SourceGraphDecoding.Occurrence h,
      (SourceGraphDecoding.graph h).source e ≠ (SourceGraphDecoding.graph h).target e) :
    ∀ e : SourceGraphDecoding.Occurrence g,
      (SourceGraphDecoding.graph g).source e ≠ (SourceGraphDecoding.graph g).target e := by
  intro e he
  have hr := hp.edge_rows.mem_iff.mp (List.get_mem g.weighted_edges e)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
  have he' : (g.weighted_edges.get e).left = (g.weighted_edges.get e).right := congrArg Subtype.val he
  rw [← hi] at he'
  exact hh i (Subtype.ext he')

theorem presentation_canonical (g h : SourceGraphDecoding.Data) (hp : PresentationOf g h)
    (hh : CanonicalRows h.weighted_edges) : CanonicalRows g.weighted_edges := by
  refine ⟨fun r hr => hh.1 r (hp.edge_rows.mem_iff.mp hr),?_⟩
  exact (hp.edge_rows.map pair).nodup_iff.mpr hh.2

theorem presentation_terminal_valid (g h : SourceGraphDecoding.Data) (hp : PresentationOf g h)
    (hh : SourceGraphDecoding.TerminalValid h) : SourceGraphDecoding.TerminalValid g := by
  obtain ⟨hb,hk,hc,hv⟩ := (SourceGraphDecoding.terminal_valid_iff h).mp hh
  apply (SourceGraphDecoding.terminal_valid_iff g).mpr
  refine ⟨(by rw [hp.boundaries]; exact hb),(hp.terminal_rows.map Prod.fst).nodup_iff.mpr hk,?_,
    (hp.terminal_rows.map Prod.snd).nodup_iff.mpr hv⟩
  rw [hp.boundaries,← hc]
  ext x
  simpa only [List.mem_toFinset] using (hp.terminal_rows.map Prod.fst).mem_iff (a := x)

/-- Forward collision refusal for ANY admitted literal row order. -/
theorem forward_guard_of (I : Input n m nt) (hI : Domain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (source I)) :
    SourceGraphDecoding.TerminalValid g ∧ CanonicalRows g.weighted_edges ∧
    (∀ e, 0 < SourceGraphDecoding.capacity g e) ∧
    center I = generatedCenter I ∧ center I ∉ SourceGraphDecoding.support g := by
  refine ⟨presentation_terminal_valid _ _ hg (source_terminal_valid I hI.toCoreDomain),
    presentation_canonical _ _ hg hI.canonical,
    presentation_positive _ _ hg (source_positive I hI.toCoreDomain),hI.literal_center,?_⟩
  intro h
  exact literal_fresh_guard I hI.toCoreDomain ((presentation_support _ _ hg _).mp h)

/-- Every actual preexisting admissible star: degree three, nonterminal,
canonical positive input and strict half-sum branch. There is no condition
forbidding ambient port-pair edges. Incident extraction commutes with ALL row
permutations, so a selected tail position is not an applicability restriction. -/
theorem inverse_guard_of (I : Input n m nt) (hI : CoreDomain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (target I)) :
    SourceGraphDecoding.TerminalValid g ∧ CanonicalRows g.weighted_edges ∧
    (∀ e, 0 < SourceGraphDecoding.capacity g e) ∧
    center I ∉ SourceGraphDecoding.terminals g ∧
    (g.weighted_edges.filter (fun r => r.left = center I ∨ r.right = center I)).Perm (spokes I) ∧
    (g.weighted_edges.filter (fun r => r.left = center I ∨ r.right = center I)).length = 3 ∧
    0 < halfA (I.a+I.b) (I.a+I.c) (I.b+I.c) ∧
    0 < halfB (I.a+I.b) (I.a+I.c) (I.b+I.c) ∧
    0 < halfC (I.a+I.b) (I.a+I.c) (I.b+I.c) := by
  have hi := hg.edge_rows.filter (fun r => r.left = center I ∨ r.right = center I)
  rw [center_incident_rows I hI] at hi
  have hn : center I ∉ SourceGraphDecoding.terminals g := by
    intro hm
    apply center_nonterminal I hI
    exact List.mem_toFinset.mpr ((hg.terminal_rows.map Prod.snd).mem_iff.mp (List.mem_toFinset.mp hm))
  obtain ⟨ha,hb,hc⟩ := inverse_positive_branch I hI
  exact ⟨presentation_terminal_valid _ _ hg (target_terminal_valid I hI),
    presentation_canonical _ _ hg (target_canonical I hI),
    presentation_positive _ _ hg (target_positive I hI),hn,hi,
    hi.length_eq.trans (by rfl),ha,hb,hc⟩

theorem normalized_payload_return (g : SourceGraphDecoding.Data)
    (hp : ∀ e : SourceGraphDecoding.Occurrence g, 0 < SourceGraphDecoding.capacity g e)
    (hn : ∀ e : SourceGraphDecoding.Occurrence g,
      (SourceGraphDecoding.graph g).source e ≠ (SourceGraphDecoding.graph g).target e) :
    (∀ p : CanonicalEdges.Edge (SourceGraphDecoding.graph g), 0 < canonicalQ g p) ∧
    CanonicalEdges.positivePairs (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) = Finset.univ ∧
    CanonicalEdges.programNodes (SourceGraphDecoding.graph g) (SourceGraphDecoding.boundary g) = Finset.univ := by
  refine ⟨?_,CanonicalEdges.positivePairs_eq_univ _ _ hp,?_⟩
  · intro p
    have h := CanonicalEdges.capacity_pos _ _ hp p
    rw [← canonicalQ_cast g p] at h
    exact_mod_cast h
  · ext v
    simp only [CanonicalEdges.programNodes,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    rcases SourceGraphDecoding.source_node_coverage g v with hv | ⟨e,he⟩
    · exact Or.inl hv
    · exact Or.inr ((CanonicalEdges.nonloop_incident_iff _ v).mp ⟨e,hn e,he⟩)

theorem forward_constructor_return (I : Input n m nt) (hI : Domain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (source I)) :
    (∀ p : CanonicalEdges.Edge (SourceGraphDecoding.graph (forwardOutput I g)),
      0 < canonicalQ (forwardOutput I g) p) ∧
    CanonicalEdges.positivePairs (SourceGraphDecoding.graph (forwardOutput I g))
      (SourceGraphDecoding.capacity (forwardOutput I g)) = Finset.univ ∧
    CanonicalEdges.programNodes (SourceGraphDecoding.graph (forwardOutput I g))
      (SourceGraphDecoding.boundary (forwardOutput I g)) = Finset.univ := by
  exact normalized_payload_return _
    (presentation_positive _ _ (forward_output_presentation I hI g hg) (target_positive I hI.toCoreDomain))
    (presentation_nonloop _ _ (forward_output_presentation I hI g hg) (target_nonloop I hI.toCoreDomain))

theorem inverse_constructor_return (I : Input n m nt) (hI : CoreDomain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (target I)) :
    (∀ p : CanonicalEdges.Edge (SourceGraphDecoding.graph (inverseOutput I g)),
      0 < canonicalQ (inverseOutput I g) p) ∧
    CanonicalEdges.positivePairs (SourceGraphDecoding.graph (inverseOutput I g))
      (SourceGraphDecoding.capacity (inverseOutput I g)) = Finset.univ ∧
    CanonicalEdges.programNodes (SourceGraphDecoding.graph (inverseOutput I g))
      (SourceGraphDecoding.boundary (inverseOutput I g)) = Finset.univ := by
  exact normalized_payload_return _
    (presentation_positive _ _ (inverse_output_presentation I hI g hg) (source_positive I hI))
    (presentation_nonloop _ _ (inverse_output_presentation I hI g hg) (source_nonloop I hI))

theorem canonical_strict_return (g : SourceGraphDecoding.Data)
    (T A : Finset (SourceGraphDecoding.Vertex g)) (s : Cut T A)
    (hs : DeltaStar.IsStrictMinimum (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g) s) :
    DeltaStar.IsStrictMinimum (CanonicalEdges.graph (SourceGraphDecoding.graph g))
      (fun p => (canonicalQ g p : ℝ)) s := by
  rw [funext (canonicalQ_cast g)]
  change CanonicalEdges.IsStrictMinimum (CanonicalEdges.graph (SourceGraphDecoding.graph g))
    (CanonicalEdges.capacity (SourceGraphDecoding.graph g) (SourceGraphDecoding.capacity g)) s
  exact (CanonicalEdges.strict_minimum_iff _ _ s).mpr hs

theorem triangle_candidate_of (I : Input n m nt) (hI : Domain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (source I)) :
    (∀ i : Fin 3, I.vertexName (I.port i) ∈ SourceGraphDecoding.support g) ∧
    (∀ r ∈ triangleRows I, r ∈ g.weighted_edges) ∧
    I.vertexName (I.port 0) < I.vertexName (I.port 1) ∧
    I.vertexName (I.port 1) < I.vertexName (I.port 2) := by
  refine ⟨?_,?_,hI.ports_ordered⟩
  · intro i
    apply (presentation_support _ _ hg _).mpr
    exact (source_support I hI.toCoreDomain _).mpr ⟨I.port i,rfl⟩
  · intro r hr
    exact hg.edge_rows.mem_iff.mpr (List.mem_append.mpr (Or.inr hr))

theorem decoded_forward_return (raw : Lean.Json) (I : Input n m nt) (hI : Domain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (source I))
    (hraw : SourceGraphDecoding.graph? raw = some g) (A : Finset (Fin n)) :
    SourceGraphDecoding.GraphDenotes raw g ∧
    (forwardOutput I g).name = g.name ++ "_delta_y" ∧
    sourceNativeOf I hI.toCoreDomain g hg A =
      starNativeOf I hI.toCoreDomain (forwardOutput I g) (forward_output_presentation I hI g hg) A :=
  ⟨SourceGraphDecoding.graph_sound hraw,rfl,forward_native_return I hI g hg A⟩

theorem decoded_inverse_return (raw : Lean.Json) (I : Input n m nt) (hI : CoreDomain I)
    (g : SourceGraphDecoding.Data) (hg : PresentationOf g (target I))
    (hraw : SourceGraphDecoding.graph? raw = some g) (A : Finset (Fin n)) :
    SourceGraphDecoding.GraphDenotes raw g ∧
    (inverseOutput I g).name = g.name ++ "_y_delta" ∧
    starNativeOf I hI g hg A =
      sourceNativeOf I hI (inverseOutput I g) (inverse_output_presentation I hI g hg) A :=
  ⟨SourceGraphDecoding.graph_sound hraw,rfl,inverse_native_return I hI g hg A⟩

end SixBirdsQGGR.Moves.TriangleStarProgram

end -- P4119: original EOF-implicit noncomputable section
end P4119_TriangleStar
/- P4119 END exact body: TriangleStar -/

