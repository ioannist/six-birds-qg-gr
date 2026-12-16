import SixBirdsQGGR.Moves.NativeFingerprintCells
import SixBirdsQGGR.Moves.TemplateSizeCaps

/-!
P4276 SOURCE ONLY. Full-assignment signature eligibility, arbitrary REAL capacities.
The finite pattern stores whole Bool cuts, with no incidence/cost quotient.
The constant gate is structural side agreement, never a min-cut-value equation.
Every chamber/pullback/gate below uses the same arbitrary real vector.
-/
noncomputable section
open scoped Classical

namespace SixBirdsQGGR.Moves.RealSignatureCells
open SixBirdsQGGR
open SixBirdsQGGR.Moves AffineWordCells TemplateSizeCaps

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {n r N : ℕ}

/-- Finite data only. Duplicate incidence rows and costs remain distinct cuts. -/
abbrev Pattern (T : Finset V) (A : Fin r → Finset V) :=
  ∀ i, CutGraph.Cut T (A i)

def patterns (T : Finset V) (A : Fin r → Finset V) : Finset (Pattern T A) :=
  Finset.univ

theorem pattern_mem (T : Finset V) (A : Fin r → Finset V) (p : Pattern T A) :
    p ∈ patterns T A := Finset.mem_univ p

def PatternAgree {T : Finset V} {A : Fin r → Finset V}
    (p : Pattern T A) (u v : V) : Prop := ∀ i, (p i).val u = (p i).val v

/-- Original full-cut minimizers, not their costs or crossing-incidence rows. -/
def NativeAgree (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (c : Fin n → ℝ) (u v : V) : Prop :=
  ∀ i (s : CutGraph.Cut T (A i)), DeltaStar.IsMinimum G c s → s.val u = s.val v

def InseparableShape (T : Finset V) (u v : V) : Prop :=
  u ≠ v ∧ u ∉ T ∧ v ∉ T

def NativeZeroColumn (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (c : Fin n → ℝ) (u v : V) : Prop :=
  NativeAgree G T A c u v

def NativeInseparable (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (c : Fin n → ℝ) (u v : V) : Prop :=
  InseparableShape T u v ∧ NativeAgree G T A c u v

theorem chamber_minimum_eq (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (p : Pattern T A) (c : Fin n → ℝ)
    (hc : Motzkin.RealSolution (ActiveCutCells.cell G T A p) c)
    (i : Fin r) (s : CutGraph.Cut T (A i)) (hs : DeltaStar.IsMinimum G c s) :
    s = p i := by
  have hp := ((NativeFingerprintCells.chamber_iff_positive_strict_native G T A p c).mp hc).2 i
  exact ((DeltaStar.strict_iff_unique_minimum G c (p i)).mp hp).2 s hs

theorem patternAgree_iff_native (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (p : Pattern T A) (c : Fin n → ℝ)
    (hc : Motzkin.RealSolution (ActiveCutCells.cell G T A p) c) (u v : V) :
    PatternAgree p u v ↔ NativeAgree G T A c u v := by
  constructor
  · intro hp i s hs
    rw [chamber_minimum_eq G T A p c hc i s hs]
    exact hp i
  · intro hn i
    have hp := ((NativeFingerprintCells.chamber_iff_positive_strict_native G T A p c).mp hc).2 i
    exact hn i (p i) (DeltaStar.strict_is_minimum G c (p i) hp)

/-- Coverage is derived from actual positive/full-unique-minimum data.
No completeness law is a field of the pattern carrier. -/
theorem exists_pattern_chamber_iff (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (c : Fin n → ℝ) :
    (∃ p ∈ patterns T A, Motzkin.RealSolution (ActiveCutCells.cell G T A p) c) ↔
      (∀ e, 0 < c e) ∧
        ∀ i, ∃! s : CutGraph.Cut T (A i), DeltaStar.IsMinimum G c s := by
  constructor
  · rintro ⟨p,_,hc⟩
    exact ⟨((NativeFingerprintCells.chamber_iff_positive_strict_native G T A p c).mp hc).1,
      NativeFingerprintCells.chamber_unique_native G T A p c hc⟩
  · rintro ⟨hp,hu⟩
    let p : Pattern T A := fun i => Classical.choose (hu i)
    refine ⟨p,pattern_mem T A p,?_⟩
    apply (NativeFingerprintCells.chamber_iff_positive_strict_native G T A p c).mpr
    refine ⟨hp,?_⟩
    intro i
    exact (DeltaStar.strict_iff_unique_minimum G c (p i)).mpr (Classical.choose_spec (hu i))

/-- Complete proper-region coverage is stated explicitly and may allow duplicate
query presentations. It neither assumes minimizers nor identifies full cuts. -/
def CompleteProper (T : Finset V) (A : Fin r → Finset V) : Prop :=
  (∀ i, A i ⊆ T ∧ A i ≠ ∅ ∧ A i ≠ T) ∧
    ∀ B : Finset V, B ⊆ T → B ≠ ∅ → B ≠ T → ∃ i, A i = B

def FullNativeAgree (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (c : Fin n → ℝ) (u v : V) : Prop :=
  ∀ B : Finset V, B ⊆ T → B ≠ ∅ → B ≠ T →
    ∀ s : CutGraph.Cut T B, DeltaStar.IsMinimum G c s → s.val u = s.val v

theorem nativeAgree_iff_full (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (hA : CompleteProper T A) (c : Fin n → ℝ) (u v : V) :
    NativeAgree G T A c u v ↔ FullNativeAgree G T c u v := by
  constructor
  · intro h B hBT hB0 hBTne s hs
    obtain ⟨i,hi⟩ := hA.2 B hBT hB0 hBTne
    subst B
    exact h i s hs
  · intro h i s hs
    exact h (A i) (hA.1 i).1 (hA.1 i).2.1 (hA.1 i).2.2 s hs

theorem patternAgree_iff_full (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (hA : CompleteProper T A) (p : Pattern T A)
    (c : Fin n → ℝ) (hc : Motzkin.RealSolution (ActiveCutCells.cell G T A p) c) (u v : V) :
    PatternAgree p u v ↔ FullNativeAgree G T c u v :=
  (patternAgree_iff_native G T A p c hc u v).trans
    (nativeAgree_iff_full G T A hA c u v)

def zeroColumnCell (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (p : Pattern T A) (F : Affine N n) (u v : V) :=
  appendGate (pullback F (ActiveCutCells.cell G T A p)) (PatternAgree p u v)

def inseparableCell (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (p : Pattern T A) (F : Affine N n) (u v : V) :=
  appendGate (pullback F (ActiveCutCells.cell G T A p))
    (InseparableShape T u v ∧ PatternAgree p u v)

/-- Exact both-directions same arbitrary global REAL x; strict rows survive. -/
theorem zeroColumnCell_iff (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (p : Pattern T A) (F : Affine N n) (u v : V) (x : Fin N → ℝ) :
    Motzkin.RealSolution (zeroColumnCell G T A p F u v) x ↔
      ActiveCutCells.PositiveStrictRealization G T A p (F.evalReal x) ∧
        NativeZeroColumn G T A (F.evalReal x) u v := by
  rw [zeroColumnCell,appendGate_iff,pullback_realSolution_iff]
  constructor
  · rintro ⟨hc,hp⟩
    exact ⟨(ActiveCutCells.realSolution_iff_original G T A p _).mp hc,
      (patternAgree_iff_native G T A p _ hc u v).mp hp⟩
  · rintro ⟨hc,hn⟩
    have hh := (ActiveCutCells.realSolution_iff_original G T A p _).mpr hc
    exact ⟨hh,(patternAgree_iff_native G T A p _ hh u v).mpr hn⟩

theorem inseparableCell_iff (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (p : Pattern T A) (F : Affine N n) (u v : V) (x : Fin N → ℝ) :
    Motzkin.RealSolution (inseparableCell G T A p F u v) x ↔
      ActiveCutCells.PositiveStrictRealization G T A p (F.evalReal x) ∧
        NativeInseparable G T A (F.evalReal x) u v := by
  rw [inseparableCell,appendGate_iff,pullback_realSolution_iff]
  constructor
  · rintro ⟨hc,hshape,hp⟩
    exact ⟨(ActiveCutCells.realSolution_iff_original G T A p _).mp hc,hshape,
      (patternAgree_iff_native G T A p _ hc u v).mp hp⟩
  · rintro ⟨hc,hshape,hn⟩
    have hh := (ActiveCutCells.realSolution_iff_original G T A p _).mpr hc
    exact ⟨hh,hshape,(patternAgree_iff_native G T A p _ hh u v).mpr hn⟩

theorem exists_zeroColumnCell_iff (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (F : Affine N n) (u v : V) (x : Fin N → ℝ) :
    (∃ p ∈ patterns T A, Motzkin.RealSolution (zeroColumnCell G T A p F u v) x) ↔
      ((∀ e, 0 < F.evalReal x e) ∧
        ∀ i, ∃! s : CutGraph.Cut T (A i), DeltaStar.IsMinimum G (F.evalReal x) s) ∧
      NativeZeroColumn G T A (F.evalReal x) u v := by
  constructor
  · rintro ⟨p,hp,hc⟩
    obtain ⟨hh,hn⟩ := (zeroColumnCell_iff G T A p F u v x).mp hc
    exact ⟨(exists_pattern_chamber_iff G T A _).mp
      ⟨p,hp,(ActiveCutCells.realSolution_iff_original G T A p _).mpr hh⟩,hn⟩
  · rintro ⟨hh,hn⟩
    obtain ⟨p,hp,hc⟩ := (exists_pattern_chamber_iff G T A _).mpr hh
    exact ⟨p,hp,(zeroColumnCell_iff G T A p F u v x).mpr
      ⟨(ActiveCutCells.realSolution_iff_original G T A p _).mp hc,hn⟩⟩

theorem exists_inseparableCell_iff (G : CutGraph.Graph V (Fin n)) (T : Finset V)
    (A : Fin r → Finset V) (F : Affine N n) (u v : V) (x : Fin N → ℝ) :
    (∃ p ∈ patterns T A, Motzkin.RealSolution (inseparableCell G T A p F u v) x) ↔
      ((∀ e, 0 < F.evalReal x e) ∧
        ∀ i, ∃! s : CutGraph.Cut T (A i), DeltaStar.IsMinimum G (F.evalReal x) s) ∧
      NativeInseparable G T A (F.evalReal x) u v := by
  constructor
  · rintro ⟨p,hp,hc⟩
    obtain ⟨hh,hn⟩ := (inseparableCell_iff G T A p F u v x).mp hc
    exact ⟨(exists_pattern_chamber_iff G T A _).mp
      ⟨p,hp,(ActiveCutCells.realSolution_iff_original G T A p _).mpr hh⟩,hn⟩
  · rintro ⟨hh,hn⟩
    obtain ⟨p,hp,hc⟩ := (exists_pattern_chamber_iff G T A _).mpr hh
    exact ⟨p,hp,(inseparableCell_iff G T A p F u v x).mpr
      ⟨(ActiveCutCells.realSolution_iff_original G T A p _).mp hc,hn⟩⟩

end SixBirdsQGGR.Moves.RealSignatureCells
