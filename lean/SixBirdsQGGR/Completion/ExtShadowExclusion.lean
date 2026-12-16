import SixBirdsQGGR.Completion.ExtRobustFactors
import SixBirdsQGGR.Verdict.Semantics

/-! Route R1 target proposition `RobustParentExclusion` and semantic-level
shadow / continuation exclusion bridges for `ConcreteSemantics`. -/
noncomputable section
set_option autoImplicit false

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages SixBirdsQGGR.Verdict.ConcreteSemantics

/-- Complete six-clause R1 target proposition on arbitrary small carriers `J, A, B : Type`. -/
def RobustParentExclusion : Prop :=
  (∀ (J A B : Type) (q : J → A) (f : J → B),
    SplitPair q f → ¬ FactorsOnImage q f) ∧
  (∀ (J A B : Type) (q : J → A) (f : J → B),
    FactorsOnImage q f ↔ FiberConstant q f) ∧
  (∀ (J A B : Type) (q : J → A) (f : J → B) (dA : A → A → ℝ) (dB : B → B → ℝ) (ω : ℝ → ℝ),
    Monotone ω →
    (∃ (x y : J) (ε δ : ℝ), dA (q x) (q y) ≤ ε ∧ δ ≤ dB (f x) (f y) ∧ ω ε < δ) →
    ¬ FactorsWithModulus q f dA dB ω) ∧
  (∀ (J A B : Type) (q : J → A) (f : J → B) (dA : A → A → ℝ) (dB : B → B → ℝ) (ω : ℝ → ℝ),
    DiscrepancyLaw dA → DiscrepancyLaw dB → Monotone ω →
    (∃ (x y : J) (qxHat qyHat : A) (fxHat fyHat : B) (ηA ηB : ℝ),
      dA (q x) qxHat ≤ ηA ∧ dA (q y) qyHat ≤ ηA ∧
      dB (f x) fxHat ≤ ηB ∧ dB (f y) fyHat ≤ ηB ∧
      2 * ηB + ω (dA qxHat qyHat + 2 * ηA) < dB fxHat fyHat) →
    ¬ FactorsWithModulus q f dA dB ω) ∧
  ((∀ (J A : Type) (q : J → A) (dA : A → A → ℝ) (s : ℝ),
      QuotientSeparated q dA s → ∀ x y : J, dA (q x) (q y) < s → q x = q y) ∧
   (∀ (J A B : Type) (q : J → A) (f : J → B) (dA : A → A → ℝ) (dB : B → B → ℝ) (s : ℝ),
      DiscrepancyLaw dA → DiscrepancyLaw dB → QuotientSeparated q dA s →
      (∃ (x y : J) (qxHat qyHat : A) (fxHat fyHat : B) (ηA ηB : ℝ),
        dA (q x) qxHat ≤ ηA ∧ dA (q y) qyHat ≤ ηA ∧ dA qxHat qyHat + 2 * ηA < s ∧
        dB (f x) fxHat ≤ ηB ∧ dB (f y) fyHat ≤ ηB ∧ 2 * ηB < dB fxHat fyHat) →
      ¬ FactorsOnImage q f)) ∧
  ((∀ ε : ℝ, 0 < ε →
      ∃ (q f : Bool → ℝ),
        absDiscrepancy (q false) (q true) ≤ ε ∧
        absDiscrepancy (f false) (f true) = 1 ∧
        FactorsOnImage q f ∧
        (∀ K : ℝ, K * (ε / 2) < 1 →
          ¬ FactorsWithModulus q f absDiscrepancy absDiscrepancy (fun t => K * t))) ∧
   ((∀ (J A B : Type) (q : J → A) (f : J → B) (dA : A → A → ℝ) (dB : B → B → ℝ),
      DiscrepancyLaw dA → DiscrepancyLaw dB →
      (∃ (x y : J) (qxHat qyHat : A) (fxHat fyHat : B),
        dA (q x) qxHat ≤ (1/100 : ℝ) ∧ dA (q y) qyHat ≤ (1/100 : ℝ) ∧
        dA qxHat qyHat ≤ (1/10 : ℝ) ∧
        dB (f x) fxHat ≤ (1/100 : ℝ) ∧ dB (f y) fyHat ≤ (1/100 : ℝ) ∧
        (13/50 : ℝ) < dB fxHat fyHat) →
      ¬ FactorsWithModulus q f dA dB (fun t => 2 * t)) ∧
    (∃ (q f : Bool → ℝ) (qxHat qyHat fxHat fyHat : ℝ),
      absDiscrepancy (q false) qxHat ≤ (1/100 : ℝ) ∧
      absDiscrepancy (q true) qyHat ≤ (1/100 : ℝ) ∧
      absDiscrepancy qxHat qyHat = (1/10 : ℝ) ∧
      absDiscrepancy (f false) fxHat ≤ (1/100 : ℝ) ∧
      absDiscrepancy (f true) fyHat ≤ (1/100 : ℝ) ∧
      absDiscrepancy fxHat fyHat = (13/50 : ℝ) ∧
      FactorsWithModulus q f absDiscrepancy absDiscrepancy (fun t => 2 * t))))

/-- Registered R1 target theorem (0 universe parameters). -/
theorem robust_parent_exclusion : RobustParentExclusion := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨unrestricted_factorization_obstruction, lipschitz_boundary_sharpness⟩⟩
  · intro J A B q f hs
    exact not_factorsOnImage_of_split q f hs
  · intro J A B q f
    exact factorsOnImage_iff_fiberConstant_zero q f
  · intro J A B q f dA dB ω hω ⟨x, y, ε, δ, hq, hf, hgap⟩
    exact not_factorsWithModulus_of_gap q f dA dB ω hω hq hf hgap
  · intro J A B q f dA dB ω hdA hdB hω ⟨x, y, qxHat, qyHat, fxHat, fyHat, ηA, ηB, hAx, hAy, hBx, hBy, hsep⟩
    exact not_factorsWithModulus_of_noisy_gap q f dA dB ω hdA hdB hω hAx hAy hBx hBy hsep
  · intro J A q dA s hs x y hd
    exact quotient_eq_of_lt_sep hs hd
  · intro J A B q f dA dB s hdA hdB hs ⟨x, y, qxHat, qyHat, fxHat, fyHat, ηA, ηB, hAx, hAy, hAs, hBx, hBy, hBs⟩
    exact not_factorsOnImage_of_noisy_quotient_sep q f dA dB hdA hdB hs hAx hAy hAs hBx hBy hBs

/-- Future continuation pair `(futureQuantum, futureGeometry)` at declared update `(u, v)`. -/
def futurePair (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount)) (j : State m) : QValue × GValue m :=
  (futureQuantum m u v j, futureGeometry m u v j)

/-- Registered-regularity `SHADOW_Q` predicate: `ShadowQPredicate` with `ω`-regular decoder. -/
def ShadowQWithModulus (m : Model) (dQ : QValue → QValue → ℝ) (dG : GValue m → GValue m → ℝ)
    (ω : ℝ → ℝ) : Prop :=
  ShadowQPredicate m ∧ FactorsWithModulus (quantum m) (geometry m) dQ dG ω

/-- Registered-regularity `SHADOW_G` predicate: `ShadowGPredicate` with `ω`-regular decoder. -/
def ShadowGWithModulus (m : Model) (dG : GValue m → GValue m → ℝ) (dQ : QValue → QValue → ℝ)
    (ω : ℝ → ℝ) : Prop :=
  ShadowGPredicate m ∧ FactorsWithModulus (geometry m) (quantum m) dG dQ ω

/-- Registered-regularity continuation through `Q` at `(u, v)`. -/
def DynamicsThroughQWithModulus (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount))
    (dQ : QValue → QValue → ℝ) (dOut : (QValue × GValue m) → (QValue × GValue m) → ℝ)
    (ω : ℝ → ℝ) : Prop :=
  DynamicsThroughQ m ∧ FactorsWithModulus (quantum m) (futurePair m u v) dQ dOut ω

/-- Registered-regularity continuation through `G` at `(u, v)`. -/
def DynamicsThroughGWithModulus (m : Model) (u : List (Fin m.core.primitiveCount))
    (v : List (Fin m.contextCount))
    (dG : GValue m → GValue m → ℝ) (dOut : (QValue × GValue m) → (QValue × GValue m) → ℝ)
    (ω : ℝ → ℝ) : Prop :=
  DynamicsThroughG m ∧ FactorsWithModulus (geometry m) (futurePair m u v) dG dOut ω

theorem factorsOnImage_of_dynamicsThroughQ (m : Model)
    (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount))
    (h : DynamicsThroughQ m) :
    FactorsOnImage (quantum m) (futurePair m u v) := by
  rcases h u v with ⟨g, hg⟩
  exact ⟨g, fun j => (hg j).symm⟩

theorem factorsOnImage_of_dynamicsThroughG (m : Model)
    (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount))
    (h : DynamicsThroughG m) :
    FactorsOnImage (geometry m) (futurePair m u v) := by
  rcases h u v with ⟨g, hg⟩
  exact ⟨g, fun j => (hg j).symm⟩

theorem not_shadowQ_of_split (m : Model) (hs : SplitPair (quantum m) (geometry m)) :
    ¬ ShadowQPredicate m :=
  fun h => (not_factorsOnImage_iff_split (quantum m) (geometry m)).mpr hs h.1

theorem not_shadowG_of_split (m : Model) (hs : SplitPair (geometry m) (quantum m)) :
    ¬ ShadowGPredicate m :=
  fun h => (not_factorsOnImage_iff_split (geometry m) (quantum m)).mpr hs h.1

theorem not_dynamicsThroughQ_of_split (m : Model)
    (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount))
    (hs : SplitPair (quantum m) (futurePair m u v)) :
    ¬ DynamicsThroughQ m ∧ ¬ ShadowQPredicate m := by
  have hd : ¬ DynamicsThroughQ m :=
    fun h => (not_factorsOnImage_iff_split (quantum m) (futurePair m u v)).mpr hs
      (factorsOnImage_of_dynamicsThroughQ m u v h)
  exact ⟨hd, fun h => hd h.2.2.1⟩

theorem not_dynamicsThroughG_of_split (m : Model)
    (u : List (Fin m.core.primitiveCount)) (v : List (Fin m.contextCount))
    (hs : SplitPair (geometry m) (futurePair m u v)) :
    ¬ DynamicsThroughG m ∧ ¬ ShadowGPredicate m := by
  have hd : ¬ DynamicsThroughG m :=
    fun h => (not_factorsOnImage_iff_split (geometry m) (futurePair m u v)).mpr hs
      (factorsOnImage_of_dynamicsThroughG m u v h)
  exact ⟨hd, fun h => hd h.2.2.1⟩

end SixBirdsQGGR.Completion.Ext
