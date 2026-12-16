import SixBirdsQGGR.Join.Siblings
import Mathlib.Tactic

/-! Exact and quantitative finite-error factorization exclusions, finite-quotient
separation without continuity moduli, unrestricted-function obstruction, and
sharp Lipschitz boundary control on small carriers. -/
noncomputable section
set_option autoImplicit false

namespace SixBirdsQGGR.Completion.Ext
open SixBirdsQGGR.Packages

/-- Pseudometric-style discrepancy axioms used by finite-error exclusions. -/
def DiscrepancyLaw {α : Type} (d : α → α → ℝ) : Prop :=
  (∀ u, d u u = 0) ∧
  (∀ u v, 0 ≤ d u v) ∧
  (∀ u v, d u v = d v u) ∧
  (∀ u v w, d u w ≤ d u v + d v w)

/-- Standard absolute-value discrepancy on `ℝ`. -/
def absDiscrepancy (x y : ℝ) : ℝ := |x - y|

theorem absDiscrepancy_law : DiscrepancyLaw absDiscrepancy := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    simp [absDiscrepancy]
  · intro u v
    exact abs_nonneg _
  · intro u v
    exact abs_sub_comm u v
  · intro u v w
    exact abs_sub_le u v w

/-- A decoder `g` on the reached image of `q` with regularity modulus `ω`. -/
def RegularDecoder {J A B : Type} (q : J → A) (f : J → B)
    (dA : A → A → ℝ) (dB : B → B → ℝ) (ω : ℝ → ℝ) (g : Set.range q → B) : Prop :=
  (∀ j, f j = g ⟨q j, j, rfl⟩) ∧
  (∀ a a' : Set.range q, dB (g a) (g a') ≤ ω (dA a.val a'.val))

/-- Existence of an `ω`-regular decoder factoring `f` through the reached image of `q`. -/
def FactorsWithModulus {J A B : Type} (q : J → A) (f : J → B)
    (dA : A → A → ℝ) (dB : B → B → ℝ) (ω : ℝ → ℝ) : Prop :=
  ∃ g : Set.range q → B, RegularDecoder q f dA dB ω g

theorem factorsOnImage_of_factorsWithModulus {J A B : Type} {q : J → A} {f : J → B}
    {dA : A → A → ℝ} {dB : B → B → ℝ} {ω : ℝ → ℝ}
    (h : FactorsWithModulus q f dA dB ω) : FactorsOnImage q f := by
  rcases h with ⟨g, hg, _⟩
  exact ⟨g, hg⟩

theorem not_factorsOnImage_of_split {J A B : Type} (q : J → A) (f : J → B)
    (hs : SplitPair q f) : ¬ FactorsOnImage q f :=
  (not_factorsOnImage_iff_split q f).mpr hs

theorem factorsOnImage_iff_fiberConstant_zero {J A B : Type} (q : J → A) (f : J → B) :
    FactorsOnImage q f ↔ FiberConstant q f :=
  factorsOnImage_iff_fiberConstant q f

/-- Exact modulus-bounded factorization exclusion from a single `(ε, δ)` gap. -/
theorem not_factorsWithModulus_of_gap {J A B : Type} (q : J → A) (f : J → B)
    (dA : A → A → ℝ) (dB : B → B → ℝ) (ω : ℝ → ℝ)
    (hω : Monotone ω) {x y : J} {ε δ : ℝ}
    (hq : dA (q x) (q y) ≤ ε) (hf : δ ≤ dB (f x) (f y)) (hgap : ω ε < δ) :
    ¬ FactorsWithModulus q f dA dB ω := by
  rintro ⟨g, hg, hreg⟩
  have h1 : dB (f x) (f y) ≤ ω (dA (q x) (q y)) := by
    rw [hg x, hg y]
    exact hreg ⟨q x, x, rfl⟩ ⟨q y, y, rfl⟩
  have h2 : ω (dA (q x) (q y)) ≤ ω ε := hω hq
  linarith

/-- Noisy finite-error modulus-bounded factorization exclusion via triangle bounds. -/
theorem not_factorsWithModulus_of_noisy_gap {J A B : Type} (q : J → A) (f : J → B)
    (dA : A → A → ℝ) (dB : B → B → ℝ) (ω : ℝ → ℝ)
    (hdA : DiscrepancyLaw dA) (hdB : DiscrepancyLaw dB) (hω : Monotone ω)
    {x y : J} {qxHat qyHat : A} {fxHat fyHat : B} {ηA ηB : ℝ}
    (hAx : dA (q x) qxHat ≤ ηA) (hAy : dA (q y) qyHat ≤ ηA)
    (hBx : dB (f x) fxHat ≤ ηB) (hBy : dB (f y) fyHat ≤ ηB)
    (hsep : 2 * ηB + ω (dA qxHat qyHat + 2 * ηA) < dB fxHat fyHat) :
    ¬ FactorsWithModulus q f dA dB ω := by
  have hq : dA (q x) (q y) ≤ dA qxHat qyHat + 2 * ηA := by
    have t1 := hdA.2.2.2 (q x) qxHat (q y)
    have t2 := hdA.2.2.2 qxHat qyHat (q y)
    have sym : dA qyHat (q y) = dA (q y) qyHat := hdA.2.2.1 qyHat (q y)
    linarith
  have hf : dB fxHat fyHat - 2 * ηB ≤ dB (f x) (f y) := by
    have t1 := hdB.2.2.2 fxHat (f x) fyHat
    have t2 := hdB.2.2.2 (f x) (f y) fyHat
    have sym : dB fxHat (f x) = dB (f x) fxHat := hdB.2.2.1 fxHat (f x)
    linarith
  exact not_factorsWithModulus_of_gap q f dA dB ω hω hq hf (by linarith)

/-- Minimum separation `s > 0` between distinct quotient values of `q`. -/
def QuotientSeparated {J A : Type} (q : J → A) (dA : A → A → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ x y, q x ≠ q y → s ≤ dA (q x) (q y)

/-- Certified upper discrepancy strictly below minimum quotient separation forces exact equality. -/
theorem quotient_eq_of_lt_sep {J A : Type} {q : J → A} {dA : A → A → ℝ} {s : ℝ}
    (hs : QuotientSeparated q dA s) {x y : J} (hd : dA (q x) (q y) < s) :
    q x = q y := by
  by_contra hne
  linarith [hs.2 x y hne]

/-- Noisy finite-quotient separation excludes unrestricted `FactorsOnImage` without a modulus. -/
theorem not_factorsOnImage_of_noisy_quotient_sep {J A B : Type} (q : J → A) (f : J → B)
    (dA : A → A → ℝ) (dB : B → B → ℝ) {s : ℝ}
    (hdA : DiscrepancyLaw dA) (hdB : DiscrepancyLaw dB) (hs : QuotientSeparated q dA s)
    {x y : J} {qxHat qyHat : A} {fxHat fyHat : B} {ηA ηB : ℝ}
    (hAx : dA (q x) qxHat ≤ ηA) (hAy : dA (q y) qyHat ≤ ηA)
    (hAs : dA qxHat qyHat + 2 * ηA < s)
    (hBx : dB (f x) fxHat ≤ ηB) (hBy : dB (f y) fyHat ≤ ηB)
    (hBs : 2 * ηB < dB fxHat fyHat) :
    ¬ FactorsOnImage q f := by
  have hq_le : dA (q x) (q y) ≤ dA qxHat qyHat + 2 * ηA := by
    have t1 := hdA.2.2.2 (q x) qxHat (q y)
    have t2 := hdA.2.2.2 qxHat qyHat (q y)
    have sym : dA qyHat (q y) = dA (q y) qyHat := hdA.2.2.1 qyHat (q y)
    linarith
  have hq_eq : q x = q y := quotient_eq_of_lt_sep hs (lt_of_le_of_lt hq_le hAs)
  have hf_ne : f x ≠ f y := by
    intro hfeq
    have t1 := hdB.2.2.2 fxHat (f x) fyHat
    have t2 := hdB.2.2.2 (f x) (f y) fyHat
    have sym : dB fxHat (f x) = dB (f x) fxHat := hdB.2.2.1 fxHat (f x)
    have hzero : dB (f x) (f y) = 0 := by rw [hfeq]; exact hdB.1 (f y)
    linarith
  exact (not_factorsOnImage_iff_split q f).mpr ⟨x, y, hq_eq, hf_ne⟩

/-- Two-point obstruction family `x_0 = 0, x_1 = ε/2` and `y_0 = 0, y_1 = 1`. -/
def obstructionQ (ε : ℝ) : Bool → ℝ := fun b => if b then ε / 2 else 0
def obstructionF : Bool → ℝ := fun b => if b then 1 else 0

/-- Unrestricted-function obstruction: for every `ε > 0`, inputs within `ε` and outputs
at distance `1` still admit an unrestricted factorization `g(t) = 2t/ε`, while every
`K`-Lipschitz class with `K * (ε / 2) < 1` is excluded. -/
theorem unrestricted_factorization_obstruction :
    ∀ ε : ℝ, 0 < ε →
      ∃ (q f : Bool → ℝ),
        absDiscrepancy (q false) (q true) ≤ ε ∧
        absDiscrepancy (f false) (f true) = 1 ∧
        FactorsOnImage q f ∧
        (∀ K : ℝ, K * (ε / 2) < 1 →
          ¬ FactorsWithModulus q f absDiscrepancy absDiscrepancy (fun t => K * t)) := by
  intro ε hε
  refine ⟨obstructionQ ε, obstructionF, ?_, ?_, ?_, ?_⟩
  · simp only [absDiscrepancy, obstructionQ, Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
    rw [abs_of_pos (by linarith)]
    linarith
  · norm_num [absDiscrepancy, obstructionF]
  · refine ⟨fun a => 2 * a.val / ε, ?_⟩
    intro b
    cases b
    · simp [obstructionQ, obstructionF]
    · simp only [obstructionQ, obstructionF, ↓reduceIte]
      have hne : ε ≠ 0 := ne_of_gt hε
      field_simp [hne]
  · intro K hK ⟨g, hg, hreg⟩
    have h1 := hreg ⟨obstructionQ ε false, false, rfl⟩ ⟨obstructionQ ε true, true, rfl⟩
    rw [← hg false, ← hg true] at h1
    have hq : absDiscrepancy (obstructionQ ε false) (obstructionQ ε true) = ε / 2 := by
      simp only [absDiscrepancy, obstructionQ, Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg]
      exact abs_of_pos (by linarith)
    have hf : absDiscrepancy (obstructionF false) (obstructionF true) = 1 := by
      norm_num [absDiscrepancy, obstructionF]
    rw [hq, hf] at h1
    linarith

/-- Sharpness of the `K = 2, d_q_hat = 1/10, ηA = ηB = 1/100` boundary at `13/50`:
strictly above `13/50` rejects `2`-Lipschitz factorization, while exact equality `13/50`
is attained by a lawful `2`-Lipschitz factorization. -/
theorem lipschitz_boundary_sharpness :
    (∀ (J A B : Type) (q : J → A) (f : J → B) (dA : A → A → ℝ) (dB : B → B → ℝ),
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
      FactorsWithModulus q f absDiscrepancy absDiscrepancy (fun t => 2 * t)) := by
  constructor
  · intro J A B q f dA dB hdA hdB ⟨x, y, qxHat, qyHat, fxHat, fyHat, hAx, hAy, hAq, hBx, hBy, hgt⟩
    apply not_factorsWithModulus_of_noisy_gap q f dA dB (fun t => 2 * t) hdA hdB
      (fun a b hab => by linarith) hAx hAy hBx hBy
    linarith
  · refine ⟨fun b => if b then (3/25 : ℝ) else 0, fun b => if b then (6/25 : ℝ) else 0,
      (1/100 : ℝ), (11/100 : ℝ), (-1/100 : ℝ), (25/100 : ℝ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [absDiscrepancy]
    · norm_num [absDiscrepancy]
    · norm_num [absDiscrepancy]
    · norm_num [absDiscrepancy]
    · norm_num [absDiscrepancy]
    · norm_num [absDiscrepancy]
    · refine ⟨fun a => 2 * a.val, ?_, ?_⟩
      · intro b; cases b <;> norm_num
      · intro a a'
        change |2 * a.val - 2 * a'.val| ≤ 2 * |a.val - a'.val|
        have h : 2 * a.val - 2 * a'.val = 2 * (a.val - a'.val) := by ring
        rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

end SixBirdsQGGR.Completion.Ext
