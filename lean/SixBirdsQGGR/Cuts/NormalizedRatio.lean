import SixBirdsQGGR.Cuts.PartitionPolynomial
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Localization.FractionRing

/-! Owning T8 source staged from an accepted private proof epoch.
Only imports and this historical-preparation comment changed. This qualified
module still requires its own compilation, exported-axiom and production checks.
Exact source ancestry is recorded in archived-development-record
-/
noncomputable section
open scoped BigOperators

namespace SixBirdsQGGR.CutPartition.Ratio

abbrev QPoly := Polynomial ℚ
abbrev CutField := FractionRing QPoly

def rationalize : Polynomial ℕ →+* QPoly :=
  Polynomial.mapRingHom (Nat.castRingHom ℚ)

def embedding : Polynomial ℕ →+* CutField :=
  (algebraMap QPoly CutField).comp rationalize

theorem rationalize_injective : Function.Injective rationalize := by
  exact Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective

theorem embedding_injective : Function.Injective embedding :=
  (IsFractionRing.injective QPoly CutField).comp rationalize_injective

theorem rationalize_coefficient (P : Polynomial ℕ) (k : ℕ) :
    (rationalize P).coeff k = (P.coeff k : ℚ) := by
  simp [rationalize, Polynomial.coeff_map]

theorem rationalize_ne_zero {P : Polynomial ℕ} (hP : P ≠ 0) : rationalize P ≠ 0 := by
  intro h
  apply hP
  apply rationalize_injective
  simpa only [map_zero] using h

theorem embedding_ne_zero {P : Polynomial ℕ} (hP : P ≠ 0) : embedding P ≠ 0 := by
  intro h
  apply hP
  apply embedding_injective
  simpa only [map_zero] using h

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Literal formal cut ratio in FractionRing(Polynomial ℚ). The integer
capacities must be cleared into one common variable before comparison. -/
def normalized (G : CutGraph.Graph V E) (T A : Finset V) (n : E → ℕ) : CutField :=
  embedding (polynomial G T A n) / embedding (polynomial G T ∅ n)

theorem rational_empty_denominator_ne_zero
    (G : CutGraph.Graph V E) (T : Finset V) (n : E → ℕ) :
    rationalize (polynomial G T ∅ n) ≠ 0 :=
  rationalize_ne_zero (nonzero G T ∅ n)

/-- Nonzero comes from the complete inhabited assignment carrier. It is not
an extra record field or an assumed analytic value of a denominator. -/
theorem empty_denominator_ne_zero
    (G : CutGraph.Graph V E) (T : Finset V) (n : E → ℕ) :
    embedding (polynomial G T ∅ n) ≠ 0 :=
  embedding_ne_zero (nonzero G T ∅ n)

/-- Exact formal equality reduces to the actual natural-polynomial cross
products, with faithful passage through both coefficient and fraction fields. -/
theorem normalized_eq_iff_cross_product
    (G : CutGraph.Graph V E) (T A : Finset V) (left right : E → ℕ) :
    normalized G T A left = normalized G T A right ↔
      polynomial G T A left * polynomial G T ∅ right =
        polynomial G T A right * polynomial G T ∅ left := by
  unfold normalized
  constructor
  · intro h
    apply embedding_injective
    have hc := (div_eq_div_iff (empty_denominator_ne_zero G T left)
      (empty_denominator_ne_zero G T right)).mp h
    simpa only [map_mul] using hc
  · intro h
    apply (div_eq_div_iff (empty_denominator_ne_zero G T left)
      (empty_denominator_ne_zero G T right)).mpr
    simpa only [map_mul] using congrArg embedding h

theorem normalized_ne_of_cross_coefficient
    (G : CutGraph.Graph V E) (T A : Finset V) (left right : E → ℕ) (k : ℕ)
    (hk : (polynomial G T A left * polynomial G T ∅ right).coeff k ≠
      (polynomial G T A right * polynomial G T ∅ left).coeff k) :
    normalized G T A left ≠ normalized G T A right := by
  intro h
  exact hk (congrArg (fun P : Polynomial ℕ => P.coeff k)
    ((normalized_eq_iff_cross_product G T A left right).mp h))

/-- Signed differences are formed only after the faithful map into ℚ[X]. -/
def crossDifference (G : CutGraph.Graph V E) (T A : Finset V)
    (left right : E → ℕ) : QPoly :=
  rationalize (polynomial G T A left * polynomial G T ∅ right) -
    rationalize (polynomial G T A right * polynomial G T ∅ left)

theorem normalized_eq_iff_crossDifference_zero
    (G : CutGraph.Graph V E) (T A : Finset V) (left right : E → ℕ) :
    normalized G T A left = normalized G T A right ↔
      crossDifference G T A left right = 0 := by
  rw [normalized_eq_iff_cross_product]
  unfold crossDifference
  rw [sub_eq_zero]
  exact rationalize_injective.eq_iff.symm

theorem normalized_ne_of_signed_coefficient
    (G : CutGraph.Graph V E) (T A : Finset V) (left right : E → ℕ) (k : ℕ)
    (hk : (crossDifference G T A left right).coeff k ≠ 0) :
    normalized G T A left ≠ normalized G T A right := by
  intro h
  have hz := (normalized_eq_iff_crossDifference_zero G T A left right).mp h
  exact hk (by simp [hz])

end SixBirdsQGGR.CutPartition.Ratio
