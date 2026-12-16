import AssignmentCodes

/-! P223 SOURCE ONLY. Executable integer edge arrays and sums over Fin(2^i).
Classical cut enumeration appears only in the mathematical return proofs. -/
open scoped BigOperators
namespace SixBirdsQGGR.CutPartition.Codes

structure GraphCode (t i e : ℕ) where
  sources : Vector (Fin (t + i)) e
  targets : Vector (Fin (t + i)) e

def GraphCode.graph {t i e : ℕ} (G : GraphCode t i e) :
    CutGraph.Graph (Fin (t + i)) (Fin e) where
  source := G.sources.get
  target := G.targets.get

/-- Only edge-array lookup, Boolean equality and natural addition. -/
def cost {t i e : ℕ} (G : GraphCode t i e) (weights : Vector ℕ e)
    (mask : Fin t → Bool) (free : Fin i → Bool) : ℕ :=
  ∑ a : Fin e, if spin mask free (G.sources.get a) =
    spin mask free (G.targets.get a) then 0 else weights.get a

def costCode {t i e : ℕ} (G : GraphCode t i e) (weights : Vector ℕ e)
    (mask : Fin t → Bool) (r : Fin (2 ^ i)) : ℕ :=
  cost G weights mask (assignmentEquiv i r)

/-- Full coefficients count assignments, with collisions retained. No array of
length k is allocated; k is used only for equality tests. -/
def coefficientCount {t i e : ℕ} (G : GraphCode t i e) (weights : Vector ℕ e)
    (mask : Fin t → Bool) (k : ℕ) : ℕ :=
  ∑ r : Fin (2 ^ i), if costCode G weights mask r = k then 1 else 0

theorem cost_return {t i e : ℕ} (G : GraphCode t i e) (weights : Vector ℕ e)
    (mask : Fin t → Bool) (free : Fin i → Bool) :
    cost G weights mask free =
      exponent G.graph (terminals t i) (region mask) weights.get (toCut mask free) := rfl

theorem costCode_return {t i e : ℕ} (G : GraphCode t i e) (weights : Vector ℕ e)
    (mask : Fin t → Bool) (r : Fin (2 ^ i)) :
    costCode G weights mask r = exponent G.graph (terminals t i) (region mask)
      weights.get (codeCutEquiv mask r) := rfl

theorem coefficientCount_return {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) (k : ℕ) :
    coefficientCount G weights mask k =
      (polynomial G.graph (terminals t i) (region mask) weights.get).coeff k := by
  classical
  rw [coefficient]
  unfold coefficientCount
  simp_rw [costCode_return]
  exact (codeCutEquiv mask).sum_comp
    (fun s : CutGraph.Cut (terminals t i) (region mask) =>
      if exponent G.graph (terminals t i) (region mask) weights.get s = k
        then (1 : ℕ) else 0)

/-- A proof-only polynomial expansion used to justify the arithmetic checker.
It does not occur in executable coefficientCount or crossCount. -/
noncomputable def codePolynomial {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) : Polynomial ℕ :=
  ∑ r : Fin (2 ^ i), Polynomial.monomial (costCode G weights mask r) 1

theorem codePolynomial_return {t i e : ℕ} (G : GraphCode t i e)
    (weights : Vector ℕ e) (mask : Fin t → Bool) :
    codePolynomial G weights mask =
      polynomial G.graph (terminals t i) (region mask) weights.get := by
  classical
  unfold codePolynomial polynomial
  simp_rw [costCode_return]
  exact (codeCutEquiv mask).sum_comp
    (fun s : CutGraph.Cut (terminals t i) (region mask) =>
      Polynomial.monomial (exponent G.graph (terminals t i) (region mask) weights.get s) (1 : ℕ))

@[simp] theorem region_false (t i : ℕ) :
    region (i := i) (fun _ : Fin t => false) = ∅ := by
  have hspin : spin (fun _ : Fin t => false) (fun _ : Fin i => false) =
      (fun _ : Fin (t + i) => false) := by
    funext v
    refine Fin.addCases ?_ ?_ v
    · intro j; simp [spin]
    · intro j; simp [spin]
  simp [region, hspin]

/-- Cross coefficient as pairs of region/empty assignments, at most 32²
pairs on the pinned input family. It never enumerates an antidiagonal up to k. -/
def crossCount {t i e : ℕ} (G : GraphCode t i e)
    (left right : Vector ℕ e) (mask : Fin t → Bool) (k : ℕ) : ℕ :=
  ∑ x : Fin (2 ^ i), ∑ y : Fin (2 ^ i),
    if costCode G left mask x + costCode G right (fun _ => false) y = k
      then 1 else 0

theorem codeProduct_coefficient {t i e : ℕ} (G : GraphCode t i e)
    (left right : Vector ℕ e) (mask : Fin t → Bool) (k : ℕ) :
    (codePolynomial G left mask * codePolynomial G right (fun _ => false)).coeff k =
      crossCount G left right mask k := by
  classical
  simp only [codePolynomial, Finset.sum_mul, Finset.mul_sum,
    Polynomial.finset_sum_coeff, Polynomial.monomial_mul_monomial,
    one_mul, Polynomial.coeff_monomial, crossCount]
  exact Finset.sum_comm

theorem crossCount_return {t i e : ℕ} (G : GraphCode t i e)
    (left right : Vector ℕ e) (mask : Fin t → Bool) (k : ℕ) :
    crossCount G left right mask k =
      (polynomial G.graph (terminals t i) (region mask) left.get *
       polynomial G.graph (terminals t i) ∅ right.get).coeff k := by
  rw [← codeProduct_coefficient, codePolynomial_return, codePolynomial_return,
    region_false]

end SixBirdsQGGR.CutPartition.Codes
