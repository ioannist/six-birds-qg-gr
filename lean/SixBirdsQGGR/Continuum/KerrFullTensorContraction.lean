import SixBirdsQGGR.Continuum.KerrRingCurvature

/-!
P5173, V2.C2.FAMILY: SOURCE ONLY, not compiled or accepted.
Genuine four-index raising and contraction of P5167's explicit coordinate
2-jet Riemann tensor. The finite compression is proved independently of
the scalar table. Native Levi-Civita identification is NOT claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped BigOperators Classical
namespace SixBirdsQGGR.Continuum.C2KerrFullTensorContraction
open C2KerrRingCurvature

abbrev Tensor4 := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

theorem inverse_symmetric (s M a r : ℝ) (i j : Fin 4) :
    equatorInverse s M a r i j = equatorInverse s M a r j i := by
  fin_cases i <;> fin_cases j <;> simp (config := {congrConsts := false}) [equatorInverse]

theorem firstJet_metric_symmetric (s M a r : ℝ) (k i j : Fin 4) :
    firstJet s M a r k i j = firstJet s M a r k j i := by
  have h : radialFirst s M a r i j = radialFirst s M a r j i := by
    fin_cases i <;> fin_cases j <;> simp (config := {congrConsts := false}) [radialFirst]
  simp (config := {congrConsts := false}) only [firstJet, h]

theorem secondJet_metric_symmetric (s M a r : ℝ) (k l i j : Fin 4) :
    secondJet s M a r k l i j = secondJet s M a r k l j i := by
  have h₁ : radialSecond s M a r i j = radialSecond s M a r j i := by
    fin_cases i <;> fin_cases j <;> simp (config := {congrConsts := false}) [radialSecond]
  have h₂ : transverseSecond s M a r i j = transverseSecond s M a r j i := by
    fin_cases i <;> fin_cases j <;> simp (config := {congrConsts := false}) [transverseSecond]
  simp (config := {congrConsts := false}) only [secondJet, h₁, h₂]

theorem secondJet_coordinate_symmetric (s M a r : ℝ) (k l i j : Fin 4) :
    secondJet s M a r k l i j = secondJet s M a r l k i j := by
  by_cases hk : k=1 <;> by_cases hl : l=1 <;>
    by_cases hk₂ : k=2 <;> by_cases hl₂ : l=2 <;>
    simp_all (config := {congrConsts := false}) [secondJet]

theorem christoffel_lower_symmetric (s M a r : ℝ) (e b c : Fin 4) :
    christoffelFirst s M a r e b c = christoffelFirst s M a r e c b := by
  unfold christoffelFirst
  rw [firstJet_metric_symmetric s M a r e b c]
  ring

def linearRiemann (s M a r : ℝ) (i j k l : Fin 4) : ℝ :=
  (secondJet s M a r j k i l+secondJet s M a r i l j k-
    secondJet s M a r j l i k-secondJet s M a r i k j l)/2

def gammaProduct (s M a r : ℝ) (i j k l : Fin 4) : ℝ :=
  ∑ e, ∑ f, equatorInverse s M a r e f *
    christoffelFirst s M a r e i j * christoffelFirst s M a r f k l

theorem gammaProduct_first_symmetric (s M a r : ℝ) (i j k l : Fin 4) :
    gammaProduct s M a r i j k l = gammaProduct s M a r j i k l := by
  simp (config := {congrConsts := false}) only [gammaProduct, christoffel_lower_symmetric]

theorem gammaProduct_last_symmetric (s M a r : ℝ) (i j k l : Fin 4) :
    gammaProduct s M a r i j k l = gammaProduct s M a r i j l k := by
  simp (config := {congrConsts := false}) only [gammaProduct, christoffel_lower_symmetric]

theorem gammaProduct_blocks_symmetric (s M a r : ℝ) (i j k l : Fin 4) :
    gammaProduct s M a r i j k l = gammaProduct s M a r k l i j := by
  unfold gammaProduct
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  rw [inverse_symmetric s M a r f e]
  ring

theorem linearRiemann_first_antisymmetric (s M a r : ℝ) (i j k l : Fin 4) :
    linearRiemann s M a r j i k l = -linearRiemann s M a r i j k l := by
  unfold linearRiemann
  ring

theorem linearRiemann_last_antisymmetric (s M a r : ℝ) (i j k l : Fin 4) :
    linearRiemann s M a r i j l k = -linearRiemann s M a r i j k l := by
  unfold linearRiemann
  ring

theorem linearRiemann_blocks_symmetric (s M a r : ℝ) (i j k l : Fin 4) :
    linearRiemann s M a r k l i j = linearRiemann s M a r i j k l := by
  simp (config := {congrConsts := false}) only [linearRiemann, secondJet_metric_symmetric,
    secondJet_coordinate_symmetric]
  ring

theorem jetRiemann_split (s M a r : ℝ) (i j k l : Fin 4) :
    jetRiemann s M a r i j k l = linearRiemann s M a r i j k l +
      gammaProduct s M a r i l j k-gammaProduct s M a r i k j l := by
  simp (config := {congrConsts := false}) only [jetRiemann, linearRiemann, gammaProduct, mul_sub,
    Finset.sum_sub_distrib, mul_assoc]
  ring

/-- Actual explicit tensor symmetries, without an assumed curvature record.
They even hold for arbitrary s,r in the totalized rational jet definitions. -/
theorem jetRiemann_first_antisymmetric (s M a r : ℝ) (i j k l : Fin 4) :
    jetRiemann s M a r j i k l = -jetRiemann s M a r i j k l := by
  rw [jetRiemann_split, jetRiemann_split,
    linearRiemann_first_antisymmetric,
    gammaProduct_blocks_symmetric s M a r j l i k,
    gammaProduct_blocks_symmetric s M a r j k i l]
  ring

theorem jetRiemann_last_antisymmetric (s M a r : ℝ) (i j k l : Fin 4) :
    jetRiemann s M a r i j l k = -jetRiemann s M a r i j k l := by
  rw [jetRiemann_split, jetRiemann_split, linearRiemann_last_antisymmetric]
  ring

theorem jetRiemann_blocks_symmetric (s M a r : ℝ) (i j k l : Fin 4) :
    jetRiemann s M a r k l i j = jetRiemann s M a r i j k l := by
  have h₁ : gammaProduct s M a r k j l i = gammaProduct s M a r i l j k := by
    rw [gammaProduct_first_symmetric s M a r k j l i,
      gammaProduct_last_symmetric s M a r j k l i,
      gammaProduct_blocks_symmetric s M a r j k i l]
  have h₂ : gammaProduct s M a r k i l j = gammaProduct s M a r i k j l := by
    rw [gammaProduct_first_symmetric s M a r k i l j,
      gammaProduct_last_symmetric s M a r i k l j]
  rw [jetRiemann_split, jetRiemann_split,
    linearRiemann_blocks_symmetric, h₁, h₂]

/-- The only enumeration lemma: sixteen ordered pairs become six pairs
and their reversals. The diagonal is separately accounted for. -/
theorem sum_ordered_pairs (f : Fin 4 → Fin 4 → ℝ) (hz : ∀ i, f i i=0) :
    (∑ i, ∑ j, f i j) =
      ∑ p : Fin 6, (f (pairFirst p) (pairSecond p)+f (pairSecond p) (pairFirst p)) := by
  simp (config := {congrConsts := false})
    [Fin.sum_univ_succ, pairFirst, pairSecond, hz]
  <;> ring

theorem antisymmetric_diagonal (T : Fin 4 → Fin 4 → ℝ)
    (hT : ∀ i j, T j i = -T i j) (i : Fin 4) : T i i=0 := by
  have h := hT i i
  linarith

theorem weighted_antisymmetric_sum (A B : Fin 4 → ℝ) (T : Fin 4 → Fin 4 → ℝ)
    (hT : ∀ i j, T j i = -T i j) :
    (∑ i, ∑ j, A i*B j*T i j) = ∑ p : Fin 6,
      (A (pairFirst p)*B (pairSecond p)-A (pairSecond p)*B (pairFirst p))*
        T (pairFirst p) (pairSecond p) := by
  rw [sum_ordered_pairs (fun i j => A i*B j*T i j)
    (fun i => by
      change A i*B i*T i i=0
      rw [antisymmetric_diagonal T hT i]
      ring)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hT (pairFirst p) (pairSecond p)]
  ring

def rowWedge (g : Mat) (i j : Fin 4) (p : Fin 6) : ℝ :=
  g i (pairFirst p)*g j (pairSecond p)-g i (pairSecond p)*g j (pairFirst p)

theorem rowWedge_swap (g : Mat) (i j : Fin 4) (p : Fin 6) :
    rowWedge g j i p = -rowWedge g i j p := by
  unfold rowWedge
  ring

/-- Four actual index raisings. All four summed indices range independently
over Fin 4; factoring the first two coefficients does not change this. -/
def raiseFour (g : Mat) (R : Tensor4) (i j k l : Fin 4) : ℝ :=
  ∑ a, ∑ b, g i a*g j b*(∑ c, ∑ d, g k c*g l d*R a b c d)

theorem raiseFour_expanded (g : Mat) (R : Tensor4) (i j k l : Fin 4) :
    raiseFour g R i j k l =
      ∑ a, ∑ b, ∑ c, ∑ d, g i a*g j b*g k c*g l d*R a b c d := by
  simp (config := {congrConsts := false}) only [raiseFour, Finset.mul_sum, mul_assoc]

/-- Compression of four independently raised indices, using only the two
proved antisymmetries. No 4^8 scalar expression is expanded. -/
theorem raiseFour_eq_pairs (g : Mat) (R : Tensor4)
    (h₁ : ∀ i j k l, R j i k l = -R i j k l)
    (h₂ : ∀ i j k l, R i j l k = -R i j k l) (i j k l : Fin 4) :
    raiseFour g R i j k l = ∑ p : Fin 6, ∑ q : Fin 6,
      rowWedge g i j p*R (pairFirst p) (pairSecond p) (pairFirst q) (pairSecond q)*
        rowWedge g k l q := by
  have hinner (a b : Fin 4) :
      (∑ c, ∑ d, g k c*g l d*R a b c d) =
        ∑ q : Fin 6, rowWedge g k l q*R a b (pairFirst q) (pairSecond q) := by
    exact weighted_antisymmetric_sum (g k) (g l) (R a b) (h₂ a b)
  unfold raiseFour
  simp_rw (config := {congrConsts := false}) [hinner, Finset.mul_sum]
  calc
    (∑ a, ∑ b, ∑ q : Fin 6,
        g i a*g j b*(rowWedge g k l q*R a b (pairFirst q) (pairSecond q))) =
        ∑ a, ∑ q : Fin 6, ∑ b,
          g i a*g j b*(rowWedge g k l q*R a b (pairFirst q) (pairSecond q)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ q : Fin 6, ∑ a, ∑ b,
        g i a*g j b*(rowWedge g k l q*R a b (pairFirst q) (pairSecond q)) := by
      rw [Finset.sum_comm]
    _ = ∑ q : Fin 6, ∑ p : Fin 6,
        rowWedge g i j p*(rowWedge g k l q*
          R (pairFirst p) (pairSecond p) (pairFirst q) (pairSecond q)) := by
      apply Finset.sum_congr rfl
      intro q hq
      apply weighted_antisymmetric_sum
      intro a b
      rw [h₁ a b (pairFirst q) (pairSecond q)]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      ring

theorem raiseFour_first_antisymmetric (g : Mat) (R : Tensor4)
    (h₁ : ∀ i j k l, R j i k l = -R i j k l)
    (h₂ : ∀ i j k l, R i j l k = -R i j k l) (i j k l : Fin 4) :
    raiseFour g R j i k l = -raiseFour g R i j k l := by
  rw [raiseFour_eq_pairs g R h₁ h₂, raiseFour_eq_pairs g R h₁ h₂]
  simp (config := {congrConsts := false}) only [rowWedge_swap g i j, neg_mul, Finset.sum_neg_distrib]

theorem raiseFour_last_antisymmetric (g : Mat) (R : Tensor4)
    (h₁ : ∀ i j k l, R j i k l = -R i j k l)
    (h₂ : ∀ i j k l, R i j l k = -R i j k l) (i j k l : Fin 4) :
    raiseFour g R i j l k = -raiseFour g R i j k l := by
  rw [raiseFour_eq_pairs g R h₁ h₂, raiseFour_eq_pairs g R h₁ h₂]
  simp (config := {congrConsts := false}) only [rowWedge_swap g k l, mul_neg, Finset.sum_neg_distrib]

theorem sum_symmetric_pairs (f : Fin 4 → Fin 4 → ℝ)
    (hz : ∀ i, f i i=0) (hs : ∀ i j, f j i=f i j) :
    (∑ i, ∑ j, f i j) = 2*∑ p : Fin 6, f (pairFirst p) (pairSecond p) := by
  rw [sum_ordered_pairs f hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [hs (pairFirst p) (pairSecond p)]
  ring

theorem antisymmetric_product_sum (R S : Fin 4 → Fin 4 → ℝ)
    (hR : ∀ i j, R j i = -R i j) (hS : ∀ i j, S j i = -S i j) :
    (∑ i, ∑ j, R i j*S i j) =
      2*∑ p : Fin 6, R (pairFirst p) (pairSecond p)*S (pairFirst p) (pairSecond p) := by
  apply sum_symmetric_pairs
  · intro i
    rw [antisymmetric_diagonal R hR i]
    ring
  · intro i j
    rw [hR i j, hS i j]
    ring

theorem contraction_eq_pairs (R S : Tensor4)
    (hR₁ : ∀ i j k l, R j i k l = -R i j k l)
    (hR₂ : ∀ i j k l, R i j l k = -R i j k l)
    (hS₁ : ∀ i j k l, S j i k l = -S i j k l)
    (hS₂ : ∀ i j k l, S i j l k = -S i j k l) :
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l*S i j k l) =
      4*∑ p : Fin 6, ∑ q : Fin 6,
        R (pairFirst p) (pairSecond p) (pairFirst q) (pairSecond q)*
        S (pairFirst p) (pairSecond p) (pairFirst q) (pairSecond q) := by
  have hz (i : Fin 4) : (∑ k, ∑ l, R i i k l*S i i k l)=0 := by
    have hdiag (k l : Fin 4) : R i i k l=0 := by
      have h := hR₁ i i k l
      linarith
    simp (config := {congrConsts := false}) only [hdiag, zero_mul, Finset.sum_const_zero]
  have hs (i j : Fin 4) :
      (∑ k, ∑ l, R j i k l*S j i k l) = ∑ k, ∑ l, R i j k l*S i j k l := by
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l hl
    rw [hR₁ i j k l, hS₁ i j k l]
    ring
  rw [sum_symmetric_pairs (fun i j => ∑ k, ∑ l, R i j k l*S i j k l) hz hs]
  have hinner (p : Fin 6) :
      (∑ k, ∑ l, R (pairFirst p) (pairSecond p) k l*S (pairFirst p) (pairSecond p) k l) =
        2*∑ q : Fin 6,
          R (pairFirst p) (pairSecond p) (pairFirst q) (pairSecond q)*
          S (pairFirst p) (pairSecond p) (pairFirst q) (pairSecond q) := by
    exact antisymmetric_product_sum (R (pairFirst p) (pairSecond p))
      (S (pairFirst p) (pairSecond p))
      (hR₂ (pairFirst p) (pairSecond p)) (hS₂ (pairFirst p) (pairSecond p))
  simp_rw (config := {congrConsts := false}) [hinner]
  rw [← Finset.mul_sum]
  ring

theorem inverseWedge_symmetric (s M a r : ℝ) (p q : Fin 6) :
    inverseWedge s M a r p q = inverseWedge s M a r q p := by
  simp (config := {congrConsts := false}) only [inverseWedge, inverse_symmetric]
  ring

def fullRaisedRiemann (s M a r : ℝ) : Tensor4 :=
  raiseFour (equatorInverse s M a r) (jetRiemann s M a r)

def fullContraction (s M a r : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, jetRiemann s M a r i j k l*fullRaisedRiemann s M a r i j k l

theorem fullRaisedRiemann_pair_return (s M a r : ℝ) (p q : Fin 6) :
    fullRaisedRiemann s M a r (pairFirst p) (pairSecond p) (pairFirst q) (pairSecond q) =
      raisedPair s M a r p q := by
  rw [fullRaisedRiemann, raiseFour_eq_pairs _ _
    (jetRiemann_first_antisymmetric s M a r) (jetRiemann_last_antisymmetric s M a r)]
  change (∑ x : Fin 6, ∑ y : Fin 6,
    inverseWedge s M a r p x*jetPair s M a r x y*inverseWedge s M a r q y) =
      (inverseWedge s M a r*jetPair s M a r*inverseWedge s M a r) p q
  simp (config := {congrConsts := false}) only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  rw [inverseWedge_symmetric s M a r q y]

/-- Full arbitrary-index contraction returns to the existing six-pair
readout. This proof uses no scalar answer and no symmetry premise for the
actual tensor. s²=1 and r≠0 are only needed for the numerical scalar value. -/
theorem fullContraction_eq_equatorialJetScalar (s M a r : ℝ) :
    fullContraction s M a r = equatorialJetScalar s M a r := by
  unfold fullContraction
  rw [contraction_eq_pairs (jetRiemann s M a r) (fullRaisedRiemann s M a r)
    (jetRiemann_first_antisymmetric s M a r)
    (jetRiemann_last_antisymmetric s M a r)
    (raiseFour_first_antisymmetric _ _ (jetRiemann_first_antisymmetric s M a r)
      (jetRiemann_last_antisymmetric s M a r))
    (raiseFour_last_antisymmetric _ _ (jetRiemann_first_antisymmetric s M a r)
      (jetRiemann_last_antisymmetric s M a r))]
  simp (config := {congrConsts := false}) only [fullRaisedRiemann_pair_return, equatorialJetScalar, jetPair]

theorem fullContraction_eq (s M a r : ℝ) (hs : s^2=1) (hr : r≠0) :
    fullContraction s M a r = 48*M^2/r^6 := by
  rw [fullContraction_eq_equatorialJetScalar]
  exact equatorialJetScalar_eq s M a r hs hr

end SixBirdsQGGR.Continuum.C2KerrFullTensorContraction
end
