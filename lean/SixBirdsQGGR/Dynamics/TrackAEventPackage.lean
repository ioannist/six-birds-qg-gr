import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Mathlib
import BornCalculus.IntegerFrame
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Real.Sqrt
import SixBirdsQGGR.Substrate.Inputs.FamilyReadouts
import SixBirdsQGGR.Substrate.Inputs.KernelInputs
import Mathlib.Algebra.Group.Action.Defs
import SixBirdsQGGR.Join.PackageSemantics
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
P2137 FRESH scientific owner: SixBirdsQGGR.Dynamics.TrackAEventPackage.
Proof source is delivered anew; historical objects/receipts supply no authority.
All scientific bodies below are byte-preserved after their exact import heads.
Only named section wrappers, explicit EOF closes and the stated option reset are added.
Assembly is SOURCE construction, not parsing, typing, axiom audit or D1 completion.
-/

/- P2137 BEGIN 1 PowerSupport source-sha256=dfc8b4f941bbbf0b8af6fefe3d4a9bc66e61ed914f114e9015d2372b1bcc43ec -/
section P2137_Segment_01

/-! P187: independent algebraic inputs to the all-positive-power qQ route.
No source-kernel certificates or quantum nonfactorization conclusion are
assumed or supplied by this file. The finite source inputs remain separate.
-/

open scoped BigOperators
namespace QuantumPowerSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem centered_weights_nonconstant [Nonempty ι] (w : ι → ℝ)
    (hcentered : (∑ i, w i) = 0) (hsquare : 0 < ∑ i, (w i) ^ 2) :
    ∃ i j, w i ≠ w j := by
  classical
  by_contra h
  push_neg at h
  let i : ι := Classical.choice inferInstance
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : (Fintype.card ι : ℝ) * w i = 0 := by
    calc
      (Fintype.card ι : ℝ) * w i = ∑ _ : ι, w i := by simp
      _ = ∑ j, w j := Finset.sum_congr rfl fun j _ => (h j i).symm
      _ = 0 := hcentered
  have hi : w i = 0 := (mul_eq_zero.mp hsum).resolve_left hcard
  have hz (j : ι) : w j = 0 := (h j i).trans hi
  have hnormzero : (∑ j, (w j) ^ 2) = 0 := by simp [hz]
  rw [hnormzero] at hsquare
  exact lt_irrefl _ hsquare

theorem power_nonnegative (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (m : ℕ) : ∀ i j, 0 ≤ (K ^ m) i j := by
  induction m with
  | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hK k j)

theorem diagonal_power_lower (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (m : ℕ) (i : ι) :
    K i i ^ m ≤ (K ^ m) i i := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        K i i ^ (m + 1) = K i i ^ m * K i i := pow_succ _ _
        _ ≤ (K ^ m) i i * K i i := mul_le_mul_of_nonneg_right ih (hK i i)
        _ ≤ (K ^ (m + 1)) i i := by
          rw [pow_succ, Matrix.mul_apply]
          exact Finset.single_le_sum
            (fun k _ => mul_nonneg (power_nonnegative K hK m i k) (hK k i))
            (Finset.mem_univ i)

theorem diagonal_power_positive (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hdiag : ∀ i, 0 < K i i)
    (m : ℕ) (i : ι) : 0 < (K ^ m) i i :=
  lt_of_lt_of_le (pow_pos (hdiag i) m) (diagonal_power_lower K hK m i)

/-- Retain the path i -> j followed by m loops at j. -/
theorem off_diagonal_power_lower (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (m : ℕ) (i j : ι) :
    K i j * K j j ^ m ≤ (K ^ (m + 1)) i j := by
  calc
    K i j * K j j ^ m ≤ K i j * (K ^ m) j j :=
      mul_le_mul_of_nonneg_left (diagonal_power_lower K hK m j) (hK i j)
    _ ≤ (K ^ (m + 1)) i j := by
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.single_le_sum
        (fun k _ => mul_nonneg (hK i k) (power_nonnegative K hK m k j))
        (Finset.mem_univ j)

theorem positive_entry_persists (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hdiag : ∀ i, 0 < K i i)
    {i j : ι} (hij : 0 < K i j) (m : ℕ) :
    0 < (K ^ (m + 1)) i j :=
  lt_of_lt_of_le (mul_pos hij (pow_pos (hdiag j) m))
    (off_diagonal_power_lower K hK m i j)

/-- The column part of monomial support; full monomiality implies this. -/
def SingletonColumns (K : Matrix ι ι ℝ) : Prop :=
  ∀ j, ∃ i, 0 < K i j ∧ ∀ k, k ≠ i → K k j = 0

theorem not_singleton_columns_of_positive_diagonal
    (K : Matrix ι ι ℝ) (hdiag : ∀ i, 0 < K i i)
    {i j : ι} (hne : i ≠ j) (hij : 0 < K i j) :
    ¬ SingletonColumns K := by
  intro hmono
  obtain ⟨k, hk, hzero⟩ := hmono j
  have hjk : j = k := by
    by_contra hjk
    exact (ne_of_gt (hdiag j)) (hzero j hjk)
  subst k
  exact (ne_of_gt hij) (hzero i hne)

theorem positive_power_not_singleton_columns (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hdiag : ∀ i, 0 < K i i)
    (hoff : ∃ i j, i ≠ j ∧ 0 < K i j) (m : ℕ) :
    ¬ SingletonColumns (K ^ (m + 1)) := by
  obtain ⟨i, j, hne, hij⟩ := hoff
  exact not_singleton_columns_of_positive_diagonal (K ^ (m + 1))
    (diagonal_power_positive K hK hdiag (m + 1)) hne
    (positive_entry_persists K hK hdiag hij m)

theorem determinant_power_ne_zero (K : Matrix ι ι ℝ)
    (hdet : K.det ≠ 0) (m : ℕ) : (K ^ m).det ≠ 0 := by
  rw [Matrix.det_pow]
  exact pow_ne_zero _ hdet

/-- A nonzero determinant after reduction suffices for any modulus.
Primality is needed by some certificate producers, but not by this return. -/
theorem real_determinant_ne_zero_of_modular (A : Matrix ι ι ℤ) (p : ℕ)
    (hmod : (A.map (Int.castRingHom (ZMod p))).det ≠ 0) :
    (A.map (Int.castRingHom ℝ)).det ≠ 0 := by
  simp only [Int.coe_castRingHom] at hmod ⊢
  have hZ : A.det ≠ 0 := by
    intro hz
    apply hmod
    rw [← Int.cast_det, hz]
    simp
  rw [← Int.cast_det]
  exact_mod_cast hZ

theorem scaled_real_determinant_ne_zero_of_modular
    (A : Matrix ι ι ℤ) (p : ℕ)
    (hmod : (A.map (Int.castRingHom (ZMod p))).det ≠ 0)
    (c : ℝ) (hc : c ≠ 0) :
    (c • A.map (Int.castRingHom ℝ)).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) (real_determinant_ne_zero_of_modular A p hmod)

/-- A literal finite matrix multiplication is enough; a formal Gaussian
elimination algorithm and a prime-field instance are unnecessary for this
return. Constructing and checking B for each actual input remains mandatory. -/
theorem scaled_real_determinant_ne_zero_of_modular_left_inverse
    (A : Matrix ι ι ℤ) (p : ℕ) [Nontrivial (ZMod p)]
    (B : Matrix ι ι (ZMod p))
    (hinverse : B * A.map (Int.castRingHom (ZMod p)) = 1)
    (c : ℝ) (hc : c ≠ 0) :
    (c • A.map (Int.castRingHom ℝ)).det ≠ 0 :=
  scaled_real_determinant_ne_zero_of_modular A p
    (Matrix.det_ne_zero_of_left_inverse hinverse) c hc

end QuantumPowerSupport

#print axioms QuantumPowerSupport.positive_power_not_singleton_columns
#print axioms QuantumPowerSupport.scaled_real_determinant_ne_zero_of_modular

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_01
/- P2137 END 1 PowerSupport -/

/- P2137 BEGIN 2 Hyperplane source-sha256=3049420a7fa32b098874e1d2da4c6404b452cd43a080bc67e00cfe376e59c846 -/
section P2137_Segment_02

/-! Elementary diagonal-form and hyperplane bridges for P184.
Carrier: real functions on a finite type. No radical-independence assumption,
polynomial irreducibility assumption, or quantum factorization premise occurs.
This draft is source-only until an explicit compiler lease is granted. -/

namespace QuantumHyperplane

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

def weighted (h u : I → ℝ) : ℝ := ∑ i, h i * u i

def diagonal (d u : I → ℝ) : ℝ := ∑ i, d i * (u i) ^ 2

/-- A two-coordinate vector lying on the actual hyperplane. -/
def pairVector (h : I → ℝ) (i j : I) : I → ℝ :=
  fun k => if k = i then h j else if k = j then -h i else 0

theorem weighted_pairVector_general (a h : I → ℝ) {i j : I} (hij : i ≠ j) :
    weighted a (pairVector h i j) = a i*h j - a j*h i := by
  have hexp (k : I) : a k * pairVector h i j k =
      (if k = i then a i * h j else 0) +
      (if k = j then -(a j * h i) else 0) := by
    by_cases hki : k = i
    · subst k; simp [pairVector,hij]
    · by_cases hkj : k = j
      · subst k; simp [pairVector,hki]
      · simp [pairVector,hki,hkj]
  simp only [weighted,hexp,Finset.sum_add_distrib]
  simp [sub_eq_add_neg]

theorem weighted_pairVector (h : I → ℝ) {i j : I} (hij : i ≠ j) :
    weighted h (pairVector h i j) = 0 := by
  have hexp (k : I) : h k * pairVector h i j k =
      (if k = i then h i * h j else 0) +
      (if k = j then -(h j * h i) else 0) := by
    by_cases hki : k = i
    · subst k; simp [pairVector, hij]
    · by_cases hkj : k = j
      · subst k; simp [pairVector, hki]
      · simp [pairVector, hki, hkj]
  simp only [weighted, hexp, Finset.sum_add_distrib]
  simp [mul_comm]

theorem diagonal_pairVector (d h : I → ℝ) {i j : I} (hij : i ≠ j) :
    diagonal d (pairVector h i j) = d i * (h j)^2 + d j * (h i)^2 := by
  have hexp (k : I) : d k * (pairVector h i j k)^2 =
      (if k = i then d i * (h j)^2 else 0) +
      (if k = j then d j * (h i)^2 else 0) := by
    by_cases hki : k = i
    · subst k; simp [pairVector, hij]
    · by_cases hkj : k = j
      · subst k; simp [pairVector, hki]
      · simp [pairVector, hki, hkj]
  simp only [diagonal, hexp, Finset.sum_add_distrib]
  simp

/-- Restricting diagonal forms to this hyperplane is injective. -/
theorem diagonal_eq_zero_of_hyperplane
    (h d : I → ℝ) (hcard : 3 ≤ Fintype.card I) (hh : ∀ i, h i ≠ 0)
    (hzero : ∀ u, weighted h u = 0 → diagonal d u = 0) : d = 0 := by
  have hp (i j : I) (hij : i ≠ j) :
      d i * (h j)^2 + d j * (h i)^2 = 0 := by
    simpa only [diagonal_pairVector d h hij] using
      hzero (pairVector h i j) (weighted_pairVector h hij)
  let r : I → ℝ := fun i => d i / (h i)^2
  have hr (i j : I) (hij : i ≠ j) : r i + r j = 0 := by
    dsimp [r]
    rw [div_add_div _ _ (pow_ne_zero 2 (hh i)) (pow_ne_zero 2 (hh j)),
      mul_comm ((h i)^2) (d j), hp i j hij, zero_div]
  obtain ⟨a,b,c,hab,hac,hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card I)
  have ha : r a = 0 := by linarith [hr a b hab, hr a c hac, hr b c hbc]
  funext i
  have hi : r i = 0 := by
    by_cases hia : i = a
    · simpa [hia] using ha
    · linarith [hr i a hia]
  exact (div_eq_zero_iff).mp hi |>.resolve_right (pow_ne_zero 2 (hh i))

/-- Equality of restricted diagonal forms recovers every original coefficient. -/
theorem diagonal_restriction_injective
    (h : I → ℝ) (hcard : 3 ≤ Fintype.card I) (hh : ∀ i, h i ≠ 0) :
    Function.Injective (fun d : I → ℝ =>
      fun u : {u : I → ℝ // weighted h u = 0} => diagonal d u.val) := by
  intro d e hde
  have hz : d - e = 0 := diagonal_eq_zero_of_hyperplane h (d-e) hcard hh (by
    intro u hu
    have heq := congrFun hde ⟨u,hu⟩
    simpa only [diagonal, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] using heq)
  exact sub_eq_zero.mp hz

/-- Association after restriction cannot create a new proportionality. -/
theorem diagonal_proportional_of_restriction
    (h d e : I → ℝ) (c : ℝ) (hcard : 3 ≤ Fintype.card I)
    (hh : ∀ i, h i ≠ 0)
    (heq : ∀ u, weighted h u = 0 → diagonal d u = c * diagonal e u) :
    ∀ i, d i = c * e i := by
  have hz : d - c • e = 0 := diagonal_eq_zero_of_hyperplane h (d-c • e) hcard hh (by
    intro u hu
    have he := heq u hu
    simpa [diagonal, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sub_eq_zero] using he)
  intro i
  have hi := congrFun hz i
  simpa using sub_eq_zero.mp hi

/-- The two desired coordinates, with a third coordinate compensating the constraint. -/
noncomputable def twoCoordinateLift (h : I → ℝ) (i j k : I) (x y : ℝ) : I → ℝ :=
  fun a => if a = i then x else if a = j then y else
    if a = k then -(h i*x+h j*y)/h k else 0

theorem twoCoordinateLift_spec (h : I → ℝ) {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk : h k ≠ 0) (x y : ℝ) :
    weighted h (twoCoordinateLift h i j k x y) = 0 ∧
    twoCoordinateLift h i j k x y i = x ∧
    twoCoordinateLift h i j k x y j = y := by
  have hexp (a : I) : h a * twoCoordinateLift h i j k x y a =
      (if a = i then h i*x else 0) + (if a = j then h j*y else 0) +
      (if a = k then -(h i*x+h j*y) else 0) := by
    by_cases hai : a = i
    · subst a; simp [twoCoordinateLift,hij,hik]
    · by_cases haj : a = j
      · subst a; simp [twoCoordinateLift,hai,hjk]
      · by_cases hak : a = k
        · subst a
          simp [twoCoordinateLift,hai,haj]
          field_simp [hk] <;> ring
        · simp [twoCoordinateLift,hai,haj,hak]
  refine ⟨?_, by simp [twoCoordinateLift], by simp [twoCoordinateLift,Ne.symm hij]⟩
  simp only [weighted, hexp, Finset.sum_add_distrib]
  simp <;> ring

/-- A third coordinate is available for every chosen pair in dimension at least three. -/
theorem exists_third_coordinate (hcard : 3 ≤ Fintype.card I) (i j : I) :
    ∃ k, i ≠ k ∧ j ≠ k := by
  by_contra hnone
  have hcover (k : I) : k = i ∨ k = j := by
    by_contra hne
    simp only [not_or] at hne
    exact hnone ⟨k,Ne.symm hne.1,Ne.symm hne.2⟩
  have hs : (Finset.univ : Finset I) ⊆ {i,j} := by
    intro k _
    simpa using hcover k
  have hc : Fintype.card I ≤ 2 := by
    simpa using (Finset.card_le_card hs).trans (Finset.card_le_two (a:=i) (b:=j))
  omega

/-- Coordinate projection from the hyperplane onto any two coordinates is onto. -/
theorem hyperplane_two_projection_surjective
    (h : I → ℝ) (hh : ∀ i, h i ≠ 0) {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Surjective (fun u : {u : I → ℝ // weighted h u = 0} => (u.val i,u.val j)) := by
  rintro ⟨x,y⟩
  obtain ⟨hH,hi,hj⟩ := twoCoordinateLift_spec h hij hik hjk (hh k) x y
  exact ⟨⟨twoCoordinateLift h i j k x y,hH⟩, Prod.ext hi hj⟩

theorem diagonal_nonneg (d u : I → ℝ) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ diagonal d u := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (sq_nonneg (u i)))

/-- The zero set of a PSD diagonal form annihilates every positively weighted coordinate. -/
theorem coordinate_zero_of_diagonal_zero (d u : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hz : diagonal d u = 0) {i : I} (hi : 0 < d i) : u i = 0 := by
  have hle : d i*(u i)^2 ≤ diagonal d u :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hd j) (sq_nonneg (u j))) (Finset.mem_univ i)
  have hprod : d i*(u i)^2 = 0 := le_antisymm (by simpa [hz] using hle)
    (mul_nonneg (hd i) (sq_nonneg (u i)))
  have hs : (u i)^2 = 0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hi)
  exact sq_eq_zero_iff.mp hs

/-- Homogeneous linear factors on the hyperplane are impossible when the diagonal
has two positive coefficients. This is the rank-at-least-two PSD obstruction,
proved using an explicit two-dimensional lift, without a rank hypothesis. -/
theorem diagonal_not_vanishing_on_linear_kernel
    (h d : I → ℝ) (hh : ∀ i, h i ≠ 0) (hd : ∀ i, 0 ≤ d i)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdi : 0 < d i) (hdj : 0 < d j)
    (L : (I → ℝ) →ₗ[ℝ] ℝ) :
    ¬ (∀ u, weighted h u = 0 → L u = 0 → diagonal d u = 0) := by
  intro hkernel
  let u := twoCoordinateLift h i j k 1 0
  let v := twoCoordinateLift h i j k 0 1
  obtain ⟨huH,hui,huj⟩ := twoCoordinateLift_spec h hij hik hjk (hh k) 1 0
  obtain ⟨hvH,hvi,hvj⟩ := twoCoordinateLift_spec h hij hik hjk (hh k) 0 1
  change u i = 1 at hui
  change u j = 0 at huj
  change v i = 0 at hvi
  change v j = 1 at hvj
  let z : I → ℝ := (L v) • u - (L u) • v
  have hzH : weighted h z = 0 := by
    simp only [weighted,z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
      Finset.sum_sub_distrib]
    simp_rw [mul_left_comm (h _) (L _)]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change L v * weighted h u - L u * weighted h v = 0
    rw [huH,hvH]; ring
  have hzL : L z = 0 := by simp [z]; ring
  have hzQ : diagonal d z = 0 := hkernel z hzH hzL
  have hzi := coordinate_zero_of_diagonal_zero d z hd hzQ hdi
  have hzj := coordinate_zero_of_diagonal_zero d z hd hzQ hdj
  have hLv : L v = 0 := by
    change L v * u i - L u * v i = 0 at hzi
    rw [hui,hvi] at hzi
    linarith
  have hLu : L u = 0 := by
    change L v * u j - L u * v j = 0 at hzj
    rw [huj,hvj] at hzj
    linarith
  have huQ : diagonal d u = 0 := hkernel u huH hLu
  have hui0 := coordinate_zero_of_diagonal_zero d u hd huQ hdi
  have : (1:ℝ) = 0 := hui.symm.trans hui0
  norm_num at this

/-- In particular, there is no product of two homogeneous real linear factors. -/
theorem diagonal_not_product_on_hyperplane
    (h d : I → ℝ) (hh : ∀ i, h i ≠ 0) (hd : ∀ i, 0 ≤ d i)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdi : 0 < d i) (hdj : 0 < d j)
    (L M : (I → ℝ) →ₗ[ℝ] ℝ) :
    ¬ (∀ u, weighted h u = 0 → diagonal d u = L u * M u) := by
  intro hfactor
  apply diagonal_not_vanishing_on_linear_kernel h d hh hd hij hik hjk hdi hdj L
  intro u hu hLu
  rw [hfactor u hu,hLu,zero_mul]

/-- Affine constants do not evade the PSD obstruction: evaluate at zero and
at both u and -u to recover a homogeneous product. -/
theorem diagonal_not_affine_product_on_hyperplane
    (h d : I → ℝ) (hh : ∀ i, h i ≠ 0) (hd : ∀ i, 0 ≤ d i)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdi : 0 < d i) (hdj : 0 < d j)
    (L M : (I → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) :
    ¬ (∀ u, weighted h u = 0 → diagonal d u = (L u+a)*(M u+b)) := by
  intro hfactor
  apply diagonal_not_product_on_hyperplane h d hh hd hij hik hjk hdi hdj L M
  have hab : a*b = 0 := by simpa [weighted,diagonal] using hfactor 0 (by simp [weighted])
  intro u hu
  have hnu : weighted h (-u) = 0 := by simpa [weighted] using congrArg Neg.neg hu
  have h1 := hfactor u hu
  have h2 := hfactor (-u) hnu
  have hdiag : diagonal d (-u) = diagonal d u := by simp [diagonal]
  simp only [hdiag,map_neg] at h2
  nlinarith

/-- A nonzero nonnegative column gives strict positivity on the positive amplitude cone. -/
theorem diagonal_pos_on_positive_cone (d u : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hu : ∀ i, 0 < u i) (hpos : ∃ i, 0 < d i) : 0 < diagonal d u := by
  obtain ⟨i,hi⟩ := hpos
  have hterm : 0 < d i*(u i)^2 := mul_pos hi (sq_pos_of_pos (hu i))
  exact hterm.trans_le (Finset.single_le_sum
    (fun j _ => mul_nonneg (hd j) (sq_nonneg (u j))) (Finset.mem_univ i))

/-- A linear weighted form vanishing on H is proportional to H's defining form. -/
theorem weighted_proportional_of_hyperplane_zero
    (a h : I → ℝ) (p : I) (hh : h p ≠ 0)
    (hz : ∀ u, weighted h u = 0 → weighted a u = 0) :
    ∀ i, a i = (a p/h p)*h i := by
  intro i
  by_cases hip : i = p
  · subst i; field_simp [hh]
  · have he := hz (pairVector h i p) (weighted_pairVector h hip)
    rw [weighted_pairVector_general a h hip] at he
    field_simp [hh]
    nlinarith [he]

/-- Every linear functional is its actual coordinate-weighted sum. -/
theorem linear_eq_weighted (L : (I → ℝ) →ₗ[ℝ] ℝ) (u : I → ℝ) :
    L u = weighted (fun i => L (Pi.single i 1)) u := by
  conv_lhs => rw [pi_eq_sum_univ' u]
  simp only [map_sum,map_smul,smul_eq_mul,weighted]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The scalar-multiple return applies to arbitrary linear functionals, with no
continuity assumption on a putative quantum factor function. -/
theorem linear_proportional_of_hyperplane_zero
    (L : (I → ℝ) →ₗ[ℝ] ℝ) (h : I → ℝ) (p : I) (hh : h p ≠ 0)
    (hz : ∀ u, weighted h u = 0 → L u = 0) :
    ∃ c : ℝ, ∀ u, L u = c*weighted h u := by
  let a : I → ℝ := fun i => L (Pi.single i 1)
  have ha : ∀ i, a i = (a p/h p)*h i :=
    weighted_proportional_of_hyperplane_zero a h p hh (by
      intro u hu
      rw [← linear_eq_weighted L u]
      exact hz u hu)
  refine ⟨a p/h p,fun u => ?_⟩
  rw [linear_eq_weighted L u]
  change weighted a u = _
  unfold weighted
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha i]
  ring

/-- The original target's carrier has the required dimension. -/
theorem fin32_diagonal_restriction_injective
    (h : Fin 32 → ℝ) (hh : ∀ i, h i ≠ 0) :
    Function.Injective (fun d : Fin 32 → ℝ =>
      fun u : {u : Fin 32 → ℝ // weighted h u = 0} => diagonal d u.val) :=
  diagonal_restriction_injective h (by decide) hh

end QuantumHyperplane

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_02
/- P2137 END 2 Hyperplane -/

/- P2137 BEGIN 3 PolynomialFactors source-sha256=ef7517361c6e5183b9f90a01f92cdac23238930657786f0f93488868f2b6740e -/
section P2137_Segment_03

namespace QuantumHyperplane

open MvPolynomial

variable {J : Type*}

/-- A homogeneous real polynomial of degree one evaluates as a genuine linear map.
The proof uses the actual span-of-variables theorem, not an assumed affine decomposition. -/
theorem homogeneous_one_evaluation_linear
    (p : MvPolynomial J ℝ) (hp : p.IsHomogeneous 1) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ, ∀ u, eval u p = L u := by
  have hs : p ∈ Submodule.span ℝ (Set.range (X : J → MvPolynomial J ℝ)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  clear hp
  induction hs using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    exact ⟨LinearMap.proj i, fun u => by simp⟩
  | zero => exact ⟨0, fun u => by simp⟩
  | add p q hp hq ihp ihq =>
    obtain ⟨L,hL⟩ := ihp
    obtain ⟨M,hM⟩ := ihq
    exact ⟨L+M, fun u => by simp [hL,hM]⟩
  | smul a p hp ih =>
    obtain ⟨L,hL⟩ := ih
    exact ⟨a • L, fun u => by simp [smul_eval,hL]⟩

/-- The affine-linear factor representation needed for the total-degree argument. -/
theorem degree_one_evaluation_affine
    (p : MvPolynomial J ℝ) (hp : p.totalDegree = 1) :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ, ∃ a : ℝ, ∀ u, eval u p = L u + a := by
  obtain ⟨L,hL⟩ := homogeneous_one_evaluation_linear (homogeneousComponent 1 p)
    (homogeneousComponent_isHomogeneous 1 p)
  have hdecomp : p = C (coeff 0 p) + homogeneousComponent 1 p := by
    simpa [hp,Finset.sum_range_succ] using (sum_homogeneousComponent p).symm
  refine ⟨L,coeff 0 p,fun u => ?_⟩
  calc
    eval u p = eval u (C (coeff 0 p) + homogeneousComponent 1 p) := congrArg (eval u) hdecomp
    _ = L u + coeff 0 p := by rw [map_add,eval_C,hL]; ring

/-- Polynomial factorization is reduced to an actual affine product of functions.
This is a bridge lemma: its no-affine-product premise is discharged by the
independent PSD/hyperplane theorem in the application. -/
theorem irreducible_of_degree_two_no_affine_product
    (p : MvPolynomial J ℝ) (hp : p.totalDegree = 2)
    (hno : ∀ (L M : (J → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ),
      ¬ (∀ u, eval u p = (L u+a)*(M u+b))) : Irreducible p := by
  classical
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  refine ⟨?_,?_⟩
  · intro hu
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  · intro f g hfg
    by_contra hnon
    push_neg at hnon
    obtain ⟨hfu,hgu⟩ := hnon
    have hf0 : f ≠ 0 := by intro hf; simp [hf] at hfg; exact hp0 hfg
    have hg0 : g ≠ 0 := by intro hg; simp [hg] at hfg; exact hp0 hfg
    have hpos (q : MvPolynomial J ℝ) (hq0 : q ≠ 0) (hqu : ¬ IsUnit q) :
        0 < q.totalDegree := by
      by_contra h
      have hqdeg : q.totalDegree = 0 := by omega
      have hqC := totalDegree_eq_zero_iff_eq_C.mp hqdeg
      apply hqu
      rw [hqC]
      apply IsUnit.map C
      exact isUnit_iff_ne_zero.mpr (by intro hc; apply hq0; simpa [hc] using hqC)
    have hsum : f.totalDegree + g.totalDegree = 2 := by
      simpa [hfg,totalDegree_mul_of_isDomain hf0 hg0] using hp
    have hfdeg : f.totalDegree = 1 := by have := hpos f hf0 hfu; have := hpos g hg0 hgu; omega
    have hgdeg : g.totalDegree = 1 := by omega
    obtain ⟨L,a,hL⟩ := degree_one_evaluation_affine f hfdeg
    obtain ⟨M,b,hM⟩ := degree_one_evaluation_affine g hgdeg
    apply hno L M a b
    intro u
    rw [hfg,map_mul,hL,hM]

end QuantumHyperplane

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_03
/- P2137 END 3 PolynomialFactors -/

/- P2137 BEGIN 4 HyperplaneChart source-sha256=cf5f8cc7e65cfcc857c69bf2cf81a1d26d57839c0d6435144d41dceaee151d38 -/
section P2137_Segment_04

namespace QuantumHyperplane

open scoped BigOperators
open MvPolynomial

variable {n : ℕ}

/-- Eliminate coordinate zero; the coordinates are the genuine hyperplane coordinates. -/
noncomputable def chart (h : Fin (n+1) → ℝ) (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.cons (-(∑ i : Fin n, h i.succ*x i)/h 0) x

def tailLinear : (Fin (n+1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := fun u i => u i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weighted_chart (h : Fin (n+1) → ℝ) (hh : h 0 ≠ 0) (x : Fin n → ℝ) :
    weighted h (chart h x) = 0 := by
  simp only [weighted,Fin.sum_univ_succ,chart,Fin.cons_zero,Fin.cons_succ]
  field_simp [hh]
  ring

theorem chart_tail (h u : Fin (n+1) → ℝ) (hh : h 0 ≠ 0)
    (hu : weighted h u = 0) : chart h (tailLinear u) = u := by
  have hconstraint : h 0*u 0 + ∑ i : Fin n, h i.succ*u i.succ = 0 := by
    simpa [weighted,Fin.sum_univ_succ] using hu
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [chart,Fin.cons_zero,tailLinear,LinearMap.coe_mk,AddHom.coe_mk]
    apply (div_eq_iff hh).mpr
    nlinarith [hconstraint]
  · simp [chart,tailLinear]

/-- The eliminated linear coordinate, as an actual polynomial. -/
noncomputable def eliminatedPolynomial (h : Fin (n+1) → ℝ) : MvPolynomial (Fin n) ℝ :=
  C (-1/h 0) * ∑ i : Fin n, C (h i.succ)*X i

/-- Literal diagonal form restricted by coordinate elimination. -/
noncomputable def restrictedPolynomial (h d : Fin (n+1) → ℝ) : MvPolynomial (Fin n) ℝ :=
  C (d 0)*(eliminatedPolynomial h)^2 + ∑ i : Fin n, C (d i.succ)*(X i)^2

theorem eliminatedPolynomial_eval (h : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    eval x (eliminatedPolynomial h) = -(∑ i : Fin n, h i.succ*x i)/h 0 := by
  simp [eliminatedPolynomial,map_sum]
  ring

theorem restrictedPolynomial_eval (h d : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    eval x (restrictedPolynomial h d) = diagonal d (chart h x) := by
  simp [restrictedPolynomial,eliminatedPolynomial_eval,diagonal,Fin.sum_univ_succ,chart]

theorem restrictedPolynomial_homogeneous (h d : Fin (n+1) → ℝ) :
    (restrictedPolynomial h d).IsHomogeneous 2 := by
  have hlin : (eliminatedPolynomial h).IsHomogeneous 1 := by
    apply IsHomogeneous.C_mul
    exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X _ _)
  change (C (d 0)*(eliminatedPolynomial h)^2 +
    ∑ i : Fin n, C (d i.succ)*(X i)^2).IsHomogeneous 2
  apply IsHomogeneous.add
  · simpa only [one_mul] using (hlin.pow 2).C_mul (d 0)
  · exact IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_C_mul_X_pow _ _ _)

/-- The actual restricted polynomial admits no affine-linear functional factorization. -/
theorem restrictedPolynomial_no_affine_product
    (h d : Fin (n+1) → ℝ) (hh : ∀ i, h i ≠ 0) (hd : ∀ i, 0 ≤ d i)
    {i j k : Fin (n+1)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdi : 0 < d i) (hdj : 0 < d j)
    (L M : (Fin n → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) :
    ¬ (∀ x, eval x (restrictedPolynomial h d) = (L x+a)*(M x+b)) := by
  intro hfactor
  apply diagonal_not_affine_product_on_hyperplane h d hh hd hij hik hjk hdi hdj
    (L.comp tailLinear) (M.comp tailLinear) a b
  intro u hu
  have he := hfactor (tailLinear u)
  rw [restrictedPolynomial_eval,chart_tail h u (hh 0) hu] at he
  exact he

/-- Real irreducibility of a PSD diagonal restricted to the generic hyperplane,
with two positive diagonal coefficients and a third available coordinate.
No irreducibility or radical-independence hypothesis is assumed. -/
theorem restrictedPolynomial_irreducible
    (h d : Fin (n+1) → ℝ) (hh : ∀ i, h i ≠ 0) (hd : ∀ i, 0 ≤ d i)
    {i j k : Fin (n+1)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdi : 0 < d i) (hdj : 0 < d j) :
    Irreducible (restrictedPolynomial h d) := by
  have hno := restrictedPolynomial_no_affine_product h d hh hd hij hik hjk hdi hdj
  have hp0 : restrictedPolynomial h d ≠ 0 := by
    intro hp0
    apply hno 0 0 0 0
    intro x
    simp [hp0]
  apply irreducible_of_degree_two_no_affine_product
    (restrictedPolynomial h d) ((restrictedPolynomial_homogeneous h d).totalDegree hp0)
  exact hno

/-- A nonnegative column with at least two supported input coordinates is enough;
the third coordinate is constructed from the dimension bound. -/
theorem restrictedPolynomial_irreducible_of_two_positive
    (h d : Fin (n+1) → ℝ) (hn : 2 ≤ n) (hh : ∀ i, h i ≠ 0)
    (hd : ∀ i, 0 ≤ d i) (hpos : ∃ i j, i ≠ j ∧ 0 < d i ∧ 0 < d j) :
    Irreducible (restrictedPolynomial h d) := by
  obtain ⟨i,j,hij,hi,hj⟩ := hpos
  obtain ⟨k,hik,hjk⟩ := exists_third_coordinate (I:=Fin (n+1)) (by simpa using (Nat.succ_le_succ hn)) i j
  exact restrictedPolynomial_irreducible h d hh hd hij hik hjk hi hj

/-- Return of polynomial equality in the actual coordinates to every diagonal coefficient. -/
theorem restrictedPolynomial_injective
    (h : Fin (n+1) → ℝ) (hn : 2 ≤ n) (hh : ∀ i, h i ≠ 0) :
    Function.Injective (restrictedPolynomial h) := by
  intro d e heq
  apply diagonal_restriction_injective h (by simpa using (Nat.succ_le_succ hn)) hh
  funext u
  have hval := congrArg (eval (tailLinear u.val)) heq
  simpa only [restrictedPolynomial_eval,chart_tail h u.val (hh 0) u.property] using hval

/-- Unit association of the restricted real polynomials recovers nonzero
real proportionality of the complete original diagonal coefficient vectors. -/
theorem proportional_of_associated_restrictions
    (h d e : Fin (n+1) → ℝ) (hn : 2 ≤ n) (hh : ∀ i, h i ≠ 0)
    (ha : Associated (restrictedPolynomial h d) (restrictedPolynomial h e)) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, e i = c*d i := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨c,hcu,huc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  refine ⟨c,isUnit_iff_ne_zero.mp hcu,?_⟩
  apply diagonal_proportional_of_restriction h e d c (by simpa using (Nat.succ_le_succ hn)) hh
  intro v hv
  have he := congrArg (eval (tailLinear v)) hu
  rw [map_mul,huc,eval_C,restrictedPolynomial_eval,restrictedPolynomial_eval,
    chart_tail h v (hh 0) hv] at he
  simpa only [mul_comm] using he.symm

/-- Nonproportional original columns remain nonassociate after restriction. -/
theorem not_associated_restrictions_of_not_proportional
    (h d e : Fin (n+1) → ℝ) (hn : 2 ≤ n) (hh : ∀ i, h i ≠ 0)
    (hnoprop : ∀ c : ℝ, c ≠ 0 → ∃ i, e i ≠ c*d i) :
    ¬ Associated (restrictedPolynomial h d) (restrictedPolynomial h e) := by
  intro ha
  obtain ⟨c,hc,heq⟩ := proportional_of_associated_restrictions h d e hn hh ha
  obtain ⟨i,hi⟩ := hnoprop c hc
  exact hi (heq i)

/-- In particular, the original 32-coordinate target restricts to 31 polynomial variables. -/
theorem fin32_restrictedPolynomial_irreducible
    (h d : Fin 32 → ℝ) (hh : ∀ i, h i ≠ 0) (hd : ∀ i, 0 ≤ d i)
    {i j k : Fin 32} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdi : 0 < d i) (hdj : 0 < d j) :
    Irreducible (restrictedPolynomial (n:=31) h d) :=
  restrictedPolynomial_irreducible h d hh hd hij hik hjk hdi hdj

end QuantumHyperplane

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_04
/- P2137 END 4 HyperplaneChart -/

/- P2137 BEGIN 5 MatrixColumns source-sha256=10940a146eb1e71ef0bb1bb7a49839ea51a0e294572f1f6d84be7ccd260a5d03 -/
section P2137_Segment_05

namespace QuantumHyperplane

variable {n : ℕ}

noncomputable def columnPolynomial (h : Fin (n+1) → ℝ)
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (j : Fin (n+1)) :
    MvPolynomial (Fin n) ℝ := restrictedPolynomial h (K.col j)

/-- The restricted polynomials for distinct columns of an invertible matrix
are nonassociate. This bridges actual matrix nonsingularity to the radical law. -/
theorem columnPolynomial_not_associated
    (h : Fin (n+1) → ℝ) (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hn : 2 ≤ n) (hh : ∀ i, h i ≠ 0) (hdet : K.det ≠ 0)
    {j k : Fin (n+1)} (hjk : j ≠ k) :
    ¬ Associated (columnPolynomial h K j) (columnPolynomial h K k) := by
  intro ha
  obtain ⟨c,hc,heq⟩ := proportional_of_associated_restrictions h (K.col j) (K.col k) hn hh ha
  have hcols : (1:ℝ) • K.col k = c • K.col j := by
    funext i
    simpa using heq i
  have hkj := (Matrix.linearIndependent_cols_of_det_ne_zero hdet).eq_of_smul_apply_eq_smul_apply
    1 c k j one_ne_zero hcols
  exact hjk hkj.symm

/-- A nonsingleton nonnegative column gives an actual irreducible real polynomial. -/
theorem columnPolynomial_irreducible
    (h : Fin (n+1) → ℝ) (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hn : 2 ≤ n) (hh : ∀ i, h i ≠ 0) (hK : ∀ i j, 0 ≤ K i j)
    (j : Fin (n+1)) (hpos : ∃ i k, i ≠ k ∧ 0 < K i j ∧ 0 < K k j) :
    Irreducible (columnPolynomial h K j) :=
  restrictedPolynomial_irreducible_of_two_positive h (K.col j) hn hh (fun i => hK i j) hpos

/-- Invertibility and nonnegativity ensure strict positive radical arguments
on the strictly positive amplitude cone. -/
theorem column_diagonal_pos_on_positive_cone
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hdet : K.det ≠ 0)
    (hK : ∀ i j, 0 ≤ K i j) (u : Fin (n+1) → ℝ) (hu : ∀ i, 0 < u i)
    (j : Fin (n+1)) : 0 < diagonal (K.col j) u := by
  have hcol : K.col j ≠ 0 := (Matrix.linearIndependent_cols_of_det_ne_zero hdet).ne_zero j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hcol
  apply diagonal_pos_on_positive_cone (K.col j) u (fun i => hK i j) hu
  exact ⟨i,lt_of_le_of_ne (hK i j) (Ne.symm hi)⟩

end QuantumHyperplane

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_05
/- P2137 END 5 MatrixColumns -/

/- P2137 BEGIN 6 PositiveFibers source-sha256=a543e13d95bce5a6df1c34fc5580a75b4b46da8c2ed0874a74b1a7cb90a1f243 -/
section P2137_Segment_06

/-! Source preparation for the positive generic fibre in P184.
No radical law, quantum nofactorization, or openness witness is assumed. -/
namespace QuantumPositiveFibers

open scoped BigOperators
open QuantumHyperplane

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def positiveMass (h : I → ℝ) : ℝ :=
  ∑ i, if 0 < h i then h i else 0
noncomputable def negativeMass (h : I → ℝ) : ℝ :=
  ∑ i, if h i < 0 then -h i else 0
noncomputable def positiveWitness (h : I → ℝ) (i : I) : ℝ :=
  if 0 < h i then negativeMass h else positiveMass h

theorem positiveMass_pos (h : I → ℝ) (hp : ∃ i, 0 < h i) : 0 < positiveMass h := by
  obtain ⟨i,hi⟩ := hp
  apply Finset.sum_pos'
  · intro j _
    split_ifs with hj
    · exact hj.le
    · exact le_rfl
  · exact ⟨i,Finset.mem_univ i,by simp [hi]⟩

theorem negativeMass_pos (h : I → ℝ) (hn : ∃ i, h i < 0) : 0 < negativeMass h := by
  obtain ⟨i,hi⟩ := hn
  apply Finset.sum_pos'
  · intro j _
    split_ifs with hj
    · exact neg_nonneg.mpr hj.le
    · exact le_rfl
  · exact ⟨i,Finset.mem_univ i,by simp [hi]⟩

theorem positiveWitness_positive (h : I → ℝ)
    (hp : ∃ i, 0 < h i) (hn : ∃ i, h i < 0) :
    ∀ i, 0 < positiveWitness h i := by
  intro i
  unfold positiveWitness
  split_ifs
  · exact negativeMass_pos h hn
  · exact positiveMass_pos h hp

theorem positiveWitness_on_hyperplane (h : I → ℝ) :
    weighted h (positiveWitness h) = 0 := by
  have hexp (i : I) : h i*positiveWitness h i =
      negativeMass h*(if 0 < h i then h i else 0) -
      positiveMass h*(if h i < 0 then -h i else 0) := by
    by_cases hp : 0 < h i
    · have hn : ¬h i < 0 := not_lt.mpr hp.le
      simp [positiveWitness,hp,hn,mul_comm]
    · by_cases hn : h i < 0
      · simp [positiveWitness,hp,hn]; ring
      · have hz : h i = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
        simp [hz]
  simp only [weighted,hexp,Finset.sum_sub_distrib,←Finset.mul_sum]
  change negativeMass h*positiveMass h-positiveMass h*negativeMass h=0
  ring

/-- Both signs give an explicitly constructed strictly positive point of H. -/
theorem positive_hyperplane_nonempty (h : I → ℝ)
    (hp : ∃ i, 0 < h i) (hn : ∃ i, h i < 0) :
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ weighted h u = 0 :=
  ⟨positiveWitness h,positiveWitness_positive h hp hn,positiveWitness_on_hyperplane h⟩

variable {n : ℕ}

/-- The ordinary real open domain on which P184 applies its radical law. -/
def positiveChartSet (h : Fin (n+1) → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, 0 < chart h x i}

theorem continuous_chart (h : Fin (n+1) → ℝ) : Continuous (chart h) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Continuous (fun x : Fin n → ℝ => -(∑ j : Fin n, h j.succ*x j)/h 0)
    fun_prop
  · change Continuous (fun x : Fin n → ℝ => x j)
    exact continuous_apply j

theorem positiveChartSet_isOpen (h : Fin (n+1) → ℝ) : IsOpen (positiveChartSet h) := by
  have hset : positiveChartSet h = ⋂ i, {x | 0 < chart h x i} := by
    ext x
    simp [positiveChartSet]
  rw [hset]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp (continuous_chart h)))

theorem positiveChartSet_nonempty (h : Fin (n+1) → ℝ) (hh : h 0 ≠ 0)
    (hp : ∃ i, 0 < h i) (hn : ∃ i, h i < 0) :
    (positiveChartSet h).Nonempty := by
  obtain ⟨u,hu,hH⟩ := positive_hyperplane_nonempty h hp hn
  refine ⟨tailLinear u,?_⟩
  change ∀ i, 0 < chart h (tailLinear u) i
  rw [chart_tail h u hh hH]
  exact hu

/-- Nonempty and open in the literal coordinates used by the checked PSD polynomials. -/
theorem positiveChartSet_nonempty_open (h : Fin (n+1) → ℝ) (hh : h 0 ≠ 0)
    (hp : ∃ i, 0 < h i) (hn : ∃ i, h i < 0) :
    (positiveChartSet h).Nonempty ∧ IsOpen (positiveChartSet h) :=
  ⟨positiveChartSet_nonempty h hh hp hn,positiveChartSet_isOpen h⟩

end QuantumPositiveFibers

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_06
/- P2137 END 6 PositiveFibers -/

/- P2137 BEGIN 7 IntegerFibers source-sha256=b370b1c04476b3a1ffe3e203d52466eebe6bb8effeeef2ff6af154532a9982cc -/
section P2137_Segment_07

namespace QuantumPositiveFibers

open scoped BigOperators
open QuantumHyperplane

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Centering and a nonzero entry construct both signs; this is not a supplied
recognition of the desired generic fibre. -/
theorem centered_integer_signs (z : I → ℤ) (hc : (∑ i, z i)=0)
    (hz : ∃ i, z i ≠ 0) : (∃ i, 0 < z i) ∧ (∃ i, z i < 0) := by
  obtain ⟨i,hi⟩ := hz
  constructor
  · by_contra hn
    push_neg at hn
    have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hn j)).mp hc
    exact hi (hall i (Finset.mem_univ i))
  · by_contra hn
    push_neg at hn
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hc
    exact hi (hall i (Finset.mem_univ i))

theorem integerFrame_nonzero (F : BornCalculus.IntegerFrame32) : ∃ i, F.z i ≠ 0 := by
  by_contra hn
  push_neg at hn
  have hs : (0:ℤ)=F.S := by simpa [hn] using F.squared
  have hp := F.norm_positive
  omega

theorem integerFrame_signs (F : BornCalculus.IntegerFrame32) :
    (∃ i, 0 < F.z i) ∧ (∃ i, F.z i < 0) :=
  centered_integer_signs F.z F.centered (integerFrame_nonzero F)

noncomputable def integerThreshold (F : BornCalculus.IntegerFrame32) : ℝ :=
  1/(2*(F.D:ℝ))
noncomputable def integerHyperplane (F : BornCalculus.IntegerFrame32) (i : Fin 32) : ℝ :=
  (BornCalculus.integerCentered F).w i-integerThreshold F

theorem integerThreshold_pos (F : BornCalculus.IntegerFrame32) : 0 < integerThreshold F := by
  have hd : (0:ℝ) < (F.D:ℝ) := by exact_mod_cast F.denominator_positive
  exact div_pos one_pos (mul_pos (by norm_num) hd)

/-- The half-integer choice avoids every integer source weight. -/
theorem integerHyperplane_formula (F : BornCalculus.IntegerFrame32) (i : Fin 32) :
    integerHyperplane F i = (2*(F.z i:ℝ)-1)/(2*(F.D:ℝ)) := by
  have hd : (F.D:ℝ) ≠ 0 := by exact_mod_cast F.denominator_positive.ne'
  dsimp [integerHyperplane,integerThreshold,BornCalculus.integerCentered]
  field_simp [hd]

theorem integerHyperplane_ne_zero (F : BornCalculus.IntegerFrame32) (i : Fin 32) :
    integerHyperplane F i ≠ 0 := by
  rw [integerHyperplane_formula]
  apply div_ne_zero
  · have ho : 2*F.z i-1 ≠ 0 := by omega
    exact_mod_cast ho
  · have hd : (F.D:ℝ) ≠ 0 := by exact_mod_cast F.denominator_positive.ne'
    exact mul_ne_zero (by norm_num) hd

theorem integerThreshold_ne_weight (F : BornCalculus.IntegerFrame32) (i : Fin 32) :
    (BornCalculus.integerCentered F).w i ≠ integerThreshold F := by
  intro he
  apply integerHyperplane_ne_zero F i
  exact sub_eq_zero.mpr he

theorem integerHyperplane_signs (F : BornCalculus.IntegerFrame32) :
    (∃ i, 0 < integerHyperplane F i) ∧ (∃ i, integerHyperplane F i < 0) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := integerFrame_signs F
  have hd : (0:ℝ) < (F.D:ℝ) := by exact_mod_cast F.denominator_positive
  have hden : (0:ℝ) < 2*(F.D:ℝ) := mul_pos (by norm_num) hd
  constructor
  · refine ⟨i,?_⟩
    rw [integerHyperplane_formula]
    have hi' : (1:ℝ) ≤ (F.z i:ℝ) := by
      exact_mod_cast (show (1:ℤ) ≤ F.z i by omega)
    exact div_pos (by linarith) hden
  · refine ⟨j,?_⟩
    rw [integerHyperplane_formula]
    have hj' : (F.z j:ℝ) < 0 := by exact_mod_cast hj
    exact div_neg_of_neg_of_pos (by linarith) hden

/-- This chosen t lies strictly between attained source weights and avoids every weight. -/
theorem integerThreshold_generic (F : BornCalculus.IntegerFrame32) :
    (∀ i, (BornCalculus.integerCentered F).w i ≠ integerThreshold F) ∧
    (∃ i, integerThreshold F < (BornCalculus.integerCentered F).w i) ∧
    (∃ i, (BornCalculus.integerCentered F).w i < integerThreshold F) := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := integerHyperplane_signs F
  refine ⟨integerThreshold_ne_weight F,⟨i,?_⟩,⟨j,?_⟩⟩
  · exact sub_pos.mp hi
  · exact sub_neg.mp hj

theorem integer_weights_nonconstant (F : BornCalculus.IntegerFrame32) :
    ∃ i j, (BornCalculus.integerCentered F).w i ≠ (BornCalculus.integerCentered F).w j := by
  obtain ⟨_,⟨i,hi⟩,⟨j,hj⟩⟩ := integerThreshold_generic F
  exact ⟨i,j,by linarith⟩

/-- No per-case positive-point or openness assertion is assumed. The actual
integer-frame fields construct both and guarantee all generic coefficients. -/
theorem integer_positive_chart_nonempty_open (F : BornCalculus.IntegerFrame32) :
    (∀ i, integerHyperplane F i ≠ 0) ∧
    (positiveChartSet (n:=31) (integerHyperplane F)).Nonempty ∧
    IsOpen (positiveChartSet (n:=31) (integerHyperplane F)) := by
  obtain ⟨hp,hn⟩ := integerHyperplane_signs F
  exact ⟨integerHyperplane_ne_zero F,
    positiveChartSet_nonempty_open (integerHyperplane F) (integerHyperplane_ne_zero F 0) hp hn⟩

end QuantumPositiveFibers

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_07
/- P2137 END 7 IntegerFibers -/

/- P2137 BEGIN 8 PrimeProducts source-sha256=baad84f6d2bf1db75fd3a2d6ecbf5cf836739689945a57c0889eb9ef86f8154e -/
section P2137_Segment_08

/-!
First algebraic step toward the P184 radical law.

Source under construction; no compiler acceptance is claimed. The proof uses
integral closure to descend a fraction-field square root and squarefreeness to
rule it out in the base ring. No radical-independence premise is assumed.
-/

namespace RadicalIndependence

open scoped BigOperators

section IntegrallyClosed

variable {R F : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]

/-- A square root of a base-ring element in its fraction field is integral,
so integral closure returns it to the base ring. -/
theorem isSquare_algebraMap_iff (a : R) :
    IsSquare (algebraMap R F a) ↔ IsSquare a := by
  constructor
  · rintro ⟨x, hx⟩
    have hx2 : IsIntegral R (x ^ 2) := by
      rw [pow_two, ← hx]
      exact isIntegral_algebraMap
    obtain ⟨y, hy⟩ :=
      IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
        (R := R) (K := F) (x := x) (n := 2) (by decide) hx2
    refine ⟨y, ?_⟩
    apply IsFractionRing.injective R F
    simpa only [map_mul, hy] using hx
  · rintro ⟨x, hx⟩
    refine ⟨algebraMap R F x, ?_⟩
    simpa only [map_mul] using congrArg (algebraMap R F) hx

end IntegrallyClosed

section UniqueFactorization

variable {R F ι : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F]

/-- Distinct prime classes occur once, so a nonempty product of pairwise
nonassociate irreducibles cannot be a square, even in the fraction field. -/
theorem nonempty_irreducible_prod_not_isSquare_fraction
    (q : ι → R) (s : Finset ι) (hs : s.Nonempty)
    (hirr : ∀ i ∈ s, Irreducible (q i))
    (hassoc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (q i) (q j)) :
    ¬ IsSquare (algebraMap R F (∏ i ∈ s, q i)) := by
  have hfree : Squarefree (∏ i ∈ s, q i) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj hij
      apply (hirr i hi).isRelPrime_iff_not_dvd.mpr
      intro hdvd
      exact hassoc i hi j hj hij
        ((hirr i hi).associated_of_dvd (hirr j hj) hdvd)
    · intro i hi
      exact (hirr i hi).squarefree
  intro hsq
  obtain ⟨x, hx⟩ := (isSquare_algebraMap_iff (F := F) _).mp hsq
  have hxu : IsUnit x := hfree x (by rw [hx])
  have hpu : IsUnit (∏ i ∈ s, q i) := by
    rw [hx]
    exact hxu.mul hxu
  obtain ⟨i, hi⟩ := hs
  exact (hirr i hi).not_isUnit
    (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem q hi) hpu)

end UniqueFactorization

/-- The exact real multivariate-polynomial square-class statement needed by
the radical tower. Every nonempty selected subset is covered by this theorem. -/
theorem real_mvPolynomial_subset_product_nonsquare
    {σ ι : Type*} (q : ι → MvPolynomial σ ℝ) (s : Finset ι)
    (hs : s.Nonempty) (hirr : ∀ i ∈ s, Irreducible (q i))
    (hassoc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (q i) (q j)) :
    ¬ IsSquare
      (algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ))
        (∏ i ∈ s, q i)) :=
  nonempty_irreducible_prod_not_isSquare_fraction q s hs hirr hassoc

end RadicalIndependence

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_08
/- P2137 END 8 PrimeProducts -/

/- P2137 BEGIN 9 QuadraticDescent source-sha256=2d75ff98d21043e3b5939bb25d1d9fb0c469d9af1eaa1fe048b005ce4af99a1c -/
section P2137_Segment_09

/-!
Exact square descent in the actual two-coordinate quadratic algebra.
Source is prepared offline; no compiler acceptance is claimed.
-/

namespace RadicalIndependence

section Quadratic

variable {F : Type*} [Field F] [CharZero F]

/-- Comparing the actual real and imaginary coordinates of a square leaves
only a base square or the defining radicand times a base square. -/
theorem isSquare_quadratic_algebraMap_iff (a b : F) :
    IsSquare (algebraMap F (QuadraticAlgebra F a 0) b) ↔
      IsSquare b ∨ ∃ y : F, b = a * (y * y) := by
  constructor
  · rintro ⟨z, hz⟩
    have hre : b = z.re * z.re + a * z.im * z.im := by
      simpa using congrArg QuadraticAlgebra.re hz
    have him : (0 : F) = z.re * z.im + z.im * z.re := by
      simpa using congrArg QuadraticAlgebra.im hz
    have htwo : (2 : F) * (z.re * z.im) = 0 := by
      calc
        (2 : F) * (z.re * z.im) = z.re * z.im + z.im * z.re := by ring
        _ = 0 := him.symm
    have hmul : z.re * z.im = 0 :=
      (mul_eq_zero.mp htwo).resolve_left two_ne_zero
    rcases mul_eq_zero.mp hmul with hr | hi
    · right
      refine ⟨z.im, ?_⟩
      simpa only [hr, zero_mul, zero_add, mul_assoc] using hre
    · left
      refine ⟨z.re, ?_⟩
      simpa only [hi, mul_zero, add_zero] using hre
  · rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · refine ⟨algebraMap F (QuadraticAlgebra F a 0) x, ?_⟩
      simpa only [map_mul] using congrArg (algebraMap F (QuadraticAlgebra F a 0)) hx
    · refine ⟨⟨0, y⟩, ?_⟩
      ext <;> simp [hy, mul_assoc]

/-- The form used by the multiquadratic induction: a base element becomes a
square exactly when it, or its quotient by the next radicand, was a square. -/
theorem isSquare_quadratic_algebraMap_iff_div (a b : F) (ha : a ≠ 0) :
    IsSquare (algebraMap F (QuadraticAlgebra F a 0) b) ↔
      IsSquare b ∨ IsSquare (b / a) := by
  rw [isSquare_quadratic_algebraMap_iff]
  constructor
  · rintro (hb | ⟨y, hy⟩)
    · exact Or.inl hb
    · right
      refine ⟨y, ?_⟩
      rw [hy]
      exact mul_div_cancel_left₀ _ ha
  · rintro (hb | ⟨y, hy⟩)
    · exact Or.inl hb
    · right
      refine ⟨y, ?_⟩
      calc
        b = (b / a) * a := (div_mul_cancel₀ b ha).symm
        _ = a * (y * y) := by rw [hy, mul_comm]

end Quadratic

section FieldConstruction

variable {F : Type*} [Field F]

/-- Nonsquareness supplies the actual source field-instance hypothesis. -/
theorem no_root_of_not_isSquare (a : F) (ha : ¬ IsSquare a) :
    ∀ r : F, r ^ 2 ≠ a + 0 * r := by
  intro r hr
  apply ha
  refine ⟨r, ?_⟩
  simpa only [zero_mul, add_zero, pow_two] using hr.symm

/-- This invokes Mathlib's proved field construction, rather than assuming
that the quadratic algebra is a field. -/
noncomputable def quadraticFieldOfNotIsSquare (a : F) (ha : ¬ IsSquare a) :
    Field (QuadraticAlgebra F a 0) := by
  letI : Fact (∀ r : F, r ^ 2 ≠ a + 0 * r) :=
    ⟨no_root_of_not_isSquare a ha⟩
  infer_instance

end FieldConstruction

end RadicalIndependence

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_09
/- P2137 END 9 QuadraticDescent -/

/- P2137 BEGIN 10 Tower source-sha256=6a75f73f0e7984370f67f4b0f6955456550d14d46123da6066fe2245c1ec819a -/
section P2137_Segment_10

/-!
Offline tower construction. Each output square-characterization field is
proved by the base/step constructors. It is not an input radical-law record.
No compiler acceptance is claimed for this file yet.
-/

namespace RadicalIndependence

open scoped BigOperators

universe u

section SquareMultiplication

variable {F : Type u} [Field F] [CharZero F]

theorem isSquare_div_iff_mul (a b : F) (ha : a ≠ 0) :
    IsSquare (b / a) ↔ IsSquare (a * b) := by
  constructor
  · intro h
    have heq : (b / a) * (a * a) = a * b := by
      calc
        (b / a) * (a * a) = ((b / a) * a) * a := (mul_assoc _ _ _).symm
        _ = b * a := by rw [div_mul_cancel₀ b ha]
        _ = a * b := mul_comm _ _
    simpa only [heq] using h.mul (IsSquare.mul_self a)
  · intro h
    have heq : (a * b) / (a * a) = b / a := by
      field_simp [ha] <;> ring
    simpa only [heq] using h.div (IsSquare.mul_self a)

theorem isSquare_quadratic_algebraMap_iff_mul (a b : F) (ha : a ≠ 0) :
    IsSquare (algebraMap F (QuadraticAlgebra F a 0) b) ↔
      IsSquare b ∨ IsSquare (a * b) := by
  rw [isSquare_quadratic_algebraMap_iff_div a b ha, isSquare_div_iff_mul a b ha]

/-- Independence is a primitive base-field subset-product condition. The
actual real polynomial instance is proved from PrimeProducts below. -/
def IndependentSquareClasses (q : ℕ → F) (n : ℕ) : Prop :=
  ∀ t : Finset ℕ, t ⊆ Finset.range n → t.Nonempty →
    ¬ IsSquare (∏ i ∈ t, q i)

theorem IndependentSquareClasses.restrict {q : ℕ → F} {n : ℕ}
    (h : IndependentSquareClasses q (n + 1)) : IndependentSquareClasses q n := by
  intro t ht hne
  exact h t (ht.trans (Finset.range_mono (Nat.le_succ n))) hne

end SquareMultiplication

/-- Recursive indices for the complete subset-root basis. -/
noncomputable def RootIndex : ℕ → Type
  | 0 => PUnit
  | n + 1 => RootIndex n × Fin 2

instance rootIndexFintype (n : ℕ) : Fintype (RootIndex n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (RootIndex n × Fin 2))

theorem card_rootIndex (n : ℕ) : Fintype.card (RootIndex n) = 2 ^ n := by
  induction n with
  | zero => simp [RootIndex]
  | succ n ih => simp [RootIndex, Fintype.card_prod, ih, pow_succ]

noncomputable def unitIndex : (n : ℕ) → RootIndex n
  | 0 => PUnit.unit
  | n + 1 => (unitIndex n, 0)

noncomputable def rootIndex : (n : ℕ) → Fin n → RootIndex n
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    Fin.lastCases (unitIndex n, 1) (fun j => (rootIndex n j, 0)) i

theorem rootIndex_ne_unit (n : ℕ) (i : Fin n) : rootIndex n i ≠ unitIndex n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rootIndex, Fin.lastCases_last, unitIndex]
      intro h
      exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd h)
    · simp only [rootIndex, Fin.lastCases_castSucc, unitIndex]
      intro h
      exact ih j (congrArg Prod.fst h)

theorem rootIndex_injective (n : ℕ) : Function.Injective (rootIndex n) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · intro _; rfl
      · intro h
        have hp : (unitIndex n, (1 : Fin 2)) = (rootIndex n b, 0) := by
          simpa only [rootIndex, Fin.lastCases_last, Fin.lastCases_castSucc] using h
        exact False.elim ((by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd hp))
    · intro j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · intro h
        have hp : (rootIndex n a, (0 : Fin 2)) = (unitIndex n, 1) := by
          simpa only [rootIndex, Fin.lastCases_last, Fin.lastCases_castSucc] using h
        exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hp))
      · intro h
        have hab : rootIndex n a = rootIndex n b := by
          exact (Prod.mk.inj (by simpa only [rootIndex, Fin.lastCases_castSucc] using h)).1
        exact congrArg Fin.castSucc (ih hab)

noncomputable def affineRootIndex (n : ℕ) : Option (Fin n) → RootIndex n
  | none => unitIndex n
  | some i => rootIndex n i

theorem affineRootIndex_injective (n : ℕ) : Function.Injective (affineRootIndex n) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      exact False.elim (rootIndex_ne_unit n j h.symm)
  | some i =>
    cases j with
    | none => exact False.elim (rootIndex_ne_unit n i h)
    | some j => exact congrArg some (rootIndex_injective n h)

section Construction

variable {F : Type u} [Field F] [CharZero F]

/-- An actual constructed field stage, with its full basis and a derived
square-class characterization. The construction is `base` followed by `step`.
The designated singleton basis vectors are the adjoined roots. -/
structure SquareStage (q : ℕ → F) (n : ℕ) where
  Carrier : Type u
  [field : Field Carrier]
  [algebra : Algebra F Carrier]
  [charZero : CharZero Carrier]
  basis : Module.Basis (RootIndex n) F Carrier
  basis_one : basis (unitIndex n) = 1
  root_square : ∀ i : Fin n,
    (basis (rootIndex n i)) ^ 2 = algebraMap F Carrier (q i.val)
  square_iff : ∀ b : F,
    IsSquare (algebraMap F Carrier b) ↔
      ∃ t : Finset ℕ, t ⊆ Finset.range n ∧ IsSquare (b * ∏ i ∈ t, q i)

attribute [instance] SquareStage.field SquareStage.algebra SquareStage.charZero

namespace SquareStage

noncomputable def base (q : ℕ → F) : SquareStage q 0 where
  Carrier := F
  field := inferInstance
  algebra := inferInstance
  charZero := inferInstance
  basis := Module.Basis.singleton PUnit F
  basis_one := Module.Basis.singleton_apply PUnit F PUnit.unit
  root_square := by intro i; exact Fin.elim0 i
  square_iff := by intro b; simp

variable {q : ℕ → F} {n : ℕ} (S : SquareStage q n)

/-- The constant and all individual adjoined roots are an actual independent
subfamily of the full subset-root basis. -/
theorem roots_with_one_linearIndependent :
    LinearIndependent F (fun i : Option (Fin n) => S.basis (affineRootIndex n i)) :=
  S.basis.linearIndependent.comp (affineRootIndex n) (affineRootIndex_injective n)

abbrev Next := QuadraticAlgebra S.Carrier (algebraMap F S.Carrier (q n)) 0

theorem next_radicand_nonsquare (h : IndependentSquareClasses q (n + 1)) :
    ¬ IsSquare (algebraMap F S.Carrier (q n)) := by
  intro hs
  obtain ⟨t, ht, hsq⟩ := (S.square_iff (q n)).mp hs
  have hnt : n ∉ t := fun hn => Finset.notMem_range_self (ht hn)
  have hsub : insert n t ⊆ Finset.range (n + 1) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with heq | hi
    · subst i; exact Finset.self_mem_range_succ n
    · exact Finset.range_mono (Nat.le_succ n) (ht hi)
  exact h (insert n t) hsub (Finset.insert_nonempty n t)
    (by simpa only [Finset.prod_insert hnt] using hsq)

theorem next_radicand_ne_zero (h : IndependentSquareClasses q (n + 1)) :
    algebraMap F S.Carrier (q n) ≠ 0 := by
  intro hz
  apply S.next_radicand_nonsquare h
  exact ⟨0, by simp [hz]⟩

/-- This is the induction step for all base elements, including zero. -/
theorem next_square_iff (h : IndependentSquareClasses q (n + 1)) (b : F) :
    IsSquare (algebraMap F S.Next b) ↔
      ∃ t : Finset ℕ, t ⊆ Finset.range (n + 1) ∧
        IsSquare (b * ∏ i ∈ t, q i) := by
  classical
  change IsSquare
    (algebraMap S.Carrier S.Next (algebraMap F S.Carrier b)) ↔ _
  rw [isSquare_quadratic_algebraMap_iff_mul _ _ (S.next_radicand_ne_zero h)]
  rw [S.square_iff b]
  rw [show algebraMap F S.Carrier (q n) * algebraMap F S.Carrier b =
      algebraMap F S.Carrier (q n * b) by rw [map_mul]]
  rw [S.square_iff (q n * b)]
  constructor
  · rintro (⟨t, ht, hsq⟩ | ⟨t, ht, hsq⟩)
    · exact ⟨t, ht.trans (Finset.range_mono (Nat.le_succ n)), hsq⟩
    · have hnt : n ∉ t := fun hn => Finset.notMem_range_self (ht hn)
      refine ⟨insert n t, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with heq | hi
        · subst i; exact Finset.self_mem_range_succ n
        · exact Finset.range_mono (Nat.le_succ n) (ht hi)
      · simpa only [Finset.prod_insert hnt, mul_assoc, mul_left_comm, mul_comm] using hsq
  · rintro ⟨t, ht, hsq⟩
    by_cases hnt : n ∈ t
    · right
      refine ⟨t.erase n, ?_, ?_⟩
      · intro i hi
        have hmem : i ∈ insert n (Finset.range n) := by
          simpa only [Finset.range_succ] using ht (Finset.mem_erase.mp hi).2
        exact (Finset.mem_insert.mp hmem).resolve_left (Finset.mem_erase.mp hi).1
      · have hp : (∏ i ∈ t, q i) = q n * ∏ i ∈ t.erase n, q i := by
          exact (Finset.mul_prod_erase t q hnt).symm
        simpa only [hp, mul_assoc, mul_left_comm, mul_comm] using hsq
    · left
      refine ⟨t, ?_, hsq⟩
      intro i hi
      have hmem : i ∈ insert n (Finset.range n) := by
        simpa only [Finset.range_succ] using ht hi
      exact (Finset.mem_insert.mp hmem).resolve_left (fun heq => hnt (heq ▸ hi))

theorem quadratic_basis_zero (a : S.Carrier) :
    QuadraticAlgebra.basis a 0 (0 : Fin 2) = 1 := by
  simp only [QuadraticAlgebra.basis, Module.Basis.coe_ofEquivFun]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem quadratic_basis_one (a : S.Carrier) :
    QuadraticAlgebra.basis a 0 (1 : Fin 2) = QuadraticAlgebra.omega := by
  simp only [QuadraticAlgebra.basis, Module.Basis.coe_ofEquivFun]
  ext <;> simp

noncomputable def nextBasis : Module.Basis (RootIndex (n + 1)) F S.Next :=
  S.basis.smulTower (QuadraticAlgebra.basis (algebraMap F S.Carrier (q n)) 0)

theorem nextBasis_zero (i : RootIndex n) :
    S.nextBasis (i, 0) = algebraMap S.Carrier S.Next (S.basis i) := by
  change (S.basis.smulTower (QuadraticAlgebra.basis _ _)) (i, 0) = _
  rw [Module.Basis.smulTower_apply, S.quadratic_basis_zero]
  simp only [Algebra.smul_def, mul_one]

theorem nextBasis_one (i : RootIndex n) :
    S.nextBasis (i, 1) =
      algebraMap S.Carrier S.Next (S.basis i) * QuadraticAlgebra.omega := by
  change (S.basis.smulTower (QuadraticAlgebra.basis _ _)) (i, 1) = _
  rw [Module.Basis.smulTower_apply, S.quadratic_basis_one]
  rw [Algebra.smul_def]

/-- All fields of this result, including the square-class iff and root basis,
are populated by proved base/step facts. -/
noncomputable def step (h : IndependentSquareClasses q (n + 1)) : SquareStage q (n + 1) := by
  letI : Field S.Next := quadraticFieldOfNotIsSquare
    (algebraMap F S.Carrier (q n)) (S.next_radicand_nonsquare h)
  refine
    { Carrier := S.Next
      field := inferInstance
      algebra := inferInstance
      charZero := inferInstance
      basis := S.nextBasis
      basis_one := ?_
      root_square := ?_
      square_iff := S.next_square_iff h }
  · change S.nextBasis (unitIndex n, 0) = 1
    rw [S.nextBasis_zero, S.basis_one, map_one]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rootIndex, Fin.lastCases_last]
      rw [S.nextBasis_one, S.basis_one, map_one, one_mul]
      change (QuadraticAlgebra.omega : S.Next) ^ 2 =
        algebraMap S.Carrier S.Next (algebraMap F S.Carrier (q n))
      rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
      rfl
    · simp only [rootIndex, Fin.lastCases_castSucc]
      rw [S.nextBasis_zero, ← map_pow, S.root_square j]
      rfl

end SquareStage

/-- The actual finite tower is produced by induction, not supplied as an
uninhabited recognition object. -/
noncomputable def buildStage (q : ℕ → F) :
    (n : ℕ) → IndependentSquareClasses q n → SquareStage q n
  | 0, _ => SquareStage.base q
  | n + 1, h => (buildStage q n h.restrict).step h

end Construction

section RealPolynomials

variable {σ : Type u}

/-- PrimeProducts discharges the actual base square-class hypotheses; no
independence certificate is taken as an unproved field in the final stage. -/
theorem real_polynomial_independent (q : ℕ → MvPolynomial σ ℝ) (n : ℕ)
    (hirr : ∀ i < n, Irreducible (q i))
    (hassoc : ∀ i < n, ∀ j < n, i ≠ j → ¬ Associated (q i) (q j)) :
    IndependentSquareClasses
      (fun i => algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) (q i)) n := by
  intro t ht hne hsq
  apply real_mvPolynomial_subset_product_nonsquare q t hne
    (fun i hi => hirr i (Finset.mem_range.mp (ht hi)))
    (fun i hi j hj hij => hassoc i (Finset.mem_range.mp (ht hi))
      j (Finset.mem_range.mp (ht hj)) hij)
  simpa only [map_prod] using hsq

/-- Actual finite polynomial radical tower with a complete 2^n root-product
basis and the proved square-class characterization of every base element. -/
noncomputable def realPolynomialStage (q : ℕ → MvPolynomial σ ℝ) (n : ℕ)
    (hirr : ∀ i < n, Irreducible (q i))
    (hassoc : ∀ i < n, ∀ j < n, i ≠ j → ¬ Associated (q i) (q j)) :
    SquareStage
      (fun i => algebraMap (MvPolynomial σ ℝ) (FractionRing (MvPolynomial σ ℝ)) (q i)) n := by
  letI : CharZero (MvPolynomial σ ℝ) :=
    charZero_of_injective_ringHom (MvPolynomial.C_injective σ ℝ)
  letI : CharZero (FractionRing (MvPolynomial σ ℝ)) :=
    IsFractionRing.charZero_of_isFractionRing (MvPolynomial σ ℝ)
  exact buildStage _ n (real_polynomial_independent q n hirr hassoc)

end RealPolynomials

end RadicalIndependence

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_10
/- P2137 END 10 Tower -/

/- P2137 BEGIN 11 EvenExpand source-sha256=3f16a3c87e94d05b0f64947a02b735fb7dcd13c087ed348457dcd5c558eb6f3e -/
section P2137_Segment_11

/-!
Construct the inverse to expansion by two on polynomials whose occurring
exponents are all even. This supplies polynomial-level specialization for
the signed-product route; sign-invariance implying even exponents is separate.
Offline source only until its compiler receipt exists.
-/

namespace RadicalIndependence

open scoped BigOperators

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

noncomputable def halfExponent (d : σ →₀ ℕ) : σ →₀ ℕ :=
  d.mapRange (fun n => n / 2) (by decide)

theorem two_smul_halfExponent (d : σ →₀ ℕ) (h : ∀ i, 2 ∣ d i) :
    (2 : ℕ) • halfExponent d = d := by
  ext i
  simp only [halfExponent, Finsupp.smul_apply, Finsupp.mapRange_apply, Nat.nsmul_eq_mul]
  exact Nat.mul_div_cancel' (h i)

noncomputable def halfPolynomial (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ d ∈ P.support, MvPolynomial.monomial (halfExponent d) (P.coeff d)

theorem expand_two_halfPolynomial (P : MvPolynomial σ R)
    (he : ∀ d ∈ P.support, ∀ i, 2 ∣ d i) :
    MvPolynomial.expand 2 (halfPolynomial P) = P := by
  classical
  calc
    MvPolynomial.expand 2 (halfPolynomial P) =
        ∑ d ∈ P.support,
          MvPolynomial.monomial ((2 : ℕ) • halfExponent d) (P.coeff d) := by
      simp only [halfPolynomial, map_sum, MvPolynomial.expand_monomial]
    _ = ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [two_smul_halfExponent d (he d hd)]
    _ = P := P.as_sum.symm

theorem exists_expand_two (P : MvPolynomial σ R)
    (he : ∀ d ∈ P.support, ∀ i, 2 ∣ d i) :
    ∃ Q : MvPolynomial σ R, MvPolynomial.expand 2 Q = P :=
  ⟨halfPolynomial P, expand_two_halfPolynomial P he⟩

/-- Specialization happens in the polynomial ring, with no evaluation of
arbitrary fraction-field denominators. -/
theorem eval₂_halfPolynomial (P : MvPolynomial σ R)
    (he : ∀ d ∈ P.support, ∀ i, 2 ∣ d i)
    (f : R →+* S) (g : σ → S) :
    MvPolynomial.eval₂ f (fun i => g i ^ 2) (halfPolynomial P) =
      MvPolynomial.eval₂ f g P := by
  have h := (MvPolynomial.eval₂_expand 2 f g (halfPolynomial P)).symm
  rw [expand_two_halfPolynomial P he] at h
  exact h

end RadicalIndependence

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_11
/- P2137 END 11 EvenExpand -/

/- P2137 BEGIN 12 SignPolynomial source-sha256=4c65ebf6641eec195567b5ddda6534b658a36a8f50d8d2ec17f57158eb481701 -/
section P2137_Segment_12

/-!
Symbolic variable sign changes and even exponents. No enumeration of sign
vectors is used. This source is prepared offline until a compiler receipt.
-/

namespace RadicalIndependence

open scoped BigOperators

variable {σ R : Type*}

section Scaling

variable [CommSemiring R]

noncomputable def monomialWeight (e : σ → R) (d : σ →₀ ℕ) : R :=
  d.prod fun i n => e i ^ n

noncomputable def scaleVariables (e : σ → R) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.bind₁ fun i => MvPolynomial.C (e i) * MvPolynomial.X i

theorem scaleVariables_monomial (e : σ → R) (d : σ →₀ ℕ) (r : R) :
    scaleVariables e (MvPolynomial.monomial d r) =
      MvPolynomial.monomial d (r * monomialWeight e d) := by
  simp only [scaleVariables, MvPolynomial.bind₁_monomial]
  rw [MvPolynomial.monomial_eq]
  simp only [monomialWeight, Finsupp.prod, map_mul, map_prod, map_pow,
    mul_pow, Finset.prod_mul_distrib]
  ring

theorem coeff_scaleVariables (e : σ → R) (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (scaleVariables e P).coeff d = P.coeff d * monomialWeight e d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [scaleVariables_monomial]
    by_cases h : m = d
    · subst m; simp
    · simp [MvPolynomial.coeff_monomial, h]
  | add P Q hP hQ =>
    simp only [map_add, MvPolynomial.coeff_add, hP, hQ, add_mul]

end Scaling

section SignChange

variable [CommRing R] [DecidableEq σ]

noncomputable def variableFlip (i : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  scaleVariables (fun j => if j = i then -1 else 1)

theorem monomialWeight_flip (i : σ) (d : σ →₀ ℕ) :
    monomialWeight (fun j => if j = i then (-1 : R) else 1) d = (-1 : R) ^ d i := by
  have hf : (fun (j : σ) (n : ℕ) => (if j = i then (-1 : R) else 1) ^ n) =
      (fun j n => if j = i then (-1 : R) ^ n else 1) := by
    funext j n
    by_cases hj : j = i <;> simp [hj]
  rw [monomialWeight, hf, Finsupp.prod_ite_eq']
  by_cases hi : i ∈ d.support
  · simp [hi]
  · simp [hi, Finsupp.notMem_support_iff.mp hi]

theorem coeff_variableFlip (i : σ) (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (variableFlip i P).coeff d = P.coeff d * (-1 : R) ^ d i := by
  rw [variableFlip, coeff_scaleVariables, monomialWeight_flip]

variable [IsDomain R]

/-- A sign-invariant polynomial has only even exponents, in any domain
where -1 differs from 1. Characteristic two is explicitly excluded. -/
theorem even_exponents_of_variableFlip_invariant (P : MvPolynomial σ R)
    (hneg : (-1 : R) ≠ 1) (hinv : ∀ i, variableFlip i P = P) :
    ∀ d ∈ P.support, ∀ i, 2 ∣ d i := by
  intro d hd i
  have hc := congrArg (MvPolynomial.coeff d) (hinv i)
  rw [coeff_variableFlip] at hc
  have hp : (-1 : R) ^ d i = 1 := by
    apply mul_left_cancel₀ (MvPolynomial.mem_support_iff.mp hd)
    simpa only [mul_one] using hc
  exact even_iff_two_dvd.mp ((neg_one_pow_eq_one_iff_even hneg).mp hp)

theorem exists_expand_two_of_variableFlip_invariant (P : MvPolynomial σ R)
    (hneg : (-1 : R) ≠ 1) (hinv : ∀ i, variableFlip i P = P) :
    ∃ Q : MvPolynomial σ R, MvPolynomial.expand 2 Q = P :=
  exists_expand_two P (even_exponents_of_variableFlip_invariant P hneg hinv)

end SignChange

end RadicalIndependence

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_12
/- P2137 END 12 SignPolynomial -/

/- P2137 BEGIN 13 SignedProduct source-sha256=334c97619cf860d099c049b55615275fcd373c0f62f1cc9408e0836fad5b7d1d -/
section P2137_Segment_13

/-!
The signed product stays symbolic in its finite index type. No sign vector
enumeration or normalization at dimension 32 occurs in these proofs.
Offline draft until its compiler receipt exists.
-/

namespace RadicalIndependence

open scoped BigOperators

variable {σ R S : Type*} [Fintype σ] [DecidableEq σ]

section PolynomialProduct

variable [CommRing R]

def boolSign (b : Bool) : R := if b then -1 else 1

theorem map_boolSign [CommRing S] (f : R →+* S) (b : Bool) :
    f (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign]

theorem boolSign_ne_zero [Nontrivial R] (b : Bool) : boolSign (R := R) b ≠ 0 := by
  cases b <;> simp [boolSign]

def signToggle (i : σ) (e : σ → Bool) : σ → Bool := Function.update e i (!(e i))

theorem signToggle_involutive (i : σ) : Function.Involutive (signToggle i) := by
  intro e
  funext j
  by_cases hj : j = i
  · subst j; simp [signToggle]
  · simp [signToggle, hj, Ne.symm hj]

def signToggleEquiv (i : σ) : (σ → Bool) ≃ (σ → Bool) where
  toFun := signToggle i
  invFun := signToggle i
  left_inv := signToggle_involutive i
  right_inv := signToggle_involutive i

noncomputable def signedLinear (L : R) (c : σ → R) (e : σ → Bool) : MvPolynomial σ R :=
  MvPolynomial.C L + ∑ i, MvPolynomial.C (c i * boolSign (e i)) * MvPolynomial.X i

noncomputable def signedProduct (L : R) (c : σ → R) : MvPolynomial σ R :=
  ∏ e : σ → Bool, signedLinear L c e

theorem variableFlip_C (i : σ) (r : R) :
    variableFlip i (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [variableFlip, scaleVariables, MvPolynomial.bind₁_C_right]

theorem variableFlip_X (i j : σ) :
    variableFlip i (MvPolynomial.X j : MvPolynomial σ R) =
      if j = i then -MvPolynomial.X j else MvPolynomial.X j := by
  rw [variableFlip, scaleVariables, MvPolynomial.bind₁_X_right]
  split_ifs <;> simp

theorem variableFlip_signedLinear (i : σ) (L : R) (c : σ → R) (e : σ → Bool) :
    variableFlip i (signedLinear L c e) = signedLinear L c (signToggle i e) := by
  simp only [signedLinear, map_add, map_sum, map_mul, variableFlip_C, variableFlip_X]
  apply congrArg (fun P => MvPolynomial.C L + P)
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    cases he : e i <;> simp [signToggle, boolSign, he] <;> ring
  · simp [signToggle, hj, Ne.symm hj]

theorem variableFlip_signedProduct (i : σ) (L : R) (c : σ → R) :
    variableFlip i (signedProduct L c) = signedProduct L c := by
  rw [signedProduct, map_prod]
  simp_rw [variableFlip_signedLinear]
  exact (signToggleEquiv i).prod_comp (signedLinear L c)

theorem eval₂_signedLinear [CommRing S] (f : R →+* S) (v : σ → S)
    (L : R) (c : σ → R) (e : σ → Bool) :
    MvPolynomial.eval₂ f v (signedLinear L c e) =
      f L + ∑ i, f (c i) * boolSign (e i) * v i := by
  change (MvPolynomial.eval₂Hom f v) (signedLinear L c e) = _
  simp only [signedLinear, map_add, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', map_boolSign]

variable [IsDomain R]

theorem signedProduct_even (L : R) (c : σ → R) (hneg : (-1 : R) ≠ 1) :
    ∀ d ∈ (signedProduct L c).support, ∀ i, 2 ∣ d i :=
  even_exponents_of_variableFlip_invariant _ hneg
    (fun i => variableFlip_signedProduct i L c)

noncomputable def signedNorm (q : σ → R) (L : R) (c : σ → R) : R :=
  MvPolynomial.eval q (halfPolynomial (signedProduct L c))

/-- Polynomial-level specialization of the symbolic signed product. -/
theorem signedNorm_eval [CommRing S] (f : R →+* S) (q : σ → R)
    (L : R) (c : σ → R) (hneg : (-1 : R) ≠ 1) (v : σ → S)
    (hsq : ∀ i, v i ^ 2 = f (q i)) :
    f (signedNorm q L c) =
      ∏ e : σ → Bool, (f L + ∑ i, f (c i) * boolSign (e i) * v i) := by
  rw [signedNorm, MvPolynomial.eval₂_comp]
  rw [show f ∘ q = (fun i => v i ^ 2) from funext (fun i => (hsq i).symm)]
  rw [eval₂_halfPolynomial _ (signedProduct_even L c hneg) f v]
  change (MvPolynomial.eval₂Hom f v) (signedProduct L c) = _
  rw [signedProduct, map_prod]
  apply Finset.prod_congr rfl
  intro e _
  exact eval₂_signedLinear f v L c e

theorem signedNorm_zero_of_relation [CommRing S] (f : R →+* S) (q : σ → R)
    (L : R) (c : σ → R) (hneg : (-1 : R) ≠ 1) (v : σ → S)
    (hsq : ∀ i, v i ^ 2 = f (q i))
    (hrel : f L + ∑ i, f (c i) * v i = 0) :
    f (signedNorm q L c) = 0 := by
  rw [signedNorm_eval f q L c hneg v hsq]
  apply Finset.prod_eq_zero (Finset.mem_univ (fun _ : σ => false))
  simpa [boolSign] using hrel

end PolynomialProduct

section IndependentEvaluation

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Independence of 1 and the roots makes every signed linear factor nonzero;
field automorphisms are not needed for this conclusion. -/
theorem signedLinear_eval_ne_zero (v : σ → E)
    (hLI : LinearIndependent F (fun o : Option σ => o.elim 1 v))
    (L : F) (c : σ → F) (e : σ → Bool)
    (hc : L ≠ 0 ∨ ∃ i, c i ≠ 0) :
    algebraMap F E L + ∑ i, algebraMap F E (c i) * boolSign (e i) * v i ≠ 0 := by
  intro hz
  let a : Option σ → F := fun o => o.elim L (fun i => c i * boolSign (e i))
  have hsum : ∑ o : Option σ, a o • o.elim (1 : E) v = 0 := by
    rw [Fintype.sum_option]
    simpa only [a, Option.elim, Algebra.smul_def, map_mul, map_boolSign,
      mul_one, mul_assoc] using hz
  have ha := (Fintype.linearIndependent_iff.mp hLI) a hsum
  rcases hc with hL | ⟨i, hi⟩
  · exact hL (ha none)
  · have hz' : c i * boolSign (R := F) (e i) = 0 := ha (some i)
    exact hi ((mul_eq_zero.mp hz').resolve_right (boolSign_ne_zero _))

variable [CommRing R] [IsDomain R]

/-- A nontrivial coefficient vector has a nonzero base polynomial norm whenever
its selected root family is independent in an actual extension field. -/
theorem signedNorm_ne_zero (f : R →+* F) (q : σ → R) (L : R) (c : σ → R)
    (hneg : (-1 : R) ≠ 1) (v : σ → E)
    (hsq : ∀ i, v i ^ 2 = algebraMap F E (f (q i)))
    (hLI : LinearIndependent F (fun o : Option σ => o.elim 1 v))
    (hc : f L ≠ 0 ∨ ∃ i, f (c i) ≠ 0) :
    signedNorm q L c ≠ 0 := by
  intro hz
  let g : R →+* E := (algebraMap F E).comp f
  have hprod := signedNorm_eval g q L c hneg v hsq
  have hn : (∏ e : σ → Bool,
      (g L + ∑ i, g (c i) * boolSign (e i) * v i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    exact signedLinear_eval_ne_zero v hLI (f L) (fun i => f (c i)) e hc
  apply hn
  rw [← hprod, hz, map_zero]

end IndependentEvaluation

end RadicalIndependence

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_13
/- P2137 END 13 SignedProduct -/

/- P2137 BEGIN 14 OpenIdentity source-sha256=cbdff3e6c9af0aee0a4417c63e3ac19608517c1ccdaafdc8ba26dc42d6c1b101 -/
section P2137_Segment_14

/-! Polynomial identity on an actual nonempty open real coordinate set.
Offline draft until its compiler receipt exists. -/

namespace RadicalIndependence

theorem real_polynomial_eq_zero_of_open {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (U : Set (σ → ℝ))
    (hU : IsOpen U) (hne : U.Nonempty)
    (hz : ∀ x ∈ U, MvPolynomial.eval x P = 0) : P = 0 := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, hsub⟩ := isOpen_pi_iff'.mp hU x hx
  have hint : ∀ i, ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ s i :=
    fun i => (hs i).1.exists_Ioo_subset ⟨x i, (hs i).2⟩
  choose a b hab hbox using hint
  apply MvPolynomial.funext_set (fun i => Set.Ioo (a i) (b i))
    (fun i => Set.Ioo_infinite (hab i))
  intro y hy
  have hyU : y ∈ U := hsub (fun i hi => hbox i (hy i hi))
  simpa only [map_zero] using hz y hyU

end RadicalIndependence

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_14
/- P2137 END 14 OpenIdentity -/

/- P2137 BEGIN 15 RadicalLaw source-sha256=84496ccdb7a3cfe4714be38fc5a10d1d6e833a1f495b730edc7a254ab297181d -/
section P2137_Segment_15

/-!
The full real radical law, composed from the constructed field tower, the
symbolic polynomial signed product and open-set polynomial identity.
No radical-independence premise or arbitrary fraction evaluation is assumed.
Source under construction until its successful compiler receipt exists.
-/

namespace RadicalIndependence

open scoped BigOperators

universe u

theorem real_radical_polynomial_independence
    {τ : Type u} [Fintype τ] (n : ℕ) (q : Fin n → MvPolynomial τ ℝ)
    (hirr : ∀ i, Irreducible (q i))
    (hassoc : ∀ i j, i ≠ j → ¬ Associated (q i) (q j))
    (L : MvPolynomial τ ℝ) (c : Fin n → MvPolynomial τ ℝ)
    (U : Set (τ → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hpos : ∀ x ∈ U, ∀ i, 0 < MvPolynomial.eval x (q i))
    (hrel : ∀ x ∈ U,
      MvPolynomial.eval x L +
        ∑ i, MvPolynomial.eval x (c i) * Real.sqrt (MvPolynomial.eval x (q i)) = 0) :
    L = 0 ∧ ∀ i, c i = 0 := by
  classical
  let A := MvPolynomial τ ℝ
  let F := FractionRing A
  letI : CharZero A := charZero_of_injective_ringHom (MvPolynomial.C_injective τ ℝ)
  letI : CharZero F := IsFractionRing.charZero_of_isFractionRing A
  let f : A →+* F := algebraMap A F
  let qe : ℕ → A := fun i => if h : i < n then q ⟨i, h⟩ else 0
  have hirr' : ∀ i < n, Irreducible (qe i) := by
    intro i hi
    simpa only [qe, dif_pos hi] using hirr ⟨i, hi⟩
  have hassoc' : ∀ i < n, ∀ j < n, i ≠ j → ¬ Associated (qe i) (qe j) := by
    intro i hi j hj hij
    have hfin : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ :=
      fun heq => hij (congrArg Fin.val heq)
    simpa only [qe, dif_pos hi, dif_pos hj] using hassoc ⟨i, hi⟩ ⟨j, hj⟩ hfin
  let T := realPolynomialStage qe n hirr' hassoc'
  let v : Fin n → T.Carrier := fun i => T.basis (rootIndex n i)
  have hsq : ∀ i : Fin n, v i ^ 2 = algebraMap F T.Carrier (f (q i)) := by
    intro i
    simpa only [v, qe, dif_pos i.isLt] using T.root_square i
  have hfam : (fun o : Option (Fin n) => T.basis (affineRootIndex n o)) =
      (fun o : Option (Fin n) => o.elim (1 : T.Carrier) v) := by
    funext o
    cases o with
    | none => exact T.basis_one
    | some i => rfl
  have hLI : LinearIndependent F (fun o : Option (Fin n) => o.elim (1 : T.Carrier) v) := by
    rw [← hfam]
    exact T.roots_with_one_linearIndependent
  have hneg : (-1 : A) ≠ 1 := by
    intro h
    have hx := congrArg (MvPolynomial.eval (fun _ : τ => (0 : ℝ))) h
    have hx' : (-1 : ℝ) = 1 := by simpa only [map_neg, map_one] using hx
    exact (by norm_num : (-1 : ℝ) ≠ 1) hx'
  have hf_inj : Function.Injective f := IsFractionRing.injective A F
  have hfnz : ∀ a : A, a ≠ 0 → f a ≠ 0 := by
    intro a ha hz
    apply ha
    apply hf_inj
    simpa only [map_zero] using hz
  have hNne : (f L ≠ 0 ∨ ∃ i, f (c i) ≠ 0) → signedNorm q L c ≠ 0 := by
    intro hc
    exact signedNorm_ne_zero f q L c hneg v hsq hLI hc
  have hN : signedNorm q L c = 0 := by
    apply real_polynomial_eq_zero_of_open _ U hU hne
    intro x hx
    exact signedNorm_zero_of_relation (MvPolynomial.eval x) q L c hneg
      (fun i => Real.sqrt (MvPolynomial.eval x (q i)))
      (fun i => Real.sq_sqrt (le_of_lt (hpos x hx i))) (hrel x hx)
  by_cases hL : L = 0
  · refine ⟨hL, ?_⟩
    intro i
    by_contra hi
    exact (hNne (Or.inr ⟨i, hfnz (c i) hi⟩)) hN
  · exact False.elim ((hNne (Or.inl (hfnz L hL))) hN)

/-- The constant-coefficient form used by the quantum hyperplane criterion. -/
theorem real_radical_constant_independence
    {τ : Type u} [Fintype τ] (n : ℕ) (q : Fin n → MvPolynomial τ ℝ)
    (hirr : ∀ i, Irreducible (q i))
    (hassoc : ∀ i j, i ≠ j → ¬ Associated (q i) (q j))
    (L : MvPolynomial τ ℝ) (c : Fin n → ℝ)
    (U : Set (τ → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hpos : ∀ x ∈ U, ∀ i, 0 < MvPolynomial.eval x (q i))
    (hrel : ∀ x ∈ U,
      MvPolynomial.eval x L + ∑ i, c i * Real.sqrt (MvPolynomial.eval x (q i)) = 0) :
    L = 0 ∧ ∀ i, c i = 0 := by
  obtain ⟨hL, hc⟩ := real_radical_polynomial_independence n q hirr hassoc L
    (fun i => MvPolynomial.C (c i)) U hU hne hpos
    (fun x hx => by simpa only [MvPolynomial.eval_C] using hrel x hx)
  refine ⟨hL, fun i => ?_⟩
  apply MvPolynomial.C_injective τ ℝ
  simpa only [map_zero] using hc i

end RadicalIndependence

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_15
/- P2137 END 15 RadicalLaw -/

/- P2137 BEGIN 16 SingletonReduction source-sha256=a6fba3b22a08d0dad9a178ece7bdc9b305e85e9385ae03ce89768f4ad53fa972 -/
section P2137_Segment_16

/-! Positive-diagonal reduction for the actual retained raw matrix orientation.
The columns are outputs; input coordinate j is the occupied row of any singleton
column j because K j j>0. This avoids a stronger unused generic cardinality law. -/
namespace QuantumFiberLaw

open scoped BigOperators
open QuantumHyperplane

variable {n : ℕ}

/-- A column with no off-diagonal support. Positive diagonal supplies its unique
positive entry when this predicate is used in the retained-target theorem. -/
def DiagonalSingleton (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (j : Fin (n+1)) : Prop :=
  ∀ i, i ≠ j → K i j = 0

noncomputable def singletonIndices (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : Finset (Fin (n+1)) := by
  classical
  exact Finset.univ.filter (DiagonalSingleton K)

noncomputable def singletonCoefficient
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w : Fin (n+1) → ℝ) (c : ℝ) :
    Fin (n+1) → ℝ := by
  classical
  exact fun j => if DiagonalSingleton K j then (w j-c)*Real.sqrt (K j j) else 0

noncomputable def singletonLinear
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w : Fin (n+1) → ℝ) (c : ℝ)
    (u : Fin (n+1) → ℝ) : ℝ :=
  ∑ j ∈ singletonIndices K, (w j-c)*Real.sqrt (K j j)*u j

theorem mem_singletonIndices (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (j : Fin (n+1)) :
    j ∈ singletonIndices K ↔ DiagonalSingleton K j := by
  classical
  simp [singletonIndices]

/-- An actual off-diagonal positive entry exposes an unused input coefficient. -/
theorem offDiagonal_not_singleton (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    {i j : Fin (n+1)} (hij : i ≠ j) (hijpos : 0 < K i j) :
    ¬ DiagonalSingleton K j := by
  intro hs
  exact hijpos.ne' (hs i hij)

theorem singletonCoefficient_zero_of_not_singleton
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w : Fin (n+1) → ℝ) (c : ℝ)
    (j : Fin (n+1)) (hj : ¬ DiagonalSingleton K j) :
    singletonCoefficient K w c j = 0 := by
  simp [singletonCoefficient,hj]

/-- The literal singleton sum is its full input-coordinate weighted linear form. -/
theorem singletonLinear_eq_weighted
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w : Fin (n+1) → ℝ) (c : ℝ)
    (u : Fin (n+1) → ℝ) :
    singletonLinear K w c u = weighted (singletonCoefficient K w c) u := by
  classical
  simp only [singletonLinear,singletonIndices,Finset.sum_filter,weighted,singletonCoefficient]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

/-- The nonzero generic h and unused input force every coefficient to zero.
The premise is the explicit linear form vanishing on H, which is derived from
the separately checked radical law in the later composition. No nofactor or
radical-independence target is assumed in this finite linear-algebra lemma. -/
theorem singletonCoefficients_zero_of_hyperplane_vanishing
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w h : Fin (n+1) → ℝ) (c : ℝ)
    (hh : ∀ i, h i ≠ 0)
    (hoff : ∃ i j, i ≠ j ∧ 0 < K i j)
    (hzero : ∀ u, weighted h u=0 → singletonLinear K w c u=0) :
    singletonCoefficient K w c = 0 := by
  obtain ⟨i,j,hij,hpos⟩ := hoff
  have hj := offDiagonal_not_singleton K hij hpos
  have hzj := singletonCoefficient_zero_of_not_singleton K w c j hj
  have hprop := weighted_proportional_of_hyperplane_zero
    (singletonCoefficient K w c) h j (hh j) (by
      intro u hu
      rw [←singletonLinear_eq_weighted]
      exact hzero u hu)
  funext k
  simpa [hzj] using hprop k

/-- Each singleton output weight equals c, by its strictly positive diagonal. -/
theorem singleton_weights_equal_of_hyperplane_vanishing
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w h : Fin (n+1) → ℝ) (c : ℝ)
    (hh : ∀ i, h i ≠ 0) (hdiag : ∀ j, 0 < K j j)
    (hoff : ∃ i j, i ≠ j ∧ 0 < K i j)
    (hzero : ∀ u, weighted h u=0 → singletonLinear K w c u=0) :
    ∀ j, DiagonalSingleton K j → w j=c := by
  intro j hj
  have hz := congrFun (singletonCoefficients_zero_of_hyperplane_vanishing K w h c hh hoff hzero) j
  have hcoef : (w j-c)*Real.sqrt (K j j)=0 := by simpa [singletonCoefficient,hj] using hz
  have hsqrt : Real.sqrt (K j j) ≠ 0 := (Real.sqrt_pos.mpr (hdiag j)).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcoef).resolve_right hsqrt)

/-- In the positive-diagonal class, a nonsingleton column has two actual
positive input coefficients, supplying P188 real irreducibility. -/
theorem not_singleton_two_positive
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hdiag : ∀ j, 0 < K j j)
    (j : Fin (n+1)) (hj : ¬ DiagonalSingleton K j) :
    ∃ i k, i ≠ k ∧ 0 < K i j ∧ 0 < K k j := by
  unfold DiagonalSingleton at hj
  push_neg at hj
  obtain ⟨i,hij,hijne⟩ := hj
  exact ⟨i,j,hij,lt_of_le_of_ne (hK i j) (Ne.symm hijne),hdiag j⟩

theorem nonsingleton_columnPolynomial_irreducible
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : Fin (n+1) → ℝ)
    (hn : 2 ≤ n) (hh : ∀ i, h i ≠ 0)
    (hK : ∀ i j, 0 ≤ K i j) (hdiag : ∀ j, 0 < K j j)
    (j : Fin (n+1)) (hj : ¬ DiagonalSingleton K j) :
    Irreducible (columnPolynomial h K j) :=
  columnPolynomial_irreducible h K hn hh hK j (not_singleton_two_positive K hK hdiag j hj)

/-- Singleton radicals become precisely the linear terms on positive amplitudes. -/
theorem singleton_root_diagonal
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hdiag : ∀ j, 0 < K j j)
    (u : Fin (n+1) → ℝ) (hu : ∀ i, 0 < u i)
    (j : Fin (n+1)) (hj : DiagonalSingleton K j) :
    Real.sqrt (diagonal (K.col j) u) = Real.sqrt (K j j)*u j := by
  have hq : diagonal (K.col j) u = K j j*(u j)^2 := by
    unfold diagonal
    rw [Finset.sum_eq_single j]
    · rfl
    · intro i _ hij
      simp [Matrix.col,hj i hij]
    · simp
  rw [hq,Real.sqrt_mul (hdiag j).le,Real.sqrt_sq (hu j).le]

end QuantumFiberLaw

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_16
/- P2137 END 16 SingletonReduction -/

/- P2137 BEGIN 17 ChartLinear source-sha256=c44cd30157e5c915cec6b164c52182e4b0f1acb3c223f48ff00fbff9e1876a43 -/
section P2137_Segment_17

namespace QuantumFiberLaw

open scoped BigOperators
open QuantumHyperplane MvPolynomial

variable {n : ℕ}

/-- Polynomial coordinate functions of the literal P188 hyperplane chart. -/
noncomputable def chartPolynomial (h : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    MvPolynomial (Fin n) ℝ :=
  Fin.cases (eliminatedPolynomial h) (fun j => X j) i

theorem chartPolynomial_eval (h : Fin (n+1) → ℝ) (x : Fin n → ℝ) (i : Fin (n+1)) :
    eval x (chartPolynomial h i) = chart h x i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [chartPolynomial,eliminatedPolynomial_eval,chart]
  · simp [chartPolynomial,chart]

noncomputable def linearPolynomial (h d : Fin (n+1) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i, C (d i)*chartPolynomial h i

/-- The polynomial linear term is exactly the full input-coordinate weighted form. -/
theorem linearPolynomial_eval (h d : Fin (n+1) → ℝ) (x : Fin n → ℝ) :
    eval x (linearPolynomial h d) = weighted d (chart h x) := by
  simp [linearPolynomial,map_sum,chartPolynomial_eval,weighted]

/-- A zero restricted linear polynomial returns vanishing on every point of H,
not only on its positive open part. Proportionality to h may still survive;
the exposed unused input is what removes it in SingletonReduction. -/
theorem weighted_zero_on_hyperplane_of_linearPolynomial_zero
    (h d : Fin (n+1) → ℝ) (hh : h 0 ≠ 0) (hL : linearPolynomial h d=0) :
    ∀ u, weighted h u=0 → weighted d u=0 := by
  intro u hu
  have he := congrArg (eval (tailLinear u)) hL
  simpa only [linearPolynomial_eval,chart_tail h u hh hu,map_zero] using he

/-- This is the exact finite-law consumer for the polynomial-zero conclusion
of the independently proved radical law. -/
theorem singleton_weights_equal_of_linearPolynomial_zero
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w h : Fin (n+1) → ℝ) (c : ℝ)
    (hh : ∀ i, h i ≠ 0) (hdiag : ∀ j, 0 < K j j)
    (hoff : ∃ i j, i ≠ j ∧ 0 < K i j)
    (hL : linearPolynomial h (singletonCoefficient K w c)=0) :
    ∀ j, DiagonalSingleton K j → w j=c := by
  apply singleton_weights_equal_of_hyperplane_vanishing K w h c hh hdiag hoff
  intro u hu
  rw [singletonLinear_eq_weighted]
  exact weighted_zero_on_hyperplane_of_linearPolynomial_zero h _ (hh 0) hL u hu

end QuantumFiberLaw

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_17
/- P2137 END 17 ChartLinear -/

/- P2137 BEGIN 18 RadicalFinite source-sha256=c4aa1307597d6b5b860840404556f9ec23927e65878aa007d258cef9fcf532ce -/
section P2137_Segment_18

namespace QuantumFiberLaw

open scoped BigOperators

/-- Reindex the checked actual radical law to any finite carrier, including
empty carriers. This introduces no independence-law premise. -/
theorem real_radical_constant_independence_fintype
    {τ J : Type*} [Fintype τ] [Fintype J]
    (q : J → MvPolynomial τ ℝ) (hirr : ∀ i, Irreducible (q i))
    (hassoc : ∀ i j, i ≠ j → ¬ Associated (q i) (q j))
    (L : MvPolynomial τ ℝ) (c : J → ℝ)
    (U : Set (τ → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hpos : ∀ x ∈ U, ∀ i, 0 < MvPolynomial.eval x (q i))
    (hrel : ∀ x ∈ U, MvPolynomial.eval x L +
      ∑ i, c i*Real.sqrt (MvPolynomial.eval x (q i))=0) :
    L=0 ∧ ∀ i,c i=0 := by
  classical
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have hsum (x : τ → ℝ) :
      (∑ i : Fin (Fintype.card J), c (e i)*Real.sqrt (MvPolynomial.eval x (q (e i)))) =
      ∑ j : J, c j*Real.sqrt (MvPolynomial.eval x (q j)) :=
    e.sum_comp (fun j => c j*Real.sqrt (MvPolynomial.eval x (q j)))
  obtain ⟨hL,hc⟩ := RadicalIndependence.real_radical_constant_independence
    (Fintype.card J) (fun i => q (e i)) (fun i => hirr (e i))
    (fun i j hij => hassoc (e i) (e j) (fun he => hij (e.injective he)))
    L (fun i => c (e i)) U hU hne (fun x hx i => hpos x hx (e i))
    (by intro x hx; simpa only [hsum] using hrel x hx)
  exact ⟨hL,fun j => by simpa only [e.apply_symm_apply] using hc (e.symm j)⟩

end QuantumFiberLaw

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_18
/- P2137 END 18 RadicalFinite -/

/- P2137 BEGIN 19 RadicalReduction source-sha256=64e6df89eaf3a06a5fd01211acc1ca90c8853fcca17c9dcf3b2ac7a387ef1107 -/
section P2137_Segment_19

namespace QuantumFiberLaw

attribute [local instance] Classical.propDecidable

open scoped BigOperators
open QuantumHyperplane QuantumPositiveFibers MvPolynomial

variable {n : ℕ}

/-- Partition the literal full root relation into singleton linear terms and
nonsingleton column radicals; no matrix proxy is used. -/
theorem root_relation_decomposition
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w : Fin (n+1) → ℝ) (c : ℝ)
    (hdiag : ∀ j, 0 < K j j) (u : Fin (n+1) → ℝ) (hu : ∀ i, 0 < u i) :
    singletonLinear K w c u +
      (∑ j : {j // ¬DiagonalSingleton K j},
        (w j.val-c)*Real.sqrt (diagonal (K.col j.val) u)) =
      ∑ j, (w j-c)*Real.sqrt (diagonal (K.col j) u) := by
  classical
  have hS :
      (∑ j : {j // DiagonalSingleton K j},
        (w j.val-c)*Real.sqrt (diagonal (K.col j.val) u)) = singletonLinear K w c u := by
    rw [←Finset.sum_subtype (singletonIndices K) (mem_singletonIndices K)
      (fun j => (w j-c)*Real.sqrt (diagonal (K.col j) u))]
    unfold singletonLinear
    apply Finset.sum_congr rfl
    intro j hj
    rw [singleton_root_diagonal K hdiag u hu j ((mem_singletonIndices K j).mp hj)]
    ring
  have hp := Fintype.sum_subtype_add_sum_subtype (DiagonalSingleton K)
    (fun j => (w j-c)*Real.sqrt (diagonal (K.col j) u))
  rw [hS] at hp
  exact hp

/-- Actual composition with the proved P186 radical law and P188 PSD/column
lemmas. Irreducibility, nonassociation and open-set positivity are all derived;
no radical-law assertion is taken as a premise or record field. -/
theorem radical_coefficients_of_positive_hyperplane_relation
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w h : Fin (n+1) → ℝ) (c : ℝ)
    (hn : 2 ≤ n) (hh : ∀ i, h i ≠ 0)
    (hK : ∀ i j, 0 ≤ K i j) (hdet : K.det ≠ 0) (hdiag : ∀ j, 0 < K j j)
    (hne : (positiveChartSet h).Nonempty)
    (hrel : ∀ u, (∀ i, 0 < u i) → weighted h u=0 →
      (∑ j, (w j-c)*Real.sqrt (diagonal (K.col j) u))=0) :
    linearPolynomial h (singletonCoefficient K w c)=0 ∧
      ∀ j, ¬DiagonalSingleton K j → w j=c := by
  classical
  let J := {j : Fin (n+1) // ¬DiagonalSingleton K j}
  have hqeval (x : Fin n → ℝ) (j : Fin (n+1)) :
      eval x (columnPolynomial h K j)=diagonal (K.col j) (chart h x) :=
    restrictedPolynomial_eval h (K.col j) x
  obtain ⟨hL,hc⟩ := real_radical_constant_independence_fintype
    (fun j : J => columnPolynomial h K j.val)
    (fun j => nonsingleton_columnPolynomial_irreducible K h hn hh hK hdiag j.val j.property)
    (fun i j hij => columnPolynomial_not_associated h K hn hh hdet
      (fun he => hij (Subtype.ext he)))
    (linearPolynomial h (singletonCoefficient K w c)) (fun j : J => w j.val-c)
    (positiveChartSet h) (positiveChartSet_isOpen h) hne
    (by
      intro x hx j
      rw [hqeval]
      exact column_diagonal_pos_on_positive_cone K hdet hK (chart h x) hx j.val)
    (by
      intro x hx
      have hz := hrel (chart h x) hx (weighted_chart h (hh 0) x)
      rw [←root_relation_decomposition K w c hdiag (chart h x) hx] at hz
      simpa only [linearPolynomial_eval,←singletonLinear_eq_weighted,hqeval] using hz)
  refine ⟨hL,fun j hj => ?_⟩
  exact sub_eq_zero.mp (hc ⟨j,hj⟩)

/-- On the actual positive-diagonal class, constancy of the full future root
readout on a generic positive hyperplane would make every output weight equal. -/
theorem all_weights_equal_of_positive_hyperplane_relation
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w h : Fin (n+1) → ℝ) (c : ℝ)
    (hn : 2 ≤ n) (hh : ∀ i, h i ≠ 0)
    (hK : ∀ i j, 0 ≤ K i j) (hdet : K.det ≠ 0) (hdiag : ∀ j, 0 < K j j)
    (hoff : ∃ i j, i ≠ j ∧ 0 < K i j) (hne : (positiveChartSet h).Nonempty)
    (hrel : ∀ u, (∀ i, 0 < u i) → weighted h u=0 →
      (∑ j, (w j-c)*Real.sqrt (diagonal (K.col j) u))=0) :
    ∀ j,w j=c := by
  classical
  obtain ⟨hL,hB⟩ := radical_coefficients_of_positive_hyperplane_relation
    K w h c hn hh hK hdet hdiag hne hrel
  have hS := singleton_weights_equal_of_linearPolynomial_zero K w h c hh hdiag hoff hL
  intro j
  by_cases hj : DiagonalSingleton K j
  · exact hS j hj
  · exact hB j hj

end QuantumFiberLaw

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_19
/- P2137 END 19 RadicalReduction -/

/- P2137 BEGIN 20 FutureReadout source-sha256=853a4c4570a225a12dd5d8634100febaf8284ad1963010d528d12c0f1341257a -/
section P2137_Segment_20

namespace QuantumFiberLaw

open scoped BigOperators
open QuantumHyperplane QuantumPositiveFibers

variable {n : ℕ}

/-- The unnormalized future root-weighted mean of the literal raw matrix.
Original normalization is returned separately through the checked P176 bridge. -/
noncomputable def futureMean (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (w u : Fin (n+1) → ℝ) : ℝ :=
  (∑ j, w j*Real.sqrt (diagonal (K.col j) u))/
    (∑ j, Real.sqrt (diagonal (K.col j) u))

theorem future_sqrt_sum_pos (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hK : ∀ i j,0 ≤ K i j) (hdet : K.det ≠ 0)
    (u : Fin (n+1) → ℝ) (hu : ∀ i,0 < u i) :
    0 < ∑ j, Real.sqrt (diagonal (K.col j) u) := by
  exact Finset.sum_pos (fun j _ => Real.sqrt_pos.mpr
    (column_diagonal_pos_on_positive_cone K hdet hK u hu j)) Finset.univ_nonempty

/-- Clearing the genuinely positive denominator yields the precise relation
consumed by the checked radical theorem. -/
theorem futureMean_eq_root_relation
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w u : Fin (n+1) → ℝ) (c : ℝ)
    (hK : ∀ i j,0 ≤ K i j) (hdet : K.det ≠ 0) (hu : ∀ i,0 < u i)
    (hc : futureMean K w u=c) :
    (∑ j,(w j-c)*Real.sqrt (diagonal (K.col j) u))=0 := by
  have hs := future_sqrt_sum_pos K hK hdet u hu
  have he := (div_eq_iff hs.ne').mp hc
  simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  exact sub_eq_zero.mpr he

/-- The generic hyperplane conclusion for the positive-diagonal raw-matrix
class actually needed by every retained positive power. No regularity of a
factor function is imposed, and no radical-independence premise occurs. -/
theorem futureMean_not_constant_on_positive_hyperplane
    (K : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (w h : Fin (n+1) → ℝ)
    (hn : 2 ≤ n) (hh : ∀ i,h i ≠ 0)
    (hw : ∃ i j,w i ≠ w j) (hK : ∀ i j,0 ≤ K i j)
    (hdet : K.det ≠ 0) (hdiag : ∀ j,0 < K j j)
    (hoff : ∃ i j,i ≠ j ∧ 0 < K i j) (hne : (positiveChartSet h).Nonempty) :
    ¬ ∃ c : ℝ, ∀ u, (∀ i,0 < u i) → weighted h u=0 → futureMean K w u=c := by
  rintro ⟨c,hc⟩
  have he := all_weights_equal_of_positive_hyperplane_relation K w h c hn hh hK hdet hdiag hoff hne
    (fun u hu hH => futureMean_eq_root_relation K w u c hK hdet hu (hc u hu hH))
  obtain ⟨i,j,hij⟩ := hw
  exact hij ((he i).trans (he j).symm)

end QuantumFiberLaw

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_20
/- P2137 END 20 FutureReadout -/

/- P2137 BEGIN 21 TrackAContinuation source-sha256=1f3d77f93a14e7cf71e9fa1432a4e117806d3469f7c61c52e1c92bf0cb12b4cf -/
section P2137_Segment_21

/-!
SOURCE ONLY: CURRENT native input providers. Every case a stays FIXED.
The alphabet is Nat: m denotes N(p K_a^m), with normalization AFTER the raw
power. All real Simplex32 points, including boundary points, are retained.
The free chronological word monoid is List Nat, multiplication append.
No process conjugation or changing-kernel programmer occurs.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.TrackAContinuation
open Retained InputFamily InputCode

abbrev Preparation := BornCalculus.Simplex32

/-! P1283 supplies the inspected normalization argument. Historical
FamilyReadouts/RetainedAction cannot be imported alongside native providers:
their modules define overlapping constants. We DERIVE the needed algebra here
under fresh names over the actual current-native providers. No old object is
copied, rebuilt, or aliased. No historical/current equivalence is asserted. -/

theorem raw_mul (A B : Kernel) (p : Wire → ℝ) (j : Wire) :
    raw (A*B) p j=raw B (raw A p) j := by
  unfold raw
  simp only [Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem raw_div (K : Kernel) (p : Wire → ℝ) (c : ℝ) (j : Wire) :
    raw K (fun i => p i/c) j=raw K p j/c := by
  unfold raw
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem raw_normalized (A B : Kernel) (p : Wire → ℝ) (j : Wire) :
    raw B (normalized A p) j=raw (A*B) p j/total A p := by
  change raw B (fun i => raw A p i/total A p) j=_
  rw [raw_div,← raw_mul]

theorem total_normalized (A B : Kernel) (p : Wire → ℝ) :
    total B (normalized A p)=total (A*B) p/total A p := by
  unfold total
  simp_rw [raw_normalized]
  rw [Finset.sum_div]
  rfl

/-- Positive-total hypotheses are independently supplied from actual kernels. -/
theorem normalized_mul (A B : Kernel) (p : Wire → ℝ)
    (hA : total A p ≠ 0) (hAB : total (A*B) p ≠ 0) :
    normalized B (normalized A p)=normalized (A*B) p := by
  funext j
  change raw B (normalized A p) j/total B (normalized A p)=raw (A*B) p j/total (A*B) p
  rw [raw_normalized,total_normalized]
  field_simp [hA,hAB] <;> ring

def retainedDynamics (a : Fin 2122) (m : ℕ) (p : Preparation) : Preparation :=
  originalDynamics (retainedK a) (retained_nonnegative a) (retained_rows_positive a) m p

theorem retainedDynamics_return (a : Fin 2122) (m : ℕ) (p : Preparation) :
    (retainedDynamics a m p).val=BornCalculus.normalizedKernel32 ((retainedK a)^m) p :=
  original_power_update_return (retainedK a) (retained_nonnegative a) (retained_rows_positive a) m p

theorem retainedDynamics_zero (a : Fin 2122) (p : Preparation) : retainedDynamics a 0 p=p := by
  apply Subtype.ext
  rw [retainedDynamics_return,pow_zero,BornCalculus.normalizedKernel32_identity]

theorem retainedDynamics_add (a : Fin 2122) (m n : ℕ) (p : Preparation) :
    retainedDynamics a (m+n) p=retainedDynamics a n (retainedDynamics a m p) := by
  apply Subtype.ext
  change normalized ((retainedK a)^(m+n)) p.val=
    normalized ((retainedK a)^n) (normalized ((retainedK a)^m) p.val)
  rw [pow_add]
  apply (normalized_mul _ _ p.val ?_ ?_).symm
  · exact (total_positive ((retainedK a)^m)
      (powers_admissible (retainedK a) (retained_nonnegative a) (retained_rows_positive a) m).2 p).ne'
  · have hm := powers_admissible (retainedK a) (retained_nonnegative a) (retained_rows_positive a) m
    have hn := powers_admissible (retainedK a) (retained_nonnegative a) (retained_rows_positive a) n
    exact (total_positive _ (mul_nonnegative_positive_rows _ _ hm.1 hm.2 hn.1 hn.2).2 p).ne'

/-- A constructed monoid action, not a record with its action equations left
as inputs. The standard left-action orientation uses commutativity of Nat. -/
def nativePowerAction (a : Fin 2122) : AddAction ℕ Preparation where
  vadd := retainedDynamics a
  zero_vadd := retainedDynamics_zero a
  add_vadd m n p := by
    change retainedDynamics a (m+n) p=retainedDynamics a m (retainedDynamics a n p)
    rw [Nat.add_comm m n]
    exact retainedDynamics_add a n m p

noncomputable def runWord (a : Fin 2122) : List ℕ → Preparation → Preparation
  | [],p => p
  | m::u,p => runWord a u (retainedDynamics a m p)

theorem run_word_append (a : Fin 2122) (u v : List ℕ) (p : Preparation) :
    runWord a (u++v) p = runWord a v (runWord a u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons m u ih => exact ih (retainedDynamics a m p)

theorem run_word_original_power (a : Fin 2122) (u : List ℕ) (p : Preparation) :
    runWord a u p = retainedDynamics a u.sum p := by
  induction u generalizing p with
  | nil => exact (retainedDynamics_zero a p).symm
  | cons m u ih =>
    change runWord a u (retainedDynamics a m p) = retainedDynamics a (m+u.sum) p
    rw [ih,retainedDynamics_add]

/-- Exact return of EVERY monoid word to the original full-vector definition. -/
theorem run_word_native_return (a : Fin 2122) (u : List ℕ) (p : Preparation) :
    (runWord a u p).val = BornCalculus.normalizedKernel32 ((retainedK a)^u.sum) p := by
  rw [run_word_original_power]
  exact retainedDynamics_return a u.sum p

theorem run_word_valid (a : Fin 2122) (u : List ℕ) (p : Preparation) :
    (∀ i,0 ≤ (runWord a u p).val i) ∧ (∑ i,(runWord a u p).val i)=1 :=
  (runWord a u p).property

def phaseNext {d : ℕ} (p : Fin (d+1)) : Fin (d+1) :=
  ⟨(p.val+1)%(d+1),Nat.mod_lt _ (by omega)⟩

/-- An actual source history, with its original preparation and literal
executed exponent schedule. Its consistency field is derived at initialization
and preserved below; it assumes neither autonomy nor a parent split. -/
structure History (a : Fin 2122) (d : ℕ) where
  initial : Preparation
  point : Preparation
  table : Fin (d+1) → ℕ
  phase : Fin (d+1)
  elapsed : ℕ
  schedule : List ℕ
  consistent : point = runWord a schedule initial

def «initialize» (a : Fin 2122) (d : ℕ) (table : Fin (d+1) → ℕ)
    (phase : Fin (d+1)) (elapsed : ℕ) (p : Preparation) : History a d :=
  ⟨p,p,table,phase,elapsed,[],rfl⟩

/-- The observable retained join extends the original L_a(p)=p by its stored
program, phase, elapsed time and actual executed schedule. It keeps the FULL
simplex point. The initial preparation and the consistency proof are omitted. -/
structure View (d : ℕ) where
  point : Preparation
  table : Fin (d+1) → ℕ
  phase : Fin (d+1)
  elapsed : ℕ
  schedule : List ℕ

def observe {a : Fin 2122} {d : ℕ} (x : History a d) : View d :=
  ⟨x.point,x.table,x.phase,x.elapsed,x.schedule⟩

def step {a : Fin 2122} {d : ℕ} (x : History a d) : History a d where
  initial := x.initial
  point := retainedDynamics a (x.table x.phase) x.point
  table := x.table
  phase := phaseNext x.phase
  elapsed := x.elapsed+1
  schedule := x.schedule++[x.table x.phase]
  consistent := by
    rw [run_word_append]
    change retainedDynamics a (x.table x.phase) x.point =
      retainedDynamics a (x.table x.phase) (runWord a x.schedule x.initial)
    exact congrArg (retainedDynamics a (x.table x.phase)) x.consistent

/-- ONE time-independent map; no externally supplied time/phase/next letter. -/
def viewStep (a : Fin 2122) {d : ℕ} (v : View d) : View d :=
  ⟨retainedDynamics a (v.table v.phase) v.point,v.table,phaseNext v.phase,
    v.elapsed+1,v.schedule++[v.table v.phase]⟩

theorem observed_step {a : Fin 2122} {d : ℕ} (x : History a d) :
    observe (step x) = viewStep a (observe x) := rfl

noncomputable def run {a : Fin 2122} {d : ℕ} : ℕ → History a d → History a d
  | 0,x => x
  | n+1,x => step (run n x)

noncomputable def viewRun (a : Fin 2122) {d : ℕ} : ℕ → View d → View d
  | 0,v => v
  | n+1,v => viewStep a (viewRun a n v)

theorem observed_run {a : Fin 2122} {d : ℕ} (x : History a d) (n : ℕ) :
    observe (run n x) = viewRun a n (observe x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,observed_step,viewRun,ih]

theorem run_add {a : Fin 2122} {d : ℕ} (x : History a d) (n k : ℕ) :
    run (n+k) x = run k (run n x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem view_run_add (a : Fin 2122) {d : ℕ} (v : View d) (n k : ℕ) :
    viewRun a (n+k) v = viewRun a k (viewRun a n v) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (viewStep a) ih

theorem run_table {a : Fin 2122} {d : ℕ} (x : History a d) (n : ℕ) :
    (run n x).table=x.table := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem run_elapsed {a : Fin 2122} {d : ℕ} (x : History a d) (n : ℕ) :
    (run n x).elapsed=x.elapsed+n := by
  induction n with
  | zero => rfl
  | succ n ih => change (run n x).elapsed+1=x.elapsed+(n+1); omega

/-- The actual internal clock emits a chronological word, with no schedule
selector hypothesis. This is the source of the continuation applicability. -/
noncomputable def emitted {a : Fin 2122} {d : ℕ} : ℕ → History a d → List ℕ
  | 0,_ => []
  | n+1,x => emitted n x++[(run n x).table (run n x).phase]

theorem run_point_word {a : Fin 2122} {d : ℕ} (x : History a d) (n : ℕ) :
    (run n x).point=runWord a (emitted n x) x.point := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change retainedDynamics a ((run n x).table (run n x).phase) (run n x).point = _
    rw [emitted,run_word_append]
    change retainedDynamics a ((run n x).table (run n x).phase) (run n x).point =
      retainedDynamics a ((run n x).table (run n x).phase) (runWord a (emitted n x) x.point)
    exact congrArg (retainedDynamics a ((run n x).table (run n x).phase)) ih

theorem run_schedule {a : Fin 2122} {d : ℕ} (x : History a d) (n : ℕ) :
    (run n x).schedule=x.schedule++emitted n x := by
  induction n with
  | zero => simp [run,emitted]
  | succ n ih =>
    change (run n x).schedule++[(run n x).table (run n x).phase] = _
    rw [ih,emitted,List.append_assoc]

/-- All continuations have the literal original raw-power full-preparation return. -/
theorem run_native_return {a : Fin 2122} {d : ℕ} (x : History a d) (n : ℕ) :
    (run n x).point.val =
      BornCalculus.normalizedKernel32 ((retainedK a)^(emitted n x).sum) x.point := by
  rw [run_point_word]
  exact run_word_native_return a (emitted n x) x.point

def quantum (a : Fin 2122) {d : ℕ} (v : View d) := InputFamily.qQ a v.point
def geometry (a : Fin 2122) {d : ℕ} (v : View d) := InputFamily.qG retainedK a v.point

theorem original_join_square (a : Fin 2122) (d : ℕ) (table : Fin (d+1) → ℕ)
    (phase : Fin (d+1)) (t : ℕ) (p : Preparation) :
    (observe («initialize» a d table phase t p)).point=InputFamily.join a p := rfl

/-- Full original parent payloads, not diagonals or scalar witness statistics. -/
theorem original_parent_squares (a : Fin 2122) (d : ℕ) (table : Fin (d+1) → ℕ)
    (phase : Fin (d+1)) (t : ℕ) (p : Preparation) :
    quantum a (observe («initialize» a d table phase t p))=InputFamily.qQ a p ∧
    geometry a (observe («initialize» a d table phase t p))=InputFamily.qG retainedK a p :=
  ⟨rfl,rfl⟩

theorem original_embedding_injective (a : Fin 2122) (d : ℕ)
    (table : Fin (d+1) → ℕ) (phase : Fin (d+1)) (t : ℕ) :
    Function.Injective (fun p => observe («initialize» a d table phase t p)) := by
  intro p q h
  exact congrArg (fun v : View d => v.point) h

/-- All full simplex points occur at initialization at EVERY fixed controller.
This coverage is not a theorem about the F51 continued package fields. -/
theorem original_initial_coverage (a : Fin 2122) (d : ℕ)
    (table : Fin (d+1) → ℕ) (phase : Fin (d+1)) (t : ℕ) (p : Preparation) :
    ∃ x : History a d, x.table=table ∧ x.phase=phase ∧ x.elapsed=t ∧
      x.schedule=[] ∧ (observe x).point=p :=
  ⟨«initialize» a d table phase t p,rfl,rfl,rfl,rfl,rfl⟩

/-- Explicit full retained-join transition, not an assumed audit record field. -/
theorem retained_join_autonomous {a : Fin 2122} {d : ℕ} (n : ℕ) :
    ∃ F : View d → View d, ∀ x : History a d, observe (run n x)=F (observe x) :=
  ⟨viewRun a n,fun x => observed_run x n⟩

theorem retained_join_fiber_compatible {a : Fin 2122} {d : ℕ}
    (x y : History a d) (he : observe x=observe y) (n : ℕ) :
    observe (run n x)=observe (run n y) := by
  rw [observed_run,observed_run,he]

def Reached (a : Fin 2122) (d : ℕ) :=
  Set.range (fun x : History a d => observe x)

theorem reached_closed {a : Fin 2122} {d : ℕ} (v : Reached a d) (n : ℕ) :
    viewRun a n v.val ∈ Reached a d := by
  obtain ⟨x,hx⟩ := v.property
  refine ⟨run n x,?_⟩
  change observe (run n x)=viewRun a n v.val
  change observe x=v.val at hx
  rw [observed_run,hx]

def reachedRun {a : Fin 2122} {d : ℕ} (n : ℕ) (v : Reached a d) : Reached a d :=
  ⟨viewRun a n v.val,reached_closed v n⟩

theorem reached_run_zero {a : Fin 2122} {d : ℕ} (v : Reached a d) :
    reachedRun 0 v=v := by
  apply Subtype.ext
  rfl

theorem reached_run_add {a : Fin 2122} {d : ℕ} (v : Reached a d) (n k : ℕ) :
    reachedRun (n+k) v=reachedRun k (reachedRun n v) := by
  apply Subtype.ext
  exact view_run_add a v.val n k

/-- Constructed natural-time action on the actual reached retained join. -/
def controllerAction (a : Fin 2122) (d : ℕ) : AddAction ℕ (Reached a d) where
  vadd := reachedRun
  zero_vadd := reached_run_zero
  add_vadd n k v := by
    change reachedRun (n+k) v=reachedRun n (reachedRun k v)
    rw [Nat.add_comm n k]
    exact reached_run_add v k n

theorem observed_continuation_valid {a : Fin 2122} {d : ℕ}
    (x : History a d) (n : ℕ) :
    (∀ i,0 ≤ (viewRun a n (observe x)).point.val i) ∧
    (∑ i,(viewRun a n (observe x)).point.val i)=1 :=
  (viewRun a n (observe x)).point.property

theorem continuation_parent_return {a : Fin 2122} {d : ℕ}
    (x : History a d) (n : ℕ) :
    quantum a (viewRun a n (observe x))=
      InputFamily.qQ a (runWord a (emitted n x) x.point) ∧
    geometry a (viewRun a n (observe x))=
      InputFamily.qG retainedK a (runWord a (emitted n x) x.point) := by
  rw [← observed_run]
  exact ⟨congrArg (InputFamily.qQ a) (run_point_word x n),
    congrArg (InputFamily.qG retainedK a) (run_point_word x n)⟩

/-- Compile EVERY finite native word into a stored cyclic program. One extra
zero slot makes the empty word and its final phase total without exceptions. -/
def wordTable (u : List ℕ) (i : Fin (u.length+1)) : ℕ := u.getD i.val 0

def initializeWord (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    History a u.length := «initialize» a u.length (wordTable u) 0 t p

theorem word_phase_prefix (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation)
    (n : ℕ) (hn : n ≤ u.length) :
    (run n (initializeWord a u t p)).phase.val=n := by
  revert hn
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    change ((run n (initializeWord a u t p)).phase.val+1)%(u.length+1)=n+1
    rw [ih (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem word_instruction_prefix (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation)
    (n : ℕ) (hn : n < u.length) :
    (run n (initializeWord a u t p)).table (run n (initializeWord a u t p)).phase=u[n] := by
  rw [run_table]
  change u.getD (run n (initializeWord a u t p)).phase.val 0=u[n]
  rw [word_phase_prefix a u t p n hn.le]
  simp [List.getElem?_eq_getElem hn]

theorem word_emitted_prefix (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation)
    (n : ℕ) (hn : n ≤ u.length) : emitted n (initializeWord a u t p)=u.take n := by
  revert hn
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [emitted,ih (by omega),word_instruction_prefix a u t p n (by omega)]
    exact List.take_append_getElem (by omega)

/-- Exact complete finite-word/schedule/time return, INCLUDING the empty word.
This realizes the chronological word itself, not merely its exponent sum. -/
theorem every_word_stored_program_return (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    emitted u.length (initializeWord a u t p)=u ∧
    (run u.length (initializeWord a u t p)).schedule=u ∧
    (run u.length (initializeWord a u t p)).point=runWord a u p ∧
    (run u.length (initializeWord a u t p)).elapsed=t+u.length := by
  have he : emitted u.length (initializeWord a u t p)=u := by
    simpa using word_emitted_prefix a u t p u.length le_rfl
  refine ⟨he,?_,?_,?_⟩
  · rw [run_schedule,he]
    rfl
  · rw [run_point_word,he]
    rfl
  · exact run_elapsed (initializeWord a u t p) u.length

theorem every_word_full_parent_return (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    quantum a (viewRun a u.length (observe (initializeWord a u t p)))=InputFamily.qQ a (runWord a u p) ∧
    geometry a (viewRun a u.length (observe (initializeWord a u t p)))=InputFamily.qG retainedK a (runWord a u p) := by
  have hp := (every_word_stored_program_return a u t p).2.2.1
  rw [← observed_run]
  exact ⟨congrArg (InputFamily.qQ a) hp,congrArg (InputFamily.qG retainedK a) hp⟩

/-- Actual descended native letter. Any parent, including full qQ and qG,
passes at exponent zero. No constancy of nonzero letters is inferred. -/
theorem zero_letter_control (a : Fin 2122) (p : Preparation) :
    retainedDynamics a 0 p=p ∧
    InputFamily.qQ a (retainedDynamics a 0 p)=InputFamily.qQ a p ∧
    InputFamily.qG retainedK a (retainedDynamics a 0 p)=InputFamily.qG retainedK a p := by
  rw [retainedDynamics_zero]
  exact ⟨rfl,rfl,rfl⟩

/-- The fixed three-phase clock is an explicit supplied directed drive. -/
def clockKernel (i j : Fin 3) : ℝ := if j=phaseNext i then 1 else 0

theorem clock_not_positive_detailed_balance (s : Fin 3 → ℝ) (hs : ∀ i,0 < s i) :
    ¬ ∀ i j,s i*clockKernel i j=s j*clockKernel j i := by
  intro h
  have he := h 0 1
  have h01 : clockKernel 0 1=1 := by norm_num [clockKernel,phaseNext]
  have h10 : clockKernel 1 0=0 := by norm_num [clockKernel,phaseNext]
  rw [h01,h10,mul_one,mul_zero] at he
  exact (ne_of_gt (hs 0)) he

/-- Exact connection of that directed phase law to this actual controller. -/
theorem three_phase_step {a : Fin 2122} (x : History a 2) :
    clockKernel x.phase (step x).phase=1 := by
  change (if phaseNext x.phase=phaseNext x.phase then (1:ℝ) else 0)=1
  exact if_pos rfl

end SixBirdsQGGR.Substrate.TrackAContinuation

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_21
/- P2137 END 21 TrackAContinuation -/

/- P2137 BEGIN 22 TrackANativeKernel source-sha256=284043cdd37a675a1828ccad0bb342e17605d23c7e20003b5740c1ceb85d779a -/
section P2137_Segment_22

/-! SOURCE ONLY. P187's explicit INTEGER/FINITE-FIELD certificate DATA are
reused below under fresh declarations. No old object, proof authority, or
old FamilyReadouts/ExecutableReturn import is reused. Every arithmetic proof
is a new decide +kernel term, with native literal-kernel correspondence proved
below. PowerSupport contains only generic matrix/field/order mathematics. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.TrackAContinuation.NativeKernel
open InputCode

def integerMatrix : Matrix (Fin 32) (Fin 32) ℤ := fun i j =>
  (![![51255947379966960,0,0,0,0,0,0,0,0,0,0,0,0,0,0,92859240695888912,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,22754323041844828,0,0,0,0,0,0,0,0,0,0,0,0,10442914122852154,0,0,24433395630096120,0,0,17770026001150740,0,0,27505421922080780,13266107877225014,0,0,0,0,0,10239279171969088,17703720308637152],
![0,0,25323990714474192,0,0,0,0,0,0,0,18541221785390744,0,0,0,11612564158754078,0,22647082257164596,0,0,0,0,0,9363942087520618,0,0,11835220727298498,24560851936064792,0,0,20230314409188332,0,0],
![0,0,0,35551998247021892,0,0,0,48477342189563416,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60085847639270568],
![0,0,0,32266863630781440,8021182559823012,17170683698602056,0,0,0,0,0,12586226337694016,0,0,0,0,0,0,0,0,0,44643330134015920,0,0,0,0,0,0,29426901714939456,0,0,0],
![0,0,0,10159829937360438,24071514848181716,22485814694279848,0,26620202846861444,0,0,0,24309564909930176,0,0,0,0,0,0,0,0,0,0,0,0,0,16982152573243606,0,0,0,0,0,19486108265998636],
![0,0,0,0,0,0,37283454288042768,0,0,0,0,0,0,0,0,0,0,30725906931710932,0,0,27497577409008144,0,0,48608249447094024,0,0,0,0,0,0,0,0],
![0,0,0,18741574227844216,27116181028602460,18061759060450932,0,35061543618499352,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30138298536064768,0,14995831604394130],
![21868624629039156,0,0,0,0,81774245477373504,0,0,40472317969443216,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,35397339721946020,0,0,18738629092441140,19534301174304364,0,0,0,0,0,25318626852544996,0,0,0,0,0,0,0,25910406950167352,19215884284452016,0,0,0],
![0,0,21690217106273476,0,0,0,0,0,0,0,11997053222068024,0,0,0,22302433878723980,0,25410742957912252,0,0,0,0,0,11843751046736170,0,0,21707643252959128,20120249415465692,0,0,9043097195717156,0,0],
![0,0,0,0,20061433244277192,11068961291115952,0,15443887102658958,0,0,10926890432470944,25595565392055684,0,0,0,0,0,0,30986928494157640,0,0,0,0,0,0,13233109506282652,0,0,0,16798412612836856,0,0],
![0,0,0,0,0,0,0,0,0,25739102790562884,0,0,22743398685716720,23544613404008760,0,0,0,0,0,26421974114528788,0,18785965438365452,0,0,0,0,0,26880133642673264,0,0,0,0],
![0,0,0,0,0,0,0,0,0,9872957424686548,0,0,15149384660047616,23449218154479252,0,0,0,0,0,0,0,14667803862368090,0,0,0,0,0,12035685822073168,38320703835569368,30619434316631836,0,0],
![0,0,20696867225282488,0,0,0,0,0,0,26583324654386692,16081837175465752,0,0,0,22638835492302236,0,0,0,0,0,0,0,0,0,0,23354109306287076,24789080607717548,0,0,9971133614414096,0,0],
![86831641892063312,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57283546183792560,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,15687907662132986,0,0,0,0,0,0,0,22329374658588076,0,0,0,0,0,21741395848148320,0,0,0,0,0,0,0,22408969342245940,21129739852418856,16979683056861104,0,0,23838117655460588,0,0],
![0,9912053198522788,0,0,0,25992690318977296,10441437124570302,0,0,0,0,0,0,0,0,0,0,26385110798388980,0,0,40304084717202840,0,0,0,0,0,0,0,0,0,31079811918193644,0],
![0,0,0,17531346784411294,18093775257341696,0,0,21073327259482992,0,0,25533125470000572,24155901381787116,0,0,0,0,0,0,17696572553884458,0,0,0,0,0,0,0,0,0,0,0,0,20031139368947740],
![0,0,0,0,0,0,0,0,0,0,12191720773287034,0,16282246423537098,18759544880683892,0,0,0,0,11066943664053126,14365049621621898,0,15960107204789942,0,0,22216956301744960,0,0,24802818993079872,8469800213058045,0,0,0],
![0,8343837184885087,0,0,0,0,28784877842831292,0,0,0,0,0,0,0,0,0,0,0,0,0,36057323054274120,0,0,12045082863713262,0,0,0,41588914512555208,0,0,17295152617596916,0],
![0,0,0,0,0,0,0,0,0,41161041478611024,0,0,0,39422630935773080,0,0,0,0,0,0,0,34452315017961864,0,0,0,0,0,0,29079200643509888,0,0,0],
![0,0,9211916643621410,0,0,0,0,0,0,0,14794840194767108,0,0,0,0,0,30518401744505704,0,0,0,0,0,9525982839272324,0,0,14281988556938644,33341788469244288,0,0,32440269627506384,0,0],
![20698235111736548,21997195813238108,0,0,0,0,11294266752943992,0,0,0,0,0,0,0,0,0,0,10176944800456306,0,0,12164515740063380,0,0,35492158915322664,0,0,0,0,0,0,32291870942094868,0],
![0,0,0,0,0,0,0,0,0,0,0,31010787567457124,0,0,0,0,0,0,0,0,18085291829278272,0,0,0,54848008853559176,0,0,0,0,0,0,40171099825561312],
![0,0,11352155813679588,0,16089524986521638,0,0,0,0,0,11256155762869880,0,0,0,25204402955547912,0,27572505128019132,0,0,0,0,0,21818959508273404,0,0,5855495400502121,6981115169942407,0,0,17984873350499794,0,0],
![0,0,4090271043560929,0,0,0,0,0,0,0,27385118696699800,0,0,0,15055536118216742,0,9029012764124362,0,0,0,0,0,20230569229509152,0,0,17017642019516170,32524265662872364,0,0,18782772541356364,0,0],
![0,0,0,0,0,0,0,0,0,0,26088781644569336,0,34217047003665868,0,0,0,0,0,0,0,0,24346764172817832,0,0,0,0,0,19578398728400288,18888643012096564,20995553514305988,0,0],
![0,0,0,28818928365127864,0,20587467707885844,0,0,0,5860452382445550,0,0,0,18212692120243316,26788740216706140,0,0,0,0,0,0,0,0,0,0,0,0,18118313411570592,25728593871876584,0,0,0],
![0,0,26127162838174776,0,9242382167906080,0,0,0,0,0,14267637614775524,0,0,0,34731880875449612,0,0,0,0,0,0,0,0,0,0,13962812370127628,22037197628583368,0,0,23746114580838876,0,0],
![0,0,0,0,0,0,56964271672146384,0,0,0,0,0,0,0,0,9131023551059486,0,35954426910375744,0,0,0,0,0,0,0,0,0,0,0,0,42065465942274256,0],
![0,0,0,27910251142428100,0,22027103850016304,0,18529151092617412,0,0,0,0,0,0,0,0,0,0,39887693472950304,0,0,0,0,0,0,0,0,0,0,0,0,35760988517843740]]) i j
def reducedMatrix : Matrix (Fin 32) (Fin 32) (ZMod 65521) := fun i j =>
  (![![11301,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13153,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,49965,0,0,0,0,0,0,0,0,0,0,0,0,14470,0,0,18256,0,0,31687,0,0,14988,20642,0,0,0,0,0,18235,52778],
![0,0,24476,0,0,0,0,0,0,0,56227,0,0,0,48529,0,37505,0,0,0,0,0,50675,0,0,42339,42803,0,0,49483,0,0],
![0,0,0,37626,0,0,0,45674,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6679],
![0,0,0,47712,59111,42512,0,0,0,0,0,44686,0,0,0,0,0,0,0,0,0,8914,0,0,0,0,0,0,18110,0,0,0],
![0,0,0,28714,59233,32311,0,44455,0,0,0,443,0,0,0,0,0,0,0,0,0,0,0,0,0,43,0,0,0,0,0,55810],
![0,0,0,0,0,0,16056,0,0,0,0,0,0,0,0,0,0,110,0,0,2485,0,0,5799,0,0,0,0,0,0,0,0],
![0,0,0,27838,53236,6285,0,5212,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3255,0,59656],
![42081,0,0,0,0,35505,0,0,12393,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,26787,0,0,28010,20805,0,0,0,0,0,18055,0,0,0,0,0,0,0,36049,25806,0,0,0],
![0,0,57502,0,0,0,0,0,0,0,42161,0,0,0,6302,0,50185,0,0,0,0,0,12987,0,0,24463,54011,0,0,38933,0,0],
![0,0,0,0,4200,63080,0,14253,0,0,41706,3047,0,0,0,0,0,0,7480,0,0,0,0,0,0,54814,0,0,0,32443,0,0],
![0,0,0,0,0,0,0,0,0,51468,0,0,23104,14793,0,0,0,0,0,35716,0,126,0,0,0,0,0,30285,0,0,0,0],
![0,0,0,0,0,0,0,0,0,44183,0,0,42815,49636,0,0,0,0,0,0,0,49784,0,0,0,0,0,48697,42584,8845,0,0],
![0,0,63402,0,0,0,0,0,0,40288,35569,0,0,0,158,0,0,0,0,0,0,0,0,0,0,23392,21218,0,0,37006,0,0],
![18539,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5915,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,13690,0,0,0,0,0,0,0,22850,0,0,0,0,0,15778,0,0,0,0,0,0,0,42021,43125,50638,0,0,32913,0,0],
![0,35925,0,0,0,46388,29783,0,0,0,0,0,0,0,0,0,0,20006,0,0,39249,0,0,0,0,0,0,0,0,0,49644,0],
![0,0,0,18631,59614,0,0,50581,0,0,32534,61533,0,0,0,0,0,0,52655,0,0,0,0,0,0,0,0,0,0,0,0,10986],
![0,0,0,0,0,0,0,0,0,0,14525,0,31911,37297,0,0,0,0,7207,26208,0,5018,0,0,4434,0,0,24106,4785,0,0,0],
![0,85,0,0,0,0,58420,0,0,0,0,0,0,0,0,0,0,0,0,0,1021,0,0,15928,0,0,0,39105,0,0,40950,0],
![0,0,0,0,0,0,0,0,0,45803,0,0,0,58275,0,0,0,0,0,0,0,14624,0,0,0,0,0,0,36778,0,0,0],
![0,0,59112,0,0,0,0,0,0,0,62032,0,0,0,0,0,43153,0,0,0,0,0,41160,0,0,17253,62521,0,0,1297,0,0],
![13992,21081,0,0,0,0,192,0,0,0,0,0,0,0,0,0,0,59270,0,0,38729,0,0,15652,0,0,0,0,0,0,6574,0],
![0,0,0,0,0,0,0,0,0,0,0,48812,0,0,0,0,0,0,0,0,49144,0,0,0,2150,0,0,0,0,0,0,55402],
![0,0,18840,0,20552,0,0,0,0,0,61091,0,0,0,27615,0,19952,0,0,0,0,0,63824,0,0,56986,62404,0,0,20799,0,0],
![0,0,6210,0,0,0,0,0,0,0,16598,0,0,0,49202,0,18630,0,0,0,0,0,28363,0,0,29699,44472,0,0,27854,0,0],
![0,0,0,0,0,0,0,0,0,0,36688,0,50604,0,0,0,0,0,0,0,0,23407,0,0,0,0,0,41009,25760,43553,0,0],
![0,0,0,25107,0,39478,0,0,0,49397,0,0,0,21299,310,0,0,0,0,0,0,0,0,0,0,0,0,26512,58932,0,0,0],
![0,0,13755,0,40189,0,0,0,0,0,25384,0,0,0,46448,0,0,0,0,0,0,0,0,0,0,51791,32862,0,0,10580,0,0],
![0,0,0,0,0,0,14674,0,0,0,0,0,0,0,0,22724,0,1603,0,0,0,0,0,0,0,0,0,0,0,0,50972,0],
![0,0,0,15895,0,20856,0,61136,0,0,0,0,0,0,0,0,0,0,34959,0,0,0,0,0,0,0,0,0,0,0,0,22638]]) i j
def inverseMatrix : Matrix (Fin 32) (Fin 32) (ZMod 65521) := fun i j =>
  (![![19356,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28993,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![14275,22690,13057,64266,51249,32568,17107,45075,0,44533,3295,5004,43569,33937,63142,36958,60966,63860,19371,54445,47786,52435,17540,20612,43990,33160,62635,10998,21183,39550,37884,45980],
![49485,62348,14889,5976,38901,23675,16621,55634,0,22943,53658,45800,30751,12391,64394,65389,52308,39597,15685,31261,41503,21608,61856,64150,25693,46628,46837,21354,32091,50151,21334,19634],
![16342,29473,50188,64246,10657,43755,49114,15094,0,29240,17504,9633,21182,28305,11023,21855,12229,39281,11437,42591,24509,36388,26980,43833,48106,13094,62508,45415,19799,49373,26750,32419],
![15590,20940,40232,52921,15867,32454,27176,28616,0,52952,59756,49679,16230,46304,22701,40415,12740,17162,34824,29084,42145,23976,12467,28128,37184,40356,19472,46231,31927,53577,15215,51548],
![12792,18989,43175,45319,55063,59201,37210,11527,0,22638,52570,11880,46695,52387,16801,21646,56284,20075,48501,55966,19241,34722,11588,25282,50566,52736,1123,13986,1624,61406,5928,20702],
![44747,24490,33433,1818,49602,2412,33409,61865,0,53417,56211,51441,2179,928,42221,36129,48188,4371,44305,859,16215,49744,5310,25762,48020,46697,48834,60754,38409,2077,48987,65114],
![50689,24081,59193,53,251,17097,5044,30449,0,28341,43215,64443,46782,25526,45031,30097,54318,80,53874,47111,64847,31764,58686,19243,3449,21604,19649,58571,13559,11766,1117,63808],
![57124,35386,42322,41604,36385,21675,21155,20649,6799,6232,30680,16069,56790,59040,26095,11010,2910,29277,35771,58636,62928,50837,33036,6080,39419,65463,6775,21598,53731,33344,8283,24483],
![44988,36849,45174,50026,22739,60700,41740,8526,0,29731,29484,30785,29842,50810,16862,6303,55827,58493,65116,64324,242,44518,14082,49085,1678,50897,55596,60592,21749,13334,62398,12969],
![55116,38853,12823,6562,27637,23701,34691,42551,0,34816,54434,30466,11382,36700,18706,54665,43629,16242,34988,54085,49896,59553,2597,36157,30281,48245,36777,33906,50944,19968,35130,44622],
![18588,16099,7574,19152,58053,62226,10430,63536,0,16638,8636,32230,25537,55882,65005,36125,26725,26405,57436,63953,47812,11328,42024,16331,53194,1240,54939,26118,16574,39022,53360,430],
![54460,24439,12405,56347,61039,37598,46223,27155,0,64747,6697,47027,13217,5845,60142,56915,13529,47133,5887,33467,30429,24714,2891,2940,36088,28156,4716,56880,6507,31623,34826,48745],
![41806,58422,15830,63221,64104,63366,48936,34810,0,10730,39176,14214,27874,26622,7393,52774,60961,45929,7249,48418,60229,185,38992,50766,13665,38204,10868,45999,38647,26141,8187,45285],
![11637,5796,28044,12769,2400,32815,23555,64852,0,4246,37039,48352,2650,27922,4744,41788,20212,8843,33684,27069,9037,433,40749,23030,64286,12756,37520,21957,51912,55662,32560,26537],
![26444,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21905,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![53814,48998,6152,47135,7316,63052,31211,23965,0,26154,15358,31635,8202,13849,23757,54736,45004,26215,38457,62681,272,33169,51715,44340,4052,63379,35458,43851,14341,9872,42517,31098],
![57475,31780,58069,29434,30553,47663,21456,43465,0,30463,62446,50940,28382,64860,25794,22079,17366,1159,36808,40259,24435,866,17692,30773,8777,19468,63775,38633,3872,59354,20117,25424],
![18212,44593,7843,61791,30287,31538,64982,39032,0,44561,25365,45604,30675,35113,2468,45405,32809,48106,44792,37627,56630,1815,6954,41239,47733,3922,33888,61628,51034,12408,14832,50710],
![64275,44935,9431,46156,35546,44774,5124,6074,0,61064,60206,41434,5129,20363,61280,1477,26877,8135,35890,13771,21554,20689,48873,19808,10830,39590,26663,59958,35208,42639,52159,5412],
![52685,19197,60809,5984,57958,37680,40271,63862,0,18906,54109,56462,9274,48055,44714,24050,37052,37530,30770,45133,27795,14908,30161,26425,17158,40364,10575,41910,26218,34085,24415,4736],
![23330,46382,34269,57035,19003,19900,55714,1272,0,32745,1734,46849,239,7245,51373,19461,41743,15848,15849,17944,23731,37614,5689,57685,34589,845,11239,22701,5329,1875,44371,44944],
![31866,42171,4283,12881,32684,38857,28709,50530,0,44389,10736,15198,22046,19254,14988,65293,63052,44569,23444,49005,6166,4608,43756,51240,20553,16236,4855,53946,31017,56537,54719,35114],
![14779,24329,33189,46326,6254,54921,45666,61079,0,48685,21506,8354,43914,702,30648,18963,13785,30151,9448,19944,43910,9065,24520,15085,33943,24736,19434,42684,27139,59766,51973,57662],
![47623,52198,49296,62377,7698,27326,58143,30929,0,9347,2515,25507,4245,25767,11053,51400,31099,2429,14584,40319,830,41376,62830,21604,22000,12215,15242,33158,48901,57353,39648,26061],
![48422,40789,42655,62948,53727,4895,7741,12226,0,46855,6799,47437,27593,47129,49007,31680,44534,62786,60836,56292,63993,34453,64639,1435,58175,62806,27206,49647,58510,46004,55999,53814],
![7016,34304,31965,36767,55512,12621,10902,16860,0,12418,61312,40160,10091,1691,26674,63830,39899,41169,1806,31439,34811,51360,50952,52425,37773,60409,36723,61018,16311,14864,40007,65305],
![35057,9809,18610,58860,9568,64004,36936,26597,0,49755,36864,37640,19139,38837,49027,21388,40082,17057,4295,53865,2079,59651,64886,31537,20372,52919,20161,2285,33407,42691,17844,22514],
![29233,60825,57541,49132,41376,9455,59414,29341,0,17408,59714,61883,2095,51796,49601,6206,15502,11646,23189,25863,3440,27823,2010,1915,31975,19015,56340,47034,8754,8639,13547,51678],
![20632,41035,25032,28513,7364,1370,62392,53193,0,56151,24193,33767,43704,60081,8617,21923,35450,24839,48446,30122,24969,7981,15987,14757,62667,47296,31691,53222,45609,38471,49513,26998],
![17847,32210,21627,61334,48238,28828,45729,6893,0,38633,36058,11434,42519,35058,33469,16837,15627,51566,39482,26590,26770,50528,55420,41844,14867,61988,12484,12288,1395,29481,40780,65052],
![41562,37879,40371,27176,45775,49915,2087,18310,0,21822,51144,60063,2382,9915,21536,56008,11506,25857,45697,20946,58981,34762,27008,51595,6636,48243,29549,32175,60728,47178,9672,41989]]) i j

attribute [local irreducible] caseIndices caseChunk0 caseChunk1 caseChunk2 caseChunk3
  caseChunk4 caseChunk5 caseChunk6 caseChunk7 caseChunk8

theorem source_index_zero : caseIndices[0]'(by rw [case_indices_size]; decide)=0 := by
  have hfirst : caseChunk0[0]'(by rw [case_chunk0_size]; decide)=0 := by
    unfold caseChunk0
    rfl
  unfold caseIndices
  repeat' rw [Array.getElem_append_left (by
    simp only [Array.size_append,case_chunk0_size,case_chunk1_size,case_chunk2_size,
      case_chunk3_size,case_chunk4_size,case_chunk5_size,case_chunk6_size,case_chunk7_size]
    omega)]
  exact hfirst

theorem source_case_zero : caseCode (0 : Fin 2122)=Shard0.literal0 := by
  unfold caseCode
  change allCode (caseIndices[0]'(by rw [case_indices_size]; decide))=_
  rw [source_index_zero]
  rfl

theorem kernel_case_zero (i j : Fin 32) :
    retainedK (0 : Fin 2122) i j=coefficient (Shard0.literal0 i) j := by
  change coefficient (caseCode 0 i) j=_
  rw [source_case_zero]

def termQ (t : Term) : ℚ := ((t.predecessor+1 : ℕ):ℚ)/(2:ℚ)^t.exponent
def tailQ (ts : List Term) (j : Fin 32) : ℚ :=
  (ts.map (fun t => if t.column=j then termQ t else 0)).sum
def coefficientQ (r : Row) (j : Fin 32) : ℚ :=
  (if r.head.column=j then termQ r.head else 0)+tailQ r.tail j

theorem termQ_return (t : Term) : (termQ t:ℝ)=t.value := by
  simp [termQ,Term.value]

theorem tailQ_return (ts : List Term) (j : Fin 32) : (tailQ ts j:ℝ)=tailCoefficient ts j := by
  induction ts with
  | nil => simp [tailQ,tailCoefficient]
  | cons t ts ih =>
    simp only [tailQ,tailCoefficient,List.map_cons,List.sum_cons,Rat.cast_add] at *
    rw [ih]
    split_ifs <;> simp [termQ_return]

theorem coefficientQ_return (r : Row) (j : Fin 32) : (coefficientQ r j:ℝ)=coefficient r j := by
  simp only [coefficientQ,coefficient,Rat.cast_add,tailQ_return]
  split_ifs <;> simp [termQ_return]

/-- Literal finite arithmetic in the NEW native certificate, no borrowed proof. -/
theorem integer_scale : ∀ i j,
    (integerMatrix i j:ℚ)=(2:ℚ)^57*coefficientQ (Shard0.literal0 i) j := by
  decide +kernel

theorem modular_cast : ∀ i j,(integerMatrix i j:ZMod 65521)=reducedMatrix i j := by
  decide +kernel

theorem inverse_coordinates : ∀ i j,
    (∑ k,inverseMatrix i k*reducedMatrix k j)=if i=j then 1 else 0 := by
  decide +kernel

theorem left_inverse : inverseMatrix*integerMatrix.map (Int.castRingHom (ZMod 65521))=1 := by
  ext i j
  simpa only [Matrix.mul_apply,Matrix.map_apply,Int.coe_castRingHom,
    modular_cast,Matrix.one_apply] using inverse_coordinates i j

/-- The FIRST substantive native bridge: actual current decoded K0, not an
asserted equality of old and new namespace/module declarations. -/
theorem original_scale : InputCode.retainedK 0=
    ((2:ℝ)^57)⁻¹ • integerMatrix.map (Int.castRingHom ℝ) := by
  ext i j
  have h := congrArg (fun q : ℚ => (q:ℝ)) (integer_scale i j)
  have hs : (integerMatrix i j:ℝ)=(2:ℝ)^57*retainedK 0 i j := by
    simpa only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
      coefficientQ_return,← kernel_case_zero] using h
  change retainedK 0 i j=((2:ℝ)^57)⁻¹*(integerMatrix i j:ℝ)
  rw [hs]
  field_simp [pow_ne_zero 57 (by norm_num : (2:ℝ) ≠ 0)]

theorem original_determinant_ne_zero : (InputCode.retainedK 0).det ≠ 0 := by
  letI : Fact (1 < (65521:ℕ)) := ⟨by decide⟩
  rw [original_scale]
  exact QuantumPowerSupport.scaled_real_determinant_ne_zero_of_modular_left_inverse
    integerMatrix 65521 inverseMatrix left_inverse _
    (inv_ne_zero (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)))

theorem original_power_determinant_ne_zero (m : ℕ) : (InputCode.retainedK 0^m).det ≠ 0 :=
  QuantumPowerSupport.determinant_power_ne_zero _ original_determinant_ne_zero m

theorem integer_diagonal_positive : ∀ k,0 < integerMatrix k k := by decide +kernel
theorem integer_off_diagonal_positive : 0 < integerMatrix 0 15 := by decide +kernel

theorem original_diagonal_positive (k : Fin 32) : 0 < InputCode.retainedK 0 k k := by
  rw [original_scale]
  change 0 < ((2:ℝ)^57)⁻¹*(integerMatrix k k:ℝ)
  exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) _))
    (by exact_mod_cast integer_diagonal_positive k)

theorem original_off_diagonal_positive : 0 < InputCode.retainedK 0 0 15 := by
  rw [original_scale]
  change 0 < ((2:ℝ)^57)⁻¹*(integerMatrix 0 15:ℝ)
  exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) _))
    (by exact_mod_cast integer_off_diagonal_positive)

end SixBirdsQGGR.Substrate.TrackAContinuation.NativeKernel

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_22

/- P2137 restore command recursion state from actual outer options. -/
run_cmd do
  modify fun s : Lean.Elab.Command.State =>
    { s with maxRecDepth := Lean.maxRecDepth.get s.scopes.head!.opts }
/- P2137 END 22 TrackANativeKernel -/

/- P2137 BEGIN 23 TrackANativeNormalization source-sha256=9572722f81d4773ce4d065cebff2b9a7784abc3993b0864567c7a2f50b9680ce -/
section P2137_Segment_23

/-! Positive common scales cancel in the genuine square-root chart. All
returns preserve the original normalized RAW kernel powers and real simplex. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.TrackAContinuation.NativeQuantumNormalization
open SixBirdsQGGR.Substrate
abbrev Wire := Fin 32
abbrev Vector := Wire → ℝ

theorem rootChart_positive_scale (w p : Vector) (s c : ℝ) (hc : 0 < c) :
    BornCalculus.rootChart w s (fun i => c*p i) = BornCalculus.rootChart w s p := by
  have hr (i : Wire) : Real.sqrt (c*p i) = Real.sqrt c * Real.sqrt (p i) :=
    Real.sqrt_mul hc.le _
  have hn : (∑ i, w i*Real.sqrt (c*p i)) =
      Real.sqrt c * (∑ i, w i*Real.sqrt (p i)) := by
    simp_rw [hr,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hd : (∑ i, Real.sqrt (c*p i)) = Real.sqrt c * (∑ i, Real.sqrt (p i)) := by
    simp_rw [hr,Finset.mul_sum]
  unfold BornCalculus.rootChart
  rw [hn,hd]
  rw [show (32/s)*(Real.sqrt c*(∑ i,w i*Real.sqrt (p i))) =
    Real.sqrt c*((32/s)*(∑ i,w i*Real.sqrt (p i))) by ring]
  exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr hc).ne'

theorem rootChart_positive_normalization (w p : Vector) (s : ℝ)
    (ht : 0 < ∑ i, p i) :
    BornCalculus.rootChart w s (fun i => p i/(∑ j,p j)) = BornCalculus.rootChart w s p := by
  simpa only [div_eq_mul_inv,mul_comm] using
    rootChart_positive_scale w p s (∑ j,p j)⁻¹ (inv_pos.mpr ht)

theorem rootChart_original_raw_return (w : Vector) (s : ℝ) (K : Retained.Kernel)
    (hK : ∀ i j,0 ≤ K i j) (hR : ∀ i,0 < Retained.rows K i)
    (m : ℕ) (p : BornCalculus.Simplex32) :
    BornCalculus.rootChart w s (Retained.originalDynamics K hK hR m p).val =
      BornCalculus.rootChart w s (Retained.raw (K^m) p.val) := by
  have ht := Retained.total_positive (K^m) (Retained.powers_admissible K hK hR m).2 p
  exact rootChart_positive_normalization w (Retained.raw (K^m) p.val) s ht

def squareMass (A : Vector) : ℝ := ∑ i,(A i)^2
def squarePreparation (A : Vector) (hN : 0 < squareMass A) : BornCalculus.Simplex32 :=
  ⟨fun i => (A i)^2/squareMass A,
    ⟨fun i => div_nonneg (sq_nonneg _) hN.le,by
      rw [←Finset.sum_div]
      exact div_self hN.ne'⟩⟩

theorem amplitude_sum_positive (A : Vector) (hA : ∀ i,0 ≤ A i) (hN : 0 < squareMass A) :
    0 < ∑ i,A i := by
  have hi : ∃ i,0 < A i := by
    by_contra h
    push_neg at h
    have hz (i : Wire) : A i=0 := le_antisymm (h i) (hA i)
    simp [squareMass,hz] at hN
  obtain ⟨i,hi⟩ := hi
  exact Finset.sum_pos' (fun j _ => hA j) ⟨i,Finset.mem_univ i,hi⟩

theorem rootChart_square_preparation (w A : Vector) (s : ℝ)
    (hA : ∀ i,0 ≤ A i) (hN : 0 < squareMass A) :
    BornCalculus.rootChart w s (squarePreparation A hN).val =
      (32/s)*(∑ i,w i*A i)/(∑ i,A i) := by
  have hn := rootChart_positive_normalization w (fun i => (A i)^2) s hN
  change BornCalculus.rootChart w s (fun i => (A i)^2/(∑ j,(A j)^2)) = _
  dsimp only at hn
  rw [hn]
  unfold BornCalculus.rootChart
  simp_rw [Real.sqrt_sq (hA _)]

/-- Finite amplitude cross-products, not probability moments, return exactly
to equality of the true sqrt-chart preparations. This covers either anchor set. -/
theorem initial_chart_of_amplitude_cross (w A B : Vector) (s : ℝ)
    (hA : ∀ i,0 ≤ A i) (hB : ∀ i,0 ≤ B i)
    (hNA : 0 < squareMass A) (hNB : 0 < squareMass B)
    (hcross : (∑ i,w i*A i)*(∑ i,B i) = (∑ i,w i*B i)*(∑ i,A i)) :
    BornCalculus.rootChart w s (squarePreparation A hNA).val =
      BornCalculus.rootChart w s (squarePreparation B hNB).val := by
  rw [rootChart_square_preparation w A s hA hNA,rootChart_square_preparation w B s hB hNB]
  rw [mul_div_assoc,mul_div_assoc]
  exact congrArg (fun r => (32/s)*r)
    ((div_eq_div_iff (amplitude_sum_positive A hA hNA).ne'
      (amplitude_sum_positive B hB hNB).ne').mpr hcross)

def rawSquareFuture (C : Retained.Kernel) (m : ℕ) (A : Vector) (j : Wire) : ℝ :=
  ∑ i,(A i)^2*(C^m) i j

theorem raw_square_preparation (K : Retained.Kernel) (m : ℕ) (A : Vector)
    (hN : 0 < squareMass A) :
    Retained.raw (K^m) (squarePreparation A hN).val =
      fun j => (squareMass A)⁻¹*rawSquareFuture K m A j := by
  funext j
  unfold Retained.raw squarePreparation rawSquareFuture
  simp_rw [div_mul_eq_mul_div]
  rw [←Finset.sum_div]
  ring

theorem original_square_chart_return (w A : Vector) (s : ℝ) (K : Retained.Kernel)
    (hK : ∀ i j,0 ≤ K i j) (hR : ∀ i,0 < Retained.rows K i)
    (m : ℕ) (hN : 0 < squareMass A) :
    BornCalculus.rootChart w s (Retained.originalDynamics K hK hR m (squarePreparation A hN)).val =
      BornCalculus.rootChart w s (rawSquareFuture K m A) := by
  rw [rootChart_original_raw_return,raw_square_preparation]
  exact rootChart_positive_scale w _ s _ (inv_pos.mpr hN)

end SixBirdsQGGR.Substrate.TrackAContinuation.NativeQuantumNormalization

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_23
/- P2137 END 23 TrackANativeNormalization -/

/- P2137 BEGIN 24 TrackANativeFibers source-sha256=34b74896c82cad71a116c86621fdc2be3b6a4e5650f8841707437f60ff105b32 -/
section P2137_Segment_24

namespace SixBirdsQGGR.Substrate.TrackAContinuation.NativeQuantumFibers
open QuantumPositiveFibers

open scoped BigOperators
open QuantumHyperplane
open SixBirdsQGGR.Substrate

noncomputable def retainedThreshold (a : Fin 2122) : ℝ :=
  1/(2*((BornCalculus.Census.censusCase a).raw.D:ℝ))
noncomputable def retainedHyperplane (a : Fin 2122) (i : Fin 32) : ℝ :=
  (InputFamily.frame a).w i-retainedThreshold a

theorem retainedThreshold_return (a : Fin 2122) :
    retainedThreshold a = integerThreshold (BornCalculus.Census.censusCase a).integer := rfl

theorem retainedHyperplane_return (a : Fin 2122) :
    retainedHyperplane a = integerHyperplane (BornCalculus.Census.censusCase a).integer := rfl

/-- Every original retained frame has a constructed generic fibre. All source
integer hypotheses come from the actual checked CertifiedCase fields. -/
theorem retained_generic_threshold (a : Fin 2122) :
    0 < retainedThreshold a ∧
    (∀ i, (InputFamily.frame a).w i ≠ retainedThreshold a) ∧
    (∃ i, retainedThreshold a < (InputFamily.frame a).w i) ∧
    (∃ i, (InputFamily.frame a).w i < retainedThreshold a) := by
  exact ⟨integerThreshold_pos (BornCalculus.Census.censusCase a).integer,
    integerThreshold_generic (BornCalculus.Census.censusCase a).integer⟩

theorem retained_weights_nonconstant (a : Fin 2122) :
    ∃ i j, (InputFamily.frame a).w i ≠ (InputFamily.frame a).w j :=
  integer_weights_nonconstant (BornCalculus.Census.censusCase a).integer

theorem retainedHyperplane_ne_zero (a : Fin 2122) :
    ∀ i, retainedHyperplane a i ≠ 0 := by
  rw [retainedHyperplane_return]
  exact integerHyperplane_ne_zero (BornCalculus.Census.censusCase a).integer

theorem retained_positive_hyperplane_nonempty (a : Fin 2122) :
    ∃ u : Fin 32 → ℝ, (∀ i, 0 < u i) ∧ weighted (retainedHyperplane a) u = 0 := by
  rw [retainedHyperplane_return]
  obtain ⟨hp,hn⟩ := integerHyperplane_signs (BornCalculus.Census.censusCase a).integer
  exact positive_hyperplane_nonempty _ hp hn

/-- The open set is in the same31 real polynomial coordinates as P188, so it
can be supplied directly to the radical-law specialization. No quantum
factorization or radical assertion is supplied as a field. -/
theorem retained_positive_chart_nonempty_open (a : Fin 2122) :
    (∀ i, retainedHyperplane a i ≠ 0) ∧
    (positiveChartSet (n:=31) (retainedHyperplane a)).Nonempty ∧
    IsOpen (positiveChartSet (n:=31) (retainedHyperplane a)) := by
  rw [retainedHyperplane_return]
  exact integer_positive_chart_nonempty_open (BornCalculus.Census.censusCase a).integer

/-- The constructed positive points lie on the actual initial weighted-average fibre. -/
theorem retained_positive_point_initial_fibre (a : Fin 2122) :
    ∃ u : Fin 32 → ℝ, (∀ i, 0 < u i) ∧
      (∑ i, (InputFamily.frame a).w i*u i)/(∑ i, u i) = retainedThreshold a := by
  obtain ⟨u,hu,hH⟩ := retained_positive_hyperplane_nonempty a
  refine ⟨u,hu,?_⟩
  have htotal : 0 < ∑ i, u i :=
    Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  apply (div_eq_iff htotal.ne').mpr
  have hsub : (∑ i, (InputFamily.frame a).w i*u i)-retainedThreshold a*(∑ i,u i)=0 := by
    simpa only [weighted,retainedHyperplane,sub_mul,Finset.sum_sub_distrib,
      Finset.mul_sum] using hH
  linarith

end SixBirdsQGGR.Substrate.TrackAContinuation.NativeQuantumFibers

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_24
/- P2137 END 24 TrackANativeFibers -/

/- P2137 BEGIN 25 TrackANativeQuantum source-sha256=4b35d5acd142257c38c86a4482e91f8116c7b6e43b0ab94d2dbd1c207dd94390 -/
section P2137_Segment_25

namespace SixBirdsQGGR.Substrate.TrackAContinuation.NativeQuantum
open QuantumFiberLaw NativeQuantumFibers

open scoped BigOperators
open QuantumHyperplane QuantumPositiveFibers NativeQuantumNormalization
open SixBirdsQGGR.Substrate

/-- Positive full32 amplitudes produce legal original whole-simplex preparations. -/
theorem positive_squareMass (u : Fin 32 → ℝ) (hu : ∀ i,0 < u i) : 0 < squareMass u :=
  Finset.sum_pos (fun i _ => sq_pos_of_pos (hu i)) Finset.univ_nonempty

/-- Right-action orientation: each literal raw-power output coordinate is its
column diagonal quadratic on the original amplitude vector. -/
theorem rawSquareFuture_eq_diagonal (K : Retained.Kernel) (m : ℕ) (u : Fin 32 → ℝ) :
    rawSquareFuture K m u = fun j => diagonal ((K^m).col j) u := by
  funext j
  unfold rawSquareFuture diagonal
  apply Finset.sum_congr rfl
  intro i _
  change (u i)^2*(K^m) i j=(K^m) i j*(u i)^2
  ring

/-- The exact P176 original-normalization bridge, now returned to futureMean.
The power is the actual raw K^m, never a power of a normalized-row proxy. -/
theorem original_square_chart_futureMean
    (w u : Fin 32 → ℝ) (s : ℝ) (K : Retained.Kernel)
    (hK : ∀ i j,0 ≤ K i j) (hR : ∀ i,0 < Retained.rows K i)
    (m : ℕ) (hN : 0 < squareMass u) :
    BornCalculus.rootChart w s (Retained.originalDynamics K hK hR m (squarePreparation u hN)).val =
      (32/s)*futureMean (n:=31) (K^m) w u := by
  rw [original_square_chart_return,rawSquareFuture_eq_diagonal]
  simp only [BornCalculus.rootChart,futureMean,mul_div_assoc]

/-- Every positive point of the actual selected source hyperplane has the same
initial chart, after its genuine normalized-square preparation. -/
theorem retained_initial_chart_on_hyperplane
    (a : Fin 2122) (u : Fin 32 → ℝ) (hu : ∀ i,0 < u i)
    (hH : weighted (retainedHyperplane a) u=0) :
    BornCalculus.rootChart (InputFamily.frame a).w (InputFamily.frame a).s
      (squarePreparation u (positive_squareMass u hu)).val =
      (32/(InputFamily.frame a).s)*retainedThreshold a := by
  have hsum : 0 < ∑ i,u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  have hweighted : (∑ i,(InputFamily.frame a).w i*u i)=retainedThreshold a*(∑ i,u i) := by
    have hh := hH
    simp only [weighted,retainedHyperplane,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum] at hh
    exact sub_eq_zero.mp hh
  rw [rootChart_square_preparation _ _ _ (fun i => (hu i).le),mul_div_assoc]
  rw [(div_eq_iff hsum.ne').mpr hweighted]

/-- Substantive original-domain nofactor result, conditional only on independently
checkable properties of this actual raw power. The source frame/generic fibre,
PSD/radical laws and original normalization are proved providers, not fields. -/
theorem original_qQ_no_factor_of_power_properties
    (a : Fin 2122) (K : Retained.Kernel)
    (hK : ∀ i j,0 ≤ K i j) (hR : ∀ i,0 < Retained.rows K i) (m : ℕ)
    (hdet : (K^m).det ≠ 0) (hdiag : ∀ j,0 < (K^m) j j)
    (hoff : ∃ i j,i ≠ j ∧ 0 < (K^m) i j) :
    ¬ ∃ g : Set.range (InputFamily.qQ a) → BornCalculus.M2,
      ∀ p : BornCalculus.Simplex32,
        InputFamily.qQ a (Retained.originalDynamics K hK hR m p) =
          g ⟨InputFamily.qQ a p,⟨p,rfl⟩⟩ := by
  rintro ⟨g,hg⟩
  obtain ⟨u0,hu0,hH0⟩ := retained_positive_hyperplane_nonempty a
  let p0 := squarePreparation u0 (positive_squareMass u0 hu0)
  have hM := (Retained.powers_admissible K hK hR m).1
  have hU := (retained_positive_chart_nonempty_open a).2.1
  apply futureMean_not_constant_on_positive_hyperplane (n:=31) (K^m)
    (InputFamily.frame a).w (retainedHyperplane a) (by decide)
    (retainedHyperplane_ne_zero a) (retained_weights_nonconstant a) hM hdet hdiag hoff hU
  refine ⟨futureMean (K^m) (InputFamily.frame a).w u0,?_⟩
  intro u hu hH
  let p := squarePreparation u (positive_squareMass u hu)
  have hinitial : InputFamily.qQ a p=InputFamily.qQ a p0 := by
    change BornCalculus.chartDensity (InputFamily.frame a).s
      (BornCalculus.rootChart (InputFamily.frame a).w (InputFamily.frame a).s p.val) =
      BornCalculus.chartDensity (InputFamily.frame a).s
      (BornCalculus.rootChart (InputFamily.frame a).w (InputFamily.frame a).s p0.val)
    apply congrArg (BornCalculus.chartDensity (InputFamily.frame a).s)
    exact (retained_initial_chart_on_hyperplane a u hu hH).trans
      (retained_initial_chart_on_hyperplane a u0 hu0 hH0).symm
  have hview : (⟨InputFamily.qQ a p,⟨p,rfl⟩⟩ : Set.range (InputFamily.qQ a)) =
      ⟨InputFamily.qQ a p0,⟨p0,rfl⟩⟩ := Subtype.ext hinitial
  have hfuture : InputFamily.qQ a (Retained.originalDynamics K hK hR m p) =
      InputFamily.qQ a (Retained.originalDynamics K hK hR m p0) :=
    (hg p).trans ((congrArg g hview).trans (hg p0).symm)
  have hchart : BornCalculus.rootChart (InputFamily.frame a).w (InputFamily.frame a).s
      (Retained.originalDynamics K hK hR m p).val =
      BornCalculus.rootChart (InputFamily.frame a).w (InputFamily.frame a).s
      (Retained.originalDynamics K hK hR m p0).val :=
    BornCalculus.chartDensity_injective _ (InputFamily.frame a).positive hfuture
  change BornCalculus.rootChart (InputFamily.frame a).w (InputFamily.frame a).s
      (Retained.originalDynamics K hK hR m (squarePreparation u (positive_squareMass u hu))).val =
      BornCalculus.rootChart (InputFamily.frame a).w (InputFamily.frame a).s
      (Retained.originalDynamics K hK hR m (squarePreparation u0 (positive_squareMass u0 hu0))).val at hchart
  rw [original_square_chart_futureMean,original_square_chart_futureMean] at hchart
  exact mul_left_cancel₀ (div_ne_zero (by norm_num : (32:ℝ) ≠ 0)
    (InputFamily.frame a).positive.ne') hchart

/-- The actual retained-kernel specialization. Its remaining hypotheses are
literal raw-power matrix properties, to be populated by P187's independent
finite kernel certificates and universal power laws. -/
theorem retained_qQ_no_factor_of_power_properties
    (a : Fin 2122) (m : ℕ)
    (hdet : (InputCode.retainedK a^m).det ≠ 0)
    (hdiag : ∀ j,0 < (InputCode.retainedK a^m) j j)
    (hoff : ∃ i j,i ≠ j ∧ 0 < (InputCode.retainedK a^m) i j) :
    ¬ ∃ g : Set.range (InputFamily.qQ a) → BornCalculus.M2,
      ∀ p : BornCalculus.Simplex32,
        InputFamily.qQ a (Retained.originalDynamics (InputCode.retainedK a)
          (InputCode.retained_nonnegative a) (InputCode.retained_rows_positive a) m p) =
          g ⟨InputFamily.qQ a p,⟨p,rfl⟩⟩ :=
  original_qQ_no_factor_of_power_properties a (InputCode.retainedK a)
    (InputCode.retained_nonnegative a) (InputCode.retained_rows_positive a) m hdet hdiag hoff

end SixBirdsQGGR.Substrate.TrackAContinuation.NativeQuantum

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_25
/- P2137 END 25 TrackANativeQuantum -/

/- P2137 BEGIN 26 TrackANativeSplits source-sha256=65647080ee18f0f4aba73122c109e39616c734b5c14218f06e937a3abdbc999f -/
section P2137_Segment_26

namespace SixBirdsQGGR.Substrate.TrackAContinuation.NativeQuantum

open SixBirdsQGGR.Substrate

/-- Classical exact existence, not a numerical-coordinate algorithm. The actual
Mathlib factor-through theorem is inspected and used in the contrapositive;
the substantive nofactor result is supplied by OriginalReturn below. -/
theorem exists_fiber_split_of_no_factor_on_range
    {α β γ : Type*} [Nonempty γ] (view : α → β) (read : α → γ)
    (hn : ¬ ∃ g : Set.range view → γ, ∀ x, read x=g ⟨view x,⟨x,rfl⟩⟩) :
    ∃ p q : α, view p=view q ∧ read p ≠ read q := by
  classical
  by_contra hnone
  have hcompat : Function.FactorsThrough read view := by
    intro p q he
    by_contra hne
    exact hnone ⟨p,q,he,hne⟩
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff read).mp hcompat
  apply hn
  exact ⟨fun y => g y.val,fun x => congrFun hg x⟩

/-- Original full-simplex equal-initial/unequal-future pair from the proved raw
power criterion. This is noncomputable exact existence; coordinates are not
claimed to be rational or efficiently generated. -/
theorem retained_qQ_split_of_power_properties
    (a : Fin 2122) (m : ℕ)
    (hdet : (InputCode.retainedK a^m).det ≠ 0)
    (hdiag : ∀ j,0 < (InputCode.retainedK a^m) j j)
    (hoff : ∃ i j,i ≠ j ∧ 0 < (InputCode.retainedK a^m) i j) :
    ∃ p q : BornCalculus.Simplex32, InputFamily.qQ a p=InputFamily.qQ a q ∧
      InputFamily.qQ a (Retained.originalDynamics (InputCode.retainedK a)
        (InputCode.retained_nonnegative a) (InputCode.retained_rows_positive a) m p) ≠
      InputFamily.qQ a (Retained.originalDynamics (InputCode.retainedK a)
        (InputCode.retained_nonnegative a) (InputCode.retained_rows_positive a) m q) :=
  exists_fiber_split_of_no_factor_on_range (InputFamily.qQ a)
    (fun p => InputFamily.qQ a (Retained.originalDynamics (InputCode.retainedK a)
      (InputCode.retained_nonnegative a) (InputCode.retained_rows_positive a) m p))
    (retained_qQ_no_factor_of_power_properties a m hdet hdiag hoff)

theorem case0_all_positive_qQ_no_factor (m : ℕ) :
    ¬ ∃ g : Set.range (InputFamily.qQ 0) → BornCalculus.M2,
      ∀ p : BornCalculus.Simplex32,
        InputFamily.qQ 0 (retainedDynamics 0 (m+1) p)=g ⟨InputFamily.qQ 0 p,⟨p,rfl⟩⟩ := by
  apply retained_qQ_no_factor_of_power_properties 0 (m+1)
  · exact NativeKernel.original_power_determinant_ne_zero (m+1)
  · exact QuantumPowerSupport.diagonal_power_positive (InputCode.retainedK 0)
      (InputCode.retained_nonnegative 0) NativeKernel.original_diagonal_positive (m+1)
  · exact ⟨0,15,by decide,QuantumPowerSupport.positive_entry_persists
      (InputCode.retainedK 0) (InputCode.retained_nonnegative 0)
      NativeKernel.original_diagonal_positive NativeKernel.original_off_diagonal_positive m⟩

/-- NEW native existential theorem; no historical qQ split is imported. -/
theorem case0_all_positive_qQ_split (m : ℕ) :
    ∃ p q : BornCalculus.Simplex32, InputFamily.qQ 0 p=InputFamily.qQ 0 q ∧
      InputFamily.qQ 0 (retainedDynamics 0 (m+1) p) ≠
        InputFamily.qQ 0 (retainedDynamics 0 (m+1) q) :=
  exists_fiber_split_of_no_factor_on_range (InputFamily.qQ 0)
    (fun p => InputFamily.qQ 0 (retainedDynamics 0 (m+1) p))
    (case0_all_positive_qQ_no_factor m)

end SixBirdsQGGR.Substrate.TrackAContinuation.NativeQuantum

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_26
/- P2137 END 26 TrackANativeSplits -/

/- P2137 BEGIN 27 TrackANativeGeometry source-sha256=cf4d6ae2666149ff093427f7e835dc9d35ba83d0ad3ef3970a0bc6ac04448914 -/
section P2137_Segment_27

/-! SOURCE ONLY: port of the inspected P171 support argument, now proving
CURRENT native K0 and full SixBirdsQGGR.Substrate.InputFamily.qG claims without importing any old source wrapper. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.TrackAContinuation.NativeGeometry
open Retained InputFamily InputCode NativeKernel

def ClosedRows (S : Finset (Fin 32)) (K : Kernel) : Prop :=
  ∀ i ∈ S,∀ j,j ∉ S → K i j=0

theorem closed_powers (S : Finset (Fin 32)) (K : Kernel)
    (hc : ClosedRows S K) (m : ℕ) : ClosedRows S (K^m) := by
  induction m with
  | zero =>
    intro i hi j hj
    have hij : i ≠ j := by intro h; exact hj (h ▸ hi)
    simp [Matrix.one_apply,hij]
  | succ m ih =>
    intro i hi j hj
    rw [pow_succ,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ S
    · rw [hc k hk j hj,mul_zero]
    · rw [ih i hi k hk,zero_mul]

def S : Finset (Fin 32) := {0,15}

theorem closed_zero : ClosedRows S (retainedK 0) := by
  intro i hi j hj
  have hi' : i=0 ∨ i=15 := by simpa only [S,Finset.mem_insert,Finset.mem_singleton] using hi
  have hj0 : j ≠ 0 := by intro h; exact hj (by simp [S,h])
  have hj15 : j ≠ 15 := by intro h; exact hj (by simp [S,h])
  rcases hi' with rfl | rfl
  · rw [kernel_case_zero]
    simp [Shard0.literal0,coefficient,tailCoefficient,Ne.symm hj0,Ne.symm hj15]
  · rw [kernel_case_zero]
    simp [Shard0.literal0,coefficient,tailCoefficient,Ne.symm hj0,Ne.symm hj15]

theorem tail_positive_of_member (ts : List Term) (t : Term) (ht : t ∈ ts) :
    0 < tailCoefficient ts t.column := by
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
    simp only [List.mem_cons] at ht
    simp only [tailCoefficient,List.map_cons,List.sum_cons]
    rcases ht with rfl | ht
    · simp only [if_pos rfl]
      exact add_pos_of_pos_of_nonneg (term_positive t) (tail_nonnegative us t.column)
    · apply add_pos_of_nonneg_of_pos _ (ih ht)
      split_ifs
      · exact (term_positive u).le
      · exact le_refl 0

theorem coefficient_positive_of_tail (r : Row) (t : Term) (ht : t ∈ r.tail) :
    0 < coefficient r t.column := by
  unfold coefficient
  apply add_pos_of_nonneg_of_pos _ (tail_positive_of_member r.tail t ht)
  split_ifs
  · exact (term_positive r.head).le
  · exact le_refl 0

theorem edge_zero : 0 < retainedK (0 : Fin 2122) 4 5 := by
  rw [kernel_case_zero]
  exact coefficient_positive_of_tail (Shard0.literal0 4)
    ⟨5,2146335462325256,54⟩ (by simp [Shard0.literal0])

theorem loop_zero : 0 < retainedK (0 : Fin 2122) 5 5 := by
  rw [kernel_case_zero]
  exact coefficient_positive_of_tail (Shard0.literal0 5)
    ⟨5,2810726836784980,54⟩ (by simp [Shard0.literal0])

theorem point_raw (K : Kernel) (i j : Fin 32) :
    raw K (BornCalculus.simplexPoint i).val j=K i j := by
  simp [raw,BornCalculus.simplexPoint]

theorem case0_all_positive_qG_split (m : ℕ) :
    SixBirdsQGGR.Substrate.InputFamily.qG retainedK 0 (BornCalculus.simplexPoint 0)=SixBirdsQGGR.Substrate.InputFamily.qG retainedK 0 (BornCalculus.simplexPoint 4) ∧
    SixBirdsQGGR.Substrate.InputFamily.qG retainedK 0 (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 0)) ≠
      SixBirdsQGGR.Substrate.InputFamily.qG retainedK 0 (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 4)) := by
  have hzero : ∀ j,primaryLens j=(1:Fin 4) → ((retainedK 0)^(m+1)) 0 j=0 := by
    intro j hj
    apply closed_powers S (retainedK 0) closed_zero (m+1) 0 (by simp [S]) j
    intro hm
    have hm' : j=0 ∨ j=15 := by simpa only [S,Finset.mem_insert,Finset.mem_singleton] using hm
    rcases hm' with rfl | rfl <;> norm_num [primaryLens] at hj
  have hmass0 : SixBirdsQGGR.Substrate.InputFamily.measure (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 0)) 1=0 := by
    unfold SixBirdsQGGR.Substrate.InputFamily.measure
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hj
    · change normalized ((retainedK 0)^(m+1)) (BornCalculus.simplexPoint 0).val j=0
      simp only [normalized,point_raw,hzero j hj,zero_div]
    · rfl
  have hp : 0 < ((retainedK 0)^(m+1)) 4 5 :=
    lt_of_lt_of_le (mul_pos edge_zero (pow_pos loop_zero m))
      (QuantumPowerSupport.off_diagonal_power_lower (retainedK 0) (retained_nonnegative 0) m 4 5)
  have hp5 : 0 < (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 4)).val 5 := by
    change 0 < normalized ((retainedK 0)^(m+1)) (BornCalculus.simplexPoint 4).val 5
    rw [normalized,point_raw]
    exact div_pos hp (total_positive _
      (powers_admissible (retainedK 0) (retained_nonnegative 0) (retained_rows_positive 0) (m+1)).2 _)
  have hmass4 : 0 < SixBirdsQGGR.Substrate.InputFamily.measure (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 4)) 1 := by
    apply lt_of_lt_of_le hp5
    have h := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun j => if primaryLens j=(1:Fin 4) then
        (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 4)).val j else 0)
      (fun j _ => by
        change 0 ≤ (if primaryLens j=(1:Fin 4) then
          (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 4)).val j else 0)
        split_ifs
        · exact (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 4)).property.1 j
        · exact le_rfl)
      (Finset.mem_univ (5:Fin 32))
    simpa [primaryLens,SixBirdsQGGR.Substrate.InputFamily.measure] using h
  constructor
  · apply Prod.ext
    · rfl
    · funext x
      change SixBirdsQGGR.Substrate.InputFamily.measure (BornCalculus.simplexPoint 0) x=SixBirdsQGGR.Substrate.InputFamily.measure (BornCalculus.simplexPoint 4) x
      rw [show SixBirdsQGGR.Substrate.InputFamily.measure (BornCalculus.simplexPoint 0) x=
        (if primaryLens 0=x then 1 else 0) from BornCalculus.frame_record_point primaryLens 0 x,
        show SixBirdsQGGR.Substrate.InputFamily.measure (BornCalculus.simplexPoint 4) x=
        (if primaryLens 4=x then 1 else 0) from BornCalculus.frame_record_point primaryLens 4 x]
      rfl
  · intro he
    have he' := congrArg (fun g => g.2 (1:Fin 4)) he
    change SixBirdsQGGR.Substrate.InputFamily.measure (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 0)) 1=
      SixBirdsQGGR.Substrate.InputFamily.measure (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 4)) 1 at he'
    rw [hmass0] at he'
    exact (ne_of_gt hmass4) he'.symm

end SixBirdsQGGR.Substrate.TrackAContinuation.NativeGeometry

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_27
/- P2137 END 27 TrackANativeGeometry -/

/- P2137 BEGIN 28 TrackAParentWitnesses source-sha256=45b98b2592869eb029eea484ccbdeb5989cfcca8857850923f04a413ac469cb6 -/
section P2137_Segment_28

/-!
SOURCE ONLY. The second and third imports are NEW current-native constructions
porting inspected P191 and P171 arguments under fresh declarations. Historical
FamilyReadouts/RetainedAction/ExecutableReturn wrappers are not imported.
This file does not rebuild/copy/alias any provider object. The split quantifier is
forall m exists x y, separately for each parent; it is NOT one pair for all m.
Case0 is a genuine member of the declared 2122-case family, not a substitute
kernel. The full native qQ matrix and labelled metric-measure qG are preserved.
-/
noncomputable section
open scoped ENNReal
namespace SixBirdsQGGR.Substrate.TrackAContinuation
open InputFamily InputCode

def SameController {a : Fin 2122} {d : ℕ} (x y : History a d) : Prop :=
  x.table=y.table ∧ x.phase=y.phase ∧ x.elapsed=y.elapsed ∧ x.schedule=y.schedule

/-- Separate quantum-parent blindness under ONE genuine lawful native letter,
with exactly matching stored program, phase, elapsed time and schedule. -/
theorem quantum_parent_split (m t : ℕ) :
    ∃ x y : History 0 0, SameController x y ∧
      quantum 0 (observe x)=quantum 0 (observe y) ∧
      quantum 0 (observe (step x)) ≠ quantum 0 (observe (step y)) := by
  obtain ⟨p,q,he,hn⟩ := NativeQuantum.case0_all_positive_qQ_split m
  refine ⟨«initialize» 0 0 (fun _ => m+1) 0 t p,
    «initialize» 0 0 (fun _ => m+1) 0 t q,⟨rfl,rfl,rfl,rfl⟩,he,?_⟩
  simpa only [quantum,observe,step,«initialize»,retainedDynamics] using hn

/-- Separate geometry-parent blindness. These are the actual boundary
preparations delta0 and delta4; no interior-only condition is introduced. -/
theorem geometry_parent_split (m t : ℕ) :
    ∃ x y : History 0 0, SameController x y ∧
      geometry 0 (observe x)=geometry 0 (observe y) ∧
      geometry 0 (observe (step x)) ≠ geometry 0 (observe (step y)) := by
  obtain ⟨he,hn⟩ := NativeGeometry.case0_all_positive_qG_split m
  refine ⟨«initialize» 0 0 (fun _ => m+1) 0 t (BornCalculus.simplexPoint 0),
    «initialize» 0 0 (fun _ => m+1) 0 t (BornCalculus.simplexPoint 4),
    ⟨rfl,rfl,rfl,rfl⟩,he,?_⟩
  simpa only [geometry,observe,step,«initialize»,retainedDynamics] using hn

/-- A split kills EVERY reached-image factor, without assumptions on its
linearity, continuity, computability, positivity, or efficient realization. -/
theorem no_range_factor_of_split {α β : Type*} (q : α → β) (T : α → α)
    (x y : α) (he : q x=q y) (hn : q (T x) ≠ q (T y)) :
    ¬ ∃ F : Set.range q → β, ∀ z,q (T z)=F ⟨q z,⟨z,rfl⟩⟩ := by
  rintro ⟨F,hF⟩
  apply hn
  have hview : (⟨q x,⟨x,rfl⟩⟩ : Set.range q)=⟨q y,⟨y,rfl⟩⟩ := Subtype.ext he
  exact (hF x).trans ((congrArg F hview).trans (hF y).symm)

theorem quantum_parent_has_no_coarse_step :
    ¬ ∃ F : Set.range (fun x : History 0 0 => quantum 0 (observe x)) → BornCalculus.M2,
      ∀ x : History 0 0, quantum 0 (observe (step x))=
        F ⟨quantum 0 (observe x),⟨x,rfl⟩⟩ := by
  obtain ⟨x,y,_,he,hn⟩ := quantum_parent_split 0 0
  exact no_range_factor_of_split (fun x : History 0 0 => quantum 0 (observe x)) step x y he hn

theorem geometry_parent_has_no_coarse_step :
    ¬ ∃ F : Set.range (fun x : History 0 0 => geometry 0 (observe x)) →
        ((Fin 4 → Fin 4 → ℝ≥0∞) × (Fin 4 → ℝ)),
      ∀ x : History 0 0, geometry 0 (observe (step x))=
        F ⟨geometry 0 (observe x),⟨x,rfl⟩⟩ := by
  obtain ⟨x,y,_,he,hn⟩ := geometry_parent_split 0 0
  exact no_range_factor_of_split (fun x : History 0 0 => geometry 0 (observe x)) step x y he hn

/-- A real native update moves at least one geometry point. This is derived
from the independent original qG split, not stipulated in a controller. -/
theorem actual_geometry_motion (m : ℕ) :
    ∃ p : Preparation, InputFamily.qG retainedK 0 (retainedDynamics 0 (m+1) p) ≠
      InputFamily.qG retainedK 0 p := by
  obtain ⟨he,hn⟩ := NativeGeometry.case0_all_positive_qG_split m
  by_cases h0 : InputFamily.qG retainedK 0 (retainedDynamics 0 (m+1) (BornCalculus.simplexPoint 0)) =
      InputFamily.qG retainedK 0 (BornCalculus.simplexPoint 0)
  · refine ⟨BornCalculus.simplexPoint 4,?_⟩
    intro h4
    exact hn (h0.trans (he.trans h4.symm))
  · exact ⟨BornCalculus.simplexPoint 0,h0⟩

def twoPhaseTable (m : ℕ) (p : Fin 2) : ℕ := if p=0 then 0 else m+1

/-- Erasing just the stored phase loses prediction of the actual full geometry
parent, even when preparation, table, elapsed time and schedule all agree.
The retained transition therefore repairs a substantive missing clock input. -/
theorem phase_erasure_fails (m t : ℕ) :
    ∃ x y : History 0 1, x.point=y.point ∧ x.table=y.table ∧
      x.elapsed=y.elapsed ∧ x.schedule=y.schedule ∧
      geometry 0 (observe (step x)) ≠ geometry 0 (observe (step y)) := by
  obtain ⟨p,hp⟩ := actual_geometry_motion m
  refine ⟨«initialize» 0 1 (twoPhaseTable m) 0 t p,
    «initialize» 0 1 (twoPhaseTable m) 1 t p,rfl,rfl,rfl,rfl,?_⟩
  simpa [geometry,observe,step,«initialize»,twoPhaseTable,retainedDynamics_zero] using hp.symm

end SixBirdsQGGR.Substrate.TrackAContinuation

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_28
/- P2137 END 28 TrackAParentWitnesses -/

/- P2137 BEGIN 29 CompleteEventMass source-sha256=2118f0a25345bd772a4b04499f781a446594402996db470c1c00a37ecabf11b7 -/
section P2137_Segment_29

/-! SOURCE ONLY: a complete classical event instrument over the ACTUAL native
32-wire kernels. No row normalization, target axiom, TP field, or quantum
preparation arrow is an input. Public reports are (power, success/failure).
The private wire transitions are summed, never made public Kraus labels. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass
open SixBirdsQGGR.Substrate
open Retained InputCode

abbrev Vector := Fin 32 → ℝ
def mass (x : Vector) : ℝ := ∑ i, x i

/-- One common scale for every row of one FIXED native case. -/
def scale (a : Fin 2122) : ℝ := 1 + ∑ i, rows (retainedK a) i

theorem scale_positive (a : Fin 2122) : 0 < scale a := by
  have h : 0 ≤ ∑ i, rows (retainedK a) i :=
    Finset.sum_nonneg (fun i _ => (retained_rows_positive a i).le)
  unfold scale
  linarith

theorem row_lt_scale (a : Fin 2122) (i : Fin 32) :
    rows (retainedK a) i < scale a := by
  have h := Finset.single_le_sum
    (fun j (_ : j ∈ Finset.univ) => (retained_rows_positive a j).le)
    (Finset.mem_univ i)
  unfold scale
  linarith

def subKernel (a : Fin 2122) : Kernel := fun i j => retainedK a i j / scale a

theorem subKernel_lawful (a : Fin 2122) (i : Fin 32) :
    (∀ j, 0 ≤ subKernel a i j) ∧ rows (subKernel a) i < 1 := by
  refine ⟨fun j => div_nonneg (retained_nonnegative a i j) (scale_positive a).le, ?_⟩
  change (∑ j, retainedK a i j / scale a) < 1
  rw [← Finset.sum_div]
  exact (div_lt_one (scale_positive a)).mpr (row_lt_scale a i)

/-- The one-step success subchannel. Complementary probability is failure. -/
def oneSuccess (a : Fin 2122) (x : Vector) : Vector :=
  fun j => raw (retainedK a) x j / scale a

theorem oneSuccess_subKernel (a : Fin 2122) (x : Vector) :
    oneSuccess a x = raw (subKernel a) x := by
  funext j
  unfold oneSuccess raw subKernel
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_div_assoc _ _ _

theorem oneSuccess_nonnegative (a : Fin 2122) (x : Vector)
    (hx : ∀ i, 0 ≤ x i) : ∀ j, 0 ≤ oneSuccess a x j := by
  intro j
  exact div_nonneg (raw_nonnegative _ (retained_nonnegative a) x hx j)
    (scale_positive a).le

theorem oneSuccess_contracts (a : Fin 2122) (x : Vector)
    (hx : ∀ i, 0 ≤ x i) : mass (oneSuccess a x) ≤ mass x := by
  change (∑ j, raw (retainedK a) x j / scale a) ≤ mass x
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (scale_positive a)).mpr
  change total (retainedK a) x ≤ mass x * scale a
  rw [total_row_formula]
  unfold mass
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (row_lt_scale a i).le (hx i))

/-- Iteration of the same genuine subchannel; m=0 is the identity success map.
The completed nonselective 33-state channel is identity at m=0. A zero-power
recorded tick still appends reports/time/schedule; previously failed atoms
report false with their prior mass. -/
noncomputable def survive (a : Fin 2122) : ℕ → Vector → Vector
  | 0, x => x
  | m+1, x => oneSuccess a (survive a m x)

theorem survive_lawful (a : Fin 2122) (m : ℕ) (x : Vector)
    (hx : ∀ i, 0 ≤ x i) :
    (∀ j, 0 ≤ survive a m x j) ∧ mass (survive a m x) ≤ mass x := by
  induction m with
  | zero => exact ⟨hx, le_rfl⟩
  | succ m ih =>
    exact ⟨oneSuccess_nonnegative a _ ih.1,
      (oneSuccess_contracts a _ ih.1).trans ih.2⟩

theorem survive_add (a : Fin 2122) (m n : ℕ) (x : Vector) :
    survive a (m+n) x = survive a n (survive a m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (oneSuccess a) ih

/-- Exact unnormalized survival vector, not a probability-diagonal proxy. -/
theorem survive_raw_power (a : Fin 2122) (m : ℕ) (x : Vector) :
    survive a m x = fun j => raw (retainedK a ^ m) x j / scale a ^ m := by
  induction m with
  | zero =>
    funext j
    simp [survive, raw, Matrix.one_apply]
  | succ m ih =>
    funext j
    change raw (retainedK a) (survive a m x) j / scale a = _
    rw [ih, raw_div, ← raw_mul, div_div, pow_succ, pow_succ]

theorem survive_mass (a : Fin 2122) (m : ℕ) (x : Vector) :
    mass (survive a m x) = total (retainedK a ^ m) x / scale a ^ m := by
  rw [survive_raw_power]
  exact (Finset.sum_div _ _ _).symm

/-- Positive even on boundary preparations, for every finite exponent. -/
theorem survive_mass_positive (a : Fin 2122) (m : ℕ) (p : Preparation) :
    0 < mass (survive a m p.val) := by
  rw [survive_mass]
  exact div_pos
    (total_positive _ (powers_admissible _ (retained_nonnegative a)
      (retained_rows_positive a) m).2 p)
    (pow_pos (scale_positive a) m)

/-- The actual finite 32+1 channel. None is the absorbing failure wire. The
macro report is success exactly on the Some outputs; intermediate wire labels
remain private. At m=0 the nonselective 33-state channel is identity: initially
alive input has zero NEW failure probability, while previously failed input
still reports false with its prior mass. A recorded tick still appends its
report and advances time/schedule. -/
def completeChannel (a : Fin 2122) (m : ℕ) :
    Matrix (Option (Fin 32)) (Option (Fin 32)) ℝ
  | none, none => 1
  | none, some _ => 0
  | some i, none => 1 - mass (survive a m (BornCalculus.simplexPoint i).val)
  | some i, some j => survive a m (BornCalculus.simplexPoint i).val j

theorem completeChannel_stochastic (a : Fin 2122) (m : ℕ) :
    GeoSBT.IsStochastic (completeChannel a m) := by
  intro i
  cases i with
  | none =>
    constructor
    · intro j; cases j <;> norm_num [completeChannel]
    · simp [Fintype.sum_option,completeChannel]
  | some i =>
    have h := survive_lawful a m (BornCalculus.simplexPoint i).val
      (BornCalculus.simplexPoint i).property.1
    have hm : mass (BornCalculus.simplexPoint i).val = 1 :=
      (BornCalculus.simplexPoint i).property.2
    constructor
    · intro j
      cases j with
      | none => change 0 ≤ 1 - mass (survive a m (BornCalculus.simplexPoint i).val); linarith [h.2]
      | some j => exact h.1 j
    · rw [Fintype.sum_option]
      change 1 - mass (survive a m (BornCalculus.simplexPoint i).val) +
        mass (survive a m (BornCalculus.simplexPoint i).val) = 1
      ring

theorem completeChannel_native_entries (a : Fin 2122) (m : ℕ) (i j : Fin 32) :
    completeChannel a m (some i) (some j) = (retainedK a ^ m) i j / scale a ^ m := by
  change survive a m (BornCalculus.simplexPoint i).val j = _
  rw [survive_raw_power]
  simp [raw,BornCalculus.simplexPoint]

/-- Thus the success block is K/c at one primitive call, not the row proxy. -/
theorem completeChannel_primitive_success (a : Fin 2122) (i j : Fin 32) :
    completeChannel a 1 (some i) (some j) = subKernel a i j := by
  rw [completeChannel_native_entries]
  simp [subKernel]

/-- On arbitrary real input weights, the completed channel's entire success
block equals the ledger's alive vector. Distribution/positivity is not needed
for this linear identity. -/
theorem completeChannel_success_output (a : Fin 2122) (m : ℕ) (x : Vector) (j : Fin 32) :
    (∑ i, x i * completeChannel a m (some i) (some j)) = survive a m x j := by
  rw [survive_raw_power]
  simp_rw [completeChannel_native_entries]
  simp only [← mul_div_assoc]
  exact (Finset.sum_div _ _ _).symm

theorem completeChannel_mul_success (a : Fin 2122) (m n : ℕ) (i j : Fin 32) :
    (completeChannel a m * completeChannel a n) (some i) (some j) =
      completeChannel a (m+n) (some i) (some j) := by
  rw [Matrix.mul_apply,Fintype.sum_option]
  change completeChannel a m (some i) none * 0 +
    (∑ k, survive a m (BornCalculus.simplexPoint i).val k *
      completeChannel a n (some k) (some j)) =
    survive a (m+n) (BornCalculus.simplexPoint i).val j
  rw [mul_zero,zero_add,completeChannel_success_output,survive_add]

/-- Even the nonselective completed channels are generated by ONE primitive;
the full recorded ledger additionally retains the chosen macro segmentation. -/
theorem completeChannel_add (a : Fin 2122) (m n : ℕ) :
    completeChannel a (m+n) = completeChannel a m * completeChannel a n := by
  funext i j
  cases i with
  | none =>
    rw [Matrix.mul_apply,Fintype.sum_option]
    cases j <;> simp [completeChannel]
  | some i =>
    cases j with
    | some j => exact (completeChannel_mul_success a m n i j).symm
    | none =>
      have hp := (GeoSBT.stochastic_mul _ _ (completeChannel_stochastic a m)
        (completeChannel_stochastic a n) (some i)).2
      have hq := (completeChannel_stochastic a (m+n) (some i)).2
      rw [Fintype.sum_option] at hp hq
      have hs : (∑ k, (completeChannel a m * completeChannel a n) (some i) (some k)) =
          ∑ k, completeChannel a (m+n) (some i) (some k) :=
        Finset.sum_congr rfl (fun k _ => completeChannel_mul_success a m n i k)
      linarith

theorem completeChannel_zero (a : Fin 2122) : completeChannel a 0 = 1 := by
  funext i j
  cases i <;> cases j <;>
    simp [completeChannel,survive,mass,BornCalculus.simplexPoint,Matrix.one_apply,eq_comm]

theorem completeChannel_power (a : Fin 2122) (m : ℕ) :
    completeChannel a m = completeChannel a 1 ^ m := by
  induction m with
  | zero => simpa only [pow_zero] using completeChannel_zero a
  | succ m ih => rw [completeChannel_add a m 1,ih,pow_succ]

def condition (x : Vector) (hx : ∀ i, 0 ≤ x i) (hm : 0 < mass x) : Preparation :=
  ⟨fun i => x i / mass x, ⟨fun i => div_nonneg (hx i) hm.le, by
    rw [← Finset.sum_div]
    exact div_self hm.ne'⟩⟩

def successPreparation (a : Fin 2122) (m : ℕ) (p : Preparation) : Preparation :=
  condition (survive a m p.val) (survive_lawful a m p.val p.property.1).1
    (survive_mass_positive a m p)

/-- Exact return to N(p K^m), with normalization performed AFTER the raw power. -/
theorem conditional_native_return (a : Fin 2122) (m : ℕ) (p : Preparation) :
    successPreparation a m p = retainedDynamics a m p := by
  apply Subtype.ext
  funext j
  change survive a m p.val j / mass (survive a m p.val) =
    raw (retainedK a ^ m) p.val j / total (retainedK a ^ m) p.val
  rw [survive_mass, survive_raw_power]
  have hc := (pow_pos (scale_positive a) m).ne'
  have ht := (total_positive _ (powers_admissible _ (retained_nonnegative a)
    (retained_rows_positive a) m).2 p).ne'
  field_simp [hc, ht]

def surviveWord (a : Fin 2122) : List ℕ → Vector → Vector :=
  fun u x => u.foldl (fun y m => survive a m y) x

theorem surviveWord_append (a : Fin 2122) (u v : List ℕ) (x : Vector) :
    surviveWord a (u++v) x = surviveWord a v (surviveWord a u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons m u ih => exact ih (survive a m x)

theorem surviveWord_sum (a : Fin 2122) (u : List ℕ) (x : Vector) :
    surviveWord a u x = survive a u.sum x := by
  induction u generalizing x with
  | nil => rfl
  | cons m u ih =>
    change surviveWord a u (survive a m x) = survive a (m+u.sum) x
    rw [ih, survive_add]

/-- Both raw event mass and the full native preparation return for ALL words. -/
theorem allword_success_return (a : Fin 2122) (u : List ℕ) (p : Preparation) :
    surviveWord a u p.val =
      (fun j => raw (retainedK a ^ u.sum) p.val j / scale a ^ u.sum) ∧
    0 < mass (surviveWord a u p.val) ∧
    successPreparation a u.sum p = runWord a u p := by
  rw [surviveWord_sum]
  exact ⟨survive_raw_power a u.sum p.val, survive_mass_positive a u.sum p,
    (conditional_native_return a u.sum p).trans (run_word_original_power a u p).symm⟩

/-- The complete output alphabet is PUBLIC and distinct from private wires. -/
structure Report where
  power : ℕ
  success : Bool
  deriving DecidableEq

/-- A branch retains its entire public macro history and its full subnormalized
alive vector. The absorbing failure wire is a single additional private state. -/
structure Atom where
  reports : List Report
  alive : Vector
  failed : ℝ

def atomMass (b : Atom) : ℝ := mass b.alive + b.failed
def Atom.Lawful (b : Atom) : Prop := (∀ i, 0 ≤ b.alive i) ∧ 0 ≤ b.failed

/-- Success cannot revive the failure wire. A failure report includes prior
failure mass, so the public history of an absorbed branch continues explicitly. -/
def outcome (a : Fin 2122) (m : ℕ) (b : Atom) (s : Bool) : Atom :=
  if s then ⟨b.reports ++ [⟨m,true⟩], survive a m b.alive, 0⟩
  else ⟨b.reports ++ [⟨m,false⟩], fun _ => 0,
    atomMass b - mass (survive a m b.alive)⟩

theorem outcome_lawful (a : Fin 2122) (m : ℕ) (b : Atom)
    (hb : b.Lawful) (s : Bool) : (outcome a m b s).Lawful := by
  cases s with
  | false =>
    refine ⟨fun _ => le_rfl, ?_⟩
    have h := (survive_lawful a m b.alive hb.1).2
    change 0 ≤ mass b.alive + b.failed - mass (survive a m b.alive)
    linarith [hb.2]
  | true => exact ⟨(survive_lawful a m b.alive hb.1).1, le_rfl⟩

theorem outcome_conservation (a : Fin 2122) (m : ℕ) (b : Atom) :
    atomMass (outcome a m b true) + atomMass (outcome a m b false) = atomMass b := by
  simp [outcome, atomMass, mass]
  <;> ring

abbrev Ledger := List Atom
def ledgerMass (L : Ledger) : ℝ := (L.map atomMass).sum
def Ledger.Lawful (L : Ledger) : Prop := ∀ b ∈ L, b.Lawful

/-- Both outcomes, including zero-mass outcomes, remain in the ledger. -/
def ledgerStep (a : Fin 2122) (m : ℕ) (L : Ledger) : Ledger :=
  L.flatMap (fun b => [outcome a m b true, outcome a m b false])

theorem ledgerStep_conservation (a : Fin 2122) (m : ℕ) (L : Ledger) :
    ledgerMass (ledgerStep a m L) = ledgerMass L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change atomMass (outcome a m b true) +
      (atomMass (outcome a m b false) + ledgerMass (ledgerStep a m L)) =
      atomMass b + ledgerMass L
    rw [← add_assoc, outcome_conservation, ih]

theorem ledgerStep_lawful (a : Fin 2122) (m : ℕ) (L : Ledger)
    (hL : L.Lawful) : (ledgerStep a m L).Lawful := by
  intro b hb
  obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp hb
  have h : b = outcome a m c true ∨ b = outcome a m c false := by
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using hb
  rcases h with rfl | rfl
  · exact outcome_lawful a m c (hL c hc) true
  · exact outcome_lawful a m c (hL c hc) false

def initialAtom (p : Preparation) : Atom := ⟨[],p.val,0⟩
def initialLedger (p : Preparation) : Ledger := [initialAtom p]

theorem initial_lawful (p : Preparation) :
    (initialLedger p).Lawful ∧ ledgerMass (initialLedger p) = 1 := by
  constructor
  · intro b hb
    have he : b = initialAtom p := by simpa [initialLedger] using hb
    subst b
    exact ⟨p.property.1,le_rfl⟩
  · simpa [initialLedger, initialAtom, ledgerMass, atomMass, mass] using p.property.2

noncomputable def ledgerWord (a : Fin 2122) : List ℕ → Ledger → Ledger
  | [], L => L
  | m::u, L => ledgerWord a u (ledgerStep a m L)

theorem ledgerWord_append (a : Fin 2122) (u v : List ℕ) (L : Ledger) :
    ledgerWord a (u++v) L = ledgerWord a v (ledgerWord a u L) := by
  induction u generalizing L with
  | nil => rfl
  | cons m u ih => exact ih (ledgerStep a m L)

theorem ledgerWord_lawful (a : Fin 2122) (u : List ℕ) (L : Ledger)
    (hL : L.Lawful) :
    (ledgerWord a u L).Lawful ∧ ledgerMass (ledgerWord a u L) = ledgerMass L := by
  induction u generalizing L with
  | nil => exact ⟨hL,rfl⟩
  | cons m u ih =>
    obtain ⟨hl,hm⟩ := ih (ledgerStep a m L) (ledgerStep_lawful a m L hL)
    exact ⟨hl,hm.trans (ledgerStep_conservation a m L)⟩

/-- Selected public histories are executed by their report bits; no erasure. -/
noncomputable def selected (a : Fin 2122) : List Report → Atom → Atom
  | [], b => b
  | r::u, b => selected a u (outcome a r.power b r.success)

theorem selected_append (a : Fin 2122) (u v : List Report) (b : Atom) :
    selected a (u++v) b = selected a v (selected a u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons r u ih => exact ih (outcome a r.power b r.success)

theorem selected_reports (a : Fin 2122) (u : List Report) (b : Atom) :
    (selected a u b).reports = b.reports ++ u := by
  induction u generalizing b with
  | nil => simp [selected]
  | cons r u ih =>
    rw [selected,ih]
    cases r with
    | mk m s => cases s <;> simp [outcome,List.append_assoc]

/-- Every selected public branch is actually present in the complete ledger. -/
theorem selected_mem_ledgerWord (a : Fin 2122) (u : List Report) (L : Ledger)
    (b : Atom) (hb : b ∈ L) :
    selected a u b ∈ ledgerWord a (u.map Report.power) L := by
  induction u generalizing b L with
  | nil => exact hb
  | cons r u ih =>
    apply ih (L := ledgerStep a r.power L) (b := outcome a r.power b r.success)
    apply List.mem_flatMap.mpr
    refine ⟨b,hb,?_⟩
    cases r.success <;> simp

/-- Distinct complete public histories cannot be identified by the retained
ledger atoms, even if they happen to have identical scalar total mass. -/
theorem different_histories_retained (a : Fin 2122) (u v : List Report) (b : Atom)
    (huv : u ≠ v) : (selected a u b).reports ≠ (selected a v b).reports := by
  rw [selected_reports,selected_reports]
  exact fun h => huv (List.append_cancel_left h)

def successReports (u : List ℕ) : List Report := u.map (fun m => ⟨m,true⟩)

theorem selected_success_alive (a : Fin 2122) (u : List ℕ) (b : Atom) :
    (selected a (successReports u) b).alive = surviveWord a u b.alive := by
  induction u generalizing b with
  | nil => rfl
  | cons m u ih =>
    change (selected a (successReports u) (outcome a m b true)).alive = _
    rw [ih]
    rfl

/-- No positive survival mass is lost by storing the complete history ledger. -/
theorem complete_ledger_has_native_success (a : Fin 2122) (u : List ℕ) (p : Preparation) :
    ∃ b ∈ ledgerWord a u (initialLedger p),
      b.reports = successReports u ∧
      b.alive = (fun j => raw (retainedK a ^ u.sum) p.val j / scale a ^ u.sum) ∧
      0 < mass b.alive := by
  refine ⟨selected a (successReports u) (initialAtom p), ?_, ?_, ?_, ?_⟩
  · have h := selected_mem_ledgerWord a (successReports u) (initialLedger p)
      (initialAtom p) (by simp [initialLedger])
    have hpowers : (successReports u).map Report.power = u := by
      change (u.map (fun m => (⟨m,true⟩ : Report))).map Report.power = u
      rw [List.map_map]
      change u.map (fun m => m) = u
      exact List.map_id' u
    rw [hpowers] at h
    exact h
  · simpa [initialAtom] using selected_reports a (successReports u) (initialAtom p)
  · rw [selected_success_alive]
    exact (allword_success_return a u p).1
  · rw [selected_success_alive]
    exact (allword_success_return a u p).2.1

end SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_29
/- P2137 END 29 CompleteEventMass -/

/- P2137 BEGIN 30 EventMassController source-sha256=c30e1841ae2312ef6425e68b6b271630be5f37031ae09d995c1f97f67b3131be -/
section P2137_Segment_30

/-! SOURCE ONLY: homogeneous COMPLETE-ledger evolution with the literal stored
program/phase/time/schedule. Neither normalization nor ledger conservation is a
field. Both follow from the constructed finite primitive instrument. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass
open SixBirdsQGGR.Substrate

structure View (d : ℕ) where
  ledger : Ledger
  table : Fin (d+1) → ℕ
  phase : Fin (d+1)
  elapsed : ℕ
  schedule : List ℕ

def «initialize» (d : ℕ) (table : Fin (d+1) → ℕ) (phase : Fin (d+1))
    (elapsed : ℕ) (p : Preparation) : View d :=
  ⟨initialLedger p,table,phase,elapsed,[]⟩

def step (a : Fin 2122) {d : ℕ} (v : View d) : View d :=
  ⟨ledgerStep a (v.table v.phase) v.ledger,v.table,phaseNext v.phase,
    v.elapsed+1,v.schedule++[v.table v.phase]⟩

noncomputable def run (a : Fin 2122) {d : ℕ} : ℕ → View d → View d
  | 0, v => v
  | n+1, v => step a (run a n v)

theorem run_add (a : Fin 2122) {d : ℕ} (n k : ℕ) (v : View d) :
    run a (n+k) v = run a k (run a n v) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step a) ih

theorem run_lawful (a : Fin 2122) {d : ℕ} (n : ℕ) (v : View d)
    (hv : v.ledger.Lawful) :
    (run a n v).ledger.Lawful ∧ ledgerMass (run a n v).ledger = ledgerMass v.ledger := by
  induction n with
  | zero => exact ⟨hv,rfl⟩
  | succ n ih =>
    exact ⟨ledgerStep_lawful a _ _ ih.1,
      (ledgerStep_conservation a _ _).trans ih.2⟩

/-- This is full probability conservation over ALL public histories. -/
theorem initialized_run_complete (a : Fin 2122) (d : ℕ)
    (table : Fin (d+1) → ℕ) (phase : Fin (d+1)) (t n : ℕ) (p : Preparation) :
    (run a n («initialize» d table phase t p)).ledger.Lawful ∧
      ledgerMass (run a n («initialize» d table phase t p)).ledger = 1 := by
  obtain ⟨hl,hm⟩ := run_lawful a n («initialize» d table phase t p) (initial_lawful p).1
  exact ⟨hl,hm.trans (initial_lawful p).2⟩

theorem run_table (a : Fin 2122) {d : ℕ} (n : ℕ) (v : View d) :
    (run a n v).table = v.table := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem run_elapsed (a : Fin 2122) {d : ℕ} (n : ℕ) (v : View d) :
    (run a n v).elapsed = v.elapsed+n := by
  induction n with
  | zero => rfl
  | succ n ih => change (run a n v).elapsed+1 = v.elapsed+(n+1); omega

noncomputable def emitted (a : Fin 2122) {d : ℕ} : ℕ → View d → List ℕ
  | 0, _ => []
  | n+1, v => emitted a n v ++ [(run a n v).table (run a n v).phase]

/-- The exact event law depends on the chronological word, not merely its sum. -/
theorem run_ledger_word (a : Fin 2122) {d : ℕ} (n : ℕ) (v : View d) :
    (run a n v).ledger = ledgerWord a (emitted a n v) v.ledger := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ledgerStep a ((run a n v).table (run a n v).phase) (run a n v).ledger = _
    rw [emitted,ledgerWord_append]
    change ledgerStep a ((run a n v).table (run a n v).phase) (run a n v).ledger =
      ledgerStep a ((run a n v).table (run a n v).phase)
        (ledgerWord a (emitted a n v) v.ledger)
    exact congrArg (ledgerStep a ((run a n v).table (run a n v).phase)) ih

theorem run_schedule (a : Fin 2122) {d : ℕ} (n : ℕ) (v : View d) :
    (run a n v).schedule = v.schedule ++ emitted a n v := by
  induction n with
  | zero => simp [run,emitted]
  | succ n ih =>
    change (run a n v).schedule ++ [(run a n v).table (run a n v).phase] = _
    rw [ih,emitted,List.append_assoc]

def initializeWord (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) : View u.length :=
  «initialize» u.length (wordTable u) 0 t p

theorem word_phase_prefix (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation)
    (n : ℕ) (hn : n ≤ u.length) :
    (run a n (initializeWord a u t p)).phase.val = n := by
  revert hn
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    change ((run a n (initializeWord a u t p)).phase.val+1) % (u.length+1) = n+1
    rw [ih (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

theorem word_instruction_prefix (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation)
    (n : ℕ) (hn : n < u.length) :
    (run a n (initializeWord a u t p)).table (run a n (initializeWord a u t p)).phase = u[n] := by
  rw [run_table]
  change u.getD (run a n (initializeWord a u t p)).phase.val 0 = u[n]
  rw [word_phase_prefix a u t p n hn.le]
  simp [List.getElem?_eq_getElem hn]

theorem word_emitted_prefix (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation)
    (n : ℕ) (hn : n ≤ u.length) :
    emitted a n (initializeWord a u t p) = u.take n := by
  revert hn
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [emitted,ih (by omega),word_instruction_prefix a u t p n (by omega)]
    exact List.take_append_getElem (by omega)

/-- Every finite native word is realized by ONE time-homogeneous stored-program
map, retaining the full complete law and every public failure history. -/
theorem every_word_complete_return (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    (run a u.length (initializeWord a u t p)).ledger = ledgerWord a u (initialLedger p) ∧
    (run a u.length (initializeWord a u t p)).schedule = u ∧
    (run a u.length (initializeWord a u t p)).elapsed = t+u.length ∧
    ledgerMass (run a u.length (initializeWord a u t p)).ledger = 1 := by
  have he : emitted a u.length (initializeWord a u t p) = u := by
    simpa using word_emitted_prefix a u t p u.length le_rfl
  refine ⟨?_,?_,run_elapsed a u.length _,?_⟩
  · rw [run_ledger_word,he]
    rfl
  · rw [run_schedule,he]
    rfl
  · exact (initialized_run_complete a u.length (wordTable u) 0 t u.length p).2

/-- Initial event/mass/controller data agree for any two preparations. This is
the data required when lifting separate qQ or qG split pairs. The full alive
preparation itself need not agree. -/
def initialPublic (d : ℕ) (table : Fin (d+1) → ℕ) (phase : Fin (d+1))
    (t : ℕ) (p : Preparation) :=
  (table,phase,t,([] : List ℕ),(initialAtom p).reports,
    mass (initialAtom p).alive,(initialAtom p).failed,ledgerMass (initialLedger p))

theorem equal_initial_public (d : ℕ) (table : Fin (d+1) → ℕ)
    (phase : Fin (d+1)) (t : ℕ) (p q : Preparation) :
    initialPublic d table phase t p = initialPublic d table phase t q := by
  have hp : mass (initialAtom p).alive = 1 := p.property.2
  have hq : mass (initialAtom q).alive = 1 := q.property.2
  unfold initialPublic
  rw [hp,hq,(initial_lawful p).2,(initial_lawful q).2]
  rfl

/-- Conditional full-parent comparisons use the exact original maps.
No probability equality is asserted between distinct preparations' future
success events: those masses are part of the retained ledger. -/
theorem success_full_parent_return (a : Fin 2122) (u : List ℕ) (p : Preparation) :
    InputFamily.qQ a (successPreparation a u.sum p) = InputFamily.qQ a (runWord a u p) ∧
    InputFamily.qG InputCode.retainedK a (successPreparation a u.sum p) =
      InputFamily.qG InputCode.retainedK a (runWord a u p) := by
  have he := (allword_success_return a u p).2.2
  exact ⟨congrArg (InputFamily.qQ a) he,
    congrArg (InputFamily.qG InputCode.retainedK a) he⟩

end SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_30
/- P2137 END 30 EventMassController -/

/- P2137 BEGIN 31 EventMassParentSplits source-sha256=9a0ee05dede435d4f155bbe4581ec5f47f36dd48678284f17b63423d2a695275 -/
section P2137_Segment_31

/-! SOURCE ONLY. Separate ORIGINAL full-parent split pairs lift to the complete
classical source with identical initial event/mass/controller data. Future
success masses may differ and are retained, rather than silently equated. -/
noncomputable section
namespace SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass
open SixBirdsQGGR.Substrate

theorem quantum_split_complete_source (m t : ℕ) :
    ∃ p q : Preparation,
      initialPublic 0 (fun _ => m+1) 0 t p = initialPublic 0 (fun _ => m+1) 0 t q ∧
      InputFamily.qQ 0 p = InputFamily.qQ 0 q ∧
      InputFamily.qQ 0 (successPreparation 0 (m+1) p) ≠
        InputFamily.qQ 0 (successPreparation 0 (m+1) q) ∧
      0 < mass (survive 0 (m+1) p.val) ∧ 0 < mass (survive 0 (m+1) q.val) := by
  obtain ⟨p,q,he,hn⟩ := NativeQuantum.case0_all_positive_qQ_split m
  refine ⟨p,q,equal_initial_public 0 _ 0 t p q,he,?_,
    survive_mass_positive 0 (m+1) p,survive_mass_positive 0 (m+1) q⟩
  simpa only [conditional_native_return] using hn

/-- The geometry split still includes the boundary points delta0 and delta4. -/
theorem geometry_split_complete_source (m t : ℕ) :
    let p := BornCalculus.simplexPoint 0
    let q := BornCalculus.simplexPoint 4
    initialPublic 0 (fun _ => m+1) 0 t p = initialPublic 0 (fun _ => m+1) 0 t q ∧
      InputFamily.qG InputCode.retainedK 0 p = InputFamily.qG InputCode.retainedK 0 q ∧
      InputFamily.qG InputCode.retainedK 0 (successPreparation 0 (m+1) p) ≠
        InputFamily.qG InputCode.retainedK 0 (successPreparation 0 (m+1) q) ∧
      0 < mass (survive 0 (m+1) p.val) ∧ 0 < mass (survive 0 (m+1) q.val) := by
  dsimp only
  obtain ⟨he,hn⟩ := NativeGeometry.case0_all_positive_qG_split m
  refine ⟨equal_initial_public 0 _ 0 t _ _,he,?_,
    survive_mass_positive 0 (m+1) _,survive_mass_positive 0 (m+1) _⟩
  simpa only [conditional_native_return] using hn

end SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_31
/- P2137 END 31 EventMassParentSplits -/

/- P2137 BEGIN 32 EventParents source-sha256=61b7bd5f9489f5f509612ed7c8857873f3c4e72166a0eefc678c899b2c38268d -/
section P2137_Segment_32

/-! SOURCE ONLY; no compiler, axiom-audit or provider claim.
Full parent projections of the P1996 ledger/controller, rather than a parent
projection of only the postselected source. No full preparation is stored in
either parent. The live readout is absent at zero mass; public zero branches
and absorbed failure mass remain explicit. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents
open SixBirdsQGGR.Substrate

@[ext] structure ParentAtom (Y : Type*) where
  reports : List Report
  liveMass : ℝ
  failed : ℝ
  readout : Option Y

/-- The guard also makes this a total map on raw, possibly unlawful, ledgers.
All physical statements below use lawful ledgers. -/
def atomReadout {Y : Type*} (read : Preparation → Y) (b : Atom) : Option Y := by
  classical
  exact if h : (∀ i, 0 ≤ b.alive i) ∧ 0 < mass b.alive then
    some (read (condition b.alive h.1 h.2)) else none

def projectAtom {Y : Type*} (read : Preparation → Y) (b : Atom) : ParentAtom Y :=
  ⟨b.reports,mass b.alive,b.failed,atomReadout read b⟩

def ParentAtom.total {Y : Type*} (b : ParentAtom Y) : ℝ := b.liveMass+b.failed

def parentMass {Y : Type*} (L : List (ParentAtom Y)) : ℝ := (L.map ParentAtom.total).sum

@[ext] structure ParentView (Y : Type*) (d : ℕ) where
  ledger : List (ParentAtom Y)
  table : Fin (d+1) → ℕ
  phase : Fin (d+1)
  elapsed : ℕ
  schedule : List ℕ

def project {Y : Type*} (read : Preparation → Y) {d : ℕ} (v : View d) : ParentView Y d :=
  ⟨v.ledger.map (projectAtom read),v.table,v.phase,v.elapsed,v.schedule⟩

abbrev QuantumValue := BornCalculus.M2
abbrev GeometryValue := (Fin 4 → Fin 4 → ℝ≥0∞) × (Fin 4 → ℝ)

/-- Full matrix parent, all histories and masses, and the actual controller. -/
def qQ (a : Fin 2122) {d : ℕ} : View d → ParentView QuantumValue d :=
  project (InputFamily.qQ a)

/-- Full labeled distance plus mod-four law, with the same event/controller data. -/
def qG (a : Fin 2122) {d : ℕ} : View d → ParentView GeometryValue d :=
  project (InputFamily.qG InputCode.retainedK a)

theorem positive_readout {Y : Type*} (read : Preparation → Y) (b : Atom)
    (hn : ∀ i, 0 ≤ b.alive i) (hp : 0 < mass b.alive) :
    (projectAtom read b).readout = some (read (condition b.alive hn hp)) := by
  classical
  have hg : (∀ i, 0 ≤ b.alive i) ∧ 0 < mass b.alive := ⟨hn,hp⟩
  simp only [projectAtom,atomReadout,dif_pos hg]

theorem zero_readout {Y : Type*} (read : Preparation → Y) (b : Atom)
    (hm : mass b.alive = 0) : (projectAtom read b).readout = none := by
  classical
  have hn : ¬ ((∀ i, 0 ≤ b.alive i) ∧ 0 < mass b.alive) := by
    intro h
    rw [hm] at h
    exact lt_irrefl 0 h.2
  simp only [projectAtom,atomReadout,dif_neg hn]

/-- On the physical carrier, absence means exactly zero live mass. Positive
failure mass is retained independently in the failed field. -/
theorem readout_none_iff_zero {Y : Type*} (read : Preparation → Y) (b : Atom)
    (hb : b.Lawful) : (projectAtom read b).readout = none ↔ mass b.alive = 0 := by
  constructor
  · intro hn
    by_contra hm
    have hnonneg : 0 ≤ mass b.alive := Finset.sum_nonneg (fun i _ => hb.1 i)
    have hp : 0 < mass b.alive := lt_of_le_of_ne hnonneg (Ne.symm hm)
    rw [positive_readout read b hb.1 hp] at hn
    cases hn
  · exact zero_readout read b

theorem projectAtom_mass {Y : Type*} (read : Preparation → Y) (b : Atom) :
    (projectAtom read b).total = atomMass b := rfl

theorem project_mass {Y : Type*} (read : Preparation → Y) (L : Ledger) :
    parentMass (L.map (projectAtom read)) = ledgerMass L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change (projectAtom read b).total + parentMass (L.map (projectAtom read)) =
      atomMass b + ledgerMass L
    rw [projectAtom_mass,ih]

/-- List order and multiplicity survive projection, even for zero atoms. -/
theorem project_reports {Y : Type*} (read : Preparation → Y) (L : Ledger) :
    (L.map (projectAtom read)).map ParentAtom.reports = L.map Atom.reports := by
  simp only [List.map_map]
  rfl

theorem project_length {Y : Type*} (read : Preparation → Y) (L : Ledger) :
    (L.map (projectAtom read)).length = L.length := by simp only [List.length_map]

theorem different_parent_histories {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u v : List Report) (b : Atom) (huv : u ≠ v) :
    projectAtom read (selected a u b) ≠ projectAtom read (selected a v b) := by
  intro h
  exact different_histories_retained a u v b huv (congrArg ParentAtom.reports h)

theorem condition_initial (p : Preparation) (hn : ∀ i, 0 ≤ p.val i)
    (hp : 0 < mass p.val) : condition p.val hn hp = p := by
  apply Subtype.ext
  funext i
  change p.val i / mass p.val = p.val i
  rw [show mass p.val = 1 from p.property.2,div_one]

theorem project_initial_atom {Y : Type*} (read : Preparation → Y) (p : Preparation) :
    projectAtom read (initialAtom p) = ⟨[],1,0,some (read p)⟩ := by
  have hm : mass (initialAtom p).alive = 1 := p.property.2
  have hp : 0 < mass (initialAtom p).alive := hm.symm ▸ zero_lt_one
  have hr := positive_readout read (initialAtom p) p.property.1 hp
  change (projectAtom read (initialAtom p)).readout =
    some (read (condition p.val p.property.1 hp)) at hr
  rw [condition_initial p p.property.1 hp] at hr
  apply ParentAtom.ext
  · rfl
  · exact hm
  · rfl
  · exact hr

theorem project_initialize {Y : Type*} (read : Preparation → Y)
    (d : ℕ) (table : Fin (d+1) → ℕ) (phase : Fin (d+1)) (t : ℕ) (p : Preparation) :
    project read («initialize» d table phase t p) =
      ⟨[⟨[],1,0,some (read p)⟩],table,phase,t,[]⟩ := by
  simp only [project,«initialize»,initialLedger,List.map_cons,List.map_nil,project_initial_atom]

theorem equal_initial_parent {Y : Type*} (read : Preparation → Y)
    (d : ℕ) (table : Fin (d+1) → ℕ) (phase : Fin (d+1)) (t : ℕ)
    (p q : Preparation) (he : read p = read q) :
    project read («initialize» d table phase t p) =
      project read («initialize» d table phase t q) := by
  rw [project_initialize,project_initialize,he]

theorem survive_zero_vector (a : Fin 2122) (m : ℕ) :
    survive a m (fun _ => 0) = fun _ => 0 := by
  rw [survive_raw_power]
  funext j
  simp [Retained.raw]

/-- Already absorbed branches are still present. Their success child has zero
mass and their failure child retains all previous failure mass. -/
theorem absorbed_outcomes {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (m : ℕ) (history : List Report) (f : ℝ) :
    projectAtom read (outcome a m ⟨history,(fun _ => 0),f⟩ true) =
      ⟨history++[⟨m,true⟩],0,0,none⟩ ∧
    projectAtom read (outcome a m ⟨history,(fun _ => 0),f⟩ false) =
      ⟨history++[⟨m,false⟩],0,f,none⟩ := by
  have hz : mass (fun _ : Fin 32 => (0 : ℝ)) = 0 := by simp [mass]
  constructor
  · apply ParentAtom.ext
    · rfl
    · simpa only [outcome,ite_true,survive_zero_vector] using hz
    · rfl
    · apply zero_readout
      simpa only [outcome,ite_true,survive_zero_vector] using hz
  · apply ParentAtom.ext
    · rfl
    · exact hz
    · simp [projectAtom,outcome,atomMass,survive_zero_vector,hz]
    · exact zero_readout read _ hz

/-- The zero-power tick still records outcomes. It does not erase or divide
the zero failure branch of an initially live preparation. -/
theorem zero_power_initial_outcomes {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (p : Preparation) :
    projectAtom read (outcome a 0 (initialAtom p) true) =
      ⟨[⟨0,true⟩],1,0,some (read p)⟩ ∧
    projectAtom read (outcome a 0 (initialAtom p) false) =
      ⟨[⟨0,false⟩],0,0,none⟩ := by
  have hm : mass p.val = 1 := p.property.2
  have hp : 0 < mass p.val := hm.symm ▸ zero_lt_one
  constructor
  · apply ParentAtom.ext
    · rfl
    · exact hm
    · rfl
    · rw [positive_readout read _ p.property.1 hp]
      change some (read (condition p.val p.property.1 hp)) = some (read p)
      rw [condition_initial p p.property.1 hp]
  · apply ParentAtom.ext
    · rfl
    · simp [projectAtom,outcome,mass]
    · simp [projectAtom,outcome,initialAtom,atomMass,survive]
    · apply zero_readout
      simp [outcome,mass]

/-- Concrete conservation after projection, including both branches. -/
theorem parent_outcome_conservation {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (m : ℕ) (b : Atom) :
    (projectAtom read (outcome a m b true)).total +
      (projectAtom read (outcome a m b false)).total = (projectAtom read b).total :=
  outcome_conservation a m b

theorem parent_word_conservation {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u : List ℕ) (L : Ledger) (hL : L.Lawful) :
    parentMass ((ledgerWord a u L).map (projectAtom read)) =
      parentMass (L.map (projectAtom read)) := by
  rw [project_mass,project_mass]
  exact (ledgerWord_lawful a u L hL).2

/-- A concrete descended control, which records a zero-power tick and splits
both public outcomes. Even at zero power, absorbed mass reports false. -/
def zeroParentOutcome {Y : Type*} (b : ParentAtom Y) (s : Bool) : ParentAtom Y :=
  if s then ⟨b.reports++[⟨0,true⟩],b.liveMass,0,b.readout⟩
  else ⟨b.reports++[⟨0,false⟩],0,b.failed,none⟩

theorem zero_outcome_square {Y : Type*} (read : Preparation → Y) (a : Fin 2122)
    (b : Atom) (s : Bool) :
    projectAtom read (outcome a 0 b s) = zeroParentOutcome (projectAtom read b) s := by
  cases s with
  | true => rfl
  | false =>
    apply ParentAtom.ext
    · rfl
    · simp [projectAtom,outcome,mass,zeroParentOutcome]
    · simp [projectAtom,outcome,atomMass,survive,zeroParentOutcome]
    · exact zero_readout read _ (by simp [outcome,mass])

def zeroParentLedger {Y : Type*} (L : List (ParentAtom Y)) : List (ParentAtom Y) :=
  L.flatMap (fun b => [zeroParentOutcome b true,zeroParentOutcome b false])

theorem zero_ledger_square {Y : Type*} (read : Preparation → Y) (a : Fin 2122)
    (L : Ledger) :
    (ledgerStep a 0 L).map (projectAtom read) = zeroParentLedger (L.map (projectAtom read)) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change projectAtom read (outcome a 0 b true) ::
      projectAtom read (outcome a 0 b false) :: (ledgerStep a 0 L).map (projectAtom read) =
      zeroParentOutcome (projectAtom read b) true ::
      zeroParentOutcome (projectAtom read b) false :: zeroParentLedger (L.map (projectAtom read))
    rw [zero_outcome_square,zero_outcome_square,ih]

def zeroTick (a : Fin 2122) {d : ℕ} (v : View d) : View d :=
  ⟨ledgerStep a 0 v.ledger,v.table,phaseNext v.phase,v.elapsed+1,v.schedule++[0]⟩

def zeroParentTick {Y : Type*} {d : ℕ} (v : ParentView Y d) : ParentView Y d :=
  ⟨zeroParentLedger v.ledger,v.table,phaseNext v.phase,v.elapsed+1,v.schedule++[0]⟩

/-- A genuine route equation: the zero-power control DOES descend to either
constructed parent. It uses no missing source information. -/
theorem zero_tick_square {Y : Type*} (read : Preparation → Y) (a : Fin 2122)
    {d : ℕ} (v : View d) :
    project read (zeroTick a v) = zeroParentTick (project read v) := by
  apply ParentView.ext
  · exact zero_ledger_square read a v.ledger
  · rfl
  · rfl
  · rfl
  · rfl

theorem zero_tick_lawful (a : Fin 2122) {d : ℕ} (v : View d) (hv : v.ledger.Lawful) :
    (zeroTick a v).ledger.Lawful ∧ ledgerMass (zeroTick a v).ledger = ledgerMass v.ledger :=
  ⟨ledgerStep_lawful a 0 v.ledger hv,ledgerStep_conservation a 0 v.ledger⟩

/-- On a stored zero instruction this control is literally the P1996
homogeneous controller step, including phase, time and recorded schedule. -/
theorem zero_instruction_step (a : Fin 2122) {d : ℕ} (v : View d)
    (h : v.table v.phase = 0) : step a v = zeroTick a v := by
  unfold step zeroTick
  rw [h]

theorem zero_instruction_parent_square {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) {d : ℕ} (v : View d) (h : v.table v.phase = 0) :
    project read (step a v) = zeroParentTick (project read v) := by
  rw [zero_instruction_step a v h]
  exact zero_tick_square read a v

/-- Every all-success atom is the FIRST atom of the complete ledger. This
gives a fixed readout of the full parent, without searching or dropping atoms. -/
theorem ledgerWord_success_first (a : Fin 2122) (u : List ℕ) (b : Atom) (L : Ledger) :
    ∃ tail, ledgerWord a u (b::L) = selected a (successReports u) b :: tail := by
  induction u generalizing b L with
  | nil => exact ⟨L,rfl⟩
  | cons m u ih =>
    change ∃ tail, ledgerWord a u
      (outcome a m b true :: outcome a m b false :: ledgerStep a m L) =
      selected a (successReports u) (outcome a m b true) :: tail
    exact ih (outcome a m b true) (outcome a m b false :: ledgerStep a m L)

theorem success_atom_readout {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u : List ℕ) (p : Preparation) :
    (projectAtom read (selected a (successReports u) (initialAtom p))).readout =
      some (read (runWord a u p)) := by
  let b := selected a (successReports u) (initialAtom p)
  have ha : b.alive = survive a u.sum p.val :=
    (selected_success_alive a u (initialAtom p)).trans (surviveWord_sum a u p.val)
  have hn : ∀ i, 0 ≤ b.alive i := by
    rw [ha]
    exact (survive_lawful a u.sum p.val p.property.1).1
  have hp : 0 < mass b.alive := by
    rw [ha]
    exact survive_mass_positive a u.sum p
  have hc : condition b.alive hn hp = successPreparation a u.sum p := by
    apply Subtype.ext
    funext i
    change b.alive i / mass b.alive = _
    rw [ha]
    rfl
  change (projectAtom read b).readout = _
  rw [positive_readout read b hn hp,hc,(allword_success_return a u p).2.2]

theorem selected_success_failed (a : Fin 2122) (u : List ℕ) (b : Atom)
    (hb : b.failed = 0) : (selected a (successReports u) b).failed = 0 := by
  induction u generalizing b with
  | nil => exact hb
  | cons m u ih => exact ih (outcome a m b true) rfl

/-- Exact WHOLE selected parent atom: native readout together with public
history and unnormalized survival mass. It is present in the full ledger. -/
theorem success_parent_atom {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u : List ℕ) (p : Preparation) :
    projectAtom read (selected a (successReports u) (initialAtom p)) =
      ⟨successReports u,mass (survive a u.sum p.val),0,some (read (runWord a u p))⟩ := by
  apply ParentAtom.ext
  · simpa only [initialAtom,List.nil_append] using
      selected_reports a (successReports u) (initialAtom p)
  · exact congrArg mass ((selected_success_alive a u (initialAtom p)).trans
      (surviveWord_sum a u p.val))
  · exact selected_success_failed a u (initialAtom p) rfl
  · exact success_atom_readout read a u p

theorem success_parent_mem {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u : List ℕ) (p : Preparation) :
    (⟨successReports u,mass (survive a u.sum p.val),0,
      some (read (runWord a u p))⟩ : ParentAtom Y) ∈
      (ledgerWord a u (initialLedger p)).map (projectAtom read) := by
  apply List.mem_map.mpr
  refine ⟨selected a (successReports u) (initialAtom p),?_,success_parent_atom read a u p⟩
  have h := selected_mem_ledgerWord a (successReports u) (initialLedger p)
    (initialAtom p) (by simp [initialLedger])
  have hpowers : (successReports u).map Report.power = u := by
    change (u.map (fun m => (⟨m,true⟩ : Report))).map Report.power = u
    rw [List.map_map]
    change u.map (fun m => m) = u
    exact List.map_id' u
  rw [hpowers] at h
  exact h

def firstReadout {Y : Type*} {d : ℕ} (v : ParentView Y d) : Option Y :=
  v.ledger.head?.bind ParentAtom.readout

theorem word_first_readout {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    firstReadout (project read (run a u.length (initializeWord a u t p))) =
      some (read (runWord a u p)) := by
  obtain ⟨tail,ht⟩ := ledgerWord_success_first a u (initialAtom p) []
  change ((run a u.length (initializeWord a u t p)).ledger.map
    (projectAtom read)).head?.bind ParentAtom.readout = _
  rw [(every_word_complete_return a u t p).1]
  change ((ledgerWord a u [initialAtom p]).map (projectAtom read)).head?.bind
    ParentAtom.readout = _
  rw [ht]
  exact success_atom_readout read a u p

/-- The evaluated square on the full controller for EVERY finite word. This
maps the updated JOIN to its parent; it does not claim a parent-only update. -/
theorem every_word_parent_return {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    project read (run a u.length (initializeWord a u t p)) =
      ⟨(ledgerWord a u (initialLedger p)).map (projectAtom read),wordTable u,
        ⟨u.length,by omega⟩,t+u.length,u⟩ := by
  obtain ⟨hL,hS,hT,_⟩ := every_word_complete_return a u t p
  apply ParentView.ext
  · exact congrArg (List.map (projectAtom read)) hL
  · exact run_table a u.length (initializeWord a u t p)
  · apply Fin.ext
    exact word_phase_prefix a u t p u.length le_rfl
  · exact hT
  · exact hS

theorem every_word_parent_mass {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    parentMass (project read (run a u.length (initializeWord a u t p))).ledger = 1 := by
  change parentMass ((run a u.length (initializeWord a u t p)).ledger.map (projectAtom read)) = 1
  rw [project_mass]
  exact (every_word_complete_return a u t p).2.2.2

theorem full_native_parent_return (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    firstReadout (qQ a (run a u.length (initializeWord a u t p))) =
      some (InputFamily.qQ a (runWord a u p)) ∧
    firstReadout (qG a (run a u.length (initializeWord a u t p))) =
      some (InputFamily.qG InputCode.retainedK a (runWord a u p)) :=
  ⟨word_first_readout _ a u t p,word_first_readout _ a u t p⟩

/-- Static observation squares on the identity join quotient. The child
interpretations are these constructed parent projections, with identity child
observation. No F51 route/status/formedness claim is bundled into this result. -/
theorem observation_squares (a : Fin 2122) {d : ℕ} (v : View d) :
    qQ a (id v) = id (qQ a v) ∧ qG a (id v) = id (qG a v) := ⟨rfl,rfl⟩

/-- The empty update word has a genuine identity parent route. -/
theorem empty_route_square {Y : Type*} (read : Preparation → Y) (a : Fin 2122)
    {d : ℕ} (v : View d) : project read (run a 0 v) = id (project read v) := rfl

theorem future_parent_ne_of_native {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u : List ℕ) (t : ℕ) (p q : Preparation)
    (hn : read (runWord a u p) ≠ read (runWord a u q)) :
    project read (run a u.length (initializeWord a u t p)) ≠
      project read (run a u.length (initializeWord a u t q)) := by
  intro he
  have hf := congrArg firstReadout he
  rw [word_first_readout,word_first_readout] at hf
  exact hn (Option.some.inj hf)

/-- A time-homogeneous action on the ACTUAL lawful full-ledger carrier. -/
abbrev ValidView (d : ℕ) := {v : View d // v.ledger.Lawful ∧ ledgerMass v.ledger = 1}

def validRun (a : Fin 2122) {d : ℕ} (n : ℕ) (v : ValidView d) : ValidView d :=
  ⟨run a n v.val, (run_lawful a n v.val v.property.1).1,
    (run_lawful a n v.val v.property.1).2.trans v.property.2⟩

theorem validRun_zero (a : Fin 2122) {d : ℕ} (v : ValidView d) : validRun a 0 v = v :=
  Subtype.ext rfl

theorem validRun_add (a : Fin 2122) {d : ℕ} (n k : ℕ) (v : ValidView d) :
    validRun a (n+k) v = validRun a k (validRun a n v) :=
  Subtype.ext (run_add a n k v.val)

def validInitializeWord (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    ValidView u.length :=
  ⟨initializeWord a u t p,initial_lawful p⟩

end SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_32
/- P2137 END 32 EventParents -/

/- P2137 BEGIN 33 EventParentSplits source-sha256=e205fab4a9951dfaa5710800e04eebbd9a99699dc470ceb540ee499a340fbd03 -/
section P2137_Segment_33

/-! SOURCE ONLY. Full event-parent split witnesses, with the event/controller
and all unnormalized masses retained. The generic return is evaluated on a
full join state, not an autonomous parent evolution. -/
noncomputable section
namespace SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents
open SixBirdsQGGR.Substrate

theorem word_split_lift {Y : Type*} (read : Preparation → Y) (a : Fin 2122)
    (u : List ℕ) (t : ℕ) (p q : Preparation) (he : read p = read q)
    (hn : read (runWord a u p) ≠ read (runWord a u q)) :
    project read (initializeWord a u t p) = project read (initializeWord a u t q) ∧
    project read (run a u.length (initializeWord a u t p)) ≠
      project read (run a u.length (initializeWord a u t q)) ∧
    0 < mass (survive a u.sum p.val) ∧ 0 < mass (survive a u.sum q.val) := by
  refine ⟨?_,future_parent_ne_of_native read a u t p q hn,
    survive_mass_positive a u.sum p,survive_mass_positive a u.sum q⟩
  exact equal_initial_parent read u.length (wordTable u) 0 t p q he

/-- Separate quantum split on the FULL event-parent space for every positive
power. The same public controller is used for the two preparations. -/
theorem quantum_full_parent_split (m t : ℕ) :
    ∃ p q : Preparation,
      qQ 0 (initializeWord 0 [m+1] t p) = qQ 0 (initializeWord 0 [m+1] t q) ∧
      qQ 0 (run 0 1 (initializeWord 0 [m+1] t p)) ≠
        qQ 0 (run 0 1 (initializeWord 0 [m+1] t q)) ∧
      0 < mass (survive 0 (m+1) p.val) ∧ 0 < mass (survive 0 (m+1) q.val) := by
  obtain ⟨p,q,he,hn⟩ := NativeQuantum.case0_all_positive_qQ_split m
  refine ⟨p,q,?_⟩
  have hw : InputFamily.qQ 0 (runWord 0 [m+1] p) ≠
      InputFamily.qQ 0 (runWord 0 [m+1] q) := hn
  simpa only [qQ,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    using word_split_lift (InputFamily.qQ 0) 0 [m+1] t p q he hw

/-- Separate geometry split; the preparations are the original boundary
vertices delta0 and delta4. Full labeled qG is preserved, not a scalar proxy. -/
theorem geometry_full_parent_split (m t : ℕ) :
    let p := BornCalculus.simplexPoint 0
    let q := BornCalculus.simplexPoint 4
    qG 0 (initializeWord 0 [m+1] t p) = qG 0 (initializeWord 0 [m+1] t q) ∧
    qG 0 (run 0 1 (initializeWord 0 [m+1] t p)) ≠
      qG 0 (run 0 1 (initializeWord 0 [m+1] t q)) ∧
    0 < mass (survive 0 (m+1) p.val) ∧ 0 < mass (survive 0 (m+1) q.val) := by
  dsimp only
  obtain ⟨he,hn⟩ := NativeGeometry.case0_all_positive_qG_split m
  have hw : InputFamily.qG InputCode.retainedK 0
      (runWord 0 [m+1] (BornCalculus.simplexPoint 0)) ≠
      InputFamily.qG InputCode.retainedK 0
        (runWord 0 [m+1] (BornCalculus.simplexPoint 4)) := hn
  simpa only [qG,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    using word_split_lift (InputFamily.qG InputCode.retainedK 0) 0 [m+1] t
      (BornCalculus.simplexPoint 0) (BornCalculus.simplexPoint 4) he hw

/-- Arbitrary chronological words, not just singleton powers. The complete
event law still remembers the literal word; only the native selected return
uses its sum. No split is asserted for zero total power. -/
theorem quantum_full_word_split (u : List ℕ) (hu : 0 < u.sum) (t : ℕ) :
    ∃ p q : Preparation,
      qQ 0 (initializeWord 0 u t p) = qQ 0 (initializeWord 0 u t q) ∧
      qQ 0 (run 0 u.length (initializeWord 0 u t p)) ≠
        qQ 0 (run 0 u.length (initializeWord 0 u t q)) ∧
      0 < mass (survive 0 u.sum p.val) ∧ 0 < mass (survive 0 u.sum q.val) := by
  obtain ⟨p,q,he,hn⟩ := NativeQuantum.case0_all_positive_qQ_split (u.sum-1)
  have hs : u.sum-1+1 = u.sum := by omega
  rw [hs] at hn
  have hw : InputFamily.qQ 0 (runWord 0 u p) ≠ InputFamily.qQ 0 (runWord 0 u q) := by
    simpa only [run_word_original_power] using hn
  exact ⟨p,q,word_split_lift (InputFamily.qQ 0) 0 u t p q he hw⟩

theorem geometry_full_word_split (u : List ℕ) (hu : 0 < u.sum) (t : ℕ) :
    let p := BornCalculus.simplexPoint 0
    let q := BornCalculus.simplexPoint 4
    qG 0 (initializeWord 0 u t p) = qG 0 (initializeWord 0 u t q) ∧
    qG 0 (run 0 u.length (initializeWord 0 u t p)) ≠
      qG 0 (run 0 u.length (initializeWord 0 u t q)) ∧
    0 < mass (survive 0 u.sum p.val) ∧ 0 < mass (survive 0 u.sum q.val) := by
  dsimp only
  obtain ⟨he,hn⟩ := NativeGeometry.case0_all_positive_qG_split (u.sum-1)
  have hs : u.sum-1+1 = u.sum := by omega
  rw [hs] at hn
  have hw : InputFamily.qG InputCode.retainedK 0
      (runWord 0 u (BornCalculus.simplexPoint 0)) ≠
      InputFamily.qG InputCode.retainedK 0 (runWord 0 u (BornCalculus.simplexPoint 4)) := by
    simpa only [run_word_original_power] using hn
  exact word_split_lift (InputFamily.qG InputCode.retainedK 0) 0 u t
    (BornCalculus.simplexPoint 0) (BornCalculus.simplexPoint 4) he hw

/-- The same separate witnesses inhabit the lawful full carrier. -/
theorem quantum_valid_parent_split (m t : ℕ) :
    ∃ v w : ValidView 1,
      qQ 0 v.val = qQ 0 w.val ∧
      qQ 0 (validRun 0 1 v).val ≠ qQ 0 (validRun 0 1 w).val := by
  obtain ⟨p,q,he,hn,_,_⟩ := quantum_full_parent_split m t
  exact ⟨validInitializeWord 0 [m+1] t p,validInitializeWord 0 [m+1] t q,he,hn⟩

theorem geometry_valid_parent_split (m t : ℕ) :
    ∃ v w : ValidView 1,
      qG 0 v.val = qG 0 w.val ∧
      qG 0 (validRun 0 1 v).val ≠ qG 0 (validRun 0 1 w).val := by
  obtain ⟨he,hn,_,_⟩ := geometry_full_parent_split m t
  exact ⟨validInitializeWord 0 [m+1] t (BornCalculus.simplexPoint 0),
    validInitializeWord 0 [m+1] t (BornCalculus.simplexPoint 4),he,hn⟩

/-- Elementary independent law: no deterministic parent update can realize
a join update that separates a parent fiber. -/
theorem no_route_of_split {J P : Type*} (q : J → P) (T : J → J)
    (v w : J) (he : q v = q w) (hn : q (T v) ≠ q (T w)) :
    ¬ ∃ R : P → P, ∀ j, q (T j) = R (q j) := by
  rintro ⟨R,hR⟩
  exact hn ((hR v).trans ((congrArg R he).trans (hR w).symm))

/-- This is a genuine obstruction to the proposed F51 square for the SAME
update. It does not obstruct static package routes or descended controls. -/
theorem no_quantum_positive_update_route (m t : ℕ) :
    ¬ ∃ R : ParentView QuantumValue 1 → ParentView QuantumValue 1,
      ∀ p : Preparation,
        qQ 0 (run 0 1 (initializeWord 0 [m+1] t p)) =
          R (qQ 0 (initializeWord 0 [m+1] t p)) := by
  obtain ⟨p,q,he,hn,_,_⟩ := quantum_full_parent_split m t
  rintro ⟨R,hR⟩
  exact hn ((hR p).trans ((congrArg R he).trans (hR q).symm))

theorem no_geometry_positive_update_route (m t : ℕ) :
    ¬ ∃ R : ParentView GeometryValue 1 → ParentView GeometryValue 1,
      ∀ p : Preparation,
        qG 0 (run 0 1 (initializeWord 0 [m+1] t p)) =
          R (qG 0 (initializeWord 0 [m+1] t p)) := by
  obtain ⟨he,hn,_,_⟩ := geometry_full_parent_split m t
  rintro ⟨R,hR⟩
  exact hn ((hR (BornCalculus.simplexPoint 0)).trans
    ((congrArg R he).trans (hR (BornCalculus.simplexPoint 4)).symm))

/-- The complete homogeneous step has no parent-only realization even when
restricted to lawful normalized views. -/
theorem homogeneous_step_no_quantum_route (t : ℕ) :
    ¬ ∃ R : ParentView QuantumValue 1 → ParentView QuantumValue 1,
      ∀ v : ValidView 1, qQ 0 (validRun 0 1 v).val = R (qQ 0 v.val) := by
  obtain ⟨v,w,he,hn⟩ := quantum_valid_parent_split 0 t
  exact no_route_of_split (fun v : ValidView 1 => qQ 0 v.val) (validRun 0 1) v w he hn

theorem homogeneous_step_no_geometry_route (t : ℕ) :
    ¬ ∃ R : ParentView GeometryValue 1 → ParentView GeometryValue 1,
      ∀ v : ValidView 1, qG 0 (validRun 0 1 v).val = R (qG 0 v.val) := by
  obtain ⟨v,w,he,hn⟩ := geometry_valid_parent_split 0 t
  exact no_route_of_split (fun v : ValidView 1 => qG 0 v.val) (validRun 0 1) v w he hn

end SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_33
/- P2137 END 33 EventParentSplits -/

/- P2137 BEGIN 34 F51RouteCompatibility source-sha256=de5a829ba020da5c569856b68ebcbddf6487d013980787e90721fb661f152e52 -/
section P2137_Segment_34

/-! SOURCE ONLY. These lemmas inspect the consequence of the ACTUAL owning
PackageJoin definition. They do not instantiate an F51 record, choose empty
claims, or assume package exactness for the event construction. -/
namespace SixBirdsQGGR.Packages
variable {J R A B O KA KB KU SA SB SU C : Type*}

theorem package_selected_routeA_preserves_parent_fibers
    (d : PackageData J R A B O KA KB KU SA SB SU C) (h : d.PackageJoin)
    (j k : J) (he : d.qA j = d.qA k) :
    d.qA (runWord d.action d.routeWordA j) =
      d.qA (runWord d.action d.routeWordA k) := by
  rw [(d.route_parent_returns h j).1,(d.route_parent_returns h k).1,he]

theorem package_selected_routeB_preserves_parent_fibers
    (d : PackageData J R A B O KA KB KU SA SB SU C) (h : d.PackageJoin)
    (j k : J) (he : d.qB j = d.qB k) :
    d.qB (runWord d.action d.routeWordB j) =
      d.qB (runWord d.action d.routeWordB k) := by
  rw [(d.route_parent_returns h j).2,(d.route_parent_returns h k).2,he]

/-- A proposed package selecting a split word as its A-route is impossible.
This does not prohibit a package selecting a different, descended route. -/
theorem split_selected_routeA_not_package
    (d : PackageData J R A B O KA KB KU SA SB SU C) (j k : J)
    (he : d.qA j = d.qA k)
    (hn : d.qA (runWord d.action d.routeWordA j) ≠
      d.qA (runWord d.action d.routeWordA k)) : ¬ d.PackageJoin := by
  intro h
  exact hn (package_selected_routeA_preserves_parent_fibers d h j k he)

theorem split_selected_routeB_not_package
    (d : PackageData J R A B O KA KB KU SA SB SU C) (j k : J)
    (he : d.qB j = d.qB k)
    (hn : d.qB (runWord d.action d.routeWordB j) ≠
      d.qB (runWord d.action d.routeWordB k)) : ¬ d.PackageJoin := by
  intro h
  exact hn (package_selected_routeB_preserves_parent_fibers d h j k he)

end SixBirdsQGGR.Packages

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end P2137_Segment_34
/- P2137 END 34 F51RouteCompatibility -/

/- P2137 BEGIN 35 NativeSiblingWitnesses source-sha256=60d129ca50d3eaa0abdc0df79549de258cf24821f83d2f07fa7f00cc53003c1b -/
section P2137_Segment_35

/-! UNCOMPILED SOURCE. Two actual case-0 native sibling witnesses. The first
uses normalized squared nonnegative amplitudes, not an invented preparation.
No claim over all 2122 cases is made by the case-0 arithmetic certificate. -/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents.F51Package
open BornCalculus BornCalculus.Census
open SixBirdsQGGR.Substrate SixBirdsQGGR.Packages

def amplitudeTotal (r : Fin 32 → ℝ) : ℝ := ∑ i, (r i)^2

def amplitudePreparation (r : Fin 32 → ℝ) (hn : ∀ i, 0 ≤ r i)
    (hp : 0 < amplitudeTotal r) : Simplex32 :=
  ⟨fun i => (r i)^2 / amplitudeTotal r,
    (fun i => div_nonneg (sq_nonneg _) hp.le), by
      change (∑ i, (r i)^2 / amplitudeTotal r) = 1
      rw [← Finset.sum_div]
      exact div_self hp.ne'⟩

theorem amplitude_chart (F : CenteredFrame32) (r : Fin 32 → ℝ)
    (hn : ∀ i, 0 ≤ r i) (hp : 0 < amplitudeTotal r) (hs : 0 < ∑ i, r i) :
    rootChart F.w F.s (amplitudePreparation r hn hp).val =
      (32 / F.s) * (∑ i, F.w i * r i) / (∑ i, r i) := by
  apply rootChart_of_relative_roots F.w r _ F.s (1 / amplitudeTotal r)
    (div_pos zero_lt_one hp) ?_ hs
  intro i
  refine ⟨hn i, ?_⟩
  change (r i)^2 = ((r i)^2 / amplitudeTotal r) / (1 / amplitudeTotal r)
  field_simp [hp.ne'] <;> ring

def balancedAmplitude (F : CenteredFrame32) (i j : Fin 32) (k : Fin 32) : ℝ :=
  (if k = i then F.w j else 0) + (if k = j then -F.w i else 0)

theorem balanced_sum (F : CenteredFrame32) (i j : Fin 32) :
    (∑ k, balancedAmplitude F i j k) = F.w j - F.w i := by
  simp [balancedAmplitude, Finset.sum_add_distrib, sub_eq_add_neg]

theorem balanced_nonnegative (F : CenteredFrame32) (i j : Fin 32)
    (hi : F.w i < 0) (hj : 0 < F.w j) : ∀ k, 0 ≤ balancedAmplitude F i j k := by
  intro k
  unfold balancedAmplitude
  split_ifs <;> linarith

theorem balanced_total_positive (F : CenteredFrame32) (i j : Fin 32)
    (hij : i ≠ j) (hj : 0 < F.w j) : 0 < amplitudeTotal (balancedAmplitude F i j) := by
  have hl : (balancedAmplitude F i j i)^2 ≤ amplitudeTotal (balancedAmplitude F i j) :=
    Finset.single_le_sum (fun k _ => sq_nonneg (balancedAmplitude F i j k)) (Finset.mem_univ i)
  have he : balancedAmplitude F i j i = F.w j := by simp [balancedAmplitude, hij]
  rw [he] at hl
  exact (sq_pos_of_pos hj).trans_le hl

theorem balanced_weighted_sum (F : CenteredFrame32) (i j : Fin 32) :
    (∑ k, F.w k * balancedAmplitude F i j k) = 0 := by
  simp [balancedAmplitude, mul_add, mul_ite, Finset.sum_add_distrib]
  <;> ring

def balancedPreparation (F : CenteredFrame32) (i j : Fin 32)
    (hij : i ≠ j) (hi : F.w i < 0) (hj : 0 < F.w j) : Simplex32 :=
  amplitudePreparation (balancedAmplitude F i j) (balanced_nonnegative F i j hi hj)
    (balanced_total_positive F i j hij hj)

theorem balanced_chart_zero (F : CenteredFrame32) (i j : Fin 32)
    (hij : i ≠ j) (hi : F.w i < 0) (hj : 0 < F.w j) :
    rootChart F.w F.s (balancedPreparation F i j hij hi hj).val = 0 := by
  have hs : 0 < ∑ k, balancedAmplitude F i j k := by rw [balanced_sum]; linarith
  rw [balancedPreparation, amplitude_chart F _ _ _ hs, balanced_weighted_sum]
  simp

theorem measure_of_supported (p : Simplex32) (x : Fin 4)
    (hz : ∀ i, InputFamily.primaryLens i ≠ x → p.val i = 0) :
    InputFamily.measure p = fun y => if x = y then 1 else 0 := by
  classical
  funext y
  by_cases hy : x = y
  · rw [if_pos hy]
    subst y
    change (∑ i, if InputFamily.primaryLens i = x then p.val i else 0) = 1
    calc
      _ = ∑ i, p.val i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : InputFamily.primaryLens i = x
        · rw [if_pos hi]
        · rw [if_neg hi, hz i hi]
      _ = 1 := p.property.2
  · rw [if_neg hy]
    change (∑ i, if InputFamily.primaryLens i = y then p.val i else 0) = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : InputFamily.primaryLens i = y
    · rw [if_pos hi]
      apply hz i
      intro hx
      exact hy (hx.symm.trans hi)
    · rw [if_neg hi]

theorem balanced_measure (F : CenteredFrame32) (i j : Fin 32)
    (hij : i ≠ j) (hi : F.w i < 0) (hj : 0 < F.w j)
    (x : Fin 4) (hix : InputFamily.primaryLens i = x) (hjx : InputFamily.primaryLens j = x) :
    InputFamily.measure (balancedPreparation F i j hij hi hj) = fun y => if x = y then 1 else 0 := by
  apply measure_of_supported
  intro k hk
  have hki : k ≠ i := by intro he; exact hk (he ▸ hix)
  have hkj : k ≠ j := by intro he; exact hk (he ▸ hjx)
  simp [balancedPreparation, amplitudePreparation, balancedAmplitude, hki, hkj]

/-- Exact source integers, through actual FullInputs dispatch; no native_decide.
These proof bodies have not been executed in this Source task. -/
theorem case0_sign_certificate :
    (censusCase (0 : Fin 2122)).raw.z 0 < 0 ∧
    0 < (censusCase (0 : Fin 2122)).raw.z 4 ∧
    (censusCase (0 : Fin 2122)).raw.z 15 < 0 ∧
    0 < (censusCase (0 : Fin 2122)).raw.z 3 := by
  decide +kernel

theorem case0_weight_signs :
    (InputFamily.frame 0).w 0 < 0 ∧ 0 < (InputFamily.frame 0).w 4 ∧
    (InputFamily.frame 0).w 15 < 0 ∧ 0 < (InputFamily.frame 0).w 3 := by
  have hd : (0 : ℝ) < ((censusCase 0).raw.D : ℝ) := by exact_mod_cast (census_frame_checks 0).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((censusCase 0).raw.z 0 : ℝ) / ((censusCase 0).raw.D : ℝ) < 0
    exact div_neg_of_neg_of_pos (by exact_mod_cast case0_sign_certificate.1) hd
  · change 0 < ((censusCase 0).raw.z 4 : ℝ) / ((censusCase 0).raw.D : ℝ)
    exact div_pos (by exact_mod_cast case0_sign_certificate.2.1) hd
  · change ((censusCase 0).raw.z 15 : ℝ) / ((censusCase 0).raw.D : ℝ) < 0
    exact div_neg_of_neg_of_pos (by exact_mod_cast case0_sign_certificate.2.2.1) hd
  · change 0 < ((censusCase 0).raw.z 3 : ℝ) / ((censusCase 0).raw.D : ℝ)
    exact div_pos (by exact_mod_cast case0_sign_certificate.2.2.2) hd

theorem case0_native_opposite_splits :
    SplitPair (InputFamily.qQ 0) (InputFamily.qG InputCode.retainedK 0) ∧
    SplitPair (InputFamily.qG InputCode.retainedK 0) (InputFamily.qQ 0) := by
  let F := InputFamily.frame (0 : Fin 2122)
  obtain ⟨h0, h4, h15, h3⟩ := case0_weight_signs
  let p := balancedPreparation F 0 4 (by decide) h0 h4
  let q := balancedPreparation F 15 3 (by decide) h15 h3
  have hp : InputFamily.measure p = fun y => if (0 : Fin 4) = y then 1 else 0 :=
    balanced_measure F 0 4 (by decide) h0 h4 0 rfl rfl
  have hq : InputFamily.measure q = fun y => if (3 : Fin 4) = y then 1 else 0 :=
    balanced_measure F 15 3 (by decide) h15 h3 3 rfl rfl
  constructor
  · refine ⟨p, q, ?_, ?_⟩
    · change chartDensity F.s (rootChart F.w F.s p.val) = chartDensity F.s (rootChart F.w F.s q.val)
      rw [balanced_chart_zero, balanced_chart_zero]
    · intro he
      have hm := congrArg (fun g : GeometryValue => g.2 0) he
      change InputFamily.measure p 0 = InputFamily.measure q 0 at hm
      rw [hp, hq] at hm
      have h30 : (3 : Fin 4) ≠ 0 := by decide
      norm_num [h30] at hm
  · refine ⟨simplexPoint 0, simplexPoint 4, ?_, ?_⟩
    · apply Prod.ext
      · rfl
      · funext x
        change frameRecord InputFamily.primaryLens (simplexPoint 0) x =
          frameRecord InputFamily.primaryLens (simplexPoint 4) x
        rw [frame_record_point, frame_record_point]
        rfl
    · apply frame_points_density_ne F 0 4
      exact ne_of_lt (h0.trans h4)

end SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents.F51Package

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_35
/- P2137 END 35 NativeSiblingWitnesses -/

/- P2137 BEGIN 36 FullF51Package source-sha256=75873e56e8b58ca07c8b6f80ee93420b8ce16c4336ed66433b78b2ba217c7410 -/
section P2137_Segment_36

/-! UNCOMPILED SOURCE. Full lawful event/controller carrier, original native
parents, actual reached sections, populated finite queries and derived F51 laws.
The static package has precisely the homogeneous-controller Nat alphabet.
The separately named zero-control package adds the EXISTING P2008 lawful
zeroTick operator; it is not asserted available as an arbitrary stored command.
No SourcePlan, ancestry, budget, physical adoption or full-D1 claim is supplied.
-/
noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents.F51Package
open SixBirdsQGGR.Substrate SixBirdsQGGR.Packages

def readQ (a : Fin 2122) {d : ℕ} (v : ValidView d) : ParentView QuantumValue d := qQ a v.val
def readG (a : Fin 2122) {d : ℕ} (v : ValidView d) : ParentView GeometryValue d := qG a v.val

def sectionQ (a : Fin 2122) (d : ℕ) : ReachedSection (readQ a (d := d)) where
  lift x := Classical.choose x.property
  section_law x := Classical.choose_spec x.property

def sectionG (a : Fin 2122) (d : ℕ) : ReachedSection (readG a (d := d)) where
  lift x := Classical.choose x.property
  section_law x := Classical.choose_spec x.property

/-- Exact reached quotient carriers Q_X=q_X(J). The PackageData interface
uses ambient full ParentView values; Subtype.val is their faithful inclusion. -/
def reachedQ (a : Fin 2122) {d : ℕ} (v : ValidView d) : Set.range (readQ a (d := d)) :=
  ⟨readQ a v, v, rfl⟩
def reachedG (a : Fin 2122) {d : ℕ} (v : ValidView d) : Set.range (readG a (d := d)) :=
  ⟨readG a v, v, rfl⟩

theorem reachedQ_surjective (a : Fin 2122) (d : ℕ) : Function.Surjective (reachedQ a (d := d)) := by
  rintro ⟨y, v, hv⟩
  exact ⟨v, Subtype.ext hv⟩
theorem reachedG_surjective (a : Fin 2122) (d : ℕ) : Function.Surjective (reachedG a (d := d)) := by
  rintro ⟨y, v, hv⟩
  exact ⟨v, Subtype.ext hv⟩

theorem reachedQ_section (a : Fin 2122) (d : ℕ) (y : Set.range (readQ a (d := d))) :
    reachedQ a ((sectionQ a d).lift y) = y :=
  Subtype.ext ((sectionQ a d).section_law y)
theorem reachedG_section (a : Fin 2122) (d : ℕ) (y : Set.range (readG a (d := d))) :
    reachedG a ((sectionG a d).lift y) = y :=
  Subtype.ext ((sectionG a d).section_law y)

def initial (d : ℕ) (p : Preparation) : ValidView d :=
  ⟨«initialize» d (fun _ => 0) 0 0 p, initial_lawful p⟩

theorem source_nonempty (d : ℕ) : Nonempty (ValidView d) :=
  ⟨initial d (BornCalculus.simplexPoint 0)⟩

/-- Queries inspect a specified retained atom, its unnormalized live mass,
and its full native value. Bool tests are supplied questions, not truth flags. -/
structure Question (Y : Type*) where
  index : ℕ
  massFloor : ℝ
  test : Y → Bool

def quantumEntryQuestion (threshold : ℝ) : Question QuantumValue :=
  ⟨0, 1, fun ρ => decide (threshold ≤ ρ 0 0)⟩
def geometryMassQuestion (x : Fin 4) (threshold : ℝ) : Question GeometryValue :=
  ⟨0, 1, fun g => decide (threshold ≤ g.2 x)⟩

inductive Status where
  | missingAtom | noLiveMass | belowMassFloor | inconsistentReadout | passes | fails
  deriving DecidableEq

def answer {Y : Type*} {d : ℕ} (v : ParentView Y d) (q : Question Y) : Status := by
  classical
  exact match v.ledger[q.index]? with
    | none => .missingAtom
    | some b => if b.liveMass ≤ 0 then .noLiveMass
      else if b.liveMass < q.massFloor then .belowMassFloor
      else match b.readout with
        | none => .inconsistentReadout
        | some y => if q.test y then .passes else .fails

abbrev QuantumClaim (a : Fin 2122) (d : ℕ) := Set.range (readQ a (d := d)) × Question QuantumValue
abbrev GeometryClaim (a : Fin 2122) (d : ℕ) := Set.range (readG a (d := d)) × Question GeometryValue
abbrev JointClaim (d : ℕ) := ValidView d × (Question QuantumValue ⊕ Question GeometryValue)

def liftQuantumClaim (a : Fin 2122) (d : ℕ) (k : QuantumClaim a d) : JointClaim d :=
  ((sectionQ a d).lift k.1, Sum.inl k.2)
def liftGeometryClaim (a : Fin 2122) (d : ℕ) (k : GeometryClaim a d) : JointClaim d :=
  ((sectionG a d).lift k.1, Sum.inr k.2)
def quantumStatus (a : Fin 2122) (d : ℕ) (k : QuantumClaim a d) : Status := answer k.1.val k.2
def geometryStatus (a : Fin 2122) (d : ℕ) (k : GeometryClaim a d) : Status := answer k.1.val k.2
def jointStatus (a : Fin 2122) (d : ℕ) (k : JointClaim d) : Status :=
  match k.2 with
  | Sum.inl q => answer (readQ a k.1) q
  | Sum.inr q => answer (readG a k.1) q

theorem quantum_status_lift (a : Fin 2122) (d : ℕ) (k : QuantumClaim a d) :
    jointStatus a d (liftQuantumClaim a d k) = quantumStatus a d k := by
  change answer (readQ a ((sectionQ a d).lift k.1)) k.2 = answer k.1.val k.2
  rw [(sectionQ a d).section_law]

theorem geometry_status_lift (a : Fin 2122) (d : ℕ) (k : GeometryClaim a d) :
    jointStatus a d (liftGeometryClaim a d k) = geometryStatus a d k := by
  change answer (readG a ((sectionG a d).lift k.1)) k.2 = answer k.1.val k.2
  rw [(sectionG a d).section_law]

def initialQuantumClaim (a : Fin 2122) (d : ℕ) (p : Preparation) (test : QuantumValue → Bool) : QuantumClaim a d :=
  (⟨readQ a (initial d p), initial d p, rfl⟩, ⟨0, 1, test⟩)
def initialGeometryClaim (a : Fin 2122) (d : ℕ) (p : Preparation) (test : GeometryValue → Bool) : GeometryClaim a d :=
  (⟨readG a (initial d p), initial d p, rfl⟩, ⟨0, 1, test⟩)

theorem quantum_claim_nonempty (a : Fin 2122) (d : ℕ) : Nonempty (QuantumClaim a d) :=
  ⟨initialQuantumClaim a d (BornCalculus.simplexPoint 0) (fun _ => true)⟩
theorem geometry_claim_nonempty (a : Fin 2122) (d : ℕ) : Nonempty (GeometryClaim a d) :=
  ⟨initialGeometryClaim a d (BornCalculus.simplexPoint 0) (fun _ => true)⟩

/-- The query is the actual native question on the first initial atom. Both
possible answers are retained, for every test and every original preparation. -/
theorem initial_quantum_status (a : Fin 2122) (d : ℕ) (p : Preparation) (test : QuantumValue → Bool) :
    quantumStatus a d (initialQuantumClaim a d p test) =
      if test (InputFamily.qQ a p) then Status.passes else Status.fails := by
  change answer (project (InputFamily.qQ a) («initialize» d (fun _ => 0) 0 0 p)) ⟨0, 1, test⟩ = _
  rw [project_initialize]
  norm_num [answer]

theorem initial_geometry_status (a : Fin 2122) (d : ℕ) (p : Preparation) (test : GeometryValue → Bool) :
    geometryStatus a d (initialGeometryClaim a d p test) =
      if test (InputFamily.qG InputCode.retainedK a p) then Status.passes else Status.fails := by
  change answer (project (InputFamily.qG InputCode.retainedK a) («initialize» d (fun _ => 0) 0 0 p)) ⟨0, 1, test⟩ = _
  rw [project_initialize]
  norm_num [answer]

@[ext] structure PublicAtom where
  reports : List Report
  liveMass : ℝ
  failed : ℝ
  present : Bool

@[ext] structure PublicView (d : ℕ) where
  ledger : List PublicAtom
  table : Fin (d+1) → ℕ
  phase : Fin (d+1)
  elapsed : ℕ
  schedule : List ℕ

def publicAtom {Y : Type*} (b : ParentAtom Y) : PublicAtom :=
  ⟨b.reports, b.liveMass, b.failed, b.readout.isSome⟩
def publicView {Y : Type*} {d : ℕ} (v : ParentView Y d) : PublicView d :=
  ⟨v.ledger.map publicAtom, v.table, v.phase, v.elapsed, v.schedule⟩

theorem public_project_atom {Y Z : Type*} (readY : Preparation → Y) (readZ : Preparation → Z) (b : Atom) :
    publicAtom (projectAtom readY b) = publicAtom (projectAtom readZ b) := by
  classical
  by_cases h : (∀ i, 0 ≤ b.alive i) ∧ 0 < mass b.alive
  · simp [publicAtom, projectAtom, atomReadout, h]
  · simp [publicAtom, projectAtom, atomReadout, h]

theorem public_project {Y Z : Type*} (readY : Preparation → Y) (readZ : Preparation → Z)
    {d : ℕ} (v : View d) : publicView (project readY v) = publicView (project readZ v) := by
  apply PublicView.ext
  · change (v.ledger.map (projectAtom readY)).map publicAtom =
      (v.ledger.map (projectAtom readZ)).map publicAtom
    simp only [List.map_map]
    apply congrArg (fun f => v.ledger.map f)
    funext b
    exact public_project_atom readY readZ b
  · rfl
  · rfl
  · rfl
  · rfl

def ParentSound {Y : Type*} {d : ℕ} (v : ParentView Y d) : Prop :=
  ∀ b ∈ v.ledger, 0 ≤ b.liveMass ∧ 0 ≤ b.failed ∧ (b.readout = none ↔ b.liveMass = 0)

theorem project_sound {Y : Type*} (read : Preparation → Y) {d : ℕ} (v : View d)
    (hv : v.ledger.Lawful) : ParentSound (project read v) := by
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  refine ⟨?_, (hv b hb).2, readout_none_iff_zero read b (hv b hb)⟩
  change 0 ≤ ∑ i : Fin 32, b.alive i
  exact Finset.sum_nonneg (fun i _ => (hv b hb).1 i)

theorem sound_answer_not_inconsistent {Y : Type*} {d : ℕ} (v : ParentView Y d)
    (hv : ParentSound v) (q : Question Y) : answer v q ≠ .inconsistentReadout := by
  classical
  cases h : v.ledger[q.index]? with
  | none => simp [answer, h]
  | some b =>
    have hb := hv b (List.mem_of_getElem? h)
    by_cases hz : b.liveMass ≤ 0
    · simp [answer, h, hz]
    · have hm : b.liveMass ≠ 0 := by intro he; apply hz; linarith
      have hn : b.readout ≠ none := fun he => hm (hb.2.2.mp he)
      cases hr : b.readout with
      | none => exact False.elim (hn hr)
      | some y =>
        simp only [answer, h, hz, if_false, hr]
        split_ifs <;> decide

theorem quantum_status_coherent (a : Fin 2122) (d : ℕ) (k : QuantumClaim a d) :
    quantumStatus a d k ≠ .inconsistentReadout := by
  obtain ⟨v, hv⟩ := k.1.property
  change answer k.1.val k.2 ≠ _
  rw [← hv]
  exact sound_answer_not_inconsistent _ (project_sound _ v.val v.property.1) k.2

theorem geometry_status_coherent (a : Fin 2122) (d : ℕ) (k : GeometryClaim a d) :
    geometryStatus a d k ≠ .inconsistentReadout := by
  obtain ⟨v, hv⟩ := k.1.property
  change answer k.1.val k.2 ≠ _
  rw [← hv]
  exact sound_answer_not_inconsistent _ (project_sound _ v.val v.property.1) k.2

def ValuesSatisfy {Y : Type*} {d : ℕ} (P : Y → Prop) (v : ParentView Y d) : Prop :=
  ∀ b ∈ v.ledger, ∀ y, b.readout = some y → P y

theorem project_values_satisfy {Y : Type*} (read : Preparation → Y) (P : Y → Prop)
    (hP : ∀ p, P (read p)) {d : ℕ} (v : View d) : ValuesSatisfy P (project read v) := by
  classical
  intro c hc y he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  by_cases hg : (∀ i, 0 ≤ b.alive i) ∧ 0 < mass b.alive
  · rw [positive_readout read b hg.1 hg.2] at he
    have hy := Option.some.inj he
    rw [← hy]
    exact hP _
  · simp [projectAtom, atomReadout, hg] at he

def QuantumNative (a : Fin 2122) (ρ : QuantumValue) : Prop :=
  BornCalculus.GIsDensity 32 (InputFamily.frame a).s ρ
def GeometryNative (a : Fin 2122) (g : GeometryValue) : Prop :=
  g.1 = InputFamily.distance InputCode.retainedK a ∧ GeoSBT.IsDistribution g.2

theorem quantum_native_values (a : Fin 2122) {d : ℕ} (v : ValidView d) :
    ValuesSatisfy (QuantumNative a) (readQ a v) :=
  project_values_satisfy (InputFamily.qQ a) (QuantumNative a) (InputFamily.retained_frame_domain a) v.val

theorem geometry_native_values (a : Fin 2122) {d : ℕ} (v : ValidView d) :
    ValuesSatisfy (GeometryNative a) (readG a v) :=
  project_values_satisfy (InputFamily.qG InputCode.retainedK a) (GeometryNative a)
    (fun p => ⟨rfl, InputFamily.measure_distribution p⟩) v.val

/-- A universal check on the full join carrier, including every reachable
word output: both masses, all public fields, zero/positive Option soundness. -/
def crossResidual (a : Fin 2122) {d : ℕ} (v : ValidView d) : Prop :=
  parentMass (readQ a v).ledger = 1 ∧ parentMass (readG a v).ledger = 1 ∧
  publicView (readQ a v) = publicView (readG a v) ∧ ParentSound (readQ a v) ∧ ParentSound (readG a v) ∧
  ValuesSatisfy (QuantumNative a) (readQ a v) ∧ ValuesSatisfy (GeometryNative a) (readG a v)

theorem cross_residual_passes (a : Fin 2122) {d : ℕ} (v : ValidView d) : crossResidual a v := by
  refine ⟨?_, ?_, public_project _ _ v.val, project_sound _ v.val v.property.1,
    project_sound _ v.val v.property.1, quantum_native_values a v, geometry_native_values a v⟩
  · exact (project_mass (InputFamily.qQ a) v.val.ledger).trans v.property.2
  · exact (project_mass (InputFamily.qG InputCode.retainedK a) v.val.ledger).trans v.property.2

inductive Role where
  | quantum
  | geometry
  deriving DecidableEq
def claimRole {d : ℕ} (k : JointClaim d) : Role :=
  match k.2 with | Sum.inl _ => .quantum | Sum.inr _ => .geometry

def rolesPreserved (a : Fin 2122) (d : ℕ) : Prop :=
  (∀ k : QuantumClaim a d, claimRole (liftQuantumClaim a d k) = .quantum) ∧
  (∀ k : GeometryClaim a d, claimRole (liftGeometryClaim a d k) = .geometry) ∧
  (∀ v : ValidView d, publicView (readQ a v) = publicView (readG a v))

theorem roles_preserved (a : Fin 2122) (d : ℕ) : rolesPreserved a d :=
  ⟨fun _ => rfl, fun _ => rfl, fun v => public_project _ _ v.val⟩

abbrev Laws (a : Fin 2122) (d : ℕ) :=
  F51Data (ValidView d) (ValidView d) (ValidView d) (ParentView QuantumValue d)
    (ValidView d) (ParentView GeometryValue d) (QuantumClaim a d) (GeometryClaim a d)
    (JointClaim d) Status Status Status (ValidView d)

/-- Full F51 data with static identity selected routes. All remaining laws
below are derived, not stored proof fields or input target assumptions. -/
def staticLaws (a : Fin 2122) (d : ℕ) : Laws a d where
  qU := id
  interpretA := id
  observeA := readQ a
  interpretB := id
  observeB := readG a
  πA := readQ a
  πB := readG a
  routeUA := id
  routeUB := id
  routeA := id
  routeB := id
  claimA := liftQuantumClaim a d
  claimB := liftGeometryClaim a d
  statusA := quantumStatus a d
  statusB := geometryStatus a d
  statusU := jointStatus a d
  translateA := id
  translateB := id
  parentFormed := ∀ v : ValidView d, v.val.ledger.Lawful ∧ ledgerMass v.val.ledger = 1
  rolePreserved := rolesPreserved a d
  residualPasses := crossResidual a

theorem static_laws_exact (a : Fin 2122) (d : ℕ) : (staticLaws a d).Exact := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ?_, ?_, ?_, roles_preserved a d, cross_residual_passes a⟩
  · exact fun v => v.property
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨quantum_status_lift a d, geometry_status_lift a d⟩

/-- The same application with the original paper's child quotient carriers
literally Q_X=q_X(J), rather than their ambient ParentView representations. -/
abbrev ReachedLaws (a : Fin 2122) (d : ℕ) :=
  F51Data (ValidView d) (ValidView d) (ValidView d) (Set.range (readQ a (d := d)))
    (ValidView d) (Set.range (readG a (d := d))) (QuantumClaim a d) (GeometryClaim a d)
    (JointClaim d) Status Status Status (ValidView d)

def reachedStaticLaws (a : Fin 2122) (d : ℕ) : ReachedLaws a d where
  qU := id
  interpretA := id
  observeA := reachedQ a
  interpretB := id
  observeB := reachedG a
  πA := reachedQ a
  πB := reachedG a
  routeUA := id
  routeUB := id
  routeA := id
  routeB := id
  claimA := liftQuantumClaim a d
  claimB := liftGeometryClaim a d
  statusA := quantumStatus a d
  statusB := geometryStatus a d
  statusU := jointStatus a d
  translateA := id
  translateB := id
  parentFormed := (staticLaws a d).parentFormed
  rolePreserved := rolesPreserved a d
  residualPasses := crossResidual a

theorem reached_static_laws_exact (a : Fin 2122) (d : ℕ) : (reachedStaticLaws a d).Exact := by
  exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, (fun v => v.property),
    ⟨fun _ => rfl, fun _ => rfl⟩, ⟨quantum_status_lift a d, geometry_status_lift a d⟩,
    roles_preserved a d, cross_residual_passes a⟩

abbrev Package (a : Fin 2122) (d : ℕ) (O : Type*) :=
  PackageData (ValidView d) (ValidView d) (ParentView QuantumValue d) (ParentView GeometryValue d)
    O (QuantumClaim a d) (GeometryClaim a d) (JointClaim d) Status Status Status (ValidView d)

/-- Original homogeneous-controller block alphabet. No zero/reset letter is
added here. Empty F51 routes are explicitly STATIC controls, not D1 actions. -/
def staticPackage (a : Fin 2122) (d : ℕ) : Package a d ℕ where
  laws := staticLaws a d
  liftA := (sectionQ a d).lift
  liftB := (sectionG a d).lift
  liftR x := x.val
  formedA := Set.range (sectionQ a d).lift
  formedB := Set.range (sectionG a d).lift
  formedR := Set.univ
  action n := validRun a n
  routeWordA := []
  routeWordB := []
  regimeDescription := "Full lawful complete event/controller carrier; exact native parents; original stored-program action; static empty F51 routes"
  auditEntries := [2008, 2056, 2089]

theorem static_sections (a : Fin 2122) (d : ℕ) : (staticPackage a d).Sections :=
  ⟨(sectionQ a d).section_law, (sectionG a d).section_law, fun _ => rfl⟩

theorem static_formed (a : Fin 2122) (d : ℕ) : (staticPackage a d).Formed := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact ((sectionQ a d).reconstruct_fixed_iff_range v).mpr hv
  · intro v hv
    exact ((sectionG a d).reconstruct_fixed_iff_range v).mpr hv
  · intro v _
    rfl

set_option maxRecDepth 16384 in
theorem static_declared (a : Fin 2122) (d : ℕ) : (staticPackage a d).Declared := by
  change
    ("Full lawful complete event/controller carrier; exact native parents; original stored-program action; static empty F51 routes" : String) ≠ "" ∧
      ([2008, 2056, 2089] : List Nat) ≠ []
  constructor
  · intro h
    have hchars :
        (['F', 'u', 'l', 'l', ' ', 'l', 'a', 'w', 'f', 'u', 'l', ' ',
          'c', 'o', 'm', 'p', 'l', 'e', 't', 'e', ' ',
          'e', 'v', 'e', 'n', 't', '/', 'c', 'o', 'n', 't', 'r', 'o', 'l', 'l', 'e', 'r', ' ',
          'c', 'a', 'r', 'r', 'i', 'e', 'r', ';', ' ',
          'e', 'x', 'a', 'c', 't', ' ', 'n', 'a', 't', 'i', 'v', 'e', ' ',
          'p', 'a', 'r', 'e', 'n', 't', 's', ';', ' ',
          'o', 'r', 'i', 'g', 'i', 'n', 'a', 'l', ' ',
          's', 't', 'o', 'r', 'e', 'd', '-', 'p', 'r', 'o', 'g', 'r', 'a', 'm', ' ',
          'a', 'c', 't', 'i', 'o', 'n', ';', ' ',
          's', 't', 'a', 't', 'i', 'c', ' ', 'e', 'm', 'p', 't', 'y', ' ',
          'F', '5', '1', ' ', 'r', 'o', 'u', 't', 'e', 's'] : List Char) = [] := by
      apply String.ofList_injective
      exact h
    exact List.cons_ne_nil 'F' _ hchars
  · exact List.cons_ne_nil 2008 [2056, 2089]

run_cmd do
  modify fun s : Lean.Elab.Command.State =>
    { s with maxRecDepth := Lean.maxRecDepth.get s.scopes.head!.opts }

theorem static_protocol_routes (a : Fin 2122) (d : ℕ) : (staticPackage a d).ProtocolRoutes :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem static_word_return (a : Fin 2122) (d : ℕ) (u : List ℕ) (v : ValidView d) :
    Packages.runWord (staticPackage a d).action u v = validRun a u.sum v := by
  induction u generalizing v with
  | nil => exact (validRun_zero a v).symm
  | cons n u ih =>
    change Packages.runWord (staticPackage a d).action u (validRun a n v) = validRun a (n + u.sum) v
    rw [ih]
    exact (validRun_add a n u.sum v).symm

/-- Every literal original native power word is stored and returned exactly;
the package action letter here is its NUMBER OF CONTROLLER TICKS, not a power. -/
theorem static_all_native_words (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    firstReadout (readQ a (Packages.runWord (staticPackage a u.length).action [u.length]
      (validInitializeWord a u t p))) = some (InputFamily.qQ a (runWord a u p)) ∧
    firstReadout (readG a (Packages.runWord (staticPackage a u.length).action [u.length]
      (validInitializeWord a u t p))) = some (InputFamily.qG InputCode.retainedK a (runWord a u p)) := by
  change firstReadout (qQ a (run a u.length (initializeWord a u t p))) = _ ∧
    firstReadout (qG a (run a u.length (initializeWord a u t p))) = _
  exact full_native_parent_return a u t p

theorem static_reconstructions_idempotent (a : Fin 2122) (d : ℕ) (v : ValidView d) :
    (staticPackage a d).EA ((staticPackage a d).EA v) = (staticPackage a d).EA v ∧
    (staticPackage a d).EB ((staticPackage a d).EB v) = (staticPackage a d).EB v ∧
    (staticPackage a d).ER ((staticPackage a d).ER v) = (staticPackage a d).ER v :=
  (staticPackage a d).reconstructions_idempotent (static_sections a d) v

theorem formed_sets_nonempty (a : Fin 2122) (d : ℕ) :
    (staticPackage a d).formedA.Nonempty ∧ (staticPackage a d).formedB.Nonempty ∧
      (staticPackage a d).formedR.Nonempty := by
  let v := initial d (BornCalculus.simplexPoint 0)
  let qa : Set.range (readQ a (d := d)) := ⟨readQ a v, v, rfl⟩
  let ga : Set.range (readG a (d := d)) := ⟨readG a v, v, rfl⟩
  exact ⟨⟨(sectionQ a d).lift qa, qa, rfl⟩,
    ⟨(sectionG a d).lift ga, ga, rfl⟩, ⟨v, Set.mem_univ v⟩⟩

theorem all_cases_common_refinement (a : Fin 2122) (d : ℕ) :
    CommonRefinement (readQ a (d := d)) (readG a) (id : ValidView d → ValidView d) :=
  (staticLaws a d).semantic_refinement_of_exact (static_laws_exact a d)

/-- Exact final clause of the inspected original F51 theorem. Injectivity of
the paired parents is NOT asserted: the equivalence is the theorem return. -/
theorem full_pairing_criterion (a : Fin 2122) (d : ℕ) :
    Function.Injective (Packages.pair (readQ a (d := d)) (readG a)) ↔
      ∀ v w : ValidView d, v = w ↔ readQ a v = readQ a w ∧ readG a v = readG a w :=
  (staticLaws a d).pairing_injective_iff_original_kernel (static_laws_exact a d).1 (fun v => ⟨v, rfl⟩)

/-- Lift the two explicitly constructed native sibling pairs to the ENTIRE
continued parents, at any table size, with identical initial public controller. -/
theorem case0_full_siblings (d : ℕ) : SiblingReadouts (readQ 0 (d := d)) (readG 0) := by
  apply (siblings_iff_opposite_splits _ _).mpr
  obtain ⟨⟨p,q,heQ,hnG⟩,⟨r,s,heG,hnQ⟩⟩ := case0_native_opposite_splits
  constructor
  · refine ⟨initial d p, initial d q, ?_, ?_⟩
    · exact equal_initial_parent (InputFamily.qQ 0) d (fun _ => 0) 0 0 p q heQ
    · intro he
      have hf := congrArg firstReadout he
      change firstReadout (project _ («initialize» d (fun _ => 0) 0 0 p)) =
        firstReadout (project _ («initialize» d (fun _ => 0) 0 0 q)) at hf
      rw [project_initialize, project_initialize] at hf
      exact hnG (Option.some.inj hf)
  · refine ⟨initial d r, initial d s, ?_, ?_⟩
    · exact equal_initial_parent (InputFamily.qG InputCode.retainedK 0) d (fun _ => 0) 0 0 r s heG
    · intro he
      have hf := congrArg firstReadout he
      change firstReadout (project _ («initialize» d (fun _ => 0) 0 0 r)) =
        firstReadout (project _ («initialize» d (fun _ => 0) 0 0 s)) at hf
      rw [project_initialize, project_initialize] at hf
      exact hnQ (Option.some.inj hf)

theorem case0_static_package_join (d : ℕ) : (staticPackage 0 d).PackageJoin := by
  refine ⟨static_sections 0 d, static_formed 0 d, static_laws_exact 0 d,
    static_protocol_routes 0 d, case0_full_siblings d, ?_, ?_, static_declared 0 d, ?_⟩
  · exact ⟨(static_sections 0 d).1, (static_sections 0 d).2.1⟩
  · exact ⟨(static_formed 0 d).1, (static_formed 0 d).2.1⟩
  · exact (staticLaws 0 d).commonRefinement_of_squares (static_laws_exact 0 d).1

theorem case0_static_parent_return (d : ℕ) (v : ValidView d) :
    readQ 0 ((staticPackage 0 d).ER v) = readQ 0 v ∧
    readG 0 ((staticPackage 0 d).ER v) = readG 0 v :=
  (staticPackage 0 d).parent_retention (case0_static_package_join d) v

/-- The owning stronger source gate is unchanged. Full parents share elapsed;
mixing source triples for elapsed0 and elapsed1 would force one state to have
both elapsed values. This does not obstruct the F51 Exact/PackageJoin proofs. -/
theorem no_full_independent_plan (a : Fin 2122) (d : ℕ) {P Q Z : Type*}
    (s : SourcePlan (ValidView d) (ParentView QuantumValue d) (ParentView GeometryValue d) P Q Z) :
    ¬ s.Independent (readQ a) (readG a) := by
  intro hi
  let p := BornCalculus.simplexPoint 0
  let v := initial d p
  let w : ValidView d := ⟨«initialize» d (fun _ => 0) 0 1 p, initial_lawful p⟩
  obtain ⟨⟨p0,q0,z0⟩, hv⟩ := hi.1 v
  obtain ⟨⟨p1,q1,z1⟩, hw⟩ := hi.1 w
  change s.prepare p0 q0 z0 = v at hv
  change s.prepare p1 q1 z1 = w at hw
  have hQ : readQ a (s.prepare p0 q1 z1) = readQ a v :=
    (hi.2.1 p0 q1 z1).trans ((hi.2.1 p0 q0 z0).symm.trans (congrArg (readQ a) hv))
  have hG : readG a (s.prepare p0 q1 z1) = readG a w :=
    (hi.2.2 p0 q1 z1).trans ((hi.2.2 p1 q1 z1).symm.trans (congrArg (readG a) hw))
  have ht0 := congrArg ParentView.elapsed hQ
  have ht1 := congrArg ParentView.elapsed hG
  change (s.prepare p0 q1 z1).val.elapsed = 0 at ht0
  change (s.prepare p0 q1 z1).val.elapsed = 1 at ht1
  omega

end SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents.F51Package

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_36
/- P2137 END 36 FullF51Package -/

/- P2137 BEGIN 37 ZeroControlPackage source-sha256=90c4418bd3aea46ca7fa16e3d800cd9feb29f9e0c21d8049d7471b938cc355c1 -/
section P2137_Segment_37

/-! UNCOMPILED SOURCE. This package EXPLICITLY names the P2008 lawful zero
control in addition to homogeneous controller advances. F51 grants no extra
operation. Original stored-program equivalence has its exact zero-instruction
hypothesis; a general table is never assumed to emit/reset to zero. -/
noncomputable section
open scoped ENNReal
namespace SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents.F51Package
open SixBirdsQGGR.Substrate SixBirdsQGGR.Packages

def lawfulZero (a : Fin 2122) {d : ℕ} (v : ValidView d) : ValidView d :=
  ⟨zeroTick a v.val, (zero_tick_lawful a v.val v.property.1).1,
    (zero_tick_lawful a v.val v.property.1).2.trans v.property.2⟩

theorem zero_controller_return (a : Fin 2122) {d : ℕ} (v : ValidView d)
    (h : v.val.table v.val.phase = 0) : lawfulZero a v = validRun a 1 v := by
  apply Subtype.ext
  exact (zero_instruction_step a v.val h).symm

theorem zero_route_nonidentity (a : Fin 2122) {d : ℕ} (v : ValidView d) : lawfulZero a v ≠ v := by
  intro he
  have ht := congrArg (fun w : ValidView d => w.val.elapsed) he
  change v.val.elapsed + 1 = v.val.elapsed at ht
  omega

inductive Operation where
  | advance : ℕ → Operation
  | zeroPower : Operation
  deriving DecidableEq

def action (a : Fin 2122) {d : ℕ} : Operation → ValidView d → ValidView d
  | .advance n => validRun a n
  | .zeroPower => lawfulZero a

def zeroLaws (a : Fin 2122) (d : ℕ) : Laws a d :=
  { staticLaws a d with
    routeUA := lawfulZero a
    routeUB := lawfulZero a
    routeA := zeroParentTick
    routeB := zeroParentTick }

theorem zero_laws_exact (a : Fin 2122) (d : ℕ) : (zeroLaws a d).Exact := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, (fun v => v.property), ⟨?_, ?_⟩,
    ⟨quantum_status_lift a d, geometry_status_lift a d⟩, roles_preserved a d, cross_residual_passes a⟩
  · intro v
    exact zero_tick_square (InputFamily.qQ a) a v.val
  · intro v
    exact zero_tick_square (InputFamily.qG InputCode.retainedK a) a v.val

def reachedZeroQ (a : Fin 2122) (d : ℕ) (y : Set.range (readQ a (d := d))) :
    Set.range (readQ a (d := d)) :=
  ⟨zeroParentTick y.val, lawfulZero a ((sectionQ a d).lift y),
    (zero_tick_square (InputFamily.qQ a) a ((sectionQ a d).lift y).val).trans
      (congrArg zeroParentTick ((sectionQ a d).section_law y))⟩
def reachedZeroG (a : Fin 2122) (d : ℕ) (y : Set.range (readG a (d := d))) :
    Set.range (readG a (d := d)) :=
  ⟨zeroParentTick y.val, lawfulZero a ((sectionG a d).lift y),
    (zero_tick_square (InputFamily.qG InputCode.retainedK a) a ((sectionG a d).lift y).val).trans
      (congrArg zeroParentTick ((sectionG a d).section_law y))⟩

def reachedZeroLaws (a : Fin 2122) (d : ℕ) : ReachedLaws a d :=
  { reachedStaticLaws a d with
    routeUA := lawfulZero a
    routeUB := lawfulZero a
    routeA := reachedZeroQ a d
    routeB := reachedZeroG a d }

theorem reached_zero_laws_exact (a : Fin 2122) (d : ℕ) : (reachedZeroLaws a d).Exact := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, (fun v => v.property), ⟨?_, ?_⟩,
    ⟨quantum_status_lift a d, geometry_status_lift a d⟩, roles_preserved a d, cross_residual_passes a⟩
  · intro v
    apply Subtype.ext
    exact zero_tick_square (InputFamily.qQ a) a v.val
  · intro v
    apply Subtype.ext
    exact zero_tick_square (InputFamily.qG InputCode.retainedK a) a v.val

def zeroPackage (a : Fin 2122) (d : ℕ) : Package a d Operation where
  laws := zeroLaws a d
  liftA := (sectionQ a d).lift
  liftB := (sectionG a d).lift
  liftR x := x.val
  formedA := Set.range (sectionQ a d).lift
  formedB := Set.range (sectionG a d).lift
  formedR := Set.univ
  action := action a
  routeWordA := [.zeroPower]
  routeWordB := [.zeroPower]
  regimeDescription := "Full lawful complete event/controller carrier; exact native parents; homogeneous advances plus explicitly declared P2008 zero-power control"
  auditEntries := [2008, 2056, 2089]

theorem zero_sections (a : Fin 2122) (d : ℕ) : (zeroPackage a d).Sections := static_sections a d
theorem zero_formed (a : Fin 2122) (d : ℕ) : (zeroPackage a d).Formed := static_formed a d
set_option maxRecDepth 16384 in
theorem zero_declared (a : Fin 2122) (d : ℕ) : (zeroPackage a d).Declared := by
  change
    ("Full lawful complete event/controller carrier; exact native parents; homogeneous advances plus explicitly declared P2008 zero-power control" : String) ≠ "" ∧
      ([2008, 2056, 2089] : List Nat) ≠ []
  constructor
  · intro h
    have hchars :
        (['F', 'u', 'l', 'l', ' ', 'l', 'a', 'w', 'f', 'u', 'l', ' ',
          'c', 'o', 'm', 'p', 'l', 'e', 't', 'e', ' ',
          'e', 'v', 'e', 'n', 't', '/', 'c', 'o', 'n', 't', 'r', 'o', 'l', 'l', 'e', 'r', ' ',
          'c', 'a', 'r', 'r', 'i', 'e', 'r', ';', ' ',
          'e', 'x', 'a', 'c', 't', ' ', 'n', 'a', 't', 'i', 'v', 'e', ' ',
          'p', 'a', 'r', 'e', 'n', 't', 's', ';', ' ',
          'h', 'o', 'm', 'o', 'g', 'e', 'n', 'e', 'o', 'u', 's', ' ',
          'a', 'd', 'v', 'a', 'n', 'c', 'e', 's', ' ', 'p', 'l', 'u', 's', ' ',
          'e', 'x', 'p', 'l', 'i', 'c', 'i', 't', 'l', 'y', ' ',
          'd', 'e', 'c', 'l', 'a', 'r', 'e', 'd', ' ',
          'P', '2', '0', '0', '8', ' ', 'z', 'e', 'r', 'o', '-', 'p', 'o', 'w', 'e', 'r', ' ',
          'c', 'o', 'n', 't', 'r', 'o', 'l'] : List Char) = [] := by
      apply String.ofList_injective
      exact h
    exact List.cons_ne_nil 'F' _ hchars
  · exact List.cons_ne_nil 2008 [2056, 2089]

run_cmd do
  modify fun s : Lean.Elab.Command.State =>
    { s with maxRecDepth := Lean.maxRecDepth.get s.scopes.head!.opts }

theorem zero_protocol_routes (a : Fin 2122) (d : ℕ) : (zeroPackage a d).ProtocolRoutes :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem case0_zero_package_join (d : ℕ) : (zeroPackage 0 d).PackageJoin := by
  refine ⟨zero_sections 0 d, zero_formed 0 d, zero_laws_exact 0 d,
    zero_protocol_routes 0 d, case0_full_siblings d, ?_, ?_, zero_declared 0 d, ?_⟩
  · exact ⟨(zero_sections 0 d).1, (zero_sections 0 d).2.1⟩
  · exact ⟨(zero_formed 0 d).1, (zero_formed 0 d).2.1⟩
  · exact (zeroLaws 0 d).commonRefinement_of_squares (zero_laws_exact 0 d).1

/-- Every finite word in the explicitly declared alphabet returns a lawful
normalized full join state. The residual is checked on that actual state. -/
theorem all_control_words_residual (a : Fin 2122) (d : ℕ) (u : List Operation) (v : ValidView d) :
    crossResidual a (Packages.runWord (zeroPackage a d).action u v) :=
  cross_residual_passes a _

/-- Exact native power-0 instrument return, with BOTH outcome atoms and the
zero failure branch retained. This initial table is literally all zero. -/
theorem zero_initial_parent {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (d : ℕ) (p : Preparation) :
    project read (lawfulZero a (initial d p)).val =
      ⟨[⟨[⟨0,true⟩],1,0,some (read p)⟩, ⟨[⟨0,false⟩],0,0,none⟩],
        (fun _ => 0), phaseNext (0 : Fin (d+1)), 1, [0]⟩ := by
  change project read (zeroTick a («initialize» d (fun _ => 0) 0 0 p)) = _
  rw [zero_tick_square, project_initialize]
  rfl

theorem zero_initial_is_original_step (a : Fin 2122) (d : ℕ) (p : Preparation) :
    lawfulZero a (initial d p) = validRun a 1 (initial d p) :=
  zero_controller_return a (initial d p) rfl

/-- A concrete availability family, with no table reset: wordTable ALREADY
stores its zero fallback at the final sentinel slot. After the literal word
the original controller is at that slot, for every case/word/preparation. -/
theorem completed_word_zero_instruction (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    (run a u.length (initializeWord a u t p)).table
      (run a u.length (initializeWord a u t p)).phase = 0 := by
  rw [run_table]
  change u.getD (run a u.length (initializeWord a u t p)).phase.val 0 = 0
  rw [word_phase_prefix a u t p u.length le_rfl]
  exact List.getD_eq_default u 0 le_rfl

/-- Exact nonempty return to the ORIGINAL homogeneous controller, on the
declared reached endpoint family only. This family is not asserted invariant
under a second zero instruction or arbitrary positive updates. -/
theorem zero_after_completed_word_is_original (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    lawfulZero a (validRun a u.length (validInitializeWord a u t p)) =
      validRun a (u.length + 1) (validInitializeWord a u t p) := by
  exact (zero_controller_return a _ (completed_word_zero_instruction a u t p)).trans
    (validRun_add a u.length 1 (validInitializeWord a u t p)).symm

theorem original_endpoint_parent_square {Y : Type*} (read : Preparation → Y)
    (a : Fin 2122) (u : List ℕ) (t : ℕ) (p : Preparation) :
    project read (run a (u.length + 1) (initializeWord a u t p)) =
      zeroParentTick (project read (run a u.length (initializeWord a u t p))) :=
  zero_instruction_parent_square read a (run a u.length (initializeWord a u t p))
    (completed_word_zero_instruction a u t p)

/-- The optional control does not create an autonomous route for the positive
controller letter. The actual P2008 separate-parent witnesses are unchanged. -/
theorem positive_advance_quantum_split (m t : ℕ) :
    ∃ v w : ValidView 1, readQ 0 v = readQ 0 w ∧
      readQ 0 ((zeroPackage 0 1).action (.advance 1) v) ≠
        readQ 0 ((zeroPackage 0 1).action (.advance 1) w) :=
  quantum_valid_parent_split m t

theorem positive_advance_geometry_split (m t : ℕ) :
    ∃ v w : ValidView 1, readG 0 v = readG 0 w ∧
      readG 0 ((zeroPackage 0 1).action (.advance 1) v) ≠
        readG 0 ((zeroPackage 0 1).action (.advance 1) w) :=
  geometry_valid_parent_split m t

theorem positive_advance_no_quantum_route (t : ℕ) :
    ¬ ∃ R : ParentView QuantumValue 1 → ParentView QuantumValue 1,
      ∀ v : ValidView 1, readQ 0 ((zeroPackage 0 1).action (.advance 1) v) = R (readQ 0 v) :=
  homogeneous_step_no_quantum_route t

theorem positive_advance_no_geometry_route (t : ℕ) :
    ¬ ∃ R : ParentView GeometryValue 1 → ParentView GeometryValue 1,
      ∀ v : ValidView 1, readG 0 ((zeroPackage 0 1).action (.advance 1) v) = R (readG 0 v) :=
  homogeneous_step_no_geometry_route t

/-- All literal positive-total native words retain the separate quantum
obstruction on the original homogeneous-controller package. -/
theorem positive_word_no_quantum_route (u : List ℕ) (hu : 0 < u.sum) (t : ℕ) :
    ¬ ∃ R : ParentView QuantumValue u.length → ParentView QuantumValue u.length,
      ∀ v : ValidView u.length,
        readQ 0 (Packages.runWord (staticPackage 0 u.length).action [u.length] v) = R (readQ 0 v) := by
  obtain ⟨p,q,he,hn,_,_⟩ := quantum_full_word_split u hu t
  rintro ⟨R,hR⟩
  exact hn ((hR (validInitializeWord 0 u t p)).trans
    ((congrArg R he).trans (hR (validInitializeWord 0 u t q)).symm))

theorem positive_word_no_geometry_route (u : List ℕ) (hu : 0 < u.sum) (t : ℕ) :
    ¬ ∃ R : ParentView GeometryValue u.length → ParentView GeometryValue u.length,
      ∀ v : ValidView u.length,
        readG 0 (Packages.runWord (staticPackage 0 u.length).action [u.length] v) = R (readG 0 v) := by
  obtain ⟨he,hn,_,_⟩ := geometry_full_word_split u hu t
  rintro ⟨R,hR⟩
  exact hn ((hR (validInitializeWord 0 u t (BornCalculus.simplexPoint 0))).trans
    ((congrArg R he).trans (hR (validInitializeWord 0 u t (BornCalculus.simplexPoint 4))).symm))

theorem positive_word_no_reached_quantum_route (u : List ℕ) (hu : 0 < u.sum) (t : ℕ) :
    ¬ ∃ R : Set.range (readQ 0 (d := u.length)) → Set.range (readQ 0 (d := u.length)),
      ∀ v : ValidView u.length,
        reachedQ 0 (Packages.runWord (staticPackage 0 u.length).action [u.length] v) = R (reachedQ 0 v) := by
  obtain ⟨p,q,he,hn,_,_⟩ := quantum_full_word_split u hu t
  apply no_route_of_split (reachedQ 0 (d := u.length))
    (Packages.runWord (staticPackage 0 u.length).action [u.length])
    (validInitializeWord 0 u t p) (validInitializeWord 0 u t q)
  · exact Subtype.ext he
  · intro hx
    exact hn (congrArg Subtype.val hx)

theorem positive_word_no_reached_geometry_route (u : List ℕ) (hu : 0 < u.sum) (t : ℕ) :
    ¬ ∃ R : Set.range (readG 0 (d := u.length)) → Set.range (readG 0 (d := u.length)),
      ∀ v : ValidView u.length,
        reachedG 0 (Packages.runWord (staticPackage 0 u.length).action [u.length] v) = R (reachedG 0 v) := by
  obtain ⟨he,hn,_,_⟩ := geometry_full_word_split u hu t
  apply no_route_of_split (reachedG 0 (d := u.length))
    (Packages.runWord (staticPackage 0 u.length).action [u.length])
    (validInitializeWord 0 u t (BornCalculus.simplexPoint 0))
    (validInitializeWord 0 u t (BornCalculus.simplexPoint 4))
  · exact Subtype.ext he
  · intro hx
    exact hn (congrArg Subtype.val hx)

end SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents.F51Package

/- P2137 explicit closes for original EOF-open anonymous sections. -/
end
end P2137_Segment_37
/- P2137 END 37 ZeroControlPackage -/

/- P2294 BEGIN 38 ExactInverseAncestry source-sha256=8ca958a9e1d812c6345defc1451e4f1d360866b453310abe0e8d6fb11d2830b6 -/
section P2294_Segment_38

/-! UNEXECUTED SOURCE. The import is the exact P2193/full37 scientific Source
selected in FROZEN_INPUTS.sha256, not an assertion of an accepted object.
Actual case0, all real Preparation points, original complete ledger/controller.
The inverse uses ONLY actual schedule.sum and the first original alive vector.
Existential image witnesses are used in proofs, never selected by the readout.
No current-parent/source/payment/TrackB/full139 certificate is asserted.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.NativeInverseAncestry
open SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass
open SixBirdsQGGR.Substrate.TrackAContinuation.CompleteEventMass.EventParents

abbrev Preparation := InputFamily.Preparation

/-- Total on raw original ledgers, with a fixed zero default. -/
def firstAlive : Ledger → Vector
  | [] => fun _ => 0
  | b :: _ => b.alive

/-- Explicit native inverse; no preparation or reconstruction witness is read. -/
def inverseReadout (N : ℕ) (b : Vector) : Vector := fun j =>
  scale 0 ^ N * Retained.raw ((InputCode.retainedK 0 ^ N)⁻¹) b j

theorem inverse_survive (N : ℕ) (x : Vector) :
    inverseReadout N (survive 0 N x) = x := by
  have hc : scale 0 ^ N ≠ 0 := (pow_pos (scale_positive 0) N).ne'
  have hd : IsUnit (InputCode.retainedK 0 ^ N).det :=
    isUnit_iff_ne_zero.mpr
      (TrackAContinuation.NativeKernel.original_power_determinant_ne_zero N)
  have hi : InputCode.retainedK 0 ^ N * (InputCode.retainedK 0 ^ N)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hd
  funext j
  change scale 0 ^ N * Retained.raw ((InputCode.retainedK 0 ^ N)⁻¹)
    (survive 0 N x) j = x j
  rw [survive_raw_power, TrackAContinuation.raw_div,
    ← TrackAContinuation.raw_mul, hi]
  rw [show Retained.raw (1 : Retained.Kernel) x j = x j by
    simp [Retained.raw, Matrix.one_apply]]
  simpa only [mul_div_assoc] using (mul_div_cancel_left₀ (x j) hc)

/-- The actual all-true atom is first, not found by a choice/search operation. -/
theorem firstAlive_ledgerWord (u : List ℕ) (p : Preparation) :
    firstAlive (ledgerWord 0 u (initialLedger p)) = survive 0 u.sum p.val := by
  obtain ⟨tail, ht⟩ := ledgerWord_success_first 0 u (initialAtom p) []
  change firstAlive (ledgerWord 0 u [initialAtom p]) = _
  rw [ht]
  change (selected 0 (successReports u) (initialAtom p)).alive = _
  exact (selected_success_alive 0 u (initialAtom p)).trans
    (surviveWord_sum 0 u p.val)

/-- This definition is total on raw Views and does not inspect an image proof. -/
def ancestralVector {d : ℕ} (v : View d) : Vector :=
  inverseReadout v.schedule.sum (firstAlive v.ledger)

/-- Strong helper: arbitrary stored table and initial phase, original schedule. -/
theorem ancestralVector_run_initialize (d : ℕ) (table : Fin (d+1) → ℕ)
    (phase : Fin (d+1)) (t n : ℕ) (p : Preparation) :
    ancestralVector (run 0 n («initialize» d table phase t p)) = p.val := by
  let v := «initialize» d table phase t p
  have hs : (run 0 n v).schedule = emitted 0 n v := by
    simpa only [v, «initialize», List.nil_append] using run_schedule 0 n v
  have hl : (run 0 n v).ledger = ledgerWord 0 (emitted 0 n v) (initialLedger p) :=
    run_ledger_word 0 n v
  change inverseReadout (run 0 n v).schedule.sum
    (firstAlive (run 0 n v).ledger) = p.val
  rw [hs, hl, firstAlive_ledgerWord]
  exact inverse_survive _ p.val

/-- Lawfulness is DERIVED from the original initial ledger. -/
def initial (d m t : ℕ) (p : Preparation) : ValidView d :=
  ⟨«initialize» d (fun _ => m) 0 t p, initial_lawful p⟩

def endpoint (d m t n : ℕ) (p : Preparation) : ValidView d :=
  validRun 0 n (initial d m t p)

/-- Literal continued image, including n=0 and every original Preparation.
The membership proof is erased; the actual state contains no source tag. -/
def Regime (d m t : ℕ) :=
  {v : ValidView d // ∃ n : ℕ, ∃ p : Preparation, v = endpoint d m t n p}

def enter (d m t n : ℕ) (p : Preparation) : Regime d m t :=
  ⟨endpoint d m t n p, n, p, rfl⟩

theorem ancestralVector_endpoint (d m t n : ℕ) (p : Preparation) :
    ancestralVector (endpoint d m t n p).val = p.val := by
  exact ancestralVector_run_initialize d (fun _ => m) 0 t n p

theorem ancestralVector_nonnegative {d m t : ℕ} (v : Regime d m t) :
    ∀ i, 0 ≤ ancestralVector v.val.val i := by
  obtain ⟨n, p, hv⟩ := v.property
  rw [hv, ancestralVector_endpoint]
  exact p.property.1

theorem ancestralVector_sum_one {d m t : ℕ} (v : Regime d m t) :
    (∑ i, ancestralVector v.val.val i) = 1 := by
  obtain ⟨n, p, hv⟩ := v.property
  rw [hv, ancestralVector_endpoint]
  exact p.property.2

/-- Original simplex point, obtained by the explicit inverse, not Classical.choose. -/
def ancestralPreparation {d m t : ℕ} (v : Regime d m t) : Preparation :=
  ⟨ancestralVector v.val.val, ancestralVector_nonnegative v, ancestralVector_sum_one v⟩

theorem ancestralPreparation_enter (d m t n : ℕ) (p : Preparation) :
    ancestralPreparation (enter d m t n p) = p := by
  apply Subtype.ext
  exact ancestralVector_endpoint d m t n p

/-- Closure under the ACTUAL original positive-tick controller (k counts ticks).
No native reinitialization is performed, and the entire ledger is retained. -/
def advance {d m t : ℕ} (k : ℕ) (v : Regime d m t) : Regime d m t :=
  ⟨validRun 0 k v.val, by
    obtain ⟨n, p, hv⟩ := v.property
    refine ⟨n+k, p, ?_⟩
    rw [hv]
    exact (validRun_add 0 n k (initial d m t p)).symm⟩

theorem advance_zero {d m t : ℕ} (v : Regime d m t) : advance 0 v = v := by
  apply Subtype.ext
  exact validRun_zero 0 v.val

theorem advance_add {d m t : ℕ} (n k : ℕ) (v : Regime d m t) :
    advance (n+k) v = advance k (advance n v) := by
  apply Subtype.ext
  exact validRun_add 0 n k v.val

theorem advance_enter (d m t n k : ℕ) (p : Preparation) :
    advance k (enter d m t n p) = enter d m t (n+k) p := by
  apply Subtype.ext
  exact (validRun_add 0 n k (initial d m t p)).symm

theorem ancestralPreparation_advance {d m t : ℕ} (k : ℕ) (v : Regime d m t) :
    ancestralPreparation (advance k v) = ancestralPreparation v := by
  obtain ⟨n, p, hv⟩ := v.property
  have he : v = enter d m t n p := Subtype.ext hv
  simp only [he, advance_enter, ancestralPreparation_enter]

theorem ancestralVector_advance {d m t : ℕ} (k : ℕ) (v : Regime d m t) :
    ancestralVector (advance k v).val.val = ancestralVector v.val.val :=
  congrArg Subtype.val (ancestralPreparation_advance k v)

/-- The declared chronological alphabet is Nat: each letter executes that many
original constant-m ticks. This is NOT a freely changed native-power program. -/
def chronological {d m t : ℕ} (u : List ℕ) (v : Regime d m t) : Regime d m t :=
  Packages.runWord advance u v

theorem chronological_eq {d m t : ℕ} (u : List ℕ) (v : Regime d m t) :
    chronological u v = advance u.sum v := by
  induction u generalizing v with
  | nil => exact (advance_zero v).symm
  | cons k u ih =>
    change chronological u (advance k v) = advance (k+u.sum) v
    rw [ih]
    exact (advance_add k u.sum v).symm

/-- Every original ledger/controller field returns to the SAME execution. -/
theorem chronological_original_return {d m t : ℕ} (u : List ℕ) (v : Regime d m t) :
    (chronological u v).val = validRun 0 u.sum v.val := by
  rw [chronological_eq]
  rfl

theorem ancestralPreparation_chronological {d m t : ℕ}
    (u : List ℕ) (v : Regime d m t) :
    ancestralPreparation (chronological u v) = ancestralPreparation v := by
  rw [chronological_eq]
  exact ancestralPreparation_advance _ v

theorem emitted_constant (d m t n : ℕ) (p : Preparation) :
    emitted 0 n («initialize» d (fun _ => m) 0 t p) = List.replicate n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change emitted 0 n («initialize» d (fun _ => m) 0 t p) ++
      [(run 0 n («initialize» d (fun _ => m) 0 t p)).table
        (run 0 n («initialize» d (fun _ => m) 0 t p)).phase] = _
    rw [ih, run_table]
    change List.replicate n m ++ [m] = List.replicate (n+1) m
    exact List.replicate_succ'.symm

theorem endpoint_table (d m t n : ℕ) (p : Preparation) :
    (endpoint d m t n p).val.table = fun _ => m := by
  exact run_table 0 n («initialize» d (fun _ => m) 0 t p)

theorem endpoint_elapsed (d m t n : ℕ) (p : Preparation) :
    (endpoint d m t n p).val.elapsed = t+n := by
  exact run_elapsed 0 n («initialize» d (fun _ => m) 0 t p)

theorem endpoint_schedule (d m t n : ℕ) (p : Preparation) :
    (endpoint d m t n p).val.schedule = List.replicate n m := by
  change (run 0 n («initialize» d (fun _ => m) 0 t p)).schedule = _
  rw [run_schedule]
  change [] ++ emitted 0 n («initialize» d (fun _ => m) 0 t p) = _
  simpa only [List.nil_append] using emitted_constant d m t n p

/-- Explicit phase recursion retains wrapping at the original depth d. -/
noncomputable def phaseAfter (d : ℕ) : ℕ → Fin (d+1)
  | 0 => 0
  | n+1 => TrackAContinuation.phaseNext (phaseAfter d n)

theorem endpoint_phase (d m t n : ℕ) (p : Preparation) :
    (endpoint d m t n p).val.phase = phaseAfter d n := by
  change (run 0 n («initialize» d (fun _ => m) 0 t p)).phase = phaseAfter d n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg TrackAContinuation.phaseNext ih

theorem endpoint_native_exponent (d m t n : ℕ) (p : Preparation) :
    (endpoint d m t n p).val.schedule.sum = n*m := by
  rw [endpoint_schedule]
  exact List.sum_replicate_nat

theorem endpoint_firstAlive (d m t n : ℕ) (p : Preparation) :
    firstAlive (endpoint d m t n p).val.ledger = survive 0 (n*m) p.val := by
  change firstAlive (run 0 n («initialize» d (fun _ => m) 0 t p)).ledger = _
  rw [run_ledger_word, emitted_constant]
  change firstAlive (ledgerWord 0 (List.replicate n m) (initialLedger p)) = _
  rw [firstAlive_ledgerWord, List.sum_replicate_nat]

/-- The ACTUAL public clock determines n; no chosen image witness is used. -/
def tickCount {d m t : ℕ} (v : Regime d m t) : ℕ := v.val.val.elapsed-t

theorem tickCount_enter (d m t n : ℕ) (p : Preparation) :
    tickCount (enter d m t n p) = n := by
  change (endpoint d m t n p).val.elapsed-t = n
  rw [endpoint_elapsed]
  omega

/-- Full initialized raw View: original p, table, phase0, elapsed t, schedule[]. -/
def restoredInitial {d m t : ℕ} (v : Regime d m t) : View d :=
  «initialize» d (fun _ => m) 0 t (ancestralPreparation v)

theorem restoredInitial_enter (d m t n : ℕ) (p : Preparation) :
    restoredInitial (enter d m t n p) = «initialize» d (fun _ => m) 0 t p := by
  unfold restoredInitial
  rw [ancestralPreparation_enter]

theorem restoredInitial_advance {d m t : ℕ} (k : ℕ) (v : Regime d m t) :
    restoredInitial (advance k v) = restoredInitial v := by
  unfold restoredInitial
  rw [ancestralPreparation_advance]

def replay {d m t : ℕ} (v : Regime d m t) : View d :=
  run 0 (tickCount v) (restoredInitial v)

/-- Recovers EVERY original current record field, including the whole ledger. -/
theorem replay_enter (d m t n : ℕ) (p : Preparation) :
    replay (enter d m t n p) = (endpoint d m t n p).val := by
  unfold replay
  rw [tickCount_enter, restoredInitial_enter]
  rfl

theorem replay_return {d m t : ℕ} (v : Regime d m t) : replay v = v.val.val := by
  obtain ⟨n, p, hv⟩ := v.property
  have he : v = enter d m t n p := Subtype.ext hv
  rw [he]
  exact replay_enter d m t n p

theorem replayed_parent_return {Y : Type*} (read : Preparation → Y)
    {d m t : ℕ} (v : Regime d m t) :
    project read (replay v) = project read v.val.val := by
  rw [replay_return]

/-- Generic full ParentView return pays every field, for ANY actual native read. -/
theorem restored_parent_enter {Y : Type*} (read : Preparation → Y)
    (d m t n : ℕ) (p : Preparation) :
    project read (restoredInitial (enter d m t n p)) =
      ⟨[⟨[],1,0,some (read p)⟩], (fun _ => m), 0, t, []⟩ := by
  rw [restoredInitial_enter]
  exact project_initialize read d (fun _ => m) 0 t p

theorem restored_parent_advance {Y : Type*} (read : Preparation → Y)
    {d m t : ℕ} (k : ℕ) (v : Regime d m t) :
    project read (restoredInitial (advance k v)) = project read (restoredInitial v) := by
  rw [restoredInitial_advance]

theorem restored_parent_chronological {Y : Type*} (read : Preparation → Y)
    {d m t : ℕ} (u : List ℕ) (v : Regime d m t) :
    project read (restoredInitial (chronological u v)) = project read (restoredInitial v) := by
  rw [chronological_eq]
  exact restored_parent_advance read _ v

/-- Specialization to BOTH original full quantum/geometric initial parents. -/
theorem restored_actual_parents_enter (d m t n : ℕ) (p : Preparation) :
    qQ 0 (restoredInitial (enter d m t n p)) =
      qQ 0 («initialize» d (fun _ => m) 0 t p) ∧
    qG 0 (restoredInitial (enter d m t n p)) =
      qG 0 («initialize» d (fun _ => m) 0 t p) := by
  rw [restoredInitial_enter]
  exact ⟨rfl,rfl⟩

theorem restored_actual_parents_chronological {d m t : ℕ}
    (u : List ℕ) (v : Regime d m t) :
    qQ 0 (restoredInitial (chronological u v)) = qQ 0 (restoredInitial v) ∧
    qG 0 (restoredInitial (chronological u v)) = qG 0 (restoredInitial v) := by
  have h : restoredInitial (chronological u v) = restoredInitial v := by
    unfold restoredInitial
    rw [ancestralPreparation_chronological]
  rw [h]
  exact ⟨rfl,rfl⟩

end SixBirdsQGGR.Substrate.NativeInverseAncestry
end

end P2294_Segment_38
/- P2294 END 38 ExactInverseAncestry -/

/- P2340 BEGIN 39 PositiveCofactorPair source-sha256=6e54103775c5b7a8d6015fae8011e76b32af2e10930dfcafe8ff829bbd629f9a -/
section P2340_Segment_39

/-! P2302 mathematical SOURCE ONLY. The event import means Root's actual
P2294 full38 Source302413da, not an accepted binary provider. Root must use a
legitimate fresh Source assembly/import route. No typing or axiom audit is
claimed here. The only concrete certificate premise in the final theorem is
determinant_ne_zero for the ACTUAL displayed5x5 cofactor operator. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsQGGR.Substrate.PositiveCofactorPair
open Retained
open TrackAContinuation (raw_mul raw_div phaseNext)
open TrackAContinuation.CompleteEventMass
open TrackAContinuation.CompleteEventMass.EventParents

abbrev V := Fin 32 → ℝ
abbrev Prep := InputFamily.Preparation
def K : Retained.Kernel := InputCode.retainedK 0
def R : Retained.Kernel := K⁻¹
def uniform : Prep := ⟨fun _ => 1/32,by constructor <;> norm_num⟩
def qbase : V := raw K uniform.val
def a (i : Fin 32) : ℝ := Real.sqrt (qbase i)
def h : V := rows R
def r : V := rows K
def w : V := (InputFamily.frame 0).w
def wire : Fin 5 → Fin 32 := ![0,4,8,16,24]

/-- Original raw K, original inverse row masses and actual centered Born weights.
The last row is the actual next-success mass response, not a desired pair. -/
def B : Matrix (Fin 5) (Fin 5) ℝ := fun k j =>
  ![a (wire j),h (wire j)*a (wire j),1,w (wire j),a (wire j)*r (wire j)] k

/-- A rational certificate can use a concrete H with a checked K*H=1 equation.
The next theorem proves its equality to the actual inverse row-sum vector. -/
def BWithH (H : V) : Matrix (Fin 5) (Fin 5) ℝ := fun k j =>
  ![a (wire j),H (wire j)*a (wire j),1,w (wire j),a (wire j)*r (wire j)] k

/-- Column4 of the adjugate is exactly the alternating4x4 cofactor vector. -/
def c (j : Fin 5) : ℝ := Matrix.adjugate B j 4
def v (i : Fin 32) : ℝ := ∑ j : Fin 5,if i=wire j then c j else 0

theorem c_cofactor (j : Fin 5) :
    c j=(-1 : ℝ)^(4+j.val)*(B.submatrix (4 : Fin 5).succAbove j.succAbove).det := by
  simpa only [c] using Matrix.adjugate_fin_succ_eq_det_submatrix B j (4 : Fin 5)

theorem K_R : K*R=1 :=
  Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr TrackAContinuation.NativeKernel.original_determinant_ne_zero)
theorem R_K : R*K=1 :=
  Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr TrackAContinuation.NativeKernel.original_determinant_ne_zero)

theorem inverse_rows_eq_of_equation (H : V)
    (equation : Matrix.mulVec K H=fun _ => 1) : H=h := by
  have he := congrArg (Matrix.mulVec R) equation
  rw [Matrix.mulVec_mulVec,R_K,Matrix.one_mulVec] at he
  change H=rows R
  funext i
  have hi := congrFun he i
  change H i=∑ j,R i j*(1:ℝ) at hi
  change H i=∑ j,R i j
  simpa only [mul_one] using hi

theorem concrete_determinant_bridge (H : V)
    (equation : Matrix.mulVec K H=fun _ => 1)
    (finite_determinant : (BWithH H).det≠0) : B.det≠0 := by
  have hh := inverse_rows_eq_of_equation H equation
  simpa only [hh,BWithH,B] using finite_determinant

theorem raw_one (x : V) : raw (1 : Retained.Kernel) x=x := by
  funext j
  simp [raw,Matrix.one_apply]

theorem qbase_positive (j : Fin 32) : 0<qbase j := by
  have hb : (1/32:ℝ)*K j j≤∑ i,uniform.val i*K i j := by
    simpa only [uniform] using Finset.single_le_sum
      (fun i (_ : i ∈ Finset.univ) => mul_nonneg
        (show (0:ℝ)≤1/32 by norm_num) (InputCode.retained_nonnegative 0 i j))
      (Finset.mem_univ j)
  exact lt_of_lt_of_le (mul_pos (by norm_num) (TrackAContinuation.NativeKernel.original_diagonal_positive j)) hb

theorem a_positive (j : Fin 32) : 0<a j := Real.sqrt_pos.mpr (qbase_positive j)
theorem a_square (j : Fin 32) : (a j)^2=qbase j := Real.sq_sqrt (qbase_positive j).le

/-- A finite rational interval proof may instantiate lo/hi by rational casts;
the conclusion concerns the actual original real square root. -/
theorem actual_root_interval (j : Fin 5) (lo hi : ℝ)
    (hlo : 0≤lo) (hhi : 0≤hi) (hlsq : lo^2≤qbase (wire j))
    (husq : qbase (wire j)≤hi^2) : lo≤a (wire j) ∧ a (wire j)≤hi :=
  BornCalculus.sqrt_bounds_of_squared_bounds _ _ _ hlo hhi hlsq husq

theorem undo_base : raw R (fun i => (a i)^2)=uniform.val := by
  simp_rw [a_square]
  change raw R (raw K uniform.val)=uniform.val
  funext j
  rw [← raw_mul,K_R]
  exact congrFun (raw_one uniform.val) j

/-- Exact32-to5 summation transport on the frozen support. -/
theorem supported_sum (f : V) :
    (∑ i,f i*v i)=∑ j : Fin 5,f (wire j)*c j := by
  simp only [v,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

theorem cofactor_equation (k : Fin 5) :
    (∑ j : Fin 5,B k j*c j)=if k=4 then B.det else 0 := by
  have he := congrFun (congrFun (Matrix.mul_adjugate B) k) 4
  simpa [Matrix.mul_apply,c,Matrix.smul_apply,Matrix.one_apply] using he

theorem sum_av : (∑ i,a i*v i)=0 := by
  rw [supported_sum]
  simpa [B] using cofactor_equation 0
theorem sum_hav : (∑ i,h i*a i*v i)=0 := by
  rw [supported_sum]
  simpa [B] using cofactor_equation 1
theorem sum_v : (∑ i,v i)=0 := by
  have he := supported_sum (fun _ => 1)
  simpa [B] using he.trans (by simpa [B] using cofactor_equation 2)
theorem sum_wv : (∑ i,w i*v i)=0 := by
  rw [supported_sum]
  simpa [B] using cofactor_equation 3
theorem sum_arv : (∑ i,r i*a i*v i)=B.det := by
  rw [supported_sum]
  simpa [B,mul_comm,mul_left_comm] using cofactor_equation 4

theorem wire_lens (j : Fin 5) : InputFamily.primaryLens (wire j)=0 := by
  fin_cases j <;> rfl

theorem coarse_cross_zero (g : Fin 4) :
    (∑ i,(if InputFamily.primaryLens i=g then a i else 0)*v i)=0 := by
  rw [supported_sum]
  simp only [wire_lens]
  by_cases hg : (0 : Fin 4)=g
  · simpa [hg] using (supported_sum a).symm.trans sum_av
  · simp [hg]

def b (x : ℝ) (i : Fin 32) : ℝ := a i+x*v i
def u (x : ℝ) (i : Fin 32) : ℝ := (b x i)^2
def D : ℝ := ∑ i,h i*(v i)^2
def Z (x : ℝ) : ℝ := 1+x^2*D

theorem square_sum (f : V) (x : ℝ) :
    (∑ i,f i*u x i)=(∑ i,f i*(a i)^2)+
      2*x*(∑ i,f i*a i*v i)+x^2*(∑ i,f i*(v i)^2) := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [u,b]
  ring

theorem square_difference (f : V) (x : ℝ) :
    (∑ i,f i*u x i)-(∑ i,f i*u (-x) i)=4*x*(∑ i,f i*a i*v i) := by
  rw [square_sum,square_sum]
  ring

theorem u_mass_equal (x : ℝ) : mass (u x)=mass (u (-x)) := by
  have he := square_difference (fun _ => 1) x
  simp only [one_mul,sum_av,mul_zero] at he
  exact sub_eq_zero.mp he

theorem u_coarse_equal (x : ℝ) (g : Fin 4) :
    (∑ i,if InputFamily.primaryLens i=g then u x i else 0)=
      ∑ i,if InputFamily.primaryLens i=g then u (-x) i else 0 := by
  have he := square_difference
    (fun i => if InputFamily.primaryLens i=g then 1 else 0) x
  have hc : (∑ i,(if InputFamily.primaryLens i=g then 1 else 0)*a i*v i)=0 := by
    simpa only [ite_mul,one_mul,zero_mul] using coarse_cross_zero g
  rw [hc,mul_zero] at he
  simpa only [ite_mul,one_mul,zero_mul] using sub_eq_zero.mp he

theorem raw_mass (x : V) : mass (raw R x)=∑ i,x i*h i :=
  total_row_formula R x

theorem inverse_normalization (x : ℝ) : mass (raw R (u x))=Z x := by
  have hbase : (∑ i,h i*(a i)^2)=1 := by
    have he := congrArg mass undo_base
    rw [raw_mass] at he
    simpa [mass,uniform,mul_comm] using he
  rw [raw_mass]
  simp_rw [mul_comm (u x _) (h _)]
  rw [square_sum,hbase,sum_hav]
  simp [Z,D]

def Good (x : ℝ) : Prop :=
  (∀ i,0<b x i) ∧ (∀ j,0<raw R (u x) j) ∧ 0<Z x

/-- All positivity comes from actual polynomial functions at the uniform
interior source. No target split, survival or positivity field is assumed. -/
theorem good_eventually : ∀ᶠ x in 𝓝 (0:ℝ),Good x := by
  have hb : ∀ᶠ x in 𝓝 (0:ℝ),∀ i,0<b x i := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun x : ℝ => b x i) := by unfold b; fun_prop
    exact hc.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa [b] using a_positive i))
  have hp : ∀ᶠ x in 𝓝 (0:ℝ),∀ j,0<raw R (u x) j := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : Continuous (fun x : ℝ => raw R (u x) j) := by
      unfold raw u b
      fun_prop
    have hu0 : u 0=(fun i => (a i)^2) := by
      funext i
      simp only [u,b,zero_mul,add_zero]
    have hzero : raw R (u 0) j=(1/32:ℝ) := by
      calc
        raw R (u 0) j=raw R (fun i => (a i)^2) j := by rw [hu0]
        _=uniform.val j := congrFun undo_base j
        _=(1/32:ℝ) := rfl
    exact hc.continuousAt.eventually (isOpen_Ioi.mem_nhds (by
      change 0 < raw R (u 0) j
      rw [hzero]
      norm_num))
  have hz : ∀ᶠ x in 𝓝 (0:ℝ),0<Z x := by
    have hc : Continuous Z := by unfold Z; fun_prop
    exact hc.continuousAt.eventually (isOpen_Ioi.mem_nhds (by norm_num [Z]))
  filter_upwards [hb,hp,hz] with x hx hy hz
  exact ⟨hx,hy,hz⟩

theorem exists_symmetric_radius : ∃ e : ℝ,0<e ∧ Good e ∧ Good (-e) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp good_eventually
  refine ⟨r/2,by positivity,?_,?_⟩
  · apply hball
    change dist (r/2) (0:ℝ)<r
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0<r/2)]
    linarith
  · apply hball
    change dist (-(r/2)) (0:ℝ)<r
    rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos (by positivity : 0<r/2)]
    linarith

def epsilon : ℝ := Classical.choose exists_symmetric_radius
theorem epsilon_spec : 0<epsilon ∧ Good epsilon ∧ Good (-epsilon) :=
  Classical.choose_spec exists_symmetric_radius

def preparation (x : ℝ) (hx : Good x) : Prep :=
  ⟨fun j => raw R (u x) j/Z x,⟨fun j => div_nonneg (hx.2.1 j).le hx.2.2.le,by
    rw [← Finset.sum_div]
    change mass (raw R (u x))/Z x=1
    rw [inverse_normalization,div_self hx.2.2.ne']⟩⟩

theorem preparation_positive (x : ℝ) (hx : Good x) (j : Fin 32) :
    0<(preparation x hx).val j := div_pos (hx.2.1 j) hx.2.2

/-- Exact original raw evolution; no row-normalized kernel occurs. -/
theorem original_native_return (x : ℝ) (hx : Good x) :
    raw K (preparation x hx).val=fun j => u x j/Z x := by
  funext j
  change raw K (fun i => raw R (u x) i/Z x) j=u x j/Z x
  rw [raw_div,← raw_mul,R_K]
  exact congrArg (fun y => y/Z x) (congrFun (raw_one (u x)) j)

theorem original_success_return (x : ℝ) (hx : Good x) :
    survive 0 1 (preparation x hx).val=fun j => u x j/(Z x*scale 0) := by
  rw [survive_raw_power,pow_one,pow_one]
  change (fun j => raw K (preparation x hx).val j/scale 0)=_
  rw [original_native_return]
  funext j
  rw [div_div]

theorem u_mass_positive (x : ℝ) (hx : Good x) : 0 < mass (u x) :=
  Finset.sum_pos (fun i _ => sq_pos_of_pos (hx.1 i)) Finset.univ_nonempty

def squarePrep (x : ℝ) (hx : Good x) : Prep :=
  TrackAContinuation.NativeQuantumNormalization.squarePreparation (b x) (u_mass_positive x hx)

theorem original_conditional_return (x : ℝ) (hx : Good x) :
    successPreparation 0 1 (preparation x hx)=squarePrep x hx := by
  apply Subtype.ext
  funext i
  change survive 0 1 (preparation x hx).val i /
    mass (survive 0 1 (preparation x hx).val)=u x i/mass (u x)
  rw [original_success_return]
  have hm : mass (fun j => u x j/(Z x*scale 0))=mass (u x)/(Z x*scale 0) := by
    exact (Finset.sum_div _ _ _).symm
  rw [hm]
  have hz := hx.2.2.ne'
  have hs := (scale_positive 0).ne'
  have hu := (u_mass_positive x hx).ne'
  change (u x i/(Z x*scale 0))/(mass (u x)/(Z x*scale 0))=u x i/mass (u x)
  field_simp [hz,hs,hu]
  <;> ring

theorem b_sum (x : ℝ) : (∑ i,b x i)=∑ i,a i := by
  simp [b,Finset.sum_add_distrib,← Finset.mul_sum,sum_v]
theorem b_weighted_sum (x : ℝ) : (∑ i,w i*b x i)=∑ i,w i*a i := by
  simp only [b,mul_add,Finset.sum_add_distrib]
  have he : (∑ i,w i*(x*v i))=x*(∑ i,w i*v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he,sum_wv,mul_zero,add_zero]

theorem exact_Born_return (x : ℝ) (hx : Good x) :
    InputFamily.qQ 0 (successPreparation 0 1 (preparation x hx))=
      BornCalculus.chartDensity (InputFamily.frame 0).s
        ((32/(InputFamily.frame 0).s)*(∑ i,w i*a i)/(∑ i,a i)) := by
  rw [original_conditional_return]
  change BornCalculus.chartDensity (InputFamily.frame 0).s
    (BornCalculus.rootChart w (InputFamily.frame 0).s
      (TrackAContinuation.NativeQuantumNormalization.squarePreparation
        (b x) (u_mass_positive x hx)).val)=_
  rw [TrackAContinuation.NativeQuantumNormalization.rootChart_square_preparation w (b x)
    (InputFamily.frame 0).s (fun i => (hx.1 i).le) (u_mass_positive x hx)]
  rw [b_sum,b_weighted_sum]

theorem exact_geometry_equal (x : ℝ) (hx : Good x) (hn : Good (-x)) :
    InputFamily.qG InputCode.retainedK 0 (successPreparation 0 1 (preparation x hx))=
      InputFamily.qG InputCode.retainedK 0 (successPreparation 0 1 (preparation (-x) hn)) := by
  rw [original_conditional_return,original_conditional_return]
  unfold InputFamily.qG
  apply Prod.ext
  · rfl
  · funext g
    change (∑ i,if InputFamily.primaryLens i=g then u x i/mass (u x) else 0)=
      ∑ i,if InputFamily.primaryLens i=g then u (-x) i/mass (u (-x)) else 0
    have he (y : ℝ) :
        (∑ i,if InputFamily.primaryLens i=g then u y i/mass (u y) else 0)=
          (∑ i,if InputFamily.primaryLens i=g then u y i else 0)/mass (u y) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    rw [he,he,u_coarse_equal,u_mass_equal]

theorem success_mass_equal (x : ℝ) (hx : Good x) (hn : Good (-x)) :
    mass (survive 0 1 (preparation x hx).val)=
      mass (survive 0 1 (preparation (-x) hn).val) := by
  rw [original_success_return,original_success_return]
  change (∑ i,u x i/(Z x*scale 0))=∑ i,u (-x) i/(Z (-x)*scale 0)
  rw [← Finset.sum_div,← Finset.sum_div]
  have hz : Z (-x)=Z x := by simp [Z]
  rw [hz]
  exact congrArg (fun y => y/(Z x*scale 0)) (u_mass_equal x)

def endpoint (d t : ℕ) (p : Prep) : View d :=
  step 0 («initialize» d (fun _ => 1) 0 t p)

theorem endpoint_lawful (d t : ℕ) (p : Prep) :
    (endpoint d t p).ledger.Lawful ∧ ledgerMass (endpoint d t p).ledger=1 :=
  initialized_run_complete 0 d (fun _ => 1) 0 t 1 p

def validEndpoint (d t : ℕ) (p : Prep) : ValidView d :=
  ⟨endpoint d t p,endpoint_lawful d t p⟩

/-- Entire original current record, including BOTH ordered outcome atoms.
This general lemma has no omitted zero branch or saved ancestral preparation. -/
theorem whole_endpoint_return {Y : Type*} (read : Prep → Y) (d t : ℕ) (p : Prep) :
    project read (endpoint d t p)=
      ⟨[⟨[⟨1,true⟩],mass (survive 0 1 p.val),0,some (read (successPreparation 0 1 p))⟩,
        ⟨[⟨1,false⟩],0,1-mass (survive 0 1 p.val),none⟩],
        (fun _ => 1),phaseNext 0,t+1,[1]⟩ := by
  have htrue : projectAtom read (outcome 0 1 (initialAtom p) true)=
      ⟨[⟨1,true⟩],mass (survive 0 1 p.val),0,some (read (successPreparation 0 1 p))⟩ := by
    apply ParentAtom.ext
    · rfl
    · rfl
    · rfl
    · exact positive_readout read _ (survive_lawful 0 1 p.val p.property.1).1
        (survive_mass_positive 0 1 p)
  have hfalse : projectAtom read (outcome 0 1 (initialAtom p) false)=
      ⟨[⟨1,false⟩],0,1-mass (survive 0 1 p.val),none⟩ := by
    apply ParentAtom.ext
    · rfl
    · simp [projectAtom,outcome,mass]
    · change mass p.val+0-mass (survive 0 1 p.val)=_
      rw [show mass p.val=1 from p.property.2,add_zero]
    · apply zero_readout
      simp [outcome,mass]
  change ParentView.mk
    [projectAtom read (outcome 0 1 (initialAtom p) true),
      projectAtom read (outcome 0 1 (initialAtom p) false)]
      (fun _ => 1) (phaseNext 0) (t+1) [1]=_
  rw [htrue,hfalse]

theorem current_both_full_parents (x : ℝ) (hx : Good x) (hn : Good (-x)) (d t : ℕ) :
    qQ 0 (endpoint d t (preparation x hx))=qQ 0 (endpoint d t (preparation (-x) hn)) ∧
    qG 0 (endpoint d t (preparation x hx))=qG 0 (endpoint d t (preparation (-x) hn)) := by
  constructor
  · change project _ _=project _ _
    rw [whole_endpoint_return,whole_endpoint_return,success_mass_equal x hx hn,
      exact_Born_return x hx,exact_Born_return (-x) hn]
  · change project _ _=project _ _
    rw [whole_endpoint_return,whole_endpoint_return,success_mass_equal x hx hn,
      exact_geometry_equal x hx hn]

def firstParentMass {Y : Type*} {d : ℕ} (P : ParentView Y d) : ℝ :=
  match P.ledger with | [] => 0 | b::_ => b.liveMass

/-- The first atom after the actual second tick is TT. Its mass is visible
in EACH original parent regardless of its conditioned matrix/geometry value. -/
theorem TT_original_return {Y : Type*} (read : Prep → Y) (d t : ℕ) (p : Prep) :
    firstParentMass (project read (step 0 (endpoint d t p)))=mass (survive 0 2 p.val) := by
  change mass (survive 0 1 (survive 0 1 p.val))=mass (survive 0 2 p.val)
  rw [show (2:ℕ)=1+1 by norm_num,survive_add]

/-- FULL second-tick original ParentView, in literal TT/TF/FT/FF order.
No equality of the future conditioned native readouts is asserted. -/
theorem whole_future_return {Y : Type*} (read : Prep → Y) (d t : ℕ) (p : Prep) :
    project read (step 0 (endpoint d t p))=
      ⟨[⟨[⟨1,true⟩,⟨1,true⟩],mass (survive 0 2 p.val),0,
          some (read (successPreparation 0 2 p))⟩,
        ⟨[⟨1,true⟩,⟨1,false⟩],0,
          mass (survive 0 1 p.val)-mass (survive 0 2 p.val),none⟩,
        ⟨[⟨1,false⟩,⟨1,true⟩],0,0,none⟩,
        ⟨[⟨1,false⟩,⟨1,false⟩],0,1-mass (survive 0 1 p.val),none⟩],
        (fun _ => 1),phaseNext (phaseNext 0),(t+1)+1,[1,1]⟩ := by
  have atom_ext (b c : Atom) (hr : b.reports=c.reports)
      (ha : b.alive=c.alive) (hf : b.failed=c.failed) : b=c := by
    cases b
    cases c
    cases hr
    cases ha
    cases hf
    rfl
  have hTTatom : outcome 0 1 (outcome 0 1 (initialAtom p) true) true=
      ⟨[⟨1,true⟩,⟨1,true⟩],survive 0 2 p.val,0⟩ := by
    apply atom_ext
    · rfl
    · change survive 0 1 (survive 0 1 p.val)=survive 0 2 p.val
      exact (survive_add 0 1 1 p.val).symm
    · rfl
  have hTFatom : outcome 0 1 (outcome 0 1 (initialAtom p) true) false=
      ⟨[⟨1,true⟩,⟨1,false⟩],(fun _ => 0),
        mass (survive 0 1 p.val)-mass (survive 0 2 p.val)⟩ := by
    apply atom_ext
    · rfl
    · rfl
    · change mass (survive 0 1 p.val)+0-mass (survive 0 1 (survive 0 1 p.val))=
        mass (survive 0 1 p.val)-mass (survive 0 2 p.val)
      rw [← survive_add,add_zero] <;> rfl
  have hFatom : outcome 0 1 (initialAtom p) false=
      ⟨[⟨1,false⟩],(fun _ => 0),1-mass (survive 0 1 p.val)⟩ := by
    apply atom_ext
    · rfl
    · rfl
    · change mass p.val+0-mass (survive 0 1 p.val)=1-mass (survive 0 1 p.val)
      rw [show mass p.val=1 from p.property.2,add_zero] <;> rfl
  have hTT : projectAtom read (outcome 0 1 (outcome 0 1 (initialAtom p) true) true)=
      ⟨[⟨1,true⟩,⟨1,true⟩],mass (survive 0 2 p.val),0,
        some (read (successPreparation 0 2 p))⟩ := by
    rw [hTTatom]
    apply ParentAtom.ext
    · rfl
    · rfl
    · rfl
    · exact positive_readout read _ (survive_lawful 0 2 p.val p.property.1).1
        (survive_mass_positive 0 2 p)
  have hTF : projectAtom read (outcome 0 1 (outcome 0 1 (initialAtom p) true) false)=
      ⟨[⟨1,true⟩,⟨1,false⟩],0,
        mass (survive 0 1 p.val)-mass (survive 0 2 p.val),none⟩ := by
    rw [hTFatom]
    apply ParentAtom.ext
    · rfl
    · simp [projectAtom,mass]
    · rfl
    · apply zero_readout
      simp [mass]
  have hFTFF := absorbed_outcomes read 0 1 [⟨1,false⟩]
    (1-mass (survive 0 1 p.val))
  change ParentView.mk
    [projectAtom read (outcome 0 1 (outcome 0 1 (initialAtom p) true) true),
      projectAtom read (outcome 0 1 (outcome 0 1 (initialAtom p) true) false),
      projectAtom read (outcome 0 1 (outcome 0 1 (initialAtom p) false) true),
      projectAtom read (outcome 0 1 (outcome 0 1 (initialAtom p) false) false)]
    (fun _ => 1) (phaseNext (phaseNext 0)) ((t+1)+1) [1,1]=_
  rw [hTT,hTF]
  simp_rw [hFatom]
  rw [hFTFF.1,hFTFF.2] <;> rfl

theorem TT_mass_formula (x : ℝ) (hx : Good x) :
    mass (survive 0 2 (preparation x hx).val)=
      (∑ i,r i*u x i)/(Z x*(scale 0)^2) := by
  rw [show (2:ℕ)=1+1 by norm_num,survive_add]
  rw [survive_raw_power,pow_one,pow_one,original_success_return]
  change (∑ j,raw K (fun i => u x i/(Z x*scale 0)) j/scale 0)=_
  simp_rw [raw_div]
  rw [← Finset.sum_div,← Finset.sum_div]
  have ht : (∑ j,raw K (u x) j)=∑ i,r i*u x i := by
    simpa [r,mul_comm] using total_row_formula K (u x)
  rw [ht]
  field_simp [(scale_positive 0).ne',hx.2.2.ne']
  <;> ring

theorem TT_mass_difference (x : ℝ) (hx : Good x) (hn : Good (-x)) :
    mass (survive 0 2 (preparation x hx).val)-
      mass (survive 0 2 (preparation (-x) hn).val)=
      4*x*B.det/(Z x*(scale 0)^2) := by
  rw [TT_mass_formula,TT_mass_formula]
  have hz : Z (-x)=Z x := by simp [Z]
  rw [hz,← sub_div,square_difference,sum_arv]

/-- Final concrete bridge: this single ACTUAL determinant is the frozen
P2214 next-mass certificate. No desired pair or independent source is assumed. -/
theorem positive_current_pair_future_both_split (determinant_ne_zero : B.det≠0)
    (d t : ℕ) :
    ∃ p q : Prep,
      (∀ i,0<p.val i) ∧ (∀ i,0<q.val i) ∧
      qQ 0 (endpoint d t p)=qQ 0 (endpoint d t q) ∧
      qG 0 (endpoint d t p)=qG 0 (endpoint d t q) ∧
      qQ 0 (step 0 (endpoint d t p))≠qQ 0 (step 0 (endpoint d t q)) ∧
      qG 0 (step 0 (endpoint d t p))≠qG 0 (step 0 (endpoint d t q)) := by
  obtain ⟨he,hp,hn⟩ := epsilon_spec
  let p := preparation epsilon hp
  let q := preparation (-epsilon) hn
  obtain ⟨hQ,hG⟩ := current_both_full_parents epsilon hp hn d t
  have hmass : mass (survive 0 2 p.val)≠mass (survive 0 2 q.val) := by
    intro hm
    have hd := TT_mass_difference epsilon hp hn
    change mass (survive 0 2 p.val)-mass (survive 0 2 q.val)=_ at hd
    rw [hm,sub_self] at hd
    have hnonzero : 4*epsilon*B.det/(Z epsilon*(scale 0)^2)≠0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) he.ne') determinant_ne_zero)
        (mul_ne_zero hp.2.2.ne' (pow_ne_zero _ (scale_positive 0).ne'))
    exact hnonzero hd.symm
  refine ⟨p,q,preparation_positive epsilon hp,preparation_positive (-epsilon) hn,hQ,hG,?_,?_⟩
  · intro heq
    have heq' := congrArg firstParentMass heq
    rw [qQ,TT_original_return,TT_original_return] at heq'
    exact hmass heq'
  · intro heq
    have heq' := congrArg firstParentMass heq
    rw [qG,TT_original_return,TT_original_return] at heq'
    exact hmass heq'

/-- An explicit checked rational H equation plus a real root/determinant
certificate suffices. No soundness axiom for Python or interval output occurs. -/
theorem positive_pair_from_concrete_certificates (H : V)
    (equation : Matrix.mulVec K H=fun _ => 1)
    (finite_determinant : (BWithH H).det≠0) (d t : ℕ) :
    ∃ p q : Prep,
      (∀ i,0<p.val i) ∧ (∀ i,0<q.val i) ∧
      qQ 0 (endpoint d t p)=qQ 0 (endpoint d t q) ∧
      qG 0 (endpoint d t p)=qG 0 (endpoint d t q) ∧
      qQ 0 (step 0 (endpoint d t p))≠qQ 0 (step 0 (endpoint d t q)) ∧
      qG 0 (step 0 (endpoint d t p))≠qG 0 (step 0 (endpoint d t q)) :=
  positive_current_pair_future_both_split
    (concrete_determinant_bridge H equation finite_determinant) d t

/-- The same actual pair inhabits the original lawful controller carrier;
its successor is the original positive stored-instruction tick. -/
theorem original_valid_controller_pair (determinant_ne_zero : B.det≠0) (d t : ℕ) :
    ∃ v w : ValidView d,
      qQ 0 v.val=qQ 0 w.val ∧ qG 0 v.val=qG 0 w.val ∧
      qQ 0 (validRun 0 1 v).val≠qQ 0 (validRun 0 1 w).val ∧
      qG 0 (validRun 0 1 v).val≠qG 0 (validRun 0 1 w).val := by
  obtain ⟨p,q,_,_,hQ,hG,hQ',hG'⟩ :=
    positive_current_pair_future_both_split determinant_ne_zero d t
  exact ⟨validEndpoint d t p,validEndpoint d t q,hQ,hG,hQ',hG'⟩

end SixBirdsQGGR.Substrate.PositiveCofactorPair
end

end P2340_Segment_39
/- P2340 END 39 PositiveCofactorPair -/

/- P2368 BEGIN 40 PairData source-sha256=733165579de57965357e7684f9a4bc3a8305b872fa87d540cd6d2de3b458c860 -/
section P2368_Segment_40

/-! P2359 literal mathematical Source tables, untyped. A legitimate fresh
Source assembly/import of the repaired actual39 owner is required. These
literal preparations are DATA until their finite predicates and actual-real
return are kernel checked. No new axiom or desired-pair field is supplied. -/
namespace SixBirdsQGGR.Substrate.IntrinsicExplicitGeometryPair

def plusQ : Fin 32 → ℚ :=
  ![(57324621376165935392844008441511994604104130315764672929428746586860785941715762963963604744471497362866419364262026900350412228490846697883176704544537981046077253067789310018665483521201228754997824945507353128228403622321247112646304644624232832641905436858723214935961152347199106939312320122475303842838403991907574072798190683056548452599493610146542893010626922799202519547197462567476055981578906401139706701815176545946682860940950881056353260085440477699/1751583941913410740426009800439731056412774026986162830450125965444098178787683474934969245599369771407080042167668811345429895980635305028097109582706793028723226981567568318085472192480305659138705295327681719031081780038458570939958550488880268791020496482605287552431538040699599862022355232932791615098026743700750140569016485602492886846530650382158470567011047819286385910479171525954996176168003022799896160533618675573239646628026112183849483037903157700608),
    (383369138204846782454316772166639180770300288277298901091260100806285879538049121749562138979375776987918348898709439178777939561936939757938075235078707618802812747721204940693050989152535498122062388841902223731794333785738754893508053525969672762001900590801801410672110121624070301277995323500511866149602614921558917018361616864842731529505536653060218937984636598172768479167456349246082433885451249003808356573137485758545878338220970548573/12308852757026583681770103477186808239730018609257677810011556116452923718595382923711120073280469285880101633285693514271627464150058879041638508956265525500582043267542548727416781806918512057185390060957540050922311116078435034385401185552741656135253985919412762694587005162434905000518233600762710836789242924524503742680168661327088868633370137166784291907359853560678071886449822230988293538402772409126927579634948242866700640503572685553776),
    (7599447145435040562413177073546557537223601859297412299911112314924419757329312524230216072268271034968798155569382986954873101937163073223701480680176145691002873304977358947241299536103913233892503469316086314426737780876660063864458451768703521791182425271969075015223139582244355483169857861564702593862547886838643276741715397412932793141315884506689489822456227199616709559332070928365259463786166177132358338547067394390713136835616018510151/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (4071399616257835569836143325428138740958491203341603776854614343837510300393969397344451319277822116344770447505121907223117083387446262426317976575256214030399866293247270647519676464751544046888297025247324129086684089595537682212387616960986131433093486631134223996125476607212690742466529739599434352519809420184688272968511012735555471642123969624441237794946481301190344479139452171694446217159091175335313805299482923914622727592713095034577/147706233084319004181241241726241698876760223311092133720138673397435084623144595084533440879365631430561219599428322171259529569800706548499662107475186306006984519210510584729001381683022144686224680731490480611067733392941220412624814226632899873623047831032953152335044061949218860006218803209152530041470915094294044912162023935925066423600441646001411502888318242728136862637397866771859522460833268909523130955619378914400407686042872226645312),
    (9391922197492371860260045306736354434167641012044559914006855655319087002829447380413626634168220922092490572985038427390187092593925743402276773051122346348513612454491970772666124503583009181699063299018399665416228832582151080186136831234437188751405054934563005578310996343428022868675110415448101582233107682348090320749994117164791109164607611020910072732223511438613274778025020316064383735125321062331703235485478058260757686649229046942397/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (3337927220659907016967794324338361905224224353424775727997049407720585040111115880801610731521929196903600432720038747465688920548412465315779512590931998059735855759451589812930346122845181538439463565636222736323969032414736252101635632129720901545335599382879760173265319812218163455867879692544791492327897488292394498541022254371836782493930809530267106434882287190565929619163204934943810960048035767011068095145045663694025956332518098237927/98470822056212669454160827817494465917840148874061422480092448931623389748763063389688960586243754287040813066285548114173019713200471032333108071650124204004656346140340389819334254455348096457483120487660320407378488928627480275083209484421933249082031887355302101556696041299479240004145868806101686694313943396196029941441349290616710949066961097334274335258878828485424575091598577847906348307222179273015420637079585942933605124028581484430208),
    (1543254147925142568178864506406400459532403132073117892752412635424083286111711546800259984830816420871096002997658519933134253861607350454432774622385916649404343047512241771598743890321835746735363181901787660268578575518437368789117632720788144676449865965967855155165928737152288685250500968437715734960091310032425623650693806051783878461627746246302640139221426306179590084974965195420094734728469016780473826259468823122166358532889311170807/49235411028106334727080413908747232958920074437030711240046224465811694874381531694844480293121877143520406533142774057086509856600235516166554035825062102002328173070170194909667127227674048228741560243830160203689244464313740137541604742210966624541015943677651050778348020649739620002072934403050843347156971698098014970720674645308355474533480548667137167629439414242712287545799288923953174153611089636507710318539792971466802562014290742215104),
    (9700672982675724567508072509600509816749539273404970881649743375423515672517170624105479265980343108730021682618748009120749846244513448169835189923747121544284731245798317699778029464343897166450776126817079231957326379249381641793052674979691546523974699802764995491083233542016331753192552912935330934336107190204760773565123938752423706939688679464388190501027389490180092492785393476643517328698115952492917973216391419584976096168650081601475/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (18619580291721478485395533196167252084946943657880969498656182584967854441519979119965144367608621648032182236819993040220567011315443234852727881760883234907354985229653006907025203413036983921460143246018544930915436563308816585323722371483815335834418832797763790360562599249750957762644444474538406235769670505848760111974107472633145671353578155853949824837009293240789208235847533673612916556696794460428622211199734621067604733336127339795997/590824932337276016724964966904966795507040893244368534880554693589740338492578380338133763517462525722244878397713288685038118279202826193998648429900745224027938076842042338916005526732088578744898722925961922444270933571764881650499256906531599494492191324131812609340176247796875440024875212836610120165883660377176179648648095743700265694401766584005646011553272970912547450549591467087438089843333075638092523822477515657601630744171488906581248),
    (703685259091439687718356252419704892352442053884909310277238896647346162833445635905578134609203284153731039326060164915289660924487086364978293996981433245316123444738492645647780509847068472270297950905574883054963294577897711833115885982858203792237104005537686364096560529315168922794535943807955050871919661166746898381126011850416399158385387342406075412746742109638443575553505909739075137421741672101405705062681805601748524270595679785335/24617705514053167363540206954373616479460037218515355620023112232905847437190765847422240146560938571760203266571387028543254928300117758083277017912531051001164086535085097454833563613837024114370780121915080101844622232156870068770802371105483312270507971838825525389174010324869810001036467201525421673578485849049007485360337322654177737266740274333568583814719707121356143772899644461976587076805544818253855159269896485733401281007145371107552),
    (9569458467903245515763583859770945282401986674967347322584540411360668117862565407144774964433456097057457629145823074091050981181923630601962630604385952295017116739026090295308942052444593982628986326667402718526652119947418899831720692154740345134176309842131927198672028489809415474367821359154966494644757993285770749808327042765210335860699230340855210047846656144771978122872325427071380375871009910297861804876604716484796398543231021152837/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (3/128),
    (190685250358692478577063564219160470870192376799295556387373371376642950787309848891169488806349798655878697436382686149565295632380534792673782491363677565999799229170365587897640419031169530358258594408152603598270633308830600927068060297448823158385671071250090169150704193114520764244748723586005932813259476320489032069058223088167469085007669211287387326802495728683576098180494453545588774525605620957695228201177400754367508301735187609381/6154426378513291840885051738593404119865009304628838905005778058226461859297691461855560036640234642940050816642846757135813732075029439520819254478132762750291021633771274363708390903459256028592695030478770025461155558039217517192700592776370828067626992959706381347293502581217452500259116800381355418394621462262251871340084330663544434316685068583392145953679926780339035943224911115494146769201386204563463789817474121433350320251786342776888),
    (5567518322783897100399272981500753159925781015565957538859414596365108727899530633684012218176168803802197272090779690910344402194897260741714992193270402331257346440160918011560643195019129201371438730175499541881991006544680684414794737745960979838091556804874772724976968262502870545911410525154167146600408484760542327725245547730831552606382329849961632434040249174769566163214238783362745848072743620453801737592740949591785111443396051044345/147706233084319004181241241726241698876760223311092133720138673397435084623144595084533440879365631430561219599428322171259529569800706548499662107475186306006984519210510584729001381683022144686224680731490480611067733392941220412624814226632899873623047831032953152335044061949218860006218803209152530041470915094294044912162023935925066423600441646001411502888318242728136862637397866771859522460833268909523130955619378914400407686042872226645312),
    (22620501577866260741827639420052043440098677973797600738598042651173529710201869256129887526592981314207380960799991562739427475125842249928867707406872882363578446403527270378468913133840286600400231210840595493480037099143896805940861449219086078019056467572405161393053218405539593162808163263947650315017461449154947256995129536366646298917036598095572722139938532290623983022313124233534947494693647833385890910956927295949662292168935697557971/590824932337276016724964966904966795507040893244368534880554693589740338492578380338133763517462525722244878397713288685038118279202826193998648429900745224027938076842042338916005526732088578744898722925961922444270933571764881650499256906531599494492191324131812609340176247796875440024875212836610120165883660377176179648648095743700265694401766584005646011553272970912547450549591467087438089843333075638092523822477515657601630744171488906581248),
    (151805767729252295425441979941134704998259243504837051433768121420533482525179073155070367891549407005903755563563312923436632845406104158957781716156557382259928796520841686518171661214022102922897726717509698370471530771660032692339142181847502330372909206495131441290292078827074079898671234568805889557876742263561440861928186129351215118000671690209739038742383094992971343548561013367678966567183406297065910782620023473953631608346218976016811064929062950631/5254751825740232221278029401319193169238322080958488491350377896332294536363050424804907736798109314221240126503006434036289687941905915084291328748120379086169680944702704954256416577440916977416115885983045157093245340115375712819875651466640806373061489447815862657294614122098799586067065698798374845294080231102250421707049456807478660539591951146475411701033143457859157731437514577864988528504009068399688481600856026719718939884078336551548449113709473101824),
    (713157764338825161916488881019161869325688426277531356183125892020190895789872277794211701139890655657668770526098323443209277100080856320238103469804407476520670667811248910113426768327113146461685841608705086945836348211415863493576189793571624693438904766906019365995075853885559322073793314581290412640425308757681074610480028026509815744550967576297502494103290688872461240262810857018563517103915771812829082806703297678276255936655160941033/24617705514053167363540206954373616479460037218515355620023112232905847437190765847422240146560938571760203266571387028543254928300117758083277017912531051001164086535085097454833563613837024114370780121915080101844622232156870068770802371105483312270507971838825525389174010324869810001036467201525421673578485849049007485360337322654177737266740274333568583814719707121356143772899644461976587076805544818253855159269896485733401281007145371107552),
    (777337779701068631975134595207912220313451347730840280370960639449162373588569559765867208515027172134349436066361955349253764048025231458391055324330617139812401024385070815783213105042962039435347386282886068198115521880721609410285771480451829723239094419442140992891858780785862500925696223429738125346559235261559928327028777449136334053182192245373107957091395966364613982897671728316572113039775430009189475211142103715124166952064478138301/24617705514053167363540206954373616479460037218515355620023112232905847437190765847422240146560938571760203266571387028543254928300117758083277017912531051001164086535085097454833563613837024114370780121915080101844622232156870068770802371105483312270507971838825525389174010324869810001036467201525421673578485849049007485360337322654177737266740274333568583814719707121356143772899644461976587076805544818253855159269896485733401281007145371107552),
    (1405066869154019614061460502786980821814322933130690640194745624343435738975426594213552838400129364541133863388960526500657442516778389569068073188241842231458811418033354584498206622356751641467211946036999994904213135419157909076148814078521226147243607494508660989894470826274226752484077052254451607765166716088028963186794334350903433430760987384964183585190203222254240943149784484491511935798057134615292014605005371837497143158319903211775/36926558271079751045310310431560424719190055827773033430034668349358771155786148771133360219841407857640304899857080542814882392450176637124915526868796576501746129802627646182250345420755536171556170182872620152766933348235305103156203556658224968405761957758238288083761015487304715001554700802288132510367728773573511228040505983981266605900110411500352875722079560682034215659349466692964880615208317227380782738904844728600101921510718056661328),
    (2691078934460655096853641330056515213693099610880465260316220029767571799187005471370068911431327477414022012710425005396614423205646304877314631988536327721275093627283345634976284469545512781808788326033036414731292277923589602885139274339542013269749713262725144382798574888848181544811979758099948867676651451082931821212344804320657684852346591889238758042244893447142860920645738021845562648707689385609828231072686494069158196366516996502055/73853116542159502090620620863120849438380111655546066860069336698717542311572297542266720439682815715280609799714161085629764784900353274249831053737593153003492259605255292364500690841511072343112340365745240305533866696470610206312407113316449936811523915516476576167522030974609430003109401604576265020735457547147022456081011967962533211800220823000705751444159121364068431318698933385929761230416634454761565477809689457200203843021436113322656),
    (775002601666928317140549247345658482268422399415443982689049543884331962855287157368350484678537353270825065236797698717456000410446994346238613176326288662158612686337666414183142614257161219720735648477293551583850489231053479680997742892125490475668658792968837128263136782979732727988898105675084472093238094763289866107012386694724819411296293783408109582587881380577362494587037802197543713463470189770768625611443881298189215232887080165191/24617705514053167363540206954373616479460037218515355620023112232905847437190765847422240146560938571760203266571387028543254928300117758083277017912531051001164086535085097454833563613837024114370780121915080101844622232156870068770802371105483312270507971838825525389174010324869810001036467201525421673578485849049007485360337322654177737266740274333568583814719707121356143772899644461976587076805544818253855159269896485733401281007145371107552),
    (5543813583020381839191182453087625291316384752579223865931071245778690814935890186251179793428706871139460038645617229006982596635149821827988563080651831086464786166908433555525488036562066425326569580074619227583558652765546779426082509880018121175163879725692982319930477706838029324417013482106999156533747345832308520183816068467099288281344954636259616580457553202120409433781417854378666469143745033767873729173488348291448746035160898973643/196941644112425338908321655634988931835680297748122844960184897863246779497526126779377921172487508574081626132571096228346039426400942064666216143300248408009312692280680779638668508910696192914966240975320640814756977857254960550166418968843866498164063774710604203113392082598958480008291737612203373388627886792392059882882698581233421898133922194668548670517757656970849150183197155695812696614444358546030841274159171885867210248057162968860416),
    (1250915036504522459918428599760323139975648238288845859265636224635636397957871506814626889600883531860872258558278084545527590715096431407122844092092834713717600839102835973238659128599124833037175061311812280757061963712317419251631392596126345927163067175426047415134392740323952380268626845965312135442082910447018007692926882952605204098912302117406221841678433874370995788279954922622476904768084437243041730008138168349319765365773992703377/36926558271079751045310310431560424719190055827773033430034668349358771155786148771133360219841407857640304899857080542814882392450176637124915526868796576501746129802627646182250345420755536171556170182872620152766933348235305103156203556658224968405761957758238288083761015487304715001554700802288132510367728773573511228040505983981266605900110411500352875722079560682034215659349466692964880615208317227380782738904844728600101921510718056661328),
    (383087199925905587709410235406057162392580385653730289600332854714270682751218328041112751717341085548719828041794521661761684257826133795037458764003433476847505064061110980313861641982776493438932262552672854299379075373499669330759819903226589501285241077123921134774616052471048203266623614750521917735226307286448747287992042824234754799045829281548743776835144838725704989030888860735935725599488757371133724011479541697234848146043856260733/12308852757026583681770103477186808239730018609257677810011556116452923718595382923711120073280469285880101633285693514271627464150058879041638508956265525500582043267542548727416781806918512057185390060957540050922311116078435034385401185552741656135253985919412762694587005162434905000518233600762710836789242924524503742680168661327088868633370137166784291907359853560678071886449822230988293538402772409126927579634948242866700640503572685553776),
    (8893521495140312108450318430567253245172664918490360045701622010246894176918454414975245724550961221042842113071073869972171441869913928195847231940540048325718933529144467351452133179894197330193057885815036520202733737912172683519477136928764707437464568838144216053933701718572057652447737718445605624769446575186775534915546669974590174147824147689313495460408282129634818401151251297891537582012442328110607138168920591801212568116689634806437/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (5109750170903034115240713086245503249047109269270649758663995291216104405163499598751966217898316093406706581093288526005023969656859402765662159833617043210019172568741702971513553269909583022271767908031692142959759860331403483835044133948217883231521548954857009032758852778201356805535659800998110999378830398802944726269051418436944838027447252441886390623686026581832796535047953268952169690957157982378747461361052400014654241794601383599369/147706233084319004181241241726241698876760223311092133720138673397435084623144595084533440879365631430561219599428322171259529569800706548499662107475186306006984519210510584729001381683022144686224680731490480611067733392941220412624814226632899873623047831032953152335044061949218860006218803209152530041470915094294044912162023935925066423600441646001411502888318242728136862637397866771859522460833268909523130955619378914400407686042872226645312),
    (2089669577867592902833710794900322365124985210137075821432945961157980579810860416443624996889167613952909640920204805625493838851171177737863550120753438727891271129337957721266978603777270455777348255459641467539392291557895228346918024731079757961503120383677852488156511850001152837393960567710723285008324289939482661491647242263426233835175481395982162042164909502020801747771716606228878685465179138023883496084356938303589422210350121189429/73853116542159502090620620863120849438380111655546066860069336698717542311572297542266720439682815715280609799714161085629764784900353274249831053737593153003492259605255292364500690841511072343112340365745240305533866696470610206312407113316449936811523915516476576167522030974609430003109401604576265020735457547147022456081011967962533211800220823000705751444159121364068431318698933385929761230416634454761565477809689457200203843021436113322656),
    (1017894791222600490441479022833249738269021968477340647768341678142070494004139168024985620234965279879104782158927996451780683523422812036992825763168171818227206820681214935821692151406645503235151178098183241701361976951584390203151273878579189442391066409486029013506695194403785736939680859798274237625016609592117537566179469260686163588352632473936467636377293156221115991990673440092471953832494425141559374379886312806264334009912324789661/36926558271079751045310310431560424719190055827773033430034668349358771155786148771133360219841407857640304899857080542814882392450176637124915526868796576501746129802627646182250345420755536171556170182872620152766933348235305103156203556658224968405761957758238288083761015487304715001554700802288132510367728773573511228040505983981266605900110411500352875722079560682034215659349466692964880615208317227380782738904844728600101921510718056661328),
    (8131207771639224378290438639324599372786907109198057600636694771390708506851610701140905296394591134830725858642335733922757463235876967333886526491834081670255604898284444221237293409840268204067820170930358106015294868967748800279811526925962398566355814936545198626845951612243746414330574193351837501479874032857644145597843225449477999027500449521749169024321020021188212342853462435351070050465681952998022598399059822264691779975611582057663/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (2908372096059152714825024196729371654067590552555947545558855312993055389528642207146414548137456789316287371292116848971871492705819968967598464116943520858518847222039777165169878740378066197947462153243644186634973549303624315084296596371588666498926016149774662084863631593375057709616503712948875196435810413687427333858045462391843078695425872144504779730778798389426340289770307955581791672617065662743834306040712079681759978094886495604921/98470822056212669454160827817494465917840148874061422480092448931623389748763063389688960586243754287040813066285548114173019713200471032333108071650124204004656346140340389819334254455348096457483120487660320407378488928627480275083209484421933249082031887355302101556696041299479240004145868806101686694313943396196029941441349290616710949066961097334274335258878828485424575091598577847906348307222179273015420637079585942933605124028581484430208),
    (3056200359190715052154922719130228640056312820946638414088587708063388976731393438910006688011223537715358992414831753116974218566600646032689256418728379609012111986329034519635275082878531190481167105320136108861196749364725179727854444368272439573348539167294769963125403994001151079995600752042806707870720267174222486112462086533849941938184281883942069933463458881635415307858356199306934366850621987178098885642890968259759979993470195953079/98470822056212669454160827817494465917840148874061422480092448931623389748763063389688960586243754287040813066285548114173019713200471032333108071650124204004656346140340389819334254455348096457483120487660320407378488928627480275083209484421933249082031887355302101556696041299479240004145868806101686694313943396196029941441349290616710949066961097334274335258878828485424575091598577847906348307222179273015420637079585942933605124028581484430208),
    (6472025339774202242575881704667991832734829594209157945892002435551161242271735899106773358118744352606798237072804733514555265861798857702135797417112389682256507132988791909679962428376100042347564262731326848058411320996880548686658244981467546689707743624622520292408175993619896872163130129157597571063244986345395863778972013095291809991859354041700391532613107251898301820352202325402508562535395261233211993446327301604665208606404478128111/196941644112425338908321655634988931835680297748122844960184897863246779497526126779377921172487508574081626132571096228346039426400942064666216143300248408009312692280680779638668508910696192914966240975320640814756977857254960550166418968843866498164063774710604203113392082598958480008291737612203373388627886792392059882882698581233421898133922194668548670517757656970849150183197155695812696614444358546030841274159171885867210248057162968860416)]

def minusQ : Fin 32 → ℚ :=
  ![(52149374993422235883781604085971196421694246370870503973704126253395350232514454219471973105489113350076083271217273808738956270298859866372892644374636583249124433280183709861676528508817874941171256012472754311214207630082413571101104760930783966796875593304107257091009975196525884437084881935824172100788267489389309712765339667099256975308672038738361517427563565906196599857750757804711205028921282523853803331535990677380795053310681130434239429783506878589/1751583941913410740426009800439731056412774026986162830450125965444098178787683474934969245599369771407080042167668811345429895980635305028097109582706793028723226981567568318085472192480305659138705295327681719031081780038458570939958550488880268791020496482605287552431538040699599862022355232932791615098026743700750140569016485602492886846530650382158470567011047819286385910479171525954996176168003022799896160533618675573239646628026112183849483037903157700608),
    (192967079554657348828157347578768167106412937400652981017231078236010926437081155491191432800326776689794001590823202731599388473720870091082165787343943862491782478250102177385248936889935752726012244983972014725425055484581717377789760285538340373225736764580748128869788850514055630627197138273578780574862533930611283449574462234050161380040048459931899653112677124684805506867828770095342956132361013283312308577023389710311455846626161149269/6154426378513291840885051738593404119865009304628838905005778058226461859297691461855560036640234642940050816642846757135813732075029439520819254478132762750291021633771274363708390903459256028592695030478770025461155558039217517192700592776370828067626992959706381347293502581217452500259116800381355418394621462262251871340084330663544434316685068583392145953679926780339035943224911115494146769201386204563463789817474121433350320251786342776888),
    (10863831990104834960241978142233654822371426054589104415106221859754965820563761861336464037652432893851354294359157284452568094287925245338756282754222142559870191596336464143883873174273854851885581622120223761956728893240992487713643326560408962411698553607150069026657368161408002017607492539579363661321316499948112337278537594577700509808739321243486948038583553141400398270342662418117180843817992436558033030905354969909337823919743009820513/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (5160239951512102191491434282461967438839022753601654580654052743502182488552567795438888735682529848065305777459148228480603514725097896854910905141942930095036666157409640898042909890437339996000745520470830909105049247463288593576663272203570110668347002808425348024814777264613488007922145460972598775072122773208689534041615483259761179832903633250646981135573408869318209435697914501546773936642988131509881879426728258235402752784966419130755/147706233084319004181241241726241698876760223311092133720138673397435084623144595084533440879365631430561219599428322171259529569800706548499662107475186306006984519210510584729001381683022144686224680731490480611067733392941220412624814226632899873623047831032953152335044061949218860006218803209152530041470915094294044912162023935925066423600441646001411502888318242728136862637397866771859522460833268909523130955619378914400407686042872226645312),
    (9071356938047503662395109909043857925427386901841956801010478519360298575063627005153053475752483006727661876943501844017254103631162575160180990383275941902359452446821852318459048206794758904079021792417910410967237841535501471391964947094675295451475923944556138463569511400224334632102239985695964672950756704438665293270258874825842193785447594729266365128816268902403833051649713030418056572478837551358688133966944306039293274106129981388267/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (2816499157853384823917257414255042214640784951204063177008728650505876819186575581053949305118305446036450383922808009670124811526616974205039741887200764690555165874319684550778044780614074490153231464842547289137186525624481265091064960646649926522291393576826621174028182768999289044391237107836563926066723973969857372799062076291707651822754259053125039518797639589773106324061706180550335809153350437552395694672428457739324363919268244538961/98470822056212669454160827817494465917840148874061422480092448931623389748763063389688960586243754287040813066285548114173019713200471032333108071650124204004656346140340389819334254455348096457483120487660320407378488928627480275083209484421933249082031887355302101556696041299479240004145868806101686694313943396196029941441349290616710949066961097334274335258878828485424575091598577847906348307222179273015420637079585942933605124028581484430208),
    (1533959041331503352263661362890301600400101520241301559750476393689147643537134184127520033489300900598929405323764858634772612175907369305976852616680464725741167769373395410255451561407792267560984333337597352461999203501171389807232663667397269357363630513885335518480822553456437564879057431752961974237219421098700312019348359279988338696714788045393432837618537083989927886637490362326978649872224085501258068649268237594508801593003860217637/49235411028106334727080413908747232958920074437030711240046224465811694874381531694844480293121877143520406533142774057086509856600235516166554035825062102002328173070170194909667127227674048228741560243830160203689244464313740137541604742210966624541015943677651050778348020649739620002072934403050843347156971698098014970720674645308355474533480548667137167629439414242712287545799288923953174153611089636507710318539792971466802562014290742215104),
    (8762606152864150955147082706179702542845488640481545833367590799255869905375903761461200843940360820090130767309792262286691349980574870392622573510651166706588333655515505391347143246033870919327308964619230844426140294868270909785049103349420937678906279076354148550797274201636025747584797488208735320847757196581994840455129053238209596010366526285788247360012390850837015336889339869838922978906042661197473396236030944715074864586708946729189/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (18306977979358272559914777235393172634243112169892063931378485764390916714266169651168215852232786209608122663037087502594315381134733402272187645107913341594391144572974639275225142007718552250096026936854075221851496784926488517832481185174409632571343124960474497723198416237553757238910256327749726274598058267724751116066398511348120934546532255646403050885070267441245007423501933019351964058511522766952160527705110107532497188174590716865331/590824932337276016724964966904966795507040893244368534880554693589740338492578380338133763517462525722244878397713288685038118279202826193998648429900745224027938076842042338916005526732088578744898722925961922444270933571764881650499256906531599494492191324131812609340176247796875440024875212836610120165883660377176179648648095743700265694401766584005646011553272970912547450549591467087438089843333075638092523822477515657601630744171488906581248),
    (834921335536883272502906682228646137613810272272300415974205617909269301990977229558311874550855376581281664834651524368663772094270273515226519622551757442256631963704325945279317216017745534877875806714117623310325594931906667465059262211234503224669644234388908972726815115989194202270243256287383803726735704398816069453895070815469709420785879803441961075673239585446315410252721869134461554878604879039460242391686724756589055792350905908887/24617705514053167363540206954373616479460037218515355620023112232905847437190765847422240146560938571760203266571387028543254928300117758083277017912531051001164086535085097454833563613837024114370780121915080101844622232156870068770802371105483312270507971838825525389174010324869810001036467201525421673578485849049007485360337322654177737266740274333568583814719707121356143772899644461976587076805544818253855159269896485733401281007145371107552),
    (8893820667636630006891571356009267077193041238919169392432793763318717460030508978421905145487247831762694820782717197316390215043164687960495132830012335955855948162287732795816230657933174103149098764768907357856814554170233651746381086174372139068704669036987216843208479253842942026409529041989099760539106393500984864211925949225422967089355975409321227813193124196245129706802407919411059931733148703392529564575817647815254562212128007177827/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (5/128),
    (387932796596776522956504338885854573242741409480013750350975514525021830837591734949606026967329733055748957207590472342846125244617610354754841827039240211786779245880678119668268024870067942857569689993541045986103178137240987794951453502148707191682031977463117330110279436423140034042892152875657561672808730141803419779394095156608116119570295150349243590604999390175227296542124982345590797098962033655042517324829463670433773428002917628349/12308852757026583681770103477186808239730018609257677810011556116452923718595382923711120073280469285880101633285693514271627464150058879041638508956265525500582043267542548727416781806918512057185390060957540050922311116078435034385401185552741656135253985919412762694587005162434905000518233600762710836789242924524503742680168661327088868633370137166784291907359853560678071886449822230988293538402772409126927579634948242866700640503572685553776),
    (3664121244986040660928304626389353019871732941377300818649252490974584061047006559099327836784183160607878952873490444793376195917646898539513889523928741794179186010495993534001943160169754841517603815542655496309742330514145591374256151418595262263348932634684799295963285609323308204477264675417865980991523708632835479284880948264485098868645273025126586496479640995738987751623127889878474305729335686391393947133470232558240368934283463120987/147706233084319004181241241726241698876760223311092133720138673397435084623144595084533440879365631430561219599428322171259529569800706548499662107475186306006984519210510584729001381683022144686224680731490480611067733392941220412624814226632899873623047831032953152335044061949218860006218803209152530041470915094294044912162023935925066423600441646001411502888318242728136862637397866771859522460833268909523130955619378914400407686042872226645312),
    (14306056693213490303482671011508381279091377853975432691436625698185241445584279515003472693248426543432923939057088980075454917324334387196047819461923694138167683399100375803781432286915249571155938972032024659286896249091408297215342107439138890386705490185833126690707797081765121838746537538340482195350267324418563971045376447614620306983073813404780153582141028391410232637036342459429933120514669393994891827947917432650439629341782359103357/590824932337276016724964966904966795507040893244368534880554693589740338492578380338133763517462525722244878397713288685038118279202826193998648429900745224027938076842042338916005526732088578744898722925961922444270933571764881650499256906531599494492191324131812609340176247796875440024875212836610120165883660377176179648648095743700265694401766584005646011553272970912547450549591467087438089843333075638092523822477515657601630744171488906581248),
    (176616221379512218404434857641314868079135886555068479275630497100234925997511578395236365658332425132923752342874589203831472650963015533810426330600966310625676262523077373122854374876035208165609516156430623947856302985550949358903086034817548067943433883993359974790621303804100894230520371606092538273003272180329210494762404921116201165723825256444974192572188371123226014666283647748882816464317160477914619317433478196028802134408677058454967004677779118233/5254751825740232221278029401319193169238322080958488491350377896332294536363050424804907736798109314221240126503006434036289687941905915084291328748120379086169680944702704954256416577440916977416115885983045157093245340115375712819875651466640806373061489447815862657294614122098799586067065698798374845294080231102250421707049456807478660539591951146475411701033143457859157731437514577864988528504009068399688481600856026719718939884078336551548449113709473101824),
    (825448830289497798304774053629189160640563899879678370068318622536424569034550587669678308020168005077343933634613365840744155918676503559966710149728783211052084740631569680813670957537700860686487916010987419419452541298388515804598958400521082323467843473020575970828299791418803802990985885514048441958230056807881893224541054639376292834620299569550533994316691006212297745543416921854973175196430779328036864647665232680061324126291424753189/24617705514053167363540206954373616479460037218515355620023112232905847437190765847422240146560938571760203266571387028543254928300117758083277017912531051001164086535085097454833563613837024114370780121915080101844622232156870068770802371105483312270507971838825525389174010324869810001036467201525421673578485849049007485360337322654177737266740274333568583814719707121356143772899644461976587076805544818253855159269896485733401281007145371107552),
    (761268814927254328246128339440438809652800978426369445880483875107453091235853305698022800645031488600663268094349733934699668970732128421813758295202573547760354384057747775143884620821851967712826371336806438167173367629082769887889376713640877293667653820484454343931516864518500624139082976665600729252096130304003039507992305216749774525989074900474928531328585728720145002908556050556964579260571121131676472243226426643213413110882107555921/24617705514053167363540206954373616479460037218515355620023112232905847437190765847422240146560938571760203266571387028543254928300117758083277017912531051001164086535085097454833563613837024114370780121915080101844622232156870068770802371105483312270507971838825525389174010324869810001036467201525421673578485849049007485360337322654177737266740274333568583814719707121356143772899644461976587076805544818253855159269896485733401281007145371107552),
    (451421511394232413135216949592772861567527778052561974591210573745743729130603851991141087669979313280692596426053503712636353505678825125619573620528971899950160847315436650946219983220234684627524345196269382321860099422774329935556954106308917189058257432690616007670296320841158967556545873944278337066408166130157744282868644823962864718997956666903935573719884660186448767779778591909396551326231346048003453288273711850004613468049987664779/18463279135539875522655155215780212359595027913886516715017334174679385577893074385566680109920703928820152449928540271407441196225088318562457763434398288250873064901313823091125172710377768085778085091436310076383466674117652551578101778329112484202880978879119144041880507743652357500777350401144066255183864386786755614020252991990633302950055205750176437861039780341017107829674733346482440307604158613690391369452422364300050960755359028330664),
    (1924740849424313783810147473888537876205657367591163918438113513902274595286263125021601116048848504791016099771710062455245875850625774763299808870063244341443172598045110137805008708048929239635732946826041104364574390605823535009386170242736107780970531457054641627671552047064907830382357842186067696119314645613757082292718443677000640885167209548305351423015051638111416036772945314775047428193350267812769611290419097005854543822322760580611/73853116542159502090620620863120849438380111655546066860069336698717542311572297542266720439682815715280609799714161085629764784900353274249831053737593153003492259605255292364500690841511072343112340365745240305533866696470610206312407113316449936811523915516476576167522030974609430003109401604576265020735457547147022456081011967962533211800220823000705751444159121364068431318698933385929761230416634454761565477809689457200203843021436113322656),
    (763603992961394643080713687302692547697829926741765743562394970672283501969135708095539524481521307464187638923913990566497432608310365533966200443206902025414142722105152176743955111607652787427438109142398954781438400278750899617177405301967216541238089446957758208560238862324630397075881094420254382505417270802273101728008695971161289167874973362439926905832100314507396491219189976675992978836876361370097321842924649060148364830059505529031/24617705514053167363540206954373616479460037218515355620023112232905847437190765847422240146560938571760203266571387028543254928300117758083277017912531051001164086535085097454833563613837024114370780121915080101844622232156870068770802371105483312270507971838825525389174010324869810001036467201525421673578485849049007485360337322654177737266740274333568583814719707121356143772899644461976587076805544818253855159269896485733401281007145371107552),
    (6765039174006201842578921024099182948413633856678453944080484870674232903659492737459940279851762414740641594640076285264644867514909057213649945875613694414117257100634115171891293770356445631858820480882920823338752463312888254959318675672723534960090106193719780374656527455596875676101220118655711680255495578692195222496352592859989580352025182530524675326902300358557662452668404376609627069259027375359053850461459894575251894468411786580133/196941644112425338908321655634988931835680297748122844960184897863246779497526126779377921172487508574081626132571096228346039426400942064666216143300248408009312692280680779638668508910696192914966240975320640814756977857254960550166418968843866498164063774710604203113392082598958480008291737612203373388627886792392059882882698581233421898133922194668548670517757656970849150183197155695812696614444358546030841274159171885867210248057162968860416),
    (264248713859490495103366450553050851243432562736742182527882636799821699819690697845302031034801114810411699420697362345100639703259902103296094084301737829410383068390347978287996865049524044421271393779431619697717842638097287423907832423753178649549263796115961397525167681908148076832135488544424036613975034475331611014901185261555989692461149650341458222737884667064035672607346686421957033420608847367064297793353656797046651182161471459489/9231639567769937761327577607890106179797513956943258357508667087339692788946537192783340054960351964410076224964270135703720598112544159281228881717199144125436532450656911545562586355188884042889042545718155038191733337058826275789050889164556242101440489439559572020940253871826178750388675200572033127591932193393377807010126495995316651475027602875088218930519890170508553914837366673241220153802079306845195684726211182150025480377679514165332),
    (193108048694127946200610615959059176295272888712437286762694701282018524830496552345416126431344122409393262019280661490107516125776273072532474022881580933469436320080149157574843610474815255067577308128586699441632684690701260159163877096909882003584066521419688266818535885090566679632882992648573754782050687748166368314759249254354149745269902145687637233687423004408337251936112514350416310275342259099649624857852361740966970942714718293189/6154426378513291840885051738593404119865009304628838905005778058226461859297691461855560036640234642940050816642846757135813732075029439520819254478132762750291021633771274363708390903459256028592695030478770025461155558039217517192700592776370828067626992959706381347293502581217452500259116800381355418394621462262251871340084330663544434316685068583392145953679926780339035943224911115494146769201386204563463789817474121433350320251786342776888),
    (9569757640399563414204836785212959114422362995396156669315712164432491400974619970591434385369742707777310336857466401435269754355174390366610531493858239925154131372169355739673039530483570755585027205621273556180732936205479868058624641400347776765416410040974927987946806025080299848329612682698460630414417811599980079104706322016043128802231058060862942400631498211382289428523482048590902725591716285579784231283501772498838392638669393524227/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (4121889396866903646086864521644602930750404687672608598844671796123588383783037594031373837062035871003369643870981609698696628455684756515566721883582100915417359881915208574049033085279301020617274637686462895231973476727422791954006755216338358869918940484702562988181401093624821944853015399573922128213101794590433080741075077558371813447580350433201828306833863588675757379789413404289050462844921324466448223365158782135371238583078130565963/147706233084319004181241241726241698876760223311092133720138673397435084623144595084533440879365631430561219599428322171259529569800706548499662107475186306006984519210510584729001381683022144686224680731490480611067733392941220412624814226632899873623047831032953152335044061949218860006218803209152530041470915094294044912162023935925066423600441646001411502888318242728136862637397866771859522460833268909523130955619378914400407686042872226645312),
    (2526150206017375977830078009044730724773771768334553357321387582511865814662408179948045030591008368252128471561930262226366460205100901902750890737846133334826995095990498051514314573817171565667173017399436051556474376971517909547607419851198363089217124336101933522313615085911936537800377032575293278787641806757206242013416005734232091902338320041561947423095035583233475209646966730391731391435860515398714346278748652771423317978489635893237/73853116542159502090620620863120849438380111655546066860069336698717542311572297542266720439682815715280609799714161085629764784900353274249831053737593153003492259605255292364500690841511072343112340365745240305533866696470610206312407113316449936811523915516476576167522030974609430003109401604576265020735457547147022456081011967962533211800220823000705751444159121364068431318698933385929761230416634454761565477809689457200203843021436113322656),
    (161251887589985493736301922392409600835044565094809242701103136711606587904061891271356174188140338902926784260267442184268683250589153472914299333266451776641490786497876618821119304673821938435888682291419439730821419664140272343013931051569983885371131993800482998966046034194094868832185992543091755534120804844528364273294019342267874910050533530604448387031584923300752810839833528527229135577253175196217443350208310341405254510563444218959/4615819783884968880663788803945053089898756978471629178754333543669846394473268596391670027480175982205038112482135067851860299056272079640614440858599572062718266225328455772781293177594442021444521272859077519095866668529413137894525444582278121050720244719779786010470126935913089375194337600286016563795966096696688903505063247997658325737513801437544109465259945085254276957418683336620610076901039653422597842363105591075012740188839757082666),
    (10332071363900651144364716576455612986808120804688459114380639403288677071041463684425774813526112793989426591286204537484683732989211351228571236942564206580617460003029378869887879300537499881710264920505951970368171805149903751298290251403150085636525163942573945415034556131408611086446776207792228753703990353929111468422409766541155303922554756228427268836718760319828895486821270911131370257138476660692368771053362542035359180779747446273001/295412466168638008362482483452483397753520446622184267440277346794870169246289190169066881758731262861122439198856644342519059139601413096999324214950372612013969038421021169458002763366044289372449361462980961222135466785882440825249628453265799747246095662065906304670088123898437720012437606418305060082941830188588089824324047871850132847200883292002823005776636485456273725274795733543719044921666537819046261911238757828800815372085744453290624),
    (3246054282454139126060027541864032465797418752072891359446922745233406469769049254709145488502777853623763445350729908163942239369209470553220790361189241891772174411731497198538512163081189830645232877235125838826182008735593202108403996404782161568700976809931719262429870987842394790642613087432480221958811048574824537482038868271701355621259196438887366222901128390912695653454603159912355096584320541819629483776762041751590342156899847171967/98470822056212669454160827817494465917840148874061422480092448931623389748763063389688960586243754287040813066285548114173019713200471032333108071650124204004656346140340389819334254455348096457483120487660320407378488928627480275083209484421933249082031887355302101556696041299479240004145868806101686694313943396196029941441349290616710949066961097334274335258878828485424575091598577847906348307222179273015420637079585942933605124028581484430208),
    (3098226019322576788730129019463175479808696483682200490917190350163072882566298022945553348629011105224691824228015004018839513508428793488129998059404383141278909647442239844073115820580724838111527925158633916599958808674492337464846148408098388494278453792411611384168098587216301420263516048338548710523901195088029385227622244129694492378500786699450076020216467898703620635366554916187212402350764217385364904174583153173590340258316146823809/98470822056212669454160827817494465917840148874061422480092448931623389748763063389688960586243754287040813066285548114173019713200471032333108071650124204004656346140340389819334254455348096457483120487660320407378488928627480275083209484421933249082031887355302101556696041299479240004145868806101686694313943396196029941441349290616710949066961097334274335258878828485424575091598577847906348307222179273015420637079585942933605124028581484430208),
    (5836827417252381439194221772518816406995189015048519864119553680901762476323647024604346715161724933273303396212888780757072198288260021339502711539153135818325536134553756817736819378542412014837825798226213202863899795081554485698742940571274109445546242294790242402178829168815008128355103471605113265725997938179107878901196648231797058641510783125083900374746746308779770066097619905585784975867377147893715586188620941262035431897168207425665/196941644112425338908321655634988931835680297748122844960184897863246779497526126779377921172487508574081626132571096228346039426400942064666216143300248408009312692280680779638668508910696192914966240975320640814756977857254960550166418968843866498164063774710604203113392082598958480008291737612203373388627886792392059882882698581233421898133922194668548670517757656970849150183197155695812696614444358546030841274159171885867210248057162968860416)]

end SixBirdsQGGR.Substrate.IntrinsicExplicitGeometryPair

end P2368_Segment_40
/- P2368 END 40 PairData -/

/- P2368 BEGIN 41 ActualPairReturn source-sha256=1ec7224142b1d5d9dc976844f552af167d018916b4bb377b4f037b0483e6016e -/
section P2368_Segment_41

/-! P2359 mathematical Source ONLY, not an executed arithmetic or Lean check.
PairData is Root's unchanged literal Source, to be staged through an honest
fresh Source route after actual repaired39 TrackAEventPackage a7b41cff.
The closed rational facts below supply their OWN decide +kernel proof bodies;
neither a JSON certificate nor a desired pair equation is a theorem premise.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.IntrinsicExplicitGeometryPair
open Retained
open TrackAContinuation (raw_mul)
open TrackAContinuation.CompleteEventMass
open TrackAContinuation.CompleteEventMass.EventParents

abbrev VQ := Fin 32 → ℚ
abbrev VR := Fin 32 → ℝ
abbrev Prep := InputFamily.Preparation

/-- Exact original native kernel, not its row-normalized proxy. -/
def kernelQ (i j : Fin 32) : ℚ :=
  (TrackAContinuation.NativeKernel.integerMatrix i j : ℚ) / (2 : ℚ)^57
def rawQ (z : VQ) (j : Fin 32) : ℚ := ∑ i, z i * kernelQ i j
def massQ (z : VQ) : ℚ := ∑ i, z i
def groupQ (z : VQ) (g : Fin 4) : ℚ :=
  ∑ i, if InputFamily.primaryLens i = g then z i else 0
def groupR (z : VR) (g : Fin 4) : ℝ :=
  ∑ i, if InputFamily.primaryLens i = g then z i else 0

/-- These are finite closed arithmetic propositions, with no scientific
certificate-field hypotheses. Actual evaluation and kernel audit are unpaid. -/
theorem plusQ_positive : ∀ i, 0 < plusQ i := by decide +kernel
theorem minusQ_positive : ∀ i, 0 < minusQ i := by decide +kernel
theorem plusQ_mass : massQ plusQ = 1 := by decide +kernel
theorem minusQ_mass : massQ minusQ = 1 := by decide +kernel
theorem first_mass_equalQ : massQ (rawQ plusQ) = massQ (rawQ minusQ) := by
  decide +kernel
theorem first_groups_equalQ : ∀ g, groupQ (rawQ plusQ) g = groupQ (rawQ minusQ) g := by
  decide +kernel
theorem first_mass_positiveQ : 0 < massQ (rawQ plusQ) ∧ 0 < massQ (rawQ minusQ) := by
  decide +kernel
theorem second_mass_positiveQ :
    0 < massQ (rawQ (rawQ plusQ)) ∧ 0 < massQ (rawQ (rawQ minusQ)) := by
  decide +kernel

/-- Cross multiplication concerns the actual second normalized group1
probability, not the second total mass or a proxy observable. -/
theorem second_group1_cross_neQ :
    groupQ (rawQ (rawQ plusQ)) 1 * massQ (rawQ (rawQ minusQ)) ≠
      groupQ (rawQ (rawQ minusQ)) 1 * massQ (rawQ (rawQ plusQ)) := by
  decide +kernel

theorem first_normalized_groups_equalQ (g : Fin 4) :
    groupQ (rawQ plusQ) g / massQ (rawQ plusQ) =
      groupQ (rawQ minusQ) g / massQ (rawQ minusQ) := by
  rw [first_groups_equalQ g, first_mass_equalQ]

theorem second_normalized_group1_neQ :
    groupQ (rawQ (rawQ plusQ)) 1 / massQ (rawQ (rawQ plusQ)) ≠
      groupQ (rawQ (rawQ minusQ)) 1 / massQ (rawQ (rawQ minusQ)) := by
  intro he
  exact second_group1_cross_neQ ((div_eq_div_iff
    second_mass_positiveQ.1.ne' second_mass_positiveQ.2.ne').mp he)

/-- Actual real native entry return through its inspected integer-scale proof. -/
theorem kernelQ_real (i j : Fin 32) : (kernelQ i j : ℝ) = InputCode.retainedK 0 i j := by
  simp only [kernelQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  rw [TrackAContinuation.NativeKernel.original_scale]
  change (TrackAContinuation.NativeKernel.integerMatrix i j : ℝ) / (2 : ℝ)^57 =
    ((2 : ℝ)^57)⁻¹ * (TrackAContinuation.NativeKernel.integerMatrix i j : ℝ)
  rw [div_eq_mul_inv, mul_comm]

theorem rawQ_real (z : VQ) :
    raw (InputCode.retainedK 0) (fun i => (z i : ℝ)) = fun j => (rawQ z j : ℝ) := by
  funext j
  simp only [raw, rawQ, Rat.cast_sum, Rat.cast_mul, kernelQ_real]

theorem massQ_real (z : VQ) : mass (fun i => (z i : ℝ)) = (massQ z : ℝ) := by
  simp only [mass, massQ, Rat.cast_sum]

theorem groupQ_real (z : VQ) (g : Fin 4) :
    groupR (fun i => (z i : ℝ)) g = (groupQ z g : ℝ) := by
  unfold groupR groupQ
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

def plus : Prep := ⟨fun i => (plusQ i : ℝ), by
  constructor
  · intro i
    have hpos : (0 : ℝ) < (plusQ i : ℝ) := by exact_mod_cast plusQ_positive i
    exact hpos.le
  · change mass (fun i => (plusQ i : ℝ)) = 1
    rw [massQ_real, plusQ_mass]
    norm_num⟩

def minus : Prep := ⟨fun i => (minusQ i : ℝ), by
  constructor
  · intro i
    have hpos : (0 : ℝ) < (minusQ i : ℝ) := by exact_mod_cast minusQ_positive i
    exact hpos.le
  · change mass (fun i => (minusQ i : ℝ)) = 1
    rw [massQ_real, minusQ_mass]
    norm_num⟩

theorem plus_positive (i : Fin 32) : 0 < plus.val i := by
  change 0 < (plusQ i : ℝ)
  exact_mod_cast plusQ_positive i
theorem minus_positive (i : Fin 32) : 0 < minus.val i := by
  change 0 < (minusQ i : ℝ)
  exact_mod_cast minusQ_positive i

/-- Generic original one/two-success formulas. No inverse/radius/3x3
criterion from the older generic construction is used. -/
theorem first_survival (p : Prep) :
    survive 0 1 p.val = fun j => raw (InputCode.retainedK 0) p.val j / scale 0 := by
  funext j
  rw [survive_raw_power, pow_one, pow_one]

theorem second_survival (p : Prep) :
    survive 0 2 p.val = fun j =>
      raw (InputCode.retainedK 0) (raw (InputCode.retainedK 0) p.val) j / (scale 0)^2 := by
  funext j
  rw [survive_raw_power, pow_two]
  change raw (InputCode.retainedK 0 * InputCode.retainedK 0) p.val j / (scale 0)^2 =
    raw (InputCode.retainedK 0) (raw (InputCode.retainedK 0) p.val) j / (scale 0)^2
  rw [raw_mul]

theorem mass_div (z : VR) (c : ℝ) : mass (fun i => z i / c) = mass z / c := by
  unfold mass
  rw [← Finset.sum_div]

theorem original_first_conditional (p : Prep) (j : Fin 32) :
    (successPreparation 0 1 p).val j =
      raw (InputCode.retainedK 0) p.val j / mass (raw (InputCode.retainedK 0) p.val) := by
  rw [conditional_native_return]
  change raw ((InputCode.retainedK 0)^1) p.val j /
    Retained.total ((InputCode.retainedK 0)^1) p.val = _
  simp only [pow_one, Retained.total, mass]

theorem original_second_conditional (p : Prep) (j : Fin 32) :
    (successPreparation 0 2 p).val j =
      raw (InputCode.retainedK 0) (raw (InputCode.retainedK 0) p.val) j /
        mass (raw (InputCode.retainedK 0) (raw (InputCode.retainedK 0) p.val)) := by
  rw [conditional_native_return]
  change raw ((InputCode.retainedK 0)^2) p.val j /
    Retained.total ((InputCode.retainedK 0)^2) p.val = _
  simp only [pow_two, raw_mul, Retained.total, mass]

theorem measure_of_val (p : Prep) (z : VR) (c : ℝ)
    (hv : ∀ i, p.val i = z i / c) (g : Fin 4) :
    InputFamily.measure p g = groupR z g / c := by
  unfold InputFamily.measure groupR
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv i]
  split_ifs <;> simp

/-- This generic bridge assumes only a rational-coordinate representation of
an original simplex point. All instances below are the two closed literals. -/
theorem rational_first_measure (p : Prep) (z : VQ)
    (hp : p.val = fun i => (z i : ℝ)) (g : Fin 4) :
    InputFamily.measure (successPreparation 0 1 p) g =
      (groupQ (rawQ z) g / massQ (rawQ z) : ℚ) := by
  rw [measure_of_val _ _ _ (original_first_conditional p)]
  simp_rw [hp, rawQ_real]
  rw [groupQ_real, massQ_real, Rat.cast_div]

theorem rational_second_measure (p : Prep) (z : VQ)
    (hp : p.val = fun i => (z i : ℝ)) (g : Fin 4) :
    InputFamily.measure (successPreparation 0 2 p) g =
      (groupQ (rawQ (rawQ z)) g / massQ (rawQ (rawQ z)) : ℚ) := by
  rw [measure_of_val _ _ _ (original_second_conditional p)]
  simp_rw [hp, rawQ_real]
  rw [groupQ_real, massQ_real, Rat.cast_div]

theorem first_success_mass_equal : mass (survive 0 1 plus.val) = mass (survive 0 1 minus.val) := by
  rw [first_survival, first_survival, mass_div, mass_div]
  change mass (raw (InputCode.retainedK 0) (fun i => (plusQ i : ℝ))) / scale 0 =
    mass (raw (InputCode.retainedK 0) (fun i => (minusQ i : ℝ))) / scale 0
  rw [rawQ_real, rawQ_real, massQ_real, massQ_real, first_mass_equalQ]

theorem first_native_geometry_equal :
    InputFamily.qG InputCode.retainedK 0 (successPreparation 0 1 plus) =
      InputFamily.qG InputCode.retainedK 0 (successPreparation 0 1 minus) := by
  unfold InputFamily.qG
  apply Prod.ext
  · rfl
  · funext g
    change InputFamily.measure _ g = InputFamily.measure _ g
    rw [rational_first_measure plus plusQ rfl, rational_first_measure minus minusQ rfl,
      first_normalized_groups_equalQ]

theorem second_native_measure_ne :
    InputFamily.measure (successPreparation 0 2 plus) 1 ≠
      InputFamily.measure (successPreparation 0 2 minus) 1 := by
  rw [rational_second_measure plus plusQ rfl, rational_second_measure minus minusQ rfl]
  exact_mod_cast second_normalized_group1_neQ

abbrev endpoint (d t : ℕ) (p : Prep) : View d := PositiveCofactorPair.endpoint d t p
abbrev validEndpoint (d t : ℕ) (p : Prep) : ValidView d := PositiveCofactorPair.validEndpoint d t p

theorem full_current_geometry_equal (d t : ℕ) :
    qG 0 (endpoint d t plus) = qG 0 (endpoint d t minus) := by
  change project (InputFamily.qG InputCode.retainedK 0) _ =
    project (InputFamily.qG InputCode.retainedK 0) _
  rw [PositiveCofactorPair.whole_endpoint_return, PositiveCofactorPair.whole_endpoint_return,
    first_success_mass_equal, first_native_geometry_equal]

/-- Only the actual TT conditioned geometry measure is projected. This readout
never accesses liveMass/failed mass or substitutes a row-normalized proxy. -/
def futureGroup1 {d : ℕ} (P : ParentView GeometryValue d) : Option ℝ :=
  (firstReadout P).map (fun geometry => geometry.2 1)

theorem full_future_measure_return (d t : ℕ) (p : Prep) :
    futureGroup1 (qG 0 (step 0 (endpoint d t p))) =
      some (InputFamily.measure (successPreparation 0 2 p) 1) := by
  unfold futureGroup1 qG
  rw [PositiveCofactorPair.whole_future_return]
  rfl

theorem full_future_measure_ne (d t : ℕ) :
    futureGroup1 (qG 0 (step 0 (endpoint d t plus))) ≠
      futureGroup1 (qG 0 (step 0 (endpoint d t minus))) := by
  rw [full_future_measure_return, full_future_measure_return]
  intro he
  exact second_native_measure_ne (Option.some.inj he)

/-- Closed concrete ORIGINAL lawful pair: no determinant, inverse/radius,
certificate-field, target equation or extra normalization hypothesis remains. -/
theorem explicit_original_lawful_geometry_pair (d t : ℕ) :
    let v := validEndpoint d t plus
    let w := validEndpoint d t minus
    (∀ i, 0 < plus.val i) ∧ (∀ i, 0 < minus.val i) ∧
      qG 0 v.val = qG 0 w.val ∧
      futureGroup1 (qG 0 (validRun 0 1 v).val) ≠
        futureGroup1 (qG 0 (validRun 0 1 w).val) ∧
      qG 0 (validRun 0 1 v).val ≠ qG 0 (validRun 0 1 w).val := by
  dsimp only
  refine ⟨plus_positive, minus_positive, full_current_geometry_equal d t,
    full_future_measure_ne d t, ?_⟩
  intro he
  exact full_future_measure_ne d t (congrArg futureGroup1 he)

theorem exists_original_lawful_geometry_pair (d t : ℕ) :
    ∃ v w : ValidView d,
      qG 0 v.val = qG 0 w.val ∧
      futureGroup1 (qG 0 (validRun 0 1 v).val) ≠
        futureGroup1 (qG 0 (validRun 0 1 w).val) ∧
      qG 0 (validRun 0 1 v).val ≠ qG 0 (validRun 0 1 w).val := by
  have h := explicit_original_lawful_geometry_pair d t
  dsimp only at h
  exact ⟨validEndpoint d t plus, validEndpoint d t minus,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem explicit_measure_has_no_current_parent_factor (d : ℕ) :
    ¬ ∃ F : Set.range (fun v : ValidView d => qG 0 v.val) → Option ℝ,
      ∀ v : ValidView d,
        futureGroup1 (qG 0 (validRun 0 1 v).val) = F ⟨qG 0 v.val, ⟨v, rfl⟩⟩ := by
  let v := validEndpoint d 0 plus
  let w := validEndpoint d 0 minus
  have hcurrent : qG 0 v.val = qG 0 w.val := full_current_geometry_equal d 0
  have hfuture : futureGroup1 (qG 0 (validRun 0 1 v).val) ≠
      futureGroup1 (qG 0 (validRun 0 1 w).val) := full_future_measure_ne d 0
  rintro ⟨F, hF⟩
  apply hfuture
  have he : (⟨qG 0 v.val, ⟨v, rfl⟩⟩ : Set.range (fun z : ValidView d => qG 0 z.val)) =
      ⟨qG 0 w.val, ⟨w, rfl⟩⟩ := Subtype.ext hcurrent
  exact (hF v).trans ((congrArg F he).trans (hF w).symm)

end SixBirdsQGGR.Substrate.IntrinsicExplicitGeometryPair
end

end P2368_Segment_41
/- P2368 END 41 ActualPairReturn -/
