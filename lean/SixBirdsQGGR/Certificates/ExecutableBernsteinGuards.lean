import SixBirdsQGGR.Entropy.BernsteinGuards
import Mathlib.Algebra.Polynomial.Degree.Operations
import SixBirdsQGGR.Certificates.Q5CurveRecords

/- P4130 LIBRARY-COMBINATOR CANDIDATE: retains Root Source005 complete science.
   Six runtime recursions are replaced by imported executable library operations.
   Proofs recover their exact original equations. No new handwritten runtime recursion.

   ROOT P4126: one new owner of the three complete P4118 scientific bodies.
   Internal imports are replaced by literal preceding bodies, with scopes isolated.
   No intermediate binary is needed; all original statements/data paths are retained. -/

section P4126_Source1

/-!
P4118 source candidate, original I.CERT / T5.Q5.
Executable dense rational polynomial operations. Only `denote` and
`inputPolynomial` below use Mathlib Polynomial; they occur in specifications
and proofs, never in the executable data path.
-/
namespace SixBirdsQGGR.BernsteinExec
open Polynomial
open scoped Polynomial

/-- Internal order is ascending. The actual JSON boundary remains descending. -/
abbrev Dense := List ℚ

def coeff (cs : Dense) (i : ℕ) : ℚ := cs.getD i 0

@[simp] theorem coeff_nil (i : ℕ) : coeff [] i = 0 := rfl
@[simp] theorem coeff_cons_zero (a : ℚ) (as : Dense) : coeff (a :: as) 0 = a := rfl
theorem coeff_cons_succ (a : ℚ) (as : Dense) (i : ℕ) :
    coeff (a :: as) (i + 1) = coeff as i := List.getD_cons_succ

noncomputable def denote : Dense → ℚ[X]
  | [] => 0
  | a :: as => C a + X * denote as

theorem denote_coeff (cs : Dense) (i : ℕ) : (denote cs).coeff i = coeff cs i := by
  induction cs generalizing i with
  | nil => simp [denote]
  | cons a as ih =>
      cases i with
      | zero => simp [denote]
      | succ i => simp [denote, coeff_cons_succ, Polynomial.coeff_X_mul, ih]

def add (xs ys : Dense) : Dense :=
  List.zipWithAll (fun x y => x.getD 0 + y.getD 0) xs ys

@[simp] theorem add_nil_left (ys : Dense) : add [] ys = ys := by simp [add]
@[simp] theorem add_nil_right (xs : Dense) : add xs [] = xs := by simp [add]
theorem add_cons_cons (x y : ℚ) (xs ys : Dense) :
    add (x :: xs) (y :: ys) = (x + y) :: add xs ys := rfl

def scale (a : ℚ) (cs : Dense) : Dense := cs.map (a * ·)

theorem denote_add (xs ys : Dense) : denote (add xs ys) = denote xs + denote ys := by
  induction xs generalizing ys with
  | nil => simp [denote]
  | cons a as ih =>
      cases ys with
      | nil => simp [denote]
      | cons b bs =>
          simp only [add_cons_cons, denote, ih, Polynomial.C_add]
          ring

theorem denote_scale (a : ℚ) (cs : Dense) : denote (scale a cs) = C a * denote cs := by
  induction cs with
  | nil => simp [scale, denote]
  | cons b bs ih =>
      change C (a * b) + X * denote (scale a bs) = C a * (C b + X * denote bs)
      rw [ih, Polynomial.C_mul]
      ring

def mulLinear (a b : ℚ) (cs : Dense) : Dense :=
  add (scale a cs) (0 :: scale b cs)

theorem denote_mulLinear (a b : ℚ) (cs : Dense) :
    denote (mulLinear a b cs) = (C a + C b * X) * denote cs := by
  rw [mulLinear, denote_add, denote_scale]
  simp only [denote, Polynomial.C_0, zero_add, denote_scale]
  ring

/-- Horner substitution by lo+(hi-lo)*X, computed entirely on rational lists. -/
def composeAffine (cs : Dense) (lo hi : ℚ) : Dense :=
  cs.foldr (fun a rest => add [a] (mulLinear lo (hi - lo) rest)) []

@[simp] theorem composeAffine_nil (lo hi : ℚ) : composeAffine [] lo hi = [] := rfl
theorem composeAffine_cons (a : ℚ) (as : Dense) (lo hi : ℚ) :
    composeAffine (a :: as) lo hi = add [a] (mulLinear lo (hi - lo) (composeAffine as lo hi)) := rfl

theorem denote_composeAffine (cs : Dense) (lo hi : ℚ) :
    denote (composeAffine cs lo hi) = BernsteinGuard.affine (denote cs) lo hi := by
  induction cs with
  | nil => simp [denote, BernsteinGuard.affine]
  | cons a as ih =>
      rw [composeAffine_cons, denote_add, denote_mulLinear, ih]
      simp only [denote, mul_zero, add_zero]
      simp only [BernsteinGuard.affine, Polynomial.add_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]

/-- Remove trailing high-degree zero coefficients, including an all-zero list.
This normalization is essential: source boxes use TRUE degree, not elevation. -/
def normalize (cs : Dense) : Dense :=
  cs.foldr (fun a bs => if a = 0 ∧ bs = [] then [] else a :: bs) []

@[simp] theorem normalize_nil : normalize [] = [] := rfl
theorem normalize_cons (a : ℚ) (as : Dense) :
    normalize (a :: as) = if a = 0 ∧ normalize as = [] then [] else a :: normalize as := rfl

inductive Canonical : Dense → Prop
  | nil : Canonical []
  | singleton (a : ℚ) (ha : a ≠ 0) : Canonical [a]
  | cons (a b : ℚ) (bs : Dense) (h : Canonical (b :: bs)) : Canonical (a :: b :: bs)

theorem normalize_canonical (cs : Dense) : Canonical (normalize cs) := by
  induction cs with
  | nil => exact Canonical.nil
  | cons a as ih =>
      cases hbs : normalize as with
      | nil =>
          by_cases ha : a = 0
          · simpa [normalize_cons, hbs, ha] using Canonical.nil
          · simpa [normalize_cons, hbs, ha] using Canonical.singleton a ha
      | cons b bs =>
          simp only [normalize_cons, hbs, List.cons_ne_nil, and_false, if_false]
          exact Canonical.cons a b bs (hbs ▸ ih)

theorem normalize_denote (cs : Dense) : denote (normalize cs) = denote cs := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
      rw [normalize_cons]
      split_ifs with h
      · rcases h with ⟨rfl, hz⟩
        have ht : denote as = 0 := by rw [← ih, hz]; rfl
        simp [denote, ht]
      · simp only [denote, ih]

theorem canonical_nonzero_degree {cs : Dense} (h : Canonical cs) :
    cs ≠ [] → denote cs ≠ 0 ∧ (denote cs).natDegree = cs.length - 1 := by
  induction h with
  | nil => simp
  | singleton a ha =>
      intro _
      constructor
      · simpa [denote] using ha
      · simp [denote]
  | cons a b bs hc ih =>
      intro _
      have ht := ih (by simp)
      have hd : (denote (a :: b :: bs)).natDegree = (denote (b :: bs)).natDegree + 1 := by
        change (Polynomial.C a + Polynomial.X * denote (b :: bs)).natDegree = _
        rw [Polynomial.natDegree_C_add, Polynomial.natDegree_X_mul ht.1]
      constructor
      · intro hz
        rw [hz, Polynomial.natDegree_zero] at hd
        omega
      · rw [hd, ht.2]
        simp only [List.length_cons]
        omega

theorem normalize_eq_nil_iff (cs : Dense) : normalize cs = [] ↔ denote cs = 0 := by
  constructor
  · intro h
    rw [← normalize_denote, h]
    rfl
  · intro hz
    by_contra hn
    have h := (canonical_nonzero_degree (normalize_canonical cs) hn).1
    exact h (by rw [normalize_denote, hz])

theorem normalize_true_degree (cs : Dense) (h : normalize cs ≠ []) :
    (denote cs).natDegree = (normalize cs).length - 1 := by
  have hd := (canonical_nonzero_degree (normalize_canonical cs) h).2
  rwa [normalize_denote] at hd

theorem denote_append (xs ys : Dense) :
    denote (xs ++ ys) = denote xs + X ^ xs.length * denote ys := by
  induction xs with
  | nil => simp [denote]
  | cons a as ih =>
      simp only [List.cons_append, denote, List.length_cons, ih, pow_succ]
      ring

noncomputable def inputPolynomial (descending : List ℚ) : ℚ[X] := denote descending.reverse

theorem inputPolynomial_cons (a : ℚ) (as : List ℚ) :
    inputPolynomial (a :: as) = C a * X ^ as.length + inputPolynomial as := by
  simp only [inputPolynomial, List.reverse_cons, denote_append, List.length_reverse, denote,
    mul_zero, add_zero]
  ring

def transformed (descending : List ℚ) (lo hi : ℚ) : Dense :=
  normalize (composeAffine descending.reverse lo hi)

theorem transformed_canonical (cs : List ℚ) (lo hi : ℚ) : Canonical (transformed cs lo hi) :=
  normalize_canonical _

/-- Derived polynomial identity, not a supplied field of a data record. -/
theorem transformed_denote (cs : List ℚ) (lo hi : ℚ) :
    denote (transformed cs lo hi) = BernsteinGuard.affine (inputPolynomial cs) lo hi := by
  rw [transformed, normalize_denote, denote_composeAffine]
  rfl

end SixBirdsQGGR.BernsteinExec

end P4126_Source1

section P4126_Source2

/-! Executable definitions below never call Mathlib Polynomial operations.
Theorems return their exact rational outputs to P4116 semantic definitions. -/
namespace SixBirdsQGGR.BernsteinExec
open scoped BigOperators Polynomial

def rangeSum (f : ℕ → ℚ) (n : ℕ) : ℚ := ((List.range n).map f).sum

@[simp] theorem rangeSum_zero (f : ℕ → ℚ) : rangeSum f 0 = 0 := rfl
theorem rangeSum_succ (f : ℕ → ℚ) (n : ℕ) : rangeSum f (n + 1) = rangeSum f n + f n := by
  simp only [rangeSum, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, add_zero]

theorem rangeSum_return (f : ℕ → ℚ) (n : ℕ) :
    rangeSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [rangeSum_succ, ih, Finset.sum_range_succ]

def coefficient (cs : Dense) (n k : ℕ) : ℚ :=
  rangeSum (fun i => coeff cs i * ((k.choose i : ℚ) / (n.choose i : ℚ))) (k + 1)

theorem coefficient_return (cs : Dense) (n k : ℕ) :
    coefficient cs n k = BernsteinGuard.coefficient n (denote cs) k := by
  unfold coefficient
  rw [rangeSum_return]
  change (∑ i ∈ Finset.range (k + 1), coeff cs i * ((k.choose i : ℚ) / (n.choose i : ℚ))) =
    ∑ i ∈ Finset.range (k + 1), (denote cs).coeff i * ((k.choose i : ℚ) / (n.choose i : ℚ))
  simp only [denote_coeff]

def coefficientValues (cs : Dense) (n : ℕ) : List ℚ :=
  (List.range (n + 1)).map (coefficient cs n)

theorem coefficientValues_nonempty (cs : Dense) (n : ℕ) : coefficientValues cs n ≠ [] := by
  have hm : coefficient cs n 0 ∈ coefficientValues cs n :=
    List.mem_map.mpr ⟨0, by simp, rfl⟩
  intro hz
  simpa [hz] using hm

theorem coefficientValues_mem (cs : Dense) (n : ℕ) (q : ℚ) :
    q ∈ coefficientValues cs n ↔ q ∈ BernsteinGuard.coefficientSet n (denote cs) := by
  have hset : BernsteinGuard.coefficientSet n (denote cs) =
      (Finset.range (n + 1)).image (BernsteinGuard.coefficient n (denote cs)) := rfl
  simp only [coefficientValues, List.mem_map, List.mem_range,
    hset, Finset.mem_image, Finset.mem_range, coefficient_return]

theorem coefficientValues_all (cs : Dense) (n : ℕ) (P : ℚ → Prop) [DecidablePred P] :
    (coefficientValues cs n).all (fun q => decide (P q)) = true ↔
      ∀ k : Fin (n + 1), P (BernsteinGuard.coefficient n (denote cs) k) := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h k
    apply h
    apply (coefficientValues_mem cs n _).mpr
    exact Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩
  · intro h q hq
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp ((coefficientValues_mem cs n q).mp hq)
    rw [← he]
    exact h ⟨k, Finset.mem_range.mp hk⟩

/-- Exact rational list min/max; singleton and zero coefficient values retain
their proper extrema. The empty fallback is used only for a zero polynomial. -/
def extrema (cs : List ℚ) : ℚ × ℚ :=
  match cs with
  | [] => (0, 0)
  | a :: as => (as.foldr min a, as.foldr max a)

theorem foldr_min_swap (cs : List ℚ) (a b : ℚ) :
    min a (cs.foldr min b) = min b (cs.foldr min a) := by
  induction cs with
  | nil => exact min_comm a b
  | cons c cs ih =>
      simp only [List.foldr_cons]
      calc
        min a (min c (cs.foldr min b)) = min c (min a (cs.foldr min b)) := min_left_comm _ _ _
        _ = min c (min b (cs.foldr min a)) := congrArg (min c) ih
        _ = min b (min c (cs.foldr min a)) := min_left_comm _ _ _

theorem foldr_max_swap (cs : List ℚ) (a b : ℚ) :
    max a (cs.foldr max b) = max b (cs.foldr max a) := by
  induction cs with
  | nil => exact max_comm a b
  | cons c cs ih =>
      simp only [List.foldr_cons]
      calc
        max a (max c (cs.foldr max b)) = max c (max a (cs.foldr max b)) := max_left_comm _ _ _
        _ = max c (max b (cs.foldr max a)) := congrArg (max c) ih
        _ = max b (max c (cs.foldr max a)) := max_left_comm _ _ _

@[simp] theorem extrema_nil : extrema [] = (0, 0) := rfl
@[simp] theorem extrema_singleton (a : ℚ) : extrema [a] = (a, a) := rfl

theorem extrema_cons_cons (a b : ℚ) (bs : List ℚ) :
    extrema (a :: b :: bs) =
      (min a (extrema (b :: bs)).1, max a (extrema (b :: bs)).2) := by
  apply Prod.ext
  · change min b (bs.foldr min a) = min a (bs.foldr min b)
    exact foldr_min_swap bs b a
  · change max b (bs.foldr max a) = max a (bs.foldr max b)
    exact foldr_max_swap bs b a

theorem extrema_spec (cs : List ℚ) : cs ≠ [] →
    (extrema cs).1 ∈ cs ∧ (extrema cs).2 ∈ cs ∧
      ∀ q ∈ cs, (extrema cs).1 ≤ q ∧ q ≤ (extrema cs).2 := by
  induction cs with
  | nil => simp
  | cons a as ih =>
      intro _
      cases as with
      | nil => simp
      | cons b bs =>
          have ht := ih (by simp)
          simp only [extrema_cons_cons]
          refine ⟨?_, ?_, ?_⟩
          · by_cases h : a ≤ (extrema (b :: bs)).1
            · rw [min_eq_left h]
              exact List.mem_cons_self
            · rw [min_eq_right (le_of_not_ge h)]
              exact List.mem_cons_of_mem a ht.1
          · by_cases h : a ≤ (extrema (b :: bs)).2
            · rw [max_eq_right h]
              exact List.mem_cons_of_mem a ht.2.1
            · rw [max_eq_left (le_of_not_ge h)]
              exact List.mem_cons_self
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨min_le_left _ _, le_max_left _ _⟩
            · exact ⟨(min_le_right _ _).trans (ht.2.2 q hq).1,
                (ht.2.2 q hq).2.trans (le_max_right _ _)⟩

/-- Exact equality to the formal min/max, not merely an enclosing box. -/
theorem extrema_return (cs : Dense) (n : ℕ) :
    extrema (coefficientValues cs n) =
      (BernsteinGuard.lower n (denote cs), BernsteinGuard.upper n (denote cs)) := by
  have hs := extrema_spec (coefficientValues cs n) (coefficientValues_nonempty cs n)
  have hmin : BernsteinGuard.lower n (denote cs) ∈
      BernsteinGuard.coefficientSet n (denote cs) := Finset.min'_mem _ _
  have hmax : BernsteinGuard.upper n (denote cs) ∈
      BernsteinGuard.coefficientSet n (denote cs) := Finset.max'_mem _ _
  apply Prod.ext
  · apply le_antisymm
    · exact (hs.2.2 _ ((coefficientValues_mem cs n _).mpr hmin)).1
    · exact Finset.min'_le _ _ ((coefficientValues_mem cs n _).mp hs.1)
  · apply le_antisymm
    · exact Finset.le_max' _ _ ((coefficientValues_mem cs n _).mp hs.2.1)
    · exact (hs.2.2 _ ((coefficientValues_mem cs n _).mpr hmax)).2

def signNormalized (cs : Dense) : ℤ :=
  if cs = [] then 0 else
  let values := coefficientValues cs (cs.length - 1)
  if values.all (fun q => decide (0 < q)) = true then 1 else
  if values.all (fun q => decide (q < 0)) = true then -1 else 0

theorem signNormalized_return (cs : Dense) (hc : Canonical cs) :
    signNormalized cs = BernsteinGuard.coefficientSign (denote cs) := by
  by_cases hz : cs = []
  · subst cs
    simp [signNormalized, denote, BernsteinGuard.coefficientSign]
  · have hs := canonical_nonzero_degree hc hz
    unfold signNormalized BernsteinGuard.coefficientSign
    rw [if_neg hz, if_neg hs.1]
    simp only [hs.2, coefficientValues_all]
    have hfin (P : ℕ → Prop) :
        (∀ k : Fin (cs.length - 1 + 1), P k) ↔
          (∀ k : Fin ((denote cs).natDegree + 1), P k) := by
      constructor
      · intro h k
        exact h ⟨k.val, by omega⟩
      · intro h k
        exact h ⟨k.val, by omega⟩
    have hpos := hfin (fun k => 0 < BernsteinGuard.coefficient (cs.length - 1) (denote cs) k)
    have hneg := hfin (fun k => BernsteinGuard.coefficient (cs.length - 1) (denote cs) k < 0)
    simp only [hpos,hneg]

def boxNormalized (cs : Dense) : ℚ × ℚ :=
  if cs = [] then (0, 0) else extrema (coefficientValues cs (cs.length - 1))

theorem boxNormalized_return (cs : Dense) (hc : Canonical cs) :
    boxNormalized cs = if denote cs = 0 then (0, 0) else
      (BernsteinGuard.lower (denote cs).natDegree (denote cs),
        BernsteinGuard.upper (denote cs).natDegree (denote cs)) := by
  by_cases hz : cs = []
  · subst cs
    simp [boxNormalized, denote]
  · have hs := canonical_nonzero_degree hc hz
    rw [boxNormalized, if_neg hz, if_neg hs.1, extrema_return, hs.2]

def bernsteinSign (descending : List ℚ) (lo hi : ℚ) : ℤ :=
  signNormalized (transformed descending lo hi)

def polynomialBox (descending : List ℚ) (lo hi : ℚ) : ℚ × ℚ :=
  boxNormalized (transformed descending lo hi)

theorem bernsteinSign_return (cs : List ℚ) (lo hi : ℚ) :
    bernsteinSign cs lo hi = BernsteinGuard.bernsteinSign (inputPolynomial cs) lo hi := by
  rw [bernsteinSign, signNormalized_return _ (transformed_canonical cs lo hi), transformed_denote]
  rfl

theorem polynomialBox_return (cs : List ℚ) (lo hi : ℚ) :
    polynomialBox cs lo hi = BernsteinGuard.polynomialBox (inputPolynomial cs) lo hi := by
  rw [polynomialBox, boxNormalized_return _ (transformed_canonical cs lo hi), transformed_denote]
  rfl

def positiveGuard? (numerator denominator : List ℚ) (lo hi : ℚ) : Bool :=
  let ns := bernsteinSign numerator lo hi
  let ds := bernsteinSign denominator lo hi
  decide (ns ≠ 0 ∧ ns = ds)

def positiveCurveBox (numerator denominator : List ℚ) (lo hi : ℚ) : Option (ℚ × ℚ) :=
  let nb := polynomialBox numerator lo hi
  let db := polynomialBox denominator lo hi
  if 0 < nb.1 ∧ 0 < db.1 then some (nb.1 / db.2, nb.2 / db.1) else none

theorem positiveGuard_return (numerator denominator : List ℚ) (lo hi : ℚ) :
    positiveGuard? numerator denominator lo hi = true ↔
      BernsteinGuard.positiveGuard (inputPolynomial numerator) (inputPolynomial denominator) lo hi := by
  change positiveGuard? numerator denominator lo hi = true ↔
    BernsteinGuard.bernsteinSign (inputPolynomial numerator) lo hi ≠ 0 ∧
      BernsteinGuard.bernsteinSign (inputPolynomial numerator) lo hi =
        BernsteinGuard.bernsteinSign (inputPolynomial denominator) lo hi
  simp only [positiveGuard?, decide_eq_true_eq, bernsteinSign_return]

theorem positiveCurveBox_return (numerator denominator : List ℚ) (lo hi : ℚ) :
    positiveCurveBox numerator denominator lo hi =
      BernsteinGuard.positiveCurveBox (inputPolynomial numerator) (inputPolynomial denominator) lo hi := by
  simp only [positiveCurveBox, polynomialBox_return]
  rfl

end SixBirdsQGGR.BernsteinExec

end P4126_Source2

section P4126_Source3

/-! Executable source guards on the existing actual CurveJson AST/value carrier.
Execution is rational list arithmetic; formal polynomial mathematics appears
only in the return theorems. No CPython/SymPy or byte-parser theorem is claimed. -/
namespace SixBirdsQGGR.Certificate.CurveJson.ExecutableBernstein
open Lean

theorem inputPolynomial_eval (cs : List ℚ) (t : ℝ) :
    BernsteinGuard.realEval (BernsteinExec.inputPolynomial cs) t = evaluatePolynomial cs t := by
  induction cs with
  | nil => simp [BernsteinExec.inputPolynomial, BernsteinExec.denote,
      BernsteinGuard.realEval, evaluatePolynomial]
  | cons a as ih =>
      simpa [BernsteinExec.inputPolynomial_cons, BernsteinGuard.realEval, evaluatePolynomial] using
        congrArg (fun y : ℝ => (a : ℝ) * t ^ as.length + y) ih

def denominatorGuard (q : RationalFunction) (lo hi : ℚ) : Bool :=
  decide (BernsteinExec.bernsteinSign q.denominator lo hi ≠ 0)

def positiveGuard? (q : RationalFunction) (lo hi : ℚ) : Bool :=
  BernsteinExec.positiveGuard? q.numerator q.denominator lo hi

def quotientBox? (q : RationalFunction) (lo hi : ℚ) : Option (ℚ × ℚ) :=
  BernsteinExec.positiveCurveBox q.numerator q.denominator lo hi

theorem denominatorGuard_sound (q : RationalFunction) (lo hi : ℚ) (hlt : lo < hi)
    (h : denominatorGuard q lo hi = true) :
    q.PoleFree (Set.Icc (lo : ℝ) (hi : ℝ)) := by
  have hs : BernsteinExec.bernsteinSign q.denominator lo hi ≠ 0 := of_decide_eq_true h
  rw [BernsteinExec.bernsteinSign_return] at hs
  intro t ht
  rw [← inputPolynomial_eval]
  exact BernsteinGuard.bernsteinSign_nonzero _ lo hi hlt hs t ht

theorem positiveGuard_sound (q : RationalFunction) (lo hi : ℚ) (hlt : lo < hi)
    (h : positiveGuard? q lo hi = true) (t : ℝ)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    evaluatePolynomial q.denominator t ≠ 0 ∧ 0 < q.value t := by
  have hs := (BernsteinExec.positiveGuard_return q.numerator q.denominator lo hi).mp h
  simpa only [inputPolynomial_eval, RationalFunction.value] using
    BernsteinGuard.positiveGuard_sound _ _ lo hi hlt hs t ht

theorem quotientBox_sound (q : RationalFunction) (lo hi : ℚ) (hlt : lo < hi)
    {box : ℚ × ℚ} (h : quotientBox? q lo hi = some box) (t : ℝ)
    (ht : (lo : ℝ) ≤ t ∧ t ≤ (hi : ℝ)) :
    0 < evaluatePolynomial q.denominator t ∧ 0 < q.value t ∧
      (box.1 : ℝ) ≤ q.value t ∧ q.value t ≤ (box.2 : ℝ) := by
  have hs : BernsteinGuard.positiveCurveBox (BernsteinExec.inputPolynomial q.numerator)
      (BernsteinExec.inputPolynomial q.denominator) lo hi = some box := by
    simpa only [quotientBox?, BernsteinExec.positiveCurveBox_return] using h
  simpa only [inputPolynomial_eval, RationalFunction.value] using
    BernsteinGuard.positiveCurveBox_sound _ _ lo hi hlt hs t ht

theorem decoded_quotientBox_return (lo hi : ℚ) (hlt : lo < hi)
    {raw : Json} {q : RationalFunction} {box : ℚ × ℚ}
    (hdecode : rationalFunction? raw = some q)
    (hbox : quotientBox? q lo hi = some box) :
    RationalFunctionDenotes raw q ∧ ∀ t ∈ Set.Icc (lo : ℝ) (hi : ℝ),
      0 < evaluatePolynomial q.denominator t ∧ 0 < q.value t ∧
        (box.1 : ℝ) ≤ q.value t ∧ q.value t ≤ (box.2 : ℝ) :=
  ⟨rationalFunction_sound hdecode, fun t ht => quotientBox_sound q lo hi hlt hbox t ht⟩

theorem zero_denominator_rejected (q : RationalFunction) (lo hi : ℚ)
    (h : BernsteinExec.inputPolynomial q.denominator = 0) : denominatorGuard q lo hi = false := by
  simp [denominatorGuard, BernsteinExec.bernsteinSign_return, h]

theorem zero_numerator_rejected_for_support (q : RationalFunction) (lo hi : ℚ)
    (h : BernsteinExec.inputPolynomial q.numerator = 0) : positiveGuard? q lo hi = false := by
  have hn : ¬ positiveGuard? q lo hi = true := by
    intro hg
    have hs := (BernsteinExec.positiveGuard_return q.numerator q.denominator lo hi).mp hg
    have hnonzero : BernsteinGuard.bernsteinSign
        (BernsteinExec.inputPolynomial q.numerator) lo hi ≠ 0 := hs.1
    apply hnonzero
    rw [h]
    exact BernsteinGuard.bernsteinSign_zero lo hi
  cases hg : positiveGuard? q lo hi with
  | false => rfl
  | true => exact False.elim (hn hg)

def guardedRationalFunction? (lo hi : ℚ) (raw : Json) : Option RationalFunction := do
  let q ← rationalFunction? raw
  if denominatorGuard q lo hi then some q else none

theorem guardedRationalFunction_iff (lo hi : ℚ) (raw : Json) (q : RationalFunction) :
    guardedRationalFunction? lo hi raw = some q ↔
      RationalFunctionDenotes raw q ∧ denominatorGuard q lo hi = true := by
  constructor
  · intro h
    unfold guardedRationalFunction? at h
    cases hd : rationalFunction? raw with
    | none => simp [hd] at h
    | some decoded =>
      cases hg : denominatorGuard decoded lo hi with
      | false => simp [hd, hg] at h
      | true =>
          simp [hd, hg] at h
          subst q
          exact ⟨rationalFunction_sound hd, hg⟩
  · rintro ⟨hd, hg⟩
    simp [guardedRationalFunction?, rationalFunction_complete hd, hg]

theorem guardedRationalFunction_sound (lo hi : ℚ) (hlt : lo < hi)
    {raw : Json} {q : RationalFunction}
    (h : guardedRationalFunction? lo hi raw = some q) :
    RationalFunctionDenotes raw q ∧ q.PoleFree (Set.Icc (lo : ℝ) (hi : ℝ)) := by
  obtain ⟨hd, hg⟩ := (guardedRationalFunction_iff lo hi raw q).mp h
  exact ⟨hd, denominatorGuard_sound q lo hi hlt hg⟩

def entryDenominatorGuard (e : Entry) (lo hi : ℚ) : Bool :=
  denominatorGuard e.realPart lo hi && denominatorGuard e.imaginaryPart lo hi

def matrixDenominatorGuard (data : Data) (lo hi : ℚ) : Bool :=
  data.entries.all (fun e => entryDenominatorGuard e lo hi)

def guardedMatrix? (lo hi : ℚ) (raw : Json) : Option Data := do
  let data ← matrix? raw
  if matrixDenominatorGuard data lo hi then some data else none

theorem guardedMatrix_iff (lo hi : ℚ) (raw : Json) (data : Data) :
    guardedMatrix? lo hi raw = some data ↔
      MatrixDenotes raw data ∧ matrixDenominatorGuard data lo hi = true := by
  constructor
  · intro h
    unfold guardedMatrix? at h
    cases hd : matrix? raw with
    | none => simp [hd] at h
    | some decoded =>
      cases hg : matrixDenominatorGuard decoded lo hi with
      | false => simp [hd, hg] at h
      | true =>
          simp [hd, hg] at h
          subst data
          exact ⟨matrix_sound hd, hg⟩
  · rintro ⟨hd, hg⟩
    simp [guardedMatrix?, matrix_complete hd, hg]

theorem matrixDenominatorGuard_sound (data : Data) (lo hi : ℚ) (hlt : lo < hi)
    (h : matrixDenominatorGuard data lo hi = true) :
    data.PoleFree (Set.Icc (lo : ℝ) (hi : ℝ)) := by
  intro e he
  have hh := (List.all_eq_true.mp h) e he
  have hp : denominatorGuard e.realPart lo hi = true ∧
      denominatorGuard e.imaginaryPart lo hi = true := by
    simpa only [entryDenominatorGuard, Bool.and_eq_true] using hh
  exact ⟨denominatorGuard_sound _ lo hi hlt hp.1,
    denominatorGuard_sound _ lo hi hlt hp.2⟩

theorem guardedMatrix_sound (lo hi : ℚ) (hlt : lo < hi) {raw : Json} {data : Data}
    (h : guardedMatrix? lo hi raw = some data) :
    MatrixDenotes raw data ∧ data.PoleFree (Set.Icc (lo : ℝ) (hi : ℝ)) := by
  obtain ⟨hd, hg⟩ := (guardedMatrix_iff lo hi raw data).mp h
  exact ⟨hd, matrixDenominatorGuard_sound data lo hi hlt hg⟩

theorem actual_denominator_guards (e : Fin 3) :
    matrixDenominatorGuard (ActualQ5.columnData e) (-1/100) (1/100) = true := by
  fin_cases e <;> decide +kernel

theorem actual_positive_guards (e i : Fin 3) :
    positiveGuard? (ActualQ5.realFunction e i) (-1/100) (1/100) = true := by
  fin_cases e <;> fin_cases i <;> decide +kernel

theorem actual_guarded_columns (e : Fin 3) :
    guardedMatrix? (-1/100) (1/100) (ActualQ5.rawColumn e) = some (ActualQ5.columnData e) := by
  exact (guardedMatrix_iff _ _ _ _).mpr
    ⟨ActualQ5.column_denotes e, actual_denominator_guards e⟩

theorem actual_source_denominator_return (e : Fin 3) :
    (ActualQ5.columnData e).PoleFree (Set.Icc (-(1/100 : ℝ)) (1/100)) := by
  simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, neg_div] using
    (guardedMatrix_sound (-1/100) (1/100) (by norm_num) (actual_guarded_columns e)).2

theorem actual_source_positive_return (e i : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) : 0 < (ActualQ5.realFunction e i).value t := by
  exact (positiveGuard_sound (ActualQ5.realFunction e i) (-1/100) (1/100)
    (by norm_num) (actual_positive_guards e i) t
    (by simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, neg_div] using ht)).2

theorem actual_source_amplitude_positive (e i : Fin 3) (t : ℝ)
    (ht : -(1/100 : ℝ) ≤ t ∧ t ≤ 1/100) : 0 < Q5.Curve.amplitude e t i := by
  simpa only [ActualQ5.realFunction_value_eq_amplitude] using
    actual_source_positive_return e i t ht

end SixBirdsQGGR.Certificate.CurveJson.ExecutableBernstein

end P4126_Source3
