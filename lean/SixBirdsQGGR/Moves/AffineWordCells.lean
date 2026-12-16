import SixBirdsQGGR.Moves.ActiveCutCells

/-! SOURCE CONSTRUCTION, not a compiler receipt or original T7.CELLS acceptance.

Rational affine substitutions and finite heterogeneous collections of stage
cells/move equations are compiled into one rational Motzkin.Cell. Feasibility
always means arbitrary REAL points. All finite dimensions may be zero.

The generic move alphabet here consists of explicitly supplied rational affine
maps between declared stage capacity carriers. This does not enumerate the six
native move families, templates, sign branches, terminal isomorphisms or size
caps. No such completeness or endpoint property is claimed.
-/
noncomputable section
open scoped BigOperators Classical

namespace SixBirdsQGGR.Moves.AffineWordCells
open SixBirdsQGGR

universe u v

/-- Data, not a record of assumed evaluation laws. Input and output carriers are
respectively Fin n and Fin p; coefficients and biases are unrestricted rationals. -/
structure Affine (n p : ℕ) where
  coeff : Fin p → Fin n → ℚ
  bias : Fin p → ℚ

namespace Affine

theorem ext {n p : ℕ} {A B : Affine n p}
    (hc : A.coeff = B.coeff) (hb : A.bias = B.bias) : A = B := by
  cases A
  cases B
  cases hc
  cases hb
  rfl

def evalReal {n p : ℕ} (A : Affine n p) (x : Fin n → ℝ) : Fin p → ℝ :=
  fun j => Motzkin.rowValue (A.coeff j) x + (A.bias j : ℝ)

def identity (n : ℕ) : Affine n n where
  coeff := fun j l => if l = j then 1 else 0
  bias := fun _ => 0

/-- B after A. The matrix product and translated bias are finite exact sums. -/
def comp {n p q : ℕ} (B : Affine p q) (A : Affine n p) : Affine n q where
  coeff := fun j l => ∑ i, B.coeff j i * A.coeff i l
  bias := fun j => Motzkin.rowValueQ (B.coeff j) A.bias + B.bias j

@[simp] theorem evalReal_identity {n : ℕ} (x : Fin n → ℝ) :
    (identity n).evalReal x = x := by
  funext j
  simp only [evalReal, identity, Motzkin.rowValue, Rat.cast_zero, add_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    simp [hbj]
  · simp

@[simp] theorem evalReal_zero_input {p : ℕ} (A : Affine 0 p)
    (x : Fin 0 → ℝ) (j : Fin p) : A.evalReal x j = (A.bias j : ℝ) := by
  simp [evalReal, Motzkin.rowValue]

/-- Equality of actual affine evaluations determines every rational datum;
the zero-input case uses only the bias test, without a nonexistent basis vector. -/
theorem ext_of_evalReal {n p : ℕ} {A B : Affine n p}
    (h : ∀ x : Fin n → ℝ, A.evalReal x = B.evalReal x) : A = B := by
  have hb : A.bias = B.bias := by
    funext j
    have hj := congrFun (h (fun _ => 0)) j
    have hj' : (A.bias j : ℝ) = (B.bias j : ℝ) := by
      simpa [evalReal, Motzkin.rowValue] using hj
    exact_mod_cast hj'
  apply ext ?_ hb
  funext j l
  have hj := congrFun (h (fun t => if t = l then 1 else 0)) j
  have hj' : (A.coeff j l : ℝ) + (A.bias j : ℝ) =
      (B.coeff j l : ℝ) + (B.bias j : ℝ) := by
    simpa [evalReal, Motzkin.rowValue, mul_ite] using hj
  have hb' : (A.bias j : ℝ) = (B.bias j : ℝ) := by rw [hb]
  have hc : (A.coeff j l : ℝ) = (B.coeff j l : ℝ) := by linarith
  exact_mod_cast hc

end Affine

/-- Pulling a row r through y=A*x+b gives r*A, not an unsigned incidence row. -/
def pullCoeffs {n p : ℕ} (A : Affine n p) (r : Fin p → ℚ) : Fin n → ℚ :=
  fun l => ∑ j, r j * A.coeff j l

def pullBound {n p : ℕ} (A : Affine n p) (r : Fin p → ℚ) (b : ℚ) : ℚ :=
  b - Motzkin.rowValueQ r A.bias

theorem pulled_row_value {n p : ℕ} (A : Affine n p) (r : Fin p → ℚ)
    (x : Fin n → ℝ) :
    Motzkin.rowValue (pullCoeffs A r) x =
      Motzkin.rowValue r (A.evalReal x) - (Motzkin.rowValueQ r A.bias : ℝ) := by
  calc
    Motzkin.rowValue (pullCoeffs A r) x =
        ∑ j, (r j : ℝ) * Motzkin.rowValue (A.coeff j) x :=
      (Motzkin.weighted_rowswap A.coeff r x).symm
    _ = _ := by
      simp only [Motzkin.rowValue, Affine.evalReal, mul_add,
        Finset.sum_add_distrib, Motzkin.rowValueQ, Rat.cast_sum, Rat.cast_mul]
      ring

theorem pulled_weak_iff {n p : ℕ} (A : Affine n p) (r : Fin p → ℚ)
    (b : ℚ) (x : Fin n → ℝ) :
    Motzkin.rowValue (pullCoeffs A r) x ≤ (pullBound A r b : ℝ) ↔
      Motzkin.rowValue r (A.evalReal x) ≤ (b : ℝ) := by
  rw [pulled_row_value]
  simp only [pullBound, Rat.cast_sub]
  constructor <;> intro h <;> linarith

theorem pulled_strict_iff {n p : ℕ} (A : Affine n p) (r : Fin p → ℚ)
    (b : ℚ) (x : Fin n → ℝ) :
    Motzkin.rowValue (pullCoeffs A r) x < (pullBound A r b : ℝ) ↔
      Motzkin.rowValue r (A.evalReal x) < (b : ℝ) := by
  rw [pulled_row_value]
  simp only [pullBound, Rat.cast_sub]
  constructor <;> intro h <;> linarith

theorem pulled_equality_iff {n p : ℕ} (A : Affine n p) (r : Fin p → ℚ)
    (b : ℚ) (x : Fin n → ℝ) :
    Motzkin.rowValue (pullCoeffs A r) x = (pullBound A r b : ℝ) ↔
      Motzkin.rowValue r (A.evalReal x) = (b : ℝ) := by
  rw [pulled_row_value]
  simp only [pullBound, Rat.cast_sub]
  constructor <;> intro h <;> linarith

def pullback {n p m k e : ℕ} (A : Affine n p) (C : Motzkin.Cell p m k e) :
    Motzkin.Cell n m k e where
  weakCoeffs := fun i => pullCoeffs A (C.weakCoeffs i)
  weakBounds := fun i => pullBound A (C.weakCoeffs i) (C.weakBounds i)
  strictCoeffs := fun i => pullCoeffs A (C.strictCoeffs i)
  strictBounds := fun i => pullBound A (C.strictCoeffs i) (C.strictBounds i)
  eqCoeffs := fun i => pullCoeffs A (C.eqCoeffs i)
  eqBounds := fun i => pullBound A (C.eqCoeffs i) (C.eqBounds i)

theorem pullback_weak_coeff {n p m k e : ℕ} (A : Affine n p)
    (C : Motzkin.Cell p m k e) (i : Fin m) (l : Fin n) :
    (pullback A C).weakCoeffs i l = ∑ j, C.weakCoeffs i j * A.coeff j l := rfl

theorem pullback_weak_bound {n p m k e : ℕ} (A : Affine n p)
    (C : Motzkin.Cell p m k e) (i : Fin m) :
    (pullback A C).weakBounds i = C.weakBounds i - ∑ j, C.weakCoeffs i j * A.bias j := rfl

theorem pullback_strict_coeff {n p m k e : ℕ} (A : Affine n p)
    (C : Motzkin.Cell p m k e) (i : Fin k) (l : Fin n) :
    (pullback A C).strictCoeffs i l = ∑ j, C.strictCoeffs i j * A.coeff j l := rfl

theorem pullback_strict_bound {n p m k e : ℕ} (A : Affine n p)
    (C : Motzkin.Cell p m k e) (i : Fin k) :
    (pullback A C).strictBounds i = C.strictBounds i - ∑ j, C.strictCoeffs i j * A.bias j := rfl

theorem pullback_eq_coeff {n p m k e : ℕ} (A : Affine n p)
    (C : Motzkin.Cell p m k e) (i : Fin e) (l : Fin n) :
    (pullback A C).eqCoeffs i l = ∑ j, C.eqCoeffs i j * A.coeff j l := rfl

theorem pullback_eq_bound {n p m k e : ℕ} (A : Affine n p)
    (C : Motzkin.Cell p m k e) (i : Fin e) :
    (pullback A C).eqBounds i = C.eqBounds i - ∑ j, C.eqCoeffs i j * A.bias j := rfl

theorem pullback_realSolution_iff {n p m k e : ℕ} (A : Affine n p)
    (C : Motzkin.Cell p m k e) (x : Fin n → ℝ) :
    Motzkin.RealSolution (pullback A C) x ↔ Motzkin.RealSolution C (A.evalReal x) := by
  unfold Motzkin.RealSolution
  simp only [pullback, pulled_weak_iff, pulled_strict_iff, pulled_equality_iff]

namespace Affine

theorem evalReal_comp {n p q : ℕ} (B : Affine p q) (A : Affine n p)
    (x : Fin n → ℝ) : (B.comp A).evalReal x = B.evalReal (A.evalReal x) := by
  funext j
  change Motzkin.rowValue (pullCoeffs A (B.coeff j)) x +
      ((Motzkin.rowValueQ (B.coeff j) A.bias + B.bias j : ℚ) : ℝ) = _
  rw [pulled_row_value, Rat.cast_add]
  unfold evalReal
  ring

theorem evalReal_comp_assoc {n p q r : ℕ} (D : Affine q r) (B : Affine p q)
    (A : Affine n p) (x : Fin n → ℝ) :
    ((D.comp B).comp A).evalReal x = (D.comp (B.comp A)).evalReal x := by
  simp only [evalReal_comp]

@[simp] theorem identity_comp {n p : ℕ} (A : Affine n p) : (identity p).comp A = A := by
  apply ext_of_evalReal
  intro x
  simp only [evalReal_comp, evalReal_identity]

@[simp] theorem comp_identity {n p : ℕ} (A : Affine n p) : A.comp (identity n) = A := by
  apply ext_of_evalReal
  intro x
  simp only [evalReal_comp, evalReal_identity]

theorem comp_assoc {n p q r : ℕ} (D : Affine q r) (B : Affine p q) (A : Affine n p) :
    (D.comp B).comp A = D.comp (B.comp A) := by
  apply ext_of_evalReal
  exact evalReal_comp_assoc D B A

/-- Homogeneous words use rightmost-first composition. Library foldr supplies
the finite traversal; no new runtime recursion or evaluator axiom is introduced. -/
def wordMap {n : ℕ} (w : List (Affine n n)) : Affine n n :=
  w.foldr comp (identity n)

@[simp] theorem wordMap_nil (n : ℕ) : wordMap ([] : List (Affine n n)) = identity n := rfl

@[simp] theorem wordMap_cons {n : ℕ} (A : Affine n n) (w : List (Affine n n)) :
    wordMap (A :: w) = A.comp (wordMap w) := rfl

theorem evalReal_word_append {n : ℕ} (a b : List (Affine n n)) (x : Fin n → ℝ) :
    (wordMap (a ++ b)).evalReal x = (wordMap a).evalReal ((wordMap b).evalReal x) := by
  induction a with
  | nil => simp
  | cons A a ih =>
    simp only [List.cons_append, wordMap_cons, evalReal_comp]
    rw [ih]

theorem wordMap_append {n : ℕ} (a b : List (Affine n n)) :
    wordMap (a ++ b) = (wordMap a).comp (wordMap b) := by
  apply ext_of_evalReal
  intro x
  rw [evalReal_word_append, evalReal_comp]

theorem relation_identity {n : ℕ} (x y : Fin n → ℝ) :
    y = (identity n).evalReal x ↔ y = x := by simp

theorem relation_comp {n p q : ℕ} (B : Affine p q) (A : Affine n p)
    (x : Fin n → ℝ) (z : Fin q → ℝ) :
    z = (B.comp A).evalReal x ↔
      ∃ y : Fin p → ℝ, y = A.evalReal x ∧ z = B.evalReal y := by
  rw [evalReal_comp]
  constructor
  · intro h
    exact ⟨A.evalReal x, rfl, h⟩
  · rintro ⟨y, rfl, h⟩
    exact h

end Affine

theorem pullback_comp_realSolution_iff {n p q m k e : ℕ} (B : Affine p q)
    (A : Affine n p) (C : Motzkin.Cell q m k e) (x : Fin n → ℝ) :
    Motzkin.RealSolution (pullback A (pullback B C)) x ↔
      Motzkin.RealSolution (pullback (B.comp A) C) x := by
  simp only [pullback_realSolution_iff, Affine.evalReal_comp]

theorem pullback_identity_realSolution_iff {n m k e : ℕ}
    (C : Motzkin.Cell n m k e) (x : Fin n → ℝ) :
    Motzkin.RealSolution (pullback (Affine.identity n) C) x ↔ Motzkin.RealSolution C x := by
  simp only [pullback_realSolution_iff, Affine.evalReal_identity]

/-- A genuine enumeration of any declared finite carrier, used only for row and
coordinate indexing. No correspondence or completeness proof is an input field. -/
def enum (α : Type u) [Fintype α] : Fin (Fintype.card α) ≃ α :=
  (Fintype.equivFin α).symm

def StageRow {S : Type u} (d : S → ℕ) := Σ s : S, Fin (d s)

instance stageRowFintype {S : Type u} [Fintype S] (d : S → ℕ) :
    Fintype (StageRow d) := by unfold StageRow; infer_instance

theorem stageRow_card {S : Type u} [Fintype S] (d : S → ℕ) :
    Fintype.card (StageRow d) = ∑ s, d s := by
  simp [StageRow, Fintype.card_sigma]

section StageStack
variable {S : Type u} [Fintype S] {N : ℕ} {n m k e : S → ℕ}

/-- Heterogeneous local dimensions and row counts, all pulled to ONE Fin N
real vector. Every tagged row occurs once by enum's actual inverse laws. -/
def stack (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (F : ∀ s, Affine N (n s)) :
    Motzkin.Cell N (Fintype.card (StageRow m)) (Fintype.card (StageRow k))
      (Fintype.card (StageRow e)) where
  weakCoeffs := fun j => let q := enum (StageRow m) j
    (pullback (F q.1) (C q.1)).weakCoeffs q.2
  weakBounds := fun j => let q := enum (StageRow m) j
    (pullback (F q.1) (C q.1)).weakBounds q.2
  strictCoeffs := fun j => let q := enum (StageRow k) j
    (pullback (F q.1) (C q.1)).strictCoeffs q.2
  strictBounds := fun j => let q := enum (StageRow k) j
    (pullback (F q.1) (C q.1)).strictBounds q.2
  eqCoeffs := fun j => let q := enum (StageRow e) j
    (pullback (F q.1) (C q.1)).eqCoeffs q.2
  eqBounds := fun j => let q := enum (StageRow e) j
    (pullback (F q.1) (C q.1)).eqBounds q.2

theorem stack_realSolution_iff (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (F : ∀ s, Affine N (n s)) (x : Fin N → ℝ) :
    Motzkin.RealSolution (stack C F) x ↔
      ∀ s, Motzkin.RealSolution (C s) ((F s).evalReal x) := by
  constructor
  · rintro ⟨hw, hs, he⟩ s
    apply (pullback_realSolution_iff (F s) (C s) x).mp
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨j, hj⟩ := (enum (StageRow m)).surjective (⟨s, i⟩ : StageRow m)
      let P : StageRow m → Prop := fun q =>
        Motzkin.rowValue ((pullback (F q.1) (C q.1)).weakCoeffs q.2) x ≤
          (((pullback (F q.1) (C q.1)).weakBounds q.2 : ℚ) : ℝ)
      have hp : P (enum (StageRow m) j) := hw j
      exact (congrArg P hj).mp hp
    · intro i
      obtain ⟨j, hj⟩ := (enum (StageRow k)).surjective (⟨s, i⟩ : StageRow k)
      let P : StageRow k → Prop := fun q =>
        Motzkin.rowValue ((pullback (F q.1) (C q.1)).strictCoeffs q.2) x <
          (((pullback (F q.1) (C q.1)).strictBounds q.2 : ℚ) : ℝ)
      have hp : P (enum (StageRow k) j) := hs j
      exact (congrArg P hj).mp hp
    · intro i
      obtain ⟨j, hj⟩ := (enum (StageRow e)).surjective (⟨s, i⟩ : StageRow e)
      let P : StageRow e → Prop := fun q =>
        Motzkin.rowValue ((pullback (F q.1) (C q.1)).eqCoeffs q.2) x =
          (((pullback (F q.1) (C q.1)).eqBounds q.2 : ℚ) : ℝ)
      have hp : P (enum (StageRow e) j) := he j
      exact (congrArg P hj).mp hp
  · intro h
    have hp := fun s => (pullback_realSolution_iff (F s) (C s) x).mpr (h s)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact (hp (enum (StageRow m) j).1).1 (enum (StageRow m) j).2
    · intro j
      exact (hp (enum (StageRow k) j).1).2.1 (enum (StageRow k) j).2
    · intro j
      exact (hp (enum (StageRow e) j).1).2.2 (enum (StageRow e) j).2

end StageStack

section Equations
variable {Q : Type v} [Fintype Q] {N : ℕ} {d : Q → ℕ}

/-- The actual equations L_q(x)=R_q(x), component by component, with rational
coefficient L-R and bound bias(R)-bias(L). No target equation is stored as a law. -/
def equationCell (L R : ∀ q, Affine N (d q)) :
    Motzkin.Cell N 0 0 (Fintype.card (StageRow d)) where
  weakCoeffs := fun j => Fin.elim0 j
  weakBounds := fun j => Fin.elim0 j
  strictCoeffs := fun j => Fin.elim0 j
  strictBounds := fun j => Fin.elim0 j
  eqCoeffs := fun j l => let q := enum (StageRow d) j
    (L q.1).coeff q.2 l - (R q.1).coeff q.2 l
  eqBounds := fun j => let q := enum (StageRow d) j
    (R q.1).bias q.2 - (L q.1).bias q.2

theorem affine_equation_row {p : ℕ} (L R : Affine N p) (i : Fin p)
    (x : Fin N → ℝ) :
    Motzkin.rowValue (fun l => L.coeff i l - R.coeff i l) x =
        ((R.bias i - L.bias i : ℚ) : ℝ) ↔ L.evalReal x i = R.evalReal x i := by
  simp only [Motzkin.rowValue, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib,
    Affine.evalReal]
  constructor <;> intro h <;> linarith

theorem equationCell_realSolution_iff (L R : ∀ q, Affine N (d q)) (x : Fin N → ℝ) :
    Motzkin.RealSolution (equationCell L R) x ↔
      ∀ q, (L q).evalReal x = (R q).evalReal x := by
  constructor
  · rintro ⟨_, _, he⟩ q
    funext i
    apply (affine_equation_row (L q) (R q) i x).mp
    obtain ⟨j, hj⟩ := (enum (StageRow d)).surjective (⟨q, i⟩ : StageRow d)
    let P : StageRow d → Prop := fun p =>
      Motzkin.rowValue (fun l => (L p.1).coeff p.2 l - (R p.1).coeff p.2 l) x =
        (((R p.1).bias p.2 - (L p.1).bias p.2 : ℚ) : ℝ)
    have hp : P (enum (StageRow d) j) := he j
    exact (congrArg P hj).mp hp
  · intro h
    refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    intro j
    let q := enum (StageRow d) j
    exact (affine_equation_row (L q.1) (R q.1) q.2 x).mpr (congrFun (h q.1) q.2)

end Equations

/-- Add all equality rows while retaining every old weak/strict/equality row. -/
def appendEqualities {N m k e f : ℕ} (C : Motzkin.Cell N m k e)
    (D : Motzkin.Cell N 0 0 f) : Motzkin.Cell N m k (e + f) where
  weakCoeffs := C.weakCoeffs
  weakBounds := C.weakBounds
  strictCoeffs := C.strictCoeffs
  strictBounds := C.strictBounds
  eqCoeffs := fun j => (finSumFinEquiv.symm j).elim C.eqCoeffs D.eqCoeffs
  eqBounds := fun j => (finSumFinEquiv.symm j).elim C.eqBounds D.eqBounds

theorem appendEqualities_realSolution_iff {N m k e f : ℕ} (C : Motzkin.Cell N m k e)
    (D : Motzkin.Cell N 0 0 f) (x : Fin N → ℝ) :
    Motzkin.RealSolution (appendEqualities C D) x ↔
      Motzkin.RealSolution C x ∧ Motzkin.RealSolution D x := by
  constructor
  · rintro ⟨hw, hs, he⟩
    refine ⟨⟨hw, hs, ?_⟩, ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩⟩
    · intro j
      have h := he (finSumFinEquiv (Sum.inl j))
      simpa only [appendEqualities, Equiv.symm_apply_apply, Sum.elim_inl] using h
    · intro j
      have h := he (finSumFinEquiv (Sum.inr j))
      simpa only [appendEqualities, Equiv.symm_apply_apply, Sum.elim_inr] using h
  · rintro ⟨⟨hw, hs, he⟩, ⟨_, _, hd⟩⟩
    refine ⟨hw, hs, ?_⟩
    intro j
    rcases hq : finSumFinEquiv.symm j with i | i
    · simpa only [appendEqualities, hq, Sum.elim_inl] using he i
    · simpa only [appendEqualities, hq, Sum.elim_inr] using hd i

section Gluing
variable {S : Type u} {Q : Type v} [Fintype S] [Fintype Q]
variable {N : ℕ} {n m k e : S → ℕ}

/-- Each q names its actual input/output stage and a capacity transformation.
Multiple moves, repeated stages, empty move sets and cycles are permitted. -/
def glue (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q))) :=
  appendEqualities (stack C F)
    (equationCell (fun q => F (output q)) (fun q => (move q).comp (F (input q))))

/-- Explicit index of a move's output component in the final equality carrier. -/
def moveRowIndex (output : Q → S) (q : Q) (i : Fin (n (output q))) :
    Fin (Fintype.card (StageRow e) + Fintype.card (StageRow (fun q => n (output q)))) :=
  finSumFinEquiv (Sum.inr ((enum (StageRow (fun q => n (output q)))).symm ⟨q, i⟩))

theorem glue_move_coeff (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q)))
    (q : Q) (i : Fin (n (output q))) (l : Fin N) :
    (glue C F input output move).eqCoeffs (moveRowIndex (e := e) output q i) l =
      (F (output q)).coeff i l - ∑ j, (move q).coeff i j * (F (input q)).coeff j l := by
  simp only [glue, appendEqualities, moveRowIndex, Equiv.symm_apply_apply, Sum.elim_inr]
  let row : StageRow (fun q => n (output q)) → ℚ := fun p =>
    (F (output p.1)).coeff p.2 l -
      ∑ j, (move p.1).coeff p.2 j * (F (input p.1)).coeff j l
  change row ((enum (StageRow (fun q => n (output q))))
    ((enum (StageRow (fun q => n (output q)))).symm ⟨q, i⟩)) = row ⟨q, i⟩
  exact congrArg row ((enum (StageRow (fun q => n (output q)))).apply_symm_apply ⟨q, i⟩)

theorem glue_move_bound (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q)))
    (q : Q) (i : Fin (n (output q))) :
    (glue C F input output move).eqBounds (moveRowIndex (e := e) output q i) =
      ((∑ j, (move q).coeff i j * (F (input q)).bias j) + (move q).bias i) -
        (F (output q)).bias i := by
  simp only [glue, appendEqualities, moveRowIndex, Equiv.symm_apply_apply, Sum.elim_inr]
  let row : StageRow (fun q => n (output q)) → ℚ := fun p =>
    ((∑ j, (move p.1).coeff p.2 j * (F (input p.1)).bias j) + (move p.1).bias p.2) -
      (F (output p.1)).bias p.2
  change row ((enum (StageRow (fun q => n (output q))))
    ((enum (StageRow (fun q => n (output q)))).symm ⟨q, i⟩)) = row ⟨q, i⟩
  exact congrArg row ((enum (StageRow (fun q => n (output q)))).apply_symm_apply ⟨q, i⟩)

theorem glue_realSolution_iff (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q))) (x : Fin N → ℝ) :
    Motzkin.RealSolution (glue C F input output move) x ↔
      (∀ s, Motzkin.RealSolution (C s) ((F s).evalReal x)) ∧
      ∀ q, (F (output q)).evalReal x = (move q).evalReal ((F (input q)).evalReal x) := by
  unfold glue
  rw [appendEqualities_realSolution_iff, stack_realSolution_iff,
    equationCell_realSolution_iff]
  simp only [Affine.evalReal_comp]

theorem glue_checked_excludes_real {C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s)}
    {F : ∀ s, Affine N (n s)} {input output : Q → S}
    {move : ∀ q, Affine (n (input q)) (n (output q))}
    (M : Motzkin.Multipliers _ _ _)
    (hcheck : Motzkin.certificateCheck (glue C F input output move) M = true) :
    ¬ ∃ x : Fin N → ℝ,
      (∀ s, Motzkin.RealSolution (C s) ((F s).evalReal x)) ∧
      ∀ q, (F (output q)).evalReal x = (move q).evalReal ((F (input q)).evalReal x) := by
  rintro ⟨x, hx⟩
  exact (Motzkin.checked_excludes_real_solution _ M hcheck)
    ⟨x, (glue_realSolution_iff C F input output move x).mpr hx⟩

end Gluing

section Coordinates
variable {S : Type u} [Fintype S] (n : S → ℕ)

abbrev globalDimension : ℕ := Fintype.card (StageRow n)

def coordinateIndex (s : S) (i : Fin (n s)) : Fin (globalDimension n) :=
  (enum (StageRow n)).symm ⟨s, i⟩

/-- The global vector has a different coordinate for every actual stage/edge
pair. Zero-edge stages contribute no artificial coordinates. -/
def projection (s : S) : Affine (globalDimension n) (n s) where
  coeff := fun i l => if l = coordinateIndex n s i then 1 else 0
  bias := fun _ => 0

def unpackReal (x : Fin (globalDimension n) → ℝ) (s : S) : Fin (n s) → ℝ :=
  fun i => x (coordinateIndex n s i)

def packReal (y : ∀ s, Fin (n s) → ℝ) : Fin (globalDimension n) → ℝ :=
  fun l => let q := enum (StageRow n) l; y q.1 q.2

@[simp] theorem projection_evalReal (s : S) (x : Fin (globalDimension n) → ℝ) :
    (projection n s).evalReal x = unpackReal n x s := by
  funext i
  simp only [projection, Affine.evalReal, Motzkin.rowValue, unpackReal, Rat.cast_zero, add_zero]
  rw [Finset.sum_eq_single (coordinateIndex n s i)]
  · simp
  · intro b _ hbi
    simp [hbi]
  · simp

@[simp] theorem unpack_packReal (y : ∀ s, Fin (n s) → ℝ) :
    unpackReal n (packReal n y) = y := by
  funext s i
  change (fun q : StageRow n => y q.1 q.2)
    (enum (StageRow n) ((enum (StageRow n)).symm ⟨s, i⟩)) = y s i
  rw [Equiv.apply_symm_apply]

@[simp] theorem pack_unpackReal (x : Fin (globalDimension n) → ℝ) :
    packReal n (unpackReal n x) = x := by
  funext l
  simp [unpackReal, packReal, coordinateIndex, enum]

theorem coordinateIndex_injective : Function.Injective
    (fun q : StageRow n => coordinateIndex n q.1 q.2) := by
  intro ⟨s, i⟩ ⟨t, j⟩ h
  exact (enum (StageRow n)).symm.injective h

end Coordinates

section Paths
variable {depth : ℕ} {n m k e : Fin (depth + 1) → ℕ}

/-- Chronological heterogeneous words have depth+1 stages and depth actual
transition equations. Affine.wordMap above uses the stated reverse convention. -/
def pathCell (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (move : ∀ t : Fin depth, Affine (n t.castSucc) (n t.succ)) :=
  glue C (projection n) Fin.castSucc Fin.succ move

theorem pathCell_realSolution_iff
    (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (move : ∀ t : Fin depth, Affine (n t.castSucc) (n t.succ))
    (x : Fin (globalDimension n) → ℝ) :
    Motzkin.RealSolution (pathCell C move) x ↔
      (∀ s, Motzkin.RealSolution (C s) (unpackReal n x s)) ∧
      ∀ t, unpackReal n x t.succ = (move t).evalReal (unpackReal n x t.castSucc) := by
  simpa only [pathCell, projection_evalReal] using
    glue_realSolution_iff C (projection n) Fin.castSucc Fin.succ move x

/-- The empty word imposes precisely its one stage's constraints; no move
equation or endpoint preservation assertion is silently added. -/
theorem pathCell_empty_iff {n m k e : Fin 1 → ℕ}
    (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (move : ∀ t : Fin 0, Affine (n t.castSucc) (n t.succ))
    (x : Fin (globalDimension n) → ℝ) :
    Motzkin.RealSolution (pathCell C move) x ↔
      Motzkin.RealSolution (C 0) (unpackReal n x 0) := by
  rw [pathCell_realSolution_iff]
  constructor
  · exact fun h => h.1 0
  · intro h
    refine ⟨?_, fun t => Fin.elim0 t⟩
    intro s
    have hs : s = 0 := Fin.ext (by omega)
    subst s
    exact h

/-- Existence on the global real vector is equivalent to existence on the full
heterogeneous family, using actual inverse maps rather than recognition data. -/
theorem pathCell_exists_iff
    (C : ∀ s, Motzkin.Cell (n s) (m s) (k s) (e s))
    (move : ∀ t : Fin depth, Affine (n t.castSucc) (n t.succ)) :
    (∃ x : Fin (globalDimension n) → ℝ, Motzkin.RealSolution (pathCell C move) x) ↔
      ∃ y : ∀ s, Fin (n s) → ℝ, (∀ s, Motzkin.RealSolution (C s) (y s)) ∧
        ∀ t, y t.succ = (move t).evalReal (y t.castSucc) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨unpackReal n x, (pathCell_realSolution_iff C move x).mp hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨packReal n y, (pathCell_realSolution_iff C move _).mpr ?_⟩
    simpa only [unpack_packReal] using hy

end Paths

section NativeGraphs
variable {S : Type u} {Q : Type v} [Fintype S] [Fintype Q]
variable {V : S → Type u} [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)]
variable {N : ℕ} {n r : S → ℕ}

/-- Native staged graphs retain their own vertices, edge occurrence carriers,
terminal sets, regions, and full selected cut assignments. -/
def graphCell (G : ∀ s, CutGraph.Graph (V s) (Fin (n s)))
    (T : ∀ s, Finset (V s)) (A : ∀ s, Fin (r s) → Finset (V s))
    (chosen : ∀ s i, CutGraph.Cut (T s) (A s i))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q))) :=
  glue (fun s => ActiveCutCells.cell (G s) (T s) (A s) (chosen s)) F input output move

theorem graphCell_realSolution_iff
    (G : ∀ s, CutGraph.Graph (V s) (Fin (n s)))
    (T : ∀ s, Finset (V s)) (A : ∀ s, Fin (r s) → Finset (V s))
    (chosen : ∀ s i, CutGraph.Cut (T s) (A s i))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q))) (x : Fin N → ℝ) :
    Motzkin.RealSolution (graphCell G T A chosen F input output move) x ↔
      (∀ s, ActiveCutCells.PositiveStrictRealization (G s) (T s) (A s) (chosen s)
        ((F s).evalReal x)) ∧
      ∀ q, (F (output q)).evalReal x = (move q).evalReal ((F (input q)).evalReal x) := by
  unfold graphCell
  rw [glue_realSolution_iff]
  constructor
  · rintro ⟨hs, hm⟩
    exact ⟨fun s => (ActiveCutCells.realSolution_iff_original
      (G s) (T s) (A s) (chosen s) _).mp (hs s), hm⟩
  · rintro ⟨hs, hm⟩
    exact ⟨fun s => (ActiveCutCells.realSolution_iff_original
      (G s) (T s) (A s) (chosen s) _).mpr (hs s), hm⟩

/-- Native original minCut return, separately at EVERY stage and declared region.
No preservation theorem for a move is an assumed field or an inferred claim. -/
theorem graphCell_original_minCut_return
    (G : ∀ s, CutGraph.Graph (V s) (Fin (n s)))
    (T : ∀ s, Finset (V s)) (A : ∀ s, Fin (r s) → Finset (V s))
    (chosen : ∀ s i, CutGraph.Cut (T s) (A s i))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q))) (x : Fin N → ℝ)
    (h : Motzkin.RealSolution (graphCell G T A chosen F input output move) x)
    (s : S) (i : Fin (r s)) :
    CutGraph.minCut (G s) (T s) (A s i) ((F s).evalReal x) =
      FiniteCuts.cost (CutGraph.incidence (G s) (T s) (A s i) (chosen s i))
        ((F s).evalReal x) := by
  have hs := ((glue_realSolution_iff
    (fun s => ActiveCutCells.cell (G s) (T s) (A s) (chosen s))
      F input output move x).mp h).1 s
  exact ActiveCutCells.original_minCut_return (G s) (T s) (A s) (chosen s) _ hs i

/-- Retain all actual competitors, including distinct assignments with identical
incidence vectors. The accepted encoder deliberately excludes those tied cells. -/
theorem graphCell_all_competitors
    (G : ∀ s, CutGraph.Graph (V s) (Fin (n s)))
    (T : ∀ s, Finset (V s)) (A : ∀ s, Fin (r s) → Finset (V s))
    (chosen : ∀ s i, CutGraph.Cut (T s) (A s i))
    (F : ∀ s, Affine N (n s)) (input output : Q → S)
    (move : ∀ q, Affine (n (input q)) (n (output q))) (x : Fin N → ℝ)
    (h : Motzkin.RealSolution (graphCell G T A chosen F input output move) x)
    (s : S) (i : Fin (r s)) (t : CutGraph.Cut (T s) (A s i)) (ht : t ≠ chosen s i) :
    FiniteCuts.cost (CutGraph.incidence (G s) (T s) (A s i) (chosen s i))
        ((F s).evalReal x) <
      FiniteCuts.cost (CutGraph.incidence (G s) (T s) (A s i) t) ((F s).evalReal x) := by
  exact (((graphCell_realSolution_iff G T A chosen F input output move x).mp h).1 s).2 i t ht

end NativeGraphs

/-- Small signed/nonzero-bias control; it uses all three kinds of original row. -/
def signedBiasMap : Affine 1 1 where
  coeff := fun _ _ => -2
  bias := fun _ => 3

def signedBiasRows : Motzkin.Cell 1 1 1 1 where
  weakCoeffs := fun _ _ => 1
  weakBounds := fun _ => 5
  strictCoeffs := fun _ _ => -1
  strictBounds := fun _ => 7
  eqCoeffs := fun _ _ => 2
  eqBounds := fun _ => 11

theorem signedBias_explicit_rows :
    (pullback signedBiasMap signedBiasRows).weakCoeffs 0 0 = -2 ∧
    (pullback signedBiasMap signedBiasRows).weakBounds 0 = 2 ∧
    (pullback signedBiasMap signedBiasRows).strictCoeffs 0 0 = 2 ∧
    (pullback signedBiasMap signedBiasRows).strictBounds 0 = 10 ∧
    (pullback signedBiasMap signedBiasRows).eqCoeffs 0 0 = -4 ∧
    (pullback signedBiasMap signedBiasRows).eqBounds 0 = 5 := by
  norm_num [pullback, pullCoeffs, pullBound, signedBiasMap, signedBiasRows,
    Motzkin.rowValueQ, Fin.sum_univ_succ]

/-- The original constructed example is inconsistent: its weak row says
x≥-1 while its equality row forces x=-5/4. Retain it as a negative control. -/
def signedBiasCertificate : Motzkin.Multipliers 1 1 1 :=
  ⟨fun _ => 2,fun _ => 0,fun _ => -1⟩

theorem signedBias_certificate_checked :
    Motzkin.certificateCheck (pullback signedBiasMap signedBiasRows) signedBiasCertificate = true := by
  apply (Motzkin.certificateCheck_iff _ _).mpr
  refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩
  · intro i
    norm_num [signedBiasCertificate]
  · intro j
    norm_num [signedBiasCertificate]
  · intro l
    fin_cases l
    norm_num [Motzkin.balance, pullback, pullCoeffs, signedBiasMap, signedBiasRows,
      signedBiasCertificate, Fin.sum_univ_succ]
  · norm_num [Motzkin.boundary, pullback, pullBound, Motzkin.rowValueQ,
      signedBiasMap, signedBiasRows, signedBiasCertificate, Fin.sum_univ_succ]
  · norm_num [Motzkin.boundary, pullback, pullBound, Motzkin.rowValueQ,
      signedBiasMap, signedBiasRows, signedBiasCertificate, Fin.sum_univ_succ]

theorem signedBias_no_real_solution :
    ¬ ∃ x : Fin 1 → ℝ, Motzkin.RealSolution (pullback signedBiasMap signedBiasRows) x :=
  Motzkin.checked_excludes_real_solution _ signedBiasCertificate signedBias_certificate_checked

/-- A feasible variant changes only the weak bound from5 to6. -/
def feasibleSignedBiasRows : Motzkin.Cell 1 1 1 1 :=
  {signedBiasRows with weakBounds := fun _ => 6}

theorem feasibleSignedBias_real_solution :
    Motzkin.RealSolution (pullback signedBiasMap feasibleSignedBiasRows)
      (fun _ => (-5 / 4 : ℝ)) := by
  apply (pullback_realSolution_iff signedBiasMap feasibleSignedBiasRows _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    norm_num [Motzkin.rowValue, Affine.evalReal, feasibleSignedBiasRows, signedBiasRows,
      signedBiasMap, Fin.sum_univ_succ]
  · intro i
    fin_cases i
    norm_num [Motzkin.rowValue, Affine.evalReal, feasibleSignedBiasRows, signedBiasRows,
      signedBiasMap, Fin.sum_univ_succ]
  · intro i
    fin_cases i
    norm_num [Motzkin.rowValue, Affine.evalReal, feasibleSignedBiasRows, signedBiasRows,
      signedBiasMap, Fin.sum_univ_succ]

end SixBirdsQGGR.Moves.AffineWordCells
