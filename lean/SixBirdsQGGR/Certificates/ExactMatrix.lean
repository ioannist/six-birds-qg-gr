import SixBirdsQGGR.Certificates.SparseMatrix

/-! Executable arithmetic and equation checks over the complete four-rational
coefficient carrier.  Soundness returns to ordinary complex matrix products,
isometry and all-state intertwining; no desired equation is an input field. -/
namespace SixBirdsQGGR.Certificate
open scoped BigOperators Matrix

def scalarSum : List ExactScalar → ExactScalar
  | [] => ExactScalar.zero
  | x::xs => ExactScalar.add x (scalarSum xs)

theorem scalarSum_value (xs : List ExactScalar) : (scalarSum xs).value=(xs.map ExactScalar.value).sum := by
  induction xs with
  | nil => simp [scalarSum]
  | cons x xs ih => simp [scalarSum,ExactScalar.value_add,ih]

abbrev ExactMatrix (m n : ℕ) := Fin m → Fin n → ExactScalar

namespace ExactMatrix

def mul {m n k : ℕ} (A : ExactMatrix m n) (B : ExactMatrix n k) : ExactMatrix m k :=
  fun i j => scalarSum (List.ofFn (fun l => ExactScalar.mul (A i l) (B l j)))

def adjoint {m n : ℕ} (A : ExactMatrix m n) : ExactMatrix n m := fun i j => ExactScalar.conj (A j i)

def identity (n : ℕ) : ExactMatrix n n := fun i j => if i=j then ExactScalar.one else ExactScalar.zero

noncomputable def value {m n : ℕ} (A : ExactMatrix m n) : CMatrix (Fin m) (Fin n) := fun i j => (A i j).value

theorem value_mul {m n k : ℕ} (A : ExactMatrix m n) (B : ExactMatrix n k) :
    (mul A B).value=A.value*B.value := by
  ext i j
  simp [value,mul,scalarSum_value,List.map_ofFn,List.sum_ofFn,ExactScalar.value_mul,Matrix.mul_apply]

theorem value_adjoint {m n : ℕ} (A : ExactMatrix m n) : (adjoint A).value=A.value.conjTranspose := by
  ext i j
  exact ExactScalar.value_conj _

theorem value_identity (n : ℕ) : (identity n).value=(1 : CMatrix (Fin n) (Fin n)) := by
  ext i j
  by_cases h : i=j <;> simp [value,identity,Matrix.one_apply,h]

def equal? {m n : ℕ} (A B : ExactMatrix m n) : Bool := decide (∀ i j,A i j=B i j)

theorem equal_sound {m n : ℕ} {A B : ExactMatrix m n} (h : equal? A B=true) : A.value=B.value := by
  have he : ∀ i j,A i j=B i j := of_decide_eq_true h
  ext i j
  exact congrArg ExactScalar.value (he i j)

def isometry? {m n : ℕ} (A : ExactMatrix m n) : Bool := equal? (mul (adjoint A) A) (identity n)

theorem isometry_sound {m n : ℕ} {A : ExactMatrix m n} (h : isometry? A=true) : IsEncoding A.value := by
  have he := equal_sound h
  rw [value_mul,value_adjoint,value_identity] at he
  exact he

def intertwines? {m n : ℕ} (upper : ExactMatrix m m) (V : ExactMatrix m n)
    (lower : ExactMatrix n n) : Bool := equal? (mul upper V) (mul V lower)

theorem intertwines_sound {m n : ℕ} {upper : ExactMatrix m m} {V : ExactMatrix m n}
    {lower : ExactMatrix n n} (h : intertwines? upper V lower=true) :
    upper.value*V.value=V.value*lower.value := by
  simpa only [value_mul] using equal_sound h

theorem intertwines_all_states {m n : ℕ} {upper : ExactMatrix m m} {V : ExactMatrix m n}
    {lower : ExactMatrix n n} (h : intertwines? upper V lower=true) (ψ : Fin n → ℂ) :
    upper.value *ᵥ (V.value *ᵥ ψ)=V.value *ᵥ (lower.value *ᵥ ψ) := by
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,intertwines_sound h]

end ExactMatrix

def SparseData.exact (data : SparseData) : ExactMatrix data.rows data.columns :=
  fun i j => entryLookup data.entries i.val j.val

theorem SparseData.exact_value (data : SparseData) : data.exact.value=data.matrix := rfl

end SixBirdsQGGR.Certificate
