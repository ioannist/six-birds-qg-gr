import SixBirdsQGGR.Process.InstrumentEnvironmentCP

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.InstrumentEnvironment
variable {D R A : Type*} [Fintype D] [Fintype R] [Fintype A]
 [DecidableEq D] [DecidableEq R] [DecidableEq A]

def readRow (W : CMatrix R R) (k : R) : CMatrix D (D×Option R) :=
 fun t p => if t=p.1 then match p.2 with | none => 0 | some r => W k r else 0

def readNone : CMatrix D (D×Option R) :=
 fun t p => if t=p.1 ∧ p.2=none then 1 else 0

theorem readRow_sum (W : A → CMatrix R R)
 (hW : ∑ a, (W a)ᴴ * W a = 1) :
 (∑ a, ∑ k, (readRow (D:=D) (W a) k)ᴴ * readRow (D:=D) (W a) k) =
 (fun (p q : D×Option R) => if p=q ∧ p.2≠none then (1:ℂ) else 0) := by
 ext ⟨i,r⟩ ⟨j,s⟩
 simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
 cases r with
 | none => simp [readRow, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
 | some r =>
   cases s with
   | none => simp [readRow, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
   | some s =>
     by_cases hij : i=j
     · subst j
       have hw := congrArg (fun M : CMatrix R R => M r s) hW
       simpa [readRow, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
         Matrix.one_apply, apply_ite, eq_comm] using hw
     · simp [readRow, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
         apply_ite, hij, Ne.symm hij]

theorem readNone_gram : (readNone (D:=D) (R:=R))ᴴ * readNone (D:=D) (R:=R) =
 (fun (p q : D×Option R) => if p=q ∧ p.2=none then (1:ℂ) else 0) := by
 ext ⟨i,r⟩ ⟨j,s⟩
 cases r <;> cases s <;>
   simp [readNone, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_and, apply_ite, eq_comm]

theorem read_complete (W : A → CMatrix R R)
 (hW : ∑ a, (W a)ᴴ * W a = 1) :
 (∑ a, ∑ k, (readRow (D:=D) (W a) k)ᴴ * readRow (D:=D) (W a) k) +
 (readNone (D:=D) (R:=R))ᴴ * readNone (D:=D) (R:=R) = 1 := by
 rw [readRow_sum W hW, readNone_gram]
 ext p q
 by_cases hpq : p=q
 · subst q
   by_cases hn : p.2=none <;> simp [hn, Matrix.one_apply]
 · simp [hpq, Matrix.one_apply]

end SixBirdsQGGR.InstrumentEnvironment
