import SixBirdsQGGR.Process.Chronological.Stages

noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Process.Chronological
variable {D R S A B : Type} [Fintype D] [Fintype R] [Fintype S]
 [DecidableEq D] [DecidableEq R] [DecidableEq S] [DecidableEq A] [DecidableEq B]

def readEnvironment (e : Option R) : CMatrix D (EnvSpace D R) :=
 fun t p => if p.2=e then if t=p.1 then 1 else 0 else 0

def readOutput (e : Option R) : CMatrix (D×Qubit) (StageSpace D R) :=
 controlled (readEnvironment e) (readEnvironment e)

theorem read_written (K : R→CMatrix D D) (r:R) : readEnvironment (some r)*write K=K r := by
 ext t s
 simp [readEnvironment,write,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option,ite_and,apply_ite]

theorem read_ready_zero (K : R→CMatrix D D) : readEnvironment (D:=D) (R:=R) none * write K=0 := by
 ext t s
 simp [readEnvironment,write,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option]

/-- Actual path through four chronological stages, including final env readout. -/
def path (K : R→CMatrix D D) (L : CMatrix D D)
 (t : Unit ⊕ StageSpace D R) (e : Option R) : CMatrix (D×Qubit) (D×Qubit) :=
 readOutput e * (secondOperators K t * bob (R:=R) L * first K)

theorem path_primary (K : R→CMatrix D D) (L : CMatrix D D) (r:R) :
 path K L (.inl ()) (some r) = controlled (L*K r) (K r*L) := by
 rw [path,secondOperators,primary_composite,readOutput,controlled_mul,read_written,read_written]

theorem path_none (K : R→CMatrix D D) (L : CMatrix D D) :
 path K L (.inl ()) none=0 := by
 rw [path,secondOperators,primary_composite,readOutput,controlled_mul,read_ready_zero,read_ready_zero,controlled_zero]

theorem path_filler (K : R→CMatrix D D) (L : CMatrix D D) (z : StageSpace D R) (e:Option R) :
 path K L (.inr z) e=0 := by
 rw [path,secondOperators,filler_unreachable,Matrix.mul_zero]

def publicLabel (label:R→A) (fallback:A) : Option R→A
 | none => fallback
 | some r => label r

/-- The readout is evaluated from actual time-local primitive matrices. It has
no process, desired output, or witness statistic as a stored coordinate. -/
def actual (K : R→CMatrix D D) (L : S→CMatrix D D)
 (labelR:R→A) (labelS:S→B) (fallback:A) (a:A) (b:B)
 (X : CMatrix (D×Qubit) (D×Qubit)) : CMatrix (D×Qubit) (D×Qubit) :=
 ∑s, ∑t : Unit ⊕ StageSpace D R, ∑e : Option R,
  if publicLabel labelR fallback e=a ∧ labelS s=b then
   path K (L s) t e * X * (path K (L s) t e).conjTranspose else 0

theorem actual_path_sum (K : R→CMatrix D D) (L : S→CMatrix D D)
 (labelR:R→A) (labelS:S→B) (fallback:A) (a:A) (b:B)
 (X : CMatrix (D×Qubit) (D×Qubit)) :
 actual K L labelR labelS fallback a b X = ∑s, ∑r,
  if labelR r=a ∧ labelS s=b then
   controlled (L s*K r) (K r*L s) * X * (controlled (L s*K r) (K r*L s)).conjTranspose else 0 := by
 simp [actual,Fintype.sum_sum_type,Fintype.sum_option,path_filler,path_none,path_primary,publicLabel]

def selectedOperator {T C:Type} [DecidableEq C] (K:T→CMatrix D D) (label:T→C) (a:C) : T→CMatrix D D :=
 fun r=>if label r=a then K r else 0

/-- Full complex matrix output, with the same Kraus index in both order sectors. -/
theorem actual_kraus_return (K : R→CMatrix D D) (L : S→CMatrix D D)
 (labelR:R→A) (labelS:S→B) (fallback:A) (a:A) (b:B)
 (X : CMatrix (D×Qubit) (D×Qubit)) :
 actual K L labelR labelS fallback a b X =
 krausMap (fun p:S×R=>controlled
  (selectedOperator L labelS b p.1 * selectedOperator K labelR a p.2)
  (selectedOperator K labelR a p.2 * selectedOperator L labelS b p.1)) X := by
 rw [actual_path_sum]
 simp only [krausMap,Fintype.sum_prod_type]
 apply Finset.sum_congr rfl
 intro s _
 apply Finset.sum_congr rfl
 intro r _
 by_cases ha:labelR r=a <;> by_cases hb:labelS s=b <;>
  simp [selectedOperator,ha,hb,controlled_zero]

theorem fallback_independent (K : R→CMatrix D D) (L : S→CMatrix D D)
 (labelR:R→A) (labelS:S→B) (f g:A) (a:A) (b:B)
 (X : CMatrix (D×Qubit) (D×Qubit)) :
 actual K L labelR labelS f a b X=actual K L labelR labelS g a b X := by
 rw [actual_path_sum,actual_path_sum]

end SixBirdsQGGR.Process.Chronological
