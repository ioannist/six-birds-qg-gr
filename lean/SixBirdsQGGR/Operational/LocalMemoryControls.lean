import SixBirdsQGGR.Operational.LocalMemoryChronology
import SixBirdsQGGR.Operational.LocalMemoryReturn

/-! Concrete non-spectator memory alphabet: create a fresh memory qubit,
 erase it, couple memory to the wire, flip memory, or report its measurement.
 Finite declared symbols, not an unrestricted CP-map program alphabet. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.LocalMemory.Controls
open Process RectangularKraus

abbrev memory : Fin 2 → Type
  | 0 => Unit
  | _ => Qubit

instance (s : Fin 2) : Fintype (memory s) :=
  Fin.cases (inferInstanceAs (Fintype Unit)) (fun _ => inferInstanceAs (Fintype Qubit)) s

instance (s : Fin 2) : DecidableEq (memory s) := Classical.decEq _

abbrev input (a : Fin 5) : Fin 2 := if a = 0 then 0 else 1
abbrev output (a : Fin 5) : Fin 2 := if a = 1 then 0 else 1
abbrev reports (a : Fin 5) : ℕ := if a = 4 then 2 else 1
abbrev noise (a : Fin 5) : ℕ := if a = 1 then 2 else 1

def growOperator : Fin 1 → Fin 1 → CMatrix (Qubit × Qubit) (Unit × Qubit) :=
  fun _ _ p q => if p = (0,q.2) then 1 else 0
def eraseOperator : Fin 1 → Fin 2 → CMatrix (Unit × Qubit) (Qubit × Qubit) :=
  fun _ h p q => if q = (h,p.2) then 1 else 0
def coupleOperator : Fin 1 → Fin 1 → CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun _ _ p q => if p = (q.1,q.1 + q.2) then 1 else 0
def flipOperator : Fin 1 → Fin 1 → CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun _ _ p q => if p = (1 - q.1,q.2) then 1 else 0
def measureOperator : Fin 2 → Fin 1 → CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun o _ p q => if p = q ∧ q.1 = o then 1 else 0

def primitive (a : Fin 5) : Fin (reports a) → Fin (noise a) →
    CMatrix (memory (output a) × Qubit) (memory (input a) × Qubit) := by
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => Fin.cases ?_
    (fun c => Fin.cases ?_ (fun d => Fin.cases ?_ (fun e => Fin.elim0 e) d) c) b) a) a
  · change Fin 1 → Fin 1 → CMatrix (Qubit × Qubit) (Unit × Qubit)
    exact growOperator
  · change Fin 1 → Fin 2 → CMatrix (Unit × Qubit) (Qubit × Qubit)
    exact eraseOperator
  · change Fin 1 → Fin 1 → CMatrix (Qubit × Qubit) (Qubit × Qubit)
    exact coupleOperator
  · change Fin 1 → Fin 1 → CMatrix (Qubit × Qubit) (Qubit × Qubit)
    exact flipOperator
  · change Fin 2 → Fin 1 → CMatrix (Qubit × Qubit) (Qubit × Qubit)
    exact measureOperator

@[simp] theorem primitive_grow : primitive (0 : Fin 5) = growOperator := rfl
@[simp] theorem primitive_erase : primitive (1 : Fin 5) = eraseOperator := rfl
@[simp] theorem primitive_couple : primitive (2 : Fin 5) = coupleOperator := rfl
@[simp] theorem primitive_flip : primitive (3 : Fin 5) = flipOperator := rfl
@[simp] theorem primitive_measure : primitive (4 : Fin 5) = measureOperator := rfl

set_option maxHeartbeats 2000000 in
theorem primitive_complete (a : Fin 5) :
    (∑ o, ∑ h, (primitive a o h).conjTranspose * primitive a o h) = 1 := by
  fin_cases a
  · ext ⟨m,x⟩ ⟨n,y⟩
    cases m; cases n; fin_cases x <;> fin_cases y <;>
      simp [primitive_grow,primitive_erase,primitive_couple,primitive_flip,primitive_measure,growOperator,eraseOperator,coupleOperator,flipOperator,measureOperator,reports,noise,input,output,memory,Matrix.sum_apply,
        Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Fintype.sum_prod_type] <;> norm_num
  all_goals
    ext ⟨m,x⟩ ⟨n,y⟩
    change Qubit at m n
    fin_cases m <;> fin_cases n <;> fin_cases x <;> fin_cases y <;>
      simp [primitive_grow,primitive_erase,primitive_couple,primitive_flip,primitive_measure,growOperator,eraseOperator,coupleOperator,flipOperator,measureOperator,reports,noise,input,output,memory,Matrix.sum_apply,
        Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Fintype.sum_prod_type] <;> norm_num

abbrev alphabet : Alphabet where
  states := 2
  memory := memory
  memoryFinite := fun s => inferInstance
  symbols := 5
  input := input
  output := output
  reports := reports
  noise := noise
  operator := primitive
  complete := primitive_complete

def fresh : Program alphabet 0 := .step 0 (fun _ => .stop 1)
def erased : Program alphabet 1 := .step 1 (fun _ => .stop 0)
def coupled : Program alphabet 1 := .step 2 (fun _ => .stop 1)
def flipped : Program alphabet 1 := .step 3 (fun _ => .stop 1)
def measured : Program alphabet 1 := .step 4 (fun _ => .stop 1)

def flipThenCouple : Program alphabet 1 := .step 3 (fun _ => .step 2 (fun _ => .stop 1))
def coupleThenFlip : Program alphabet 1 := .step 2 (fun _ => .step 3 (fun _ => .stop 1))

def zeroPoint : CMatrix (Space alphabet 1) (Space alphabet 1) :=
  Matrix.single (0,0) (0,0) 1

theorem flip_then_couple_one : total flipThenCouple zeroPoint 1 1 = 1 := by
  unfold flipThenCouple
  simp [total,family,LocalMemory.operator,primitive_grow,primitive_erase,primitive_couple,primitive_flip,primitive_measure,zeroPoint,alphabet,growOperator,eraseOperator,coupleOperator,flipOperator,measureOperator,leavesFintype,hiddenFintype,
    input,output,reports,noise,memory,Leaves,Hidden,krausMap,RectangularKraus.discard,
    Fintype.sum_sigma,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.single_apply] <;> norm_num

theorem couple_then_flip_zero : total coupleThenFlip zeroPoint 1 1 = 0 := by
  unfold coupleThenFlip
  simp [total,family,LocalMemory.operator,primitive_grow,primitive_erase,primitive_couple,primitive_flip,primitive_measure,zeroPoint,alphabet,growOperator,eraseOperator,coupleOperator,flipOperator,measureOperator,leavesFintype,hiddenFintype,
    input,output,reports,noise,memory,Leaves,Hidden,krausMap,RectangularKraus.discard,
    Fintype.sum_sigma,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.single_apply] <;> norm_num

theorem chronology_matters : total flipThenCouple zeroPoint ≠ total coupleThenFlip zeroPoint := by
  intro h
  have he := congrArg (fun M : CMatrix Qubit Qubit => M 1 1) h
  change total flipThenCouple zeroPoint 1 1 = total coupleThenFlip zeroPoint 1 1 at he
  rw [flip_then_couple_one,couple_then_flip_zero] at he
  norm_num at he

end SixBirdsQGGR.Operational.LocalMemory.Controls
