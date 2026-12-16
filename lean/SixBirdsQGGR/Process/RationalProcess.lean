import SixBirdsQGGR.Process.OrderedPairing
import SixBirdsQGGR.Process.WitnessModel

/-! Exact rational arithmetic with a proved return to the actual complex
ordered projections. This is a finite matrix certificate carrier, not an
analytic surrogate or an independently postulated operational cone. -/
open scoped BigOperators
namespace SixBirdsQGGR.Process.RationalProcess

abbrev QMatrix (I J : Type*) := Matrix I J ℚ

noncomputable def cast {I J : Type*} (A : QMatrix I J) : CMatrix I J := fun i j => (A i j : ℂ)

theorem cast_add {I J : Type*} (A B : QMatrix I J) : cast (A+B) = cast A + cast B := by
  ext i j; simp [cast]

theorem cast_sub {I J : Type*} (A B : QMatrix I J) : cast (A-B) = cast A - cast B := by
  ext i j; simp [cast]

theorem cast_smul {I J : Type*} (a : ℚ) (A : QMatrix I J) : cast (a • A) = (a : ℂ) • cast A := by
  ext i j; simp [cast]

theorem cast_one {I : Type*} [DecidableEq I] : cast (1 : QMatrix I I) = 1 := by
  ext i j; by_cases h : i=j <;> simp [cast, Matrix.one_apply, h]

theorem cast_mul {I J K : Type*} [Fintype J] (A : QMatrix I J) (B : QMatrix J K) :
    cast (A*B) = cast A * cast B := by
  ext i j; simp [cast, Matrix.mul_apply]

theorem cast_transpose {I J : Type*} (A : QMatrix I J) : cast A.transpose = (cast A).conjTranspose := by
  ext i j; simp [cast, Matrix.conjTranspose_apply]

theorem cast_diagonal {I : Type*} [DecidableEq I] (d : I → ℚ) :
    cast (Matrix.diagonal d) = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j; by_cases h : i=j <;> simp [cast, Matrix.diagonal_apply, h]

def discard (A : QMatrix Wire Wire) : QMatrix Lab Lab := fun i j =>
  ∑ t : Qubit, ∑ c : Qubit, A (attach i (t,c)) (attach j (t,c))

def inflate (A : QMatrix Lab Lab) : QMatrix Wire Wire := fun i j =>
  if finalIndex i = finalIndex j then A (labIndex i) (labIndex j) / 4 else 0

def replaceAO (M : QMatrix Lab Lab) : QMatrix Lab Lab := fun i j =>
  if i.2.1 = j.2.1 then
    (∑ x : Qubit, M (i.1,x,i.2.2.1,i.2.2.2) (j.1,x,j.2.2.1,j.2.2.2)) / 2 else 0

def replaceBO (M : QMatrix Lab Lab) : QMatrix Lab Lab := fun i j =>
  if i.2.2.2 = j.2.2.2 then
    (∑ x : Qubit, M (i.1,i.2.1,i.2.2.1,x) (j.1,j.2.1,j.2.2.1,x)) / 2 else 0

def replaceA (M : QMatrix Lab Lab) : QMatrix Lab Lab := fun i j =>
  if (i.1,i.2.1) = (j.1,j.2.1) then
    (∑ x : Qubit, ∑ y : Qubit, M (x,y,i.2.2.1,i.2.2.2) (x,y,j.2.2.1,j.2.2.2)) / 4 else 0

def replaceB (M : QMatrix Lab Lab) : QMatrix Lab Lab := fun i j =>
  if i.2.2 = j.2.2 then
    (∑ x : Qubit, ∑ y : Qubit, M (i.1,i.2.1,x,y) (j.1,j.2.1,x,y)) / 4 else 0

theorem cast_discard (A : QMatrix Wire Wire) : cast (discard A) = discardFinal (cast A) := by
  ext i j; simp [cast, discard, discardFinal, attach]

theorem cast_inflate (A : QMatrix Lab Lab) : cast (inflate A) = inflateFinal (cast A) := by
  ext i j; by_cases h : finalIndex i = finalIndex j <;> simp [cast, inflate, inflateFinal, h]

theorem cast_replaceAO (A : QMatrix Lab Lab) : cast (replaceAO A) = Process.replaceAO (cast A) := by
  ext i j; by_cases h : i.2.1 = j.2.1 <;> simp [cast, replaceAO, Process.replaceAO, h]

theorem cast_replaceBO (A : QMatrix Lab Lab) : cast (replaceBO A) = Process.replaceBO (cast A) := by
  ext i j; by_cases h : i.2.2.2 = j.2.2.2 <;> simp [cast, replaceBO, Process.replaceBO, h]

theorem cast_replaceA (A : QMatrix Lab Lab) : cast (replaceA A) = Process.replaceA (cast A) := by
  ext i j; by_cases h : (i.1,i.2.1) = (j.1,j.2.1) <;> simp [cast, replaceA, Process.replaceA, h]

theorem cast_replaceB (A : QMatrix Lab Lab) : cast (replaceB A) = Process.replaceB (cast A) := by
  ext i j; by_cases h : i.2.2 = j.2.2 <;> simp [cast, replaceB, Process.replaceB, h]

def lift (R : QMatrix Lab Lab → QMatrix Lab Lab) (A : QMatrix Wire Wire) := inflate (R (discard A))
def firstAB (A : QMatrix Wire Wire) := A - lift id A + lift replaceBO A
def secondAB (A : QMatrix Wire Wire) := A - lift replaceB A + lift (replaceAO ∘ replaceB) A
def firstBA (A : QMatrix Wire Wire) := A - lift id A + lift replaceAO A
def secondBA (A : QMatrix Wire Wire) := A - lift replaceA A + lift (replaceBO ∘ replaceA) A
def projectionAB (A : QMatrix Wire Wire) := secondAB (firstAB A)
def projectionBA (A : QMatrix Wire Wire) := secondBA (firstBA A)

theorem cast_firstAB (A : QMatrix Wire Wire) : cast (firstAB A) = orderFirstAB (cast A) := by
  simp only [firstAB, lift, cast_add, cast_sub, cast_inflate, cast_replaceBO,
    cast_discard, id_eq, orderFirstAB, liftLab]

theorem cast_secondAB (A : QMatrix Wire Wire) : cast (secondAB A) = orderSecondAB (cast A) := by
  simp only [secondAB, lift, cast_add, cast_sub, cast_inflate, Function.comp_apply,
    cast_replaceAO, cast_replaceB, cast_discard, orderSecondAB, liftLab]

theorem cast_firstBA (A : QMatrix Wire Wire) : cast (firstBA A) = orderFirstBA (cast A) := by
  simp only [firstBA, lift, cast_add, cast_sub, cast_inflate, cast_replaceAO,
    cast_discard, id_eq, orderFirstBA, liftLab]

theorem cast_secondBA (A : QMatrix Wire Wire) : cast (secondBA A) = orderSecondBA (cast A) := by
  simp only [secondBA, lift, cast_add, cast_sub, cast_inflate, Function.comp_apply,
    cast_replaceBO, cast_replaceA, cast_discard, orderSecondBA, liftLab]

theorem cast_projectionAB (A : QMatrix Wire Wire) : cast (projectionAB A) = orderedProjectionAB (cast A) := by
  rw [projectionAB, cast_secondAB, cast_firstAB]; rfl

theorem cast_projectionBA (A : QMatrix Wire Wire) : cast (projectionBA A) = orderedProjectionBA (cast A) := by
  rw [projectionBA, cast_secondBA, cast_firstBA]; rfl

def amplitude (i : Wire) : ℚ :=
  if i.2.2.2.2.2 = 0 then
    if i.1 = 0 ∧ i.2.1 = i.2.2.1 ∧ i.2.2.2.1 = i.2.2.2.2.1 then 1 else 0
  else if i.2.2.1 = 0 ∧ i.2.2.2.1 = i.1 ∧ i.2.1 = i.2.2.2.2.1 then 1 else 0

def coherent : QMatrix Wire Wire := fun i j => amplitude i * amplitude j / 2
def projector : QMatrix Wire Wire := (1/4 : ℚ) • coherent
def dualAB : QMatrix Wire Wire := (63/64 : ℚ) • 1 - projectionAB projector
def dualBA : QMatrix Wire Wire := (63/64 : ℚ) • 1 - projectionBA projector

theorem cast_amplitude (i : Wire) : (amplitude i : ℂ) = Process.amplitude WitnessModel.target i := by
  rcases i with ⟨a,b,c,d,t,f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases t <;> fin_cases f <;>
    norm_num [amplitude, Process.amplitude, gamma, WitnessModel.target]

theorem cast_coherent : cast coherent = WitnessModel.coherent := by
  ext i j
  rw [WitnessModel.coherent, switch_entry, WitnessModel.control_entry, ← cast_amplitude i,
    ← cast_amplitude j]
  simp [cast, coherent, mul_div_assoc]
  ring

theorem cast_projector : cast projector = WitnessModel.projector := by
  rw [projector, cast_smul, cast_coherent]
  norm_num [WitnessModel.projector]

theorem cast_dualAB : cast dualAB =
    (63/64 : ℂ) • (1 : CMatrix Wire Wire) - orderedProjectionAB WitnessModel.projector := by
  rw [dualAB, cast_sub, cast_smul, cast_one, cast_projectionAB, cast_projector]
  norm_num

theorem cast_dualBA : cast dualBA =
    (63/64 : ℂ) • (1 : CMatrix Wire Wire) - orderedProjectionBA WitnessModel.projector := by
  rw [dualBA, cast_sub, cast_smul, cast_one, cast_projectionBA, cast_projector]
  norm_num

end SixBirdsQGGR.Process.RationalProcess
