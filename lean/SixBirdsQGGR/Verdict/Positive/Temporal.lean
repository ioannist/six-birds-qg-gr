import SixBirdsQGGR.Verdict.Positive.Preparation
import SixBirdsQGGR.Verdict.OriginalNullWitness

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Axis ControlledSchur

def earlyGate : LocalPrimitive where
  matrix := !![1, 0; 0, Complex.I]
  legal := by
    unfold IsEncoding
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

def lateGate : LocalPrimitive where
  matrix := !![0, -Complex.I; 1, 0]
  legal := by
    unfold IsEncoding
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem order_ba : lateGate.matrix * earlyGate.matrix = axis x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [lateGate,earlyGate,axis,Matrix.mul_apply,Fin.sum_univ_two]

theorem order_ab : earlyGate.matrix * lateGate.matrix = axis y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [lateGate,earlyGate,axis,Matrix.mul_apply,Fin.sum_univ_two]

def localOrder (c : Bit) : Mat Pair := pair (clock c) (clock c)
theorem localOrder_unitary (c : Bit) : IsEncoding (localOrder c) := by
  simp only [IsEncoding, localOrder, pair, Matrix.conjTranspose_kronecker, axis_adj,
    ← Matrix.mul_kronecker_mul, axis_sq, Matrix.one_kronecker_one]

def timing : TemporalSource := { OriginalNullWitness.temporal with
  a1 := earlyGate, a2 := earlyGate, b1 := lateGate, b2 := lateGate
  operation := controlled localOrder
  legal := controlled_isometry _ localOrder_unitary }

theorem timing_law : ZychPrimitiveLaw timing := by
  refine ⟨?_,OriginalNullWitness.actual_zych_law.2⟩
  apply congrArg controlled
  funext c
  simp only [orderBranch,timing,localOrder,clock,pair,order_ba,order_ab]
  split <;> rfl

def rearrange : Full → ((Bit × Pair) × Tape) :=
  fun q => (((layout q.2).1,q.1),(layout q.2).2)

theorem tick_both (c : Bit) :
    pa (clockSpin true c) * pa (clockSpin false c) =
      localOrder c ⊗ₖ (1 : Mat Pair) := by
  simp only [clockSpin, Bool.false_eq_true, if_true, if_false, localOrder, pa, pair,
    ← Matrix.mul_kronecker_mul, show axis e = 1 from rfl, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_kronecker_one]

theorem timing_circuit : ProcessEmbedding.circuit alpha temporal =
    (timing.operation ⊗ₖ (1 : Mat Tape)).submatrix rearrange rearrange := by
  rw [temporal_word,tick,tick,blockOp_mul]
  apply part_ext; rintro ⟨a,s⟩ ⟨b,t⟩
  rw [part_blockOp,Equiv.trans_apply,Equiv.refl_apply,Equiv.refl_apply,tick_both]
  ext i j
  simp only [part, Matrix.submatrix_apply, rearrange, joinIdx, Matrix.kroneckerMap_apply,
    layout_idx, timing, controlled, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases hab : a = b
  · subst b
    split_ifs <;> simp_all [Matrix.one_apply]
  · simp [hab, Ne.symm hab]

