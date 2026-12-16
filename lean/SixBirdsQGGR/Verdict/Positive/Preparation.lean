import SixBirdsQGGR.Verdict.Positive.Returns
import SixBirdsQGGR.Verdict.Positive.Output

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Axis

def plus : Density Bit := Classification.plusDensity
def minus : Density Bit :=
  plus.encode (axis z) (by change (axis z)ᴴ * axis z = 1; rw [axis_adj,axis_sq])

def matter : Density Pair := Density.mix (1/2) (by norm_num) (by norm_num)
  (plus.tensor plus) (minus.tensor minus)

theorem matter_sep : Classification.SeparableMatrix matter.matrix := by
  refine ⟨2, fun _ => 1/2, ![plus,minus], ![plus,minus],fun _ => by norm_num,
    by norm_num [Fin.sum_univ_two], ?_⟩
  norm_num [matter,Density.mix,Density.tensor,Fin.sum_univ_two]

theorem matter_eq : matter.matrix = mix := by
  have hm : minus.matrix = !![1/2, -1/2; -1/2, 1/2] := by
    change axis z * plus.matrix * (axis z)ᴴ = _
    rw [axis_adj]
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [axis,plus,Classification.plusDensity]
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [matter, hm, plus, Classification.plusDensity, Density.mix,
      Density.tensor, mix, pair, axis,
      Matrix.one_apply, Complex.real_smul]

def pointState {ι : Type} [Fintype ι] [DecidableEq ι] (k : ι) : Density ι where
  matrix := atom k k
  positive := by
    have h : atom k k = Matrix.vecMulVec (fun i => if i = k then 1 else 0)
        (star (fun i => if i = k then 1 else 0)) := by
      ext i j; simp [atom,ite_and,Matrix.vecMulVec_apply]; split_ifs <;> simp_all
    rw [h]; exact Matrix.posSemidef_vecMulVec_self_star _
  trace_one := by simp [atom,Matrix.trace]

def pointTape : Tape := packTape (5,zeroBits)
def mediator : Density Addr := (plus.tensor (pointState pointTape)).reindex layout.symm

def reduce (X : Mat Addr) : Mat Bit := partialTraceRight (X.submatrix layout.symm layout.symm)

theorem reduce_input : reduce mediator.matrix = plus.matrix := by
  ext a b
  change (∑ k : Tape, mediator.matrix (layout.symm (a,k)) (layout.symm (b,k))) = _
  simp [mediator,Density.reindex,Density.tensor,pointState,atom]

theorem reduce_diag {X Y : Mat Addr} (h : ∀ i, X i i = Y i i) (a : Bit) :
    reduce X a a = reduce Y a a :=
  by
    change (∑ k : Tape, X (layout.symm (a,k)) (layout.symm (a,k))) = ∑ k : Tape, Y (layout.symm (a,k)) (layout.symm (a,k))
    exact Finset.sum_congr rfl fun k _ => h (layout.symm (a,k))

theorem reduce_pinched (X : Mat Addr) (a b : Bit) :
    reduce (pinching label X) a b = if a = b then reduce X a b else 0 := by
  change (∑ k : Tape, if label (layout.symm (a,k)) = label (layout.symm (b,k)) then
      X (layout.symm (a,k)) (layout.symm (b,k)) else 0) = _
  by_cases h : a = b
  · subst b; simp [label]; rfl
  · simp [label,h]

theorem input_slot (s : Slot) :
    sub mediator.matrix s s = if s.2 = 5 then (1/2 : ℂ) • blank else 0 := by
  ext i j
  by_cases h : s.2 = 5 <;>
    simp [mediator, Density.reindex, Density.tensor, plus, Classification.plusDensity,
      sub, pointState, pointTape, atom, blank, h]

theorem output_slot (s : Slot) :
    project true (part (output mediator.matrix) (exchange s) (exchange s)) =
      if s.2 = 5 then (1/2 : ℂ) • (if s.1 = 0 then emitted else mix) else 0 := by
  rw [output_diag,input_slot]
  by_cases h : s.2 = 5
  · obtain ⟨c,r⟩ := s
    change r = 5 at h
    subst r
    simp only [if_true, Matrix.kronecker_smul, act_smul, project_smul]
    fin_cases c
    · change (1/2 : ℂ) • project true (act (edgeTransport lastSlot (exchange lastSlot)) _) = _
      rw [exchange,Equiv.swap_apply_right,edge_act]
      exact congrArg ((1/2 : ℂ) • ·) emitted_eq
    · rw [exchange,Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),edge_id,act_one,project_tensor,
        blank_trace,one_smul]
      rfl
  · simp [h,act,project]; rfl

theorem output_result : partialTraceRight (output mediator.matrix) = result := by
  rw [read_all,← Equiv.sum_comp exchange, Fintype.sum_prod_type]
  simp only [output_slot, Fin.sum_univ_two, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

