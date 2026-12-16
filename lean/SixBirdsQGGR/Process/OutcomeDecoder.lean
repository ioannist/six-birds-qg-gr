import SixBirdsQGGR.Process.FeedbackControls

/-! Fixed complementary-outcome columns still form a tomographic alphabet.
Four declared computational settings recover a missing outcome-zero response
from outcome one, with exact factor 1/3. These are joint event masses, not
conditional or renormalized probabilities. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.CalibratedObservation
open LocalFrame ProductFrame

def diagonalSetting (k : Fin 4) : Setting := Fin.castLE (by decide : 4≤16) k

theorem diagonal_projectors : (∑ k : Fin 4,projector (diagonalSetting k))=1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [diagonalSetting,projector,weight,vector,coordinate,Fin.sum_univ_succ,
      Matrix.sum_apply,Matrix.vecMulVec,Matrix.one_apply]

theorem diagonal_complements : (∑ k : Fin 4,instrument (diagonalSetting k) 1)=(3/2:ℂ) • (1:Choi) := by
  simp only [instrument,LocalFrame.branch,show (1:Qubit)≠0 by decide,ite_false,
    ← Finset.smul_sum,Finset.sum_sub_distrib,diagonal_projectors]
  ext i j
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Matrix.smul_apply,
    Matrix.sub_apply,smul_eq_mul]
  simp only [nsmul_eq_mul]
  ring

theorem zero_from_complement (r : Setting) : instrument r 0=
    (1/3:ℂ) • (∑ k : Fin 4,instrument (diagonalSetting k) 1)-instrument r 1 := by
  rw [diagonal_complements]
  ext i j
  simp only [instrument,LocalFrame.branch,ite_true,show (1:Qubit)≠0 by decide,ite_false,
    Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  ring

def leftTester (N G : Choi) : Choi →ₗ[ℂ] CMatrix Wire Wire where
  toFun M := test M N G
  map_add' M M' := by ext i j; simp only [test_apply,Matrix.add_apply]; ring
  map_smul' c M := by
    ext i j
    simp only [test_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def rightTester (M G : Choi) : Choi →ₗ[ℂ] CMatrix Wire Wire where
  toFun N := test M N G
  map_add' N N' := by ext i j; simp only [test_apply,Matrix.add_apply]; ring
  map_smul' c N := by
    ext i j
    simp only [test_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def leftBorn (N G : Choi) (W : CMatrix Wire Wire) : Choi →ₗ[ℂ] ℂ :=
  (Comb.Selector.traceProduct W).comp (leftTester N G)

def rightBorn (M G : Choi) (W : CMatrix Wire Wire) : Choi →ₗ[ℂ] ℂ :=
  (Comb.Selector.traceProduct W).comp (rightTester M G)

theorem left_born_return (M N G : Choi) (W : CMatrix Wire Wire) :
    leftBorn N G W M=bornFinal M N G W := by
  rw [born_return]
  exact Matrix.trace_mul_comm W (test M N G)

theorem right_born_return (M N G : Choi) (W : CMatrix Wire Wire) :
    rightBorn M G W N=bornFinal M N G W := by
  rw [born_return]
  exact Matrix.trace_mul_comm W (test M N G)

def decodeFirst (a : Qubit) (p : Settings → ℂ) (r : Settings) : ℂ :=
  if a=0 then p r else (1/3:ℂ)*(∑ k : Fin 4,p (diagonalSetting k,r.2.1,r.2.2))-p r

def decodeSecond (b : Qubit) (p : Settings → ℂ) (r : Settings) : ℂ :=
  if b=0 then p r else (1/3:ℂ)*(∑ k : Fin 4,p (r.1,diagonalSetting k,r.2.2))-p r

def decode (a b : Qubit) (p : Settings → ℂ) : Settings → ℂ := decodeSecond b (decodeFirst a p)

theorem decode_first_return (a b : Qubit) (W : CMatrix Wire Wire) (r : Settings) :
    decodeFirst a (fun s => MeasurementReturn.probability s a b 0 W) r=
      MeasurementReturn.probability r 0 b 0 W := by
  fin_cases a
  · rfl
  · simp only [decodeFirst,show (1:Qubit)≠0 by decide,ite_false,MeasurementReturn.probability]
    have h := congrArg (leftBorn (instrument r.2.1 b) (finalEffect r.2.2 0) W) (zero_from_complement r.1)
    simp only [map_sub,map_smul,map_sum,smul_eq_mul,left_born_return] at h
    exact h.symm

theorem decode_second_return (b : Qubit) (W : CMatrix Wire Wire) (r : Settings) :
    decodeSecond b (fun s => MeasurementReturn.probability s 0 b 0 W) r=
      MeasurementReturn.probability r 0 0 0 W := by
  fin_cases b
  · rfl
  · simp only [decodeSecond,show (1:Qubit)≠0 by decide,ite_false,MeasurementReturn.probability]
    have h := congrArg (rightBorn (instrument r.1 0) (finalEffect r.2.2 0) W) (zero_from_complement r.2.1)
    simp only [map_sub,map_smul,map_sum,smul_eq_mul,right_born_return] at h
    exact h.symm

theorem decode_return (a b : Qubit) (W : CMatrix Wire Wire) (r : Settings) :
    decode a b (fun s => MeasurementReturn.probability s a b 0 W) r=
      MeasurementReturn.probability r 0 0 0 W := by
  have hf : decodeFirst a (fun s => MeasurementReturn.probability s a b 0 W)=
      fun s => MeasurementReturn.probability s 0 b 0 W := by
    funext s
    exact decode_first_return a b W s
  rw [decode,hf,decode_second_return]

end SixBirdsQGGR.Process.CalibratedObservation
