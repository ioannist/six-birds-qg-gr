import SixBirdsQGGR.Verdict.Semantics

/-! Local two-outcome measurements of the four original Bell correlators.
The two inputs of the payoff are independent uniform setting choices.
The branch matrices are subnormalized, including the zero matrix. -/
noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 600000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsQGGR.Completion.Parity
open Process Mediation.Classification Verdict Verdict.ConcreteSemantics

open TemporalTest
open scoped MatrixOrder

abbrev Single := CMatrix Qubit Qubit
abbrev Pair := CMatrix Path Path

def Axis (A : Single) : Prop := Aᴴ = A ∧ A * A = 1

theorem axes : Axis c10 ∧ Axis c11 ∧ Axis c20 ∧ Axis c21 := by
  have hy : Axis y := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [y, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, Complex.star_def]
  have hz : Axis z := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [z, pauliZ, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.one_apply, Complex.star_def]
  have hac : y * z = -(z * y) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [y, z, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hr : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1/2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hp : (1 / 2 : ℂ) • ((1 : Single) + 1) = 1 := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
    ring
  refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, hy, hz⟩
  · simp [c10, hy.1, hz.1]
  · rw [c10, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr,
      sub_mul, mul_sub, mul_sub, hy.2, hz.2, hac]
    rw [show (1 : Single) - -(z * y) - (z * y - 1) = 1 + 1 by abel]
    exact hp
  · simp [c11, hy.1, hz.1]
  · rw [c11, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr,
      add_mul, mul_add, mul_add, hy.2, hz.2, hac]
    rw [show (1 : Single) + -(z * y) + (z * y + 1) = 1 + 1 by abel]
    exact hp

def plus (A : Single) : Single := (1 / 2 : ℂ) • (1 + A)
def minus (A : Single) : Single := plus (-A)

theorem plus_projection {A : Single} (h : Axis A) :
    (plus A)ᴴ * plus A = plus A := by
  have hh : (plus A)ᴴ = plus A := by simp [plus, h.1]
  rw [hh, plus, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    add_mul, one_mul, mul_add, h.2, mul_one]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  ring

theorem local_effects {A : Single} (h : Axis A) :
    (plus A).PosSemidef ∧ (minus A).PosSemidef ∧ plus A + minus A = 1 := by
  have hn : Axis (-A) := ⟨by simp [h.1], by simp [h.2]⟩
  refine ⟨plus_projection h ▸ Matrix.posSemidef_conjTranspose_mul_self (plus A),
     by rw [minus, ← plus_projection hn]; exact Matrix.posSemidef_conjTranspose_mul_self _, ?_⟩
  ext i j
  simp only [minus, plus, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.neg_apply]
  ring

def same (A B : Single) : Pair :=
  plus A ⊗ₖ plus B + minus A ⊗ₖ minus B

def different (A B : Single) : Pair :=
  plus A ⊗ₖ minus B + minus A ⊗ₖ plus B

theorem parity_effects {A B : Single} (ha : Axis A) (hb : Axis B) :
    (same A B).PosSemidef ∧ (different A B).PosSemidef ∧
    same A B + different A B = 1 ∧ same A B - different A B = A ⊗ₖ B := by
  obtain ⟨ap,am,asum⟩ := local_effects ha
  obtain ⟨bp,bm,bsum⟩ := local_effects hb
  refine ⟨(ap.kronecker bp).add (am.kronecker bm),
    (ap.kronecker bm).add (am.kronecker bp), ?_, ?_⟩
  · have hh : (plus A + minus A) ⊗ₖ (plus B + minus B) = (1 : Pair) := by
      rw [asum, bsum, Matrix.one_kronecker_one]
    rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add] at hh
    unfold same different
    exact Eq.trans (by abel) hh
  · ext ⟨i,k⟩ ⟨j,l⟩
    simp only [same, different, plus, minus, Matrix.sub_apply, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Matrix.neg_apply]
    ring

/-- Sums of effects, before multiplying by the choice probability 1/4. -/
def wins : Pair := same c10 c20 + same c10 c21 + same c11 c20 + different c11 c21
def losses : Pair := different c10 c20 + different c10 c21 + different c11 c20 + same c11 c21

theorem game :
    wins.PosSemidef ∧ losses.PosSemidef ∧
    wins + losses = 1 + 1 + 1 + 1 ∧ wins - losses = chshOperator := by
  obtain ⟨a,b,c,d⟩ := axes
  obtain ⟨p,q,u,v⟩ := parity_effects a c
  obtain ⟨p',q',u',v'⟩ := parity_effects a d
  obtain ⟨t,s,j,k⟩ := parity_effects b c
  obtain ⟨t',s',j',k'⟩ := parity_effects b d
  refine ⟨((p.add p').add t).add s', ((q.add q').add s).add t', ?_, ?_⟩
  · have h := congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) u u') j) j'
    dsimp only at h
    unfold wins losses
    exact Eq.trans (by ac_rfl) h
  · rw [chshOperator, ← v, ← v', ← k, ← k']
    unfold wins losses
    abel

def weight (E X : Pair) : ℝ := (Matrix.trace (E * X)).re
def win (X : Pair) : ℝ := weight wins X / 4

theorem weight_nonnegative {E X : Pair} (he : E.PosSemidef) (hx : X.PosSemidef) :
    0 ≤ weight E X := by
  obtain ⟨R,hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he.nonneg
  have eq : E = Rᴴ * R := by simpa only [Matrix.star_eq_conjTranspose] using hR
  have hn := (hx.mul_mul_conjTranspose_same R).trace_nonneg
  rw [Matrix.trace_mul_cycle, ← eq] at hn
  exact (Complex.nonneg_iff.mp hn).1

theorem game_law (X : Pair) (hx : X.PosSemidef) :
    0 ≤ win X ∧ win X ≤ mass X ∧
    8 * win X = 4 * mass X + (Matrix.trace (chshOperator * X)).re := by
  obtain ⟨hw,hl,hs,hd⟩ := game
  have hs' := congrArg (fun E => weight E X) hs
  have hd' := congrArg (fun E => weight E X) hd
  simp only [weight, add_mul, sub_mul, one_mul, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re] at hs' hd'
  have hp := weight_nonnegative hw hx
  have hn := weight_nonnegative hl hx
  unfold weight at hp hn
  unfold win weight mass
  constructor
  · exact div_nonneg hp (by norm_num)
  constructor <;> linarith

end SixBirdsQGGR.Completion.Parity
