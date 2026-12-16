import SixBirdsQGGR.Completion.CheckedSiteReduction
import SixBirdsQGGR.Verdict.Semantics

/-! Two locally sorted arms per body. The interaction energies are fixed
before the requested unitary is supplied. Distances are Euclidean distances
between the four specified positions. We work in a common energy gauge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped Matrix Kronecker ComplexOrder BigOperators
open Matrix
namespace SixBirdsQGGR.Completion.Gravity
open Verdict Verdict.ConcreteSemantics Mediation Process

def UnitSource (s : ForceSource) : Prop :=
  NewtonSourceLaw s ∧ s.coupling = 1 ∧ s.massA = 1 ∧ s.massB = 1

theorem unit_potential {s : ForceSource} (hs : UnitSource s) {r : ℝ} (hr : 0 < r) :
    s.potential r = -1/r := by
  rw [hs.1.2.2.2.2.2 r hr,hs.2.1,hs.2.2.1,hs.2.2.2]
  ring

def distance (p q : ℝ × ℝ) : ℝ := Real.sqrt ((p.1-q.1)^2+(p.2-q.2)^2)
def firstArm (i : Bool) : ℝ × ℝ := if i then (200,0) else (0,0)
def secondArm (i : Bool) : ℝ × ℝ :=
  if i then (300,0) else (100,100*Real.sqrt 8)

theorem ranges (i j : Bool) :
    distance (firstArm i) (secondArm j) = if i && j then 100 else 300 := by
  cases i <;> cases j <;> simp only [distance,firstArm,secondArm,Bool.and_self,
    Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]
  all_goals
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).2
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)]

variable {ι : Type} [Fintype ι]

theorem tensor_mass (a : Fin 2 → ℂ) (b : ι → ℂ) :
    mass (tensor a b) = mass a * mass b := by
  simp only [mass,dotProduct,Fintype.sum_prod_type,Pi.star_apply,tensor,StarMul.star_mul,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensor_proj (a : Fin 2 → ℂ) (b : ι → ℂ) :
    proj (tensor a b) = proj a ⊗ₖ proj b := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [proj,tensor_mass,kroneckerMap_apply,smul_apply,vecMulVec_apply,
    Pi.star_apply,tensor,StarMul.star_mul,smul_eq_mul,_root_.mul_inv_rev]
  ring

/-- Only local direction data and a duration. The path sorting and its
inverse are ideal local controls. The other modes occupy the far arm. -/
structure Pulse (M : Type) where
  a : Fin 2 → ℂ
  b : M → ℂ
  active : tensor a b ≠ 0
  duration : ℝ
  bounds : 0 ≤ duration ∧ duration ≤ 300 * Real.pi

variable [DecidableEq ι]

def energy (s : ForceSource) (i j : Bool) : ℂ :=
  s.potential (distance (firstArm i) (secondArm j))

def rawH (s : ForceSource) (p : Pulse ι) : Matrix (Pair ι) (Pair ι) ℂ :=
  energy s false false • ((1 - proj p.a) ⊗ₖ (1 - proj p.b)) +
  energy s false true • ((1 - proj p.a) ⊗ₖ proj p.b) +
  energy s true false • (proj p.a ⊗ₖ (1 - proj p.b)) +
  energy s true true • (proj p.a ⊗ₖ proj p.b)

def centeredH (s : ForceSource) (p : Pulse ι) : Matrix (Pair ι) (Pair ι) ℂ :=
  rawH s p - energy s false false • 1

theorem energy_law {s : ForceSource} (hs : UnitSource s) (i j : Bool) :
    energy s i j = if i && j then -1/100 else -1/300 := by
  rw [energy,ranges]
  split <;> rw [unit_potential hs (by norm_num)] <;> norm_num

theorem centering {s : ForceSource} (hs : UnitSource s) (p : Pulse ι) :
    centeredH s p = (-1/150 : ℂ) • proj (tensor p.a p.b) := by
  let A := proj p.a
  let B := proj p.b
  have split : (1 - A) ⊗ₖ (1 - B) + (1 - A) ⊗ₖ B +
      A ⊗ₖ (1 - B) + A ⊗ₖ B = 1 := by
    rw [← kronecker_add,sub_add_cancel,add_assoc,← kronecker_add,sub_add_cancel,
      ← add_kronecker,sub_add_cancel,one_kronecker_one]
  unfold A B at split
  simp only [centeredH,rawH,tensor_proj,energy_law hs,Bool.false_and,Bool.true_and,
    Bool.false_eq_true,if_true,if_false]
  rw [← split]
  module

/-- Gauge-fixed Schrodinger evolution. The scalar b multiplies the
interaction. Varying b leaves the settings and duration untouched. -/
def runPulse (s : ForceSource) (b : ℝ) (p : Pulse ι) : Matrix (Pair ι) (Pair ι) ℂ :=
  NormedSpace.exp ((-Complex.I * (b : ℂ) * (p.duration : ℂ)) • centeredH s p)

theorem source_off (s : ForceSource) (p : Pulse ι) : runPulse s 0 p = 1 := by
  simp [runPulse]

/- The projection power series is adapted from Verdict.Positive.Generators,
lines 12–44, registered among the inputs. Its generator is not used. -/
private theorem projection_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : P * P = P) (n : ℕ) : P ^ (n+1) = P := by
  induction n with
  | zero => exact pow_one P
  | succ n ih => rw [pow_succ, ih, hP]

open scoped Matrix.Norms.Operator in
private theorem exp_projection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : CMatrix ι ι) (hP : P * P = P) (z : ℂ) :
    NormedSpace.exp (z • P) = 1 + (NormedSpace.exp z - 1) • P := by
  let f : ℕ → ℂ := fun n => (Nat.factorial n : ℂ)⁻¹ • z ^ n
  let g : ℕ → CMatrix ι ι := fun n => (Nat.factorial n : ℂ)⁻¹ • (z • P) ^ n
  have scalarSummable : Summable f := NormedSpace.expSeries_summable' z
  have matrixSummable : Summable g := NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • P)
  have hg (n : ℕ) : g (n+1) = f (n+1) • P := by
    unfold f g
    rw [smul_pow, projection_power P hP, smul_smul]
    rfl
  have splitG := matrixSummable.sum_add_tsum_nat_add 1
  have splitF := scalarSummable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at splitG splitF
  have fg : g 0 = 1 := by simp [g]
  have ff : f 0 = 1 := by simp [f]
  rw [fg] at splitG
  rw [ff] at splitF
  have st : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).2 scalarSummable
  have splitTail : (∑' n, f (n+1)) = (∑' n, f n) - 1 :=
    eq_sub_of_add_eq (by simpa only [add_comm] using splitF)
  simp only [NormedSpace.exp_eq_tsum ℂ]
  change (∑' n, g n) = 1 + ((∑' n, f n)-1) • P
  rw [← splitG]
  simp_rw [hg]
  rw [st.tsum_smul_const P, splitTail]

theorem exposure {s : ForceSource} (hs : UnitSource s) (b : ℝ) (p : Pulse ι) :
    runPulse s b p = rot (tensor p.a p.b)
      (Complex.exp ((b : ℂ) * (p.duration : ℂ) / 150 * Complex.I)) := by
  rw [runPulse,centering hs,smul_smul,exp_projection _ (proj_mul _),rot,
    ← Complex.exp_eq_exp_ℂ]
  congr 4
  ring

theorem positive_time {z : ℂ} (hz : star z * z = 1) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 300 * Real.pi) ∧
      Complex.exp ((t : ℂ) / 150 * Complex.I) = z := by
  have hn : ‖z‖ = 1 := by
    have h := congrArg norm hz
    rw [norm_mul,norm_star,norm_one] at h
    nlinarith [norm_nonneg z]
  have ha := Complex.norm_mul_exp_arg_mul_I z
  rw [hn,Complex.ofReal_one,one_mul] at ha
  have hu := Complex.arg_le_pi z
  have hl := Complex.neg_pi_lt_arg z
  have hp := Real.pi_pos
  by_cases h : 0 ≤ z.arg
  · refine ⟨150*z.arg,⟨by linarith, by linarith⟩,?_⟩
    rw [show ((↑(150*z.arg : ℝ) : ℂ) / 150) = z.arg by push_cast; ring]
    exact ha
  · refine ⟨150*(z.arg + 2*Real.pi),⟨by linarith,by linarith⟩,?_⟩
    rw [show (↑(150 * (z.arg + 2*Real.pi) : ℝ) : ℂ) / 150 =
        z.arg + 2*(Real.pi : ℂ) by push_cast; ring, add_mul,Complex.exp_add,
        Complex.exp_two_pi_mul_I,mul_one,ha]

theorem calibrate {s : ForceSource} (hs : UnitSource s) (r : Shot ι) :
    ∃ p : Pulse ι, runPulse s 1 p = r.op := by
  obtain ⟨a,b,he⟩ := r.product
  obtain ⟨t,ht,et⟩ := positive_time r.unit
  refine ⟨⟨a,b,by rw [← he]; exact r.active,t,ht⟩,?_⟩
  rw [exposure hs,Complex.ofReal_one,one_mul]
  change rot (tensor a b) (Complex.exp ((t : ℂ) / 150 * Complex.I)) = r.op
  rw [et,← he]
  rfl

end SixBirdsQGGR.Completion.Gravity
