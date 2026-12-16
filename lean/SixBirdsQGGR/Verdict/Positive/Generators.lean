import SixBirdsQGGR.Verdict.Positive.Circuit

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

/- Reuse the private projection lemmas of ../SharedShadowQGenerators.lean,
   lines 13–45, SHA256 f4d9c9facd12e17adbdf13bc1ff83a5f86817c40fbc27db7a5fc0891acce32aa. -/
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

def generator (c : Code) := (1/2 : ℂ) • (1 - op c)

theorem generator_hermitian (c : Code) : (generator c).IsHermitian := by
  rw [Matrix.IsHermitian, generator, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,op_adj]; simp

theorem generator_proj (c : Code) : generator c * generator c = generator c := by
  rw [generator, smul_mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, op_sq]
  module

theorem generator_exp (c : Code) :
    NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • generator c) = op c := by
  rw [exp_projection _ (generator_proj c)]
  rw [show NormedSpace.exp (-Complex.I * (Real.pi : ℂ)) = -1 by
    rw [← Complex.exp_eq_exp_ℂ, show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num]
  unfold generator
  module

