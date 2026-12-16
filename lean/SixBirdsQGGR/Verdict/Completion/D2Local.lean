import SixBirdsQGGR.Mediation.D2ActualAdapters
import SixBirdsQGGR.Verdict.OriginalShadowGControl

/-! Transport the actual D2 alphabet and its chronological semantics, before
    attaching the comparator, detector or proposed verdict. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open scoped Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Completion.D2
open Mediation Mediation.NativeFullPreparationRecord Mediation.ProcessEmbedding
open ConcreteSemantics Mediation.FixedMediatorWords


def number : Instruction → Fin 7
  | .am => 0
  | .bm => 1
  | .mb => 2
  | .av => 3
  | .bv => 4
  | .bvd => 5
  | .az => 6

def letter : Fin 7 → Instruction := ![.am,.bm,.mb,.av,.bv,.bvd,.az]

theorem decode (c : Instruction) : letter (number c) = c := by cases c <;> rfl
theorem encode (n : Fin 7) : number (letter n) = n := by fin_cases n <;> rfl

def alphabet7 : NativeAlphabet (Fin 7) (Fin 2) where
  lab := fun n => alphabet.lab (letter n)
  operation := fun n => alphabet.operation (letter n)
  unitary := fun n => alphabet.unitary (letter n)

theorem transport (w : List Instruction) :
    circuit alphabet7 (w.map number) = circuit alphabet w := by
  induction w with
  | nil => rfl
  | cons c s ih =>
    rw [List.map_cons, circuit, circuit, ih]
    change _ * globalOperation alphabet (letter (number c)) = _
    rw [decode]

theorem state_transport (w : List Instruction) (ρ : Density (Whole (Fin 2))) :
    nativeState alphabet7 (w.map number) ρ = nativeState alphabet w ρ := by
  have eq : ∀ (T : CMatrix (Whole (Fin 2)) (Whole (Fin 2))) (h : IsEncoding T),
      T = circuit alphabet w → ρ.encode T h = nativeState alphabet w ρ := by
    rintro _ _ rfl
    rfl
  exact eq _ _ (transport w)

/- The three projectors act on the two local qubits only. The reverse
   controlled X has the field as control, not the laboratory. -/
abbrev Local := Process.Qubit × Process.Qubit
abbrev Mat := CMatrix Local Local

def xProj : Mat := fun i j =>
  if i.1 = 1 ∧ j.1 = 1 then (if i.2 = j.2 then 1/2 else -1/2) else 0
def reverseProj : Mat := fun i j =>
  if i.2 = 1 ∧ j.2 = 1 then (if i.1 = j.1 then 1/2 else -1/2) else 0
def zProj : Mat := fun i j =>
  if i = (1,1) ∧ j = (1,1) then 1 else 0

def P : Instruction → Mat
  | .mb => reverseProj
  | .az => zProj
  | _ => xProj

def angle : Instruction → ℝ
  | .av | .bv => -Real.pi/2
  | .bvd => Real.pi/2
  | _ => Real.pi

def root : Instruction → ℂ
  | .av | .bv => Complex.I
  | .bvd => -Complex.I
  | _ => -1

private theorem projector_checks :
    (xProj.IsHermitian ∧ xProj * xProj = xProj) ∧
    (reverseProj.IsHermitian ∧ reverseProj * reverseProj = reverseProj) ∧
    (zProj.IsHermitian ∧ zProj * zProj = zProj) := by
  simp only [Matrix.IsHermitian]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [xProj,reverseProj,zProj]

theorem projector (c : Instruction) : (P c).IsHermitian ∧ P c * P c = P c := by
  obtain ⟨hx,hr,hz⟩ := projector_checks
  cases c <;> first | exact hx | exact hr | exact hz

theorem operation (c : Instruction) :
    localOperation c = 1 + (root c - 1) • P c := by
  cases c <;> apply Matrix.ext
  all_goals
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp only [localOperation, ControlledSchur.controlled, perm_entry,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, P, root]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [reverseCnot, NativeFullPreparationRecord.xor, RetainedQubitFamilies.xSwitch,
        RetainedQubitFamilies.zSwitch, vSwitch, vdSwitch, sqrtX,
        Matrix.conjTranspose_apply, Matrix.one_apply, Classification.pauliX,
        Classification.pauliZ, xProj, reverseProj, zProj] <;> ring

/- Projector exponential by summing the convergent power series.
   The argument is shared with Verdict.Positive.Generators, lines 12–44. -/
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

theorem exp_angle (c : Instruction) :
    NormedSpace.exp (-Complex.I * (angle c : ℂ)) = root c := by
  have e : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have es : Complex.exp (-Complex.I * ((Real.pi : ℂ)/2)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi : ℂ)/2) = -((Real.pi : ℂ)/2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp
  have ev : Complex.exp (-Complex.I * (-(Real.pi : ℂ)/2)) = Complex.I := by
    rw [show -Complex.I * (-(Real.pi : ℂ)/2) = (Real.pi : ℂ)/2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  rw [← Complex.exp_eq_exp_ℂ]
  cases c <;> simp only [angle,root,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_neg]
  all_goals first | exact e | exact ev | exact es

def H (c : Instruction) : Mat := (angle c : ℂ) • P c

theorem hermitian (c : Instruction) : (H c).IsHermitian := by
  rw [Matrix.IsHermitian, H, Matrix.conjTranspose_smul, (projector c).1.eq]
  simp

theorem propagate (c : Instruction) :
    localOperation c = NormedSpace.exp ((-Complex.I) • H c) := by
  rw [H, smul_smul, exp_projection _ (projector c).2, exp_angle, operation]

end SixBirdsQGGR.Verdict.Completion.D2
