import SixBirdsQGGR.Mediation.NativeScalarObstruction

/-! P2794 UNEXECUTED SOURCE. Exact criterion for ALL four-branch scalar
unitary tables on original M=Fin1. Arbitrary finite native local-unitary
schedules, including path mixing, can match the controlled channel iff the
scalar rectangle holds. Necessity already follows from the original ++
input; sufficiency constructs two actual native local gates. No CZ-only
extrapolation, phase-angle restriction, pure-state mediator premise,
CP/adaptive/infinite-protocol or full-D2 claim is introduced. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Mediation.ScalarTableCriterion
open FixedMediatorWords ProcessEmbedding

abbrev Scalar := Fin 1
def entry (U : Path → CMatrix Scalar Scalar) (x : Path) : ℂ := U x 0 0
def Rectangle (U : Path → CMatrix Scalar Scalar) : Prop :=
  entry U (0,0)*entry U (1,1)=entry U (0,1)*entry U (1,0)
def Corner (U : Path → CMatrix Scalar Scalar) : Prop :=
  U (1,1)=U (0,1)*(U (0,0))ᴴ*U (1,0)
def residual (U : Path → CMatrix Scalar Scalar) : CMatrix Scalar Scalar :=
  U (1,1)*(U (0,1)*(U (0,0))ᴴ*U (1,0))ᴴ

theorem entry_unit (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) (x : Path) :
    star (entry U x)*entry U x=1 := by
  have h := congrArg (fun T : CMatrix Scalar Scalar => T 0 0)
    (show (U x)ᴴ*U x=1 from hU x)
  simpa only [entry, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    Matrix.one_apply, if_pos rfl, Complex.star_def] using h

theorem scalar_density_entry (sigma : Density Scalar) : sigma.matrix 0 0=1 := by
  simpa only [Matrix.trace, Fin.sum_univ_one] using sigma.trace_one

theorem triple_entry (A B C : CMatrix Scalar Scalar) :
    (A*Bᴴ*C) 0 0=A 0 0*star (B 0 0)*C 0 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Complex.star_def]

theorem target_entry (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (sigma : Density Scalar) (rho : Density Path) (x y : Path) :
    (ControlledSchur.dilationDensity sigma U hU rho).matrix x y=
      rho.matrix x y*(entry U x*star (entry U y)) := by
  change (∑ m : Scalar, (ControlledSchur.controlled U*(rho.matrix ⊗ₖ sigma.matrix)*
    (ControlledSchur.controlled U)ᴴ) (x,m) (y,m))=_
  rw [Fin.sum_univ_one, ControlledSchur.controlled_conjugation_entry]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    scalar_density_entry sigma]
  change rho.matrix x y*(entry U x*1*star (entry U y))=
    rho.matrix x y*(entry U x*star (entry U y))
  ring

theorem target_plus_entry (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (sigma : Density Scalar) (x y : Path) :
    (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix x y=
      (1/4 : ℂ)*(entry U x*star (entry U y)) := by
  rw [target_entry, Classification.productInput_matrix]

theorem target_plus_diagonal (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (sigma : Density Scalar) (x : Path) :
    (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix x x=(1/4 : ℂ) := by
  have hu : entry U x*star (entry U x)=1 := by simpa only [mul_comm] using entry_unit U hU x
  rw [target_plus_entry, hu, mul_one]

/-- Trace alone pays these diagonal equalities over C; the actual factors
remain positive, normalized Density values supplied by the native theorem. -/
theorem flat_product_diagonals (gamma delta : Density Qubit)
    (hf : ∀ a b : Qubit, gamma.matrix a a*delta.matrix b b=(1/4 : ℂ)) :
    gamma.matrix 0 0=(1/2 : ℂ) ∧ gamma.matrix 1 1=(1/2 : ℂ) ∧
      delta.matrix 0 0=(1/2 : ℂ) ∧ delta.matrix 1 1=(1/2 : ℂ) := by
  have hg : gamma.matrix 0 0+gamma.matrix 1 1=1 := by
    simpa only [Matrix.trace, Fin.sum_univ_two] using gamma.trace_one
  have hd : delta.matrix 0 0+delta.matrix 1 1=1 := by
    simpa only [Matrix.trace, Fin.sum_univ_two] using delta.trace_one
  have hga (a : Qubit) : gamma.matrix a a=(1/2 : ℂ) := by
    calc
      _ = gamma.matrix a a*(delta.matrix 0 0+delta.matrix 1 1) := by rw [hd, mul_one]
      _ = (1/2 : ℂ) := by rw [mul_add, hf a 0, hf a 1]; norm_num
  have hdb (b : Qubit) : delta.matrix b b=(1/2 : ℂ) := by
    calc
      _ = (gamma.matrix 0 0+gamma.matrix 1 1)*delta.matrix b b := by rw [hg, one_mul]
      _ = (1/2 : ℂ) := by rw [add_mul, hf 0 b, hf 1 b]; norm_num
  exact ⟨hga 0,hga 1,hdb 0,hdb 1⟩

theorem product_target_forces_phase_relation (U : Path → CMatrix Scalar Scalar)
    (hU : ∀ x, IsEncoding (U x)) (sigma : Density Scalar) (gamma delta : Density Qubit)
    (hp : (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix=
      (gamma.tensor delta).matrix) :
    entry U (0,0)*star (entry U (0,1))=entry U (1,0)*star (entry U (1,1)) := by
  have hf : ∀ a b : Qubit, gamma.matrix a a*delta.matrix b b=(1/4 : ℂ) := by
    intro a b
    have h := congrArg (fun T : CMatrix Path Path => T (a,b) (a,b)) hp
    change (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix (a,b) (a,b)=
      gamma.matrix a a*delta.matrix b b at h
    rw [target_plus_diagonal] at h
    exact h.symm
  obtain ⟨hg0,hg1,_hd0,_hd1⟩ := flat_product_diagonals gamma delta hf
  have h0 := congrArg (fun T : CMatrix Path Path => T (0,0) (0,1)) hp
  have h1 := congrArg (fun T : CMatrix Path Path => T (1,0) (1,1)) hp
  change (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix (0,0) (0,1)=
    gamma.matrix 0 0*delta.matrix 0 1 at h0
  change (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix (1,0) (1,1)=
    gamma.matrix 1 1*delta.matrix 0 1 at h1
  rw [target_plus_entry] at h0 h1
  change (1/4 : ℂ)*(entry U (0,0)*star (entry U (0,1)))=
    gamma.matrix 0 0*delta.matrix 0 1 at h0
  change (1/4 : ℂ)*(entry U (1,0)*star (entry U (1,1)))=
    gamma.matrix 1 1*delta.matrix 0 1 at h1
  rw [hg0] at h0
  rw [hg1] at h1
  exact mul_left_cancel₀ (by norm_num : (1/4 : ℂ) ≠ 0) (h0.trans h1.symm)

theorem phase_relation_forces_rectangle (U : Path → CMatrix Scalar Scalar)
    (hU : ∀ x, IsEncoding (U x))
    (hp : entry U (0,0)*star (entry U (0,1))=entry U (1,0)*star (entry U (1,1))) :
    Rectangle U := by
  have h01 := entry_unit U hU (0,1)
  have h11 := entry_unit U hU (1,1)
  change entry U (0,0)*entry U (1,1)=entry U (0,1)*entry U (1,0)
  calc
    _ = entry U (0,0)*(star (entry U (0,1))*entry U (0,1))*entry U (1,1) := by rw [h01, mul_one]
    _ = (entry U (0,0)*star (entry U (0,1)))*(entry U (0,1)*entry U (1,1)) := by ring
    _ = (entry U (1,0)*star (entry U (1,1)))*(entry U (0,1)*entry U (1,1)) := by rw [hp]
    _ = entry U (0,1)*entry U (1,0)*(star (entry U (1,1))*entry U (1,1)) := by ring
    _ = _ := by rw [h11, mul_one]

theorem native_plus_return_forces_rectangle {Code : Type*}
    (A : NativeAlphabet Code Scalar) (s : List Code) (sigma : Density Scalar)
    (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (hr : ((nativeState A s (Classification.productInput.tensor sigma)).marginalRight).matrix=
      (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix) :
    Rectangle U := by
  obtain ⟨gamma,delta,hp⟩ := NativeScalarObstruction.native_product_output A s
    Classification.plusDensity Classification.plusDensity sigma
  have ht : (ControlledSchur.dilationDensity sigma U hU Classification.productInput).matrix=
    (gamma.tensor delta).matrix := hr.symm.trans hp
  exact phase_relation_forces_rectangle U hU (product_target_forces_phase_relation U hU sigma gamma delta ht)

theorem rectangle_iff_corner (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) :
    Rectangle U ↔ Corner U := by
  have h00 := entry_unit U hU (0,0)
  constructor
  · intro hr
    have he : entry U (1,1)=entry U (0,1)*star (entry U (0,0))*entry U (1,0) := by
      calc
        _ = (star (entry U (0,0))*entry U (0,0))*entry U (1,1) := by rw [h00, one_mul]
        _ = star (entry U (0,0))*(entry U (0,0)*entry U (1,1)) := by ring
        _ = star (entry U (0,0))*(entry U (0,1)*entry U (1,0)) := by rw [show entry U (0,0)*entry U (1,1)=entry U (0,1)*entry U (1,0) from hr]
        _ = _ := by ring
    change U (1,1)=U (0,1)*(U (0,0))ᴴ*U (1,0)
    ext i j
    fin_cases i
    fin_cases j
    change U (1,1) 0 0=(U (0,1)*(U (0,0))ᴴ*U (1,0)) 0 0
    rw [triple_entry]
    exact he
  · intro hc
    have he := congrArg (fun T : CMatrix Scalar Scalar => T 0 0) hc
    change entry U (1,1)=(U (0,1)*(U (0,0))ᴴ*U (1,0)) 0 0 at he
    rw [triple_entry] at he
    change entry U (1,1)=entry U (0,1)*star (entry U (0,0))*entry U (1,0) at he
    change Rectangle U
    change entry U (0,0)*entry U (1,1)=entry U (0,1)*entry U (1,0)
    calc
      _ = entry U (0,0)*(entry U (0,1)*star (entry U (0,0))*entry U (1,0)) := by rw [he]
      _ = (star (entry U (0,0))*entry U (0,0))*(entry U (0,1)*entry U (1,0)) := by ring
      _ = _ := by rw [h00, one_mul]

theorem corner_to_core (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (hc : Corner U) : RectangleCriterion U := by
  have hl : (U (0,0))ᴴ*U (0,0)=1 := hU (0,0)
  have hr : U (0,0)*(U (0,0))ᴴ=1 := mul_eq_one_comm.mp hl
  intro a b
  fin_cases a <;> fin_cases b
  · change U (0,0)=U (0,0)*(U (0,0))ᴴ*U (0,0)
    rw [Matrix.mul_assoc, hl, Matrix.mul_one]
  · change U (0,1)=U (0,1)*(U (0,0))ᴴ*U (0,0)
    rw [Matrix.mul_assoc, hl, Matrix.mul_one]
  · change U (1,0)=U (0,0)*(U (0,0))ᴴ*U (1,0)
    rw [hr, Matrix.one_mul]
  · exact hc

theorem rectangle_iff_core (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) :
    Rectangle U ↔ RectangleCriterion U := by
  constructor
  · intro hr
    exact corner_to_core U hU ((rectangle_iff_corner U hU).mp hr)
  · intro hr
    exact (rectangle_iff_corner U hU).mpr (hr 1 1)

theorem rectangle_iff_residual_one (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) :
    Rectangle U ↔ residual U=1 := by
  let B := U (0,1)*(U (0,0))ᴴ*U (1,0)
  have hB : IsEncoding B := encoding_mul _ _
    (encoding_mul _ _ (hU (0,1)) (encoding_adjoint _ (hU (0,0)))) (hU (1,0))
  constructor
  · intro hr
    have hc : U (1,1)=B := (rectangle_iff_corner U hU).mp hr
    change U (1,1)*Bᴴ=1
    rw [hc]
    exact mul_eq_one_comm.mp hB
  · intro hr
    change U (1,1)*Bᴴ=1 at hr
    have hc : Corner U := by
      change U (1,1)=B
      calc
        _ = U (1,1)*(Bᴴ*B) := by rw [show Bᴴ*B=1 from hB, Matrix.mul_one]
        _ = (U (1,1)*Bᴴ)*B := by rw [Matrix.mul_assoc]
        _ = B := by rw [hr, Matrix.one_mul]
    exact (rectangle_iff_corner U hU).mpr hc

def leftBranch (U : Path → CMatrix Scalar Scalar) (a : Qubit) := U (a,0)
def rightBranch (U : Path → CMatrix Scalar Scalar) (b : Qubit) := U (0,b)*(U (0,0))ᴴ
def twoWord (U : Path → CMatrix Scalar Scalar) : List (Letter Scalar) :=
  [.ag (leftBranch U), .bg (rightBranch U)]
def twoLab (c : Qubit) : Lab := if c=0 then .a else .b
def twoOperation (U : Path → CMatrix Scalar Scalar) (c : Qubit) :
    CMatrix (Qubit × Scalar) (Qubit × Scalar) :=
  if c=0 then ControlledSchur.controlled (leftBranch U) else ControlledSchur.controlled (rightBranch U)

theorem leftBranch_valid (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) (a : Qubit) :
    IsEncoding (leftBranch U a) := hU (a,0)
theorem rightBranch_valid (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) (b : Qubit) :
    IsEncoding (rightBranch U b) := encoding_mul _ _ (hU (0,b)) (encoding_adjoint _ (hU (0,0)))

theorem twoOperation_valid (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) (c : Qubit) :
    IsEncoding (twoOperation U c) := by
  fin_cases c
  · exact ControlledSchur.controlled_isometry _ (leftBranch_valid U hU)
  · exact ControlledSchur.controlled_isometry _ (rightBranch_valid U hU)

def twoAlphabet (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) :
    NativeAlphabet Qubit Scalar := ⟨twoLab, twoOperation U, twoOperation_valid U hU⟩
def twoSchedule : List Qubit := [0,1]

theorem twoSchedule_length : twoSchedule.length=2 := rfl
theorem two_primitive_local (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) (c : Qubit) :
    globalOperation (twoAlphabet U hU) c=
      ((1 : CMatrix Qubit Qubit) ⊗ₖ twoOperation U c).submatrix agLayout agLayout ∨
    globalOperation (twoAlphabet U hU) c=
      ((1 : CMatrix Qubit Qubit) ⊗ₖ twoOperation U c).submatrix bgLayout bgLayout :=
  globalOperation_local (twoAlphabet U hU) c

theorem two_step_factors (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (hr : Rectangle U) : TwoStepFactors U :=
  (two_step_iff_rectangle U hU).mpr ((rectangle_iff_core U hU).mp hr)

theorem two_word_table (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (hr : Rectangle U) : wordBranch (twoWord U)=U :=
  factors_give_fixed_M U (leftBranch U) (rightBranch U) ((rectangle_iff_core U hU).mp hr)

theorem two_circuit_word (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) :
    circuit (twoAlphabet U hU) twoSchedule=wordMatrix (twoWord U) := rfl

theorem two_circuit_dictionary (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (hr : Rectangle U) : circuit (twoAlphabet U hU) twoSchedule=ControlledSchur.controlled U := by
  rw [two_circuit_word, word_dictionary, two_word_table U hU hr]

theorem two_all_joint_return (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (hr : Rectangle U) (T : CMatrix (Whole Scalar) (Whole Scalar)) :
    circuit (twoAlphabet U hU) twoSchedule*T*(circuit (twoAlphabet U hU) twoSchedule)ᴴ=
      ControlledSchur.controlled U*T*(ControlledSchur.controlled U)ᴴ := by
  rw [two_circuit_dictionary U hU hr]

theorem two_all_complex_return (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (hr : Rectangle U) (A : CMatrix Path Path) (B : CMatrix Scalar Scalar) :
    partialTraceRight (circuit (twoAlphabet U hU) twoSchedule*(A ⊗ₖ B)*
      (circuit (twoAlphabet U hU) twoSchedule)ᴴ)=ControlledSchur.schur (ControlledSchur.gram B U) A := by
  rw [two_circuit_dictionary U hU hr]
  exact ControlledSchur.partial_trace_schur _ _ _

theorem two_native_return (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (hr : Rectangle U) (rho : Density Path) (sigma : Density Scalar) :
    ((nativeState (twoAlphabet U hU) twoSchedule (rho.tensor sigma)).marginalRight).matrix=
      (ControlledSchur.dilationDensity sigma U hU rho).matrix := by
  change partialTraceRight (circuit (twoAlphabet U hU) twoSchedule*(rho.matrix ⊗ₖ sigma.matrix)*
    (circuit (twoAlphabet U hU) twoSchedule)ᴴ)=_
  rw [two_circuit_dictionary U hU hr]
  rfl

universe u
def NativeReturn {Code : Type u} (A : NativeAlphabet Code Scalar) (s : List Code)
    (sigma : Density Scalar) (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x)) : Prop :=
  ∀ rho : Density Path, ((nativeState A s (rho.tensor sigma)).marginalRight).matrix=
    (ControlledSchur.dilationDensity sigma U hU rho).matrix

theorem native_all_inputs_forces_rectangle {Code : Type u} (A : NativeAlphabet Code Scalar)
    (s : List Code) (sigma : Density Scalar) (U : Path → CMatrix Scalar Scalar)
    (hU : ∀ x, IsEncoding (U x)) (hr : NativeReturn A s sigma U hU) : Rectangle U :=
  native_plus_return_forces_rectangle A s sigma U hU (hr Classification.productInput)

/-- Finite-code existence is enough for the sufficient direction. The
necessity theorem above independently quantifies EVERY native Code type. -/
def FiniteNativeRealizable (U : Path → CMatrix Scalar Scalar) (hU : ∀ x, IsEncoding (U x))
    (sigma : Density Scalar) : Prop :=
  ∃ (n : ℕ) (A : NativeAlphabet (Fin n) Scalar) (s : List (Fin n)), NativeReturn A s sigma U hU

theorem finite_native_realizable_iff_rectangle (U : Path → CMatrix Scalar Scalar)
    (hU : ∀ x, IsEncoding (U x)) (sigma : Density Scalar) :
    FiniteNativeRealizable U hU sigma ↔ Rectangle U := by
  constructor
  · rintro ⟨n,A,s,hr⟩
    exact native_all_inputs_forces_rectangle A s sigma U hU hr
  · intro hr
    refine ⟨2,twoAlphabet U hU,twoSchedule,?_⟩
    intro rho
    exact two_native_return U hU hr rho sigma

theorem finite_native_realizable_iff_residual_one (U : Path → CMatrix Scalar Scalar)
    (hU : ∀ x, IsEncoding (U x)) (sigma : Density Scalar) :
    FiniteNativeRealizable U hU sigma ↔ residual U=1 :=
  (finite_native_realizable_iff_rectangle U hU sigma).trans (rectangle_iff_residual_one U hU)

end SixBirdsQGGR.Mediation.ScalarTableCriterion

#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.entry_unit
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.target_entry
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.target_plus_diagonal
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.flat_product_diagonals
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.product_target_forces_phase_relation
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.phase_relation_forces_rectangle
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.native_plus_return_forces_rectangle
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.rectangle_iff_corner
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.rectangle_iff_core
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.rectangle_iff_residual_one
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.two_primitive_local
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.two_step_factors
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.two_word_table
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.two_circuit_dictionary
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.two_all_joint_return
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.two_all_complex_return
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.two_native_return
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.native_all_inputs_forces_rectangle
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.finite_native_realizable_iff_rectangle
#print axioms SixBirdsQGGR.Mediation.ScalarTableCriterion.finite_native_realizable_iff_residual_one
end
