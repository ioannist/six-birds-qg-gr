import SixBirdsQGGR.Mediation.RetainedQubitFamilies

/-! P2290 UNEXECUTED SOURCE. Scoped obstruction, not a D2 no-go.
For the original one-dimensional mediator (also the empty fragment product),
ALL arbitrary local matter-unitary AG/BG words reduce to product operators.
The original coherent CZ family is therefore not realizable on that fixed M.
The separate qubit construction repairs two-step failure on its SAME qubit M.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction
open RetainedQubitFamilies

inductive ScalarLetter where
  | ag (T : CMatrix Qubit Qubit)
  | bg (T : CMatrix Qubit Qubit)

def scalarGate : ScalarLetter → CMatrix Path Path
  | .ag T => T ⊗ₖ (1 : CMatrix Qubit Qubit)
  | .bg T => (1 : CMatrix Qubit Qubit) ⊗ₖ T

def ScalarLegal : ScalarLetter → Prop
  | .ag T => IsEncoding T
  | .bg T => IsEncoding T

noncomputable def scalarMatrix : List ScalarLetter → CMatrix Path Path
  | [] => 1
  | l::ls => scalarMatrix ls * scalarGate l

/-- No path-preservation restriction on T; arbitrary two-by-two gates. -/
theorem scalar_word_product : ∀ (w : List ScalarLetter),
    (∀ l ∈ w, ScalarLegal l) → ∃ (V W : CMatrix Qubit Qubit),
      IsEncoding V ∧ IsEncoding W ∧ scalarMatrix w = V ⊗ₖ W := by
  intro w
  induction w with
  | nil =>
    intro _
    have hI : IsEncoding (1 : CMatrix Qubit Qubit) := by
      change (1 : CMatrix Qubit Qubit)ᴴ * 1 = 1
      simp only [Matrix.conjTranspose_one, Matrix.one_mul]
    exact ⟨1,1,hI,hI,Matrix.one_kronecker_one.symm⟩
  | cons l ls ih =>
    intro hw
    obtain ⟨V,W,hV,hW,hprod⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem l hq))
    have hl := hw l List.mem_cons_self
    cases l with
    | ag T =>
      refine ⟨V*T,W,encoding_mul _ _ hV hl,hW,?_⟩
      rw [scalarMatrix,hprod,scalarGate,← Matrix.mul_kronecker_mul,Matrix.mul_one]
    | bg T =>
      refine ⟨V,W*T,hV,encoding_mul _ _ hW hl,?_⟩
      rw [scalarMatrix,hprod,scalarGate,← Matrix.mul_kronecker_mul,Matrix.mul_one]

theorem scalar_product_output (w : List ScalarLetter) (hw : ∀ l ∈ w, ScalarLegal l)
    (α β : Density Qubit) : ∃ γ δ : Density Qubit,
    scalarMatrix w * (α.matrix ⊗ₖ β.matrix) * (scalarMatrix w)ᴴ =
      (γ.tensor δ).matrix := by
  obtain ⟨V,W,hV,hW,hprod⟩ := scalar_word_product w hw
  refine ⟨α.encode V hV,β.encode W hW,?_⟩
  rw [hprod,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  rfl

/-- Even the one specified product input separates the actual CZ channel
from every lawful scalar-mediator local word. No all-operator gate equality
or arbitrary global phase convention is needed for this obstruction. -/
theorem scalar_cannot_make_CZ_state (w : List ScalarLetter)
    (hw : ∀ l ∈ w, ScalarLegal l) (σ : Density Qubit) :
    scalarMatrix w * Classification.productInput.matrix * (scalarMatrix w)ᴴ ≠
      (phaseOutput σ).matrix := by
  intro h
  obtain ⟨γ,δ,hprod⟩ := scalar_product_output w hw Classification.plusDensity Classification.plusDensity
  apply phase_output_not_separable σ
  have he : (phaseOutput σ).matrix = (γ.tensor δ).matrix := by
    rw [← h]
    exact hprod
  rw [he]
  exact Classification.product_density_separable γ δ

def singleLayout : (Qubit × Fin 1) ≃ Qubit where
  toFun i := i.1
  invFun a := (a,0)
  left_inv := by rintro ⟨a,m⟩; fin_cases m; rfl
  right_inv := by intro a; rfl

def wholeLayout : Whole (Fin 1) ≃ Path where
  toFun i := i.1
  invFun x := (x,0)
  left_inv := by rintro ⟨x,m⟩; fin_cases m; rfl
  right_inv := by intro x; rfl

def lift (R : CMatrix Path Path) : CMatrix (Whole (Fin 1)) (Whole (Fin 1)) :=
  R.submatrix wholeLayout wholeLayout

theorem lift_mul (R S : CMatrix Path Path) : lift (R*S) = lift R * lift S :=
  (Matrix.submatrix_mul_equiv R S wholeLayout wholeLayout wholeLayout).symm

theorem lift_adjoint (R : CMatrix Path Path) : (lift R)ᴴ = lift Rᴴ :=
  Matrix.conjTranspose_submatrix _ _ _

theorem trace_lift (R : CMatrix Path Path) : partialTraceRight (lift R) = R := by
  ext x y
  change (∑ m : Fin 1, lift R (x,m) (y,m)) = R x y
  simp [lift,wholeLayout,Fin.sum_univ_one]

theorem scalar_initial (ρ : Density Path) (σ : Density (Fin 1)) :
    (ρ.tensor σ).matrix = lift ρ.matrix := by
  have hs : σ.matrix 0 0 = 1 := by
    simpa [Matrix.trace,Fin.sum_univ_one] using σ.trace_one
  ext ⟨x,m⟩ ⟨y,n⟩
  fin_cases m
  fin_cases n
  change ρ.matrix x y * σ.matrix 0 0 = ρ.matrix x y
  rw [hs, mul_one]

/-- An arbitrary AG gate on A times the OLD one-dimensional M compresses
to an arbitrary A operator. This is not limited to nondemolition controls. -/
theorem full_AG_dictionary (T : CMatrix (Qubit × Fin 1) (Qubit × Fin 1)) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix
      (agLayout (M := Fin 1)) (agLayout (M := Fin 1)) =
    lift ((T.submatrix singleLayout.symm singleLayout.symm) ⊗ₖ
      (1 : CMatrix Qubit Qubit)) := by
  delta agLayout
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  fin_cases m
  fin_cases n
  simp [lift,wholeLayout,singleLayout,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,mul_comm]

theorem full_BG_dictionary (T : CMatrix (Qubit × Fin 1) (Qubit × Fin 1)) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ T).submatrix
      (bgLayout (M := Fin 1)) (bgLayout (M := Fin 1)) =
    lift ((1 : CMatrix Qubit Qubit) ⊗ₖ
      (T.submatrix singleLayout.symm singleLayout.symm)) := by
  ext ⟨⟨a,b⟩,m⟩ ⟨⟨c,d⟩,n⟩
  fin_cases m
  fin_cases n
  rfl

theorem compress_valid (T : CMatrix (Qubit × Fin 1) (Qubit × Fin 1)) (hT : IsEncoding T) :
    IsEncoding (T.submatrix singleLayout.symm singleLayout.symm) := by
  change (T.submatrix singleLayout.symm singleLayout.symm)ᴴ *
    T.submatrix singleLayout.symm singleLayout.symm = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    show Tᴴ*T=1 from hT,Matrix.submatrix_one_equiv]

/-- The same original Tier3 coherent branch family on fixed M=Fin1. -/
def scalarPhase : Path → CMatrix (Fin 1) (Fin 1) :=
  ControlledSchur.phased phaseSign (fun _ => 1)

theorem scalarPhase_valid : ∀ x, IsEncoding (scalarPhase x) :=
  ControlledSchur.phased_isometry _ _ phaseSign_unit (fun _ => by
    change (1 : CMatrix (Fin 1) (Fin 1))ᴴ * 1 = 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul])

theorem same_original_CZ_output (σ₀ : Density (Fin 1)) (σ : Density Qubit) :
    (ControlledSchur.dilationDensity σ₀ scalarPhase scalarPhase_valid Classification.productInput).matrix =
      (phaseOutput σ).matrix := by
  change partialTraceRight (ControlledSchur.controlled scalarPhase *
    (Classification.productInput.matrix ⊗ₖ σ₀.matrix) *
    (ControlledSchur.controlled scalarPhase)ᴴ) = _
  rw [ControlledSchur.partial_trace_schur,phase_output_matrix]
  ext x y
  change ControlledSchur.gram σ₀.matrix scalarPhase x y * Classification.productInput.matrix x y = _
  rw [scalarPhase,ControlledSchur.gram_phased,Classification.productInput_matrix]
  delta ControlledSchur.gram
  simp [σ₀.trace_one]

/-- The obstruction is returned to the exact original product preparation
and right partial trace on fixed M=Fin1. Any claimed all-input CZ return
would in particular contradict this original plus-product readout. -/
theorem no_scalar_original_channel_return (w : List ScalarLetter)
    (hw : ∀ l ∈ w, ScalarLegal l) (σ₀ : Density (Fin 1)) (σ : Density Qubit) :
    partialTraceRight (lift (scalarMatrix w) *
      (Classification.productInput.matrix ⊗ₖ σ₀.matrix) * (lift (scalarMatrix w))ᴴ) ≠
      (phaseOutput σ).matrix := by
  have hinit : Classification.productInput.matrix ⊗ₖ σ₀.matrix =
      lift Classification.productInput.matrix := scalar_initial Classification.productInput σ₀
  rw [hinit,lift_adjoint,← lift_mul,← lift_mul,trace_lift]
  exact scalar_cannot_make_CZ_state w hw σ

theorem no_scalar_exact_original_dilation (w : List ScalarLetter)
    (hw : ∀ l ∈ w, ScalarLegal l) (σ₀ : Density (Fin 1)) :
    partialTraceRight (lift (scalarMatrix w) *
      (Classification.productInput.matrix ⊗ₖ σ₀.matrix) * (lift (scalarMatrix w))ᴴ) ≠
    (ControlledSchur.dilationDensity σ₀ scalarPhase scalarPhase_valid Classification.productInput).matrix := by
  rw [same_original_CZ_output σ₀ Classification.mixedEnvironment]
  exact no_scalar_original_channel_return w hw σ₀ Classification.mixedEnvironment

end SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction
end

#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.scalar_word_product
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.scalar_product_output
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.scalar_cannot_make_CZ_state
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.lift_mul
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.trace_lift
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.scalar_initial
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.full_AG_dictionary
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.full_BG_dictionary
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.compress_valid
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.same_original_CZ_output
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.no_scalar_original_channel_return
#print axioms SixBirdsQGGR.Mediation.FixedMediatorWords.ScalarMediatorObstruction.no_scalar_exact_original_dilation
