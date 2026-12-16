import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.Semantics
import SixBirdsQGGR.Dynamics.TrackBFullMatrixParents
import SixBirdsQGGR.Process.Parents

/-! P6137 SOURCE ONLY. One original all-negative row has an actual compatible
lawful zero-coupling candidate in the unchanged ConcreteSemantics universe and
refinementFamily. This is not full V.ROWS, semantic coverage or adequacy.
The intended raw semantics imports remain ROOT-owned and unaccepted inputs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
open MeasureTheory

namespace SixBirdsQGGR.Verdict.OriginalNullWitness
open Process Mediation Packages ConcreteSemantics

def layout : Fin 2 ≃ Qubit × Fin 1 where
  toFun i := (i,0)
  invFun x := x.1
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨i,j⟩; have h : j=0 := Subsingleton.elim _ _; subst j; rfl

def alphabet : ProcessEmbedding.NativeAlphabet (Fin 2) (Fin 2) where
  lab c := if c=0 then .a else .b
  operation _ := 1
  unitary _ := by simp [IsEncoding]

def core : FrozenCarrier.Theory where
  mediatorSize := 2
  mediator_positive := by norm_num
  primitiveCount := 2
  alphabet := alphabet
  word := [0,1]
  direct := none
  order := .shared 1 layout
  background := .classical

def halfMediator : Density Qubit := Parents.diagonalMix (1/2) (by norm_num) (by norm_num)
def mixedA : Density Qubit := Density.mix (1/2) (by norm_num) (by norm_num)
  (Density.basis 0) (Density.basis 1)
def matter : Density Classification.Path := mixedA.tensor (Density.basis 0)
def point : FrozenCarrier.Preparation core :=
  ⟨matter,halfMediator,Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩

def primitive : LocalPrimitive := ⟨1,by simp [IsEncoding]⟩
def eventPoint (c : Qubit) (e : Event) : Point :=
  let early : ℝ := if c=0 then 0 else 1
  let late : ℝ := if c=0 then 1 else 0
  match e with
  | .a1 => (early,fun i => if i=0 then -10 else 0)
  | .b1 => (late,fun i => if i=0 then -10 else 0)
  | .a2 => (early,fun i => if i=0 then 10 else 0)
  | .b2 => (late,fun i => if i=0 then 10 else 0)
  | .c1 => (2,fun i => if i=0 then -10 else 0)
  | .c2 => (2,fun i => if i=0 then 10 else 0)
  | .d => (2,fun _ => 0)

def temporal : TemporalSource where
  a1 := primitive
  b1 := primitive
  a2 := primitive
  b2 := primitive
  operation := 1
  legal := by simp [IsEncoding]
  events := eventPoint
  choiceX _ := 1/2
  choiceY _ := 1/2
  jointChoices _ _ := 1/4
  jointChoicesGivenSource _ _ _ := 1/4
  localizationRadius _ _ := 0

def force : ForceSource := ⟨0,1,1,1,fun _ => 0,1⟩
def spectral : SpectralSource := ⟨.otherNoise,1,1,0,fun _ _ => 0,
  fun _ _ => 0,fun _ _ _ => 0⟩
/-- A fixed genuine bipartite projector, independently chosen before coupling
or row evaluation. Its nonlocality survives when its exponential is identity. -/
def generatorMatrix : CMatrix (Qubit × Fin 2) (Qubit × Fin 2) :=
  Matrix.diagonal (fun x => if x=(0,0) then 1 else 0)

def model : Model where
  core := core
  point := point
  domain := ⟨none,none,none,true⟩
  referenceMediator := halfMediator
  temporal := temporal
  temporalWord := []
  force := force
  spectral := spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator _ := generatorMatrix
  gravityCode _ := true
  duration _ := 1
  contextCount := 0
  contexts := Fin.elim0
  menu := []
  capacity := 1

def row (kappa : Comparator) : Row := ⟨.neg,.seqAGBG,.neg,.neg,.neg,kappa⟩

theorem global_operation_identity (c : Fin 2) :
    ProcessEmbedding.globalOperation alphabet c=1 := by
  ext ⟨⟨a,b⟩,g⟩ ⟨⟨i,j⟩,h⟩
  fin_cases c
  · change ((if b=j then (1:ℂ) else 0)*(if (a,g)=(i,h) then 1 else 0))=
      if ((a,b),g)=((i,j),h) then 1 else 0
    by_cases hai : a=i <;> by_cases hbj : b=j <;> by_cases hgh : g=h <;>
      simp [Prod.mk.injEq,hai,hbj,hgh]
  · change ((if a=i then (1:ℂ) else 0)*(if (b,g)=(j,h) then 1 else 0))=
      if ((a,b),g)=((i,j),h) then 1 else 0
    by_cases hai : a=i <;> by_cases hbj : b=j <;> by_cases hgh : g=h <;>
      simp [Prod.mk.injEq,hai,hbj,hgh]

theorem native_circuit_identity : ProcessEmbedding.circuit alphabet core.word=1 := by
  change (1*ProcessEmbedding.globalOperation alphabet 1)*
    ProcessEmbedding.globalOperation alphabet 0=1
  rw [global_operation_identity,global_operation_identity]
  simp

theorem native_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).matrix=p.matter.matrix ⊗ₖ p.mediator.matrix := by
  let U : CMatrix (Classification.Path × Fin 2) (Classification.Path × Fin 2) :=
    ProcessEmbedding.circuit alphabet core.word
  let X : CMatrix (Classification.Path × Fin 2) (Classification.Path × Fin 2) :=
    p.matter.matrix ⊗ₖ (p.mediator.matrix : CMatrix (Fin 2) (Fin 2))
  change U*X*Uᴴ=X
  have hU : U=1 := native_circuit_identity
  rw [hU]
  simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]

theorem control_matrix (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.orderControl core p).matrix=p.mediator.matrix := by
  ext i j
  change (∑ k : Fin 1, p.mediator.matrix i j)=p.mediator.matrix i j
  simp

theorem matter_marginal (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.nativeOutput core p).marginalRight.matrix=p.matter.matrix := by
  change partialTraceRight (FrozenCarrier.nativeOutput core p).matrix=_
  rw [native_matrix]
  ext i j
  simp only [partialTraceRight,Matrix.kroneckerMap_apply,← Finset.mul_sum]
  rw [show (∑ b, p.mediator.matrix b b)=1 from p.mediator.trace_one,mul_one]

theorem mediator_marginal (p : FrozenCarrier.Preparation core) :
    (FrozenCarrier.mediatorOutput core p).matrix=p.mediator.matrix := by
  change partialTraceRight ((FrozenCarrier.nativeOutput core p).matrix.submatrix
    (Equiv.prodComm Classification.Path (Fin 2)).symm
    (Equiv.prodComm Classification.Path (Fin 2)).symm)=_
  rw [native_matrix]
  ext i j
  change (∑ b : Classification.Path, p.matter.matrix b b*p.mediator.matrix i j)=p.mediator.matrix i j
  rw [← Finset.sum_mul,
    show (∑ b : Classification.Path, p.matter.matrix b b)=1 from p.matter.trace_one,one_mul]

theorem half_diagonal (c : Qubit) : halfMediator.matrix c c=(1/2 : ℂ) := by
  rw [halfMediator,Parents.diagonalMix_diag]
  split_ifs <;> norm_num

theorem half_offdiagonal (i j : Qubit) (h : i≠j) : halfMediator.matrix i j=0 := by
  simp [halfMediator,Parents.diagonalMix,Density.mix,sectorDensity,Matrix.diagonal_apply,h]

theorem allowed_iff (p : FrozenCarrier.Preparation core) :
    allowed model p ↔ (∀ i j, i≠j → p.mediator.matrix i j=0) ∧
      ∀ c, 0 < (p.mediator.matrix c c).re := by
  change (True ∧ True ∧ True ∧ (∀ i j, i≠j → p.mediator.matrix i j=0) ∧
    (true=true → ∀ c, 0 < ((FrozenCarrier.orderControl core
      {point with mediator := p.mediator}).matrix c c).re)) ↔ _
  rw [control_matrix]
  simp only [true_and,true_implies]
  rfl

theorem point_allowed : allowed model point := by
  apply (allowed_iff point).mpr
  refine ⟨half_offdiagonal,?_⟩
  intro c
  change 0 < (halfMediator.matrix c c).re
  rw [half_diagonal]
  norm_num

theorem generator_hermitian : generatorMatrix.IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  split_ifs <;> simp

theorem generator_nonlocal : ¬ ∃ A G,
    generatorMatrix=A ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))+
      (1 : CMatrix Qubit Qubit) ⊗ₖ G := by
  rintro ⟨A,G,h⟩
  have h00 := congrArg (fun X : CMatrix (Qubit × Fin 2) (Qubit × Fin 2) => (X (0,0) (0,0)).re) h
  have h01 := congrArg (fun X : CMatrix (Qubit × Fin 2) (Qubit × Fin 2) => (X (0,1) (0,1)).re) h
  have h10 := congrArg (fun X : CMatrix (Qubit × Fin 2) (Qubit × Fin 2) => (X (1,0) (1,0)).re) h
  have h11 := congrArg (fun X : CMatrix (Qubit × Fin 2) (Qubit × Fin 2) => (X (1,1) (1,1)).re) h
  norm_num [generatorMatrix,Matrix.diagonal_apply,Matrix.kroneckerMap_apply] at h00 h01 h10 h11
  linarith

theorem actual_generator_law : GeneratorLaw model := by
  intro c
  refine ⟨generator_hermitian,show (0:ℝ) ≤ 1 from zero_le_one,?_,?_⟩
  · intro _
    change (1 : CMatrix (Qubit × Fin 2) (Qubit × Fin 2))=
      NormedSpace.exp ((-Complex.I*((0:ℂ)*1)) • generatorMatrix)
    simp only [zero_mul,mul_zero,zero_smul,NormedSpace.exp_zero]
  · intro h
    cases h

theorem mediated_design : MediatedDesign model := by
  refine ⟨rfl,⟨(0:Fin 2),rfl,rfl,generator_nonlocal⟩,
    ⟨(1:Fin 2),?_,rfl,generator_nonlocal⟩⟩
  change alphabet.lab (1:Fin 2)=.b
  rfl

theorem within_original_family : refinementFamily.Within model := by
  refine ⟨mediated_design,?_⟩
  change (6:ℕ) ≤ 32768
  norm_num

theorem actual_zych_law : ZychPrimitiveLaw temporal := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hb : orderBranch temporal=(fun _ : Qubit => (1 : CMatrix Classification.Path Classification.Path)) := by
      funext c
      change (if c=0 then
        ((1 : CMatrix Qubit Qubit)*1) ⊗ₖ ((1 : CMatrix Qubit Qubit)*1)
        else ((1 : CMatrix Qubit Qubit)*1) ⊗ₖ ((1 : CMatrix Qubit Qubit)*1))=1
      simp only [Matrix.one_mul,Matrix.one_kronecker_one,ite_self]
    change (1 : CMatrix (Qubit × Classification.Path) (Qubit × Classification.Path))=
      ControlledSchur.controlled (orderBranch temporal)
    rw [hb]
    ext ⟨c,x⟩ ⟨d,y⟩
    change (if (c,x)=(d,y) then (1:ℂ) else 0)=
      if c=d then (if x=y then 1 else 0) else 0
    by_cases hcd : c=d <;> by_cases hxy : x=y <;> simp [Prod.mk.injEq,hcd,hxy]
  · intro x; change 0 < (1/2:ℝ); norm_num
  · change (∑ x : Qubit, (1/2:ℝ))=1; norm_num [Fin.sum_univ_two]
  · intro x; change 0 < (1/2:ℝ); norm_num
  · change (∑ x : Qubit, (1/2:ℝ))=1; norm_num [Fin.sum_univ_two]
  · intro x y; change (1/4:ℝ)=(1/2)*(1/2); norm_num
  · intro seed x y; rfl
  · intro c e; rfl
  · intro c
    dsimp only [temporal,CausalBefore]
    fin_cases c <;> norm_num [eventPoint,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]
  · intro c e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    dsimp only [temporal,CausalBefore]
    rcases he with rfl|rfl <;> fin_cases c <;>
      norm_num [eventPoint,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]
  · intro c e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    dsimp only [temporal,CausalBefore]
    rcases he with rfl|rfl <;> fin_cases c <;>
      norm_num [eventPoint,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]
  · intro c
    dsimp only [temporal,Spacelike]
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> fin_cases c <;>
        norm_num [eventPoint,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]
    · norm_num [eventPoint,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]
    · norm_num [eventPoint,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]
    · norm_num [eventPoint,Fin.sum_univ_three,show (2:Fin 3) ≠ 0 by decide]

theorem shared_temporal_attachment : SharedWordLaw model := by
  refine ⟨1,layout,rfl,?_⟩
  change (1 : CMatrix (Classification.Path × Fin 2) (Classification.Path × Fin 2))=
    ((1 : CMatrix (Qubit × Classification.Path) (Qubit × Classification.Path)) ⊗ₖ
      (1 : CMatrix (Fin 1) (Fin 1))).submatrix (sharedLayout model layout) (sharedLayout model layout)
  rw [Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]

theorem actual_newton_law : NewtonSourceLaw force := by
  change 0 ≤ (0:ℝ) ∧ 0 < (1:ℝ) ∧ 0 < (1:ℝ) ∧ 0 < (1:ℝ) ∧ 0 < (1:ℝ) ∧
    (∀ r : ℝ, 0 < r → 0 = -0*1*1/r)
  norm_num

theorem force_derivative : HasDerivAt force.potential 0 force.separation :=
  hasDerivAt_const _ _

theorem force_signal_zero : forceSignal model=0 := by
  change |deriv force.potential force.separation|/(1:ℝ)=0
  rw [force_derivative.deriv]
  norm_num

theorem zero_covariance : covariance spectral=(fun _ => 0) := by
  funext t
  change (∫ u, ∫ v, ((0:ℝ)+0)*(0+0) ∂seeds ∂seeds)=0
  simp
theorem zero_deltaD : deltaD spectral=(fun _ => 0) := by
  funext t
  change (∫ u, (0:ℝ)*0 ∂seeds)/(1:ℝ)^2=0
  simp
theorem zero_deltaN : deltaN spectral=(fun _ => 0) := by
  funext t
  change (∫ u, (0:ℝ)*0 ∂seeds)/(1:ℝ)^2=0
  simp

theorem fourier_zero (omega : ℝ) : ConcreteSemantics.fourier (fun _ => 0) omega=0 := by
  have hr : fourierRegularized (fun _ => 0) omega=(fun _ : ℝ => (0:ℂ)) := by
    funext eta
    change (∫ t : ℝ, Complex.exp (Complex.I*(omega*t))*(Real.exp (-eta*|t|)*(0:ℝ)))=0
    simp
  change limUnder (nhdsWithin (0:ℝ) (Set.Ioi 0)) (fourierRegularized (fun _ => 0) omega)=0
  rw [hr]
  exact (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (0:ℂ))
    (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0)).limUnder_eq

theorem zero_fourier_admissible (omega : ℝ) :
    FourierAdmissible (fun _ => 0) omega := by
  constructor
  · intro eta heta
    change Integrable (fun t : ℝ => Complex.exp (Complex.I*(omega*t))*(Real.exp (-eta*|t|)*(0:ℝ)))
    simpa only [mul_zero,Complex.ofReal_zero,mul_zero] using
      (integrable_zero ℝ ℂ volume)
  · rw [fourier_zero]
    have hr : fourierRegularized (fun _ => 0) omega=(fun _ : ℝ => (0:ℂ)) := by
      funext eta
      change (∫ t : ℝ, Complex.exp (Complex.I*(omega*t))*(Real.exp (-eta*|t|)*(0:ℝ)))=0
      simp
    rw [hr]
    exact tendsto_const_nhds

theorem actual_spectral_law : SpectralLaw spectral := by
  refine ⟨by norm_num [spectral],by norm_num [spectral],trivial,?_,?_,?_,?_⟩
  · intro t
    change (∫ u, (0:ℝ) ∂seeds)=0 ∧ (∫ v, (0:ℝ) ∂seeds)=0
    simp
  · intro u v t
    change (1:ℝ)*deriv (deriv (fun _ : ℝ => 0)) t=0+0
    simp
  · intro t
    rw [zero_covariance,zero_deltaD,zero_deltaN]
    simp
  · intro omega homega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [zero_covariance] using zero_fourier_admissible omega
    · simpa only [zero_deltaD] using zero_fourier_admissible omega
    · simpa only [zero_deltaN] using zero_fourier_admissible omega
    · change (ConcreteSemantics.fourier (covariance spectral) omega).re/((1:ℝ)^2*1^2*omega^4)=
        ((ConcreteSemantics.fourier (deltaD spectral) omega).re+
          (ConcreteSemantics.fourier (deltaN spectral) omega).re)/((1:ℝ)^2*omega^4)
      rw [zero_covariance,zero_deltaD,zero_deltaN,fourier_zero]
      norm_num
    · change (ConcreteSemantics.fourier (deltaD spectral) omega).re/((1:ℝ)^2*omega^4)=
        (ConcreteSemantics.fourier (deltaD spectral) omega).re/((1:ℝ)^2*omega^4)
      rfl
    · change (ConcreteSemantics.fourier (deltaN spectral) omega).re/((1:ℝ)^2*omega^4)=
        (ConcreteSemantics.fourier (deltaN spectral) omega).re/((1:ℝ)^2*omega^4)
      rfl
    · change (ConcreteSemantics.fourier (covariance spectral) omega).re/((1:ℝ)^2*1^2*omega^4)=
        (ConcreteSemantics.fourier (deltaD spectral) omega).re/((1:ℝ)^2*omega^4)+
        (ConcreteSemantics.fourier (deltaN spectral) omega).re/((1:ℝ)^2*omega^4)
      rw [zero_covariance,zero_deltaD,zero_deltaN,fourier_zero]
      norm_num
    · change 0 ≤ (ConcreteSemantics.fourier (deltaD spectral) omega).re/((1:ℝ)^2*omega^4)
      rw [zero_deltaD,fourier_zero]
      norm_num
    · change 0 ≤ (ConcreteSemantics.fourier (deltaN spectral) omega).re/((1:ℝ)^2*omega^4)
      rw [zero_deltaN,fourier_zero]
      norm_num
    · change 0 ≤ (ConcreteSemantics.fourier (covariance spectral) omega).re/((1:ℝ)^2*1^2*omega^4)
      rw [zero_covariance,fourier_zero]
      norm_num

theorem actual_hybrid_coupling : HybridCouplingLaw model := ⟨rfl,rfl,trivial⟩
theorem spectral_signal_zero (omega : ℝ) : predictedPSD spectral omega=0 := by
  change (ConcreteSemantics.fourier (covariance spectral) omega).re/((1:ℝ)^2*1^2*omega^4)=0
  rw [zero_covariance,fourier_zero]
  simp

theorem actual_point_separable : Classification.SeparableMatrix point.matter.matrix :=
  Classification.product_density_separable mixedA (Density.basis 0)

theorem negativity_signal_zero : entanglementSignal model=0 := by
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput core point).marginalRight.matrix)=0
  rw [matter_marginal]
  have hp := Classification.separable_partialTranspose_positive _ actual_point_separable
  have ht : Matrix.trace (Classification.partialTranspose point.matter.matrix)=1 :=
    point.matter.trace_one
  rw [negativity_eq_sum_negative _ hp.isHermitian ht]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_left (neg_nonpos.mpr (hp.eigenvalues_nonneg i))

theorem temporal_density_matrix : (temporalDensity model point).matrix=
    halfMediator.matrix ⊗ₖ matter.matrix := by
  change (1 : CMatrix (Qubit × Classification.Path) (Qubit × Classification.Path))*
    ((FrozenCarrier.orderControl core point).matrix ⊗ₖ matter.matrix)*1ᴴ=_
  rw [control_matrix]
  change (1 : CMatrix (Qubit × Classification.Path) (Qubit × Classification.Path))*
    (halfMediator.matrix ⊗ₖ matter.matrix)*1ᴴ=_
  simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]

/- P6162 SOURCE ONLY. Insert in the existing OriginalNullWitness namespace,
immediately after temporal_density_matrix. Replace the old selected/mass block.
No import of OriginalNullWitness and no state/statement/budget changes. -/

/-- Local leverage law consumed below: tensor conjugation then the literal
first-factor trace. Matter R stays an arbitrary complex matrix throughout. -/
private theorem selected_product_trace
    (P S : CMatrix Qubit Qubit)
    (R : CMatrix Classification.Path Classification.Path) :
    partialTraceRight
      ((((P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)) * (S ⊗ₖ R) *
        (P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Qubit Classification.Path).symm
        (Equiv.prodComm Qubit Classification.Path).symm)=
      Matrix.trace (P*S*Pᴴ) • R := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  ext i j
  change (∑ z : Qubit, (P*S*Pᴴ) z z * R i j)=Matrix.trace (P*S*Pᴴ)*R i j
  exact (Finset.sum_mul _ _ _).symm

/-- Only the actual two-dimensional order scalar is evaluated. Literal change
exposes the same plus/minus projectors without creating imported equation rules.
The established half-density entries are used; no Density.mix is expanded. -/
private theorem order_half_selected_trace (z : Qubit) :
    Matrix.trace (TemporalTest.orderProjector z * halfMediator.matrix *
      (TemporalTest.orderProjector z)ᴴ)=(1/2 : ℂ) := by
  fin_cases z
  · change Matrix.trace ((Matrix.of (fun _ _ : Qubit => (1/2 : ℂ)))*halfMediator.matrix*
      (Matrix.of (fun _ _ : Qubit => (1/2 : ℂ)))ᴴ)=(1/2 : ℂ)
    norm_num [Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,half_diagonal,half_offdiagonal]
  · change Matrix.trace (((1 : CMatrix Qubit Qubit)-(Matrix.of (fun _ _ : Qubit => (1/2 : ℂ))))*
      halfMediator.matrix*((1 : CMatrix Qubit Qubit)-(Matrix.of (fun _ _ : Qubit => (1/2 : ℂ))))ᴴ)=
        (1/2 : ℂ)
    norm_num [Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.sub_apply,Matrix.one_apply,Fin.sum_univ_two,half_diagonal,half_offdiagonal]

theorem temporal_selected_matrix (z : Qubit) : temporalSelected model point z=
    (1/2 : ℝ) • matter.matrix := by
  change partialTraceRight
    ((((TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))*
      (temporalDensity model point).matrix*
      (TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Qubit Classification.Path).symm
        (Equiv.prodComm Qubit Classification.Path).symm)=_
  rw [temporal_density_matrix,selected_product_trace,order_half_selected_trace]
  ext i j
  norm_num [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]

theorem actual_bell_mass (z : Qubit) : bellMass model point z=1/2 := by
  change (Matrix.trace (temporalSelected model point z)).re=1/2
  rw [temporal_selected_matrix,Matrix.trace_smul,matter.trace_one]
  norm_num

/- P6162 SOURCE ONLY. Optional exact replacement of actual_bell_score after
the SelectedAndMass block. No imported TemporalTest definition is put in a
simp set. The actual square-root coefficient is retained symbolically. -/

theorem actual_bell_score (z : Qubit) : bellScore model point z=0 := by
  have hA : mixedA.matrix=(1/2 : ℂ) • (1 : CMatrix Qubit Qubit) := by
    change (1/2 : ℝ) • (Density.basis (0 : Qubit)).matrix+
      (1-1/2 : ℝ) • (Density.basis (1 : Qubit)).matrix=_
    rw [Density.basis_matrix,Density.basis_matrix]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.single_apply,Matrix.smul_apply,Matrix.one_apply,Complex.real_smul,smul_eq_mul]
  have hy : Matrix.trace TemporalTest.y=0 := by
    change Matrix.trace (fun i j : Qubit =>
      if i=j then (0 : ℂ) else if i=0 then -Complex.I else Complex.I)=0
    norm_num [Matrix.trace,Fin.sum_univ_two]
  have hz : Matrix.trace TemporalTest.z=0 := by
    change Matrix.trace (fun i j : Qubit =>
      if i=j then (if i=0 then (1 : ℂ) else -1) else 0)=0
    norm_num [Matrix.trace,Fin.sum_univ_two]
  have htrace : Matrix.trace (TemporalTest.chshOperator*matter.matrix)=0 := by
    change Matrix.trace
      (((((Real.sqrt 2 : ℂ)⁻¹) • (TemporalTest.y-TemporalTest.z)) ⊗ₖ TemporalTest.y+
        (((Real.sqrt 2 : ℂ)⁻¹) • (TemporalTest.y-TemporalTest.z)) ⊗ₖ TemporalTest.z+
        (((Real.sqrt 2 : ℂ)⁻¹) • (TemporalTest.y+TemporalTest.z)) ⊗ₖ TemporalTest.y-
        (((Real.sqrt 2 : ℂ)⁻¹) • (TemporalTest.y+TemporalTest.z)) ⊗ₖ TemporalTest.z)*
        (mixedA.matrix ⊗ₖ (Density.basis (0 : Qubit)).matrix))=0
    rw [hA]
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.trace_add,Matrix.trace_sub,
      ← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Matrix.mul_smul,Matrix.mul_one,
      Matrix.trace_smul,hy,hz,sub_self,zero_add,smul_zero,zero_mul,add_zero,sub_zero]
  change (Matrix.trace (TemporalTest.chshOperator*temporalSelected model point z)).re /
    (Matrix.trace (temporalSelected model point z)).re=0
  rw [temporal_selected_matrix]
  have hnum : Matrix.trace (TemporalTest.chshOperator*((1/2 : ℝ) • matter.matrix))=0 := by
    rw [Matrix.mul_smul,Matrix.trace_smul,htrace,smul_zero]
  rw [hnum]
  simp only [Complex.zero_re,zero_div]


theorem actual_temporal_negative : temporalCompatible .neg model := by
  refine ⟨⟨0,?_⟩,?_⟩
  · change (1/100:ℝ) ≤ bellMass model point 0
    rw [actual_bell_mass]
    norm_num
  · intro z hz
    change |bellScore model point z|+(1/100:ℝ) ≤ 2
    rw [actual_bell_score]
    norm_num

theorem actual_observation (kappa : Comparator) : ObsCompatible model (row kappa) := by
  refine ⟨?_,?_,actual_temporal_negative,?_⟩
  · change forceSignal model+(1/1000:ℝ) ≤ 1/40
    rw [force_signal_zero]
    norm_num
  · change entanglementSignal model+(1/1000:ℝ) ≤ 1/100
    rw [negativity_signal_zero]
    norm_num
  · change predictedPSD spectral 100+(1/100:ℝ)*(1/(10:ℝ)^23)^2 ≤ (1/(10:ℝ)^23)^2
    rw [spectral_signal_zero]
    norm_num

theorem source_hypotheses (kappa : Comparator) : SourceHypotheses (row kappa) model := by
  refine ⟨⟨rfl,fun _ => actual_point_separable⟩,actual_newton_law,actual_generator_law,
    fun _ => ⟨actual_zych_law,shared_temporal_attachment,actual_point_separable⟩,
    fun _ => ⟨actual_spectral_law,actual_hybrid_coupling⟩⟩

/-- This candidate's literal guard is earned as well; no claim that every
compatible model in the row has its guards checked is made. -/
theorem actual_guard (kappa : Comparator) : GuardLaw (row kappa) model :=
  ⟨⟨0,force_derivative⟩,fun _ => ⟨actual_zych_law,shared_temporal_attachment⟩,
    fun _ => ⟨actual_spectral_law,actual_hybrid_coupling⟩,model,within_original_family⟩

theorem operational_closure : OperationalClosure model := by
  intro c X h a b
  exact StarSubalgebra.mem_top

theorem admitted_model (kappa : Comparator) : admitted (row kappa) model := by
  refine ⟨⟨⟨rfl,?_⟩,?_⟩,point_allowed,operational_closure,?_⟩
  · intro c X hp hc
    rw [show ProcessEmbedding.globalOperation model.core.alphabet c=1 from global_operation_identity c]
    simpa using hc
  · intro i j m n h
    change point.matter.matrix i j*halfMediator.matrix m n=0
    rw [half_offdiagonal m n h,mul_zero]
  · intro q hq
    cases hq

/-! Full variable preparation regime: arbitrary matter density and normalized
complex target, and every positive diagonal classical mediator density. -/
def resetA (p : Preparation model) : Preparation model :=
  ⟨{p.val with mediator := halfMediator},(allowed_iff _).mpr
    ⟨half_offdiagonal,fun c => by rw [half_diagonal]; norm_num⟩⟩
def resetB (p : Preparation model) : Preparation model :=
  ⟨{p.val with
      matter := (FrozenCarrier.referencePreparation core).matter
      target := (FrozenCarrier.referencePreparation core).target
      target_normalized := (FrozenCarrier.referencePreparation core).target_normalized},
    (allowed_iff _).mpr ((allowed_iff p.val).mp p.property)⟩

theorem quantum_actual (p : Preparation model) : quantum model (actualState model p)=
    (p.val.matter.matrix,(fun c => branch p.val.target c),deltaD spectral) := by
  change ((FrozenCarrier.nativeOutput core p.val).marginalRight.matrix,
    conditionalComb (FrozenCarrier.orderProcess core p.val),deltaD spectral)=_
  rw [matter_marginal]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext c
      change conditionalComb (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix) c=_
      rw [control_matrix]
      apply conditionalComb_switch_nonzero _ p.val.target_normalized
      have hpos := ((allowed_iff p.val).mp p.property).2 c
      intro hz
      rw [hz] at hpos
      exact (lt_irrefl 0) hpos
    · rfl

theorem geometry_actual (p : Preparation model) : geometry model (actualState model p)=
    ((Sum.inl (fun i => (p.val.mediator.matrix i i).re) : FrozenCarrier.GravityValue.{0} core),
      (fun c => p.val.mediator.matrix c c),force.potential,deltaN spectral) := by
  apply Prod.ext
  · change Sum.inl (fun i => ((FrozenCarrier.mediatorOutput core p.val).matrix i i).re)=_
    rw [mediator_marginal]
  · apply Prod.ext
    · funext c
      change sectorWeight (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix) c=_
      rw [control_matrix,sectorWeight_switch _ p.val.target_normalized]
    · rfl

theorem order_dephased (p : Preparation model) :
    dephase (FrozenCarrier.orderProcess core p.val)=FrozenCarrier.orderProcess core p.val := by
  change dephase (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix)=
    switch p.val.target (FrozenCarrier.orderControl core p.val).matrix
  rw [control_matrix,dephase_switch]
  change switch p.val.target (diagonalControl p.val.mediator.matrix)=
    switch p.val.target p.val.mediator.matrix
  congr 1
  ext i j
  by_cases h : i=j
  · subst j; simp [diagonalControl]
  · simp [diagonalControl,Matrix.diagonal_apply,h,
      ((allowed_iff p.val).mp p.property).1 i j h]

theorem order_branch_mixture (p : Preparation model) :
    FrozenCarrier.orderProcess core p.val=
      p.val.mediator.matrix (0:Qubit) (0:Qubit) • branch p.val.target 0+
      p.val.mediator.matrix (1:Qubit) (1:Qubit) • branch p.val.target 1 := by
  rw [← order_dephased p]
  change dephase (switch p.val.target (FrozenCarrier.orderControl core p.val).matrix)=_
  rw [control_matrix,dephase_branch_decomposition]
  rfl

theorem joint_eq_of_parents (p q : Preparation model)
    (hq : quantum model (actualState model p)=quantum model (actualState model q))
    (hg : geometry model (actualState model p)=geometry model (actualState model q)) :
    actualState model p=actualState model q := by
  rw [quantum_actual,quantum_actual] at hq
  rw [geometry_actual,geometry_actual] at hg
  have hrho := congrArg Prod.fst hq
  change p.val.matter.matrix=q.val.matter.matrix at hrho
  have hbranch := congrArg (fun x : QValue => x.2.1) hq
  change (fun c => branch p.val.target c)=(fun c => branch q.val.target c) at hbranch
  have hdiag := congrArg (fun x : GValue model => x.2.1) hg
  have hmed : p.val.mediator.matrix=q.val.mediator.matrix := by
    ext i j
    by_cases h : i=j
    · subst j; exact congrFun hdiag i
    · rw [((allowed_iff p.val).mp p.property).1 i j h,
        ((allowed_iff q.val).mp q.property).1 i j h]
  apply Subtype.ext
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput core p.val).matrix=
      (FrozenCarrier.nativeOutput core q.val).matrix
    rw [native_matrix,native_matrix,hrho,hmed]
  · change FrozenCarrier.orderProcess core p.val=FrozenCarrier.orderProcess core q.val
    rw [order_branch_mixture p,order_branch_mixture q,hmed,
      congrFun hbranch 0,congrFun hbranch 1]

def preparationOf (j : State model) : Preparation model := Classical.choose j.property
theorem preparationOf_return (j : State model) : actualState model (preparationOf j)=j :=
  Subtype.ext (Classical.choose_spec j.property)

theorem parents_injective (j k : State model)
    (hq : quantum model j=quantum model k) (hg : geometry model j=geometry model k) : j=k := by
  rw [← preparationOf_return j,← preparationOf_return k] at hq hg ⊢
  exact joint_eq_of_parents _ _ hq hg

theorem formedA_same_geometry (j k : State model) (hj : j∈formedA model)
    (hk : k∈formedA model) : geometry model j=geometry model k := by
  obtain ⟨p,hp,rfl⟩ := hj
  obtain ⟨q,hq,rfl⟩ := hk
  rw [geometry_actual,geometry_actual]
  change p.val.mediator=halfMediator at hp
  change q.val.mediator=halfMediator at hq
  rw [hp,hq]

theorem formedB_same_quantum (j k : State model) (hj : j∈formedB model)
    (hk : k∈formedB model) : quantum model j=quantum model k := by
  obtain ⟨p,hp,ht,_hdiag,rfl⟩ := hj
  obtain ⟨q,hq,hu,_kdiag,rfl⟩ := hk
  rw [quantum_actual,quantum_actual,hp,hq,ht,hu]

theorem resetA_retains (p : Preparation model) :
    quantum model (actualState model (resetA p))=quantum model (actualState model p) := by
  rw [quantum_actual,quantum_actual]; rfl

theorem resetB_retains (p : Preparation model) :
    geometry model (actualState model (resetB p))=geometry model (actualState model p) := by
  rw [geometry_actual,geometry_actual]; rfl

def liftA (a : Set.range (quantum model)) : State model :=
  actualState model (resetA (preparationOf (Classical.choose a.property)))
def liftB (a : Set.range (geometry model)) : State model :=
  actualState model (resetB (preparationOf (Classical.choose a.property)))
def liftR (a : Set.range (represented model)) : State model := Classical.choose a.property

theorem liftA_section (a : Set.range (quantum model)) : quantum model (liftA a)=a.val := by
  rw [liftA,resetA_retains,preparationOf_return]
  exact Classical.choose_spec a.property

theorem liftB_section (a : Set.range (geometry model)) : geometry model (liftB a)=a.val := by
  rw [liftB,resetB_retains,preparationOf_return]
  exact Classical.choose_spec a.property

theorem liftR_section (a : Set.range (represented model)) : represented model (liftR a)=a.val :=
  Classical.choose_spec a.property

theorem liftA_formed (a : Set.range (quantum model)) : liftA a∈formedA model :=
  ⟨resetA (preparationOf (Classical.choose a.property)),rfl,rfl⟩
theorem liftB_formed (a : Set.range (geometry model)) : liftB a∈formedB model := by
  let p := resetB (preparationOf (Classical.choose a.property))
  refine ⟨p,rfl,rfl,?_,rfl⟩
  exact ((allowed_iff p.val).mp p.property).1

theorem liftA_fixes (j : State model) (hj : j∈formedA model) :
    liftA ⟨quantum model j,j,rfl⟩=j :=
  parents_injective _ _ (liftA_section _) (formedA_same_geometry _ _ (liftA_formed _) hj)
theorem liftB_fixes (j : State model) (hj : j∈formedB model) :
    liftB ⟨geometry model j,j,rfl⟩=j :=
  parents_injective _ _ (formedB_same_quantum _ _ (liftB_formed _) hj) (liftB_section _)

theorem native_CQ (p : Preparation model) :
    NativeClassicalWire.CQ (FrozenCarrier.nativeOutput core p.val).matrix := by
  rw [native_matrix]
  intro a b g h hgh
  change p.val.matter.matrix a b*p.val.mediator.matrix g h=0
  rw [((allowed_iff p.val).mp p.property).1 g h hgh,mul_zero]

theorem represented_dephased (j : State model) : dephaseObject model j.val=j.val := by
  rw [← preparationOf_return j]
  apply Prod.ext
  · exact nativeOrderPinch_fixed_CQ model _ (native_CQ (preparationOf j))
  · exact order_dephased _

theorem quantumObject_dephase (X : Object model) :
    quantumObject model (dephaseObject model X)=quantumObject model X :=
  quantumObject_dephaseObject model X

theorem geometryObject_dephase (X : Object model) :
    geometryObject model (dephaseObject model X)=geometryObject model X :=
  geometryObject_dephaseObject model X

/-- Literal package data; none of its primitive fields assumes BaseLawful,
Matching, an original label, a row report or the desired family exclusion. -/
def package : Package model where
  laws := {
    qU := represented model
    interpretA := id
    observeA := quantum model
    interpretB := id
    observeB := geometry model
    πA := quantumObject model
    πB := geometryObject model
    routeUA := dephaseObject model
    routeUB := dephaseObject model
    routeA := id
    routeB := id
    claimA := Sum.inl
    claimB := Sum.inr
    statusA := quantumAnswer
    statusB := geometryAnswer model
    statusU := claimAnswer model
    translateA := fun f => f ∘ quantum model
    translateB := fun f => f ∘ geometry model
    parentFormed := (∀ j∈formedA model,liftA ⟨quantum model j,j,rfl⟩=j) ∧
      (∀ j∈formedB model,liftB ⟨geometry model j,j,rfl⟩=j)
    rolePreserved := Function.Injective (Sum.inl : QuantumQuestion → Claim model) ∧
      Function.Injective (Sum.inr : GeometryQuestion model → Claim model) ∧
      (∀ a b, (Sum.inl a : Claim model)≠Sum.inr b)
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject model (dephaseObject model j.val)=quantum model j ∧
      geometryObject model (dephaseObject model j.val)=geometry model j }
  liftA := liftA
  liftB := liftB
  liftR := liftR
  formedA := formedA model
  formedB := formedB model
  formedR := Set.univ
  action := fun _ j => j
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Full variable matter/target and positive classical-M simplex; exact zero coupling"
  auditEntries := [6137]

theorem package_matching : Matching model package := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j
  exact (represented_dephased j).symm

theorem package_sections : package.Sections :=
  ⟨liftA_section,liftB_section,liftR_section⟩

theorem package_ER (j : State model) : package.ER j=j := by
  apply Subtype.ext
  exact liftR_section ⟨represented model j,j,rfl⟩

theorem package_formed : package.Formed :=
  ⟨liftA_fixes,liftB_fixes,fun j _ => package_ER j⟩

theorem package_exact : package.laws.Exact := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨⟨liftA_fixes,liftB_fixes⟩,
    ⟨quantumObject_dephase,geometryObject_dephase⟩,⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨Sum.inl_injective,Sum.inr_injective,by intro a b h; cases h⟩,?_⟩⟩
  intro c j
  exact ⟨quantumObject_dephase j.val,geometryObject_dephase j.val⟩

theorem package_routes : package.ProtocolRoutes := by
  constructor <;> intro j <;> exact represented_dephased j

theorem package_declared : package.Declared := by
  constructor
  · change "Full variable matter/target and positive classical-M simplex; exact zero coupling" ≠ ""
    decide
  · change ([6137]:List ℕ) ≠ []
    decide

/-- Actual full frozen BaseLawful, from its independent section/reset and
matrix-parent identities. This conclusion is not a model/input field. -/
theorem actual_base_lawful : BaseLawful model package := by
  refine ⟨package_matching,package_sections,package_formed,package_exact,
    package_routes,package_declared,?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

theorem compatible_all_negative (kappa : Comparator) : model∈B (row kappa) :=
  ⟨admitted_model kappa,source_hypotheses kappa,actual_observation kappa⟩

theorem lawful_all_negative (kappa : Comparator) : LawfulCompatible (row kappa) model :=
  ⟨compatible_all_negative kappa,package,actual_base_lawful⟩

theorem actual_null_description : NullDescription model := by
  refine ⟨rfl,⟨1,1,1,by simp [IsEncoding],by simp [IsEncoding],
    by simp [IsEncoding],?_⟩,⟨1,1,1,by simp [IsEncoding],
    by simp [IsEncoding],by simp [IsEncoding],?_⟩⟩
  · change ProcessEmbedding.circuit alphabet core.word*
      (1 : CMatrix (Classification.Path × Fin 2) (Classification.Path × Fin 2))=
        ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))
    rw [native_circuit_identity]
    simp only [Matrix.one_mul,Matrix.one_kronecker_one]
  · change (1 : CMatrix (Qubit × Classification.Path) (Qubit × Classification.Path))=
      (1 : CMatrix Qubit Qubit) ⊗ₖ ((1 : CMatrix Qubit Qubit) ⊗ₖ (1 : CMatrix Qubit Qubit))
    simp only [Matrix.one_kronecker_one]

theorem null_compatible (kappa : Comparator) : semantics.NullCompatible (row kappa) :=
  ⟨trivial,model,compatible_all_negative kappa,actual_null_description⟩

/-- Literal ordered REPORT, from the actual compatible null model, independent
of any semantic-label coverage/classification assertion. -/
theorem original_report_noContact (kappa : Comparator) :
    semantics.report (row kappa)=.undetermined .noContact :=
  semantics.null_reports_noContact (null_compatible kappa)

/-- The SAME model belongs to the SAME frozen excluded family/horizon. Zero
coupling is not deleted from MediatedDesign or replaced by a smaller family. -/
theorem original_noLawful_refuted (kappa : Comparator) :
    ¬ refinementFamily.NoLawfulRefinement (LawfulCompatible (row kappa)) :=
  refinementFamily.lawful_witness_refutes_obstruction model within_original_family
    (lawful_all_negative kappa)

theorem original_foreclosure_refuted (kappa : Comparator) :
    ¬ ForeclosurePredicate (row kappa) := fun h => original_noLawful_refuted kappa h.1

theorem no_foreclosure_certificate (kappa : Comparator) (m : Model) :
    ¬ certificate (row kappa) .foreclosure m := original_foreclosure_refuted kappa

theorem no_conclusive_report (kappa : Comparator) (ell : Label) :
    ¬ semantics.Primary (row kappa) (.conclusive ell) :=
  semantics.null_blocks_conclusive (null_compatible kappa) ell

/-- B_r is nonempty: an all-negative observation is not an empty model set,
and its MEDminus bound is not interpreted as a premise of zero coupling. -/
theorem original_all_negative_delivery (kappa : Comparator) :
    model∈B (row kappa) ∧ BaseLawful model package ∧ refinementFamily.Within model ∧
    GuardLaw (row kappa) model ∧ forceSignal model=0 ∧ entanglementSignal model=0 ∧
    (∀ z, bellMass model point z=1/2 ∧ bellScore model point z=0) ∧
    (∀ omega, predictedPSD spectral omega=0) ∧
    semantics.report (row kappa)=.undetermined .noContact ∧
    ¬ refinementFamily.NoLawfulRefinement (LawfulCompatible (row kappa)) ∧
    ¬ ForeclosurePredicate (row kappa) :=
  ⟨compatible_all_negative kappa,actual_base_lawful,within_original_family,
    actual_guard kappa,force_signal_zero,negativity_signal_zero,fun z => ⟨actual_bell_mass z,actual_bell_score z⟩,
    spectral_signal_zero,original_report_noContact kappa,original_noLawful_refuted kappa,
    original_foreclosure_refuted kappa⟩

end SixBirdsQGGR.Verdict.OriginalNullWitness
end

/-! Audit requests only; ROOT owns every actual compiler/axiom check. -/
#print axioms SixBirdsQGGR.Verdict.OriginalNullWitness.actual_zych_law
#print axioms SixBirdsQGGR.Verdict.OriginalNullWitness.actual_spectral_law
#print axioms SixBirdsQGGR.Verdict.OriginalNullWitness.actual_base_lawful
#print axioms SixBirdsQGGR.Verdict.OriginalNullWitness.compatible_all_negative
#print axioms SixBirdsQGGR.Verdict.OriginalNullWitness.original_report_noContact
#print axioms SixBirdsQGGR.Verdict.OriginalNullWitness.original_noLawful_refuted
#print axioms SixBirdsQGGR.Verdict.OriginalNullWitness.original_all_negative_delivery
