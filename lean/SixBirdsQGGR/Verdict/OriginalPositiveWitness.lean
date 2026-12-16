import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.PositiveBusBridge
import SixBirdsQGGR.Process.OriginalStrictWitness.StrictWitnessEndpoint
import SixBirdsQGGR.Verdict.OriginalNullWitness
import SixBirdsQGGR.Mediation.UniformPhase
import SixBirdsQGGR.Mediation.FixedMediatorLocalRecordWord
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import SixBirdsQGGR.Process.CalibratedReconstruction


/-! P6151 SOURCE ONLY. Real full-State product identification on the actual
restored-M bus. Matter density, target and coherent positive M all vary.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.PositivePackage.Product
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

private theorem density_ext {I : Type*} [Fintype I] {r s : Density I}
    (h : r.matrix=s.matrix) : r=s := by cases r; cases s; cases h; rfl

theorem target_products_of_branch_zero {psi phi : Process.Qubit → ℂ}
    (h : Process.branch psi 0=Process.branch phi 0) (a b : Process.Qubit) :
    psi a*star (psi b)=phi a*star (phi b) := by
  have he := congrArg (fun W : CMatrix Wire Wire => W (a,0,0,0,0,0) (b,0,0,0,0,0)) h
  simpa [Process.branch,switch_entry,amplitude,gamma,sectorDensity_entry] using he

theorem switch_eq_of_target_products {psi phi : Process.Qubit → ℂ}
    (h : ∀ a b, psi a*star (psi b)=phi a*star (phi b)) (R : CMatrix Process.Qubit Process.Qubit) :
    switch psi R=switch phi R := by
  have hp (a b : Process.Qubit) (z : ℂ) : psi a*z*star (psi b)=phi a*z*star (phi b) := by
    calc
      _=z*(psi a*star (psi b)) := by ring
      _=z*(phi a*star (phi b)) := by rw [h]
      _=_ := by ring
  ext ⟨ai,ao,bi,bo,ft,fc⟩ ⟨aj,ap,bj,bp,gt,gc⟩
  rw [switch_entry,switch_entry]
  fin_cases fc <;> fin_cases gc <;>
    simp only [amplitude,gamma,ite_true,ite_false,Fin.isValue,zero_ne_one,one_ne_zero,
      true_and,and_true] <;>
    split_ifs <;> simp_all only [star_zero,mul_zero,zero_mul]
  all_goals exact hp _ _ _

/-- Positive-sector source matrices are recovered uniquely from their actual
process, even when the normalized complex target representative varies. -/
theorem control_unique (d e : Parents.Data) (h : d.matrix=e.matrix) :
    d.control.matrix=e.control.matrix := by
  have hb := congrArg (fun W : CMatrix Wire Wire => conditionalComb W 0) h
  change conditionalComb (switch d.target d.control.matrix) 0=
    conditionalComb (switch e.target e.control.matrix) 0 at hb
  rw [conditionalComb_switch_nonzero _ d.normalized _ 0 (d.nonzero 0),
    conditionalComb_switch_nonzero _ e.normalized _ 0 (e.nonzero 0)] at hb
  have ht := switch_eq_of_target_products (target_products_of_branch_zero hb) e.control.matrix
  exact switch_injective d.target d.normalized (h.trans ht.symm)

def dataOf (p : Preparation PositiveBusBridge.model) : Parents.Data :=
  ⟨p.val.target,p.val.target_normalized,p.val.mediator,fun c => by
    intro hz
    have hp := (PositiveBusBridge.allowed_iff p.val).mp p.property c
    rw [hz] at hp
    exact (lt_irrefl 0) hp⟩

abbrev Carrier := Density Classification.Path × Parents.Nominal

def productPreparation (x : Carrier) : Preparation PositiveBusBridge.model :=
  let d := Parents.sourceData x.2
  ⟨PositiveBusBridge.preparation x.1 d.target d.normalized d.control,
    (PositiveBusBridge.allowed_iff _).mpr (fun c =>
      (Complex.pos_iff.mp ((density_nonzero_iff_positive d.control c).mp (d.nonzero c))).1)⟩

def fromProduct (x : Carrier) : State PositiveBusBridge.model :=
  actualState PositiveBusBridge.model (productPreparation x)

theorem fromProduct_process (x : Carrier) : (fromProduct x).val.2=x.2.val := by
  change switch (Parents.sourceData x.2).target
    (FrozenCarrier.orderControl PositiveBusBridge.core (productPreparation x).val).matrix=_
  rw [PositiveBusBridge.control_matrix]
  exact (Parents.sourceData_matrix x.2).symm

theorem fromProduct_native (x : Carrier) : (fromProduct x).val.1=
    (PositiveBusBridge.cz*x.1.matrix*PositiveBusBridge.czᴴ) ⊗ₖ
      (Parents.sourceData x.2).control.matrix := PositiveBusBridge.native_matrix _

theorem fromProduct_matter (x : Carrier) : partialTraceRight (fromProduct x).val.1=
    PositiveBusBridge.cz*x.1.matrix*PositiveBusBridge.czᴴ :=
  PositiveBusBridge.native_matter _

theorem undo_bus (R : CMatrix Classification.Path Classification.Path) :
    PositiveBusBridge.czᴴ*(PositiveBusBridge.cz*R*PositiveBusBridge.czᴴ)*PositiveBusBridge.cz=R := by
  calc
    _=(PositiveBusBridge.czᴴ*PositiveBusBridge.cz)*R*
      (PositiveBusBridge.czᴴ*PositiveBusBridge.cz) := by simp only [Matrix.mul_assoc]
    _=R := by rw [show PositiveBusBridge.czᴴ*PositiveBusBridge.cz=1 from
      PositiveBusBridge.cz_isometry,Matrix.one_mul,Matrix.mul_one]

theorem fromProduct_injective : Function.Injective fromProduct := by
  intro x y h
  have hw : x.2=y.2 := Subtype.ext (by
    have he := congrArg (fun j : State PositiveBusBridge.model => j.val.2) h
    simpa only [fromProduct_process] using he)
  have hr := congrArg (fun j : State PositiveBusBridge.model => partialTraceRight j.val.1) h
  change partialTraceRight (fromProduct x).val.1=partialTraceRight (fromProduct y).val.1 at hr
  rw [fromProduct_matter,fromProduct_matter] at hr
  have hm := congrArg (fun R : CMatrix Classification.Path Classification.Path =>
    PositiveBusBridge.czᴴ*R*PositiveBusBridge.cz) hr
  change PositiveBusBridge.czᴴ*(PositiveBusBridge.cz*x.1.matrix*PositiveBusBridge.czᴴ)*PositiveBusBridge.cz=
    PositiveBusBridge.czᴴ*(PositiveBusBridge.cz*y.1.matrix*PositiveBusBridge.czᴴ)*PositiveBusBridge.cz at hm
  rw [undo_bus,undo_bus] at hm
  exact Prod.ext (density_ext hm) hw

theorem fromProduct_surjective : Function.Surjective fromProduct := by
  intro j
  obtain ⟨p,hp⟩ := j.property
  let d := dataOf p
  let W := d.point
  refine ⟨(p.val.matter,W),Subtype.ext ?_⟩
  have hM : (Parents.sourceData W).control.matrix=p.val.mediator.matrix :=
    control_unique (Parents.sourceData W) d (Parents.sourceData_matrix W).symm
  rw [← hp]
  apply Prod.ext
  · change (fromProduct (p.val.matter,W)).val.1=
      (FrozenCarrier.nativeOutput PositiveBusBridge.core p.val).matrix
    rw [fromProduct_native,PositiveBusBridge.native_matrix,hM]
  · rw [fromProduct_process]
    change switch p.val.target p.val.mediator.matrix=
      switch p.val.target (FrozenCarrier.orderControl PositiveBusBridge.core p.val).matrix
    rw [PositiveBusBridge.control_matrix]

/-- Actual matrix-image State, not an assumed transport record or a raw
preparation product with unquotiented target phase. -/
def stateEquiv : State PositiveBusBridge.model ≃ Carrier :=
  (Equiv.ofBijective fromProduct ⟨fromProduct_injective,fromProduct_surjective⟩).symm

theorem actual_product_return (j : State PositiveBusBridge.model) :
    fromProduct (stateEquiv j)=j := stateEquiv.symm_apply_apply j

/-- Full original matrix parents with the extra AB preparation retained. -/
theorem product_quantum (x : Carrier) : quantum PositiveBusBridge.model (fromProduct x)=
    (PositiveBusBridge.cz*x.1.matrix*PositiveBusBridge.czᴴ,Parents.qQ x.2,
      deltaD PositiveBusBridge.model.spectral) := by
  apply Prod.ext (fromProduct_matter x)
  exact Prod.ext (congrArg conditionalComb (fromProduct_process x)) rfl

theorem product_geometry (x : Carrier) : geometry PositiveBusBridge.model (fromProduct x)=
    (.inl (fun c => (Parents.qG x.2 c).re),Parents.qG x.2,
      PositiveBusBridge.model.force.potential,deltaN PositiveBusBridge.model.spectral) := by
  apply Prod.ext
  · change Sum.inl (fun c => ((FrozenCarrier.mediatorOutput PositiveBusBridge.core
      (productPreparation x).val).matrix c c).re)=_
    rw [PositiveBusBridge.native_mediator]
    apply congrArg Sum.inl
    funext c
    have he := Parents.qG_point (Parents.sourceData x.2) c
    have hw : (Parents.sourceData x.2).point=x.2 :=
      Subtype.ext (Parents.sourceData_matrix x.2).symm
    rw [hw] at he
    exact congrArg Complex.re he.symm
  · exact Prod.ext (congrArg sectorWeight (fromProduct_process x)) rfl

end SixBirdsQGGR.Verdict.PositivePackage.Product
end


/-! P6151 SOURCE ONLY. Original MEDplus/GIEplus/TOminus/CQminus strict-JOIN alternative.
Nonzero Newton and actual controlled-Pauli generator laws are constructed.
Unchanged actual identity-Zych/event and zero-noise laws are imported P6137.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.PositivePackage.Physics
open Process Mediation Packages ConcreteSemantics FixedMediatorWords

def force : ForceSource := ⟨1,1,1,1,fun r => -1/r,1⟩
def zGenerator : CMatrix (Process.Qubit × Process.Qubit) (Process.Qubit × Process.Qubit) :=
  Matrix.diagonal (fun i => if i=(1,1) then 1 else 0)
def conjugator : CMatrix (Process.Qubit × Process.Qubit) (Process.Qubit × Process.Qubit) :=
  (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ SixBirdsQGGR.P2574.hadamard
def xGenerator := conjugator*zGenerator*conjugator

theorem conjugator_square : conjugator*conjugator=1 := by
  rw [conjugator,← Matrix.mul_kronecker_mul,SixBirdsQGGR.P2574.hadamard_sq]
  simp

theorem conjugator_star : conjugatorᴴ=conjugator := by
  ext ⟨a,g⟩ ⟨b,h⟩
  fin_cases a <;> fin_cases b <;> fin_cases g <;> fin_cases h <;>
    simp [conjugator,Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,
      SixBirdsQGGR.P2574.hadamard]

def conjugatorUnit : (CMatrix (Process.Qubit × Process.Qubit) (Process.Qubit × Process.Qubit))ˣ :=
  ⟨conjugator,conjugator,conjugator_square,conjugator_square⟩

theorem z_positive : zGenerator.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ (if i=(1,1) then 1 else 0)
  split_ifs <;> simp

theorem x_positive : xGenerator.PosSemidef := by
  have h := z_positive.mul_mul_conjTranspose_same conjugator
  simpa only [conjugator_star] using h

theorem z_exponential : NormedSpace.exp ((-Complex.I*(Real.pi : ℂ)) • zGenerator)=
    PositiveBusBridge.alphabet.operation 0 := by
  change NormedSpace.exp ((-Complex.I*(Real.pi : ℂ)) • zGenerator)=
    ControlledSchur.controlled RetainedQubitFamilies.zSwitch
  have he : (-Complex.I*(Real.pi : ℂ)) • zGenerator=
      Matrix.diagonal (fun i => if i=(1,1) then -Complex.I*(Real.pi : ℂ) else 0) := by
    ext i j
    by_cases hij : i=j <;> by_cases hi : i=(1,1) <;>
      simp [zGenerator,Matrix.diagonal_apply,hij,hi]
  rw [he,Matrix.exp_diagonal]
  ext ⟨a,g⟩ ⟨b,h⟩
  fin_cases a <;> fin_cases b <;> fin_cases g <;> fin_cases h <;>
    simp [RetainedQubitFamilies.zSwitch,
      ControlledSchur.controlled,Classification.pauliZ,Matrix.diagonal_apply,
      Pi.coe_exp,← Complex.exp_eq_exp_ℂ,
      show -Complex.I*(Real.pi : ℂ)=-(Real.pi*Complex.I) by ring,
      Complex.exp_neg,Complex.exp_pi_mul_I]

theorem conjugator_controlled : conjugator=
    ControlledSchur.controlled (fun _ : Process.Qubit => SixBirdsQGGR.P2574.hadamard) := by
  ext ⟨a,g⟩ ⟨b,h⟩
  by_cases hab : a=b <;>
    simp [conjugator,ControlledSchur.controlled,Matrix.kroneckerMap_apply,Matrix.one_apply,hab]

theorem x_operation_dictionary : conjugator*PositiveBusBridge.alphabet.operation 0*conjugator=
    PositiveBusBridge.alphabet.operation 1 := by
  rw [conjugator_controlled]
  change (ControlledSchur.controlled (fun _ : Process.Qubit => SixBirdsQGGR.P2574.hadamard)*
    ControlledSchur.controlled RetainedQubitFamilies.zSwitch)*
      ControlledSchur.controlled (fun _ : Process.Qubit => SixBirdsQGGR.P2574.hadamard)=
        ControlledSchur.controlled RetainedQubitFamilies.xSwitch
  rw [ControlledSchur.controlled_mul,ControlledSchur.controlled_mul]
  congr 1
  funext a
  fin_cases a
  · simpa [RetainedQubitFamilies.zSwitch,RetainedQubitFamilies.xSwitch] using SixBirdsQGGR.P2574.hadamard_sq
  · exact SixBirdsQGGR.P2574.hadamard_Z_hadamard

theorem x_exponential : NormedSpace.exp ((-Complex.I*(Real.pi : ℂ)) • xGenerator)=
    PositiveBusBridge.alphabet.operation 1 := by
  have hs : (-Complex.I*(Real.pi : ℂ)) • xGenerator=
      conjugator*((-Complex.I*(Real.pi : ℂ)) • zGenerator)*conjugator := by
    simp only [xGenerator,Matrix.smul_mul,Matrix.mul_smul]
  rw [hs]
  have hx := Matrix.exp_units_conj conjugatorUnit ((-Complex.I*(Real.pi : ℂ)) • zGenerator)
  change NormedSpace.exp (conjugator*((-Complex.I*(Real.pi : ℂ)) • zGenerator)*conjugator)=
    conjugator*NormedSpace.exp ((-Complex.I*(Real.pi : ℂ)) • zGenerator)*conjugator at hx
  rw [z_exponential] at hx
  exact hx.trans x_operation_dictionary

def generator (c : Fin 2) := if c=0 then zGenerator else xGenerator

def model : Model := {PositiveBusBridge.model with
  force := force
  temporal := OriginalNullWitness.temporal
  spectral := OriginalNullWitness.spectral
  generator := generator
  gravityCode := fun _ => true
  duration := fun _ => Real.pi}

theorem actual_generator_law : GeneratorLaw model := by
  intro c
  fin_cases c
  · refine ⟨z_positive.isHermitian,Real.pi_pos.le,?_,by simp [model]⟩
    intro _
    simpa [model,force,generator] using z_exponential.symm
  · refine ⟨x_positive.isHermitian,Real.pi_pos.le,?_,by simp [model]⟩
    intro _
    simpa [model,force,generator] using x_exponential.symm

theorem z_nonlocal : ¬ ∃ A G,zGenerator=
    A ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)+(1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ G := by
  rintro ⟨A,G,h⟩
  have h00 := congrArg (fun X : CMatrix (Process.Qubit×Process.Qubit) (Process.Qubit×Process.Qubit) => (X (0,0) (0,0)).re) h
  have h01 := congrArg (fun X : CMatrix (Process.Qubit×Process.Qubit) (Process.Qubit×Process.Qubit) => (X (0,1) (0,1)).re) h
  have h10 := congrArg (fun X : CMatrix (Process.Qubit×Process.Qubit) (Process.Qubit×Process.Qubit) => (X (1,0) (1,0)).re) h
  have h11 := congrArg (fun X : CMatrix (Process.Qubit×Process.Qubit) (Process.Qubit×Process.Qubit) => (X (1,1) (1,1)).re) h
  norm_num [zGenerator,Matrix.diagonal_apply,Matrix.kroneckerMap_apply] at h00 h01 h10 h11
  linarith

theorem x_nonlocal : ¬ ∃ A G,xGenerator=
    A ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)+(1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ G := by
  rintro ⟨A,G,h⟩
  apply z_nonlocal
  refine ⟨A,SixBirdsQGGR.P2574.hadamard*G*SixBirdsQGGR.P2574.hadamard,?_⟩
  have hx : conjugator*xGenerator*conjugator=zGenerator := by
    simp only [xGenerator,← Matrix.mul_assoc,conjugator_square,Matrix.one_mul]
    rw [Matrix.mul_assoc,conjugator_square,Matrix.mul_one]
  calc
    zGenerator=conjugator*(A ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)+
      (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ G)*conjugator := by rw [← h,hx]
    _=_ := by
      simp only [conjugator,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_kronecker_mul,
        Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,SixBirdsQGGR.P2574.hadamard_sq]

theorem actual_mediated_design : MediatedDesign model := by
  refine ⟨rfl,⟨(0 : Fin 2),rfl,rfl,?_⟩,⟨(1 : Fin 2),rfl,rfl,?_⟩⟩
  · change ¬∃ (A G : CMatrix Process.Qubit Process.Qubit), zGenerator=A ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)+
      (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ G
    exact z_nonlocal
  · change ¬∃ (A G : CMatrix Process.Qubit Process.Qubit), xGenerator=A ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit)+
      (1 : CMatrix Process.Qubit Process.Qubit) ⊗ₖ G
    exact x_nonlocal

theorem actual_newton : NewtonSourceLaw force := by
  change 0≤(1 : ℝ) ∧ 0< (1 : ℝ) ∧ 0< (1 : ℝ) ∧ 0< (1 : ℝ) ∧ 0< (1 : ℝ) ∧
    (∀ r : ℝ, 0<r → -1/r= -1*1*1/r)
  norm_num

theorem actual_force_derivative : HasDerivAt force.potential 1 force.separation := by
  simpa [force] using (hasDerivAt_const (1 : ℝ) (-1 : ℝ)).div (hasDerivAt_id 1) (by norm_num)

theorem actual_force_signal : forceSignal model=1 := by
  change |deriv force.potential force.separation|/force.forceUnit=1
  rw [actual_force_derivative.deriv]
  norm_num [force]

theorem actual_shared_temporal : SharedWordLaw model := by
  exact OriginalNullWitness.shared_temporal_attachment

theorem actual_hybrid_coupling : HybridCouplingLaw model := ⟨rfl,rfl,trivial⟩

theorem actual_source_hypotheses (kappa : Comparator) :
    SourceHypotheses ⟨.pos,.seqAGBG,.pos,.neg,.neg,kappa⟩ model :=
  ⟨⟨rfl,fun _ => Classification.productInput_separable⟩,actual_newton,actual_generator_law,
    fun _ => ⟨OriginalNullWitness.actual_zych_law,actual_shared_temporal,
      Classification.productInput_separable⟩,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law,actual_hybrid_coupling⟩⟩

theorem temporal_density : (temporalDensity model model.point).matrix=
    WitnessModel.control.matrix ⊗ₖ Classification.productInput.matrix := by
  change (1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path))*
    ((FrozenCarrier.orderControl PositiveBusBridge.core model.point).matrix ⊗ₖ
      Classification.productInput.matrix)*1ᴴ=_
  rw [PositiveBusBridge.control_matrix]
  change (1 : CMatrix (Process.Qubit × Classification.Path) (Process.Qubit × Classification.Path))*
    (WitnessModel.control.matrix ⊗ₖ Classification.productInput.matrix)*1ᴴ=_
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

private theorem selected_product_trace
    (P S : CMatrix Process.Qubit Process.Qubit)
    (R : CMatrix Classification.Path Classification.Path) :
    partialTraceRight
      ((((P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)) * (S ⊗ₖ R) *
        (P ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Process.Qubit Classification.Path).symm
        (Equiv.prodComm Process.Qubit Classification.Path).symm)=
      Matrix.trace (P*S*Pᴴ) • R := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  ext i j
  change (∑ z : Process.Qubit, (P*S*Pᴴ) z z * R i j)=Matrix.trace (P*S*Pᴴ)*R i j
  exact (Finset.sum_mul _ _ _).symm

theorem temporal_selected (z : Process.Qubit) : temporalSelected model model.point z=
    if z=0 then Classification.productInput.matrix else 0 := by
  have horder : Matrix.trace (TemporalTest.orderProjector z * WitnessModel.control.matrix *
      (TemporalTest.orderProjector z)ᴴ)=(if z=0 then (1 : ℂ) else 0) := by
    fin_cases z
    · change Matrix.trace ((Matrix.of (fun _ _ : Process.Qubit => (1/2 : ℂ))) *
        WitnessModel.control.matrix * (Matrix.of (fun _ _ : Process.Qubit => (1/2 : ℂ)))ᴴ)=1
      norm_num [Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fin.sum_univ_two,WitnessModel.control_entry]
    · change Matrix.trace (((1 : CMatrix Process.Qubit Process.Qubit) -
        (Matrix.of (fun _ _ : Process.Qubit => (1/2 : ℂ)))) * WitnessModel.control.matrix *
        ((1 : CMatrix Process.Qubit Process.Qubit) -
          (Matrix.of (fun _ _ : Process.Qubit => (1/2 : ℂ))))ᴴ)=0
      norm_num [Matrix.trace,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sub_apply,
        Matrix.one_apply,Fin.sum_univ_two,WitnessModel.control_entry]
  change partialTraceRight
    ((((TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path)) *
      (temporalDensity model model.point).matrix *
      (TemporalTest.orderProjector z ⊗ₖ (1 : CMatrix Classification.Path Classification.Path))ᴴ)).submatrix
        (Equiv.prodComm Process.Qubit Classification.Path).symm
        (Equiv.prodComm Process.Qubit Classification.Path).symm)=_
  rw [temporal_density,selected_product_trace,horder]
  by_cases hz : z=0
  · simp only [if_pos hz,one_smul]
  · simp only [if_neg hz,zero_smul]


theorem actual_bell_mass (z : Process.Qubit) : bellMass model model.point z=if z=0 then 1 else 0 := by
  change (Matrix.trace (temporalSelected model model.point z)).re=(if z=0 then 1 else 0)
  rw [temporal_selected]
  split_ifs
  · exact congrArg Complex.re Classification.productInput.trace_one
  · simp only [Matrix.trace_zero,Complex.zero_re]

theorem actual_bell_score (z : Process.Qubit) : bellScore model model.point z=0 := by
  have hy : Matrix.trace (TemporalTest.y*Classification.plusDensity.matrix)=0 := by
    change Matrix.trace ((Matrix.of (fun i j : Process.Qubit =>
      if i=j then (0 : ℂ) else if i=0 then -Complex.I else Complex.I))*
      (Matrix.of (fun _ _ : Process.Qubit => (1/2 : ℂ))))=0
    norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
  have hz0 : Matrix.trace (TemporalTest.z*Classification.plusDensity.matrix)=0 := by
    change Matrix.trace ((Matrix.of (fun i j : Process.Qubit =>
      if i=j then (if i=0 then (1 : ℂ) else -1) else 0))*
      (Matrix.of (fun _ _ : Process.Qubit => (1/2 : ℂ))))=0
    norm_num [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
  have hz : Matrix.trace (TemporalTest.chshOperator*Classification.productInput.matrix)=0 := by
    change Matrix.trace
      (((((Real.sqrt 2 : ℂ)⁻¹) • (TemporalTest.y-TemporalTest.z)) ⊗ₖ TemporalTest.y+
        (((Real.sqrt 2 : ℂ)⁻¹) • (TemporalTest.y-TemporalTest.z)) ⊗ₖ TemporalTest.z+
        (((Real.sqrt 2 : ℂ)⁻¹) • (TemporalTest.y+TemporalTest.z)) ⊗ₖ TemporalTest.y-
        (((Real.sqrt 2 : ℂ)⁻¹) • (TemporalTest.y+TemporalTest.z)) ⊗ₖ TemporalTest.z)*
        (Classification.plusDensity.matrix ⊗ₖ Classification.plusDensity.matrix))=0
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.trace_add,Matrix.trace_sub,
      ← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,Matrix.smul_mul,Matrix.trace_smul,
      hy,hz0,sub_self,zero_add,smul_zero,zero_mul,mul_zero,add_zero,sub_zero]

  change (Matrix.trace (TemporalTest.chshOperator*temporalSelected model model.point z)).re /
    (Matrix.trace (temporalSelected model model.point z)).re=0
  rw [temporal_selected]
  split_ifs
  · rw [hz]
    simp only [Complex.zero_re,zero_div]
  · simp only [Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re,zero_div]

theorem actual_temporal_negative : temporalCompatible .neg model := by
  refine ⟨⟨0,?_⟩,?_⟩
  · change (1/100 : ℝ)≤bellMass model model.point 0
    rw [actual_bell_mass]
    norm_num
  · intro z hz
    change |bellScore model model.point z|+(1/100 : ℝ)≤2
    rw [actual_bell_score]
    norm_num

def pathIndex : Classification.Path ≃ Fin 4 := finProdFinEquiv

theorem point_pt_return : Classification.partialTranspose
    (FrozenCarrier.nativeOutput PositiveBusBridge.core model.point).marginalRight.matrix=
    (UniformPhase.pt 1 ((UniformPhase.q 0 1)^2)).submatrix pathIndex pathIndex := by
  rw [PositiveBusBridge.native_matter]
  change Classification.partialTranspose
    (PositiveBusBridge.cz*Classification.productInput.matrix*PositiveBusBridge.czᴴ)=_
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [PositiveBusBridge.cz,
      RetainedQubitFamilies.phaseSign,Classification.partialTranspose,Classification.productInput_matrix,
      UniformPhase.pt,UniformPhase.state,UniformPhase.gram,UniformPhase.phaseVector,UniformPhase.q,
      TwoQubit.partialTranspose,TwoQubit.first,TwoQubit.second,TwoQubit.index,pathIndex,finProdFinEquiv,
      Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply,Matrix.diagonal_apply,Matrix.vecMulVec_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Complex.real_smul]

/-- Independently parameterized spectral law, immediately consumed below.
No concrete matrix or determinant is reduced while transporting its spectrum. -/
private theorem negativity_of_reindexed_charpoly
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : CMatrix I I) (B : CMatrix J J) (e : I ≃ J)
    (he : A=B.submatrix e e) (hB : B.IsHermitian) (ht : Matrix.trace A=1)
    (d : J → ℝ) (hc : B.charpoly=∏ j, (Polynomial.X-Polynomial.C (d j : ℂ))) :
    negativity A=∑ j, max 0 (-d j) := by
  have hA : A.IsHermitian := he.symm ▸ hB.submatrix e
  have hAc : A.charpoly=∏ i, (Polynomial.X-Polynomial.C (d (e i) : ℂ)) :=
    (congrArg Matrix.charpoly he).trans
      ((Matrix.charpoly_reindex e.symm B).trans
        (hc.trans (e.prod_comp (fun j => Polynomial.X-Polynomial.C (d j : ℂ))).symm))
  exact (negativity_of_charpoly A hA ht (fun i => d (e i)) hAc).trans
    (e.sum_comp (fun j => max 0 (-d j)))

theorem actual_negativity : entanglementSignal model=1/2 := by
  have ht : Matrix.trace (Classification.partialTranspose
      (FrozenCarrier.nativeOutput PositiveBusBridge.core model.point).marginalRight.matrix)=1 := by
    have htrace (R : CMatrix Classification.Path Classification.Path) :
        Matrix.trace (Classification.partialTranspose R)=Matrix.trace R := by
      apply Finset.sum_congr rfl
      intro x _
      rcases x with ⟨a,b⟩
      rfl
    rw [htrace]
    exact (FrozenCarrier.nativeOutput PositiveBusBridge.core model.point).marginalRight.trace_one
  have h := negativity_of_reindexed_charpoly
    (Classification.partialTranspose (FrozenCarrier.nativeOutput PositiveBusBridge.core model.point).marginalRight.matrix)
    (UniformPhase.pt 1 ((UniformPhase.q 0 1)^2)) pathIndex point_pt_return
    (UniformPhase.hermitian 1 0 1 (by norm_num)) ht (UniformPhase.values 1 0 1)
    (UniformPhase.charpoly 1 0 1 (by norm_num))
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput PositiveBusBridge.core model.point).marginalRight.matrix)=1/2
  rw [h]
  norm_num [Fin.sum_univ_four,UniformPhase.values,UniformPhase.pureValues]
  all_goals
    change max 0 (-(1/2 : ℝ))+max 0 (-(-(1/2 : ℝ)))=1/2
    norm_num


def row : Row := ⟨.pos,.seqAGBG,.pos,.neg,.neg,.gpt⟩

theorem actual_observations : ObsCompatible model row := by
  refine ⟨?_,?_,actual_temporal_negative,?_⟩
  · change (1/40 : ℝ)+1/1000 < forceSignal model
    rw [actual_force_signal]
    norm_num
  · change (1/100 : ℝ)+1/1000 < entanglementSignal model
    rw [actual_negativity]
    norm_num
  · change predictedPSD OriginalNullWitness.spectral HybridSpectralTest.testedFrequency+
      (1/100 : ℝ)*HybridSpectralTest.psdThreshold ≤ HybridSpectralTest.psdThreshold
    rw [OriginalNullWitness.spectral_signal_zero]
    have hp : 0 ≤ HybridSpectralTest.psdThreshold := sq_nonneg _
    nlinarith

end SixBirdsQGGR.Verdict.PositivePackage.Physics
end


/-! P6151 SOURCE ONLY. Independent finite legal Born menu, both parent
recognition and literal signed assay/cost. No observed sign is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.PositivePackage.Frame
open Process Mediation Packages ConcreteSemantics

abbrev Index := LocalFrame.Setting ⊕ ProductFrame.Settings
def indexEquiv : Index ≃ Fin 4112 := Fintype.equivFinOfCardEq (by
  norm_num [Index,Fintype.card_sum,Fintype.card_prod])

def query (i : Index) : Query PositiveBusBridge.core := match i with
  | .inl r => .native (LocalFrame.projector r ⊗ₖ (1 : CMatrix Process.Qubit Process.Qubit))
  | .inr r => .order (ProductFrame.primal r)
@[irreducible] def menu : List (Query PositiveBusBridge.core) :=
  List.ofFn (fun i => query (indexEquiv.symm i))
def model : Model := {Physics.model with menu := menu}

private theorem menu_length : model.menu.length=4112 := by
  change menu.length=4112
  rw [menu,List.length_ofFn]

def slot (i : Index) : Fin model.menu.length :=
  Fin.cast menu_length.symm (indexEquiv i)

/-- Prove lookup before instantiating a long finite list. The numeral4112
never enters the recursive representation while establishing this law. -/
private theorem get_declared_enumeration {A : Type*} {n : ℕ}
    (f : Fin n → A) (L : List A) (hL : L=List.ofFn f) (hlen : L.length=n) (i : Fin n) :
    L.get (Fin.cast hlen.symm i)=f i := by
  subst L
  rw [List.get_ofFn]
  rfl

theorem slot_query (i : Index) : model.menu.get (slot i)=query i := by
  have h := get_declared_enumeration (fun k : Fin 4112 => query (indexEquiv.symm k))
    menu (by rw [menu]) menu_length (indexEquiv i)
  exact h.trans (congrArg query (indexEquiv.symm_apply_apply i))

def grouping : Wire ≃ ((LocalFrame.Local × LocalFrame.Local) × LocalFrame.Local) where
  toFun i := ((ProductFrame.atA i,ProductFrame.atB i),finalIndex i)
  invFun p := (p.1.1.1,p.1.1.2,p.1.2.1,p.1.2.2,p.2.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem primal_grouping (r : ProductFrame.Settings) : ProductFrame.primal r=
    ((LocalFrame.projector r.1 ⊗ₖ LocalFrame.projector r.2.1) ⊗ₖ
      LocalFrame.projector r.2.2).submatrix grouping grouping := rfl

theorem primal_positive (r : ProductFrame.Settings) : (ProductFrame.primal r).PosSemidef :=
  MeasurementReturn.test_positive _ _ _ (LocalFrame.projector_positive r.1)
    (LocalFrame.projector_positive r.2.1) (LocalFrame.projector_positive r.2.2)

theorem primal_square (r : ProductFrame.Settings) :
    ProductFrame.primal r*ProductFrame.primal r=ProductFrame.primal r := by
  simp_rw [primal_grouping]
  rw [Matrix.submatrix_mul_equiv]
  simp only [← Matrix.mul_kronecker_mul,LocalFrame.projector_square]

theorem complement_positive {I : Type*} [Fintype I] [DecidableEq I]
    (P : CMatrix I I) (hP : P.PosSemidef) (hP2 : P*P=P) : (1-P).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (1-P)
  have he : (1-P)ᴴ*(1-P)=1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hP.isHermitian.eq]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hP2]
    abel
  rwa [he] at h

theorem query_legal (i : Index) : match query i with
    | .native E => E.PosSemidef ∧ (1-E).PosSemidef
    | .order E => E.PosSemidef ∧ (1-E).PosSemidef := by
  cases i with
  | inl r =>
    have hp := (LocalFrame.projector_positive r).kronecker
      (Matrix.PosSemidef.one : (1 : CMatrix Process.Qubit Process.Qubit).PosSemidef)
    refine ⟨hp,complement_positive _ hp ?_⟩
    rw [← Matrix.mul_kronecker_mul,LocalFrame.projector_square,Matrix.one_mul]
  | inr r => exact ⟨primal_positive r,complement_positive _ (primal_positive r) (primal_square r)⟩

theorem actual_menu_legal : ∀ q∈model.menu,match q with
    | .native E => E.PosSemidef ∧ (1-E).PosSemidef
    | .order E => E.PosSemidef ∧ (1-E).PosSemidef := by
  intro q hq
  change q∈menu at hq
  rw [menu,List.mem_ofFn] at hq
  obtain ⟨i,rfl⟩ := hq
  exact query_legal (indexEquiv.symm i)

def table (j : State model) : Fin model.menu.length → ℝ := fun i => queryValue model (model.menu.get i) j

theorem native_probability (j : State model) (r : LocalFrame.Setting) :
    table j (slot (.inl r))=(Matrix.trace (LocalFrame.projector r*partialTraceRight j.val.1)).re := by
  rw [table,slot_query]
  exact congrArg Complex.re (trace_tensor_identity _ _)

theorem process_probability (j : State model) (r : ProductFrame.Settings) :
    table j (slot (.inr r))=(Matrix.trace (ProductFrame.primal r*j.val.2)).re/4 := by
  rw [table,slot_query]; rfl

theorem state_positive (j : State model) : j.val.1.PosSemidef ∧ j.val.2.PosSemidef := by
  obtain ⟨p,hp⟩ := j.property
  rw [← hp]
  exact ⟨(FrozenCarrier.nativeOutput PositiveBusBridge.core p.val).positive,
    switch_positive p.val.target (FrozenCarrier.orderControl PositiveBusBridge.core p.val)⟩

/-- The existing 16-setting complex contraction is reused, not recomputed. -/
theorem local_reconstruction (A : CMatrix LocalFrame.Local LocalFrame.Local) (i j : LocalFrame.Local) :
    (∑ r : LocalFrame.Setting,LocalFrame.dual r i j*Matrix.trace (LocalFrame.projector r*A))=A i j := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum]
  calc
    _=∑ a : LocalFrame.Local,∑ b : LocalFrame.Local,
      (∑ r : LocalFrame.Setting,LocalFrame.projector r a b*LocalFrame.dual r i j)*A b a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _=A i j := by simp [LocalFrame.contraction,ite_and]

theorem trace_real_faithful (A B : CMatrix LocalFrame.Local LocalFrame.Local)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : ∀ r, (Matrix.trace (LocalFrame.projector r*A)).re=
      (Matrix.trace (LocalFrame.projector r*B)).re) : A=B := by
  have hc (r : LocalFrame.Setting) : Matrix.trace (LocalFrame.projector r*A)=
      Matrix.trace (LocalFrame.projector r*B) :=
    Complex.ext (h r) (by
      rw [(Complex.nonneg_iff.mp (trace_psd_pairing _ _ (LocalFrame.projector_positive r) hA)).2.symm,
        (Complex.nonneg_iff.mp (trace_psd_pairing _ _ (LocalFrame.projector_positive r) hB)).2.symm])
  ext i j
  rw [← local_reconstruction A i j,← local_reconstruction B i j]
  simp_rw [hc]

theorem table_parent_faithful (j k : State model) (h : table j=table k) :
    partialTraceRight j.val.1=partialTraceRight k.val.1 ∧ j.val.2=k.val.2 := by
  constructor
  · apply trace_real_faithful _ _
      (partialTraceRight_positive _ (state_positive j).1)
      (partialTraceRight_positive _ (state_positive k).1)
    intro r
    have he := congrFun h (slot (.inl r))
    simpa only [native_probability] using he
  · apply (TomographyFaithful.selected_real_iff _ _ (state_positive j).2 (state_positive k).2).mp
    intro r
    have he := congrFun h (slot (.inr r))
    rw [process_probability,process_probability] at he
    rw [MeasurementReturn.selected_return,MeasurementReturn.selected_return]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    norm_num at he ⊢
    linarith

/-- Raw native mediator diagonals equal the original process weights on the
restored-M bus, so the full declared literal geometry parent is recovered. -/
theorem native_diagonal_order_weights (j : State model) (g : Process.Qubit) :
    partialTraceRight (j.val.1.submatrix (Equiv.prodComm Classification.Path Process.Qubit).symm
      (Equiv.prodComm Classification.Path Process.Qubit).symm) g g=sectorWeight j.val.2 g := by
  obtain ⟨p,hp⟩ := j.property
  rw [← hp]
  change (FrozenCarrier.mediatorOutput PositiveBusBridge.core p.val).matrix g g=
    sectorWeight (switch p.val.target
      (FrozenCarrier.orderControl PositiveBusBridge.core p.val).matrix) g
  rw [PositiveBusBridge.native_mediator,
    sectorWeight_switch _ p.val.target_normalized,PositiveBusBridge.control_matrix]

theorem table_quantum (j k : State model) (h : table j=table k) : quantum model j=quantum model k := by
  obtain ⟨hAB,hW⟩ := table_parent_faithful j k h
  exact Prod.ext hAB (Prod.ext (congrArg conditionalComb hW) rfl)

theorem table_geometry (j k : State model) (h : table j=table k) : geometry model j=geometry model k := by
  have hW := (table_parent_faithful j k h).2
  apply Prod.ext
  · change Sum.inl (fun g => (partialTraceRight (j.val.1.submatrix
      (Equiv.prodComm Classification.Path Process.Qubit).symm (Equiv.prodComm Classification.Path Process.Qubit).symm) g g).re)=_
    apply congrArg Sum.inl
    funext g
    have hj := congrArg Complex.re (native_diagonal_order_weights j g)
    have hk := congrArg Complex.re (native_diagonal_order_weights k g)
    exact hj.trans ((congrArg (fun W : CMatrix Wire Wire => (sectorWeight W g).re) hW).trans hk.symm)
  · exact Prod.ext (congrArg sectorWeight hW) rfl

def decodeQuantum (t : Fin model.menu.length → ℝ) : QValue :=
  if h : ∃ j : State model,table j=t then quantum model (Classical.choose h) else 0

def decodeGeometry (t : Fin model.menu.length → ℝ) : GValue model :=
  if h : ∃ j : State model,table j=t then geometry model (Classical.choose h) else geometry model PositiveBusBridge.plusState

theorem actual_quantum_recognition : RecognizesQuantum model := by
  refine ⟨decodeQuantum,?_⟩
  intro j
  change decodeQuantum (table j)=quantum model j
  rw [decodeQuantum,dif_pos (show ∃ k : State model,table k=table j from ⟨j,rfl⟩)]
  exact table_quantum _ j (Classical.choose_spec
    (show ∃ k : State model,table k=table j from ⟨j,rfl⟩))

theorem actual_geometry_recognition : RecognizesGeometry model := by
  refine ⟨decodeGeometry,?_⟩
  intro j
  change decodeGeometry (table j)=geometry model j
  rw [decodeGeometry,dif_pos (show ∃ k : State model,table k=table j from ⟨j,rfl⟩)]
  exact table_geometry _ j (Classical.choose_spec
    (show ∃ k : State model,table k=table j from ⟨j,rfl⟩))

/-- Actual finite signed score over 4096 independent legal positive effects. -/
def assay : Assay model where
  entries := (Finset.univ : Finset ProductFrame.Settings).toList.map
    (fun r => (slot (.inr r),4*(ProductFrame.coefficient WitnessModel.witness r).re))

theorem assay_original_trace (j : State model) :
    assayValue model assay j=(WitnessModel.readout j.val.2).re := by
  change ((assay.entries.map (fun p => p.2*queryValue model (model.menu.get p.1) j)).sum)=_
  simp only [assay,List.map_map,Function.comp_def]
  change (((Finset.univ : Finset ProductFrame.Settings).toList.map
    (fun r => (4*(ProductFrame.coefficient WitnessModel.witness r).re)*
      table j (slot (.inr r)))).sum)=(WitnessModel.readout j.val.2).re
  rw [Finset.sum_map_toList]
  simp_rw [process_probability]
  have hm := congrArg Complex.re (MeasurementReturn.witness_return j.val.2)
  simp only [MeasurementReturn.measured,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,MeasurementReturn.selected_return] at hm
  convert hm using 1
  apply Finset.sum_congr rfl
  intro r _
  norm_num [Complex.div_re,Complex.div_im] <;> ring

/-- Exact normalized-query inventory on an abstract finite context set. -/
private theorem constant_query_inventory {I : Type*} [Fintype I] :
    1+((Finset.univ : Finset I).toList.map (fun _ => (2 : ℕ))).sum=1+2*Fintype.card I := by
  simp [Finset.sum_map_toList,Nat.mul_comm]

theorem actual_assay_cost : assayCost model assay=8193 := by
  change 1+(assay.entries.map (fun p => queryCost model (model.menu.get p.1))).sum=8193
  simp only [assay,List.map_map,Function.comp_def,slot_query]
  change 1+((Finset.univ : Finset ProductFrame.Settings).toList.map (fun _ => (2 : ℕ))).sum=8193
  rw [constant_query_inventory]
  norm_num [Fintype.card_prod]

theorem actual_menu_size : model.menu.length=4112 := by
  exact menu_length

end SixBirdsQGGR.Verdict.PositivePackage.Frame
end


/-! P6151 SOURCE ONLY. Full literal corrected package on the actual restored-M
bus, whole preparation regime, signed strict assay and original positive-row
membership. Every certificate below is constructed from proof bodies.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.PositivePackage.Core
open Process Mediation Packages ConcreteSemantics
open Operational.Experiments.Physical
open Frame

/-- The menu/physical dictionary do not change the matrix-image state space. -/
def stateEquiv : State model ≃ Product.Carrier := Product.stateEquiv

def preparationOf (j : State model) : Preparation model := Classical.choose j.property
theorem preparationOf_return (j : State model) : actualState model (preparationOf j)=j :=
  Subtype.ext (Classical.choose_spec j.property)

def resetA (p : Preparation model) : Preparation model :=
  ⟨{p.val with mediator := PositiveBusBridge.halfMediator},
    (PositiveBusBridge.allowed_iff _).mpr (fun c => by
      change 0 < (PositiveBusBridge.halfMediator.matrix c c).re
      rw [PositiveBusBridge.halfMediator,Parents.diagonalMix_diag]
      split_ifs <;> norm_num)⟩

def resetB (p : Preparation model) : Preparation model :=
  ⟨{p.val with
    matter := (FrozenCarrier.referencePreparation PositiveBusBridge.core).matter,
    target := (FrozenCarrier.referencePreparation PositiveBusBridge.core).target,
    target_normalized := (FrozenCarrier.referencePreparation PositiveBusBridge.core).target_normalized,
    mediator := diagonalDensity p.val.mediator},
    (PositiveBusBridge.allowed_iff _).mpr (fun c => by
      change 0 < (Matrix.diagonal (fun i => p.val.mediator.matrix i i) c c).re
      rw [Matrix.diagonal_apply_eq]
      exact (PositiveBusBridge.allowed_iff p.val).mp p.property c)⟩

theorem quantum_actual (p : Preparation model) : quantum model (actualState model p)=
    (PositiveBusBridge.cz*p.val.matter.matrix*PositiveBusBridge.czᴴ,
      (fun c => Process.branch p.val.target c),deltaD model.spectral) := by
  apply Prod.ext (PositiveBusBridge.native_matter p.val)
  apply Prod.ext
  swap
  · rfl
  funext c
  change conditionalComb (switch p.val.target
    (FrozenCarrier.orderControl PositiveBusBridge.core p.val).matrix) c=_
  rw [PositiveBusBridge.control_matrix]
  apply conditionalComb_switch_nonzero _ p.val.target_normalized
  intro hz
  have hp := (PositiveBusBridge.allowed_iff p.val).mp p.property c
  rw [hz] at hp
  exact (lt_irrefl 0) hp

theorem geometry_actual (p : Preparation model) : geometry model (actualState model p)=
    (.inl (fun c => (p.val.mediator.matrix c c).re),(fun c => p.val.mediator.matrix c c),
      model.force.potential,deltaN model.spectral) := by
  apply Prod.ext
  · change Sum.inl (fun c => ((FrozenCarrier.mediatorOutput PositiveBusBridge.core p.val).matrix c c).re)=_
    rw [PositiveBusBridge.native_mediator]
    rfl
  · apply Prod.ext
    swap
    · rfl
    funext c
    change sectorWeight (switch p.val.target
      (FrozenCarrier.orderControl PositiveBusBridge.core p.val).matrix) c=_
    rw [sectorWeight_switch _ p.val.target_normalized,PositiveBusBridge.control_matrix]

theorem resetA_retains (p : Preparation model) :
    quantum model (actualState model (resetA p))=quantum model (actualState model p) := by
  rw [quantum_actual,quantum_actual]; rfl

theorem resetB_retains (p : Preparation model) :
    geometry model (actualState model (resetB p))=geometry model (actualState model p) := by
  rw [geometry_actual,geometry_actual]
  have hM (c : Process.Qubit) : (resetB p).val.mediator.matrix c c=p.val.mediator.matrix c c := by
    change Matrix.diagonal (fun i => p.val.mediator.matrix i i) c c=p.val.mediator.matrix c c
    rw [Matrix.diagonal_apply_eq]
  apply Prod.ext
  · apply congrArg Sum.inl
    funext c
    exact congrArg Complex.re (hM c)
  · exact Prod.ext (funext hM) rfl

/-- Exact sections are earned on their designated faces, without claiming the
coarse parent pair determines coherent M on the whole carrier. -/
theorem formedA_injective (j k : State model) (hj : j∈formedA model) (hk : k∈formedA model)
    (he : quantum model j=quantum model k) : j=k := by
  obtain ⟨p,hp,rfl⟩ := hj
  obtain ⟨q,hq,rfl⟩ := hk
  rw [quantum_actual,quantum_actual] at he
  have hAB := congrArg Prod.fst he
  have hBranch := congrArg (fun v : QValue => v.2.1) he
  change (fun c => Process.branch p.val.target c)=(fun c => Process.branch q.val.target c) at hBranch
  change PositiveBusBridge.cz*p.val.matter.matrix*PositiveBusBridge.czᴴ=
    PositiveBusBridge.cz*q.val.matter.matrix*PositiveBusBridge.czᴴ at hAB
  apply Subtype.ext
  apply Prod.ext
  · change (FrozenCarrier.nativeOutput PositiveBusBridge.core p.val).matrix=
      (FrozenCarrier.nativeOutput PositiveBusBridge.core q.val).matrix
    rw [PositiveBusBridge.native_matrix,PositiveBusBridge.native_matrix,hAB,hp,hq]
  · change switch p.val.target (FrozenCarrier.orderControl PositiveBusBridge.core p.val).matrix=
      switch q.val.target (FrozenCarrier.orderControl PositiveBusBridge.core q.val).matrix
    rw [PositiveBusBridge.control_matrix,PositiveBusBridge.control_matrix,hp,hq]
    change (Parents.halfData p.val.target p.val.target_normalized).matrix=
      (Parents.halfData q.val.target q.val.target_normalized).matrix
    rw [Parents.halfData_matrix,Parents.halfData_matrix,congrFun hBranch 0,congrFun hBranch 1]

theorem formedB_injective (j k : State model) (hj : j∈formedB model) (hk : k∈formedB model)
    (he : geometry model j=geometry model k) : j=k := by
  obtain ⟨p,hrho,hpsi,hdiag,rfl⟩ := hj
  obtain ⟨q,grho,gpsi,gdiag,rfl⟩ := hk
  rw [geometry_actual,geometry_actual] at he
  have hD := congrArg (fun v : GValue model => v.2.1) he
  have hM : p.val.mediator.matrix=q.val.mediator.matrix := by
    ext i r
    by_cases hir : i=r
    · subst r; exact congrFun hD i
    · rw [hdiag i r hir,gdiag i r hir]
  apply Subtype.ext
  change FrozenCarrier.jointReadout PositiveBusBridge.core p.val=
    FrozenCarrier.jointReadout PositiveBusBridge.core q.val
  rw [PositiveBusBridge.joint_return,PositiveBusBridge.joint_return,hrho,grho,hpsi,gpsi,hM]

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
  refine ⟨resetB (preparationOf (Classical.choose a.property)),rfl,rfl,?_,rfl⟩
  intro i k hik
  change Matrix.diagonal
    (fun c => (preparationOf (Classical.choose a.property)).val.mediator.matrix c c) i k=0
  exact Matrix.diagonal_apply_ne _ hik

theorem liftA_fixes (j : State model) (hj : j∈formedA model) : liftA ⟨quantum model j,j,rfl⟩=j :=
  formedA_injective _ _ (liftA_formed _) hj (liftA_section _)
theorem liftB_fixes (j : State model) (hj : j∈formedB model) : liftB ⟨geometry model j,j,rfl⟩=j :=
  formedB_injective _ _ (liftB_formed _) hj (liftB_section _)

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
      (∀ a b,(Sum.inl a : Claim model)≠Sum.inr b)
    residualPasses := fun _ : Unit => ∀ j,
      quantumObject model (dephaseObject model j.val)=quantum model j ∧
      geometryObject model (dephaseObject model j.val)=geometry model j }
  liftA := liftA
  liftB := liftB
  liftR := liftR
  formedA := formedA model
  formedB := formedB model
  formedR := Set.univ
  action _ := PositiveBusBridge.action
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Full restored-M quantum bus; arbitrary AB and complex target; coherent positive-sector M"
  auditEntries := [6151]

theorem package_matching : Matching model package := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact PositiveBusBridge.actual_coupled_action

theorem package_sections : package.Sections := ⟨liftA_section,liftB_section,liftR_section⟩
theorem package_ER (j : State model) : package.ER j=j :=
  Subtype.ext (liftR_section ⟨represented model j,j,rfl⟩)
theorem package_formed : package.Formed := ⟨liftA_fixes,liftB_fixes,fun j _ => package_ER j⟩

theorem package_exact : package.laws.Exact := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl⟩,⟨⟨liftA_fixes,liftB_fixes⟩,
    ⟨quantumObject_dephaseObject model,geometryObject_dephaseObject model⟩,
    ⟨fun _ => rfl,fun _ => rfl⟩,
    ⟨Sum.inl_injective,Sum.inr_injective,by intro a b h; cases h⟩,?_⟩⟩
  intro u j
  exact ⟨quantumObject_dephaseObject model j.val,geometryObject_dephaseObject model j.val⟩

theorem package_routes : package.ProtocolRoutes :=
  ⟨fun j => (PositiveBusBridge.actual_coupled_action j).symm,
    fun j => (PositiveBusBridge.actual_coupled_action j).symm⟩
theorem package_declared : package.Declared := by
  constructor
  · change "Full restored-M quantum bus; arbitrary AB and complex target; coherent positive-sector M" ≠ ""
    intro h
    have hx := congrArg String.isEmpty h
    change false=true at hx
    cases hx
  · change ([6151] : List ℕ) ≠ []
    intro h
    cases h

theorem actual_BaseLawful : BaseLawful model package := by
  refine ⟨package_matching,package_sections,package_formed,package_exact,package_routes,package_declared,?_⟩
  intro j
  rw [package_ER]
  exact ⟨rfl,rfl⟩

/-- Literal frozen source plan, with all AB/target/M inputs independently variable. -/
theorem actual_source_independence : (sourcePlan model).Independent (quantum model) (geometry model) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨p,hp⟩ := j.property
    refine ⟨(⟨⟨p.val.matter,trivial⟩,
      ⟨⟨p.val.target,p.val.target_normalized⟩,trivial⟩⟩,
      ⟨p.val.mediator,p.property.2.2⟩,()),Subtype.ext ?_⟩
    exact hp
  · intro a b u
    let p := seedPreparation model a b
    have he := PositiveBusBridge.quantum_parent_noninterference p (resetA p) rfl rfl
    change ((FrozenCarrier.quantumParent PositiveBusBridge.core p.val).1,
      (FrozenCarrier.quantumParent PositiveBusBridge.core p.val).2,deltaD model.spectral)=_
    rw [he]
    rfl
  · intro a b u
    let p := seedPreparation model a b
    let q := {FrozenCarrier.referencePreparation PositiveBusBridge.core with mediator := b.val}
    have he := PositiveBusBridge.geometry_parent_noninterference p.val q rfl
    change ((FrozenCarrier.geometryParent PositiveBusBridge.core p.val).1,
      (FrozenCarrier.geometryParent PositiveBusBridge.core p.val).2,
      model.force.potential,deltaN model.spectral)=_
    rw [he]
    rfl

def point (d : Parents.Data) : State model :=
  Product.fromProduct ((FrozenCarrier.referencePreparation PositiveBusBridge.core).matter,d.point)

theorem point_quantum (rho : Density Classification.Path) (W : Parents.Nominal) :
    quantum model (Product.fromProduct (rho,W))=
      (PositiveBusBridge.cz*rho.matrix*PositiveBusBridge.czᴴ,Parents.qQ W,deltaD model.spectral) :=
  Product.product_quantum _

theorem point_geometry (rho : Density Classification.Path) (W : Parents.Nominal) :
    geometry model (Product.fromProduct (rho,W))=
      (.inl (fun c => (Parents.qG W c).re),Parents.qG W,
        model.force.potential,deltaN model.spectral) := by
  have hnative := congrArg (fun v : GValue PositiveBusBridge.model => v.1)
    (Product.product_geometry (rho,W))
  have hweights := congrArg (fun v : GValue PositiveBusBridge.model => v.2.1)
    (Product.product_geometry (rho,W))
  exact Prod.ext hnative (Prod.ext hweights rfl)

theorem sibling_quantum_split : SplitPair (quantum model) (geometry model) := by
  refine ⟨point (Parents.sourceData Parents.weightThird),point (Parents.sourceData Parents.weightTwoThirds),?_,?_⟩
  · simp only [point,point_quantum]
    have hw (W : Parents.Nominal) : (Parents.sourceData W).point=W :=
      Subtype.ext (Parents.sourceData_matrix W).symm
    rw [hw,hw,Parents.weight_split_equal_quantum]
  · intro he
    have hg := congrArg (fun v : GValue model => v.2.1) he
    simp only [point,point_geometry] at hg
    have hw (W : Parents.Nominal) : (Parents.sourceData W).point=W :=
      Subtype.ext (Parents.sourceData_matrix W).symm
    rw [hw,hw] at hg
    exact Parents.weight_split_different_geometry hg

theorem sibling_geometry_split : SplitPair (geometry model) (quantum model) := by
  refine ⟨point (Parents.sourceData Parents.targetZero),point (Parents.sourceData Parents.targetOne),?_,?_⟩
  · simp only [point,point_geometry]
    have hw (W : Parents.Nominal) : (Parents.sourceData W).point=W :=
      Subtype.ext (Parents.sourceData_matrix W).symm
    rw [hw,hw,Parents.target_split_equal_geometry]
  · intro he
    have hq := congrArg (fun v : QValue => v.2.1) he
    simp only [point,point_quantum] at hq
    have hw (W : Parents.Nominal) : (Parents.sourceData W).point=W :=
      Subtype.ext (Parents.sourceData_matrix W).symm
    rw [hw,hw] at hq
    exact Parents.target_split_different_quantum hq

theorem actual_package_join : package.PackageJoin := by
  refine ⟨package_sections,package_formed,package_exact,package_routes,?_⟩
  exact ⟨(siblings_iff_opposite_splits _ _).mpr ⟨sibling_quantum_split,sibling_geometry_split⟩,
    ⟨liftA_section,liftB_section⟩,⟨liftA_fixes,liftB_fixes⟩,package_declared,
    ⟨fun X => (quantumObject model X,geometryObject model X),fun _ => rfl⟩⟩

/-- Full native comparison: the extra AB density remains, original L3 order
refinement is classicalized, and no copied M coherence survives this lens. -/
theorem comparison_product (rho : Density Classification.Path) (W : Parents.Nominal) :
    comparison model (Product.fromProduct (rho,W))=
      ((PositiveBusBridge.cz*rho.matrix*PositiveBusBridge.czᴴ) ⊗ₖ
        Matrix.diagonal (Parents.qG W),dephase W.val) := by
  apply Prod.ext
  · change nativeOrderPinch model (Product.fromProduct (rho,W)).val.1=_
    change nativeOrderPinch model (FrozenCarrier.nativeOutput PositiveBusBridge.core
      (Product.productPreparation (rho,W)).val).matrix=_
    change nativeOrderPinch PositiveBusBridge.model
      (FrozenCarrier.nativeOutput PositiveBusBridge.core (Product.productPreparation (rho,W)).val).matrix=_
    rw [PositiveBusBridge.pinched_native]
    apply congrArg (fun M : CMatrix Process.Qubit Process.Qubit =>
      (PositiveBusBridge.cz*rho.matrix*PositiveBusBridge.czᴴ) ⊗ₖ M)
    apply congrArg Matrix.diagonal
    funext c
    have he := Parents.qG_point (Parents.sourceData W) c
    have hw : (Parents.sourceData W).point=W := Subtype.ext (Parents.sourceData_matrix W).symm
    rw [hw] at he
    exact he.symm
  · exact congrArg dephase (Product.fromProduct_process (rho,W))

def coherent : State model :=
  Product.fromProduct (Classification.productInput,WitnessModel.referenceData.point)
def classical : State model :=
  Product.fromProduct (Classification.productInput,WitnessModel.dephasedData.point)

/-- The positive strict pair uses the SAME AB input and source point as the
observed GIE experiment, while the complete allowed regime remains variable. -/
theorem coherent_is_observed_point : coherent.val=
    FrozenCarrier.jointReadout model.core model.point := by
  apply Prod.ext
  · rw [coherent,Product.fromProduct_native]
    change (PositiveBusBridge.cz*Classification.productInput.matrix*PositiveBusBridge.czᴴ) ⊗ₖ
      (Parents.sourceData WitnessModel.referenceData.point).control.matrix=
        (FrozenCarrier.nativeOutput PositiveBusBridge.core model.point).matrix
    rw [PositiveBusBridge.native_matrix]
    apply congrArg (fun M : CMatrix Process.Qubit Process.Qubit =>
      (PositiveBusBridge.cz*Classification.productInput.matrix*PositiveBusBridge.czᴴ) ⊗ₖ M)
    exact Product.control_unique (Parents.sourceData WitnessModel.referenceData.point)
      WitnessModel.referenceData (Parents.sourceData_matrix _).symm
  · rw [coherent,Product.fromProduct_process]
    change switch WitnessModel.target WitnessModel.control.matrix=
      switch WitnessModel.target (FrozenCarrier.orderControl PositiveBusBridge.core model.point).matrix
    rw [PositiveBusBridge.control_matrix]
    rfl

theorem strict_same_parents : quantum model coherent=quantum model classical ∧
    geometry model coherent=geometry model classical := by
  constructor
  · rw [coherent,classical,point_quantum,point_quantum,WitnessModel.reference_same_parents.1]
  · rw [coherent,classical,point_geometry,point_geometry,WitnessModel.reference_same_parents.2]

theorem strict_same_comparison : comparison model coherent=comparison model classical := by
  rw [coherent,classical,comparison_product,comparison_product,
    WitnessModel.reference_same_parents.2]
  exact Prod.ext rfl WitnessModel.reference_same_refinement

theorem actual_strict_values : assayValue model assay coherent=-(1/16 : ℝ) ∧
    assayValue model assay classical=31/16 := by
  rw [Frame.assay_original_trace,Frame.assay_original_trace]
  change (WitnessModel.readout (Product.fromProduct (_,WitnessModel.referenceData.point)).val.2).re=_ ∧
    (WitnessModel.readout (Product.fromProduct (_,WitnessModel.dephasedData.point)).val.2).re=_
  rw [Product.fromProduct_process,Product.fromProduct_process]
  simpa [WitnessModel.reference_matrix,WitnessModel.dephased_matrix,
    WitnessModel.coherent_value,WitnessModel.classical_value]

def strictData : StrictData model where
  package := package
  namedRefinement := comparison model
  schedule := schedule model
  program _ := []
  probe := assayValue model assay
  sources := sourcePlan model
  preparationCost := 1
  readoutCost := assayCost model assay-1
  unitCost _ := 1
  paid _ := assayCost model assay
  allowance _ := model.capacity
  costUnit := "adopted apparatus invocations"

/-- A fixed-AB slice of the FULL carrier transports the already accepted
original L3 certificate; the state space itself still contains every AB density. -/
def nominalSlice (n : Nominal.PositiveCarrier) : State model :=
  Product.fromProduct ((FrozenCarrier.referencePreparation PositiveBusBridge.core).matter,
    Nominal.positiveRepresent n)

theorem nominal_probe_return (n : Nominal.PositiveCarrier) :
    strictData.observable (nominalSlice n)=Nominal.Join.Funded.candidate.observable n := by
  change assayValue model assay (nominalSlice n)=_
  rw [Frame.assay_original_trace]
  change (WitnessModel.readout (Product.fromProduct
    ((FrozenCarrier.referencePreparation PositiveBusBridge.core).matter,
      Nominal.positiveRepresent n)).val.2).re=_
  rw [Product.fromProduct_process]
  exact (Nominal.Join.Funded.certificate_observed n).symm

/-- Every bus state has precisely the same order process as an actual prepared
member of the accepted original operational regime. AB is retained separately. -/
def nominalOf (j : State model) : Nominal.PositiveCarrier :=
  Nominal.fromProcess (stateEquiv j).2

theorem nominalOf_process (j : State model) :
    (Nominal.positiveRepresent (nominalOf j)).val=j.val.2 := by
  rw [nominalOf,Nominal.from_process_return]
  have he := congrArg (fun k : State model => k.val.2) (Product.actual_product_return j)
  change (Product.fromProduct (Product.stateEquiv j)).val.2=j.val.2 at he
  rw [Product.fromProduct_process] at he
  exact he

/-- The new finite signed assay is the expectation of the already accepted
complete, trusted local-instrument experiment, on the SAME order process. -/
theorem actual_operational_assay_return (j : State model) :
    assayValue model assay j=OriginalStrictWitness.terminalProbe (nominalOf j) := by
  rw [Frame.assay_original_trace,OriginalStrictWitness.terminal_probe_trace,nominalOf_process]

theorem actual_operational_reports (j : State model) (r : ProductFrame.Settings) :
    (∀ a b f : Process.Qubit,0≤OriginalStrictWitness.contextMass (nominalOf j) r a b f) ∧
    (∑ a : Process.Qubit,∑ b : Process.Qubit,∑ f : Process.Qubit,
      OriginalStrictWitness.contextMass (nominalOf j) r a b f)=1 :=
  OriginalStrictWitness.context_complete_reports _ _

/-- The accepted compiled local protocol keeps its OWN actual primitive ledger.
Its 20481 calls and the frozen 8193-call normalized-query inventory are distinct
accounting interfaces; this theorem does not identify their cost units. -/
theorem accepted_compiled_assay_payment (s : Operational.Experiments.Schedule) :
    Nominal.Join.Funded.candidate.cost s=20481 ∧
    Nominal.Join.Funded.candidate.paid s=20481 ∧
    Nominal.Join.Funded.candidate.allowance s=32768 ∧
    Nominal.Join.Funded.candidate.BudgetPaid :=
  ⟨Nominal.Join.Funded.cost_return s,Nominal.Join.Funded.paid_return s,rfl,
    OriginalStrictWitness.original_strict_certificate.2.2.2⟩

theorem nominal_parent_fibers (n k : Nominal.PositiveCarrier)
    (h : pair Nominal.quantumParent Nominal.geometryParent n=
      pair Nominal.quantumParent Nominal.geometryParent k) :
    pair (quantum model) (geometry model) (nominalSlice n)=
      pair (quantum model) (geometry model) (nominalSlice k) := by
  have hA := (Nominal.quantum_parent_eq_iff n k).mp (congrArg Prod.fst h)
  have hB := (Nominal.geometry_parent_eq_iff n k).mp (congrArg Prod.snd h)
  apply Prod.ext
  · change quantum model (nominalSlice n)=quantum model (nominalSlice k)
    rw [nominalSlice,nominalSlice,point_quantum,point_quantum,hA]
  · change geometry model (nominalSlice n)=geometry model (nominalSlice k)
    rw [nominalSlice,nominalSlice,point_geometry,point_geometry,hB]

/-- Substantive certificate reuse: obtain a split from the accepted full
original certificate and lift it along the proved parent/probe squares. -/
theorem transported_original_strictness :
    StrictObservable (quantum model) (geometry model) strictData.observable := by
  have hs : StrictObservable Nominal.quantumParent Nominal.geometryParent
      Nominal.Join.Funded.candidate.observable :=
    OriginalStrictWitness.original_strict_certificate.2.1.2.1
  obtain ⟨n,k,hp,ho⟩ := (strict_iff_pair_split _ _ _).mp hs
  apply (strict_iff_pair_split _ _ _).mpr
  refine ⟨nominalSlice n,nominalSlice k,nominal_parent_fibers n k hp,?_⟩
  rw [nominal_probe_return,nominal_probe_return]
  exact ho

theorem actual_antiProduct : strictData.AntiProduct := by
  refine ⟨⟨fun X => (quantumObject model X,geometryObject model X),fun j =>
    Prod.ext (comparison_parent_return model j).1 (comparison_parent_return model j).2⟩,?_,?_,?_⟩
  · exact transported_original_strictness
  · apply (not_factorsOnImage_iff_split _ _).mpr
    refine ⟨coherent,classical,strict_same_comparison,?_⟩
    change assayValue model assay coherent≠assayValue model assay classical
    rw [actual_strict_values.1,actual_strict_values.2]; norm_num
  · change ¬FactorsOnImage (schedule model) (assayValue model assay)
    rintro ⟨f,hf⟩
    have hs (j k : State model) :
        (⟨schedule model j,j,rfl⟩ : Set.range (schedule model))=⟨schedule model k,k,rfl⟩ := by
      apply Subtype.ext
      rfl
    have he := (hf coherent).trans ((congrArg f (hs coherent classical)).trans (hf classical).symm)
    rw [actual_strict_values.1,actual_strict_values.2] at he
    norm_num at he

theorem actual_budget : strictData.BudgetPaid := by
  refine ⟨by decide,?_⟩
  intro j
  change 1+(assayCost model assay-1)≤assayCost model assay ∧ assayCost model assay≤32768
  rw [Frame.actual_assay_cost]
  norm_num

theorem actual_strict_certificate : strictData.Certificate :=
  ⟨actual_package_join,actual_antiProduct,actual_source_independence,actual_budget⟩

theorem actual_preparation_return : PreparationReturn model := by
  intro j
  obtain ⟨p,hp⟩ := j.property
  exact ⟨p,Subtype.ext hp⟩

def debit : Fin (assayCost model assay) ↪ Fin model.capacity :=
  ⟨Fin.castLE (by change assayCost model assay≤32768; rw [Frame.actual_assay_cost]; norm_num),
    by intro i j h; apply Fin.ext; exact congrArg (fun x : Fin model.capacity => x.val) h⟩

/-- Literal full P_Join, including source/recognition/assay/debit/cost fields. -/
theorem actual_JoinPredicate : JoinPredicate model := by
  refine ⟨Physics.actual_shared_temporal,assay,strictData,package_matching,rfl,rfl,
    fun _ => rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,rfl,⟨debit,trivial⟩,
    Frame.actual_quantum_recognition,Frame.actual_geometry_recognition,
    actual_preparation_return,actual_strict_certificate⟩

theorem actual_admitted : admitted Physics.row model := by
  refine ⟨trivial,?_,?_,?_⟩
  · apply (PositiveBusBridge.allowed_iff _).mpr
    intro c
    change 0 < (WitnessModel.control.matrix c c).re
    rw [WitnessModel.control_entry]
    norm_num
  · intro c X h a b
    exact StarSubalgebra.mem_top
  · intro q hq
    have hlegal := Frame.actual_menu_legal q hq
    cases q with
    | native E => exact hlegal
    | order E => exact hlegal

theorem actual_compatible : model∈B Physics.row :=
  ⟨actual_admitted,Physics.actual_source_hypotheses .gpt,Physics.actual_observations⟩

theorem actual_within_original_family : refinementFamily.Within model := by
  refine ⟨Physics.actual_mediated_design,?_⟩
  change 2+2+4+0+0+model.menu.length≤32768
  rw [Frame.actual_menu_size]
  decide

theorem actual_guard : GuardLaw Physics.row model :=
  ⟨⟨1,Physics.actual_force_derivative⟩,
    fun _ => ⟨OriginalNullWitness.actual_zych_law,Physics.actual_shared_temporal⟩,
    fun _ => ⟨OriginalNullWitness.actual_spectral_law,Physics.actual_hybrid_coupling⟩,
    model,actual_within_original_family⟩

/-- ONE original positive strict-JOIN witness. This is membership, not a
singleton supported set, semantic coverage, or a conclusive row report. -/
theorem original_positive_strict_row :
    model∈B Physics.row ∧ certificate Physics.row .join model ∧
    Label.join∈V Physics.row :=
  ⟨actual_compatible,actual_JoinPredicate,model,actual_compatible,actual_JoinPredicate⟩

/-- Same fixed family and horizon; no whole-family or whole-row claim. -/
theorem original_positive_family_delivery :
    model∈B Physics.row ∧ BaseLawful model package ∧
    refinementFamily.Within model ∧ GuardLaw Physics.row model ∧ JoinPredicate model ∧
    forceSignal model=1 ∧ entanglementSignal model=1/2 ∧
    (∀ z,bellMass model model.point z=if z=0 then 1 else 0) ∧
    (∀ z,bellScore model model.point z=0) ∧ Label.join∈V Physics.row :=
  ⟨actual_compatible,actual_BaseLawful,actual_within_original_family,actual_guard,
    actual_JoinPredicate,Physics.actual_force_signal,Physics.actual_negativity,
    Physics.actual_bell_mass,Physics.actual_bell_score,original_positive_strict_row.2.2⟩

end SixBirdsQGGR.Verdict.PositivePackage.Core
end

#print axioms SixBirdsQGGR.Verdict.PositivePackage.Core.actual_BaseLawful
#print axioms SixBirdsQGGR.Verdict.PositivePackage.Core.actual_source_independence
#print axioms SixBirdsQGGR.Verdict.PositivePackage.Core.actual_strict_certificate
#print axioms SixBirdsQGGR.Verdict.PositivePackage.Core.actual_JoinPredicate
#print axioms SixBirdsQGGR.Verdict.PositivePackage.Core.original_positive_strict_row
#print axioms SixBirdsQGGR.Verdict.PositivePackage.Core.original_positive_family_delivery
