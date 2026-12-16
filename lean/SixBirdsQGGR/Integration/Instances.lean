import SixBirdsQGGR.Integration.FiniteTheorem
import SixBirdsQGGR.Integration.TensorGraph
import SixBirdsQGGR.Join.Instances
import SixBirdsQGGR.Adequacy.HermitianAdapter
import SixBirdsQGGR.Adequacy.PSDEnergyFactorization
import SixBirdsQGGR.Codes.Code8Complementarity

/-! ORIGINAL INT.INSTANCE: constructed finite objects and their actual adapters.
SOURCE ONLY, pending root qualification of this and the frozen component sources.
The8D dynamic family,16D matter family, tensor alpha0 state and fixed census
are separate inputs with the stated adapters. No identification of all their
states, regions, protocols or ensemble scales is asserted. No conclusion is
an assumed field of a new input record. -/
noncomputable section
open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder
open scoped MatrixOrder Matrix.Norms.L2Operator Classical
open Filter Topology
namespace SixBirdsQGGR.Integration.Instances
open QuantumObservability

/-- Fixed nonflat common bond parameter, real tangent and declared nats scale. -/
def reference : ℝ := 1/4
theorem reference_legal : reference ∈ Set.Icc (0:ℝ) 1 := by norm_num [reference]
theorem reference_interior : reference ∈ Set.Ioo (0:ℝ) 1 := by norm_num [reference]

def graphState : Density (TensorGraph.A × TensorGraph.B) := TensorGraph.boundary reference reference_legal

def matter : Density (Fin 4) :=
  (TensorGraph.matterBond reference reference_legal).reindex finProdFinEquiv

def code8GraphInput : Density (Fin 8) :=
  (TensorGraph.matterBond reference reference_legal).encode TensorGraph.logicalMatter TensorGraph.logicalMatter_isometry

def code16Input : Density (Fin 16) := SAU.bInput matter SAU.bOne

theorem actual_code_graph_state : TensorGraph.codeToGraph * (Code8.encodeDensity code8GraphInput).matrix *
    TensorGraph.codeToGraphᴴ = graphState.matrix :=
  TensorGraph.code_bond_boundary reference reference_legal

/-- All boundary complex readouts, on the actual alpha0 code input and actual
fixed support partial isometry. The whole36D physical space is not its domain. -/
theorem actual_code_graph_readout (O : CMatrix (TensorGraph.A × TensorGraph.B) (TensorGraph.A × TensorGraph.B)) :
    Matrix.trace (O*(TensorGraph.codeToGraph*(Code8.encodeDensity code8GraphInput).matrix*TensorGraph.codeToGraphᴴ)) =
      Matrix.trace (O*graphState.matrix) := by rw [actual_code_graph_state]

/-! Component1: actual8D future-native witness, independent nonlinear target,
and independently declared traceless-HS linear probe. -/

def initialOne : Density (Fin 8) := SAU.aInput SAU.aOne
def initialZero : Density (Fin 8) := SAU.aInput SAU.aZero

theorem same_current_q : CodeObservability.q FamilyA.sector initialOne = CodeObservability.q FamilyA.sector initialZero :=
  SAU.a_q_constant SAU.aOne SAU.aZero

theorem actual_future_gap :
    Strictness.expectation (HS.toMatrix Recombination.nativeZZ)
        (forwardDensity Recombination.protocol Recombination.word initialOne) -
      Strictness.expectation (HS.toMatrix Recombination.nativeZZ)
        (forwardDensity Recombination.protocol Recombination.word initialZero) = 1 := by
  rw [← CodeObservability.density_difference_trace,stateOfDensity_forward,stateOfDensity_forward,
    difference_after_forward,Recombination.ordered_pullback]
  simpa only [initialOne,initialZero,SAU.aInput,SAU.aOne,SAU.aZero,sub_zero] using
    Recombination.difference_x 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem actual_future_visibility : CodeObservability.W0 FamilyA.sector < CodeObservability.Wstar Recombination.protocol FamilyA.sector := by
  apply CodeObservability.future_visible_strict Recombination.protocol FamilyA.sector initialOne initialZero
    same_current_q Recombination.word Recombination.nativeZZ Recombination.nativeZZ_mem
  rw [actual_future_gap]
  norm_num

/-- This target is the actual native physical code/mediator/reduction/PT trace
norm readout. Its gap is proved independently of actual_future_gap. -/
def target8 (ρ : Density (Fin 8)) : ℝ := negativity (TwoQubit.partialTranspose
  (CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
    (Density.basis (0:Fin 1)).matrix ρ.matrix))

theorem actual_target_endpoints : target8 initialOne = 1/2 ∧ target8 initialZero = 0 := by
  constructor
  · change target8 (SAU.aInput SAU.aOne)=1/2
    rw [target8,CodeMediation.familyA_physical_target]
    norm_num [SAU.aOne]
  · change target8 (SAU.aInput SAU.aZero)=0
    rw [target8,CodeMediation.familyA_physical_target]
    norm_num [SAU.aZero]

theorem independent_target_blindness (predictor : CMatrix (Fin 8) (Fin 8) → ℝ) :
    (1/4:ℝ) ≤ max |target8 initialOne-predictor (CodeObservability.q FamilyA.sector initialOne)|
      |target8 initialZero-predictor (CodeObservability.q FamilyA.sector initialZero)| := by
  have h := CodeObservability.target_blindness FamilyA.sector initialOne initialZero same_current_q target8 id
    (1/2) (by
      change (1/2:ℝ)=|target8 initialOne-target8 initialZero|
      rw [actual_target_endpoints.1,actual_target_endpoints.2]
      norm_num)
    (by norm_num) predictor
  rw [show (1/4:ℝ)=(1/2)/2 by norm_num]
  exact h.1

/-- Genuine finite scalar linear probe on the actual traceless-HS carrier.
This is not the nonlinear negativity target. -/
def linearProbe : HS.TracelessSpace (Fin 8) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  Adequacy.PSDEnergyFactorization.analysis (fun _ : Fin 1 => Adequacy.FamilyAProbe.perturbation)

theorem actual_hidden_linear_direction :
    ¬ (Adequacy.native FamilyA.sector).ker ≤ linearProbe.ker := by
  intro h
  have hz := h (show Adequacy.FamilyAProbe.perturbation ∈
      (Adequacy.native FamilyA.sector).ker from Adequacy.FamilyAProbe.hidden)
  have he := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hz
  change inner ℝ Adequacy.FamilyAProbe.perturbation Adequacy.FamilyAProbe.perturbation = 0 at he
  rw [Adequacy.FamilyAProbe.norm_squared] at he
  norm_num at he

/-- Uses the FINAL CodeObservability009 conclusion and jointResidual carrier. -/
theorem actual_linear_repair : CodeObservability.LinearRepairConclusion FamilyA.sector linearProbe :=
  CodeObservability.linear_residual_repair FamilyA.sector linearProbe actual_hidden_linear_direction

/-- Both original state families and both actual original physical code
adapters, with all family parameters retained. The16D matter input is now the
same actual Schmidt matter state used by the tensor alpha0 adapter. -/
theorem both_actual_family_returns :
    (∀ p : SAU.AParameter, negativity (TwoQubit.partialTranspose
      (CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
        (Density.basis (0:Fin 1)).matrix (SAU.aInput p).matrix)) = |SAU.aCoherence p|/2) ∧
    (∀ p : SAU.BParameter, negativity (TwoQubit.partialTranspose
      (CodeMediation.physicalPathOutput16 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
        (Density.basis (0:Fin 1)).matrix (SAU.bInput matter p).matrix)) =
          max 0 ((3*SAU.bCoherence matter p-1)/4)) ∧
    SAU.Certificate SAU.familyA (1/8) ∧ SAU.Certificate (SAU.familyB matter) (1/8) :=
  CodeObservability.both_family_returns matter (1/8) (by norm_num)

/-- Every finite word in the accepted two-opcode8D alphabet, whole physical
CPTP extensions and ALL complex compressed readouts retain their native return. -/
theorem code8_all_words (word : List Recombination.Op) (A : CMatrix (Fin 8) (Fin 8))
    (O : CMatrix (Fin 8) (Fin 8)) :
    Matrix.trace (CodeInterface.encoded CodeMediation.encoding8 O *
      CodeInterface.run (fun c => CodeInterface.physicalChannel CodeMediation.encoding8 CodeMediation.encoding8_isometry
        (Recombination.protocol c)) word (CodeInterface.encoded CodeMediation.encoding8 A)) =
      Matrix.trace (O*CodeInterface.run Recombination.protocol word A) :=
  CodeInterface.word_readout_return CodeMediation.encoding8 CodeMediation.encoding8_isometry Recombination.protocol word A O

/-- Same supplied fixed controlled protocol on BOTH native logical carriers. -/
theorem both_native_mediator_outputs :
    CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
      (Density.basis (0:Fin 1)).matrix initialOne.matrix = (SAU.aOutput SAU.aOne).matrix ∧
    CodeMediation.physicalPathOutput16 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
      (Density.basis (0:Fin 1)).matrix code16Input.matrix = (SAU.bOutput matter SAU.bOne).matrix := by
  constructor
  · change CodeMediation.physicalPathOutput8 _ _ _ (SAU.aInput SAU.aOne).matrix = _
    rw [CodeMediation.physicalPathOutput8_return,CodeMediation.familyA_native_end_to_end]
  · change CodeMediation.physicalPathOutput16 _ _ _ (SAU.bInput matter SAU.bOne).matrix = _
    rw [CodeMediation.physicalPathOutput16_return,CodeMediation.familyB_native_end_to_end]

/-! Actual full-spectrum common-parameter consistency. The criterion concerns
matrix data, not equality of fitted entropy answers. -/

theorem matter_bond_matrix (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (TensorGraph.matterBond r hr).matrix = IsometricCut.pureMatrix (TensorGraph.bond r) := by
  change Matrix.vecMulVec (TensorGraph.schmidtVector r) (star (TensorGraph.schmidtVector r)) = _
  ext p q
  simp only [IsometricCut.pureMatrix,Matrix.vecMulVec_apply,
    Pi.star_apply,TensorGraph.schmidtVector,TensorGraph.bond,Matrix.diagonal_apply,TensorGraph.bondKet]

theorem matter_bond_marginal (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (TensorGraph.matterBond r hr).marginalRight.matrix = (TensorGraph.tau r hr).matrix := by
  change partialTraceRight (TensorGraph.matterBond r hr).matrix = _
  rw [matter_bond_matrix,IsometricCut.partialTrace_pureMatrix,TensorGraph.bond_gram]

/-- The16D matter data, independently selected from its legitimate density
family, are compatible exactly when their actual bond matrix agrees with the
graph bond matrix. The same criterion also fixes the alpha0 Code8 input. -/
def ParameterCompatible (graphParameter matterParameter : ℝ)
    (hg : graphParameter ∈ Set.Icc (0:ℝ) 1) (hm : matterParameter ∈ Set.Icc (0:ℝ) 1) : Prop :=
  (TensorGraph.matterBond matterParameter hm).marginalRight.matrix = (TensorGraph.tau graphParameter hg).matrix

theorem parameter_compatible_iff (rg rm : ℝ) (hg : rg ∈ Set.Icc (0:ℝ) 1)
    (hm : rm ∈ Set.Icc (0:ℝ) 1) : ParameterCompatible rg rm hg hm ↔ rm=rg := by
  rw [ParameterCompatible,matter_bond_marginal]
  constructor
  · intro h
    have he := congrArg (fun X : CMatrix TensorGraph.Bond TensorGraph.Bond => (X 1 1).re) h
    change rm=rg at he
    exact he
  · intro h
    subst rm
    rfl

theorem actual_parameters_consistent : ParameterCompatible reference reference reference_legal reference_legal :=
  (parameter_compatible_iff reference reference reference_legal reference_legal).mpr rfl

/-- Both isolated densities are normalized and the ordinary code/tensor
constructions are legal, yet this cross-component choice fails. -/
theorem incompatible_parameters :
    Matrix.trace (TensorGraph.boundary (1/4) (by norm_num)).matrix = 1 ∧
    Matrix.trace (SAU.bInput ((TensorGraph.matterBond (1/3) (by norm_num)).reindex finProdFinEquiv)
      SAU.bOne).matrix = 1 ∧
    ¬ ParameterCompatible (1/4) (1/3) (by norm_num) (by norm_num) := by
  refine ⟨Density.trace_one _,Density.trace_one _,?_⟩
  rw [parameter_compatible_iff]
  norm_num


/-! Component2: actual ModularInput on the accepted path and actual cut-edge
carrier. A harmless global clamp only extends the density objects away from
the physical open neighborhood; EVERY local tangent uses r=1/4+s*v there. -/
namespace ModularModel

def active := TensorGraph.spinCut true false true false
abbrev CutEdge := CutGraph.Edges TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false) active

def internalEdge : CutEdge := ⟨1,by change (1:ℝ)=1; rfl⟩

theorem cutEdge_eq (e : CutEdge) : e=internalEdge := by
  apply Subtype.ext
  rcases e with ⟨e,he⟩
  fin_cases e
  · change (0:ℝ)=1 at he
    norm_num at he
  · rfl
  · change (0:ℝ)=1 at he
    norm_num at he

instance cutEdge_unique : Unique CutEdge where
  default := internalEdge
  uniq := cutEdge_eq

abbrev CutSpace := ∀ e : CutEdge, TensorGraph.edgeSpace e.val

def cutCoordinates : CutSpace ≃ TensorGraph.Bond where
  toFun p := p internalEdge
  invFun i e := (cutEdge_eq e).symm ▸ i
  left_inv p := by
    funext e
    have he := cutEdge_eq e
    subst e
    rfl
  right_inv i := rfl

def left : CMatrix TensorGraph.A CutSpace := fun a p => TensorGraph.u a (cutCoordinates p)
def right : CMatrix TensorGraph.B CutSpace := fun b p => TensorGraph.w b (cutCoordinates p)

theorem left_isometry : IsEncoding left := by
  ext p q
  have h := congrArg (fun M : CMatrix TensorGraph.Bond TensorGraph.Bond => M (cutCoordinates p) (cutCoordinates q)) TensorGraph.u_isometry
  simpa only [left,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    cutCoordinates.injective.eq_iff] using h

theorem right_isometry : IsEncoding right := by
  ext p q
  have h := congrArg (fun M : CMatrix TensorGraph.Bond TensorGraph.Bond => M (cutCoordinates p) (cutCoordinates q)) TensorGraph.w_isometry
  simpa only [right,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    cutCoordinates.injective.eq_iff] using h

/-- All three full bond matrices, including the physical2D/4D capacity legs. -/
def edgeBond (r : ℝ) (e : Fin 3) : CMatrix (TensorGraph.edgeSpace e) (TensorGraph.edgeSpace e) := by
  refine Fin.cases (motive := fun e : Fin 3 =>
    CMatrix (TensorGraph.edgeSpace e) (TensorGraph.edgeSpace e)) ?_ ?_ e
  · exact Matrix.diagonal (fun _ => Replica.FiniteDesign.coefficient (Fin 2))
  · intro i
    refine Fin.cases (motive := fun i : Fin 2 =>
      CMatrix (TensorGraph.edgeSpace i.succ) (TensorGraph.edgeSpace i.succ)) ?_ ?_ i
    · exact TensorGraph.bond r
    · intro j
      refine Fin.cases (motive := fun j : Fin 1 =>
        CMatrix (TensorGraph.edgeSpace j.succ.succ) (TensorGraph.edgeSpace j.succ.succ)) ?_ ?_ j
      · exact Matrix.diagonal (fun _ => Replica.FiniteDesign.coefficient (Fin 4))
      · intro empty
        exact Fin.elim0 empty

theorem edgeBond_gram (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (e : Fin 3) :
    edgeBond r e*(edgeBond r e)ᴴ = (TensorGraph.edgeDensity r hr e).matrix := by
  fin_cases e
  · change (Matrix.diagonal (fun _ : Fin 2 => Replica.FiniteDesign.coefficient (Fin 2)))*
      (Matrix.diagonal (fun _ : Fin 2 => Replica.FiniteDesign.coefficient (Fin 2)))ᴴ =
        (Capacity.uniformDensity 2 (by norm_num)).matrix
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun _ : Fin 2 => Replica.FiniteDesign.coefficient (Fin 2)*
      star (Replica.FiniteDesign.coefficient (Fin 2))) = _
    rw [Replica.FiniteDesign.coefficient_square]
    change (Matrix.diagonal (fun _ : Fin 2 =>
      (Replica.FiniteDesign.dim (Fin 2):ℂ)⁻¹)) =
        Matrix.diagonal (fun _ : Fin 2 => ((( 2:ℝ)⁻¹:ℝ):ℂ))
    norm_num [Replica.FiniteDesign.dim]
  · exact TensorGraph.bond_gram r hr
  · change (Matrix.diagonal (fun _ : Fin 4 => Replica.FiniteDesign.coefficient (Fin 4)))*
      (Matrix.diagonal (fun _ : Fin 4 => Replica.FiniteDesign.coefficient (Fin 4)))ᴴ =
        (Capacity.uniformDensity 4 (by norm_num)).matrix
    rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal (fun _ : Fin 4 => Replica.FiniteDesign.coefficient (Fin 4)*
      star (Replica.FiniteDesign.coefficient (Fin 4))) = _
    rw [Replica.FiniteDesign.coefficient_square]
    change (Matrix.diagonal (fun _ : Fin 4 =>
      (Replica.FiniteDesign.dim (Fin 4):ℂ)⁻¹)) =
        Matrix.diagonal (fun _ : Fin 4 => ((( 4:ℝ)⁻¹:ℝ):ℂ))
    norm_num [Replica.FiniteDesign.dim]

theorem full_factorization (r : ℝ) :
    left*FiniteTensor.matrix (fun e : CutEdge => edgeBond r e.val)*right.transpose = TensorGraph.ket r := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,left,right,FiniteTensor.matrix]
  simp only [Fintype.prod_unique]
  change (∑ q : CutSpace, (∑ p : CutSpace,
      TensorGraph.u a (cutCoordinates p)*TensorGraph.bond r (cutCoordinates p) (cutCoordinates q)) *
      TensorGraph.w b (cutCoordinates q)) = _
  rw [← Equiv.sum_comp cutCoordinates.symm]
  simp only [Equiv.apply_symm_apply]
  simp_rw [← Equiv.sum_comp cutCoordinates.symm]
  simp only [Equiv.apply_symm_apply]
  rfl

def parameter (v s : ℝ) : ℝ :=
  if h : reference+s*v ∈ Set.Icc (0:ℝ) 1 then reference+s*v else reference

theorem parameter_legal (v s : ℝ) : parameter v s ∈ Set.Icc (0:ℝ) 1 := by
  unfold parameter
  split_ifs with h
  · exact h
  · exact reference_legal

theorem parameter_zero (v : ℝ) : parameter v 0 = reference := by
  simp [parameter,reference_legal]

theorem parameter_near (v : ℝ) : ∀ᶠ s in 𝓝 0,
    parameter v s=reference+s*v ∧ reference+s*v ∈ Set.Ioo (0:ℝ) 1 := by
  have hc : Continuous (fun s : ℝ => reference+s*v) := by fun_prop
  have hzero : (fun s : ℝ => reference+s*v) 0 ∈ Set.Ioo (0:ℝ) 1 := by
    simpa only [zero_mul,add_zero] using reference_interior
  filter_upwards [hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hzero)] with s hs
  exact ⟨dif_pos ⟨hs.1.le,hs.2.le⟩,hs⟩

def tangent : EntropyVariation.SelfAdjointMatrix TensorGraph.Bond :=
  ⟨Matrix.diagonal (fun i => ((![-1,1] : TensorGraph.Bond → ℝ) i : ℂ)),by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply,Matrix.conjTranspose_apply]⟩

def sourceTangent : ℝ →L[ℝ] EntropyVariation.SelfAdjointMatrix TensorGraph.Bond :=
  ContinuousLinearMap.toSpanSingleton ℝ tangent

def source (v s : ℝ) : EntropyVariation.SelfAdjointMatrix TensorGraph.Bond :=
  ModularCut.densitySelfAdjoint (TensorGraph.tau reference reference_legal)+s • (sourceTangent v)

theorem source_hasDerivAt (v : ℝ) : HasDerivAt (source v) (sourceTangent v) 0 := by
  have h := (hasDerivAt_const (0:ℝ)
    (ModularCut.densitySelfAdjoint (TensorGraph.tau reference reference_legal))).add
      ((hasDerivAt_id (0:ℝ)).smul_const (sourceTangent v))
  rw [one_smul,zero_add] at h
  exact h

theorem source_equals_density (v : ℝ) : ∀ᶠ s in 𝓝 0,
    ModularCut.densitySelfAdjoint (TensorGraph.tau (parameter v s) (parameter_legal v s)) = source v s := by
  filter_upwards [parameter_near v] with s hs
  apply Subtype.ext
  ext i j
  change (Matrix.diagonal (fun k => ((TensorGraph.probabilities (parameter v s) k : ℝ) : ℂ))) i j =
    (Matrix.diagonal (fun k => ((TensorGraph.probabilities reference k : ℝ) : ℂ)) +
      s • (v • tangent.val)) i j
  rw [hs.1]
  fin_cases i <;> fin_cases j <;>
    norm_num [TensorGraph.probabilities,tangent,Matrix.diagonal_apply] <;> push_cast <;> ring

/-- The family owns only raw matrices/densities. All its certification fields
are proved from the accepted finite tensor construction below. -/
def family (v : ℝ) : CutFirstLaw.Family TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false) active
    TensorGraph.edgeSpace TensorGraph.edgeSpace TensorGraph.edgeSpace TensorGraph.edgeSpace TensorGraph.A TensorGraph.B where
  τ s e := TensorGraph.edgeDensity (parameter v s) (parameter_legal v s) e
  J _ e := 1
  K _ e := 1
  small s e := edgeBond (parameter v s) e
  bond s e := edgeBond (parameter v s) e
  left _ := left
  right _ := right
  boundary s := TensorGraph.boundary (parameter v s) (parameter_legal v s)

theorem family_certified (v s : ℝ) : (family v).Certified s := by
  refine ⟨left_isometry,right_isometry,?_,?_,?_,?_,?_⟩
  · intro e
    change IsEncoding (1:CMatrix (TensorGraph.edgeSpace e) (TensorGraph.edgeSpace e))
    simp only [IsEncoding,Matrix.conjTranspose_one,Matrix.one_mul]
  · intro e
    change IsEncoding (1:CMatrix (TensorGraph.edgeSpace e) (TensorGraph.edgeSpace e))
    simp only [IsEncoding,Matrix.conjTranspose_one,Matrix.one_mul]
  · intro e
    change edgeBond (parameter v s) e =
      (1:CMatrix (TensorGraph.edgeSpace e) (TensorGraph.edgeSpace e))*edgeBond (parameter v s) e*
        (1:CMatrix (TensorGraph.edgeSpace e) (TensorGraph.edgeSpace e)).transpose
    simp only [Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one]
  · intro e; exact (edgeBond_gram _ (parameter_legal v s) e).symm
  · change IsometricCut.pureMatrix (TensorGraph.ket (parameter v s)) =
      IsometricCut.pureMatrix (left*FiniteTensor.matrix
        (fun e : CutEdge => edgeBond (parameter v s) e.val)*right.transpose)
    rw [full_factorization]

def bondTangent (e : Fin 3) : ℝ →L[ℝ] EntropyVariation.SelfAdjointMatrix (TensorGraph.edgeSpace e) := by
  refine Fin.cases (motive := fun e : Fin 3 =>
    ℝ →L[ℝ] EntropyVariation.SelfAdjointMatrix (TensorGraph.edgeSpace e)) ?_ ?_ e
  · exact 0
  · intro i
    refine Fin.cases (motive := fun i : Fin 2 =>
      ℝ →L[ℝ] EntropyVariation.SelfAdjointMatrix (TensorGraph.edgeSpace i.succ)) ?_ ?_ i
    · exact sourceTangent
    · intro j
      refine Fin.cases (motive := fun j : Fin 1 =>
        ℝ →L[ℝ] EntropyVariation.SelfAdjointMatrix (TensorGraph.edgeSpace j.succ.succ)) ?_ ?_ j
      · exact 0
      · intro empty
        exact Fin.elim0 empty

theorem bond_density_derivative (v : ℝ) (e : Fin 3) :
    HasDerivAt (fun s => ModularCut.densitySelfAdjoint ((family v).τ s e)) (bondTangent e v) 0 := by
  fin_cases e
  · change HasDerivAt (fun _ : ℝ =>
      ModularCut.densitySelfAdjoint (Capacity.uniformDensity 2 (by norm_num))) 0 0
    exact hasDerivAt_const (0:ℝ)
      (ModularCut.densitySelfAdjoint (Capacity.uniformDensity 2 (by norm_num)))
  · apply (source_hasDerivAt v).congr_of_eventuallyEq
    exact source_equals_density v
  · change HasDerivAt (fun _ : ℝ =>
      ModularCut.densitySelfAdjoint (Capacity.uniformDensity 4 (by norm_num))) 0 0
    exact hasDerivAt_const (0:ℝ)
      (ModularCut.densitySelfAdjoint (Capacity.uniformDensity 4 (by norm_num)))

theorem bond_positive (e : Fin 3) : (TensorGraph.edgeDensity reference reference_legal e).matrix.PosDef := by
  fin_cases e
  · change (Matrix.diagonal (fun _ : Fin 2 => ((( 2:ℝ)⁻¹:ℝ):ℂ))).PosDef
    apply Matrix.posDef_diagonal_iff.mpr; intro i; norm_num
  · change (Matrix.diagonal (fun i : Fin 2 => ((TensorGraph.probabilities reference i : ℝ):ℂ))).PosDef
    apply Matrix.posDef_diagonal_iff.mpr; intro i
    fin_cases i <;> norm_num [TensorGraph.probabilities,reference]
  · change (Matrix.diagonal (fun _ : Fin 4 => ((( 4:ℝ)⁻¹:ℝ):ℂ))).PosDef
    apply Matrix.posDef_diagonal_iff.mpr; intro i; norm_num

theorem actual_capacity_base (v : ℝ) : (family v).capacity 0 = TensorGraph.capacities (TensorGraph.c1 reference) := by
  have he (e : Fin 3) : (family v).capacity 0 e = Capacity.c1 (TensorGraph.edgeDensity reference reference_legal e) := by
    change vonNeumannEntropy (edgeBond (parameter v 0) e*(edgeBond (parameter v 0) e)ᴴ) = _
    rw [parameter_zero,edgeBond_gram]
    rfl
  exact (funext he).trans (TensorGraph.full_capacity_ledgers reference reference_legal).1

def input : ModularReplica.ModularInput (X := ℝ) (δ := TensorGraph.edgeSpace) (η := TensorGraph.edgeSpace)
    (μ := TensorGraph.edgeSpace) (ν := TensorGraph.edgeSpace)
    (α := fun _ : Fin 1 => TensorGraph.A) (β := fun _ : Fin 1 => TensorGraph.B) (ι := fun _ : Fin 1 => TensorGraph.Bond)
    TensorGraph.graph TensorGraph.terminals (fun _ => TensorGraph.region true false) (fun _ => active) where
  cut _ := family
  bondBase := TensorGraph.edgeDensity reference reference_legal
  bondTangent := bondTangent
  bondBase_eq _ v e := by
    change TensorGraph.edgeDensity (parameter v 0) (parameter_legal v 0) e =
      TensorGraph.edgeDensity reference reference_legal e
    congr 1
    exact parameter_zero v
  bondDerivative _ := bond_density_derivative
  bondPositive := bond_positive
  certified _ v := Filter.Eventually.of_forall (family_certified v)
  chamber _ v := by
    rw [actual_capacity_base]
    apply FiniteCuts.chamber_subset_rowChamber
    exact TensorGraph.quarter_unique_cuts.1
  sourceBase _ := TensorGraph.tau reference reference_legal
  sourceTangent _ := sourceTangent
  source _ := source
  sourceBase_eq _ v := by
    change ModularCut.densitySelfAdjoint (TensorGraph.tau reference reference_legal)+
      (0:ℝ) • (sourceTangent v) = _
    rw [zero_smul,add_zero]
  sourceDerivative _ := source_hasDerivAt
  sourcePositive _ := bond_positive 1
  sourceNormalized _ v := by
    filter_upwards [source_equals_density v] with s hs
    rw [← hs]
    exact (TensorGraph.tau (parameter v s) (parameter_legal v s)).trace_one
  wedge _ _ _ := TensorGraph.u
  wedgeTangent _ _ := 0
  wedgeDerivative _ v := hasDerivAt_const (0:ℝ) TensorGraph.u
  wedgeIsometry _ _ := Filter.Eventually.of_forall (fun _ => TensorGraph.u_isometry)
  factor _ v := by
    filter_upwards [source_equals_density v] with s hs
    change (TensorGraph.boundary (parameter v s) (parameter_legal v s)).marginalRight.matrix = _
    rw [TensorGraph.boundary_reduced]
    change TensorGraph.u*(TensorGraph.tau _ _).matrix*TensorGraph.uᴴ = _
    rw [← hs]
    rfl

/-- Literal M=YB and the full actual graph/capacity first laws, obtained by
APPLYING the frozen component to the constructed matrix input. -/
theorem actual_modular_component :
    (ModularReplica.M input) = (Matrix.of (fun (_ : Fin 1) e => CutGraph.incidence TensorGraph.graph TensorGraph.terminals
      (TensorGraph.region true false) active e))*(ModularReplica.B input) ∧
    (∀ a v, (ModularReplica.ambientM input) a v=(ModularReplica.M input) a v) ∧
    (∀ a v, deriv (input.cut a v).entropy 0 =
      ∑ e, CutGraph.incidence TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false) active e *
        deriv (fun s => (input.cut a v).capacity s e) 0) ∧
    (∀ a v, deriv (input.cut a v).entropy 0 =
      deriv (fun s => CutGraph.minCut TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false)
        ((input.cut a v).capacity s)) 0) ∧
    (∀ a v, deriv (input.cut a v).entropy 0 =
      ∑ e, CutGraph.incidence TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false) active e *
        deriv (fun s => Capacity.c1 ((input.cut a v).τ s e)) 0) :=
  ModularReplica.modular_component input

end ModularModel


/-! The normalized ensemble is instantiated at its actually supplied native
scale exp1. No all-real-q quantum EnsembleAdapter is manufactured from a
formal partition formula. The all-real-q CONDITIONAL theorem remains intact. -/
theorem actual_native_replica :
    (0 < (2/45:ℝ)) ∧
    TensorGraph.numerator reference = (2/45)*Replica.PositiveGluing.partitionQ TensorGraph.graph TensorGraph.terminals
      (TensorGraph.region true false) (TensorGraph.capacities (TensorGraph.c2 reference)) (Real.exp 1) ∧
    TensorGraph.denominator reference = (2/45)*Replica.PositiveGluing.partitionQ TensorGraph.graph TensorGraph.terminals
      ∅ (TensorGraph.capacities (TensorGraph.c2 reference)) (Real.exp 1) :=
  TensorGraph.actual_graph_moments reference reference_legal

theorem actual_normalized_replica_return :
    Replica.Normalization.annealed (Real.exp 1) (TensorGraph.numerator reference) (TensorGraph.denominator reference) =
      Replica.Normalization.normalizedPartition TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false)
        (TensorGraph.capacities (TensorGraph.c2 reference)) (Real.exp 1) :=
  TensorGraph.actual_annealed_return reference reference_legal

theorem actual_capacity_contract :
    TensorGraph.c2 reference < TensorGraph.c1 reference ∧
    |CutGraph.minCut TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false) (TensorGraph.capacities (TensorGraph.c1 reference))-
      CutGraph.minCut TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false) (TensorGraph.capacities (TensorGraph.c2 reference))| ≤
      ∑ e : Fin 3, |Capacity.c1 (TensorGraph.edgeDensity reference reference_legal e)-
        Capacity.c2 (TensorGraph.edgeDensity reference reference_legal e)| :=
  ⟨TensorGraph.quarter_capacity_strict,TensorGraph.actual_capacity_bridge reference reference_legal⟩

theorem actual_nonstationary_graph_tangent :
    deriv TensorGraph.physicalEntropy reference = Real.log 3 ∧
    deriv (fun t => CutGraph.minCut TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false)
      (TensorGraph.capacities (TensorGraph.c1 t))) reference = Real.log 3 := TensorGraph.quarter_graph_firstLaw

/-- The genuine supplied presentation alphabet, for every allowed sign gauge. -/
theorem actual_gauge_return (g : TensorGraph.Gauge) :
    IsEncoding (TensorGraph.u*TensorGraph.gaugeMatrix g) ∧ IsEncoding (TensorGraph.w*TensorGraph.gaugeMatrix g) ∧
    (TensorGraph.u*TensorGraph.gaugeMatrix g)*TensorGraph.bond reference*(TensorGraph.w*TensorGraph.gaugeMatrix g).transpose = TensorGraph.ket reference :=
  ⟨(TensorGraph.gauged_wedges g).1,(TensorGraph.gauged_wedges g).2,TensorGraph.gauge_ket g reference⟩

/-- Existing census and typed bounded attempts stay on THEIR original graph
carriers. No tensor model for all19 pairs or split-to-orbit implication is added. -/
theorem actual_census_and_typed_moves : ModularReplica.CensusConclusion ∧ ModularReplica.FrozenMoveConclusion :=
  ModularReplica.finite_census_and_move_outputs

namespace MeanFieldModel
open Routes.Jensen Routes.Conditioning

def source (g : Fin 2) : ℝ := g.val

theorem source_bounded (g : Fin 2) : 0≤source g ∧ source g≤1 := by
  fin_cases g <;> norm_num [source]

def exactRecord : RecordChannel (Fin 2) (Fin 2) := deterministicRecord id

def noisyRecord : RecordChannel (Fin 2) (Fin 2) where
  likelihood b a := if b=a then 3/4 else 1/4
  nonneg b a := by split_ifs <;> norm_num
  complete a := by fin_cases a <;> norm_num [Fin.sum_univ_two]

def prior : Law (Fin 2) := sectorLaw FamilyA.sector initialOne

theorem prior_mass (a : Fin 2) : prior.mass a=1/2 := by
  fin_cases a <;> norm_num [prior,sectorLaw,sectorMass,initialOne,SAU.aInput,
    FamilyA.state_matrix,FamilyA.matrix,FamilyA.sector,Adequacy.FamilyAProbe.sector,
    SAU.aOne,Fin.sum_univ_succ]

theorem actual_variance : variance prior source=1/4 := by
  norm_num [variance,mean,source,prior_mass,Fin.sum_univ_two]

theorem unconditional_dephasing_does_not_repair :
    variance (sectorLaw FamilyA.sector (initialOne.pinch FamilyA.sector)) source=1/4 ∧
    defect (sectorLaw FamilyA.sector (initialOne.pinch FamilyA.sector)) source (quadratic 0 0 2)=1/4 := by
  rw [sectorLaw_dephasing]
  change variance prior source=1/4 ∧ defect prior source (quadratic 0 0 2)=1/4
  rw [quadratic_defect,actual_variance]
  norm_num

theorem exact_mass (b : Fin 2) : reportMass prior exactRecord b=1/2 := by
  fin_cases b <;> simp [reportMass,joint,exactRecord,deterministicRecord,prior_mass,Fin.sum_univ_two]

theorem exact_source_resolution (b a : Fin 2) :
    0<joint prior exactRecord b a → source a=source b :=
  deterministic_source_resolution prior id source source (fun _ => rfl) b a

theorem exact_conditioned_return (b : Fin 2) :
    let hb : 0<reportMass prior exactRecord b := by rw [exact_mass]; norm_num
    variance (sectorLaw FamilyA.sector
      (conditionedDensity FamilyA.sector exactRecord b initialOne hb)) source=0 ∧
    defect (sectorLaw FamilyA.sector
      (conditionedDensity FamilyA.sector exactRecord b initialOne hb)) source (quadratic 0 0 2)=0 := by
  dsimp only
  rw [conditioned_posterior_return]
  have hv := (exact_source_posterior prior exactRecord source source exact_source_resolution b
    (by rw [exact_mass]; norm_num)).2
  change variance (posterior prior exactRecord b _) source=0 ∧
    defect (posterior prior exactRecord b _) source (quadratic 0 0 2)=0
  exact ⟨hv,by rw [quadratic_defect,hv]; norm_num⟩

theorem noisy_mass (b : Fin 2) : reportMass prior noisyRecord b=1/2 := by
  fin_cases b <;> norm_num [reportMass,joint,noisyRecord,prior_mass,Fin.sum_univ_two]

theorem noisy_posterior (b a : Fin 2) (hb : 0<reportMass prior noisyRecord b) :
    (posterior prior noisyRecord b hb).mass a = if a=b then 3/4 else 1/4 := by
  change prior.mass a * noisyRecord.likelihood b a / reportMass prior noisyRecord b = _
  rw [noisy_mass]
  fin_cases a <;> fin_cases b <;> norm_num [joint,noisyRecord,prior_mass]

theorem noisy_conditional_variance (b : Fin 2) :
    let hb : 0<reportMass prior noisyRecord b := by rw [noisy_mass]; norm_num
    variance (sectorLaw FamilyA.sector
      (conditionedDensity FamilyA.sector noisyRecord b initialOne hb)) source=3/16 ∧
    posteriorError prior noisyRecord source source b hb=1/4 := by
  dsimp only
  rw [conditioned_posterior_return]
  change variance (posterior prior noisyRecord b _) source=3/16 ∧
    posteriorError prior noisyRecord source source b _=1/4
  fin_cases b <;> norm_num [variance,mean,posteriorError,noisy_posterior,source,Fin.sum_univ_two]

/-- Both channel laws apply on the SAME actual8D source density, with every
bounded-source/decoder premise discharged. The approximate error is nonzero. -/
theorem both_route_components :
    MediationRoutes.RouteReturn FamilyA.sector initialOne source exactRecord source 0 0 2 0 1 ∧
    MediationRoutes.RouteReturn FamilyA.sector initialOne source noisyRecord source 0 0 2 0 1 :=
  ⟨MediationRoutes.route_return FamilyA.sector initialOne source exactRecord source 0 0 2 0 1 source_bounded source_bounded,
   MediationRoutes.route_return FamilyA.sector initialOne source noisyRecord source 0 0 2 0 1 source_bounded source_bounded⟩

/-- Actual two-level quantum probe realizes the quadratic response at EVERY
source value and its actual mean. This is not an assumed defect calibration. -/
theorem actual_quantum_probe_return :
    (Matrix.trace (((1:CMatrix (Fin 8) (Fin 8))⊗ₖoneEffect)*
      (probeOutput initialOne zeroProbe (fun i => rotationProbe (source (FamilyA.sector i)))
        (fun i => rotation_isometry _ (by have := (source_bounded (FamilyA.sector i)).1; linarith)
          (source_bounded (FamilyA.sector i)).2)).matrix)).re -
    (Matrix.trace (oneEffect*(zeroProbe.encode (rotationProbe (mean prior source))
      (rotation_isometry _ (mean_interval prior source (fun a =>
        ⟨by have := (source_bounded a).1; linarith,(source_bounded a).2⟩)).1
        (mean_interval prior source (fun a =>
          ⟨by have := (source_bounded a).1; linarith,(source_bounded a).2⟩)).2)).matrix)).re = 1/4 := by
  have h := bounded_quantum_jensen FamilyA.sector initialOne source (fun a =>
    ⟨by have := (source_bounded a).1; linarith,(source_bounded a).2⟩)
  change _ = variance prior source at h
  rw [actual_variance] at h
  exact h

/-- Perfect source resolution kills the ACTUAL probe route gap, with no
quadratic hypothesis, for either positive-probability record report. -/
theorem exact_physical_branch (b : Fin 2) :
    let hb : 0<reportMass prior exactRecord b := by rw [exact_mass]; norm_num
    branchGap FamilyA.sector exactRecord b initialOne hb zeroProbe source rotationProbe oneEffect=0 :=
  MediationRoutes.physical_resolved_return FamilyA.sector initialOne zeroProbe source exactRecord source
    exact_source_resolution b (by change 0<reportMass prior exactRecord b; rw [exact_mass]; norm_num) rotationProbe oneEffect

end MeanFieldModel

namespace ControlledModel
open Mediation

def environment : Density (Fin 1) := Density.basis 0
def branch (x : Fin 2 × Fin 2) : CMatrix (Fin 1) (Fin 1) := CodeMediation.phaseBranch (CodeMediation.massBits x)
theorem branch_isometry (x : Fin 2 × Fin 2) : IsEncoding (branch x) := CodeMediation.phaseBranch_isometry _

theorem actual_controlled_component : MediationRoutes.ControlledReturn environment branch branch_isometry :=
  MediationRoutes.controlled_return environment branch branch_isometry

theorem actual_typed_classification (x y : Fin 2 × Fin 2) (δ : ℝ) :
    ((MediationRoutes.classificationTuple environment branch branch_isometry x y δ).1 ↔
      (MediationRoutes.classificationTuple environment branch branch_isometry x y δ).2.1) ∧
    ((MediationRoutes.classificationTuple environment branch branch_isometry x y δ).2.2.1 ↔
      ¬ (MediationRoutes.classificationTuple environment branch branch_isometry x y δ).2.1) :=
  MediationRoutes.classification_return environment branch branch_isometry x y δ

/-- Same actual controlled branch after the declared path-index identification.
This explicitly joins component3's native pair carrier to both code adapters. -/
theorem both_code_gram_dictionary (x y : Fin 4) :
    ControlledSchur.gram environment.matrix CodeMediation.phaseBranch x y =
      ControlledSchur.gram environment.matrix branch (CodeMediation.massBits.symm x) (CodeMediation.massBits.symm y) := by
  simp [ControlledSchur.gram,branch]

/-- Original seven classified physical witnesses carry their accepted actual
construction; no classification provider is introduced as a new hypothesis. -/
theorem seven_actual_classifications : FiniteTheorem.SevenWitnessAssertions := FiniteTheorem.sevenWitnessAssertions_proved

theorem scoped_same_pair_control :
    Classification.HasBinaryRecord (Classification.onePairConditional (0,0))
      (Classification.onePairConditional (1,1)) 0 ∧
    ¬ Classification.SeparableMatrix Classification.onePairOutput.matrix :=
  ⟨MediationRoutes.one_pair_record_entangled_control.1,MediationRoutes.one_pair_record_entangled_control.2.1⟩

end ControlledModel


/-! Explicit occupied-sector frame for the native8D code. The exact matrix
dictionary below joins the constructed recovery premises to the accepted
Code8 encoder, rather than choosing an unrelated normal-form encoder. -/
namespace SectorCode8
abbrev Factor := Code8.Factor
def Edge (g : Fin 2) : Type := Fin (if g=0 then 1 else 2)
instance edge_fintype (g : Fin 2) : Fintype (Edge g) := by unfold Edge; infer_instance
instance edge_decidableEq (g : Fin 2) : DecidableEq (Edge g) := by unfold Edge; infer_instance
instance edge_nonempty (g : Fin 2) : Nonempty (Edge g) :=
  ⟨⟨0,by change 0 < (if g=0 then 1 else 2); split_ifs <;> norm_num⟩⟩

abbrev Side := OAQEC.Left Factor Edge
abbrev Logical := OAQEC.Logical Factor Factor

def edgeKet (g : Fin 2) (p : Edge g × Edge g) : ℂ :=
  if p.1=p.2 then (if g=0 then 1 else Code8.edgeCoefficient) else 0

theorem edge_normalized (g : Fin 2) : ∑ p, edgeKet g p*star (edgeKet g p)=1 := by
  have hc : Code8.edgeCoefficient*star Code8.edgeCoefficient=(1/2:ℂ) := by
    rw [mul_comm]
    exact Code8.edgeCoefficient_norm
  fin_cases g
  · norm_num [edgeKet,Edge,Fintype.sum_prod_type,Fin.sum_univ_succ]
  · norm_num [edgeKet,Edge,Fintype.sum_prod_type,Fin.sum_univ_succ]
    change 2*(Code8.edgeCoefficient*star Code8.edgeCoefficient)=1
    rw [hc]; norm_num

def encoder : CMatrix (Side × Side) Logical := OAQEC.encoding edgeKet

theorem encoder_isometry : IsEncoding encoder := OAQEC.encoding_isometry edgeKet edge_normalized

theorem left_recovery : AbstractRecovery.LeftAlgebra encoder := AbstractRecovery.constructed_left edgeKet
theorem right_recovery : AbstractRecovery.RightAlgebra encoder := AbstractRecovery.constructed_right edgeKet

def sideIndex (x : Side) : Fin 6 :=
  if h : x.1=0 then ⟨x.2.1.val,by have := x.2.1.isLt; omega⟩
  else ⟨2+2*x.2.1.val+x.2.2.val,by
    have ha := x.2.1.isLt
    have he : x.2.2.val<2 := by simpa [Edge,h] using x.2.2.isLt
    omega⟩

def sideEquiv : Side ≃ Fin 6 := Equiv.ofBijective sideIndex (by decide)
def physicalEquiv : (Side × Side) ≃ Fin 36 :=
  (Equiv.prodCongr sideEquiv sideEquiv).trans finProdFinEquiv

private theorem native_encoder_column_000 (p : Side × Side) :
    encoder p ⟨0,(0,0)⟩ =
      CodeMediation.encoding8 (physicalEquiv p) (Code8.sectorEquiv ⟨0,(0,0)⟩) := by
  change (OAQEC.encoding edgeKet) p ⟨0,(0,0)⟩ =
    Code8.encoding Code8.edgeCoefficient (physicalEquiv p) (Code8.sectorEquiv ⟨0,(0,0)⟩)
  rcases p with ⟨⟨g,a,e⟩,⟨h,b,f⟩⟩
  fin_cases g <;> fin_cases h <;> fin_cases a <;> fin_cases b <;>
    fin_cases e <;> fin_cases f <;>
    norm_num [encoder,OAQEC.encoding,edgeKet,Edge,physicalEquiv,sideEquiv,sideIndex,
      Code8.sectorEquiv,Equiv.sigmaEquivProd,finProdFinEquiv,
      Code8.encoding,Code8.firstRow,Code8.secondRow,Fin.ext_iff] <;>
    (intro h; have he := congrArg Fin.val h; norm_num at he)

private theorem native_encoder_column_001 (p : Side × Side) :
    encoder p ⟨0,(0,1)⟩ =
      CodeMediation.encoding8 (physicalEquiv p) (Code8.sectorEquiv ⟨0,(0,1)⟩) := by
  change (OAQEC.encoding edgeKet) p ⟨0,(0,1)⟩ =
    Code8.encoding Code8.edgeCoefficient (physicalEquiv p) (Code8.sectorEquiv ⟨0,(0,1)⟩)
  rcases p with ⟨⟨g,a,e⟩,⟨h,b,f⟩⟩
  fin_cases g <;> fin_cases h <;> fin_cases a <;> fin_cases b <;>
    fin_cases e <;> fin_cases f <;>
    norm_num [encoder,OAQEC.encoding,edgeKet,Edge,physicalEquiv,sideEquiv,sideIndex,
      Code8.sectorEquiv,Equiv.sigmaEquivProd,finProdFinEquiv,
      Code8.encoding,Code8.firstRow,Code8.secondRow,Fin.ext_iff] <;>
    (intro h; have he := congrArg Fin.val h; norm_num at he)

private theorem native_encoder_column_010 (p : Side × Side) :
    encoder p ⟨0,(1,0)⟩ =
      CodeMediation.encoding8 (physicalEquiv p) (Code8.sectorEquiv ⟨0,(1,0)⟩) := by
  change (OAQEC.encoding edgeKet) p ⟨0,(1,0)⟩ =
    Code8.encoding Code8.edgeCoefficient (physicalEquiv p) (Code8.sectorEquiv ⟨0,(1,0)⟩)
  rcases p with ⟨⟨g,a,e⟩,⟨h,b,f⟩⟩
  fin_cases g <;> fin_cases h <;> fin_cases a <;> fin_cases b <;>
    fin_cases e <;> fin_cases f <;>
    norm_num [encoder,OAQEC.encoding,edgeKet,Edge,physicalEquiv,sideEquiv,sideIndex,
      Code8.sectorEquiv,Equiv.sigmaEquivProd,finProdFinEquiv,
      Code8.encoding,Code8.firstRow,Code8.secondRow,Fin.ext_iff] <;>
    (intro h; have he := congrArg Fin.val h; norm_num at he)

private theorem native_encoder_column_011 (p : Side × Side) :
    encoder p ⟨0,(1,1)⟩ =
      CodeMediation.encoding8 (physicalEquiv p) (Code8.sectorEquiv ⟨0,(1,1)⟩) := by
  change (OAQEC.encoding edgeKet) p ⟨0,(1,1)⟩ =
    Code8.encoding Code8.edgeCoefficient (physicalEquiv p) (Code8.sectorEquiv ⟨0,(1,1)⟩)
  rcases p with ⟨⟨g,a,e⟩,⟨h,b,f⟩⟩
  fin_cases g <;> fin_cases h <;> fin_cases a <;> fin_cases b <;>
    fin_cases e <;> fin_cases f <;>
    norm_num [encoder,OAQEC.encoding,edgeKet,Edge,physicalEquiv,sideEquiv,sideIndex,
      Code8.sectorEquiv,Equiv.sigmaEquivProd,finProdFinEquiv,
      Code8.encoding,Code8.firstRow,Code8.secondRow,Fin.ext_iff] <;>
    (intro h; have he := congrArg Fin.val h; norm_num at he)

private theorem native_encoder_column_100 (p : Side × Side) :
    encoder p ⟨1,(0,0)⟩ =
      CodeMediation.encoding8 (physicalEquiv p) (Code8.sectorEquiv ⟨1,(0,0)⟩) := by
  change (OAQEC.encoding edgeKet) p ⟨1,(0,0)⟩ =
    Code8.encoding Code8.edgeCoefficient (physicalEquiv p) (Code8.sectorEquiv ⟨1,(0,0)⟩)
  rcases p with ⟨⟨g,a,e⟩,⟨h,b,f⟩⟩
  fin_cases g <;> fin_cases h <;> fin_cases a <;> fin_cases b <;>
    fin_cases e <;> fin_cases f <;>
    norm_num [encoder,OAQEC.encoding,edgeKet,Edge,physicalEquiv,sideEquiv,sideIndex,
      Code8.sectorEquiv,Equiv.sigmaEquivProd,finProdFinEquiv,
      Code8.encoding,Code8.firstRow,Code8.secondRow,Fin.ext_iff] <;>
    (intro h; have he := congrArg Fin.val h; norm_num at he)

private theorem native_encoder_column_101 (p : Side × Side) :
    encoder p ⟨1,(0,1)⟩ =
      CodeMediation.encoding8 (physicalEquiv p) (Code8.sectorEquiv ⟨1,(0,1)⟩) := by
  change (OAQEC.encoding edgeKet) p ⟨1,(0,1)⟩ =
    Code8.encoding Code8.edgeCoefficient (physicalEquiv p) (Code8.sectorEquiv ⟨1,(0,1)⟩)
  rcases p with ⟨⟨g,a,e⟩,⟨h,b,f⟩⟩
  fin_cases g <;> fin_cases h <;> fin_cases a <;> fin_cases b <;>
    fin_cases e <;> fin_cases f <;>
    norm_num [encoder,OAQEC.encoding,edgeKet,Edge,physicalEquiv,sideEquiv,sideIndex,
      Code8.sectorEquiv,Equiv.sigmaEquivProd,finProdFinEquiv,
      Code8.encoding,Code8.firstRow,Code8.secondRow,Fin.ext_iff] <;>
    (intro h; have he := congrArg Fin.val h; norm_num at he)

private theorem native_encoder_column_110 (p : Side × Side) :
    encoder p ⟨1,(1,0)⟩ =
      CodeMediation.encoding8 (physicalEquiv p) (Code8.sectorEquiv ⟨1,(1,0)⟩) := by
  change (OAQEC.encoding edgeKet) p ⟨1,(1,0)⟩ =
    Code8.encoding Code8.edgeCoefficient (physicalEquiv p) (Code8.sectorEquiv ⟨1,(1,0)⟩)
  rcases p with ⟨⟨g,a,e⟩,⟨h,b,f⟩⟩
  fin_cases g <;> fin_cases h <;> fin_cases a <;> fin_cases b <;>
    fin_cases e <;> fin_cases f <;>
    norm_num [encoder,OAQEC.encoding,edgeKet,Edge,physicalEquiv,sideEquiv,sideIndex,
      Code8.sectorEquiv,Equiv.sigmaEquivProd,finProdFinEquiv,
      Code8.encoding,Code8.firstRow,Code8.secondRow,Fin.ext_iff] <;>
    (intro h; have he := congrArg Fin.val h; norm_num at he)

private theorem native_encoder_column_111 (p : Side × Side) :
    encoder p ⟨1,(1,1)⟩ =
      CodeMediation.encoding8 (physicalEquiv p) (Code8.sectorEquiv ⟨1,(1,1)⟩) := by
  change (OAQEC.encoding edgeKet) p ⟨1,(1,1)⟩ =
    Code8.encoding Code8.edgeCoefficient (physicalEquiv p) (Code8.sectorEquiv ⟨1,(1,1)⟩)
  rcases p with ⟨⟨g,a,e⟩,⟨h,b,f⟩⟩
  fin_cases g <;> fin_cases h <;> fin_cases a <;> fin_cases b <;>
    fin_cases e <;> fin_cases f <;>
    norm_num [encoder,OAQEC.encoding,edgeKet,Edge,physicalEquiv,sideEquiv,sideIndex,
      Code8.sectorEquiv,Equiv.sigmaEquivProd,finProdFinEquiv,
      Code8.encoding,Code8.firstRow,Code8.secondRow,Fin.ext_iff] <;>
    (intro h; have he := congrArg Fin.val h; norm_num at he)

theorem native_encoder_dictionary (p : Side × Side) (j : Logical) :
    encoder p j = CodeMediation.encoding8 (physicalEquiv p) (Code8.sectorEquiv j) := by
  rcases j with ⟨g,a,b⟩
  fin_cases g <;> fin_cases a <;> fin_cases b
  · exact native_encoder_column_000 p
  · exact native_encoder_column_001 p
  · exact native_encoder_column_010 p
  · exact native_encoder_column_011 p
  · exact native_encoder_column_100 p
  · exact native_encoder_column_101 p
  · exact native_encoder_column_110 p
  · exact native_encoder_column_111 p

/-- Normal-frame pinching is exactly the current-q used in the actual8D
split pair and future protocol, with no changed observable interface. -/
theorem native_sector_dictionary (x : Logical) : FamilyA.sector (Code8.sectorEquiv x)=x.1 := by
  rcases x with ⟨g,a,b⟩
  fin_cases g <;> fin_cases a <;> fin_cases b <;>
    norm_num [FamilyA.sector,Adequacy.FamilyAProbe.sector,Code8.sectorEquiv,
      Equiv.sigmaEquivProd,finProdFinEquiv]

theorem native_q_dictionary (A : CMatrix (Fin 8) (Fin 8)) :
    (pinching FamilyA.sector A).submatrix Code8.sectorEquiv Code8.sectorEquiv =
      pinching Sigma.fst (A.submatrix Code8.sectorEquiv Code8.sectorEquiv) := by
  ext i j
  simp [pinching,Sbtq.recordPinch,native_sector_dictionary]

/-- Actual extraction now consumes genuine isometry and BOTH strong recovery
premises. No normal-form or recovered-edge conclusion was an input field. -/
theorem actual_extraction :
    IsEncoding (AbstractRecovery.recoveryEmbedding encoder) ∧
    IsEncoding (AbstractRecovery.rightRecoveryEmbedding encoder) ∧
    (∀ a, ∑ x, AbstractRecovery.recoveredEdge encoder a x *
      star (AbstractRecovery.recoveredEdge encoder a x)=1) ∧
    encoder = (AbstractRecovery.recoveryEmbedding encoder ⊗ₖ
      AbstractRecovery.rightRecoveryEmbedding encoder)*
        OAQEC.encoding (AbstractRecovery.recoveredEdge encoder) :=
  by
    have h := CodeObservability.code_extraction Factor Factor encoder encoder_isometry left_recovery right_recovery
    refine ⟨?_,?_,h.2.2.1,h.2.2.2⟩
    · convert h.1 using 1 <;> exact Subsingleton.elim _ _
    · convert h.2.1 using 1 <;> exact Subsingleton.elim _ _

theorem actual_parent_meet {Y : Type*} (readout : Density Logical → Y) :
    Hierarchy.Factors (Hierarchy.centerState Factor Factor) readout ↔
      Hierarchy.Factors (Hierarchy.leftState Factor Factor) readout ∧
        Hierarchy.Factors (Hierarchy.rightState Factor Factor) readout :=
  Hierarchy.center_meet Factor Factor readout

theorem actual_strict_observable : ∃ O : CMatrix Logical Logical,
    O.IsHermitian ∧ ¬ Strictness.Factors Sigma.fst O := by
  apply (CodeObservability.strict_iff_sector_count Factor Factor).mpr
  norm_num

end SectorCode8


/-- Retain the ACTUAL matter spectator of the native16D label/matter input,
using the declared first-register-most-significant basis. -/
def matterReadout16 (A : CMatrix (Fin 16) (Fin 16)) : CMatrix (Fin 4) (Fin 4) :=
  fun i j => ∑ g : Fin 4, A (finProdFinEquiv (g,i)) (finProdFinEquiv (g,j))

theorem actual_family16_matter_readout (m : Density (Fin 4)) (p : SAU.BParameter) :
    matterReadout16 (SAU.bInput m p).matrix = m.matrix := by
  ext i j
  change (∑ g : Fin 4, ((FamilyB.labelState p.val p.property.1 p.property.2).matrix ⊗ₖ m.matrix)
    ((finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm (finProdFinEquiv (g,i)))
    ((finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm (finProdFinEquiv (g,j)))) = _
  simp only [Equiv.symm_apply_apply,Matrix.kronecker_apply]
  rw [← Finset.sum_mul]
  change Matrix.trace (FamilyB.labelState p.val p.property.1 p.property.2).matrix*m.matrix i j=m.matrix i j
  rw [Density.trace_one,one_mul]

private theorem matter_reindex_submatrix (ρ : Density (Fin 2 × Fin 2)) :
    (ρ.reindex (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)).matrix.submatrix
      (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) = ρ.matrix := by
  ext p q
  change ρ.matrix
    ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm (finProdFinEquiv p))
    ((finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm (finProdFinEquiv q)) = ρ.matrix p q
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem shared_actual_matter : matterReadout16 code16Input.matrix=matter.matrix ∧
    matter.matrix.submatrix (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)=(TensorGraph.matterBond reference reference_legal).matrix := by
  constructor
  · exact actual_family16_matter_readout matter SAU.bOne
  · exact matter_reindex_submatrix (TensorGraph.matterBond reference reference_legal)

/-- The parameter equality is tested AFTER the actual16D spectator partial
trace, not just between independently named parameter records. -/
theorem actual_family16_parameter_dictionary (rg rm : ℝ)
    (hg : rg ∈ Set.Icc (0:ℝ) 1) (hm : rm ∈ Set.Icc (0:ℝ) 1) (p : SAU.BParameter) :
    (partialTraceRight ((matterReadout16
      (SAU.bInput ((TensorGraph.matterBond rm hm).reindex finProdFinEquiv) p).matrix).submatrix
        (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)) = (TensorGraph.tau rg hg).matrix) ↔ rm=rg := by
  rw [actual_family16_matter_readout]
  rw [matter_reindex_submatrix]
  exact parameter_compatible_iff rg rm hg hm

namespace RecordModel
open Mediation
abbrev Fragment (_ : Fin 1) := Fin 4

def initial (_ : Fin 1) (i : Fin 4) : ℂ := if i=0 then 1 else 0

theorem initial_normalized (k : Fin 1) : P579.Normalized (initial k) := by
  simp [P579.Normalized,initial]

def unitary (_ : Fin 1) (x : Fin 2 × Fin 2) : CMatrix (Fin 4) (Fin 4) := fun i j =>
  if i=(Equiv.swap (0:Fin 4) (CodeMediation.massBits x)) j then 1 else 0

theorem unitary_isometry (k : Fin 1) (x : Fin 2 × Fin 2) : IsEncoding (unitary k x) := by
  ext i j
  simp [unitary,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
    mul_ite,ite_mul,eq_comm]

theorem conditional_entry (k : Fin 1) (x : Fin 2 × Fin 2) (i : Fin 4) :
    P2545.conditionalKet initial unitary k x i = if i=CodeMediation.massBits x then 1 else 0 := by
  change (unitary k x *ᵥ initial k) i = _
  simp [initial,unitary,Matrix.mulVec,dotProduct]

theorem local_orthogonal (k : Fin 1) (x y : Fin 2 × Fin 2) (hxy : x≠y) :
    P579.pairing (P2545.conditionalKet initial unitary k x)
      (P2545.conditionalKet initial unitary k y)=0 := by
  have hidx : CodeMediation.massBits x≠CodeMediation.massBits y := fun h => hxy (CodeMediation.massBits.injective h)
  simp [P579.pairing,conditional_entry,mul_ite,ite_mul,hidx,hxy.symm]

theorem observed_orthogonal (x y : Fin 2 × Fin 2) (hxy : x≠y) :
    P579.pairing (P2545.observedKet initial unitary Finset.univ x)
      (P2545.observedKet initial unitary Finset.univ y)=0 := by
  apply norm_eq_zero.mp
  have h := P751PureTensorBlocks.pairing_selected_norm (Finset.univ : Finset (Fin 1))
    (fun k => P2545.conditionalKet initial unitary k x)
    (fun k => P2545.conditionalKet initial unitary k y) 0
    (fun k _ => by
      change ‖P579.pairing (P2545.conditionalKet initial unitary k x)
        (P2545.conditionalKet initial unitary k y)‖=0
      rw [local_orthogonal k x y hxy,norm_zero])
  rw [Finset.card_univ,Fintype.card_fin,pow_one] at h
  exact h

/-- Every unordered pair has an ACTUAL legal attaining effect with Born error0
on its own actual observed states. The one fragment is a4D source group. -/
theorem actual_six_records (x y : Fin 2 × Fin 2)
    (hxy : CodeMediation.massBits x<CodeMediation.massBits y) :
    ∃ S : Finset (Fin 1), Records.FragmentPOVMEligibility.povmEligible
      (P2545.observedKet initial unitary S x) (P2545.observedKet initial unitary S y) 0 := by
  have hne : x≠y := fun h => by subst y; exact (lt_irrefl _ hxy)
  have hx := P2545.observed_normalized initial initial_normalized unitary unitary_isometry Finset.univ x
  have hy := P2545.observed_normalized initial initial_normalized unitary unitary_isometry Finset.univ y
  have ho := P579.orthogonal_attainment _ _ hx hy (observed_orthogonal x y hne)
  refine ⟨Finset.univ,P579.optimalEffect _ _,ho.1,?_⟩
  rw [Records.FragmentPOVMEligibility.error_eq_one_sub_success _ _ _ hx hy,ho.2.1]
  norm_num

def phases (_ : Fin 2 × Fin 2) : ℂ := 1
theorem phases_unit (x : Fin 2 × Fin 2) : star (phases x)*phases x=1 := by simp [phases]

theorem actual_record_component : MediationRoutes.RecordReturn initial phases unitary 0 :=
  MediationRoutes.record_return initial initial_normalized phases phases_unit unitary unitary_isometry
    0 (by norm_num) (by norm_num)

/-- Nonvacuous use of the six-pair record-to-SEP implication. Every required
primitive, legal effect and same-pair task premise has just been constructed. -/
theorem actual_record_forces_separable :
    P598.SeparableOperation (P2545.actualGram initial phases unitary) ∧
    P598.Nonentangling (P2545.actualGram initial phases unitary) :=
  actual_record_component.1 (by norm_num) actual_six_records

abbrev Mediator := Fin 1 → Fin 4

def environment : Density Mediator :=
  P2545.pureDensity (P751PureTensorBlocks.tensorKet initial)
    (P751PureTensorBlocks.normalized_tensor initial initial_normalized)

def branch := P2545.branch phases unitary
theorem branch_isometry (x : Fin 2 × Fin 2) : IsEncoding (branch x) :=
  P2545.branch_isometry phases phases_unit unitary unitary_isometry x

theorem actual_gram_identity :
    ControlledSchur.gram environment.matrix branch=P2545.actualGram initial phases unitary := rfl

theorem same_record_controlled_component : MediationRoutes.ControlledReturn environment branch branch_isometry :=
  MediationRoutes.controlled_return environment branch branch_isometry

/-- The same whole mediator, initial state and branches are supplied to both
accepted original code carriers. No fragment-only Gram is substituted. -/
def codeBranch (x : CodeMediation.Path) : CMatrix Mediator Mediator := branch (CodeMediation.massBits.symm x)
theorem codeBranch_isometry (x : CodeMediation.Path) : IsEncoding (codeBranch x) := branch_isometry _

theorem both_physical_native_returns (A : CMatrix (Fin 8) (Fin 8)) (B : CMatrix (Fin 16) (Fin 16)) :
    CodeMediation.physicalPathOutput8 codeBranch codeBranch_isometry environment.matrix A =
      CodeInterface.pathReduce CodeMediation.roles8 (CodeInterface.mediatorOutput (CodeInterface.codePath CodeMediation.roles8) codeBranch environment.matrix A) ∧
    CodeMediation.physicalPathOutput16 codeBranch codeBranch_isometry environment.matrix B =
      CodeInterface.pathReduce CodeMediation.roles16 (CodeInterface.mediatorOutput (CodeInterface.codePath CodeMediation.roles16) codeBranch environment.matrix B) :=
  ⟨CodeMediation.physicalPathOutput8_return codeBranch codeBranch_isometry environment.matrix A,
   CodeMediation.physicalPathOutput16_return codeBranch codeBranch_isometry environment.matrix B⟩

end RecordModel


/-- Actual16D single-opcode mediator-unitary alphabet, with arbitrary words. -/
def protocol16 (_ : Fin 1) : KrausChannel (Fin 16) :=
  KrausChannel.ofIsometry FamilyB.fullMediator FamilyB.fullMediator_isometry

theorem code16_all_words (word : List (Fin 1)) (A O : CMatrix (Fin 16) (Fin 16)) :
    Matrix.trace (CodeInterface.encoded CodeMediation.encoding16 O *
      CodeInterface.run (fun c => CodeInterface.physicalChannel CodeMediation.encoding16 CodeMediation.encoding16_isometry
        (protocol16 c)) word (CodeInterface.encoded CodeMediation.encoding16 A)) =
      Matrix.trace (O*CodeInterface.run protocol16 word A) :=
  CodeInterface.word_readout_return CodeMediation.encoding16 CodeMediation.encoding16_isometry protocol16 word A O

/-- Explicit demarcation: the graph's alpha0 input and the actual future-q
witness are two different inputs on the SAME native8D carrier. The source
claims the proven adapters, not an impossible equality of these fixed states. -/
theorem graph_input_differs_from_dynamic_input : code8GraphInput≠initialOne := by
  have hz (p : TensorGraph.Bond × TensorGraph.Bond) : TensorGraph.logicalMatter 4 p=0 := by
    rcases p with ⟨a,b⟩
    fin_cases a <;> fin_cases b <;> norm_num [TensorGraph.logicalMatter,TensorGraph.logicalIndex,Fin.ext_iff]
  have zeroRow (X : CMatrix (TensorGraph.Bond × TensorGraph.Bond) (TensorGraph.Bond × TensorGraph.Bond)) :
      (TensorGraph.logicalMatter*X*TensorGraph.logicalMatterᴴ) 4 4=0 := by
    simp only [Matrix.mul_apply,hz,zero_mul,Finset.sum_const_zero]
  have he : code8GraphInput.matrix 4 4=0 := zeroRow _
  intro h
  rw [h] at he
  norm_num [initialOne,SAU.aInput,FamilyA.state_matrix,FamilyA.matrix,SAU.aOne] at he

/-! The following transparent propositions are OUTPUTS, proved below from the
constructed data and already proved laws. None is a field assumed by an input.
They make the actual finite instantiated scope inspectable without erasing the
full universally quantified conditional theorem carried in the final return. -/

def CodeInstance : Prop :=
  IsEncoding SectorCode8.encoder ∧
  AbstractRecovery.LeftAlgebra SectorCode8.encoder ∧
  AbstractRecovery.RightAlgebra SectorCode8.encoder ∧
  CodeObservability.W0 FamilyA.sector < CodeObservability.Wstar Recombination.protocol FamilyA.sector ∧
  CodeObservability.LinearRepairConclusion FamilyA.sector linearProbe ∧
  (∀ predictor : CMatrix (Fin 8) (Fin 8) → ℝ,
    (1/4:ℝ) ≤ max |target8 initialOne-predictor (CodeObservability.q FamilyA.sector initialOne)|
      |target8 initialZero-predictor (CodeObservability.q FamilyA.sector initialZero)|) ∧
  (∀ p : SAU.AParameter, negativity (TwoQubit.partialTranspose
      (CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
        (Density.basis (0:Fin 1)).matrix (SAU.aInput p).matrix))=|SAU.aCoherence p|/2) ∧
  (∀ p : SAU.BParameter, negativity (TwoQubit.partialTranspose
      (CodeMediation.physicalPathOutput16 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
        (Density.basis (0:Fin 1)).matrix (SAU.bInput matter p).matrix))=
          max 0 ((3*SAU.bCoherence matter p-1)/4)) ∧
  SAU.Certificate SAU.familyA (1/8) ∧ SAU.Certificate (SAU.familyB matter) (1/8)

theorem code_instance : CodeInstance :=
  ⟨SectorCode8.encoder_isometry,SectorCode8.left_recovery,SectorCode8.right_recovery,
   actual_future_visibility,actual_linear_repair,independent_target_blindness,
   both_actual_family_returns.1,both_actual_family_returns.2.1,
   both_actual_family_returns.2.2.1,both_actual_family_returns.2.2.2⟩

def TensorInstance : Prop :=
  Matrix.trace graphState.matrix=1 ∧ IsEncoding TensorGraph.u ∧ IsEncoding TensorGraph.w ∧
  (ModularReplica.M ModularModel.input) = (Matrix.of (fun (_ : Fin 1) e => CutGraph.incidence TensorGraph.graph TensorGraph.terminals
    (TensorGraph.region true false) ModularModel.active e))*(ModularReplica.B ModularModel.input) ∧
  (∀ a v, deriv (ModularModel.input.cut a v).entropy 0=
    deriv (fun s => CutGraph.minCut TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false)
      ((ModularModel.input.cut a v).capacity s)) 0) ∧
  deriv TensorGraph.physicalEntropy reference=Real.log 3 ∧
  deriv (fun t => CutGraph.minCut TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false)
    (TensorGraph.capacities (TensorGraph.c1 t))) reference=Real.log 3 ∧
  TensorGraph.c2 reference<TensorGraph.c1 reference ∧
  Replica.Normalization.annealed (Real.exp 1) (TensorGraph.numerator reference) (TensorGraph.denominator reference)=
    Replica.Normalization.normalizedPartition TensorGraph.graph TensorGraph.terminals (TensorGraph.region true false)
      (TensorGraph.capacities (TensorGraph.c2 reference)) (Real.exp 1) ∧
  ModularReplica.CensusConclusion ∧ ModularReplica.FrozenMoveConclusion ∧
  (∀ g : TensorGraph.Gauge, (TensorGraph.u*TensorGraph.gaugeMatrix g)*TensorGraph.bond reference*(TensorGraph.w*TensorGraph.gaugeMatrix g).transpose=TensorGraph.ket reference)

theorem tensor_instance : TensorInstance :=
  ⟨graphState.trace_one,TensorGraph.u_isometry,TensorGraph.w_isometry,ModularModel.actual_modular_component.1,
   ModularModel.actual_modular_component.2.2.2.1,actual_nonstationary_graph_tangent.1,
   actual_nonstationary_graph_tangent.2,actual_capacity_contract.1,actual_normalized_replica_return,
   actual_census_and_typed_moves.1,actual_census_and_typed_moves.2,fun g => TensorGraph.gauge_ket g reference⟩

def MediationInstance : Prop :=
  MediationRoutes.ControlledReturn ControlledModel.environment ControlledModel.branch ControlledModel.branch_isometry ∧
  MediationRoutes.ControlledReturn RecordModel.environment RecordModel.branch RecordModel.branch_isometry ∧
  MediationRoutes.RecordReturn RecordModel.initial RecordModel.phases RecordModel.unitary 0 ∧
  P598.SeparableOperation (P2545.actualGram RecordModel.initial RecordModel.phases RecordModel.unitary) ∧
  P598.Nonentangling (P2545.actualGram RecordModel.initial RecordModel.phases RecordModel.unitary) ∧
  MediationRoutes.RouteReturn FamilyA.sector initialOne MeanFieldModel.source MeanFieldModel.exactRecord
    MeanFieldModel.source 0 0 2 0 1 ∧
  MediationRoutes.RouteReturn FamilyA.sector initialOne MeanFieldModel.source MeanFieldModel.noisyRecord
    MeanFieldModel.source 0 0 2 0 1 ∧
  Routes.Jensen.variance MeanFieldModel.prior MeanFieldModel.source=1/4 ∧
  (∀ b : Fin 2,
    let hb : 0<Routes.Conditioning.reportMass MeanFieldModel.prior MeanFieldModel.noisyRecord b :=
      by rw [MeanFieldModel.noisy_mass]; norm_num
    Routes.Jensen.variance (Routes.Jensen.sectorLaw FamilyA.sector
      (Routes.Conditioning.conditionedDensity FamilyA.sector MeanFieldModel.noisyRecord b initialOne hb))
        MeanFieldModel.source=3/16) ∧
  FiniteTheorem.SevenWitnessAssertions

theorem mediation_instance : MediationInstance :=
  ⟨ControlledModel.actual_controlled_component,RecordModel.same_record_controlled_component,
   RecordModel.actual_record_component,RecordModel.actual_record_forces_separable.1,
   RecordModel.actual_record_forces_separable.2,MeanFieldModel.both_route_components.1,
   MeanFieldModel.both_route_components.2,MeanFieldModel.actual_variance,
   fun b => (MeanFieldModel.noisy_conditional_variance b).1,ControlledModel.seven_actual_classifications⟩

def SuppliedAdapters : Prop :=
  (TensorGraph.codeToGraph*(Code8.encodeDensity code8GraphInput).matrix*TensorGraph.codeToGraphᴴ=graphState.matrix) ∧
  matterReadout16 code16Input.matrix=matter.matrix ∧
  ParameterCompatible reference reference reference_legal reference_legal ∧
  ¬ ParameterCompatible (1/4) (1/3) (by norm_num) (by norm_num) ∧
  code8GraphInput≠initialOne ∧
  (∀ word : List Recombination.Op, ∀ A O : CMatrix (Fin 8) (Fin 8),
    Matrix.trace (CodeInterface.encoded CodeMediation.encoding8 O *
      CodeInterface.run (fun c => CodeInterface.physicalChannel CodeMediation.encoding8 CodeMediation.encoding8_isometry
        (Recombination.protocol c)) word (CodeInterface.encoded CodeMediation.encoding8 A))=
      Matrix.trace (O*CodeInterface.run Recombination.protocol word A)) ∧
  (∀ word : List (Fin 1), ∀ A O : CMatrix (Fin 16) (Fin 16),
    Matrix.trace (CodeInterface.encoded CodeMediation.encoding16 O *
      CodeInterface.run (fun c => CodeInterface.physicalChannel CodeMediation.encoding16 CodeMediation.encoding16_isometry
        (protocol16 c)) word (CodeInterface.encoded CodeMediation.encoding16 A))=
      Matrix.trace (O*CodeInterface.run protocol16 word A))

theorem supplied_adapters : SuppliedAdapters :=
  ⟨actual_code_graph_state,shared_actual_matter.1,actual_parameters_consistent,
   incompatible_parameters.2.2,graph_input_differs_from_dynamic_input,code8_all_words,code16_all_words⟩

/-- The original quantified conditional theorem is retained in full. Its
concrete finite instantiation adds constructed input/output objects and ONLY
the common-model adapters actually supplied above. In particular an all-real-q
quantum EnsembleAdapter and an equality of the distinct code inputs are absent. -/
theorem constructed_finite_integration :
    (FiniteTheorem.CodeComponent.{0,0} ∧ FiniteTheorem.ModularReplicaComponent.{0,0,0,0} ∧ FiniteTheorem.MediationRoutesComponent.{0,0,0}) ∧
    CodeInstance ∧ TensorInstance ∧ MediationInstance ∧ SuppliedAdapters :=
  ⟨FiniteTheorem.finite_integration,code_instance,tensor_instance,mediation_instance,supplied_adapters⟩

/-- Explicit nonempty endpoint. Its data are actual normalized densities; the
scientific outputs are proved, not supplied as assumptions to their carrier. -/
theorem concrete_nonempty_instance :
    ∃ (ρ8 : Density (Fin 8)) (ρ16 : Density (Fin 16)) (ρtensor : Density (TensorGraph.A × TensorGraph.B)),
      ρ8=code8GraphInput ∧ ρ16=code16Input ∧ ρtensor=graphState ∧
      CodeInstance ∧ TensorInstance ∧ MediationInstance ∧ SuppliedAdapters :=
  ⟨code8GraphInput,code16Input,graphState,rfl,rfl,rfl,
   code_instance,tensor_instance,mediation_instance,supplied_adapters⟩


namespace ModularModel
/-- Nonzero response on the constructed ModularInput ITSELF. This makes the
shared v=1 tangent nonvacuous, in addition to the accepted TensorGraph curve. -/
theorem actual_modular_entropy_derivative : HasDerivAt (family 1).entropy (Real.log 3) 0 := by
  have hp : HasDerivAt (fun s : ℝ => reference+s) 1 0 := by
    simpa using (hasDerivAt_const (0:ℝ) reference).add (hasDerivAt_id (0:ℝ))
  have hb : HasDerivAt TensorGraph.c1 (Real.log 3) (reference+0) := by
    simpa only [reference,add_zero] using TensorGraph.quarter_c1_derivative
  have hd : HasDerivAt (fun s => TensorGraph.c1 (reference+s)) (Real.log 3) 0 := by
    simpa only [Function.comp_def,mul_one] using hb.comp 0 hp
  apply hd.congr_of_eventuallyEq
  filter_upwards [parameter_near 1] with s hs
  change TensorGraph.physicalEntropy (parameter 1 s)=TensorGraph.c1 (reference+s)
  rw [TensorGraph.physicalEntropy_eq _ (parameter_legal 1 s),hs.1]
  simp

theorem actual_modular_covector_nonzero : (ModularReplica.M input) (0:Fin 1) (1:ℝ)=Real.log 3 ∧
    (ModularReplica.M input) (0:Fin 1) (1:ℝ)≠0 := by
  have hd := ModularReplica.modular_entropy_hasDerivAt input (0:Fin 1) (1:ℝ)
  have he : (ModularReplica.M input) (0:Fin 1) (1:ℝ)=Real.log 3 := hd.unique actual_modular_entropy_derivative
  exact ⟨he,by rw [he]; exact ne_of_gt (Real.log_pos (by norm_num))⟩

end ModularModel

/-- Exact spectator partial trace for any actual4x4 label density, before
specializing either the initial or evolved16D family. -/
theorem tensorFlat_matter_readout (label m : Density (Fin 4)) :
    matterReadout16 (label.tensorFlat m).matrix=m.matrix := by
  ext i j
  change (∑ g : Fin 4, (label.matrix ⊗ₖ m.matrix)
    ((finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm (finProdFinEquiv (g,i)))
    ((finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm (finProdFinEquiv (g,j))))=m.matrix i j
  simp only [Equiv.symm_apply_apply,Matrix.kronecker_apply]
  rw [← Finset.sum_mul]
  change Matrix.trace label.matrix*m.matrix i j=m.matrix i j
  rw [label.trace_one,one_mul]

/-- The actual native16D controlled mediator preserves the SAME matter
spectator after its genuine phase/unitary/discard operation. -/
theorem mediated_family16_matter_readout (m : Density (Fin 4)) (p : SAU.BParameter) :
    matterReadout16 (CodeInterface.mediatorOutput (CodeInterface.codePath CodeMediation.roles16)
      CodeMediation.phaseBranch (Density.basis (0:Fin 1)).matrix (SAU.bInput m p).matrix)=m.matrix := by
  rw [CodeMediation.phase_mediation,CodeMediation.code16_phase_gate]
  change matterReadout16 (FamilyB.fullMediator*(FamilyB.state p.val p.property.1 p.property.2 m).matrix*
    FamilyB.fullMediatorᴴ)=m.matrix
  rw [← FamilyB.fullOutput_physical]
  exact tensorFlat_matter_readout _ _

/-- Cross-component consistency is unchanged by the actual16D mediation,
with the full original Hilbert carriers and spectator readout retained. -/
theorem mediated_parameter_dictionary (rg rm : ℝ)
    (hg : rg ∈ Set.Icc (0:ℝ) 1) (hm : rm ∈ Set.Icc (0:ℝ) 1) (p : SAU.BParameter) :
    (partialTraceRight ((matterReadout16 (CodeInterface.mediatorOutput
      (CodeInterface.codePath CodeMediation.roles16) CodeMediation.phaseBranch
      (Density.basis (0:Fin 1)).matrix
      (SAU.bInput ((TensorGraph.matterBond rm hm).reindex finProdFinEquiv) p).matrix)).submatrix
        (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4))=(TensorGraph.tau rg hg).matrix) ↔ rm=rg := by
  rw [mediated_family16_matter_readout]
  rw [matter_reindex_submatrix]
  exact parameter_compatible_iff rg rm hg hm


/-- One literal application of the qualified mediation/routes component, with
all raw premises constructed. The analytic threshold iff is explicitly grouped
UNDER both range implications, matching the proposal and root's header repair. -/
theorem combined_mediation_application :
    MediationRoutes.ControlledReturn ControlledModel.environment ControlledModel.branch ControlledModel.branch_isometry ∧
    MediationRoutes.RouteReturn FamilyA.sector initialOne MeanFieldModel.source MeanFieldModel.noisyRecord
      MeanFieldModel.source 0 0 2 0 1 ∧
    (∀ r φ : ℝ, 0≤r → r≤1 →
      ((Mediation.UniformPhase.pt r (Mediation.UniformPhase.phase φ)).PosSemidef ↔
        r≤1/(1+2*|Real.sin (φ/2)|))) ∧
    MediationRoutes.RecordReturn RecordModel.initial RecordModel.phases RecordModel.unitary 0 ∧
    MediationRoutes.SevenClassifications ∧
    (∀ x y ε,
      ((MediationRoutes.classificationTuple ControlledModel.environment ControlledModel.branch ControlledModel.branch_isometry x y ε).1 ↔
        (MediationRoutes.classificationTuple ControlledModel.environment ControlledModel.branch ControlledModel.branch_isometry x y ε).2.1) ∧
      ((MediationRoutes.classificationTuple ControlledModel.environment ControlledModel.branch ControlledModel.branch_isometry x y ε).2.2.1 ↔
        ¬ (MediationRoutes.classificationTuple ControlledModel.environment ControlledModel.branch ControlledModel.branch_isometry x y ε).2.1)) ∧
    (Mediation.Classification.HasBinaryRecord (Mediation.Classification.onePairConditional (0,0))
      (Mediation.Classification.onePairConditional (1,1)) 0 ∧
      ¬ Mediation.Classification.SeparableMatrix Mediation.Classification.onePairOutput.matrix) :=
  MediationRoutes.finite_mediation_routes ControlledModel.environment ControlledModel.branch ControlledModel.branch_isometry
    FamilyA.sector initialOne MeanFieldModel.source MeanFieldModel.noisyRecord MeanFieldModel.source 0 0 2 0 1
    MeanFieldModel.source_bounded MeanFieldModel.source_bounded
    RecordModel.initial RecordModel.initial_normalized RecordModel.phases RecordModel.phases_unit
    RecordModel.unitary RecordModel.unitary_isometry 0 (by norm_num) (by norm_num)

/-- Same actual graph/16D matter interface after mediation, on the concrete
shared parameter. Its incompatible counterpart is ruled out by the matrix iff. -/
theorem concrete_mediated_parameter_return :
    partialTraceRight ((matterReadout16 (CodeInterface.mediatorOutput
      (CodeInterface.codePath CodeMediation.roles16) CodeMediation.phaseBranch
      (Density.basis (0:Fin 1)).matrix code16Input.matrix)).submatrix (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)) =
        (TensorGraph.tau reference reference_legal).matrix :=
  (mediated_parameter_dictionary reference reference reference_legal reference_legal SAU.bOne).mpr rfl

/-- Exact finite instantiation endpoint. Universal conditional claims, actual
finite native-scale claims, actual parameter adapters and the deliberate
separate-input demarcation are all retained in the exported output. -/
def ConstructedOutputs : Prop :=
  CodeInstance ∧ TensorInstance ∧ MediationInstance ∧ SuppliedAdapters ∧
  (ModularReplica.M ModularModel.input) (0:Fin 1) (1:ℝ)=Real.log 3 ∧
  (ModularReplica.M ModularModel.input) (0:Fin 1) (1:ℝ)≠0 ∧
  partialTraceRight ((matterReadout16 (CodeInterface.mediatorOutput
    (CodeInterface.codePath CodeMediation.roles16) CodeMediation.phaseBranch
    (Density.basis (0:Fin 1)).matrix code16Input.matrix)).submatrix (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4))=
      (TensorGraph.tau reference reference_legal).matrix

theorem actual_instantiated_integration :
    (FiniteTheorem.CodeComponent.{0,0} ∧ FiniteTheorem.ModularReplicaComponent.{0,0,0,0} ∧
      FiniteTheorem.MediationRoutesComponent.{0,0,0}) ∧ ConstructedOutputs :=
  ⟨FiniteTheorem.finite_integration,code_instance,tensor_instance,mediation_instance,supplied_adapters,
   ModularModel.actual_modular_covector_nonzero.1,ModularModel.actual_modular_covector_nonzero.2,
   concrete_mediated_parameter_return⟩

theorem concrete_nonempty_endpoint :
    ∃ (ρ8 : Density (Fin 8)) (ρ16 : Density (Fin 16)) (ρtensor : Density (TensorGraph.A × TensorGraph.B)),
      ρ8=code8GraphInput ∧ ρ16=code16Input ∧ ρtensor=graphState ∧ ConstructedOutputs :=
  ⟨code8GraphInput,code16Input,graphState,rfl,rfl,rfl,actual_instantiated_integration.2⟩


namespace RecordModel
/-- Exact Gram of the PERFECT-RECORD SETTING. This is not the coherent CZ Gram. -/
theorem record_gram_one : P2545.actualGram initial phases unitary=(1:CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2)) := by
  ext x y
  by_cases hxy : x=y
  · subst y
    simpa only [Matrix.one_apply_eq] using
      P2545.actualGram_diagonal initial initial_normalized phases phases_unit unitary unitary_isometry x
  · rw [Matrix.one_apply_ne hxy,P2545.actualGram_overlap]
    simp only [phases,one_mul,star_one]
    change P751PureTensorBlocks.pairing
      (P751PureTensorBlocks.tensorKet (fun k => P2545.conditionalKet initial unitary k y))
      (P751PureTensorBlocks.tensorKet (fun k => P2545.conditionalKet initial unitary k x))=0
    rw [P751PureTensorBlocks.pairing_tensor]
    change (∏ k : Fin 1, P579.pairing
      (P2545.conditionalKet initial unitary k y)
      (P2545.conditionalKet initial unitary k x))=0
    simp [local_orthogonal _ y x (Ne.symm hxy)]

theorem code_gram_one : Mediation.ControlledSchur.gram environment.matrix codeBranch=
    (1:CMatrix (Fin 4) (Fin 4)) := by
  have h : Mediation.ControlledSchur.gram environment.matrix branch =
      (1:CMatrix (Fin 2 × Fin 2) (Fin 2 × Fin 2)) := actual_gram_identity.trans record_gram_one
  ext x y
  change Mediation.ControlledSchur.gram environment.matrix branch
    (CodeMediation.massBits.symm x) (CodeMediation.massBits.symm y) = (1:CMatrix (Fin 4) (Fin 4)) x y
  rw [h]
  simp only [Matrix.one_apply,CodeMediation.massBits.symm.injective.eq_iff]

/-- The recording channel removes this off-diagonal for EVERY native8D input. -/
theorem record_output_zero_entry (A : CMatrix (Fin 8) (Fin 8)) :
    CodeMediation.physicalPathOutput8 codeBranch codeBranch_isometry environment.matrix A 0 3=0 := by
  rw [CodeMediation.physicalPathOutput8_return,CodeMediation.code8_native_return,code_gram_one]
  simp [Mediation.ControlledSchur.schur,Matrix.one_apply]

end RecordModel

/-- The coherent and perfect-record settings are SEPARATE supplied adapters.
The actual original FamilyA input distinguishes their decoded quantum outputs.
No statement credits the record/SEP setting with the coherent negativity1/2. -/
theorem actual_mediator_settings_differ :
    CodeMediation.physicalPathOutput8 RecordModel.codeBranch RecordModel.codeBranch_isometry
      RecordModel.environment.matrix initialOne.matrix ≠
    CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
      (Density.basis (0:Fin 1)).matrix initialOne.matrix := by
  have hc : CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
      (Density.basis (0:Fin 1)).matrix initialOne.matrix 0 3=(-1/4:ℂ) := by
    rw [both_native_mediator_outputs.1]
    change (FamilyA.outputState 1 (by norm_num) (by norm_num)).matrix 0 3=(-1/4:ℂ)
    rw [FamilyA.outputState_matrix]
    change (-(1:ℂ)/4)=(-1/4:ℂ)
    norm_num
  intro h
  have he := congrArg (fun A : CMatrix (Fin 4) (Fin 4) => A 0 3) h
  change CodeMediation.physicalPathOutput8 RecordModel.codeBranch RecordModel.codeBranch_isometry
    RecordModel.environment.matrix initialOne.matrix 0 3 =
    CodeMediation.physicalPathOutput8 CodeMediation.phaseBranch CodeMediation.phaseBranch_isometry
      (Density.basis (0:Fin 1)).matrix initialOne.matrix 0 3 at he
  rw [RecordModel.record_output_zero_entry,hc] at he
  norm_num at he

namespace MeanFieldModel
open Routes.Jensen Routes.Conditioning

theorem exact_center_pure (b : Fin 2) :
    let hb : 0<reportMass prior exactRecord b := by rw [exact_mass]; norm_num
    CenterPure (sectorLaw FamilyA.sector (conditionedDensity FamilyA.sector exactRecord b initialOne hb)) := by
  dsimp only
  rw [conditioned_posterior_return]
  exact resolved_posterior_centerPure prior exactRecord source source exact_source_resolution
    (by intro a c h; apply Fin.ext; change (a.val:ℝ)=(c.val:ℝ) at h; exact_mod_cast h)
    b (by rw [exact_mass]; norm_num)

/-- Actual approximate-conditioned quantum route has a nonzero residual, with
its exact value obtained from the constructed posterior, not assumed away. -/
theorem noisy_physical_residual (b : Fin 2) :
    let hb : 0<reportMass prior noisyRecord b := by rw [noisy_mass]; norm_num
    branchGap FamilyA.sector noisyRecord b initialOne hb zeroProbe source rotationProbe oneEffect=3/16 := by
  dsimp only
  rw [bounded_branch_gap FamilyA.sector noisyRecord b initialOne
    (by change 0<reportMass prior noisyRecord b; rw [noisy_mass]; norm_num) source
    (fun a => ⟨by have := (source_bounded a).1; linarith,(source_bounded a).2⟩)]
  have hv := (noisy_conditional_variance b).1
  rwa [conditioned_posterior_return] at hv

end MeanFieldModel

end SixBirdsQGGR.Integration.Instances
