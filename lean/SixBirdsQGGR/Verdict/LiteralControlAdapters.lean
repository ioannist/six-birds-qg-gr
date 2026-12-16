import Lean.Util.CollectAxioms
import SixBirdsQGGR.Verdict.NamedComparison
import SixBirdsQGGR.Verdict.SemanticParentControls
import SixBirdsQGGR.Mediation.AtomicMediatorAlgebra

/-! P6150 SOURCE ONLY. The two ORIGINAL SEMANTICS discriminators on the
literal expanded Main quantum/geometry maps. No row observation, Newton,
Zych, semantic certificate or desired factorization is an input field.
P6142 supplies the identity-model dictionary; the accepted original controls
supply the actual weight split and actual fair-I/X marginal split.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters
open Process Mediation Packages

namespace Hilbert

/-- Source data witness membership only; they do not prescribe a parent value. -/
def state (n : Parents.Nominal) : State NamedComparison.model := NamedComparison.dataState (Parents.sourceData n)

theorem source_point (n : Parents.Nominal) : (Parents.sourceData n).point=n :=
  Subtype.ext (Parents.sourceData_matrix n).symm

theorem process_return (n : Parents.Nominal) : (state n).val.2=n.val := by
  rw [state,NamedComparison.dataState,NamedComparison.reached_process]
  exact (Parents.sourceData_matrix n).symm

theorem quantum_return (n : Parents.Nominal) :
    quantum NamedComparison.model (state n)=(NamedComparison.matter.matrix,Parents.qQ n,deltaD NamedComparison.model.spectral) := by
  rw [state,NamedComparison.data_quantum,source_point]

theorem geometry_return (n : Parents.Nominal) :
    geometry NamedComparison.model (state n)=
      ((Sum.inl (fun c => (Parents.qG n c).re) : FrozenCarrier.GravityValue.{0} NamedComparison.core),
        Parents.qG n,NamedComparison.model.force.potential,deltaN NamedComparison.model.spectral) := by
  rw [state,NamedComparison.data_geometry,source_point]

theorem represented_positive (j : State NamedComparison.model) :
    j.val.1.PosSemidef ∧ ProjectorValid j.val.2 := by
  obtain ⟨p,hp⟩ := j.property
  rw [← hp]
  exact ⟨(FrozenCarrier.nativeOutput NamedComparison.model.core p.val).positive,
    FrozenCarrier.actual_order_validity _ _⟩

/-- Native AB and deltaD stay fixed. The original unweighted combs agree. -/
theorem equal_actual_quantum :
    quantum NamedComparison.model (state Parents.weightThird)=
      quantum NamedComparison.model (state Parents.weightTwoThirds) := by
  rw [quantum_return,quantum_return,Parents.weight_split_equal_quantum]

/-- Extract the retained sector component of the FULL actual geometry tuple. -/
theorem different_actual_geometry :
    geometry NamedComparison.model (state Parents.weightThird) ≠
      geometry NamedComparison.model (state Parents.weightTwoThirds) := by
  intro h
  rw [geometry_return,geometry_return] at h
  exact Parents.weight_split_different_geometry (congrArg (fun x => x.2.1) h)

theorem actual_nonfactor : ¬ FactorsOnImage (quantum NamedComparison.model) (geometry NamedComparison.model) := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  exact ⟨state Parents.weightThird,state Parents.weightTwoThirds,
    equal_actual_quantum,different_actual_geometry⟩

/-- Literal control: an admitted Hilbert-represented model, with actual positive
states and injective representation, still fails the necessary SHADOW_Q clause. -/
theorem original_hilbert_control :
    (∀ r, admitted r NamedComparison.model) ∧
      Function.Injective (represented NamedComparison.model) ∧
      (∀ j : State NamedComparison.model, j.val.1.PosSemidef ∧ ProjectorValid j.val.2) ∧
      ¬ FactorsOnImage (quantum NamedComparison.model) (geometry NamedComparison.model) :=
  ⟨NamedComparison.benchmark_admitted,Subtype.val_injective,represented_positive,actual_nonfactor⟩

theorem no_shadowQ (r : Row) : ¬ certificate r .shadowQ NamedComparison.model :=
  fun h => actual_nonfactor h.1

end Hilbert

namespace FairNative
abbrev AB := Classification.Path

/-- Classical M controls the local matter response. This reverses the
control/target layout of a path-controlled mediator gate, explicitly. -/
def response (g : Qubit) : CMatrix Qubit Qubit := if g=0 then 1 else SemanticParentControls.FairClassicalMediator.x
def «local» : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  (ControlledSchur.controlled response).submatrix
    (Equiv.prodComm Qubit Qubit) (Equiv.prodComm Qubit Qubit)

theorem local_isometry : IsEncoding «local» := by
  have hu : IsEncoding (ControlledSchur.controlled response) :=
    ControlledSchur.controlled_isometry response (fun g => by
      by_cases hg : g=0
      · rw [show response g=1 from if_pos hg]
        change (1 : CMatrix Qubit Qubit)ᴴ*1=1
        simp only [Matrix.conjTranspose_one,Matrix.one_mul]
      · simpa [response,hg] using SemanticParentControls.FairClassicalMediator.x_isometry)
  change «local»ᴴ*«local»=1
  rw [«local»,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    show (ControlledSchur.controlled response)ᴴ*ControlledSchur.controlled response=1 from hu,
    Matrix.submatrix_one_equiv]

def alphabet : ProcessEmbedding.NativeAlphabet (Fin 2) (Fin 2) where
  lab c := if c=0 then .a else .b
  operation _ := «local»
  unitary _ := local_isometry

theorem local_CQ : NativeClassicalWire.CQ «local» := by
  intro i j g h hgh
  change (if g=h then response g i j else 0)=0
  exact if_neg hgh

theorem primitive_commutation (c : Fin 2) : AtomicMediatorAlgebra.AtomicCommutation (alphabet.operation c) :=
  AtomicMediatorAlgebra.atomicCommutation_of_CQ «local» local_CQ

theorem global_CQ (c : Fin 2) : NativeClassicalWire.CQ (ProcessEmbedding.globalOperation alphabet c) :=
  AtomicMediatorAlgebra.globalOperation_CQ alphabet c (primitive_commutation c)

theorem primitive_classical (c : Fin 2) : NativeClassicalWire.PreservesClassical (NativeGPTProcessApplication.jointPhi alphabet c) :=
  AtomicMediatorAlgebra.jointPhi_preservesClassical alphabet c (primitive_commutation c)

/-- Native spectator layout agrees with the original conditional local I/X
responses. This is an all-entry operator equality, not a selected-state fit. -/
def labResponse (c : Fin 2) (g : Qubit) : CMatrix AB AB :=
  if g=0 then 1 else if c=0 then SemanticParentControls.FairClassicalMediator.x ⊗ₖ (1 : CMatrix Qubit Qubit)
    else (1 : CMatrix Qubit Qubit) ⊗ₖ SemanticParentControls.FairClassicalMediator.x

theorem global_dictionary (c : Fin 2) :
    ProcessEmbedding.globalOperation alphabet c=NativeClassicalWire.embedMatrix (labResponse c) := by
  ext ⟨⟨a,b⟩,g⟩ ⟨⟨i,j⟩,h⟩
  fin_cases c
  · change ((if b=j then (1:ℂ) else 0)*(if g=h then response g a i else 0))=
      (if g=h then labResponse 0 g (a,b) (i,j) else 0)
    fin_cases g <;> fin_cases h <;> by_cases hai : a=i <;> by_cases hbj : b=j <;>
      simp [response,labResponse,Matrix.kroneckerMap_apply,Matrix.one_apply,
        Prod.mk.injEq,ite_and,ite_mul,mul_ite,mul_comm,hai,hbj]
  · change ((if a=i then (1:ℂ) else 0)*(if g=h then response g b j else 0))=
      (if g=h then labResponse 1 g (a,b) (i,j) else 0)
    fin_cases g <;> fin_cases h <;> by_cases hai : a=i <;> by_cases hbj : b=j <;>
      simp [response,labResponse,Matrix.kroneckerMap_apply,Matrix.one_apply,
        Prod.mk.injEq,ite_and,ite_mul,mul_ite,mul_comm,hai,hbj]

def word : List (Fin 2) := [0,1]
def jointResponse (g : Qubit) : CMatrix AB AB := if g=0 then 1 else SemanticParentControls.FairClassicalMediator.flipBoth

theorem circuit_dictionary : ProcessEmbedding.circuit alphabet word=NativeClassicalWire.embedMatrix jointResponse := by
  change (1*ProcessEmbedding.globalOperation alphabet 1)*ProcessEmbedding.globalOperation alphabet 0=_
  rw [Matrix.one_mul]
  rw [global_dictionary,global_dictionary]
  change Matrix.blockDiagonal (labResponse 1)*Matrix.blockDiagonal (labResponse 0)=_
  rw [← Matrix.blockDiagonal_mul]
  apply congrArg Matrix.blockDiagonal
  funext g
  by_cases hg : g=0
  · simp [labResponse,jointResponse,hg]
  · simp only [labResponse,jointResponse,hg,if_false,show (1 : Fin 2) ≠ 0 by decide,
      if_pos rfl]
    simp only [ite_true]
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    rfl

def fair : Density (Fin 2) := NativeGPTProcessApplication.classicalDensity SemanticParentControls.FairClassicalMediator.fairState

theorem fair_diagonal : NativeGPTProcessApplication.DiagonalMediator fair := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ hij

theorem initial_dictionary (rho : Density AB) :
    rho.matrix ⊗ₖ fair.matrix = NativeClassicalWire.embedMatrix (fun g => SemanticParentControls.FairClassicalMediator.fairState.weight g • rho.matrix) :=
  congrArg NativeClassicalWire.matrix (NativeGPTProcessApplication.initial_embed rho SemanticParentControls.FairClassicalMediator.fairState)

theorem conjugation_dictionary (V : Qubit → CMatrix AB AB)
    (P : Qubit → CMatrix AB AB) :
    NativeClassicalWire.embedMatrix V*NativeClassicalWire.embedMatrix P*(NativeClassicalWire.embedMatrix V)ᴴ=
      NativeClassicalWire.embedMatrix (fun g => V g*P g*(V g)ᴴ) := by
  change Matrix.blockDiagonal V*Matrix.blockDiagonal P*(Matrix.blockDiagonal V)ᴴ=_
  rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
  rfl

theorem output_dictionary (rho : Density AB) :
    (ProcessEmbedding.nativeState alphabet word (rho.tensor fair)).matrix=(SemanticParentControls.FairClassicalMediator.jointState rho).matrix := by
  change ProcessEmbedding.circuit alphabet word*(rho.matrix ⊗ₖ fair.matrix)*
    (ProcessEmbedding.circuit alphabet word)ᴴ=NativeClassicalWire.embedMatrix (SemanticParentControls.FairClassicalMediator.blockState rho)
  rw [circuit_dictionary,initial_dictionary,conjugation_dictionary]
  apply congrArg NativeClassicalWire.embedMatrix
  funext g
  fin_cases g
  · change (1 : CMatrix AB AB)*(SemanticParentControls.FairClassicalMediator.fairState.weight 0 • rho.matrix)*1ᴴ=
      SemanticParentControls.FairClassicalMediator.fairState.weight 0 • rho.matrix
    simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  · change SemanticParentControls.FairClassicalMediator.flipBoth*
      (SemanticParentControls.FairClassicalMediator.fairState.weight 1 • rho.matrix)*
      SemanticParentControls.FairClassicalMediator.flipBothᴴ=
        SemanticParentControls.FairClassicalMediator.fairState.weight 1 •
          (SemanticParentControls.FairClassicalMediator.flipBoth*rho.matrix*
            SemanticParentControls.FairClassicalMediator.flipBothᴴ)
    rw [Matrix.mul_smul,Matrix.smul_mul]


/-- Full standard classical effect/observable algebra, rather than a diagonal
prepared density paired with an unrestricted noncommutative access algebra. -/
def access : StarSubalgebra ℂ (CMatrix (Fin 2) (Fin 2)) where
  toSubalgebra := (Matrix.diagonalAlgHom (n := Fin 2) (α := ℂ) ℂ).range
  star_mem' := by
    rintro X ⟨d,hd⟩
    refine ⟨star d,?_⟩
    change Matrix.diagonal (star d)=star X
    rw [← hd]
    exact (Matrix.diagonal_conjTranspose d).symm

theorem access_diagonal (X : CMatrix (Fin 2) (Fin 2)) :
    X ∈ access ↔ ∀ i j, i ≠ j → X i j=0 := by
  change (∃ d : Fin 2 → ℂ, Matrix.diagonal d=X) ↔ _
  constructor
  · rintro ⟨d,rfl⟩ i j hij
    exact Matrix.diagonal_apply_ne d hij
  · intro h
    refine ⟨fun i => X i i,?_⟩
    ext i j
    by_cases hij : i=j
    · subst j; simp
    · rw [Matrix.diagonal_apply_ne _ hij,h i j hij]

def core : FrozenCarrier.Theory :=
  ⟨2,by norm_num,2,alphabet,word,none,.shared 1 NamedComparison.layout,.classical⟩
def preparation (rho : Density AB) : FrozenCarrier.Preparation core :=
  ⟨rho,fair,Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩

def model : Model where
  core := core
  point := preparation SemanticParentControls.FairClassicalMediator.zeroInput
  domain := ⟨none,some ⟨Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩,some fair,false⟩
  referenceMediator := fair
  temporal := NamedComparison.temporal
  temporalWord := []
  force := NamedComparison.model.force
  spectral := NamedComparison.model.spectral
  access := access
  pathSectorCount := 1
  pathSector _ := 0
  generator _ := 0
  gravityCode _ := false
  duration _ := 0
  contextCount := 0
  contexts := Fin.elim0
  menu := []
  capacity := 32768

theorem preparation_allowed (rho : Density AB) : allowed model (preparation rho) := by
  refine ⟨trivial,rfl,rfl,?_,?_⟩
  · intro i j hij
    exact Matrix.diagonal_apply_ne _ hij
  · intro h
    cases h

def reached (rho : Density AB) : State model :=
  actualState model ⟨preparation rho,preparation_allowed rho⟩

theorem reached_native (rho : Density AB) : (reached rho).val.1=(SemanticParentControls.FairClassicalMediator.jointState rho).matrix :=
  output_dictionary rho

theorem reached_valid (rho : Density AB) :
    (reached rho).val.1.PosSemidef ∧ Matrix.trace (reached rho).val.1=1 ∧
      ProjectorValid (reached rho).val.2 := by
  refine ⟨?_,?_,FrozenCarrier.actual_order_validity core (preparation rho)⟩
  · rw [reached_native]
    exact (SemanticParentControls.FairClassicalMediator.jointState rho).positive
  · rw [reached_native]
    exact (SemanticParentControls.FairClassicalMediator.jointState rho).trace_one

theorem order_control : (FrozenCarrier.orderControl core (preparation SemanticParentControls.FairClassicalMediator.zeroInput)).matrix=fair.matrix := by
  ext i j
  change (∑ k : Fin 1, fair.matrix i j)=fair.matrix i j
  simp

theorem reached_process (rho : Density AB) :
    (reached rho).val.2=switch (Parents.basisTarget 0) fair.matrix := by
  change switch (Parents.basisTarget 0)
    (FrozenCarrier.orderControl core (preparation rho)).matrix=_
  have hc : (FrozenCarrier.orderControl core (preparation rho)).matrix=
      (FrozenCarrier.orderControl core (preparation SemanticParentControls.FairClassicalMediator.zeroInput)).matrix := rfl
  rw [hc,order_control]

/-- The SAME actual native circuit restores the fair mediator, on every AB
density. This is derived from trace one of each actual conditional state. -/
theorem reached_mediator (rho : Density AB) :
    (FrozenCarrier.mediatorOutput core (preparation rho)).matrix=fair.matrix := by
  change partialTraceRight (((reached rho).val.1).submatrix
    (Equiv.prodComm AB Qubit).symm (Equiv.prodComm AB Qubit).symm)=fair.matrix
  rw [reached_native]
  ext g h
  change (∑ i : AB, if g=h then SemanticParentControls.FairClassicalMediator.blockState rho g i i else 0)=
    if g=h then (SemanticParentControls.FairClassicalMediator.fairState.weight g : ℂ) else 0
  by_cases hgh : g=h
  · simp only [if_pos hgh]
    change Matrix.trace (SemanticParentControls.FairClassicalMediator.blockState rho g)=
      (SemanticParentControls.FairClassicalMediator.fairState.weight g : ℂ)
    rw [SemanticParentControls.FairClassicalMediator.blockState,Matrix.trace_smul,
      (SemanticParentControls.FairClassicalMediator.conditionalState rho g).trace_one]
    simp
  · simp only [if_neg hgh,Finset.sum_const_zero]

theorem quantum_return (rho : Density AB) :
    quantum model (reached rho)=
      (SemanticParentControls.FairClassicalMediator.quantumParent rho,conditionalComb (switch (Parents.basisTarget 0) fair.matrix),
        deltaD model.spectral) := by
  apply Prod.ext
  · change partialTraceRight (reached rho).val.1=SemanticParentControls.FairClassicalMediator.quantumParent rho
    rw [reached_native]
    rfl
  · exact Prod.ext (congrArg conditionalComb (reached_process rho)) rfl

theorem geometry_return (rho : Density AB) :
    geometry model (reached rho)=
      ((Sum.inl SemanticParentControls.FairClassicalMediator.fairState.weight : FrozenCarrier.GravityValue.{0} core),
        sectorWeight (switch (Parents.basisTarget 0) fair.matrix),
        model.force.potential,deltaN model.spectral) := by
  apply Prod.ext
  · change Sum.inl (fun g =>
      ((FrozenCarrier.mediatorOutput core (preparation rho)).matrix g g).re)=_
    rw [reached_mediator]
    apply congrArg Sum.inl
    funext g
    change (Matrix.diagonal (fun i =>
      (SemanticParentControls.FairClassicalMediator.fairState.weight i : ℂ)) g g).re=_
    rw [Matrix.diagonal_apply_eq]
    rfl
  · exact Prod.ext (congrArg sectorWeight (reached_process rho)) rfl

theorem actual_equal_geometry :
    geometry model (reached SemanticParentControls.FairClassicalMediator.zeroInput)=geometry model (reached SemanticParentControls.FairClassicalMediator.plusInput) := by
  rw [geometry_return,geometry_return]

theorem actual_different_quantum :
    quantum model (reached SemanticParentControls.FairClassicalMediator.zeroInput) ≠ quantum model (reached SemanticParentControls.FairClassicalMediator.plusInput) := by
  intro h
  rw [quantum_return,quantum_return] at h
  exact SemanticParentControls.FairClassicalMediator.original_quantum_split (congrArg Prod.fst h)

theorem actual_nonfactor : ¬ FactorsOnImage (geometry model) (quantum model) := by
  apply (not_factorsOnImage_iff_split _ _).mpr
  exact ⟨reached SemanticParentControls.FairClassicalMediator.zeroInput,reached SemanticParentControls.FairClassicalMediator.plusInput,actual_equal_geometry,actual_different_quantum⟩

theorem composite_access_CQ (X : CMatrix (Qubit × Fin 2) (Qubit × Fin 2)) :
    CompositeAccess model X ↔ NativeClassicalWire.CQ X := by
  change (∀ a b : Qubit,
    X.submatrix (fun g => (a,g)) (fun g => (b,g))∈access) ↔ NativeClassicalWire.CQ X
  constructor
  · intro h a b g k hgk
    exact (access_diagonal _).mp (h a b) g k hgk
  · intro h a b
    apply (access_diagonal _).mpr
    intro g k hgk
    exact h a b g k hgk

theorem operational_closure : OperationalClosure model := by
  intro c X hX
  apply (composite_access_CQ _).mpr
  exact AtomicMediatorAlgebra.CQ_mul _ _ (AtomicMediatorAlgebra.CQ_mul _ _ (AtomicMediatorAlgebra.CQ_conjTranspose «local» local_CQ)
    ((composite_access_CQ X).mp hX)) local_CQ

theorem diagonal_resolution (d : Fin 2 → ℂ) :
    Matrix.diagonal d=∑ i : Fin 2, d i • NativeClassicalWire.atomicMatrix i := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two,NativeClassicalWire.atomicMatrix,Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul]

theorem atomic_frame : AtomicFrame model 2 NativeClassicalWire.atomicMatrix := by
  refine ⟨?_,?_,AtomicMediatorAlgebra.mediatorProjector_resolution,?_⟩
  · intro i
    refine ⟨(NativeClassicalWire.atomicMatrix_positive i).isHermitian,AtomicMediatorAlgebra.mediatorProjector_idempotent i,?_⟩
    intro hi
    have he := congrArg (fun X : CMatrix (Fin 2) (Fin 2) => X i i) hi
    simp [NativeClassicalWire.atomicMatrix] at he
  · intro i j hij
    change Matrix.diagonal (fun k => if k=i then (1:ℂ) else 0)*
      Matrix.diagonal (fun k => if k=j then (1:ℂ) else 0)=0
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a=b
    · subst b
      by_cases hai : a=i <;> by_cases haj : a=j <;> simp_all
    · simp [Matrix.diagonal_apply,hab]
  · intro X
    change (∃ d : Fin 2 → ℂ, Matrix.diagonal d=X) ↔
      ∃ d : Fin 2 → ℂ, X=∑ i : Fin 2, d i • NativeClassicalWire.atomicMatrix i
    constructor
    · rintro ⟨d,rfl⟩; exact ⟨d,diagonal_resolution d⟩
    · rintro ⟨d,hd⟩; exact ⟨d,(diagonal_resolution d).trans hd.symm⟩

/-- Literal GPT-classicality test on the SAME concrete Main model: complete
atomic algebra plus operational closure, not merely the background tag. -/
theorem actual_gpt_classical : classicality .gpt model :=
  ⟨⟨2,NativeClassicalWire.atomicMatrix,atomic_frame⟩,operational_closure⟩

theorem classical_primitive_law : FrozenCarrier.ClassicalPrimitiveLaw core := by
  refine ⟨rfl,?_⟩
  intro c X _ hX
  exact AtomicMediatorAlgebra.CQ_mul _ _ (AtomicMediatorAlgebra.CQ_mul _ _ (global_CQ c) hX)
    (AtomicMediatorAlgebra.CQ_conjTranspose _ (global_CQ c))

theorem initial_CQ (rho : Density AB) :
    NativeClassicalWire.CQ (FrozenCarrier.initial core (preparation rho)).matrix := by
  change NativeClassicalWire.CQ (rho.matrix ⊗ₖ fair.matrix)
  rw [initial_dictionary]
  exact NativeClassicalWire.embedMatrix_CQ _

theorem model_admitted (r : Row) : admitted r model := by
  refine ⟨⟨classical_primitive_law,initial_CQ SemanticParentControls.FairClassicalMediator.zeroInput⟩,
    preparation_allowed _,operational_closure,?_⟩
  intro q hq
  cases hq

/-- All original diagonal M states, the ENTIRE hypercube of effects and all
CQ composites are covered by the accepted dictionaries. The actual primitives
have earned, rather than assumed, their support-preservation hypothesis. -/
theorem full_classical_framework :
    (∀ sigma : Density (Fin 2), NativeGPTProcessApplication.DiagonalMediator sigma →
      ∃ p : FiniteGPTMediation.ClassicalState (Fin 2), NativeGPTProcessApplication.classicalDensity p=sigma) ∧
    (∀ q : Fin 2 → ℝ, (NativeClassicalWire.effectMatrix q).PosSemidef ∧ (1-NativeClassicalWire.effectMatrix q).PosSemidef ↔
      ∀ g, 0 ≤ q g ∧ q g ≤ 1) ∧
    (∀ P : Fin 2 → CMatrix AB AB,
      (NativeClassicalWire.embedMatrix P).PosSemidef ↔ ∀ g, (P g).PosSemidef) ∧
    (∀ X : CMatrix (AB × Fin 2) (AB × Fin 2), NativeClassicalWire.CQ X → NativeClassicalWire.embedMatrix (NativeClassicalWire.block X)=X) ∧
    (∀ (q : Fin 2 → ℝ) (X : CMatrix (AB × Fin 2) (AB × Fin 2)),
      (Matrix.trace (((1 : CMatrix AB AB) ⊗ₖ NativeClassicalWire.effectMatrix q)*X)).re=
        ∑ g, q g*(Matrix.trace (NativeClassicalWire.block X g)).re) ∧
    (∀ c : Fin 2, NativeClassicalWire.PreservesClassical (NativeGPTProcessApplication.jointPhi alphabet c)) :=
  ⟨NativeGPTProcessApplication.diagonal_density_coverage,NativeClassicalWire.effectMatrix_hypercube_iff,
    NativeClassicalWire.embedMatrix_positive_iff,NativeClassicalWire.embedMatrix_block,
    NativeClassicalWire.native_effect_probability,primitive_classical⟩

/-- Exact whole-word/effect dictionary on the entire standard CQ composite.
The positivity and support hypotheses of the universal D2 law are earned by
the actual matrices above; no final word or readout equality is assumed. -/
theorem all_classical_words_readout (s : List (Fin 2))
    (p : Fin 2 → NativeClassicalWire.Hermitian AB) (hp : NativeClassicalWire.BlockPositive p)
    (q : Fin 2 → ℝ) :
    NativeClassicalWire.nativeReadout q
      (NativeClassicalWire.matrix (NativeClassicalWire.nativeRun
        (NativeGPTProcessApplication.jointPhi alphabet) s (NativeClassicalWire.embed p)))=
      NativeClassicalWire.matrix (NativeClassicalWire.readout q
        (NativeClassicalWire.blockRun (NativeGPTProcessApplication.jointPhi alphabet) s p)) :=
  NativeClassicalWire.native_word_readout (NativeGPTProcessApplication.jointPhi alphabet) Set.univ
    (fun c _ => NativeClassicalWire.conjugation_positive (ProcessEmbedding.globalOperation alphabet c))
    (fun c _ => primitive_classical c) s (fun _ _ => Set.mem_univ _) p hp q

/-- Ready accepted D2 law, instantiated for ALL schedules and ALL standard
classical inputs of THIS actual alphabet. No favorable-word substitution. -/
theorem all_classical_words_separable (s : List (Fin 2)) (rho : Density AB)
    (hrho : Classification.SeparableMatrix rho.matrix) (sigma : Density (Fin 2))
    (hsigma : NativeGPTProcessApplication.DiagonalMediator sigma) :
    Classification.SeparableMatrix
      ((ProcessEmbedding.nativeState alphabet s (rho.tensor sigma)).marginalRight).matrix :=
  NativeGPTProcessApplication.actual_diagonal_native_separable alphabet Set.univ (fun c _ => primitive_classical c)
    s (fun _ _ => Set.mem_univ _) rho hrho sigma hsigma

theorem original_inputs_separable :
    Classification.SeparableMatrix SemanticParentControls.FairClassicalMediator.zeroInput.matrix ∧
      Classification.SeparableMatrix SemanticParentControls.FairClassicalMediator.plusInput.matrix := by
  have hz : SemanticParentControls.FairClassicalMediator.zeroInput.matrix=
      ((Density.basis (0 : Qubit)).tensor (Density.basis (0 : Qubit))).matrix := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [SemanticParentControls.FairClassicalMediator.zeroInput,Density.basis_matrix,
        Density.tensor,Matrix.kroneckerMap_apply,Matrix.single_apply]
  constructor
  · rw [hz]
    exact Classification.product_density_separable _ _
  · exact Classification.product_density_separable _ _

theorem original_classical_control :
    (∀ r, admitted r model) ∧ classicality .gpt model ∧
      geometry model (reached SemanticParentControls.FairClassicalMediator.zeroInput)=geometry model (reached SemanticParentControls.FairClassicalMediator.plusInput) ∧
      quantum model (reached SemanticParentControls.FairClassicalMediator.zeroInput) ≠ quantum model (reached SemanticParentControls.FairClassicalMediator.plusInput) ∧
      ¬ FactorsOnImage (geometry model) (quantum model) :=
  ⟨model_admitted,actual_gpt_classical,actual_equal_geometry,actual_different_quantum,actual_nonfactor⟩

theorem no_shadowG (r : Row) : ¬ certificate r .shadowG model :=
  fun h => actual_nonfactor h.1

end FairNative
end SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters

end

#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.source_point
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.process_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.quantum_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.geometry_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.represented_positive
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.equal_actual_quantum
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.different_actual_geometry
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.actual_nonfactor
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.original_hilbert_control
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.Hilbert.no_shadowQ
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.local_isometry
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.local_CQ
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.primitive_commutation
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.global_CQ
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.primitive_classical
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.global_dictionary
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.circuit_dictionary
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.fair_diagonal
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.initial_dictionary
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.conjugation_dictionary
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.output_dictionary
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.access_diagonal
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.preparation_allowed
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.reached_native
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.reached_valid
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.order_control
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.reached_process
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.reached_mediator
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.quantum_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.geometry_return
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.actual_equal_geometry
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.actual_different_quantum
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.actual_nonfactor
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.composite_access_CQ
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.operational_closure
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.diagonal_resolution
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.atomic_frame
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.actual_gpt_classical
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.classical_primitive_law
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.initial_CQ
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.model_admitted
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.full_classical_framework
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.all_classical_words_readout
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.all_classical_words_separable
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.original_inputs_separable
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.original_classical_control
#print axioms SixBirdsQGGR.Verdict.ConcreteSemantics.LiteralControlAdapters.FairNative.no_shadowG
