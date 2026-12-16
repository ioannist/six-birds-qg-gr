import SixBirdsQGGR.Verdict.Completion.D2Local
import SixBirdsQGGR.Verdict.Positive.Output

/-! The 17 local letters used in the D2 actual field model are a single
    compatible Stage 4 realization. The QFT test inspects the gravity
    subtheory. The GPT test inspects all accessible mediator matrices.
    No temporal-order or spectral observation is required or inferred. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
open scoped Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Completion.D2
open Mediation Mediation.NativeFullPreparationRecord Mediation.D2ActualAdapters
open ConcreteSemantics

def core : FrozenCarrier.Theory :=
  ⟨2,by norm_num,7,alphabet7,QFT.actual.word.map number,none,
      .disjoint (Density.basis 0),.qft⟩

def point : FrozenCarrier.Preparation core :=
  ⟨QFT.actual.matter,QFT.actual.field,Process.Parents.basisTarget 0,
    Process.Parents.basisTarget_normalized 0⟩

def model : Model where
  core := core
  point := point
  domain := ⟨none,none,none,false⟩
  referenceMediator := QFT.actual.field
  temporal := PositivePackage.Physics.model.temporal
  temporalWord := []
  force := PositivePackage.Physics.force
  spectral := PositivePackage.Physics.model.spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator n := H (letter n)
  gravityCode _ := true
  duration _ := 1
  contextCount := 0
  contexts := Fin.elim0
  menu := []
  capacity := 32768

def row (κ : Comparator) : Row := ⟨.pos,.seqAGBG,.pos,.unknown,.unknown,κ⟩

theorem lengths : model.core.word.length = 17 ∧ model.core.primitiveCount = 7 := by
  constructor <;> rfl

theorem generations : GeneratorLaw model := by
  intro i
  refine ⟨hermitian (letter i), show (0 : ℝ) ≤ 1 by norm_num,?_,?_⟩
  · intro _
    change localOperation (letter i) =
      NormedSpace.exp ((-Complex.I * ((1 : ℝ) * (1 : ℝ)) : ℂ) • H (letter i))
    simpa using propagate (letter i)
  · intro h
    cases h

theorem all_allowed (p : FrozenCarrier.Preparation core) : allowed model p := by
  refine ⟨trivial,trivial,trivial,trivial,?_⟩
  intro h
  cases h

theorem initial_return :
    FrozenCarrier.directInput model.core model.point = QFT.initial QFT.actual := rfl

theorem native_return :
    FrozenCarrier.nativeOutput model.core model.point = QFT.nativeOutput QFT.actual :=
  state_transport QFT.actual.word (QFT.initial QFT.actual)

theorem physical_return :
    (FrozenCarrier.nativeOutput model.core model.point).marginalRight.matrix =
      QFT.quantumOutput QFT.actual := by
  rw [native_return, QFT.physical_quantum_return]

/-- A rational lower bound on the actual trace-norm negativity, by the
    general spectral Rayleigh bound and the D2 negative quadratic witness. -/
theorem detector :
    (1/8 : ℝ) ≤ entanglementSignal model := by
  unfold entanglementSignal
  rw [physical_return, QFT.actual_output_return]
  have ht : (Classification.partialTranspose Classification.onePairOutput.matrix).trace = 1 :=
    Classification.onePairOutput.trace_one
  have hh : (Classification.partialTranspose Classification.onePairOutput.matrix).IsHermitian := by
    ext a b
    exact congrFun (congrFun Classification.onePairOutput.positive.isHermitian.eq (a.1,b.2)) (b.1,a.2)
  have hn : (∑ i, Complex.normSq (Classification.onePairNegativeVector i)) = 4 := by
    norm_num [Classification.onePairNegativeVector,Fintype.sum_prod_type,Fin.sum_univ_two]
  have hv := Positive.neg_rayleigh_le_negativity _ hh ht
    Classification.onePairNegativeVector (by rw [hn]; norm_num)
  rw [Classification.onePair_negative_quadratic, hn] at hv
  norm_num at hv
  exact hv

theorem opposite :
    classicality .qft model ∧ ¬ classicality .gpt model := by
  refine ⟨rfl,?_⟩
  rintro ⟨⟨k,P',hP⟩,_⟩
  have he := OriginalShadowGControl.atomic_access_commutes model k P' hP
    Classification.pauliX Classification.pauliZ StarSubalgebra.mem_top StarSubalgebra.mem_top
  have h01 := congrArg (fun Z : CMatrix Process.Qubit Process.Qubit => Z 0 1) he
  norm_num [Classification.pauliX,Classification.pauliZ,Matrix.mul_apply,Fin.sum_univ_two] at h01

theorem compatible (κ : Comparator) : model ∈ B (row κ) := by
  refine ⟨⟨trivial,all_allowed point,?_,?_⟩,
    ⟨⟨rfl,fun _ => QFT.actual_mediated.1⟩,PositivePackage.Physics.actual_newton,
      generations,?_,?_⟩,?_,?_,trivial,trivial⟩
  · intro c X _ a b
    exact StarSubalgebra.mem_top
  · intro q hq
    cases hq
  · intro h
    exact (h rfl).elim
  · intro h
    exact (h rfl).elim
  · change (1/40 : ℝ) + 1/1000 < forceSignal model
    rw [show forceSignal model = 1 from PositivePackage.Physics.actual_force_signal]
    norm_num
  · exact lt_of_lt_of_le (by norm_num : (1/100 : ℝ)+1/1000 < 1/8) detector

/-- §6.2(v) jointly on the actual D2 word, including its initial state,
    mediator, generator law and physical readout. Each comparator selects a
    test. Merely changing the row does not change the process. -/
theorem dispute_control :
    QFT.ClQFT QFT.actual ∧ QFT.Med QFT.actual ∧ QFT.Ent QFT.actual ∧
    model ∈ B (row .qft) ∧ rowClassicality (row .qft) model ∧
    model ∈ B (row .gpt) ∧ ¬ rowClassicality (row .gpt) model ∧
    FrozenCarrier.directInput model.core model.point = QFT.initial QFT.actual ∧
    model.core.word = QFT.actual.word.map number ∧
    FrozenCarrier.nativeOutput model.core model.point = QFT.nativeOutput QFT.actual ∧
    (FrozenCarrier.nativeOutput model.core model.point).marginalRight.matrix =
      QFT.quantumOutput QFT.actual ∧ (1/8 : ℝ) ≤ entanglementSignal model := by
  obtain ⟨⟨hc,hm,he⟩,_⟩ := QFT.valid_dilation_counterinstance
  exact ⟨hc,hm,he,compatible _,opposite.1,compatible _,opposite.2,initial_return,rfl,
    native_return,physical_return,detector⟩

end SixBirdsQGGR.Verdict.Completion.D2
