import SixBirdsQGGR.Completion.CheckedFieldGenerators
import SixBirdsQGGR.Mediation.D2ActualAdapters
import SixBirdsQGGR.Verdict.RowWitnesses

/-! Relabel the D2 source without changing its local or global operations.
The stage-four model uses the original product input, with all preparations
available in its domain. Neither an order score nor a spectrum is observed. -/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Completion.CheckedField
open Verdict Verdict.ConcreteSemantics Mediation Mediation.FixedMediatorWords
open Mediation.NativeFullPreparationRecord Mediation.D2ActualAdapters

def code : Instruction ≃ Fin 7 where
  toFun
    | .am => 0
    | .bm => 1
    | .mb => 2
    | .av => 3
    | .bv => 4
    | .bvd => 5
    | .az => 6
  invFun := ![.am, .bm, .mb, .av, .bv, .bvd, .az]
  left_inv := by intro i; cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def renamed : ProcessEmbedding.NativeAlphabet (Fin 7) Qubit where
  lab c := lab (code.symm c)
  operation c := localOperation (code.symm c)
  unitary c := localOperation_valid (code.symm c)

theorem letter_return (i : Instruction) :
    renamed.lab (code i) = alphabet.lab i ∧
    ProcessEmbedding.globalOperation renamed (code i) =
      ProcessEmbedding.globalOperation alphabet i := by
  cases i <;> exact ⟨rfl,rfl⟩

theorem circuit_return (w : List Instruction) :
    ProcessEmbedding.circuit renamed (w.map code) = ProcessEmbedding.circuit alphabet w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.map_cons, ProcessEmbedding.circuit, ProcessEmbedding.circuit, ih,
      (letter_return c).2]

theorem state_return (w : List Instruction) (ρ : Density (Whole Qubit)) :
    ProcessEmbedding.nativeState renamed (w.map code) ρ =
      ProcessEmbedding.nativeState alphabet w ρ := by
  unfold ProcessEmbedding.nativeState
  congr 1
  exact circuit_return w

def core : FrozenCarrier.Theory where
  mediatorSize := 2
  mediator_positive := by decide
  primitiveCount := 7
  alphabet := renamed
  word := QFT.actual.word.map code
  direct := none
  order := .disjoint (Density.basis 0)
  background := .qft

def point : FrozenCarrier.Preparation core :=
  ⟨QFT.actual.matter, QFT.actual.field, Process.Parents.basisTarget 0,
    Process.Parents.basisTarget_normalized 0⟩

def model : Model where
  core := core
  point := point
  domain := ⟨none, none, none, false⟩
  referenceMediator := QFT.actual.field
  temporal := OriginalTOPlusCore.temporal
  temporalWord := []
  force := PositivePackage.Physics.force
  spectral := OriginalNullWitness.spectral
  access := ⊤
  pathSectorCount := 4
  pathSector := finProdFinEquiv
  generator c := hamiltonian (code.symm c)
  gravityCode _ := true
  duration _ := 1
  contextCount := 0
  contexts := Fin.elim0
  menu := []
  capacity := 0

def row : Row := ⟨.pos, .seqAGBG, .pos, .unknown, .unknown, .qft⟩

theorem full_output :
    FrozenCarrier.nativeOutput model.core model.point = QFT.nativeOutput QFT.actual :=
  state_return QFT.actual.word (QFT.initial QFT.actual)

theorem field_marginal :
    (FrozenCarrier.nativeOutput model.core model.point).marginalRight.matrix =
      QFT.quantumOutput QFT.actual := by
  rw [full_output, QFT.physical_quantum_return]

theorem generated : GeneratorLaw model := by
  intro c
  refine ⟨hamiltonian_adj (code.symm c), zero_le_one, ?_, ?_⟩
  · intro _
    change localOperation (code.symm c) =
      NormedSpace.exp ((-Complex.I * (((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ))) • hamiltonian (code.symm c))
    rw [Complex.ofReal_one, one_mul, mul_one, hamiltonian_exp]
  · intro h
    exact Bool.noConfusion (show true = false from h)

theorem model_admitted : admitted row model := by
  refine ⟨trivial, ⟨trivial, trivial, trivial, trivial, ?_⟩,
    fun _ _ _ _ _ => StarSubalgebra.mem_top, ?_⟩
  · intro h
    exact Bool.noConfusion (show false = true from h)
  · intro q h
    exact (List.not_mem_nil h).elim

theorem model_hypotheses : hypotheses row model := by
  refine ⟨⟨rfl, fun _ => QFT.actual_mediated.1⟩, PositivePackage.Physics.actual_newton,
    generated, ?_, ?_⟩
  · exact fun h => (h rfl).elim
  · exact fun h => (h rfl).elim

theorem force_one : forceSignal model = 1 :=
  PositivePackage.Physics.actual_force_signal

/-- This uses the span and orthogonality of an arbitrary frame. It makes no
assumption about the number or the ranks of the atoms. -/
theorem atomic_commutes (m : Model) {k : ℕ}
    (P : Fin k → CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))
    (h : AtomicFrame m k P)
    (X Y : CMatrix (Fin m.core.mediatorSize) (Fin m.core.mediatorSize))
    (hx : X ∈ m.access) (hy : Y ∈ m.access) : X * Y = Y * X := by
  obtain ⟨a, rfl⟩ := (h.2.2.2 X).mp hx
  obtain ⟨b, rfl⟩ := (h.2.2.2 Y).mp hy
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (a i)]
  by_cases hij : i = j
  · subst j
    rfl
  · rw [h.2.1 i j hij, h.2.1 j i (Ne.symm hij)]

theorem full_field_not_gpt : ¬ classicality .gpt model := by
  rintro ⟨⟨k,P,hP⟩,_⟩
  have he : Classification.pauliX * Classification.pauliZ =
      Classification.pauliZ * Classification.pauliX :=
    atomic_commutes model P hP Classification.pauliX Classification.pauliZ
      StarSubalgebra.mem_top StarSubalgebra.mem_top
  have bad := congrFun (congrFun he 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two, Classification.pauliX,
    Classification.pauliZ] at bad

end SixBirdsQGGR.Completion.CheckedField
