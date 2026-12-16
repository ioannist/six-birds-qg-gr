import SixBirdsQGGR.Process.CombAbstractData

/-! A constructed finite-memory circuit for every abstract three-step comb.
The source, both channels and the full entrywise process return are actual
constructions, not witness fields of the abstract data. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Comb.Abstract.Data
variable (C : Data)

theorem source_normalized : (∑ a, ∑ e, C.sourceAmplitude a e*star (C.sourceAmplitude a e))=1 := by
  simp_rw [source_gram]
  exact C.source.trace_one

def circuit : Circuit Unit C.InitialMemory C.MiddleMemory Unit C.LastLabels where
  source _ p := C.sourceAmplitude p.1 p.2
  source_normalized := by simpa using C.source_normalized
  link _ := C.link
  link_complete := by simpa using C.link_complete
  last := C.last
  last_complete := C.last_complete

theorem circuit_prefix_return (r u : Unit) (z : Prefix) (d : C.MiddleMemory) :
    Comb.prefixAmplitude C.circuit r u z d=C.prefixAmplitude z d :=
  C.prefix_return z.1 z.2.1 z.2.2 d

theorem circuit_amplitude_return (r u : Unit) (k : C.LastLabels) (i : Wire) :
    Comb.amplitude C.circuit r u k i=C.finalAmplitude i k := by
  simp only [Comb.amplitude,circuit_prefix_return]
  exact C.final_return (i.1,i.2.1,i.2.2.1) i.2.2.2.1 (finalIndex i) k

theorem circuit_return : Comb.process C.circuit=C.matrix := by
  ext i j
  simp only [Comb.process_entry,circuit_amplitude_return]
  simpa using C.final_gram i j

theorem ordered : OrderedAB C.matrix := by
  rw [← C.circuit_return]
  exact Comb.process_ordered C.circuit

theorem trace_four : Matrix.trace C.matrix=4 := by
  rw [← C.circuit_return]
  exact Comb.process_trace C.circuit

theorem probability_valid : ProbabilityValid C.matrix := by
  rw [← C.circuit_return]
  exact Comb.circuit_probability_valid C.circuit

def branch : Branch := Comb.branchAB C.circuit

theorem branch_return : C.branch.matrix=C.matrix :=
  (Comb.branchAB_return C.circuit).trans C.circuit_return

theorem cone : CausalCone C.matrix := by
  refine ⟨C.matrix,0,C.positive,C.ordered,Matrix.PosSemidef.zero,Comb.ordered_zero.2,?_⟩
  simp

theorem measured_bound : 0≤MeasurementReturn.measured WitnessModel.witness C.matrix :=
  MeasurementReturn.measured_cone_bound _ C.cone

theorem initial_memory_rank : Fintype.card C.InitialMemory=C.source.matrix.rank :=
  PositiveGramFactor.support_card_eq_rank _ _

theorem middle_memory_rank : Fintype.card C.MiddleMemory=C.prefixMatrix.rank :=
  PositiveGramFactor.support_card_eq_rank _ _

variable {α β γ A B : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq γ] [Fintype A] [Fintype B]
  (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
  (σ : CMatrix ((α×β)×γ) ((α×β)×γ))

theorem native_output_return : nativeOutput C.circuit K L σ=
    testerOutput C.matrix (sourceChoi K) (sourceChoi L) σ := by
  rw [Comb.native_output_return,C.circuit_return]

theorem native_born_return (F : CMatrix (γ×Final) (γ×Final)) :
    Matrix.trace (F*nativeOutput C.circuit K L σ)=
      outcomeProbability (sourceChoi K) (sourceChoi L) F σ C.matrix := by
  rw [C.native_output_return,tester_output_pairing]

theorem realized_output_return [DecidableEq α] [DecidableEq β]
    (M : AncChoi α) (hM : M.PosSemidef) (N : AncChoi β) (hN : N.PosSemidef) :
    realizedOutput C.circuit M hM N hN σ=testerOutput C.matrix M N σ := by
  rw [Comb.realized_output_return,C.circuit_return]

end SixBirdsQGGR.Process.Comb.Abstract.Data
