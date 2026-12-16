import SixBirdsQGGR.Process.OriginalClosedComb
import SixBirdsQGGR.Process.ControllerCoverage

/-! Standard comb presentations construct actual closed-port primitive worlds.
The return compares source/channel Grams, not spectral/Kraus label choices.
No native return, matrix identity, order, or cone conclusion is a data field. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.OriginalClosedComb
open LocalOperation

variable {R E D U V : Type} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]

def ofCircuit (C : Comb.Circuit R E D U V) :
    Data (Qubit×E) (Qubit×E) (Qubit×D) (Qubit×D) Final E D where
  initial := C.sourceDensity
  between := ofFamily C.link
  between_complete := by
    change (ofFamily C.link).effect=1
    rw [ofFamily_effect]
    exact C.link_complete
  closing := ofFamily C.last
  closing_complete := by
    change (ofFamily C.last).effect=1
    rw [ofFamily_effect]
    exact C.last_complete
  firstIn := UnitaryPorts.Frame.refl _
  firstOut := UnitaryPorts.Frame.refl _
  secondIn := UnitaryPorts.Frame.refl _
  secondOut := UnitaryPorts.Frame.refl _
  finalCoordinates := UnitaryPorts.Frame.refl _

private theorem identity_coordinates_signature
    {I O : Type} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (h : History I O) :
    (AssignedPorts.changeBasis
      (UnitaryPorts.transport h (UnitaryPorts.Frame.refl _) (UnitaryPorts.Frame.refl _))
      (Equiv.refl _) (Equiv.refl _)).signature=h.signature := by
  apply (signature_eq_iff_output _ _).mpr
  intro X
  rw [UnitaryPorts.reindex_refl_output,UnitaryPorts.transport_output]
  simp [UnitaryPorts.Frame.action,UnitaryPorts.Frame.refl,UnitaryPorts.Frame.symm]

theorem of_circuit_return (C : Comb.Circuit R E D U V) :
    matrix (ofCircuit C) false=Comb.process C := by
  change (ControllerNetwork.network
    (AssignedPorts.compiled (UnitaryPorts.canonical (context (ofCircuit C))))).process=Comb.process C
  symm
  apply Comb.circuit_network_return C
    (ControllerNetwork.network (AssignedPorts.compiled (UnitaryPorts.canonical (context (ofCircuit C)))))
  · intro i j
    change (∑ r, C.source r i*star (C.source r j))=
      (AssignedPorts.density (UnitaryPorts.density C.sourceDensity (UnitaryPorts.Frame.refl _))
        (Equiv.refl _)).matrix i j
    simpa [AssignedPorts.density,UnitaryPorts.density,UnitaryPorts.Frame.refl,
      Density.encode] using (C.source_density_return i j).symm
  · change sourceChoi C.link=(Operational.Controller.total (.halt
      (AssignedPorts.changeBasis
        (UnitaryPorts.transport (ofFamily C.link) (UnitaryPorts.Frame.refl _) (UnitaryPorts.Frame.refl _))
        (Equiv.refl _) (Equiv.refl _)) _)).signature.val
    rw [ControllerNetwork.halt_total_signature,identity_coordinates_signature,ofFamily_choi]
  · change sourceChoi C.last=(Operational.Controller.total (.halt
      (AssignedPorts.changeBasis
        (UnitaryPorts.transport (ofFamily C.last) (UnitaryPorts.Frame.refl _) (UnitaryPorts.Frame.refl _))
        (Equiv.refl _) (Equiv.refl _)) _)).signature.val
    rw [ControllerNetwork.halt_total_signature,identity_coordinates_signature,ofFamily_choi]

theorem of_circuit_ordered_return (C : Comb.Circuit R E D U V) (reverse : Bool) :
    matrix (ofCircuit C) reverse=(if reverse then Comb.processBA C else Comb.process C) := by
  cases reverse
  · exact of_circuit_return C
  · change Comb.exchange (matrix (ofCircuit C) false)=Comb.processBA C
    rw [of_circuit_return,Comb.processBA]

def ofChoiNetwork (N : Comb.ChoiNetwork E D) :
    Data (Qubit×E) (Qubit×E) (Qubit×D) (Qubit×D) Final E D := ofCircuit N.circuit

/-- The mixed source itself returns, independently of the chosen Gram labels. -/
theorem of_choi_network_source (N : Comb.ChoiNetwork E D) :
    (ofChoiNetwork N).initial.matrix=N.source.matrix := by
  change N.circuit.sourceDensity.matrix=N.source.matrix
  ext i j
  exact (N.circuit.source_density_return i j).trans (N.source_return i j)

theorem of_choi_network_between (N : Comb.ChoiNetwork E D) :
    (ofChoiNetwork N).between.signature.val=N.link.matrix := by
  change (ofFamily N.circuit.link).signature.val=N.link.matrix
  rw [ofFamily_choi]
  exact N.link_return

theorem of_choi_network_closing (N : Comb.ChoiNetwork E D) :
    (ofChoiNetwork N).closing.signature.val=N.last.matrix := by
  change (ofFamily N.circuit.last).signature.val=N.last.matrix
  rw [ofFamily_choi]
  exact N.last_return

theorem of_choi_network_return (N : Comb.ChoiNetwork E D) :
    matrix (ofChoiNetwork N) false=N.process :=
  (of_circuit_return N.circuit).trans N.process_return

theorem of_choi_network_ordered_return (N : Comb.ChoiNetwork E D) (reverse : Bool) :
    matrix (ofChoiNetwork N) reverse=(if reverse then Comb.exchange N.process else N.process) := by
  cases reverse
  · exact of_choi_network_return N
  · change Comb.exchange (matrix (ofChoiNetwork N) false)=Comb.exchange N.process
    rw [of_choi_network_return]

/-- Actual primitive native chronology, not only process positivity. -/
theorem of_circuit_native_output_return (C : Comb.Circuit R E D U V)
    (reverse : Bool) (a b : History Qubit Qubit) :
    output (ofCircuit C) reverse a b=Operational.History.Output.processOutput
      a.signature.val b.signature.val (if reverse then Comb.processBA C else Comb.process C) := by
  rw [full_output_return,of_circuit_ordered_return]

theorem of_choi_network_native_output_return (N : Comb.ChoiNetwork E D)
    (reverse : Bool) (a b : History Qubit Qubit) :
    output (ofChoiNetwork N) reverse a b=Operational.History.Output.processOutput
      a.signature.val b.signature.val (if reverse then Comb.exchange N.process else N.process) := by
  rw [full_output_return,of_choi_network_ordered_return]

/-- The process return preserves every complex shared-input tester matrix.
    This is contraction equality; the generic physical ancillary bridge may
    subsequently be applied to the constructed primitive world's context. -/
theorem of_choi_network_tester_return (N : Comb.ChoiNetwork E D)
    {α β γ A B : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype A] [Fintype B] [DecidableEq γ]
    (K : A → CMatrix Qubit (α×Qubit)) (L : B → CMatrix Qubit (β×Qubit))
    (σ : CMatrix ((α×β)×γ) ((α×β)×γ)) :
    Comb.testerOutput (matrix (ofChoiNetwork N) false) (sourceChoi K) (sourceChoi L) σ=
      Comb.nativeOutput N.circuit K L σ := by
  rw [of_choi_network_return]
  exact (N.native_output_return K L σ).symm

/-- Unbounded finite-memory coverage of the standard normalized ordered class. -/
theorem image_iff (W : CMatrix Wire Wire) :
    (∃ e d : ℕ, ∃ C : Data (Qubit×Fin e) (Qubit×Fin e)
      (Qubit×Fin d) (Qubit×Fin d) Final (Fin e) (Fin d),
      ∃ reverse : Bool, matrix C reverse=W) ↔
    W.PosSemidef ∧ (OrderedAB W ∨ OrderedBA W) ∧ Matrix.trace W=4 := by
  constructor
  · rintro ⟨e,d,C,reverse,rfl⟩
    exact ⟨matrix_positive C reverse,matrix_order C reverse,matrix_trace C reverse⟩
  · intro h
    obtain ⟨b,hb⟩ := (Comb.Abstract.branch_image_iff W).mpr h
    cases b with
    | ab r e d u v c =>
      refine ⟨e,d,ofCircuit c,false,?_⟩
      exact (of_circuit_ordered_return c false).trans hb
    | ba r e d u v c =>
      refine ⟨e,d,ofCircuit c,true,?_⟩
      exact (of_circuit_ordered_return c true).trans hb

end SixBirdsQGGR.Process.OriginalClosedComb
