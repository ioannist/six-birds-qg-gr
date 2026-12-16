import SixBirdsQGGR.Process.ControllerNetwork

/-! Exact coverage of finite ordered circuits by controller programs. This
does not equate an informal strategy universe with a program datatype: the
coverage and remaining subsystem/report-visibility adapter stay explicit. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.ControllerNetwork
open LocalOperation Comb
variable {R E D U V : Type} [Fintype R] [Fintype E] [Fintype D]
  [Fintype U] [Fintype V] [DecidableEq E] [DecidableEq D]

def ofCircuit (C : Circuit R E D U V) : Data E D where
  source := C.sourceDensity
  link := .halt (ofFamily C.link) (by
    change (ofFamily C.link).effect=1
    rw [ofFamily_effect]
    exact C.link_complete)
  last := .halt (ofFamily C.last) (by
    change (ofFamily C.last).effect=1
    rw [ofFamily_effect]
    exact C.last_complete)

theorem halt_total_signature {I O : Type} [Fintype I] [Fintype O]
    [DecidableEq I] [DecidableEq O] (h : History I O) (hc : h.complete) :
    (Operational.Controller.total (.halt h hc)).signature=h.signature := by
  apply (signature_eq_iff_output _ _).mpr
  intro X
  exact Operational.Controller.output_return (.halt h hc) X

theorem of_circuit_return (C : Circuit R E D U V) : matrix (ofCircuit C)=Comb.process C := by
  symm
  apply circuit_network_return C (network (ofCircuit C))
  · intro i j
    exact (C.source_density_return i j).symm
  · change sourceChoi C.link=(Operational.Controller.total _).signature.val
    simp only [ofCircuit,halt_total_signature,ofFamily_choi]
  · change sourceChoi C.last=(Operational.Controller.total _).signature.val
    simp only [ofCircuit,halt_total_signature,ofFamily_choi]

theorem of_circuit_ordered_return (C : Circuit R E D U V) (reverse : Bool) :
    orderedMatrix (ofCircuit C) reverse=(if reverse then processBA C else Comb.process C) := by
  cases reverse <;> simp only [orderedMatrix,Bool.false_eq_true,if_false,if_true,
    of_circuit_return,processBA]

theorem image_iff (W : CMatrix Wire Wire) :
    (∃ e d : ℕ, ∃ N : Data (Fin e) (Fin d), ∃ reverse : Bool, orderedMatrix N reverse=W) ↔
      W.PosSemidef ∧ (OrderedAB W ∨ OrderedBA W) ∧ Matrix.trace W=4 := by
  constructor
  · rintro ⟨e,d,N,r,he⟩
    have hb : ∃ b : Branch,b.matrix=W := ⟨branch N r,(branch_return N r).trans he⟩
    exact (Abstract.branch_image_iff W).mp hb
  · intro h
    obtain ⟨b,hb⟩ := (Abstract.branch_image_iff W).mpr h
    cases b with
    | ab r e d u v c =>
      refine ⟨e,d,ofCircuit c,false,?_⟩
      exact (of_circuit_ordered_return c false).trans hb
    | ba r e d u v c =>
      refine ⟨e,d,ofCircuit c,true,?_⟩
      exact (of_circuit_ordered_return c true).trans hb

theorem coherent_not_image : ¬∃ e d : ℕ, ∃ N : Data (Fin e) (Fin d), ∃ r : Bool,
    orderedMatrix N r=WitnessModel.coherent := by
  rintro ⟨e,d,N,r,h⟩
  have hc := Comb.coherent_not_cone
  have hp := branch_parts (branch N r)
  apply hc
  rw [← h,← branch_return]
  exact ⟨(branch N r).left,(branch N r).right,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,
    branch_split _⟩

end SixBirdsQGGR.Process.ControllerNetwork
