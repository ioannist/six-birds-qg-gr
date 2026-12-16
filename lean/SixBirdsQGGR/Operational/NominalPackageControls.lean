import SixBirdsQGGR.Operational.WitnessAssay

/-! Controls distinguish independent source coverage, rich formedness and
actual physical dephasing from coarse pairing or an unchanged fine state. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.Controls
open Process Packages

theorem fixed_target_not_surjective (ψ : Sources.Target) :
    ¬ Function.Surjective (fun p : Sources.Control×Unit => Sources.prepare ψ p.1 p.2) := by
  intro h
  obtain ⟨n,m,_,hne⟩ := native_target_split
  obtain ⟨p,hp⟩ := h n
  obtain ⟨q,hq⟩ := h m
  apply hne
  rw [← hp,← hq]
  exact Sources.quantum_noninterference _ _ _ _ _

theorem fixed_control_not_surjective (ρ : Sources.Control) :
    ¬ Function.Surjective (fun p : Sources.Target×Unit => Sources.prepare p.1 ρ p.2) := by
  intro h
  obtain ⟨n,m,_,hne⟩ := native_weight_split
  obtain ⟨p,hp⟩ := h n
  obtain ⟨q,hq⟩ := h m
  apply hne
  rw [← hp,← hq]
  exact Sources.geometry_noninterference _ _ _ _ _

theorem coherent_formed : coherent ∈ Sources.formed := by rw [Sources.formed_exact]; trivial
theorem classical_formed : classical ∈ Sources.formed := by rw [Sources.formed_exact]; trivial

theorem coarse_section_not_all_formed
    (s : ReachedSection (pair quantumParent geometryParent)) :
    ¬ ∀ n ∈ Sources.formed, s.reconstruct n=n := by
  intro h
  have he : s.reconstruct coherent=s.reconstruct classical := by
    apply congrArg s.lift
    exact Subtype.ext (Prod.ext same_quantum same_geometry)
  rw [h coherent coherent_formed,h classical classical_formed] at he
  have hw := congrArg witness he
  rw [coherent_witness,classical_witness] at hw
  norm_num at hw

theorem dephased_coherent : dephased coherent=classical := by
  apply positive_represent_injective
  apply Subtype.ext
  rw [dephased_matrix,refinement,coherent_matrix,classical_matrix]
  rfl

theorem dephased_idempotent (n : PositiveCarrier) : dephased (dephased n)=dephased n :=
  Subtype.ext (dephase_nominal_idempotent n.val)

theorem dephased_coherent_distinct : dephased coherent ≠ coherent := by
  rw [dephased_coherent]
  intro he
  have h := congrArg witness he
  rw [classical_witness,coherent_witness] at h
  norm_num at h

theorem dephased_not_surjective : ¬ Function.Surjective dephased := by
  intro h
  obtain ⟨n,hn⟩ := h coherent
  apply dephased_coherent_distinct
  rw [← hn,dephased_idempotent]

theorem actual_route_changes_join : route (positiveRepresent coherent) ≠ positiveRepresent coherent := by
  rw [route_square]
  intro h
  exact dephased_coherent_distinct (positive_represent_injective h)

theorem actual_route_retains_parents :
    quantumParent (dephased coherent)=quantumParent coherent ∧
    geometryParent (dephased coherent)=geometryParent coherent :=
  ⟨quantum_dephase coherent.val,geometry_dephase coherent.val⟩

theorem witness_not_a_probability : ¬ 0 ≤ witness coherent := by rw [coherent_witness]; norm_num

end SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join.Controls
