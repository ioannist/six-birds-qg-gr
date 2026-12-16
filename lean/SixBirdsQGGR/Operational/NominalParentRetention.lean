import SixBirdsQGGR.Operational.NominalParentReadouts

/-! Actual parent identification and recovery on the strictly positive-weight
nominal regime. Both native readouts are probability tables. Their reached
codomains are identified bijectively with the existing represented parents;
sections, sibling splits and designated canonical formedness are transported
through the proved preparation/representation square. Boundary nominal states
remain in the larger Carrier, outside this sibling-test regime. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.Nominal
open Process Packages

def PositiveCarrier := {n : Carrier // ∀ c : Qubit, geometry n c ≠ 0}

def positiveRepresent (n : PositiveCarrier) : Parents.Nominal := by
  let p := source n.val
  let d : Parents.Data := ⟨p.target,p.normalized,p.control,by
    intro c
    rw [← geometry_source n.val c]
    exact_mod_cast n.property c⟩
  exact ⟨matrix n.val.val,d,(source_matrix n.val).symm⟩

theorem positive_represent_matrix (n : PositiveCarrier) : (positiveRepresent n).val = matrix n.val.val := rfl

theorem positive_represent_injective : Function.Injective positiveRepresent := by
  intro n m h
  apply Subtype.ext
  apply Subtype.ext
  apply matrix_injective
  exact congrArg Subtype.val h

def positiveRealize (d : Parents.Data) : PositiveCarrier :=
  ⟨realize d.target d.normalized d.control,fun c h => by
    have he := geometry_realize d.target d.normalized d.control c
    rw [h] at he
    exact d.nonzero c he.symm⟩

theorem positive_realize_return (d : Parents.Data) : positiveRepresent (positiveRealize d) = d.point :=
  Subtype.ext (realize_matrix d.target d.normalized d.control)

theorem positive_represent_surjective : Function.Surjective positiveRepresent := by
  intro W
  refine ⟨positiveRealize (Parents.sourceData W),?_⟩
  rw [positive_realize_return]
  exact Subtype.ext (Parents.sourceData_matrix W).symm

def positiveEquiv : PositiveCarrier ≃ Parents.Nominal :=
  Equiv.ofBijective positiveRepresent ⟨positive_represent_injective,positive_represent_surjective⟩

def fromProcess (W : Parents.Nominal) : PositiveCarrier := positiveEquiv.symm W

theorem from_process_return (W : Parents.Nominal) : positiveRepresent (fromProcess W) = W :=
  positiveEquiv.apply_symm_apply W

def geometryParent (n : PositiveCarrier) : Qubit → ℝ := geometry n.val
def quantumParent (n : PositiveCarrier) : QuantumTable := quantum n.val

theorem geometry_parent_square (n : PositiveCarrier) (c : Qubit) :
    (geometryParent n c : ℂ) = Parents.qG (positiveRepresent n) c := geometry_return n.val c

theorem quantum_parent_square (n : PositiveCarrier) :
    quantumMatrix n.val = Parents.qQ (positiveRepresent n) := rfl

theorem geometry_parent_eq_iff (n m : PositiveCarrier) :
    geometryParent n = geometryParent m ↔ Parents.qG (positiveRepresent n) = Parents.qG (positiveRepresent m) := by
  constructor
  · intro h
    funext c
    rw [← geometry_parent_square,← geometry_parent_square,congrFun h c]
  · intro h
    funext c
    apply Complex.ofReal_injective
    rw [geometry_parent_square,geometry_parent_square,congrFun h c]

theorem quantum_parent_eq_iff (n m : PositiveCarrier) :
    quantumParent n = quantumParent m ↔ Parents.qQ (positiveRepresent n) = Parents.qQ (positiveRepresent m) :=
  quantum_eq_iff n.val m.val

def geometryAlpha (a : Set.range geometryParent) : Set.range Parents.qG :=
  ⟨Parents.qG (positiveRepresent (Classical.choose a.property)),_,rfl⟩

def quantumAlpha (a : Set.range quantumParent) : Set.range Parents.qQ :=
  ⟨Parents.qQ (positiveRepresent (Classical.choose a.property)),_,rfl⟩

theorem geometry_alpha_square (n : PositiveCarrier) :
    (geometryAlpha ⟨geometryParent n,n,rfl⟩).val = Parents.qG (positiveRepresent n) :=
  (geometry_parent_eq_iff _ n).mp (Classical.choose_spec (show geometryParent n ∈ Set.range geometryParent from ⟨n,rfl⟩))

theorem quantum_alpha_square (n : PositiveCarrier) :
    (quantumAlpha ⟨quantumParent n,n,rfl⟩).val = Parents.qQ (positiveRepresent n) :=
  (quantum_parent_eq_iff _ n).mp (Classical.choose_spec (show quantumParent n ∈ Set.range quantumParent from ⟨n,rfl⟩))

theorem geometry_alpha_injective : Function.Injective geometryAlpha := by
  intro a b h
  apply Subtype.ext
  have he := (geometry_parent_eq_iff (Classical.choose a.property) (Classical.choose b.property)).mpr
    (congrArg Subtype.val h)
  exact (Classical.choose_spec a.property).symm.trans (he.trans (Classical.choose_spec b.property))

theorem quantum_alpha_injective : Function.Injective quantumAlpha := by
  intro a b h
  apply Subtype.ext
  have he := (quantum_parent_eq_iff (Classical.choose a.property) (Classical.choose b.property)).mpr
    (congrArg Subtype.val h)
  exact (Classical.choose_spec a.property).symm.trans (he.trans (Classical.choose_spec b.property))

theorem geometry_alpha_surjective : Function.Surjective geometryAlpha := by
  rintro ⟨a,W,rfl⟩
  refine ⟨⟨geometryParent (fromProcess W),fromProcess W,rfl⟩,Subtype.ext ?_⟩
  rw [geometry_alpha_square,from_process_return]

theorem quantum_alpha_surjective : Function.Surjective quantumAlpha := by
  rintro ⟨a,W,rfl⟩
  refine ⟨⟨quantumParent (fromProcess W),fromProcess W,rfl⟩,Subtype.ext ?_⟩
  rw [quantum_alpha_square,from_process_return]

def geometryIdentification : Set.range geometryParent ≃ Set.range Parents.qG :=
  Equiv.ofBijective geometryAlpha ⟨geometry_alpha_injective,geometry_alpha_surjective⟩

def quantumIdentification : Set.range quantumParent ≃ Set.range Parents.qQ :=
  Equiv.ofBijective quantumAlpha ⟨quantum_alpha_injective,quantum_alpha_surjective⟩

def geometrySection : ReachedSection geometryParent where
  lift a := fromProcess (Parents.geometrySection.lift (geometryAlpha a))
  section_law a := by
    have he : Parents.qG (positiveRepresent (fromProcess (Parents.geometrySection.lift (geometryAlpha a)))) =
        Parents.qG (positiveRepresent (Classical.choose a.property)) := by
      rw [from_process_return]
      exact Parents.geometry_section_law (geometryAlpha a)
    exact ((geometry_parent_eq_iff _ _).mpr he).trans (Classical.choose_spec a.property)

def quantumSection : ReachedSection quantumParent where
  lift a := fromProcess (Parents.quantumSection.lift (quantumAlpha a))
  section_law a := by
    have he : Parents.qQ (positiveRepresent (fromProcess (Parents.quantumSection.lift (quantumAlpha a)))) =
        Parents.qQ (positiveRepresent (Classical.choose a.property)) := by
      rw [from_process_return]
      exact Parents.quantum_section_law (quantumAlpha a)
    exact ((quantum_parent_eq_iff _ _).mpr he).trans (Classical.choose_spec a.property)

theorem geometry_reconstruct_return (n : PositiveCarrier) :
    positiveRepresent (geometrySection.reconstruct n) = Parents.geometrySection.reconstruct (positiveRepresent n) := by
  change positiveRepresent (fromProcess (Parents.geometrySection.lift (geometryAlpha _))) = _
  rw [from_process_return]
  apply congrArg Parents.geometrySection.lift
  exact Subtype.ext (geometry_alpha_square n)

theorem quantum_reconstruct_return (n : PositiveCarrier) :
    positiveRepresent (quantumSection.reconstruct n) = Parents.quantumSection.reconstruct (positiveRepresent n) := by
  change positiveRepresent (fromProcess (Parents.quantumSection.lift (quantumAlpha _))) = _
  rw [from_process_return]
  apply congrArg Parents.quantumSection.lift
  exact Subtype.ext (quantum_alpha_square n)

def geometryFormed : Set PositiveCarrier := {n | positiveRepresent n ∈ Parents.geometryFormed}
def quantumFormed : Set PositiveCarrier := {n | positiveRepresent n ∈ Parents.quantumFormed}

theorem geometry_formed_exact (n : PositiveCarrier) : n ∈ geometryFormed ↔
    ∃ d : Parents.Data, n = positiveRealize (Parents.geometryReset d) := by
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d,positive_represent_injective ?_⟩
    rw [positive_realize_return]
    exact hd.symm
  · rintro ⟨d,rfl⟩
    change positiveRepresent (positiveRealize (Parents.geometryReset d)) ∈ Parents.geometryFormed
    rw [positive_realize_return]
    exact ⟨d,rfl⟩

theorem quantum_formed_exact (n : PositiveCarrier) : n ∈ quantumFormed ↔
    ∃ (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ), n = positiveRealize (Parents.halfData ψ hψ) := by
  constructor
  · rintro ⟨ψ,hψ⟩
    refine ⟨ψ.val,ψ.property,positive_represent_injective ?_⟩
    rw [positive_realize_return]
    exact hψ.symm
  · rintro ⟨ψ,hψ,rfl⟩
    change positiveRepresent (positiveRealize (Parents.halfData ψ hψ)) ∈ Parents.quantumFormed
    rw [positive_realize_return]
    exact ⟨⟨ψ,hψ⟩,rfl⟩

theorem geometry_formed_fixed (n : PositiveCarrier) (h : n ∈ geometryFormed) :
    geometrySection.reconstruct n = n := by
  apply positive_represent_injective
  rw [geometry_reconstruct_return]
  exact Parents.geometry_formed_fixed _ h

theorem quantum_formed_fixed (n : PositiveCarrier) (h : n ∈ quantumFormed) :
    quantumSection.reconstruct n = n := by
  apply positive_represent_injective
  rw [quantum_reconstruct_return]
  exact Parents.quantum_formed_fixed _ h

theorem geometry_reconstruct_formed (n : PositiveCarrier) : geometrySection.reconstruct n ∈ geometryFormed := by
  change positiveRepresent (geometrySection.reconstruct n) ∈ Parents.geometryFormed
  rw [geometry_reconstruct_return]
  exact Parents.geometry_reconstruct_formed _

theorem quantum_reconstruct_formed (n : PositiveCarrier) : quantumSection.reconstruct n ∈ quantumFormed := by
  change positiveRepresent (quantumSection.reconstruct n) ∈ Parents.quantumFormed
  rw [quantum_reconstruct_return]
  exact Parents.quantum_reconstruct_formed _

theorem native_weight_split : SplitPair quantumParent geometryParent := by
  refine ⟨fromProcess Parents.weightThird,fromProcess Parents.weightTwoThirds,?_,?_⟩
  · apply (quantum_parent_eq_iff _ _).mpr
    rw [from_process_return,from_process_return]
    exact Parents.weight_split_equal_quantum
  · intro h
    have he := (geometry_parent_eq_iff _ _).mp h
    rw [from_process_return,from_process_return] at he
    exact Parents.weight_split_different_geometry he

theorem native_target_split : SplitPair geometryParent quantumParent := by
  refine ⟨fromProcess Parents.targetZero,fromProcess Parents.targetOne,?_,?_⟩
  · apply (geometry_parent_eq_iff _ _).mpr
    rw [from_process_return,from_process_return]
    exact Parents.target_split_equal_geometry
  · intro h
    have he := (quantum_parent_eq_iff _ _).mp h
    rw [from_process_return,from_process_return] at he
    exact Parents.target_split_different_quantum he

theorem native_parent_siblings : SiblingReadouts quantumParent geometryParent :=
  (siblings_iff_opposite_splits _ _).mpr ⟨native_weight_split,native_target_split⟩

theorem native_parent_closures :
    SiblingReadouts quantumParent geometryParent ∧
    (∀ a : Set.range quantumParent, quantumParent (quantumSection.lift a) = a.val) ∧
    (∀ a : Set.range geometryParent, geometryParent (geometrySection.lift a) = a.val) ∧
    (∀ n ∈ quantumFormed, quantumSection.reconstruct n = n) ∧
    (∀ n ∈ geometryFormed, geometrySection.reconstruct n = n) :=
  ⟨native_parent_siblings,quantumSection.section_law,geometrySection.section_law,
    quantum_formed_fixed,geometry_formed_fixed⟩

end SixBirdsQGGR.Operational.Experiments.Physical.Nominal
