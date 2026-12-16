import SixBirdsQGGR.Operational.L0.PhysicalReturns
import SixBirdsQGGR.Process.OriginalStrictWitness.FullStrictLanding

/-! Same-domain parent identifications include zero-weight nominal sources.
The complete existing strict package is retained on its explicit positive
regime. Continuation outputs and schedule metadata keep their separate types. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.ExportedLanding
open Process Experiments Experiments.Physical Experiments.Physical.Nominal
open ExportedFuture ExportedMemory InstrumentTrees

def processGeometry (W : ProcessPoint) : Qubit → ℝ := fun c => (sectorWeight W.val c).re

def processQuantum (W : ProcessPoint) : Qubit → CMatrix Wire Wire := fun c => conditionalComb W.val c

theorem full_geometry_square (n : Carrier) : geometry n = processGeometry (represent n) := by
  funext c
  have h := congrArg Complex.re (geometry_return n c)
  simpa only [Complex.ofReal_re,processGeometry,represent_matrix] using h

theorem full_quantum_square (n : Carrier) : quantumMatrix n = processQuantum (represent n) := rfl

theorem geometry_reached_iff (g : Qubit → ℝ) :
    g ∈ Set.range geometry ↔ g ∈ Set.range processGeometry := by
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨represent n,(full_geometry_square n).symm⟩
  · rintro ⟨W,rfl⟩
    obtain ⟨n,rfl⟩ := represent_surjective W
    exact ⟨n,full_geometry_square n⟩

def geometryIdentification : Set.range geometry ≃ Set.range processGeometry where
  toFun a := ⟨a.val,(geometry_reached_iff a.val).mp a.property⟩
  invFun a := ⟨a.val,(geometry_reached_iff a.val).mpr a.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem geometry_identification_square (n : Carrier) :
    (geometryIdentification ⟨geometry n,n,rfl⟩).val = processGeometry (represent n) :=
  full_geometry_square n

def quantumAlpha (a : Set.range quantum) : Set.range processQuantum :=
  ⟨quantumMatrix (Classical.choose a.property),represent (Classical.choose a.property),rfl⟩

theorem quantum_alpha_square (n : Carrier) :
    (quantumAlpha ⟨quantum n,n,rfl⟩).val = processQuantum (represent n) :=
  (quantum_eq_iff _ n).mp (Classical.choose_spec
    (show quantum n ∈ Set.range quantum from ⟨n,rfl⟩))

theorem quantum_alpha_injective : Function.Injective quantumAlpha := by
  intro a b h
  apply Subtype.ext
  have he := (quantum_eq_iff (Classical.choose a.property) (Classical.choose b.property)).mpr
    (congrArg Subtype.val h)
  exact (Classical.choose_spec a.property).symm.trans (he.trans (Classical.choose_spec b.property))

theorem quantum_alpha_surjective : Function.Surjective quantumAlpha := by
  rintro ⟨g,W,rfl⟩
  obtain ⟨n,rfl⟩ := represent_surjective W
  exact ⟨⟨quantum n,n,rfl⟩,Subtype.ext (quantum_alpha_square n)⟩

def quantumIdentification : Set.range quantum ≃ Set.range processQuantum :=
  Equiv.ofBijective quantumAlpha ⟨quantum_alpha_injective,quantum_alpha_surjective⟩

theorem quantum_identification_square (n : Carrier) :
    (quantumIdentification ⟨quantum n,n,rfl⟩).val = processQuantum (represent n) :=
  quantum_alpha_square n

theorem absent_branch_readout (n : Carrier) (c : Qubit) (hz : geometry n c = 0) :
    quantumMatrix n c = 0 ∧
    ∀ P Q w v r o, quantum n c P Q w v r o = 0 :=
  ⟨by exact conditionalComb_zero_weight _ _ (by rw [← geometry_return n c,hz];rfl),quantum_zero n c hz⟩

def nominalWitness (n : Carrier) : ℝ := CalibratedWitness.statistic n.val

def nominalSchedule (n : Carrier) : Schedule := (initial (source n)).schedule

theorem full_nominal_witness_return (n : Carrier) :
    nominalWitness n = (WitnessModel.readout (represent n).val).re :=
  CalibratedWitness.statistic_return n.val

theorem full_nominal_schedule_return (n : Carrier) : nominalSchedule n = ⟨[],[],.stop⟩ := rfl

theorem strict_witness_is_full_nominal (n : PositiveCarrier) :
    Join.witness n = nominalWitness n.val ∧ Join.schedule n = nominalSchedule n.val := ⟨rfl,rfl⟩

variable {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}
  {γ : Type*} [Fintype γ]

theorem full_nominal_output (n : Carrier) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    physicalOutput n.val T U l m σ = processOutput (represent n).val
      (LocalMemory.Exported.choi T l) (LocalMemory.Exported.choi U m) σ := physical_output_return _ _ _ _ _ _

theorem full_nominal_dephase_output (n : Carrier) (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    physicalOutput (dephaseNominal n).val T U l m σ =
      ExportedFuture.treeLeaf (channelProtocol FinalOperations.computationalInstrument.channel)
        ⟨(0 : Fin 1),()⟩ (physicalOutput n.val T U l m σ) := by
  rw [dephase_native_square]
  exact physical_advance_return _ _ _ _ _ _ _ _

theorem full_nominal_refinement_parents (n : Carrier) :
    geometry (dephaseNominal n) = geometry n ∧ quantum (dephaseNominal n) = quantum n :=
  ⟨geometry_dephase n,quantum_dephase n⟩

/-- Positive nominal package routes now return on every actual exported-memory
test; the route word, complete dephasing instrument and report are explicit. -/
theorem positive_route_output (n : PositiveCarrier)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    physicalOutput ((Packages.runWord Join.package.action Join.package.routeWordA n).val.val) T U l m σ =
      ExportedFuture.treeLeaf (channelProtocol FinalOperations.computationalInstrument.channel)
        ⟨(0 : Fin 1),()⟩ (physicalOutput n.val.val T U l m σ) ∧
    physicalOutput ((Packages.runWord Join.package.action Join.package.routeWordB n).val.val) T U l m σ =
      ExportedFuture.treeLeaf (channelProtocol FinalOperations.computationalInstrument.channel)
        ⟨(0 : Fin 1),()⟩ (physicalOutput n.val.val T U l m σ) := by
  obtain ⟨hA,hB⟩ := OriginalStrictWitness.actual_route_native n
  rw [hA,hB]
  exact ⟨physical_advance_return _ _ _ _ _ _ _ _,physical_advance_return _ _ _ _ _ _ _ _⟩

theorem positive_formed_output (n : PositiveCarrier)
    (T : LocalMemory.Program A i) (U : LocalMemory.Program B j)
    (l : LocalMemory.Leaves T) (m : LocalMemory.Leaves U)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    physicalOutput (Join.package.ER n).val.val T U l m σ = physicalOutput n.val.val T U l m σ := by
  rw [OriginalStrictWitness.all_composites_fixed]

/-- Concrete package, source, q/s, witness and formedness results remain on
the same positively weighted carrier whose equality is unchanged by new tests. -/
theorem positive_named_package_landing (n : PositiveCarrier) :
    Join.Funded.candidate.Certificate ∧ Join.laws.Exact ∧ Join.package.PackageJoin ∧
    Physical.matrix (dephasePhysical n.val.val) = Join.Funded.candidate.namedRefinement n ∧
    Join.Funded.candidate.schedule n = (initial (source n.val)).schedule ∧
    OriginalStrictWitness.terminalProbe n = (WitnessModel.readout (positiveRepresent n).val).re ∧
    Join.package.ER n = n ∧ Join.package.Formed :=
  ⟨OriginalStrictWitness.original_strict_certificate,OriginalStrictWitness.full_f51_return,
    OriginalStrictWitness.full_package_return,OriginalStrictWitness.named_q_native n,
    OriginalStrictWitness.named_schedule_native n,OriginalStrictWitness.terminal_probe_trace n,
    OriginalStrictWitness.all_composites_fixed n,OriginalStrictWitness.all_parent_formed_fixed⟩

end SixBirdsQGGR.Operational.History.ExportedLanding
