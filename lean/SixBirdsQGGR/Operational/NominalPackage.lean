import SixBirdsQGGR.Operational.NominalJoinReadouts

/-! A concrete package join on the full positive nominal operational carrier.
Routes are the actual complete computational-dephasing channel. Claims are
actual canonical conditional events and sector events, with response functions
as statuses. Claim roles and all dephasing residuals are explicit propositions.
No package law, source independence, or budget proof is stored as input data.
The wider continuation/settlement/physical-budget targets remain distinct. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join
open Process Packages

structure QuantumQuestion where
  sector : Qubit
  leftWord : List TrustedLab.Symbol
  rightWord : List TrustedLab.Symbol
  leftReport : TrustedLab.Outcomes leftWord
  rightReport : TrustedLab.Outcomes rightWord
  finalSetting : LocalFrame.Setting
  finalReport : Qubit

def answer (t : QuantumTable) (q : QuantumQuestion) : ℝ :=
  t q.sector q.leftWord q.rightWord q.leftReport q.rightReport q.finalSetting q.finalReport

abbrev JointClaim := Sum QuantumQuestion Qubit
def role : JointClaim → Bool | .inl _ => false | .inr _ => true

def jointStatus (k : JointClaim) : PositiveCarrier → ℝ := match k with
  | .inl q => fun n => answer (quantumParent n) q
  | .inr c => fun n => geometryParent n c

def route (W : Parents.Nominal) : Parents.Nominal := positiveRepresent (dephased (fromProcess W))

theorem route_square (n : PositiveCarrier) : route (positiveRepresent n)=positiveRepresent (dephased n) := by
  have he : fromProcess (positiveRepresent n)=n := by
    apply positive_represent_injective
    exact from_process_return _
  rw [route,he]

theorem route_matrix (n : PositiveCarrier) :
    (route (positiveRepresent n)).val=dephase (positiveRepresent n).val := by
  rw [route_square]
  exact dephased_matrix n

theorem dephased_native (n : PositiveCarrier) :
    (dephased n).val.val=dephasePhysical n.val.val := dephase_native_square n.val

def laws : F51Data PositiveCarrier Parents.Nominal PositiveCarrier QuantumTable
    PositiveCarrier (Qubit → ℝ) QuantumQuestion Qubit JointClaim
    (QuantumTable → ℝ) ((Qubit → ℝ) → ℝ) (PositiveCarrier → ℝ) PositiveCarrier where
  qU := positiveRepresent
  interpretA := id
  observeA := quantumParent
  interpretB := id
  observeB := geometryParent
  πA W := quantumProjection W.val
  πB W := geometryProjection W.val
  routeUA := route
  routeUB := route
  routeA := id
  routeB := id
  claimA := Sum.inl
  claimB := Sum.inr
  statusA q := fun t => answer t q
  statusB c := fun t => t c
  statusU := jointStatus
  translateA f := fun n => f (quantumParent n)
  translateB f := fun n => f (geometryParent n)
  parentFormed := ∀ n ∈ Sources.formed, Sources.joinSection.reconstruct n=n
  rolePreserved := (∀ q : QuantumQuestion, role (.inl q)=false) ∧
    (∀ c : Qubit, role (.inr c)=true)
  residualPasses n := quantumParent (dephased n)=quantumParent n ∧
    geometryParent (dephased n)=geometryParent n

theorem laws_exact : laws.Exact := by
  refine ⟨⟨quantum_projection,geometry_projection⟩,Sources.formed_fixed,?_,?_,?_,?_⟩
  · constructor
    · intro W
      change quantumProjection (positiveRepresent (dephased (fromProcess W))).val=quantumProjection W.val
      rw [quantum_projection,show quantumParent (dephased (fromProcess W))=quantumParent (fromProcess W) from quantum_dephase _,
        ← quantum_projection,from_process_return]
    · intro W
      change geometryProjection (positiveRepresent (dephased (fromProcess W))).val=geometryProjection W.val
      rw [geometry_projection,show geometryParent (dephased (fromProcess W))=geometryParent (fromProcess W) from geometry_dephase _,
        ← geometry_projection,from_process_return]
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · intro n
    exact ⟨quantum_dephase n.val,geometry_dephase n.val⟩

def package : PackageData PositiveCarrier Parents.Nominal QuantumTable (Qubit → ℝ) Unit
    QuantumQuestion Qubit JointClaim (QuantumTable → ℝ) ((Qubit → ℝ) → ℝ)
    (PositiveCarrier → ℝ) PositiveCarrier where
  laws := laws
  liftA := quantumSection.lift
  liftB := geometrySection.lift
  liftR := Sources.joinSection.lift
  formedA := quantumFormed
  formedB := geometryFormed
  formedR := Sources.formed
  action _ := dephased
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Positive nominal; trusted words; dephasing routes."
  auditEntries := [64]

theorem package_join : package.PackageJoin := by
  refine ⟨?_,?_,laws_exact,?_,?_⟩
  · exact ⟨quantumSection.section_law,geometrySection.section_law,Sources.joinSection.section_law⟩
  · exact ⟨quantum_formed_fixed,geometry_formed_fixed,Sources.formed_fixed⟩
  · exact ⟨route_square,route_square⟩
  · exact ⟨native_parent_siblings,⟨quantumSection.section_law,geometrySection.section_law⟩,
      ⟨quantum_formed_fixed,geometry_formed_fixed⟩,⟨by decide,by decide⟩,join_common⟩

theorem package_source_independent : Sources.plan.Independent package.qA package.qB := Sources.independent

theorem package_retention (n : PositiveCarrier) :
    quantumParent (package.ER n)=quantumParent n ∧ geometryParent (package.ER n)=geometryParent n :=
  package.parent_retention package_join n

theorem package_reconstruction_retention (n : PositiveCarrier) :
    package.EA (package.ER n)=package.EA n ∧ package.EB (package.ER n)=package.EB n :=
  package.parent_reconstruction_retention package_join n

theorem package_reconstruction (n : PositiveCarrier) : package.ER n=n := Sources.join_reconstruct n

theorem package_strict_observable : StrictObservable package.qA package.qB witness := witness_strict

theorem package_antiProduct : CommonRefinement package.qA package.qB refinement ∧
    StrictObservable package.qA package.qB witness ∧ ¬ FactorsOnImage refinement witness ∧
    ¬ FactorsOnImage schedule witness :=
  ⟨refinement_common,witness_strict,witness_not_refinement,witness_not_schedule⟩

end SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Join
