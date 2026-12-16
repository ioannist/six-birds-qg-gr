import SixBirdsQGGR.Operational.L0.FullSections

/-! A concrete package join on the full nominal native carrier, including
boundaries. Canonical lifts preserve active support. No global Cartesian source
independence or full-boundary strict certificate is asserted. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.FullNominalPackage
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Process Packages Experiments Experiments.Physical Experiments.Physical.Nominal
open FullParentSections
abbrev QuantumQuestion := Nominal.Join.QuantumQuestion
abbrev JointClaim := Sum QuantumQuestion Qubit

def quantumProjection (W : ProcessPoint) : QuantumTable := fun c P Q w v r o =>
  (bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
    (LocalFrame.finalEffect r o) (conditionalComb W.val c)).re

def geometryProjection (W : ProcessPoint) : Qubit → ℝ := fun c => (sectorWeight W.val c).re

theorem quantum_projection (n : Carrier) : quantumProjection (represent n) = quantum n := by
  funext c P Q w v r o
  exact (quantum_return n c P Q w v r o).symm

theorem geometry_projection (n : Carrier) : geometryProjection (represent n) = geometry n := by
  funext c
  have h := congrArg Complex.re (geometry_return n c)
  simpa only [Complex.ofReal_re] using h.symm

def fromProcess (W : ProcessPoint) : Carrier := representationEquiv.symm W

theorem from_process_return (W : ProcessPoint) : represent (fromProcess W) = W :=
  representationEquiv.apply_symm_apply W

def route (W : ProcessPoint) : ProcessPoint := represent (dephaseNominal (fromProcess W))

theorem route_square (n : Carrier) : route (represent n) = represent (dephaseNominal n) := by
  have h : fromProcess (represent n) = n := representationEquiv.symm_apply_apply n
  rw [route,h]

def jointStatus (k : JointClaim) : Carrier → ℝ := match k with
  | .inl q => fun n => Nominal.Join.answer (quantum n) q
  | .inr c => fun n => geometry n c

def laws : F51Data Carrier ProcessPoint Carrier QuantumTable Carrier (Qubit → ℝ)
    QuantumQuestion Qubit JointClaim (QuantumTable → ℝ) ((Qubit → ℝ) → ℝ)
    (Carrier → ℝ) Carrier where
  qU := represent
  interpretA := id
  observeA := quantum
  interpretB := id
  observeB := geometry
  πA := quantumProjection
  πB := geometryProjection
  routeUA := route
  routeUB := route
  routeA := id
  routeB := id
  claimA := Sum.inl
  claimB := Sum.inr
  statusA q := fun t => Nominal.Join.answer t q
  statusB c := fun t => t c
  statusU := jointStatus
  translateA f := fun n => f (quantum n)
  translateB f := fun n => f (geometry n)
  parentFormed := ∀ n ∈ joinFormed, joinSection.reconstruct n = n
  rolePreserved := (∀ q : QuantumQuestion, Nominal.Join.role (.inl q) = false) ∧
    (∀ c : Qubit, Nominal.Join.role (.inr c) = true)
  residualPasses n := quantum (dephaseNominal n) = quantum n ∧ geometry (dephaseNominal n) = geometry n

theorem laws_exact : laws.Exact := by
  refine ⟨⟨quantum_projection,geometry_projection⟩,join_formed_fixed,?_,?_,?_,?_⟩
  · constructor
    · intro W
      change quantumProjection (represent (dephaseNominal (fromProcess W))) = quantumProjection W
      rw [quantum_projection,quantum_dephase,← quantum_projection,from_process_return]
    · intro W
      change geometryProjection (represent (dephaseNominal (fromProcess W))) = geometryProjection W
      rw [geometry_projection,geometry_dephase,← geometry_projection,from_process_return]
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · intro n
    exact ⟨quantum_dephase n,geometry_dephase n⟩

theorem join_common : CommonRefinement quantum geometry represent :=
  ⟨fun W => (quantumProjection W,geometryProjection W),fun n =>
    Prod.ext (quantum_projection n) (geometry_projection n)⟩

def package : PackageData Carrier ProcessPoint QuantumTable (Qubit → ℝ) Unit
    QuantumQuestion Qubit JointClaim (QuantumTable → ℝ) ((Qubit → ℝ) → ℝ)
    (Carrier → ℝ) Carrier where
  laws := laws
  liftA := FullParentSections.quantumSection.lift
  liftB := FullParentSections.geometrySection.lift
  liftR := joinSection.lift
  formedA := FullParentSections.quantumFormed
  formedB := FullParentSections.geometryFormed
  formedR := joinFormed
  action _ := dephaseNominal
  routeWordA := [()]
  routeWordB := [()]
  regimeDescription := "Full nominal scalar/Cauchy native carrier, including boundary; support-preserving lifts; trusted local words and actual dephasing routes."
  auditEntries := [100]

theorem package_join : package.PackageJoin := by
  refine ⟨?_,?_,laws_exact,?_,?_⟩
  · exact ⟨FullParentSections.quantumSection.section_law,
      FullParentSections.geometrySection.section_law,joinSection.section_law⟩
  · exact ⟨FullParentSections.quantum_formed_fixed,FullParentSections.geometry_formed_fixed,join_formed_fixed⟩
  · exact ⟨route_square,route_square⟩
  · exact ⟨full_nominal_parent_siblings,
      ⟨FullParentSections.quantumSection.section_law,FullParentSections.geometrySection.section_law⟩,
      ⟨FullParentSections.quantum_formed_fixed,FullParentSections.geometry_formed_fixed⟩,
      ⟨by decide,by decide⟩,join_common⟩

theorem join_identity (n : Carrier) : package.ER n = n := join_reconstruct n

theorem parent_retention (n : Carrier) :
    quantum (package.ER n) = quantum n ∧ geometry (package.ER n) = geometry n := package.parent_retention package_join n

theorem reconstructions_idempotent (n : Carrier) :
    package.EA (package.EA n) = package.EA n ∧
    package.EB (package.EB n) = package.EB n ∧
    package.ER (package.ER n) = package.ER n := package.reconstructions_idempotent package_join.1 n

end SixBirdsQGGR.Operational.History.FullNominalPackage
