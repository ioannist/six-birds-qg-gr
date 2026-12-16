import SixBirdsQGGR.Operational.NominalControls
import SixBirdsQGGR.Join.PackageSemantics

/-! Cartesian preparation coverage on the full positive nominal regime.
Inputs are independent normalized target and positive-sector control sources,
realized by the existing native canonical preparation theorem. This is source
noninterference, not statistical independence or a finite synthesis-cost claim. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Sources
open Process Packages

def Target := {ψ : Qubit → ℂ // Process.Normalized ψ}
def Control := {ρ : Density Qubit // ∀ c : Qubit, ρ.matrix c c ≠ 0}

def data (ψ : Target) (ρ : Control) : Parents.Data := ⟨ψ.val,ψ.property,ρ.val,ρ.property⟩
def prepare (ψ : Target) (ρ : Control) (_ : Unit) : PositiveCarrier := positiveRealize (data ψ ρ)

def quantumReadout (ψ : Target) : QuantumTable :=
  quantumParent (positiveRealize (Parents.halfData ψ.val ψ.property))
def geometryReadout (ρ : Control) : Qubit → ℝ := fun c => (ρ.val.matrix c c).re

theorem quantum_prepare (ψ : Target) (ρ : Control) (z : Unit) :
    quantumParent (prepare ψ ρ z)=quantumReadout ψ := by
  apply (quantum_parent_eq_iff _ _).mpr
  rw [show positiveRepresent (prepare ψ ρ z)=(data ψ ρ).point from positive_realize_return _,
    positive_realize_return]
  funext c
  rw [Parents.qQ_point,Parents.qQ_point]
  rfl

theorem geometry_prepare (ψ : Target) (ρ : Control) (z : Unit) :
    geometryParent (prepare ψ ρ z)=geometryReadout ρ := by
  funext c
  have h := geometry_parent_square (prepare ψ ρ z) c
  rw [show positiveRepresent (prepare ψ ρ z)=(data ψ ρ).point from positive_realize_return _,
    Parents.qG_point] at h
  simpa only [Complex.ofReal_re,geometryReadout,data] using congrArg Complex.re h

theorem prepare_surjective : Function.Surjective
    (fun p : Target×Control×Unit => prepare p.1 p.2.1 p.2.2) := by
  intro n
  let d := Parents.sourceData (positiveRepresent n)
  refine ⟨⟨⟨d.target,d.normalized⟩,⟨d.control,d.nonzero⟩,()⟩,?_⟩
  apply positive_represent_injective
  change positiveRepresent (positiveRealize d)=positiveRepresent n
  rw [positive_realize_return]
  exact Subtype.ext (Parents.sourceData_matrix (positiveRepresent n)).symm

def plan : SourcePlan PositiveCarrier QuantumTable (Qubit → ℝ) Target Control Unit where
  prepare := prepare
  readA := quantumReadout
  readB := geometryReadout

theorem independent : plan.Independent quantumParent geometryParent :=
  ⟨prepare_surjective,quantum_prepare,geometry_prepare⟩

theorem quantum_noninterference (ψ : Target) (ρ σ : Control) (z w : Unit) :
    quantumParent (prepare ψ ρ z)=quantumParent (prepare ψ σ w) :=
  (quantum_prepare ψ ρ z).trans (quantum_prepare ψ σ w).symm

theorem geometry_noninterference (ψ φ : Target) (ρ : Control) (z w : Unit) :
    geometryParent (prepare ψ ρ z)=geometryParent (prepare φ ρ w) :=
  (geometry_prepare ψ ρ z).trans (geometry_prepare φ ρ w).symm

/-- The richer join is the full nominal process, not the coarse parent pair. -/
def joinSection : ReachedSection positiveRepresent where
  lift a := fromProcess a.val
  section_law a := from_process_return a.val

theorem join_reconstruct (n : PositiveCarrier) : joinSection.reconstruct n=n := by
  apply positive_represent_injective
  exact joinSection.observe_reconstruct n

/-- Formed composites are actual independent-source preparations. -/
def formed : Set PositiveCarrier := Set.range
  (fun p : Target×Control×Unit => prepare p.1 p.2.1 p.2.2)

theorem formed_exact : formed=Set.univ := Set.range_eq_univ.mpr prepare_surjective

theorem formed_fixed (n : PositiveCarrier) (_ : n ∈ formed) : joinSection.reconstruct n=n :=
  join_reconstruct n

theorem join_parent_retention (n : PositiveCarrier) :
    quantumParent (joinSection.reconstruct n)=quantumParent n ∧
    geometryParent (joinSection.reconstruct n)=geometryParent n := by
  rw [join_reconstruct]
  exact ⟨rfl,rfl⟩

theorem join_parent_reconstruction_retention (n : PositiveCarrier) :
    quantumSection.reconstruct (joinSection.reconstruct n)=quantumSection.reconstruct n ∧
    geometrySection.reconstruct (joinSection.reconstruct n)=geometrySection.reconstruct n := by
  rw [join_reconstruct]
  exact ⟨rfl,rfl⟩

end SixBirdsQGGR.Operational.Experiments.Physical.Nominal.Sources
