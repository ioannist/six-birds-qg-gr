import SixBirdsQGGR.Operational.PhysicalContinuationControls
import SixBirdsQGGR.Process.ParentFormed

/-! Full nominal operational subcarrier: physical classes of actual initial
preparations, with independently varying normalized target and canonical native
geometry preparation. Zero sector weights are included. The represented target
is the full switch family, not merely Parents.Nominal's positive-weight regime.
Surjectivity uses the proved canonical preparation theorem, not a matrix input
constructor for the geometry. It does not characterize all continuations. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker
namespace SixBirdsQGGR.Operational.Experiments.Physical.Nominal
open Process

def prepared (p : Preparation) : State := state (initialPublic p)
def Carrier := {s : State // ∃ p : Preparation, prepared p = s}
def prepare (p : Preparation) : Carrier := ⟨prepared p,p,rfl⟩
def source (n : Carrier) : Preparation := Classical.choose n.property

theorem source_state (n : Carrier) : prepared (source n) = n.val := Classical.choose_spec n.property

theorem prepared_matrix (p : Preparation) : matrix (prepared p) = p.seed := initial_public_raw p

theorem source_matrix (n : Carrier) : (source n).seed = matrix n.val := by
  rw [← prepared_matrix,source_state]

def ProcessPoint := {W : CMatrix Wire Wire //
  ∃ (ψ : Qubit → ℂ) (_ : Process.Normalized ψ) (ρ : Density Qubit), W = switch ψ ρ.matrix}

def represent (n : Carrier) : ProcessPoint :=
  ⟨matrix n.val,(source n).target,(source n).normalized,(source n).control,(source_matrix n).symm⟩

theorem represent_matrix (n : Carrier) : (represent n).val = matrix n.val := rfl

theorem represent_injective : Function.Injective represent := by
  intro n m h
  apply Subtype.ext
  apply matrix_injective
  exact congrArg Subtype.val h

def realize (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (ρ : Density Qubit) : Carrier :=
  prepare (Preparation.ofDensity ρ ψ hψ)

theorem realize_matrix (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ) (ρ : Density Qubit) :
    matrix (realize ψ hψ ρ).val = switch ψ ρ.matrix := by
  rw [show (realize ψ hψ ρ).val = prepared (Preparation.ofDensity ρ ψ hψ) from rfl,prepared_matrix]
  change switch ψ (Preparation.ofDensity ρ ψ hψ).control.matrix = _
  rw [Preparation.of_density_control]

theorem represent_surjective : Function.Surjective represent := by
  rintro ⟨W,ψ,hψ,ρ,hW⟩
  refine ⟨realize ψ hψ ρ,Subtype.ext ?_⟩
  exact (realize_matrix ψ hψ ρ).trans hW.symm

def representationEquiv : Carrier ≃ ProcessPoint :=
  Equiv.ofBijective represent ⟨represent_injective,represent_surjective⟩

theorem initial_range_iff (s : State) :
    (∃ p : Preparation, prepared p = s) ↔
      ∃ (ψ : Qubit → ℂ) (_ : Process.Normalized ψ) (ρ : Density Qubit), matrix s = switch ψ ρ.matrix := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.target,p.normalized,p.control,prepared_matrix p⟩
  · rintro ⟨ψ,hψ,ρ,h⟩
    refine ⟨Preparation.ofDensity ρ ψ hψ,matrix_injective ?_⟩
    exact (realize_matrix ψ hψ ρ).trans h.symm

theorem nominal_valid (n : Carrier) : ProjectorValid (matrix n.val) := by
  rw [← source_matrix]
  exact (source n).seed_valid

universe ua ub uc va vb vc
theorem nominal_probability_valid (n : Carrier) : ProbabilityValid.{ua,ub,uc,va,vb,vc} (matrix n.val) := by
  rw [← source_matrix]
  exact switch_probability_valid _ (source n).normalized (source n).control

def protocol (n : Carrier) (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : History.Protocols.TargetSetting) (f : Qubit) (z : History.Wiring.Reading) (o : Qubit) : ℝ :=
  History.Protocols.probability (source n).data (source n).target P Q w v r f z o

theorem protocol_return (n : Carrier) (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : History.Protocols.TargetSetting) (f : Qubit) (z : History.Wiring.Reading) (o : Qubit) :
    (protocol n P Q w v r f z o : ℂ) =
      bornFinal (TrustedLab.wordChoi P w) (TrustedLab.wordChoi Q v)
        (History.Protocols.targetEffect r f ⊗ₖ History.Wiring.readingEffect z o) (matrix n.val) := by
  rw [← source_matrix]
  exact History.Protocols.probability_born_return (source n).data
    (History.canonical_native_positive (source n).geometry) (source n).target P Q w v r f z o

theorem protocol_prepare (p : Preparation) (P Q : List TrustedLab.Symbol)
    (w : TrustedLab.Outcomes P) (v : TrustedLab.Outcomes Q)
    (r : History.Protocols.TargetSetting) (f : Qubit) (z : History.Wiring.Reading) (o : Qubit) :
    protocol (prepare p) P Q w v r f z o =
      History.Protocols.probability p.data p.target P Q w v r f z o := by
  apply Complex.ofReal_injective
  rw [protocol_return,show matrix (prepare p).val = p.seed from prepared_matrix p]
  exact (History.Protocols.probability_born_return p.data
    (History.canonical_native_positive p.geometry) p.target P Q w v r f z o).symm

end SixBirdsQGGR.Operational.Experiments.Physical.Nominal
