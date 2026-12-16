import SixBirdsQGGR.Completion.SphericalJoint
import SixBirdsQGGR.Continuum.KerrNativeGlobalPhysicalJoint
import SixBirdsQGGR.Continuum.KerrNativeQuantumEscape

/-!
V2.C2.FAMILY and V2.C2.JOINT on the original Member type.
Kerr retains its own countable atlas and compact-uniform topology.
The two spherical families use pointwise comparison on the full tangent
fibres. Every branch retains the original native weighted-measure tests.
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace SixBirdsQGGR.Continuum.C2Spherical
open C2CausalFamilyOriginalReturn

def SphericalReturn (p : Parameter) : Prop :=
  ∃ u : ℕ → C2SamplerMixedContinuum.BulkField (sampler p) (Fin 2),
    (∀ i, ‖u i‖ = 1) ∧ Realization p u

def Joint : Member → Prop
  | .kruskal M hM => SphericalReturn (.kruskal M hM)
  | .evaporating μ κ hμ hκ => SphericalReturn (.evaporating μ κ hμ hκ)
  | .kerr P =>
      ∃ u : ℕ → C2KerrNativeMixedContinuum.BulkField P (Fin 2),
        (∀ i, ‖u i‖ = 1) ∧ C2KerrNativeGlobalPhysicalJoint.GlobalRealization P (Fin 2) u

theorem family_joint :
    ∀ t : Member, Joint t ∧
      Tendsto (finiteMeasureReadout t) atTop (𝓝 (targetMeasureReadout t)) := by
  intro t
  refine ⟨?_, family_measure_product_return t⟩
  cases t with
  | kruskal M hM => exact spherical_joint (.kruskal M hM)
  | evaporating μ κ hμ hκ => exact spherical_joint (.evaporating μ κ hμ hκ)
  | kerr P =>
    have hu := (C2KerrNativeQuantumEscape.states_orthonormal P (Fin 2) 0 1).1.1
    exact ⟨_, hu, C2KerrNativeGlobalPhysicalJoint.native_global_physical_joint P (Fin 2) _ hu⟩

end SixBirdsQGGR.Continuum.C2Spherical
end
