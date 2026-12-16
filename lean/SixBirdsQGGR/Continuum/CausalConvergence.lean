import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.KerrNativeGlobalPhysicalJoint
import SixBirdsQGGR.Continuum.KerrNativeQuantumEscape
import SixBirdsQGGR.Continuum.KruskalMassRecovery

/-!
Original V2.C2.JOINT: return the accepted actual rotating Kerr construction to
its declared positive-family scope. No Schwarzschild/Kruskal or evaporating
joint quantum return is asserted. The actual native scale-loss control is a
separate Schwarzschild/Kruskal family, not an obstruction to this Kerr family.

The preparation directions below are CONSTRUCTED positive-volume native modes
on the original completed tensor, with the two material slots 0 and 1 retained.
No normalized direction, compactness, validity or desired limit is an input.
All meanings of GlobalRealization/GlobalMemberReturn are the accepted original
raw-label/strong-quantum definitions, including the fixed-word protocol scope.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology

namespace SixBirdsQGGR.Continuum.CausalConvergence
open C2KerrCornerAttachment C2KerrNativeMixedContinuum

variable (P : Parameters)
local instance nativeMeasurable : MeasurableSpace (Attached P) := borel (Attached P)
local instance nativeBorel : BorelSpace (Attached P) := ⟨rfl⟩

/-- Original native, positive-volume, completed physical preparation directions. -/
def physicalDirections : ℕ → BulkField P (Fin 2) :=
  C2KerrNativeQuantumEscape.bulkState P (Fin 2) 0 1

theorem physicalDirections_unit (n : ℕ) : ‖physicalDirections P n‖ = 1 :=
  (C2KerrNativeQuantumEscape.states_orthonormal P (Fin 2) 0 1).1.norm_eq_one n

/-- The actual rotating Kerr certificate with a constructed, inhabited
preparation family. Unfold GlobalRealization for full witness/topology,
all-native chart coverage, finite data and joint metric/field/observable laws. -/
theorem constructed_kerr_joint :
    C2KerrNativeGlobalPhysicalJoint.GlobalRealization P (Fin 2) (physicalDirections P) :=
  C2KerrNativeGlobalPhysicalJoint.native_global_physical_joint
    P (Fin 2) (physicalDirections P) (physicalDirections_unit P)

/-- This is an existential instance, rather than a conditional statement over
an unconstructed unit-vector input. -/
theorem exists_constructed_positive_joint :
    ∃ u : ℕ → BulkField P (Fin 2),
      (∀ n, ‖u n‖ = 1) ∧ C2KerrNativeGlobalPhysicalJoint.GlobalRealization P (Fin 2) u :=
  ⟨physicalDirections P, physicalDirections_unit P, constructed_kerr_joint P⟩

/- The unchanged escaping-family and missing-scale controls retain their full
original statements. Export creates checked aliases; these are not new written
proofs and are not counted as new native construction groups. -/
export C2KerrNativeQuantumEscape
  (exists_original_finite_escaping_family physical_no_cauchy_subsequence)
export C2KruskalMassRecovery
  (order_normalization_loses_scale fixed_metric_not_descending)

end SixBirdsQGGR.Continuum.CausalConvergence

end
