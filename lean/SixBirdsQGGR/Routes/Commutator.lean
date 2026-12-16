import Mathlib

namespace SixBirdsQGGR

/-- Commuting static packages can have a mismatch after inserting evolution.
The identity holds in any associative ring, including linear endomorphisms. -/
theorem package_evolution_commutator {R : Type*} [Ring R] (G Q T : R)
    (hcomm : G * Q = Q * G) :
    G * T * Q - Q * T * G = (G * T - T * G) * Q - (Q * T - T * Q) * G := by
  have hc : T * G * Q = T * Q * G := by
    simpa only [mul_assoc] using congrArg (fun x => T * x) hcomm
  noncomm_ring [hc]

end SixBirdsQGGR
