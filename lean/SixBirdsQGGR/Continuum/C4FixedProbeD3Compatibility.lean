import SixBirdsQGGR.Continuum.KruskalMassRecovery
import SixBirdsQGGR.D3CountingMatter.ConstructedFiniteReturn

/-!
P4911 SOURCE ONLY: UNCOMPILED, UNAUDITED, NOT AN ACCEPTED CERTIFICATE.
FIRST qualify P4896 and authenticate/qualify the actual D3 import. These logical
imports are intended dependencies, not a claim that their objects are available.
Pinned source hashes and remaining import obligations are in HANDOFF.md.

Original milestone: V2.C4.DICTIONARY; relevant also to V2.C2.JOINT.
Only the fixed coordinate probe |U|,|V|<1/2 times the entire sphere, the positive
mass-only Kruskal homothety family, and fixed affine volume calibration are tested.
The comparison is actual raw probe volume (in its earned finite real form) and
the actual D3 Harlow-area entropy on its lawful witness path. No smoothness of
the mass path or of the mass-only area readout is required. Matching is local
and chart-conditional. Fixed area units/reference may be incorporated into F.

This is an observation-fiber obstruction, not a general C2/C4 foreclosure,
geodesic-ball fixed-volume variation, a disproof of GR, or a novelty claim.
Variable probes/domains/shapes and further geometric degrees of freedom remain
outside this family. No surrogate D3 scalar record replaces the actual source.
-/

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology

namespace SixBirdsQGGR.Continuum.C4FixedProbeD3Compatibility

abbrev PositiveMass := {M : ℝ // 0 < M}

/-- Actual P4896 raw probe volume. Its finiteness below justifies using toReal
for comparison with the real D3 volume and real calibration constants. -/
def rawVolume (M : PositiveMass) : ℝ :=
  (C2KruskalMassRecovery.rawMass M.1 M.2).toReal

/-- Applicability comes from actual finite probe mass and P4896's proposed
every-positive-mass injectivity theorem, not an assumed field of a dictionary. -/
theorem rawVolume_injective : Function.Injective rawVolume := by
  intro M N h
  apply Subtype.ext
  apply (C2KruskalMassRecovery.rawMass_eq_iff M.1 N.1 M.2 N.2).mp
  exact (ENNReal.toReal_eq_toReal_iff'
    (C2KruskalMassRecovery.rawMass_lt_top M.1 M.2).ne
    (C2KruskalMassRecovery.rawMass_lt_top N.1 N.2).ne).mp h

/-- Independent observation law: an injective observation that is locally
constant forces the underlying path to be locally constant. -/
theorem eventually_constant_of_injective_readout
    {X Y : Type*} (q : X → Y) (hq : Function.Injective q)
    (m : ℝ → X) (c : Y) (h : ∀ᶠ t in 𝓝 (0 : ℝ), q (m t) = c) :
    ∀ᶠ t in 𝓝 (0 : ℝ), m t = m 0 := by
  have h0 : q (m 0) = c := h.self_of_nhds
  filter_upwards [h] with t ht
  exact hq (ht.trans h0.symm)

/-- EVERY positive mass path and EVERY mass-only real area readout fail joint
local matching to the actual D3 witness. Only the tested matching equations
are hypotheses; exact volume constancy and nonzero area derivative are imported
from the actual constructed D3 proof bodies. -/
theorem fixed_probe_mass_only_local_incompatible
    (m : ℝ → PositiveMass) (F : PositiveMass → ℝ) (a b : ℝ)
    (hVolume : ∀ᶠ t in 𝓝 (0 : ℝ),
      D3CountingMatter.chart
        (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t) →
      rawVolume (m t) = a * D3CountingMatter.volume
        (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t) + b)
    (hArea : ∀ᶠ t in 𝓝 (0 : ℝ),
      D3CountingMatter.chart
        (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t) →
      F (m t) = D3CountingMatter.areaEntropy
        (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t)) :
    False := by
  have hChart := D3CountingMatter.curve_chart
    D3CountingMatter.base_chart D3CountingMatter.witness
  have hRaw : ∀ᶠ t in 𝓝 (0 : ℝ),
      rawVolume (m t) = a * D3CountingMatter.volume D3CountingMatter.base + b := by
    filter_upwards [hVolume, hChart] with t ht hc
    rw [ht hc, D3CountingMatter.lawful_curve_volume
      D3CountingMatter.base D3CountingMatter.witness
      D3CountingMatter.witness_lawful_nonzero.1 t]
  have hMass := eventually_constant_of_injective_readout
    rawVolume rawVolume_injective m
    (a * D3CountingMatter.volume D3CountingMatter.base + b) hRaw
  have hLocal : (fun t => D3CountingMatter.areaEntropy
      (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t))
      =ᶠ[𝓝 (0 : ℝ)] (fun _ => F (m 0)) := by
    filter_upwards [hArea, hChart, hMass] with t ht hc hm
    exact (ht hc).symm.trans (congrArg F hm)
  have hZero : HasDerivAt
      (fun t => D3CountingMatter.areaEntropy
        (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t))
      0 0 :=
    (hasDerivAt_const (0 : ℝ) (F (m 0))).congr_of_eventuallyEq hLocal
  exact D3CountingMatter.exact_nonzero_instance.2.2.2.1 hZero.deriv

/-- Existential form with precisely the two local matching equations. -/
theorem fixed_probe_no_local_dictionary :
    ¬ ∃ (m : ℝ → PositiveMass) (F : PositiveMass → ℝ) (a b : ℝ),
      ∀ᶠ t in 𝓝 (0 : ℝ),
        D3CountingMatter.chart
          (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t) →
        rawVolume (m t) = a * D3CountingMatter.volume
          (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t) + b ∧
        F (m t) = D3CountingMatter.areaEntropy
          (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t) := by
  rintro ⟨m, F, a, b, h⟩
  exact fixed_probe_mass_only_local_incompatible m F a b
    (h.mono (fun _ ht hc => (ht hc).1))
    (h.mono (fun _ ht hc => (ht hc).2))

end SixBirdsQGGR.Continuum.C4FixedProbeD3Compatibility
end
