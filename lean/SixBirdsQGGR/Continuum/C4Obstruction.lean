import Lean.Util.CollectAxioms
import Mathlib
import SixBirdsQGGR.Continuum.C4FixedProbeD3Compatibility

/-!
P6173 (Fable) PROPOSED SOURCE for ORIGINAL V2.C4.NEGATIVE.
SOURCE ONLY: UNCOMPILED, UNAUDITED, NO ACCEPTANCE. ROOT owns checking and placement
(intended owner `lean/SixBirdsQGGR/Continuum/C4Obstruction.lean`, the module the backlog names).

Row text: "Construct the scoped negative-certificate interface over a frozen admissible embedding
family, with coverage and original-payload obstruction soundness; deliver actual foreclosure only
with an accepted certificate, or refute that obstruction with a matching lawful positive witness."

Mechanism (card-specific, NOT the C1/C2 ghost limit): fibre blindness.
The consumed D3 datum is a lawful curve on which the D3 volume is locally constant and the D3 area
readout has a nonzero first-order response. A dictionary candidate whose area readout is a function
of its volume readout cannot match both readouts along any path, for any calibration of volume.
The accepted P4928 obstruction is the special case "volume readout injective, calibration affine".

Design rules kept from the accepted C1/C2 interfaces:
* the family (admissions, states, both readouts) is fixed before any certificate;
* certificate DATA is indexed over EVERY admitted candidate (coverage is its type);
* acceptance, soundness and non-existence are propositions/theorems, never certificate fields;
* a same-family positive witness refutes acceptance; an empty family is vacuous and says nothing;
* weak and zero candidates stay in the index.

Not claimed: any C4 dictionary, geodesic-ball tangent, coefficient, Einstein return, or a foreclosure
of any family other than the one named in `Instance`. The coefficient law and the wrong-coefficient
control are already checked in the P1588/P1667 `EinsteinLocal` source and are not repeated here.
-/

set_option autoImplicit false

noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter
open scoped Topology

namespace SixBirdsQGGR.Continuum.C4Obstruction

/-- The consumed first-order D3 datum along one lawful curve, as two real readouts of the curve
parameter. Raw functions only. -/
structure Target where
  volume : ℝ → ℝ
  area : ℝ → ℝ

/-- A frozen family of dictionary candidates. `State e` is the candidate's geometric state space
(mass, metric data, ball data, ...); both readouts are raw maps. No strength filter is applied. -/
structure Family (ι : Type*) where
  admissible : Set ι
  State : ι → Type*
  volume : ∀ e, State e → ℝ
  area : ∀ e, State e → ℝ

variable {ι : Type*} (F : Family ι) (T : Target)

/-- The original local positive payload at one candidate: one path of candidate states and one
calibration of volume (any real function, in particular any affine one) such that BOTH readouts
agree with the D3 datum on a neighbourhood of the base point. -/
def Matches (e : ι) : Prop :=
  ∃ (m : ℝ → F.State e) (cal : ℝ → ℝ),
    ∀ᶠ t in 𝓝 (0 : ℝ), F.volume e (m t) = cal (T.volume t) ∧ F.area e (m t) = T.area t

/-- What the D3 side must supply, as a proposition about the target and nothing else: the curve is
volume-preserving near the base point and the area readout does NOT have zero derivative there. -/
def FixedVolumeAreaResponse : Prop :=
  (∀ᶠ t in 𝓝 (0 : ℝ), T.volume t = T.volume 0) ∧ ¬ HasDerivAt T.area 0 0

/-- Certificate data over EVERY admitted candidate: a proposed way to compute area from volume. -/
structure BlindCertificate where
  factor : {e : ι // e ∈ F.admissible} → ℝ → ℝ

variable {F}

/-- Analytic acceptance: on every admitted candidate, on its WHOLE state space, the area readout
is the proposed function of the volume readout. -/
def Accepted (c : BlindCertificate F) : Prop :=
  ∀ (e : {e : ι // e ∈ F.admissible}) (x : F.State e.val),
    F.area e.val x = c.factor e (F.volume e.val x)

variable (F)

/-- SOUNDNESS. The independent law is: a function of a locally constant quantity is locally
constant, and a locally constant function has derivative zero. -/
theorem accepted_no_match (c : BlindCertificate F) (hc : Accepted c)
    (hT : FixedVolumeAreaResponse T) (e : {e : ι // e ∈ F.admissible}) :
    ¬ Matches F T e.val := by
  rintro ⟨m, cal, hm⟩
  apply hT.2
  have hlocal : T.area =ᶠ[𝓝 (0 : ℝ)] fun _ => c.factor e (cal (T.volume 0)) := by
    filter_upwards [hm, hT.1] with t ht hv
    show T.area t = c.factor e (cal (T.volume 0))
    rw [← ht.2, hc e (m t), ht.1, hv]
  exact (hasDerivAt_const (0 : ℝ) (c.factor e (cal (T.volume 0)))).congr_of_eventuallyEq hlocal

/-- Same-family, same-payload positive refutation. -/
theorem positive_witness_refutes_certificate (c : BlindCertificate F)
    (hT : FixedVolumeAreaResponse T) (e : ι) (he : e ∈ F.admissible)
    (hpos : Matches F T e) : ¬ Accepted c :=
  fun hc => accepted_no_match F T c hc hT ⟨e, he⟩ hpos

/-- Empty admission makes acceptance vacuous; it is not physical evidence. -/
theorem accepted_empty_family (c : BlindCertificate F) (hempty : F.admissible = ∅) :
    Accepted c := by
  intro e
  have he : e.val ∈ (∅ : Set ι) := hempty ▸ e.property
  exact False.elim he

/-- A sufficient, checkable route to acceptance: an injective volume readout makes EVERY area
readout a function of volume. This is the mechanism of the accepted P4928 obstruction. -/
theorem injective_volume_accepts [∀ e, Nonempty (F.State e)]
    (hinj : ∀ e ∈ F.admissible, Function.Injective (F.volume e)) :
    Accepted (F := F) ⟨fun e => F.area e.val ∘ Function.invFun (F.volume e.val)⟩ := by
  intro e x
  show F.area e.val x = F.area e.val (Function.invFun (F.volume e.val) (F.volume e.val x))
  rw [Function.leftInverse_invFun (hinj e.val e.property) x]

/-! ### Controls -/

/-- A candidate that retains an area-changing direction on a volume fibre. -/
def planeFamily : Family Unit where
  admissible := Set.univ
  State _ := ℝ × ℝ
  volume _ x := x.1
  area _ x := x.2

/-- A target with constant volume and unit area response. -/
def linearTarget : Target where
  volume _ := 0
  area t := t

theorem linearTarget_response : FixedVolumeAreaResponse linearTarget := by
  refine ⟨Eventually.of_forall (fun _ => rfl), ?_⟩
  intro h
  have h1 : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id' (0 : ℝ)
  have h01 : (0 : ℝ) = 1 := h.unique h1
  norm_num at h01

/-- CONTROL (single failed path). The constant path at the plane candidate fails to match. -/
theorem plane_constant_path_fails :
    ¬ ∀ᶠ t in 𝓝 (0 : ℝ), planeFamily.area () ((0 : ℝ), (0 : ℝ)) = linearTarget.area t := by
  intro h
  have hEq : (fun t : ℝ => t) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [h] with t ht
    exact ht.symm
  have h0 : HasDerivAt (fun t : ℝ => t) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hEq
  have h1 : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id' (0 : ℝ)
  have h01 : (0 : ℝ) = 1 := h0.unique h1
  norm_num at h01

/-- ...but another path of the SAME candidate matches. -/
theorem plane_matches : Matches planeFamily linearTarget () :=
  ⟨fun t => ((0 : ℝ), t), fun _ => 0, Eventually.of_forall (fun _ => ⟨rfl, rfl⟩)⟩

/-- So one failed path is unresolved, never a foreclosure: no certificate is accepted. -/
theorem single_failed_path_does_not_foreclose (c : BlindCertificate planeFamily) :
    ¬ Accepted c :=
  positive_witness_refutes_certificate planeFamily linearTarget c linearTarget_response ()
    (Set.mem_univ ()) plane_matches

/-- CONTROL (weak/zero candidate retained). A candidate with identically zero area readout stays
in the index and is covered by the certificate; it is not removed to make the family look strong. -/
def zeroFamily : Family Unit where
  admissible := Set.univ
  State _ := ℝ
  volume _ x := x
  area _ _ := 0

theorem zero_candidate_accepted : Accepted (F := zeroFamily) ⟨fun _ _ => 0⟩ :=
  fun _ _ => rfl

theorem zero_candidate_foreclosed : ¬ Matches zeroFamily linearTarget () :=
  accepted_no_match zeroFamily linearTarget _ zero_candidate_accepted linearTarget_response
    ⟨(), Set.mem_univ ()⟩

end SixBirdsQGGR.Continuum.C4Obstruction

/-! ### The accepted P4928 obstruction as an inhabited certificate at its exact family -/

namespace SixBirdsQGGR.Continuum.C4Obstruction.Instance
open SixBirdsQGGR.Continuum.C4FixedProbeD3Compatibility

instance positiveMassNonempty : Nonempty PositiveMass := ⟨⟨1, one_pos⟩⟩

/-- The frozen mass-only fixed-probe family: EVERY real area readout of the positive Kruskal
mass, read against the actual raw probe volume. Indexed by the readout itself; none is filtered. -/
def massOnlyFamily : Family (PositiveMass → ℝ) where
  admissible := Set.univ
  State _ := PositiveMass
  volume _ M := rawVolume M
  area F M := F M

/-- The actual D3 witness curve's volume and Harlow-area entropy. -/
def d3Target : Target where
  volume t := D3CountingMatter.volume
    (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t)
  area t := D3CountingMatter.areaEntropy
    (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t)

/-- Applicability is imported from the accepted D3 proof bodies, exactly as P4928 uses them. -/
theorem d3Target_response : FixedVolumeAreaResponse d3Target := by
  refine ⟨Eventually.of_forall (fun t => ?_), ?_⟩
  · show D3CountingMatter.volume
        (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t) =
      D3CountingMatter.volume
        (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness 0)
    rw [D3CountingMatter.lawful_curve_volume D3CountingMatter.base D3CountingMatter.witness
          D3CountingMatter.witness_lawful_nonzero.1 t,
        D3CountingMatter.lawful_curve_volume D3CountingMatter.base D3CountingMatter.witness
          D3CountingMatter.witness_lawful_nonzero.1 0]
  · intro h
    exact D3CountingMatter.exact_nonzero_instance.2.2.2.1 h.deriv

theorem massOnly_certificate_accepted :
    Accepted (F := massOnlyFamily) ⟨fun e => e.val ∘ Function.invFun rawVolume⟩ := by
  intro e M
  show e.val M = e.val (Function.invFun rawVolume (rawVolume M))
  rw [Function.leftInverse_invFun rawVolume_injective M]

/-- ACTUAL scoped foreclosure with coverage: no mass-only area readout, positive mass path and
volume calibration (affine or not) matches the actual D3 fixed-volume area response. -/
theorem massOnly_foreclosed (F : PositiveMass → ℝ) : ¬ Matches massOnlyFamily d3Target F :=
  accepted_no_match massOnlyFamily d3Target _ massOnly_certificate_accepted d3Target_response
    ⟨F, Set.mem_univ F⟩

/-- The accepted P4928 hypotheses (chart-conditional, affine calibration) are an instance of
`Matches`, so the interface statement covers the accepted quantifiers and is not weaker. -/
theorem matches_of_chart_conditional (m : ℝ → PositiveMass) (F : PositiveMass → ℝ) (a b : ℝ)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ),
      D3CountingMatter.chart
        (D3CountingMatter.curve D3CountingMatter.base D3CountingMatter.witness t) →
      rawVolume (m t) = a * d3Target.volume t + b ∧ F (m t) = d3Target.area t) :
    Matches massOnlyFamily d3Target F := by
  have hChart := D3CountingMatter.curve_chart
    D3CountingMatter.base_chart D3CountingMatter.witness
  refine ⟨m, fun v => a * v + b, ?_⟩
  filter_upwards [h, hChart] with t ht hc
  exact ht hc

end SixBirdsQGGR.Continuum.C4Obstruction.Instance
end
