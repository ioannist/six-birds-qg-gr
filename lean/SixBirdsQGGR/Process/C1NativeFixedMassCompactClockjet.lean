import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.C1NativeFixedLawF43
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
P1378 mathematical SOURCE successor; this leaf has not been compiled.

For EVERY fixed mass vector mu : Qubit -> Complex, including unattained mu,
the carrier is the actual MatrixImage fiber sectorWeight(W)=mu. It includes
all normalized COMPLEX targets and all PSD trace-one controls with those
masses; no positive floor is imposed. No Nonempty fiber premise is assumed.

Comparison payload: the ORIGINAL native full matrix/control/sectorWeight/
conditionalComb, plus independently derived fixed-law calibration velocity.
Alphabet: the finite coordinate/identity-sector alphabet checked in P1337.
Region/tangent family: each seed's single fixed dephasing clock, legal forward
times and all natural dyadic stages; ambient jets at ALL real times/orders.
Pointwise bounds use finite elementwise/Pi/product-max norms. The whole jet
ledger uses the PRODUCT TOPOLOGY indexed by Nat x Real; no uniform ledger
norm, physical comparison norm or arbitrary direction family is identified.

Every compactness/continuity/return/regularity property is derived, not a
record field. A fixed-mass ambient extension is used only AFTER proving its
equality to the native readout on that fiber. It is not a global native map.
No compact union over varying masses, original Stage-2/D1/D4 law coverage,
physical norm identification or full C1 theorem is asserted.

The import names the ACTUAL owning module of accepted P1337 source49f978...
and original objectc1198..., consumed by Rootef5f211.... No old P1296
object is assumed; no accepted object is copied, aliased or rebuilt here.
-/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise Topology
open Filter Set
namespace SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber
open SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion
open SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow
open SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower

def fiberSet (μ : Qubit → ℂ) : Set M :=
  {W | W ∈ MatrixImage ∧ sectorWeight W = μ}

abbrev Fiber (μ : Qubit → ℂ) := {W : M // W ∈ fiberSet μ}

theorem fiber_isClosed (μ : Qubit → ℂ) : IsClosed (fiberSet μ) :=
  matrixImage_isClosed.inter (isClosed_eq sectorWeight_continuous continuous_const)

theorem fiber_isCompact (μ : Qubit → ℂ) : IsCompact (fiberSet μ) :=
  matrixImage_isCompact.inter_right (isClosed_eq sectorWeight_continuous continuous_const)

instance fiberCompactSpace (μ : Qubit → ℂ) : CompactSpace (Fiber μ) :=
  isCompact_iff_compactSpace.mp (fiber_isCompact μ)

theorem fiber_nonempty_iff (μ : Qubit → ℂ) :
    (fiberSet μ).Nonempty ↔ μ ∈ sectorWeight '' MatrixImage := by
  constructor
  · rintro ⟨W,hW⟩
    exact ⟨W,hW.1,hW.2⟩
  · rintro ⟨W,hW,hμ⟩
    exact ⟨W,hW,hμ⟩

theorem unattained_fiber_empty (μ : Qubit → ℂ) (hμ : μ ∉ sectorWeight '' MatrixImage) :
    fiberSet μ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro W hW
  exact hμ ⟨W,hW.1,hW.2⟩

theorem sector_mass_sum (W : M) (hW : W ∈ MatrixImage) :
    sectorWeight W 0 + sectorWeight W 1 = 1 := by
  obtain ⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,rfl⟩ := hW
  change sectorWeight (switch ψ ρ) 0 + sectorWeight (switch ψ ρ) 1 = 1
  rw [sectorWeight_switch ψ hψ ρ 0,sectorWeight_switch ψ hψ ρ 1]
  simpa only [Matrix.trace,Fin.sum_univ_two] using hρ.2

theorem fiber_mass_sum (μ : Qubit → ℂ) (W : Fiber μ) : μ 0 + μ 1 = 1 := by
  have h := sector_mass_sum W.val W.property.1
  rw [W.property.2] at h
  exact h

theorem zero_mass_fiber_empty : fiberSet (0 : Qubit → ℂ) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro W hW
  have h := fiber_mass_sum 0 ⟨W,hW⟩
  norm_num at h

/-- Every physical seed selects its ACTUAL mass fiber; no Stage-2 membership
or compactness of the resulting union is inferred from this partition. -/
def ownFiber (W : Seed) : Fiber (sectorWeight W.val) := ⟨W.val,W.property,rfl⟩

def fiberSeed (μ : Qubit → ℂ) (W : Fiber μ) : Seed := ⟨W.val,W.property.1⟩

theorem every_seed_covered (W : Seed) :
    ∃ μ : Qubit → ℂ, ∃ X : Fiber μ, X.val = W.val :=
  ⟨sectorWeight W.val,ownFiber W,rfl⟩

theorem fiber_mass_unique (W : M) (μ ν : Qubit → ℂ)
    (hμ : W ∈ fiberSet μ) (hν : W ∈ fiberSet ν) : μ = ν := hμ.2.symm.trans hν.2

theorem all_density_fiber_covered (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    switch ψ ρ.matrix ∈ fiberSet (fun c => ρ.matrix c c) := by
  refine ⟨switch_mem_matrixImage ψ hψ ρ,?_⟩
  funext c
  exact sectorWeight_switch ψ hψ ρ.matrix c

lemma sectorBlock_continuous (c : Qubit) : Continuous (fun W : M => sectorBlock W c) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [sectorBlock]
  split_ifs <;> fun_prop

/-- A fixed-mass extension. Outside its matching fiber this is NOT claimed
to be native conditionalComb. The equality test has fixed arguments mu,c. -/
def conditionalAtMass (μ : Qubit → ℂ) (W : M) (c : Qubit) : M :=
  if μ c = 0 then 0 else (μ c)⁻¹ • sectorBlock W c

theorem conditionalAtMass_continuous (μ : Qubit → ℂ) : Continuous (conditionalAtMass μ) := by
  apply continuous_pi
  intro c
  by_cases h : μ c = 0
  · simp only [conditionalAtMass,h,if_true]
    exact continuous_const
  · simp only [conditionalAtMass,h,if_false]
    exact (continuous_const : Continuous (fun _ : M => (μ c)⁻¹)).smul (sectorBlock_continuous c)

theorem conditional_eq_fixed_mass (μ : Qubit → ℂ) (W : Fiber μ) :
    conditionalComb W.val = conditionalAtMass μ W.val := by
  funext c
  simp only [conditionalComb,conditionalAtMass,W.property.2]

theorem conditionalComb_fiber_continuous (μ : Qubit → ℂ) :
    Continuous (fun W : Fiber μ => conditionalComb W.val) := by
  have h := (conditionalAtMass_continuous μ).comp
    (continuous_subtype_val : Continuous (fun W : Fiber μ => W.val))
  exact h.congr (fun W => (conditional_eq_fixed_mass μ W).symm)

theorem absent_flag_exact (μ : Qubit → ℂ) (W : Fiber μ) (c : Qubit) (h : μ c = 0) :
    conditionalComb W.val c = 0 := by
  rw [conditional_eq_fixed_mass μ W]
  simp only [conditionalAtMass,h,if_true]

def nativeAtMass (μ : Qubit → ℂ) (W : M) : Payload :=
  (W,controlReadout W,sectorWeight W,conditionalAtMass μ W)

theorem nativeAtMass_continuous (μ : Qubit → ℂ) : Continuous (nativeAtMass μ) :=
  continuous_id.prodMk (controlReadout_continuous.prodMk
    (sectorWeight_continuous.prodMk (conditionalAtMass_continuous μ)))

theorem nativeAtMass_eq_native (μ : Qubit → ℂ) (W : Fiber μ) :
    nativeAtMass μ W.val = nativeReadout W.val := by
  unfold nativeAtMass nativeReadout
  rw [conditional_eq_fixed_mass μ W]

theorem native_fiber_continuous (μ : Qubit → ℂ) :
    Continuous (fun W : Fiber μ => nativeReadout W.val) := by
  have h := (nativeAtMass_continuous μ).comp
    (continuous_subtype_val : Continuous (fun W : Fiber μ => W.val))
  exact h.congr (nativeAtMass_eq_native μ)

lemma off_continuous : Continuous (off : M → M) := continuous_id.sub dephase_continuous

theorem velocity_continuous : Continuous (velocity : M → Payload) :=
  off_continuous.prodMk ((controlReadout_continuous.comp off_continuous).prodMk
    (continuous_const.prodMk continuous_const))

theorem velocity_fiber_continuous (μ : Qubit → ℂ) :
    Continuous (fun W : Fiber μ => velocity W.val) := velocity_continuous.comp continuous_subtype_val

lemma blend_continuous (s : ℝ) : Continuous (blend s : M → M) :=
  dephase_continuous.add ((continuous_const : Continuous (fun _ : M => s)).smul off_continuous)

def fiberStage (μ : Qubit → ℂ) (n : ℕ) (W : Fiber μ) : Fiber μ :=
  ⟨stage n W.val,stages_legal W.val W.property.1 n,
    (sectorWeight_blend _ W.val).trans W.property.2⟩

def fiberFlow (μ : Qubit → ℂ) (t : ℝ) (ht : 0 ≤ t) (W : Fiber μ) : Fiber μ :=
  ⟨flow t W.val,flow_mem_image W.val W.property.1 t ht,
    (sectorWeight_blend _ W.val).trans W.property.2⟩

def fiberEndpoint (μ : Qubit → ℂ) (W : Fiber μ) : Fiber μ :=
  ⟨dephase W.val,endpoint_mem_image W.val W.property.1,
    (sectorWeight_dephase W.val).trans W.property.2⟩

theorem fiberStage_continuous (μ : Qubit → ℂ) (n : ℕ) : Continuous (fiberStage μ n) :=
  ((blend_continuous ((1/2 : ℝ)^n)).comp
    (continuous_subtype_val : Continuous (fun W : Fiber μ => W.val))).subtype_mk
    (fun W => (fiberStage μ n W).property)

theorem fiberFlow_continuous (μ : Qubit → ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Continuous (fiberFlow μ t ht) :=
  ((blend_continuous (Real.exp (-t))).comp
    (continuous_subtype_val : Continuous (fun W : Fiber μ => W.val))).subtype_mk
    (fun W => (fiberFlow μ t ht W).property)

theorem fiberEndpoint_continuous (μ : Qubit → ℂ) : Continuous (fiberEndpoint μ) :=
  (dephase_continuous.comp
    (continuous_subtype_val : Continuous (fun W : Fiber μ => W.val))).subtype_mk
    (fun W => (fiberEndpoint μ W).property)

def NativePayloadImage (μ : Qubit → ℂ) : Set Payload :=
  Set.range (fun W : Fiber μ => nativeReadout W.val)

theorem nativePayloadImage_isCompact (μ : Qubit → ℂ) : IsCompact (NativePayloadImage μ) :=
  isCompact_range (native_fiber_continuous μ)

theorem nativePayloadImage_isClosed (μ : Qubit → ℂ) : IsClosed (NativePayloadImage μ) :=
  (nativePayloadImage_isCompact μ).isClosed

/-- Actual full native record plus law calibration at the seed. -/
def nativeLawPair (μ : Qubit → ℂ) (W : Fiber μ) : Payload × Payload :=
  (nativeReadout W.val,velocity W.val)

theorem nativeLawPair_continuous (μ : Qubit → ℂ) : Continuous (nativeLawPair μ) :=
  (native_fiber_continuous μ).prodMk (velocity_fiber_continuous μ)

def NativeGraph (μ : Qubit → ℂ) : Set (Payload × Payload) := Set.range (nativeLawPair μ)

theorem nativeGraph_isCompact (μ : Qubit → ℂ) : IsCompact (NativeGraph μ) :=
  isCompact_range (nativeLawPair_continuous μ)

theorem nativeGraph_isClosed (μ : Qubit → ℂ) : IsClosed (NativeGraph μ) :=
  (nativeGraph_isCompact μ).isClosed

theorem unattained_nativeGraph_empty (μ : Qubit → ℂ) (hμ : μ ∉ sectorWeight '' MatrixImage) :
    NativeGraph μ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨W,rfl⟩
  exact hμ ⟨W.val,W.property.1,W.property.2⟩

/-- At a later stage the stored calibration is that of the ORIGINAL seed,
not the stage's contracted instantaneous amplitude. -/
def stagePair (μ : Qubit → ℂ) (n : ℕ) (W : Fiber μ) : Payload × Payload :=
  (nativeReadout (stage n W.val),velocity W.val)

theorem stagePair_continuous (μ : Qubit → ℂ) (n : ℕ) : Continuous (stagePair μ n) :=
  ((native_fiber_continuous μ).comp (fiberStage_continuous μ n)).prodMk (velocity_fiber_continuous μ)

def StageGraph (μ : Qubit → ℂ) (n : ℕ) : Set (Payload × Payload) := Set.range (stagePair μ n)

theorem stageGraph_isCompact (μ : Qubit → ℂ) (n : ℕ) : IsCompact (StageGraph μ n) :=
  isCompact_range (stagePair_continuous μ n)

theorem stageGraph_isClosed (μ : Qubit → ℂ) (n : ℕ) : IsClosed (StageGraph μ n) :=
  (stageGraph_isCompact μ n).isClosed

/-- Finite compact encoding from which every real clock value and every
derivative order will be decoded exactly. No regularity proof is stored. -/
def endpointPair (μ : Qubit → ℂ) (W : Fiber μ) : Payload × Payload :=
  (nativeReadout (dephase W.val),velocity W.val)

theorem endpointPair_continuous (μ : Qubit → ℂ) : Continuous (endpointPair μ) :=
  ((native_fiber_continuous μ).comp (fiberEndpoint_continuous μ)).prodMk (velocity_fiber_continuous μ)

def EndpointGraph (μ : Qubit → ℂ) : Set (Payload × Payload) := Set.range (endpointPair μ)

theorem endpointGraph_isCompact (μ : Qubit → ℂ) : IsCompact (EndpointGraph μ) :=
  isCompact_range (endpointPair_continuous μ)

theorem endpointGraph_isClosed (μ : Qubit → ℂ) : IsClosed (EndpointGraph μ) :=
  (endpointGraph_isCompact μ).isClosed

def endpointSet (μ : Qubit → ℂ) : Set M := {W | W ∈ fiberSet μ ∧ dephase W = W}

theorem endpointSet_isCompact (μ : Qubit → ℂ) : IsCompact (endpointSet μ) :=
  (fiber_isCompact μ).inter_right (isClosed_eq dephase_continuous continuous_id)

theorem endpointSet_isClosed (μ : Qubit → ℂ) : IsClosed (endpointSet μ) :=
  (fiber_isClosed μ).inter (isClosed_eq dephase_continuous continuous_id)

abbrev FiberEndpoint (μ : Qubit → ℂ) := {W : M // W ∈ endpointSet μ}

def restrictedQuotient (μ : Qubit → ℂ) (W : Fiber μ) : FiberEndpoint μ :=
  ⟨dephase W.val,(fiberEndpoint μ W).property,dephase_idempotent W.val⟩

theorem restrictedQuotient_surjective (μ : Qubit → ℂ) : Function.Surjective (restrictedQuotient μ) := by
  intro q
  refine ⟨⟨q.val,q.property.1⟩,?_⟩
  apply Subtype.ext
  exact q.property.2

theorem restrictedQuotient_fibers (μ : Qubit → ℂ) (W Z : Fiber μ) :
    restrictedQuotient μ W = restrictedQuotient μ Z ↔ dephase W.val = dephase Z.val := by
  constructor
  · exact fun h => congrArg Subtype.val h
  · exact fun h => Subtype.ext h

theorem restricted_full_return (μ : Qubit → ℂ) (W : Fiber μ) (n : ℕ) :
    nativeReadout (restrictedQuotient μ W).val =
      stageReadout n (projection n (fiberSeed μ W)) := (calibrated_return n (fiberSeed μ W)).symm

theorem restricted_parents_return (μ : Qubit → ℂ) (W : Fiber μ) :
    sectorWeight (restrictedQuotient μ W).val = sectorWeight W.val ∧
    conditionalComb (restrictedQuotient μ W).val = conditionalComb W.val :=
  ⟨sectorWeight_dephase W.val,conditionalComb_dephase W.val⟩

theorem restricted_tail (μ : Qubit → ℂ) (W : Fiber μ) (n : ℕ) :
    ‖nativeReadout (fiberStage μ n W).val-nativeReadout (fiberEndpoint μ W).val‖ ≤ (1/2 : ℝ)^n :=
  native_tail_bound W.val W.property.1 n

theorem restricted_convergence (μ : Qubit → ℂ) (W : Fiber μ) :
    Tendsto (fun n => nativeReadout (fiberStage μ n W).val) atTop
      (𝓝 (nativeReadout (fiberEndpoint μ W).val)) := native_stages_converge W.val

/-- Whole real clock-jet ledger. Its topology is the ordinary Pi product
topology, NOT an all-time/all-order sup norm. -/
abbrev ClockLedger := (ℕ × ℝ) → Payload

def decode (p : Payload × Payload) (q : ℕ × ℝ) : Payload :=
  affineJet p.1 p.2 q.1 q.2

theorem decode_continuous : Continuous (decode : (Payload × Payload) → ClockLedger) := by
  apply continuous_pi
  intro q
  change Continuous (fun p : Payload × Payload =>
    (if q.1 = 0 then p.1 else 0) + (((-1 : ℝ)^q.1 * Real.exp (-q.2)) • p.2))
  by_cases h : q.1 = 0 <;> simp only [h,if_true,if_false] <;> fun_prop

def clockLedger (μ : Qubit → ℂ) (W : Fiber μ) : ClockLedger := decode (endpointPair μ W)

theorem clockLedger_continuous (μ : Qubit → ℂ) : Continuous (clockLedger μ) :=
  decode_continuous.comp (endpointPair_continuous μ)

theorem ledger_jet_exact (μ : Qubit → ℂ) (W : Fiber μ) (k : ℕ) (t : ℝ) :
    clockLedger μ W (k,t) = iteratedDeriv k (fun s => nativeReadout (flow s W.val)) t :=
  (congrFun (native_clock_iteratedDeriv W.val k) t).symm

theorem ledger_zero_exact (μ : Qubit → ℂ) (W : Fiber μ) (t : ℝ) :
    clockLedger μ W (0,t) = nativeReadout (flow t W.val) := by
  change affineJet (nativeReadout (dephase W.val)) (velocity W.val) 0 t = _
  simpa [affineJet] using (native_flow_affine t W.val).symm

theorem ledger_stage_projection (μ : Qubit → ℂ) (W : Fiber μ) (n : ℕ) :
    clockLedger μ W (0,(n : ℝ)*Real.log 2) = nativeReadout (fiberStage μ n W).val := by
  rw [ledger_zero_exact]
  exact congrArg nativeReadout (stage_is_physical_clock n W.val).symm

theorem ledger_clock_analytic (μ : Qubit → ℂ) (W : Fiber μ) (t : ℝ) :
    AnalyticAt ℝ (fun s => clockLedger μ W (0,s)) t := by
  have h : (fun s => clockLedger μ W (0,s)) = (fun s => nativeReadout (flow s W.val)) :=
    funext (ledger_zero_exact μ W)
  rw [h]
  exact native_clock_analytic W.val t

theorem ledger_derivative_bound (μ : Qubit → ℂ) (W : Fiber μ) (k : ℕ) (t : ℝ) :
    ‖clockLedger μ W (k+1,t)‖ ≤ Real.exp (-t) := by
  rw [ledger_jet_exact]
  exact native_clock_derivative_bound W.val W.property.1 k t

theorem ledger_forward_derivative_bound (μ : Qubit → ℂ) (W : Fiber μ) (k : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : ‖clockLedger μ W (k+1,t)‖ ≤ 1 :=
  (ledger_derivative_bound μ W k t).trans (clock_mem_unit t ht).2

def LedgerGraph (μ : Qubit → ℂ) : Set ClockLedger := Set.range (clockLedger μ)

theorem ledgerGraph_isCompact (μ : Qubit → ℂ) : IsCompact (LedgerGraph μ) :=
  isCompact_range (clockLedger_continuous μ)

theorem ledgerGraph_isClosed (μ : Qubit → ℂ) : IsClosed (LedgerGraph μ) :=
  (ledgerGraph_isCompact μ).isClosed

/-- No arbitrary analytic function is accepted by a regularity field: every
ledger in this compact image comes from an actual fixed-law seed. -/
theorem ledgerGraph_mem_iff (μ : Qubit → ℂ) (ξ : ClockLedger) :
    ξ ∈ LedgerGraph μ ↔ ∃ W : Fiber μ, ∀ k t,
      ξ (k,t) = iteratedDeriv k (fun s => nativeReadout (flow s W.val)) t := by
  constructor
  · rintro ⟨W,rfl⟩
    exact ⟨W,ledger_jet_exact μ W⟩
  · rintro ⟨W,h⟩
    refine ⟨W,?_⟩
    funext q
    exact (ledger_jet_exact μ W q.1 q.2).trans (h q.1 q.2).symm

theorem decoder_image_exact (μ : Qubit → ℂ) : decode '' EndpointGraph μ = LedgerGraph μ := by
  ext ξ
  constructor
  · rintro ⟨p,⟨W,rfl⟩,rfl⟩
    exact ⟨W,rfl⟩
  · rintro ⟨W,rfl⟩
    exact ⟨endpointPair μ W,⟨W,rfl⟩,rfl⟩

theorem unattained_ledgerGraph_empty (μ : Qubit → ℂ) (hμ : μ ∉ sectorWeight '' MatrixImage) :
    LedgerGraph μ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ξ ⟨W,rfl⟩
  exact hμ ⟨W.val,W.property.1,W.property.2⟩

end SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber

/-! P1300 SOURCE requests only, never executed by the author. Every explicit
root is listed for full type and transitive axiom inspection. Additional
generated exports/import-provider closure also need an authorized actual check.
No authority to compile or rebuild any old accepted component is conveyed. -/
open SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber

#check fiberSet
#check Fiber
#check fiber_isClosed
#check fiber_isCompact
#check fiberCompactSpace
#check fiber_nonempty_iff
#check unattained_fiber_empty
#check sector_mass_sum
#check fiber_mass_sum
#check zero_mass_fiber_empty
#check ownFiber
#check fiberSeed
#check every_seed_covered
#check fiber_mass_unique
#check all_density_fiber_covered
#check sectorBlock_continuous
#check conditionalAtMass
#check conditionalAtMass_continuous
#check conditional_eq_fixed_mass
#check conditionalComb_fiber_continuous
#check absent_flag_exact
#check nativeAtMass
#check nativeAtMass_continuous
#check nativeAtMass_eq_native
#check native_fiber_continuous
#check off_continuous
#check velocity_continuous
#check velocity_fiber_continuous
#check blend_continuous
#check fiberStage
#check fiberFlow
#check fiberEndpoint
#check fiberStage_continuous
#check fiberFlow_continuous
#check fiberEndpoint_continuous
#check NativePayloadImage
#check nativePayloadImage_isCompact
#check nativePayloadImage_isClosed
#check nativeLawPair
#check nativeLawPair_continuous
#check NativeGraph
#check nativeGraph_isCompact
#check nativeGraph_isClosed
#check unattained_nativeGraph_empty
#check stagePair
#check stagePair_continuous
#check StageGraph
#check stageGraph_isCompact
#check stageGraph_isClosed
#check endpointPair
#check endpointPair_continuous
#check EndpointGraph
#check endpointGraph_isCompact
#check endpointGraph_isClosed
#check endpointSet
#check endpointSet_isCompact
#check endpointSet_isClosed
#check FiberEndpoint
#check restrictedQuotient
#check restrictedQuotient_surjective
#check restrictedQuotient_fibers
#check restricted_full_return
#check restricted_parents_return
#check restricted_tail
#check restricted_convergence
#check ClockLedger
#check decode
#check decode_continuous
#check clockLedger
#check clockLedger_continuous
#check ledger_jet_exact
#check ledger_zero_exact
#check ledger_stage_projection
#check ledger_clock_analytic
#check ledger_derivative_bound
#check ledger_forward_derivative_bound
#check LedgerGraph
#check ledgerGraph_isCompact
#check ledgerGraph_isClosed
#check ledgerGraph_mem_iff
#check decoder_image_exact
#check unattained_ledgerGraph_empty

#print axioms fiberSet
#print axioms Fiber
#print axioms fiber_isClosed
#print axioms fiber_isCompact
#print axioms fiberCompactSpace
#print axioms fiber_nonempty_iff
#print axioms unattained_fiber_empty
#print axioms sector_mass_sum
#print axioms fiber_mass_sum
#print axioms zero_mass_fiber_empty
#print axioms ownFiber
#print axioms fiberSeed
#print axioms every_seed_covered
#print axioms fiber_mass_unique
#print axioms all_density_fiber_covered
#print axioms sectorBlock_continuous
#print axioms conditionalAtMass
#print axioms conditionalAtMass_continuous
#print axioms conditional_eq_fixed_mass
#print axioms conditionalComb_fiber_continuous
#print axioms absent_flag_exact
#print axioms nativeAtMass
#print axioms nativeAtMass_continuous
#print axioms nativeAtMass_eq_native
#print axioms native_fiber_continuous
#print axioms off_continuous
#print axioms velocity_continuous
#print axioms velocity_fiber_continuous
#print axioms blend_continuous
#print axioms fiberStage
#print axioms fiberFlow
#print axioms fiberEndpoint
#print axioms fiberStage_continuous
#print axioms fiberFlow_continuous
#print axioms fiberEndpoint_continuous
#print axioms NativePayloadImage
#print axioms nativePayloadImage_isCompact
#print axioms nativePayloadImage_isClosed
#print axioms nativeLawPair
#print axioms nativeLawPair_continuous
#print axioms NativeGraph
#print axioms nativeGraph_isCompact
#print axioms nativeGraph_isClosed
#print axioms unattained_nativeGraph_empty
#print axioms stagePair
#print axioms stagePair_continuous
#print axioms StageGraph
#print axioms stageGraph_isCompact
#print axioms stageGraph_isClosed
#print axioms endpointPair
#print axioms endpointPair_continuous
#print axioms EndpointGraph
#print axioms endpointGraph_isCompact
#print axioms endpointGraph_isClosed
#print axioms endpointSet
#print axioms endpointSet_isCompact
#print axioms endpointSet_isClosed
#print axioms FiberEndpoint
#print axioms restrictedQuotient
#print axioms restrictedQuotient_surjective
#print axioms restrictedQuotient_fibers
#print axioms restricted_full_return
#print axioms restricted_parents_return
#print axioms restricted_tail
#print axioms restricted_convergence
#print axioms ClockLedger
#print axioms decode
#print axioms decode_continuous
#print axioms clockLedger
#print axioms clockLedger_continuous
#print axioms ledger_jet_exact
#print axioms ledger_zero_exact
#print axioms ledger_stage_projection
#print axioms ledger_clock_analytic
#print axioms ledger_derivative_bound
#print axioms ledger_forward_derivative_bound
#print axioms LedgerGraph
#print axioms ledgerGraph_isCompact
#print axioms ledgerGraph_isClosed
#print axioms ledgerGraph_mem_iff
#print axioms decoder_image_exact
#print axioms unattained_ledgerGraph_empty
set_option maxRecDepth 16384
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.universes true
set_option pp.explicit true
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.proofs false
set_option pp.proofs.withType true
set_option pp.proofs.threshold 0
set_option pp.instances true

namespace SixBirdsQGGR.Review.StarReducibilityTypeEncoding
open Lean

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ fields)

private def nameJson : Name → Json
  | .anonymous => node "anonymous"
  | .str p s => node "str" #[nameJson p, toJson s]
  | .num p n => node "num" #[nameJson p, toJson n]

private def levelJson : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelJson u]
  | .max u v => node "max" #[levelJson u, levelJson v]
  | .imax u v => node "imax" #[levelJson u, levelJson v]
  | .param n => node "param" #[nameJson n]
  | .mvar n => node "mvar" #[nameJson n.name]

private def substringJson (s : Substring.Raw) : Json :=
  node "substring" #[toJson s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

private def sourceInfoJson : SourceInfo → Json
  | .none => node "none"
  | .original leading pos trailing endPos =>
      node "original" #[substringJson leading, toJson pos.byteIdx,
        substringJson trailing, toJson endPos.byteIdx]
  | .synthetic pos endPos canonical =>
      node "synthetic" #[toJson pos.byteIdx, toJson endPos.byteIdx, toJson canonical]

private def preresolvedJson : Syntax.Preresolved → Json
  | .namespace n => node "namespace" #[nameJson n]
  | .decl n fields => node "decl" #[nameJson n, toJson fields]

-- Array children make this an instrumentation recursion, not a proof claim.
private partial def syntaxJson : Syntax → Json
  | .missing => node "missing"
  | .node info kind args =>
      node "node" #[sourceInfoJson info, nameJson kind, Json.arr (args.map syntaxJson)]
  | .atom info val => node "atom" #[sourceInfoJson info, toJson val]
  | .ident info raw val resolved =>
      node "ident" #[sourceInfoJson info, substringJson raw, nameJson val,
        Json.arr (resolved.toArray.map preresolvedJson)]

private def dataJson : DataValue → Json
  | .ofString v => node "ofString" #[toJson v]
  | .ofBool v => node "ofBool" #[toJson v]
  | .ofName v => node "ofName" #[nameJson v]
  | .ofNat v => node "ofNat" #[toJson v]
  | .ofInt v => node "ofInt" #[toJson v]
  | .ofSyntax v => node "ofSyntax" #[syntaxJson v]

private def metadataJson (m : MData) : Json :=
  Json.arr (m.entries.toArray.map fun (k, v) => Json.arr #[nameJson k, dataJson v])

private def binderJson : BinderInfo → Json
  | .default => toJson "default"
  | .implicit => toJson "implicit"
  | .strictImplicit => toJson "strictImplicit"
  | .instImplicit => toJson "instImplicit"

private structure RawState where
  -- Expr's ordinary BEq ignores binder names/annotations. ExprStructEq instead
  -- uses Expr.equal, which includes them; hash collisions still check equality.
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array Json := #[]
  deriving Inhabited

-- Node IDs refer only to earlier nodes. No term/proof/metadata child is skipped.
private partial def internExpr (e : Expr) : StateM RawState Nat := do
  let key : ExprStructEq := ⟨e⟩
  if let some id := (← get).ids[key]? then
    return id
  let value ← match e with
    | .bvar i => pure (node "bvar" #[toJson i])
    | .fvar i => pure (node "fvar" #[nameJson i.name])
    | .mvar i => pure (node "mvar" #[nameJson i.name])
    | .sort u => pure (node "sort" #[levelJson u])
    | .const n us => pure (node "const" #[nameJson n, Json.arr (us.toArray.map levelJson)])
    | .app f a => do
        let fi ← internExpr f
        let ai ← internExpr a
        pure (node "app" #[toJson fi, toJson ai])
    | .lam n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "lam" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .forallE n t b bi => do
        let ti ← internExpr t
        let bid ← internExpr b
        pure (node "forallE" #[nameJson n, toJson ti, toJson bid, binderJson bi])
    | .letE n t v b nondep => do
        let ti ← internExpr t
        let vi ← internExpr v
        let bid ← internExpr b
        pure (node "letE" #[nameJson n, toJson ti, toJson vi, toJson bid, toJson nondep])
    | .lit (.natVal n) => pure (node "litNat" #[toJson n])
    | .lit (.strVal s) => pure (node "litString" #[toJson s])
    | .mdata m b => do
        let bid ← internExpr b
        pure (node "mdata" #[metadataJson m, toJson bid])
    | .proj n i b => do
        let bid ← internExpr b
        pure (node "proj" #[nameJson n, toJson i, toJson bid])
  let s ← get
  let id := s.nodes.size
  set ({ ids := s.ids.insert key id, nodes := s.nodes.push value } : RawState)
  return id

private def rawType (e : Expr) : Json :=
  let (root, s) := (internExpr e).run {}
  Json.mkObj [("schema", toJson "P1108_ExprDAG_v1"), ("root", toJson root),
    ("nodes", Json.arr s.nodes), ("node_count", toJson s.nodes.size)]

end SixBirdsQGGR.Review.StarReducibilityTypeEncoding

-- P1386 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.C1NativeFixedMassCompactClockjet do
    throwError "P1386 unexpected main module {env.mainModule}"
  let schema := "P1386_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #["SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.StarReducibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiberSet, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.Fiber, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiber_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiber_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiberCompactSpace, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiber_nonempty_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.unattained_fiber_empty, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.sector_mass_sum, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiber_mass_sum, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.zero_mass_fiber_empty, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ownFiber, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiberSeed, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.every_seed_covered, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiber_mass_unique, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.all_density_fiber_covered, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.sectorBlock_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.conditionalAtMass, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.conditionalAtMass_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.conditional_eq_fixed_mass, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.conditionalComb_fiber_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.absent_flag_exact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.nativeAtMass, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.nativeAtMass_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.nativeAtMass_eq_native, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.native_fiber_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.off_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.velocity_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.velocity_fiber_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.blend_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiberStage, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiberFlow, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiberEndpoint, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiberStage_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiberFlow_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.fiberEndpoint_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.NativePayloadImage, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.nativePayloadImage_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.nativePayloadImage_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.nativeLawPair, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.nativeLawPair_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.NativeGraph, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.nativeGraph_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.nativeGraph_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.unattained_nativeGraph_empty, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.stagePair, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.stagePair_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.StageGraph, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.stageGraph_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.stageGraph_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.endpointPair, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.endpointPair_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.EndpointGraph, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.endpointGraph_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.endpointGraph_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.endpointSet, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.endpointSet_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.endpointSet_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.FiberEndpoint, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.restrictedQuotient, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.restrictedQuotient_surjective, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.restrictedQuotient_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.restricted_full_return, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.restricted_parents_return, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.restricted_tail, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.restricted_convergence, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ClockLedger, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.decode, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.decode_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.clockLedger, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.clockLedger_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ledger_jet_exact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ledger_zero_exact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ledger_stage_projection, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ledger_clock_analytic, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ledger_derivative_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ledger_forward_derivative_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.LedgerGraph, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ledgerGraph_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ledgerGraph_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.ledgerGraph_mem_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.decoder_image_exact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber.unattained_ledgerGraph_empty, "THEOREM")
]
  let kindOf : ConstantInfo → String := fun info => match info with
    | .thmInfo _ => "THEOREM" | .defnInfo _ => "DEFINITION"
    | .inductInfo _ => "INDUCTIVE" | .ctorInfo _ => "CONSTRUCTOR"
    | .recInfo _ => "RECURSOR" | .axiomInfo _ => "AXIOM"
    | .opaqueInfo _ => "OPAQUE" | .quotInfo _ => "QUOTIENT"
  let closed := fun (e : Expr) =>
    !(e.hasFVar || e.hasMVar || e.hasLooseBVars || e.hasLevelMVar)
  let render := fun (e : Expr) (explicit : Bool) => Lean.Elab.Command.liftTermElabM do
    withOptions (fun opts => opts.setBool `pp.explicit explicit) do
      let rendered ← Lean.PrettyPrinter.ppExprWithInfos e
      let mut omissions : Array String := #[]
      for (_, entry) in rendered.infos.toList do
        if let .ofDelabTermInfo item := entry then
          if !item.explicit then
            if let some reason := item.docString? then omissions := omissions.push reason
      pure (rendered.fmt.pretty, omissions)
  let fields := fun (observedEnv : Environment) (n : Name) (info : ConstantInfo) (includeValue strictOmissions : Bool) => do
    let (fullType, fullOmissions) ← render info.type true
    let (compactType, compactOmissions) ← render info.type false
    if strictOmissions then
      unless (fullOmissions ++ compactOmissions).all
          (· == "Proof omitted (see option `pp.proofs`).") do
        throwError "substantive printer omission {n}"
    let typeIsProp ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.isProp info.type
    pure [
      ("name",toJson n.toString),("kind",toJson (kindOf info)),
      ("universe_parameters",toJson (info.levelParams.map Name.toString)),
      ("full_type",toJson fullType),("compact_type",toJson compactType),
      ("full_view_proof_omissions",toJson fullOmissions),
      ("compact_view_proof_omissions",toJson compactOmissions),
      ("raw_type",rawType info.type),
      ("raw_value",if includeValue then
        ((info.value? (allowOpaque := true)).map rawType).getD Json.null else Json.null),
      ("origin_module",toJson observedEnv.mainModule.toString),
      ("module_idx_none",toJson (observedEnv.getModuleIdxFor? n).isNone),
      ("checked_declaration",toJson (observedEnv.checked.get.find? n).isSome),
      ("type_is_prop",toJson typeIsProp),
      ("unsafe",toJson info.isUnsafe),("partial",toJson info.isPartial)]
  let snapshot := env.constants.toList
  let localNames := snapshot.filterMap fun (n, _) =>
    if (env.getModuleIdxFor? n).isNone then some n else none
  let mut scientific : Array Name := #[]
  let mut privateScientific : Array Name := #[]
  let mut external : Array (Name × ConstantInfo) := #[]
  for (n, info) in snapshot do
    if (env.getModuleIdxFor? n).isNone &&
        !((privateToUserName n).toString.startsWith instrumentationPrefix) then
      if scientificPrefixes.any (fun p => (privateToUserName n).toString.startsWith p) then
        if isPrivateName n then privateScientific := privateScientific.push n
        else scientific := scientific.push n
      else external := external.push (n, info)
  -- Announce ALL external names first. Never reject on the first unknown name.
  logInfo m!"P1386_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1386_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1386_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1386_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1386_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1386 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1386_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1386_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
  -- Every external name has now received raw/type/value/metadata/dependency attempts.
  for (n, _) in external do
    errors := errors.push s!"unreviewed external local {n}"
  for (n, wanted) in inventory do
    match env.checked.get.find? n with
    | none => errors := errors.push s!"missing explicit {n}"
    | some info =>
      unless kindOf info == wanted && scientific.contains n do
        errors := errors.push s!"wrong explicit kind/origin {n}"
  if !errors.isEmpty then
    throwError "P1386 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false true
    logInfo m!"P1386_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
  for n in privateScientific do
    let some info := env.checked.get.find? n | throwError "unchecked private scientific {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open private scientific {n}"
    let common ← fields env n info false true
    logInfo m!"P1386_PRIVATE:{(Json.mkObj (common ++ [
      ("user_name",toJson (privateToUserName n).toString)])).compress}"
  let action : Lean.CollectAxioms.M Unit := do
    roots.forM Lean.CollectAxioms.collect
    privateScientific.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1386_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1386_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1386_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1386_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1386_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1386_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1386_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1386_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1386_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1386_AUDIT:{(Json.mkObj [
    ("schema",toJson schema),("status",toJson "PASS"),("explicit_roots",toJson inventory.size),
    ("all_local_public_exports",toJson roots.size),("scientific_public_exports",toJson scientific.size),
    ("imported_generated_auxiliaries",toJson (0 : Nat)),
    ("export_names",toJson (roots.toList.map Name.toString)),
    ("scientific_export_names",toJson (scientific.toList.map Name.toString)),
    ("auxiliary_export_names",toJson (#[] : Array String)),
    ("external_local_census",toJson (external.toList.map (·.1.toString))),
    ("external_diagnostic_complete",toJson true),("census_stable",toJson true),
    ("scientific_prefixes",toJson scientificPrefixes),("instrumentation_exclusion_prefix",toJson instrumentationPrefix),
    ("public_exports_only",toJson true),("private_scientific_helpers",toJson (privateScientific.toList.map Name.toString)),
    ("main_module",toJson env.mainModule.toString),("raw_type_schema",toJson "P1108_ExprDAG_v1"),
    ("pp_deepTerms",toJson true),("pp_maxSteps",toJson (1000000 : Nat)),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

