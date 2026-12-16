import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.C1NativeFixedMassCompactClockjet
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded

/-!
P1736 mathematical SOURCE. No compilation or axiom audit is claimed here.

Carrier: EVERY selected set S of the actual MatrixImage (all normalized
complex targets, PSD trace-one controls, and admitted zero sectors).
Readout: the unchanged nativeReadout = (W, controlReadout W, sectorWeight W,
conditionalComb W), including the original unweighted zero convention.
Topology: ordinary finite matrix/Pi/product topology; norms are elementwise
matrix/Pi/product-max norms and the ordinary complex mass norm.
Alphabet: the existing coordinate/identity-sector tests; no enlarged protocol
or changed parent. No dynamics, tangent, or region family is assumed: the
selected S and arbitrary filtered matrix limits are explicitly quantified.

The compactness premise in the necessity direction is an INPUT, not an
established compactness input for Stage 2. The converse independently proves
native continuity and compactness from compact selected base and a uniform
present-sector mass margin. Thus the final iff is an exact applicability test,
not an independently established compactness certificate for Stage 2.
The broad MatrixImage counterexample is local, already known informally, and
does not prove that its curve is Stage-2 admissible or foreclose original C1.
-/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise Topology
open Filter Set

namespace SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity
open SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion
open SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow
open SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower
open SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedMassCompactFiber

/-- The full native graph includes W itself; no compact envelope or weighted
replacement is substituted. -/
def NativeImage (S : Set M) : Set Payload := nativeReadout '' S

theorem nativeImage_mem_iff (S : Set M) (y : Payload) :
    y ∈ NativeImage S ↔ y.1 ∈ S ∧ y = nativeReadout y.1 := by
  constructor
  · rintro ⟨W,hW,rfl⟩
    exact ⟨hW,rfl⟩
  · rintro ⟨hW,hy⟩
    exact ⟨y.1,hW,hy.symm⟩

/-- Exact trace dichotomy on the actual native carrier. -/
theorem conditional_trace (W : M) (hW : W ∈ MatrixImage) (c : Qubit) :
    Matrix.trace (conditionalComb W c) =
      if sectorWeight W c = 0 then 0 else 4 := by
  obtain ⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,rfl⟩ := hW
  change Matrix.trace (conditionalComb (switch ψ ρ) c) =
    if sectorWeight (switch ψ ρ) c = 0 then 0 else 4
  rw [sectorWeight_switch ψ hψ, conditionalComb_switch ψ hψ]
  split_ifs <;> simp [branch_trace ψ hψ]

theorem conditional_trace_four_iff (W : M) (hW : W ∈ MatrixImage) (c : Qubit) :
    Matrix.trace (conditionalComb W c) = 4 ↔ sectorWeight W c ≠ 0 := by
  rw [conditional_trace W hW c]
  by_cases h : sectorWeight W c = 0 <;> simp [h]

theorem conditional_trace_zero_iff (W : M) (hW : W ∈ MatrixImage) (c : Qubit) :
    Matrix.trace (conditionalComb W c) = 0 ↔ sectorWeight W c = 0 := by
  rw [conditional_trace W hW c]
  by_cases h : sectorWeight W c = 0 <;> simp [h]

def PresentPayload (c : Qubit) : Set Payload :=
  {y | Matrix.trace (y.2.2.2 c) = 4}

theorem presentPayload_isClosed (c : Qubit) : IsClosed (PresentPayload c) := by
  apply isClosed_eq _ continuous_const
  change Continuous (fun y : Payload => ∑ i : Wire, y.2.2.2 c i i)
  fun_prop

/-- Compactness of the FULL native image makes its present stratum compact,
because presence is detected by the continuous trace=4 coordinate. The mass
norm is strictly positive on that stratum. Extreme value gives a uniform
margin, even when S mixes absent and present sectors and varying masses.
The mathlib lemma explicitly handles an empty present stratum. -/
theorem compact_nativeImage_positive_margin (S : Set M) (hS : S ⊆ MatrixImage)
    (hK : IsCompact (NativeImage S)) (c : Qubit) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W ∈ S, sectorWeight W c ≠ 0 → δ ≤ ‖sectorWeight W c‖ := by
  have hP : IsCompact (NativeImage S ∩ PresentPayload c) :=
    hK.inter_right (presentPayload_isClosed c)
  have hcont : Continuous (fun y : Payload => ‖y.2.2.1 c‖) := by fun_prop
  have hpos : ∀ y ∈ NativeImage S ∩ PresentPayload c, 0 < ‖y.2.2.1 c‖ := by
    rintro y ⟨⟨W,hW,rfl⟩,ht⟩
    change 0 < ‖sectorWeight W c‖
    exact norm_pos_iff.mpr ((conditional_trace_four_iff W (hS hW) c).mp ht)
  obtain ⟨δ,hδ,hbound⟩ := hP.exists_forall_le' hcont.continuousOn hpos
  refine ⟨δ,hδ,fun W hW hn => ?_⟩
  exact hbound (nativeReadout W)
    ⟨⟨W,hW,rfl⟩,(conditional_trace_four_iff W (hS hW) c).mpr hn⟩

/-- One positive margin works for BOTH flags. No nonempty selected-set or
nonempty present-stratum hypothesis occurs. -/
theorem compact_nativeImage_uniform_margin (S : Set M) (hS : S ⊆ MatrixImage)
    (hK : IsCompact (NativeImage S)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W ∈ S, ∀ c : Qubit,
      sectorWeight W c ≠ 0 → δ ≤ ‖sectorWeight W c‖ := by
  obtain ⟨δ₀,h₀,b₀⟩ := compact_nativeImage_positive_margin S hS hK 0
  obtain ⟨δ₁,h₁,b₁⟩ := compact_nativeImage_positive_margin S hS hK 1
  refine ⟨min δ₀ δ₁,lt_min h₀ h₁,?_⟩
  intro W hW c hn
  fin_cases c
  · exact (min_le_left _ _).trans (b₀ W hW hn)
  · exact (min_le_right _ _).trans (b₁ W hW hn)

/-- A useful weaker presentation of the hypothesis, in this precise finite
product norm/topology. This is still a NECESSITY implication. -/
theorem closed_bounded_nativeImage_uniform_margin (S : Set M)
    (hS : S ⊆ MatrixImage) (hc : IsClosed (NativeImage S))
    (hb : Bornology.IsBounded (NativeImage S)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ W ∈ S, ∀ c : Qubit,
      sectorWeight W c ≠ 0 → δ ≤ ‖sectorWeight W c‖ :=
  compact_nativeImage_uniform_margin S hS
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc,hb⟩)

/-- Quantified over arbitrary filters and all selected matrix-convergent
families. A margin forbids present-to-absent approach inside S: eventual
absence is DERIVED, not supplied. No convergence of nativeReadout is assumed.
The endpoint is an actual native zero, not a retained branch extension. -/
theorem absent_limit_eventually_absent {I : Type*} {l : Filter I}
    (S : Set M) (c : Qubit) (δ : ℝ) (hδ : 0 < δ)
    (hmargin : ∀ W ∈ S, sectorWeight W c ≠ 0 → δ ≤ ‖sectorWeight W c‖)
    (u : I → M) (huS : ∀ᶠ i in l, u i ∈ S) (W : M)
    (hu : Tendsto u l (𝓝 W)) (hz : sectorWeight W c = 0) :
    ∀ᶠ i in l, sectorWeight (u i) c = 0 ∧ conditionalComb (u i) c = 0 := by
  have hcont : Continuous (fun X : M => ‖sectorWeight X c‖) :=
    ((continuous_apply c).comp sectorWeight_continuous).norm
  have ht : Tendsto (fun i => ‖sectorWeight (u i) c‖) l (𝓝 0) := by
    simpa only [hz,norm_zero] using (hcont.tendsto W).comp hu
  have he : ∀ᶠ i in l, ‖sectorWeight (u i) c‖ < δ := (tendsto_order.mp ht).2 δ hδ
  filter_upwards [huS,he] with i hi hlt
  have hi0 : sectorWeight (u i) c = 0 := by
    by_contra hn
    exact (not_le_of_gt hlt) (hmargin (u i) hi hn)
  exact ⟨hi0,conditionalComb_zero_weight (u i) c hi0⟩

theorem compact_nativeImage_absent_continuation {I : Type*} {l : Filter I}
    (S : Set M) (hS : S ⊆ MatrixImage) (hK : IsCompact (NativeImage S))
    (u : I → M) (huS : ∀ᶠ i in l, u i ∈ S) (W : M)
    (hu : Tendsto u l (𝓝 W)) (c : Qubit) (hz : sectorWeight W c = 0) :
    ∀ᶠ i in l, sectorWeight (u i) c = 0 ∧ conditionalComb (u i) c = 0 := by
  obtain ⟨δ,hδ,hmargin⟩ := compact_nativeImage_positive_margin S hS hK c
  exact absent_limit_eventually_absent S c δ hδ hmargin u huS W hu hz

/-- Control: the empty selected family has a compact native graph. -/
theorem empty_nativeImage : NativeImage (∅ : Set M) = ∅ := by
  simp [NativeImage]

theorem empty_nativeImage_isCompact : IsCompact (NativeImage (∅ : Set M)) := by
  rw [empty_nativeImage]
  exact isCompact_empty

/-- Independently populated nonempty examples, retaining zero-sector
endpoints, for EVERY normalized complex target and either pure flag. -/
theorem sector_singleton_examples (ψ : Qubit → ℂ) (hψ : Normalized ψ) (c : Qubit) :
    let W := switch ψ (sectorDensity c).matrix
    ({W} : Set M) ⊆ MatrixImage ∧
      (NativeImage {W}).Nonempty ∧ IsCompact (NativeImage {W}) ∧
      sectorWeight W c = 1 ∧
      (∀ d : Qubit, d ≠ c → sectorWeight W d = 0 ∧ conditionalComb W d = 0) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro W hW
    rcases Set.mem_singleton_iff.mp hW with rfl
    exact switch_mem_matrixImage ψ hψ (sectorDensity c)
  · exact ⟨nativeReadout (switch ψ (sectorDensity c).matrix),
      switch ψ (sectorDensity c).matrix,Set.mem_singleton _,rfl⟩
  · simpa only [NativeImage,Set.image_singleton] using
      (isCompact_singleton : IsCompact ({nativeReadout (switch ψ (sectorDensity c).matrix)} : Set Payload))
  · rw [sectorWeight_switch ψ hψ]
    simp [sectorDensity_entry]
  · intro d hd
    have hz : sectorWeight (switch ψ (sectorDensity c).matrix) d = 0 := by
      rw [sectorWeight_switch ψ hψ]
      simp [sectorDensity_entry,hd]
    exact ⟨hz,conditionalComb_zero_weight _ d hz⟩

/-- Compactness also forces compactness of the actual selected matrix set,
since W is retained as the first native coordinate. -/
theorem compact_nativeImage_base (S : Set M) (hK : IsCompact (NativeImage S)) :
    IsCompact S := by
  have h : Prod.fst '' NativeImage S = S := by
    ext W
    constructor
    · rintro ⟨y,⟨X,hX,rfl⟩,rfl⟩
      exact hX
    · intro hW
      exact ⟨nativeReadout W,⟨W,hW,rfl⟩,rfl⟩
  rw [← h]
  exact hK.image continuous_fst

/-- Original positive nominal payloads use EXACTLY the native parents. This
is an equality of readouts, not a weighted-return substitute. -/
theorem originalPayload_eq_nativeReadout (d : Parents.Data) :
    originalPayload d = nativeReadout d.matrix := by
  change (d.matrix,d.control.matrix,sectorWeight d.matrix,conditionalComb d.matrix) =
    (d.matrix,controlReadout d.matrix,sectorWeight d.matrix,conditionalComb d.matrix)
  rw [show controlReadout d.matrix = d.control.matrix from
    controlReadout_switch d.target d.normalized d.control.matrix]

/-- The counterexample's exact controls are diagonal(t,1-t), with t=e/2.
They are the existing actual regularizations, not a new rational surrogate. -/
theorem regularized_boundary_diagonal (e : ℝ) :
    regularize (sectorDensity 1).matrix e =
      Matrix.diagonal (fun c : Qubit => if c = 0 then ((e/2 : ℝ) : ℂ) else 1-((e/2 : ℝ) : ℂ)) := by
  ext c d
  fin_cases c <;> fin_cases d <;>
    simp [regularize,halfMatrix,sectorDensity_entry,Matrix.diagonal_apply,
      Complex.real_smul] <;> ring

/-- Explicit full-payload limit witnessing nonclosedness on the broad native
carrier. All approximants have genuine original Parents.Data. Their limit is
the retained branch extension over an actual zero-sector matrix and hence is
NOT the native endpoint. This does not identify a Stage-2 admissible path. -/
theorem broad_nativeImage_not_isClosed (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    ¬ IsClosed (NativeImage MatrixImage) := by
  intro hc
  let ρ := (sectorDensity 1).matrix
  have hρ : ρ ∈ Controls := sector_control_mem 1
  have ht := approximant_payload_tendsto ψ hψ ρ hρ
  have he : ∀ᶠ n in atTop,
      originalPayload (approximant ψ hψ ρ hρ n) ∈ NativeImage MatrixImage := by
    apply Eventually.of_forall
    intro n
    rw [originalPayload_eq_nativeReadout]
    exact ⟨(approximant ψ hψ ρ hρ n).matrix,
      switch_mem_matrixImage ψ hψ (approximant ψ hψ ρ hρ n).control,rfl⟩
  have hm := hc.mem_of_tendsto ht he
  have hn := (nativeImage_mem_iff MatrixImage (completeReadout (switch ψ ρ))).mp hm
  have hq := congrArg (fun y : Payload => y.2.2.2 0) hn.2
  exact concrete_boundary_control ψ hψ hq

/-- Existing exact regularizations are genuine PSD trace-one controls with
positive sectors and converge to the admitted zero-sector endpoint. This
turns the necessity theorem into a counterexample on the BROAD native carrier.
Every normalized complex target works; Stage-2 admissibility remains open. -/
theorem broad_nativeImage_not_isCompact (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    ¬ IsCompact (NativeImage MatrixImage) := by
  intro hK
  let ρ := (sectorDensity 1).matrix
  have hρ : ρ ∈ Controls := sector_control_mem 1
  let u : ℕ → M := fun n => (approximant ψ hψ ρ hρ n).matrix
  have huS : ∀ᶠ n in atTop, u n ∈ MatrixImage := Eventually.of_forall fun n =>
    switch_mem_matrixImage ψ hψ (approximant ψ hψ ρ hρ n).control
  have hu : Tendsto u atTop (𝓝 (switch ψ ρ)) := approximant_matrix_tendsto ψ hψ ρ hρ
  have hz : sectorWeight (switch ψ ρ) 0 = 0 := by
    rw [sectorWeight_switch ψ hψ]
    simp [ρ,sectorDensity_entry]
  have he := compact_nativeImage_absent_continuation MatrixImage (fun _ h => h)
    hK u huS (switch ψ ρ) hu 0 hz
  obtain ⟨n,hn⟩ := he.exists
  have hp : sectorWeight (u n) 0 ≠ 0 := by
    change sectorWeight (switch ψ (approximant ψ hψ ρ hρ n).control.matrix) 0 ≠ 0
    rw [sectorWeight_switch ψ hψ]
    exact (approximant ψ hψ ρ hρ n).nonzero 0
  exact hp hn.1

/-- The zero convention agrees algebraically with inv_zero and zero_smul on
the ENTIRE ambient matrix space. Continuity of inverse at zero is not claimed. -/
theorem conditionalComb_eq_inv_smul (W : M) (c : Qubit) :
    conditionalComb W c = (sectorWeight W c)⁻¹ • sectorBlock W c := by
  by_cases hz : sectorWeight W c = 0 <;> simp [conditionalComb,hz]

/-- The gap supplies the missing zero-case continuity. At a nonzero mass,
ordinary inverse continuity suffices. At a zero mass, the previous arbitrary
filter lemma, instantiated with the within-S neighborhood filter and identity
family, forces the conditional matrix to be locally exactly zero within S.
Neither native continuity nor native compactness is supplied as a hypothesis. -/
theorem conditionalComb_sector_continuousOn_of_margin (S : Set M) (c : Qubit)
    (δ : ℝ) (hδ : 0 < δ)
    (hmargin : ∀ W ∈ S, sectorWeight W c ≠ 0 → δ ≤ ‖sectorWeight W c‖) :
    ContinuousOn (fun W : M => conditionalComb W c) S := by
  intro W hW
  by_cases hz : sectorWeight W c = 0
  · have he : ∀ᶠ X in 𝓝[S] W,
        sectorWeight X c = 0 ∧ conditionalComb X c = 0 :=
      absent_limit_eventually_absent S c δ hδ hmargin (fun X : M => X)
        self_mem_nhdsWithin W continuousWithinAt_id hz
    have hconst : ContinuousWithinAt (fun _ : M => (0 : M)) S W := continuousWithinAt_const
    exact hconst.congr_of_eventuallyEq (he.mono (fun _ h => h.2))
      (conditionalComb_zero_weight W c hz)
  · have hm : ContinuousAt (fun X : M => sectorWeight X c) W :=
      ((continuous_apply c).comp sectorWeight_continuous).continuousAt
    have hi : ContinuousAt (fun X : M => (sectorWeight X c)⁻¹) W := hm.inv₀ hz
    have hc : ContinuousWithinAt
        (fun X : M => (sectorWeight X c)⁻¹ • sectorBlock X c) S W :=
      (hi.smul (sectorBlock_continuous c).continuousAt).continuousWithinAt
    exact hc.congr (fun X _ => conditionalComb_eq_inv_smul X c)
      (conditionalComb_eq_inv_smul W c)

/-- FULL unchanged native readout, including both parent coordinates. This
lemma is valid for arbitrary ambient selected sets; actual-carrier membership
is needed by the necessity direction of the final criterion, not this proof. -/
theorem nativeReadout_continuousOn_of_margin (S : Set M) (δ : ℝ) (hδ : 0 < δ)
    (hmargin : ∀ W ∈ S, ∀ c : Qubit,
      sectorWeight W c ≠ 0 → δ ≤ ‖sectorWeight W c‖) :
    ContinuousOn nativeReadout S := by
  have hq : ContinuousOn conditionalComb S := by
    apply continuousOn_pi.mpr
    intro c
    exact conditionalComb_sector_continuousOn_of_margin S c δ hδ
      (fun W hW => hmargin W hW c)
  exact continuous_id.continuousOn.prodMk (controlReadout_continuous.continuousOn.prodMk
    (sectorWeight_continuous.continuousOn.prodMk hq))

/-- Sufficiency: the actual complete native graph is a continuous image of
the supplied compact selected base. Exact zero masses are still permitted. -/
theorem compact_nativeImage_of_margin (S : Set M) (hcompact : IsCompact S)
    (δ : ℝ) (hδ : 0 < δ)
    (hmargin : ∀ W ∈ S, ∀ c : Qubit,
      sectorWeight W c ≠ 0 → δ ≤ ‖sectorWeight W c‖) :
    IsCompact (NativeImage S) :=
  hcompact.image_of_continuousOn (nativeReadout_continuousOn_of_margin S δ hδ hmargin)

/-- Exact compactness criterion on EVERY actual native selected family.
This characterizes, rather than assumes or manufactures, the unpaid Stage-2
applicability condition. No positivity floor is imposed on absent sectors. -/
theorem nativeImage_isCompact_iff (S : Set M) (hS : S ⊆ MatrixImage) :
    IsCompact (NativeImage S) ↔ IsCompact S ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ W ∈ S, ∀ c : Qubit,
        sectorWeight W c ≠ 0 → δ ≤ ‖sectorWeight W c‖ := by
  constructor
  · intro hK
    exact ⟨compact_nativeImage_base S hK,compact_nativeImage_uniform_margin S hS hK⟩
  · rintro ⟨hcompact,δ,hδ,hmargin⟩
    exact compact_nativeImage_of_margin S hcompact δ hδ hmargin

end SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity
namespace SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity

#check NativeImage
#check nativeImage_mem_iff
#check conditional_trace
#check conditional_trace_four_iff
#check conditional_trace_zero_iff
#check PresentPayload
#check presentPayload_isClosed
#check compact_nativeImage_positive_margin
#check compact_nativeImage_uniform_margin
#check closed_bounded_nativeImage_uniform_margin
#check absent_limit_eventually_absent
#check compact_nativeImage_absent_continuation
#check empty_nativeImage
#check empty_nativeImage_isCompact
#check sector_singleton_examples
#check compact_nativeImage_base
#check originalPayload_eq_nativeReadout
#check regularized_boundary_diagonal
#check broad_nativeImage_not_isClosed
#check broad_nativeImage_not_isCompact
#check conditionalComb_eq_inv_smul
#check conditionalComb_sector_continuousOn_of_margin
#check nativeReadout_continuousOn_of_margin
#check compact_nativeImage_of_margin
#check nativeImage_isCompact_iff

#print axioms NativeImage
#print axioms nativeImage_mem_iff
#print axioms conditional_trace
#print axioms conditional_trace_four_iff
#print axioms conditional_trace_zero_iff
#print axioms PresentPayload
#print axioms presentPayload_isClosed
#print axioms compact_nativeImage_positive_margin
#print axioms compact_nativeImage_uniform_margin
#print axioms closed_bounded_nativeImage_uniform_margin
#print axioms absent_limit_eventually_absent
#print axioms compact_nativeImage_absent_continuation
#print axioms empty_nativeImage
#print axioms empty_nativeImage_isCompact
#print axioms sector_singleton_examples
#print axioms compact_nativeImage_base
#print axioms originalPayload_eq_nativeReadout
#print axioms regularized_boundary_diagonal
#print axioms broad_nativeImage_not_isClosed
#print axioms broad_nativeImage_not_isCompact
#print axioms conditionalComb_eq_inv_smul
#print axioms conditionalComb_sector_continuousOn_of_margin
#print axioms nativeReadout_continuousOn_of_margin
#print axioms compact_nativeImage_of_margin
#print axioms nativeImage_isCompact_iff

end SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity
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

namespace SixBirdsQGGR.Review.C1NativeBoundaryCriterionTypeEncoding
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

end SixBirdsQGGR.Review.C1NativeBoundaryCriterionTypeEncoding

-- P1753 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.C1NativeBoundaryCriterionTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.C1NativeBoundaryNecessity do
    throwError "P1753 unexpected main module {env.mainModule}"
  let schema := "P1753_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #["SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.C1NativeBoundaryCriterionTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.NativeImage, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.nativeImage_mem_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.conditional_trace, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.conditional_trace_four_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.conditional_trace_zero_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.PresentPayload, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.presentPayload_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.compact_nativeImage_positive_margin, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.compact_nativeImage_uniform_margin, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.closed_bounded_nativeImage_uniform_margin, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.absent_limit_eventually_absent, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.compact_nativeImage_absent_continuation, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.empty_nativeImage, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.empty_nativeImage_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.sector_singleton_examples, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.compact_nativeImage_base, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.originalPayload_eq_nativeReadout, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.regularized_boundary_diagonal, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.broad_nativeImage_not_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.broad_nativeImage_not_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.conditionalComb_eq_inv_smul, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.conditionalComb_sector_continuousOn_of_margin, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.nativeReadout_continuousOn_of_margin, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.compact_nativeImage_of_margin, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity.nativeImage_isCompact_iff, "THEOREM")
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
  logInfo m!"P1753_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1753_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1753_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1753_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1753_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1753 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1753_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1753_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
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
    throwError "P1753 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false true
    logInfo m!"P1753_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
  for n in privateScientific do
    let some info := env.checked.get.find? n | throwError "unchecked private scientific {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open private scientific {n}"
    let common ← fields env n info false true
    logInfo m!"P1753_PRIVATE:{(Json.mkObj (common ++ [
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
    logInfo m!"P1753_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1753_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1753_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1753_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1753_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1753_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1753_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1753_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1753_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1753_AUDIT:{(Json.mkObj [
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

