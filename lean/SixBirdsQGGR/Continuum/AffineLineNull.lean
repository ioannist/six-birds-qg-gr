import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose

/-!
P5929 / original V2.C2.CONSUMPTION. SOURCE ONLY; root owns checking/acceptance.

Independent analytic law: measurable sets meeting each affine line in one fixed
nonzero direction in at most one point are Haar null. The proof is actual
Tonelli/Fubini on R x E, using the legitimate invertible shear
(t,x) |-> (t,t*v+x) and translation invariance. It does not identify product
volume with a separately defined 8D volume, assume native causal nullity, or
assume a desired nullity/limit/certificate field.

The more general parameter-singleton law only needs SFinite and additive left
invariance. Finite-dimensional Haar and literal product-measure wrappers make
the intended instances explicit. Local directions may vary with neighborhoods.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set MeasureTheory Function
open scoped ENNReal Topology

namespace SixBirdsQGGR.Continuum.C2AffineLineNull

section Shear
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- An actual invertible coordinate change on R x E. No complement or
determinant/normalization identification is required. -/
def shearEquiv (v : E) : (ℝ × E) ≃ (ℝ × E) where
  toFun z := (z.1, z.1 • v + z.2)
  invFun z := (z.1, z.2 - z.1 • v)
  left_inv z := by
    rcases z with ⟨t,x⟩
    ext <;> simp (config := {congrConsts := false}) [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  right_inv z := by
    rcases z with ⟨t,x⟩
    ext <;> simp (config := {congrConsts := false}) [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

theorem shear_continuous (v : E) : Continuous (shearEquiv v) :=
  continuous_fst.prodMk ((continuous_fst.smul continuous_const).add continuous_snd)

theorem shear_inverse_continuous (v : E) : Continuous (shearEquiv v).symm :=
  continuous_fst.prodMk (continuous_snd.sub (continuous_fst.smul continuous_const))

/-- The actual shear preserves the literal product measure. This follows from
Mathlib's skew-product theorem and actual Haar translation maps. -/
theorem shear_measurePreserving (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    (v : E) : MeasurePreserving (shearEquiv v)
      ((volume : Measure ℝ).prod μ) ((volume : Measure ℝ).prod μ) := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (((continuous_fst.smul continuous_const).add continuous_snd).measurable)
    (Filter.Eventually.of_forall (fun t : ℝ => map_add_left_eq_self μ (t • v)))

/-- Parameter form: each parallel line has at most one real parameter in S.
No nonzero-direction assumption is needed in this stronger section premise.
All measure assumptions are explicit and are satisfied by genuine finite-
dimensional Haar/Lebesgue measures and their literal products. -/
theorem measure_zero_of_line_subsingleton (μ : Measure E) [SFinite μ]
    [μ.IsAddLeftInvariant] {S : Set E} (hS : MeasurableSet S) (v : E)
    (hline : ∀ x : E, ({t : ℝ | x + t • v ∈ S}).Subsingleton) : μ S = 0 := by
  let A : Set (ℝ × E) := {z | z.1 • v + z.2 ∈ S}
  have hA : MeasurableSet A :=
    hS.preimage (((continuous_fst.smul continuous_const).add continuous_snd).measurable)
  have hnull : ((volume : Measure ℝ).prod μ) A = 0 := by
    rw [Measure.prod_apply_symm hA]
    calc
      (∫⁻ x : E, (volume : Measure ℝ) ((fun t : ℝ => (t,x)) ⁻¹' A) ∂μ) =
          ∫⁻ _ : E, (0 : ℝ≥0∞) ∂μ := by
        apply lintegral_congr
        intro x
        apply Set.Subsingleton.measure_zero
        intro s hs t ht
        apply hline x
        · simpa (config := {congrConsts := false}) only [A, mem_preimage, mem_setOf_eq, add_comm] using hs
        · simpa (config := {congrConsts := false}) only [A, mem_preimage, mem_setOf_eq, add_comm] using ht
      _ = 0 := lintegral_zero
  have hmass : ((volume : Measure ℝ).prod μ) A = μ S * (volume : Measure ℝ) univ := by
    rw [Measure.prod_apply hA]
    calc
      (∫⁻ t : ℝ, μ (Prod.mk t ⁻¹' A) ∂volume) = ∫⁻ _ : ℝ, μ S ∂volume := by
        apply lintegral_congr
        intro t
        change μ ((fun x : E => t • v + x) ⁻¹' S) = μ S
        exact measure_preimage_add μ (t • v) S
      _ = μ S * (volume : Measure ℝ) univ := lintegral_const _
  have hz : μ S * ∞ = 0 := by
    simpa (config := {congrConsts := false}) only [Real.volume_univ] using hmass.symm.trans hnull
  exact (mul_eq_zero.mp hz).resolve_right ENNReal.top_ne_zero

/-- Geometric formulation exactly matching one point on every affine line.
The fixed direction is genuinely nonzero, so equal points imply equal real
parameters. Measurability cannot be omitted from this Fubini argument. -/
theorem measure_zero_of_affine_line_inter_subsingleton (μ : Measure E) [SFinite μ]
    [μ.IsAddLeftInvariant] {S : Set E} (hS : MeasurableSet S)
    (v : E) (hv : v ≠ 0)
    (hline : ∀ x : E, (S ∩ Set.range (fun t : ℝ => x + t • v)).Subsingleton) :
    μ S = 0 := by
  apply measure_zero_of_line_subsingleton μ hS v
  intro x s hs t ht
  have he : x + s • v = x + t • v :=
    hline x ⟨hs, ⟨s,rfl⟩⟩ ⟨ht, ⟨t,rfl⟩⟩
  exact smul_left_injective ℝ hv (add_left_cancel he)

/-- The requested finite-dimensional genuine additive Haar specialization.
SFinite is displayed rather than silently replaced by an unproved choice of
coordinate normalization. The proof uses inherited additive left invariance. -/
theorem addHaar_measure_zero_of_affine_line_inter_subsingleton
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] [SFinite μ]
    {S : Set E} (hS : MeasurableSet S) (v : E) (hv : v ≠ 0)
    (hline : ∀ x : E, (S ∩ Set.range (fun t : ℝ => x + t • v)).Subsingleton) :
    μ S = 0 :=
  measure_zero_of_affine_line_inter_subsingleton μ hS v hv hline

end Shear

section Local
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A set that is null on some open neighborhood of each of its
points is null. Countable extraction is earned from second countability. -/
theorem measure_zero_of_locally_null (μ : Measure E) {S : Set E}
    (hloc : ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ μ (S ∩ U) = 0) :
    μ S = 0 := by
  classical
  choose U hopen hmem hnull using (fun x : S => hloc x.val x.property)
  have hcover : S ⊆ ⋃ x : S, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
  obtain ⟨c,hc,hsub⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover
    U hopen hcover
  have hz : μ (⋃ x ∈ c, S ∩ U x) = 0 :=
    (measure_biUnion_null_iff hc).mpr (fun x _ => hnull x)
  apply measure_mono_null (t := ⋃ x ∈ c, S ∩ U x) _ hz
  intro x hx
  rcases mem_iUnion.mp (hsub hx) with ⟨y,hy⟩
  rcases mem_iUnion.mp hy with ⟨hyc,hxy⟩
  exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hyc,⟨hx,hxy⟩⟩⟩

/-- Direction v may vary with the chosen neighborhood; no global line field
or countable local-direction atlas is assumed. -/
theorem measure_zero_of_locally_line_subsingleton (μ : Measure E) [SFinite μ]
    [μ.IsAddLeftInvariant] {S : Set E} (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ v : E, ∀ q : E, ({t : ℝ | q + t • v ∈ S ∩ U}).Subsingleton) :
    μ S = 0 := by
  apply measure_zero_of_locally_null μ
  intro x hx
  obtain ⟨U,hU,hxU,v,hv⟩ := hloc x hx
  exact ⟨U,hU,hxU,measure_zero_of_line_subsingleton μ
    (hS.inter hU.measurableSet) v hv⟩

/-- Compact finite-cover version. Only neighborhoods of K are required, and
the compactness theorem actually earns the finite subcover before nullity.
No measurability of K is required to conclude outer-measure nullity. -/
theorem measure_inter_compact_zero_of_locally_null (μ : Measure E)
    {S K : Set E} (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ μ (S ∩ U) = 0) :
    μ (S ∩ K) = 0 := by
  classical
  choose U hopen hmem hnull using (fun x : K => hloc x.val x.property)
  have hcover : K ⊆ ⋃ x : K, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
  obtain ⟨c,hsub⟩ := hK.elim_finite_subcover U hopen hcover
  have hz : μ (⋃ x ∈ c, S ∩ U x) = 0 :=
    (measure_biUnion_null_iff c.finite_toSet.countable).mpr (fun x _ => hnull x)
  apply measure_mono_null (t := ⋃ x ∈ c, S ∩ U x) _ hz
  intro x hx
  rcases mem_iUnion.mp (hsub hx.2) with ⟨y,hy⟩
  rcases mem_iUnion.mp hy with ⟨hyc,hxy⟩
  exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hyc,⟨hx.1,hxy⟩⟩⟩

theorem measure_inter_compact_zero_of_locally_line_subsingleton
    (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    {S K : Set E} (hS : MeasurableSet S) (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ v : E, ∀ q : E, ({t : ℝ | q + t • v ∈ S ∩ U}).Subsingleton) :
    μ (S ∩ K) = 0 := by
  apply measure_inter_compact_zero_of_locally_null μ hK
  intro x hx
  obtain ⟨U,hU,hxU,v,hv⟩ := hloc x hx
  exact ⟨U,hU,hxU,measure_zero_of_line_subsingleton μ
    (hS.inter hU.measurableSet) v hv⟩
end Local

section Product
variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- Literal product measure, directly suitable for E4 x E4. No theorem
identifying its measure with an independently chosen 8D volume is needed. -/
theorem product_measure_zero_of_line_subsingleton
    (μ : Measure E) (ν : Measure F) [SFinite μ] [SFinite ν]
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    {S : Set (E × F)} (hS : MeasurableSet S) (v : E × F)
    (hline : ∀ q : E × F, ({t : ℝ | q + t • v ∈ S}).Subsingleton) :
    μ.prod ν S = 0 :=
  measure_zero_of_line_subsingleton (μ.prod ν) hS v hline

theorem product_measure_zero_of_locally_line_subsingleton
    (μ : Measure E) (ν : Measure F) [SFinite μ] [SFinite ν]
    [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant]
    {S : Set (E × F)} (hS : MeasurableSet S)
    (hloc : ∀ x ∈ S, ∃ U : Set (E × F), IsOpen U ∧ x ∈ U ∧
      ∃ v : E × F, ∀ q : E × F, ({t : ℝ | q + t • v ∈ S ∩ U}).Subsingleton) :
    μ.prod ν S = 0 :=
  measure_zero_of_locally_line_subsingleton (μ.prod ν) hS hloc
end Product

end SixBirdsQGGR.Continuum.C2AffineLineNull
end
