import SixBirdsQGGR.Completion.NativePartition
import SixBirdsQGGR.Completion.SphericalMetric

/-!
Use both original samplers with no thinning or relabelling.
Each equivalence in the comparison below is the identity on the
corresponding native carrier, by cases on the parameter.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace SixBirdsQGGR.Continuum.C2Spherical
open C2CausalFamilyOriginalReturn

section Static
open C2GlobalSphere C2KruskalExhaustion C2GlobalNativeSampling

def staticSampler (M : ℝ) (hM : 0 < M) : C2Sampler.Parameters where
  X := FullTarget
  loc := productDomain_open.locallyCompactSpace
  sigmaCompact := ⟨⟨targetStage, targetStage_compact, iUnion_targetStage⟩⟩
  ν := nativeMeasure M hM
  K := targetStage
  compact := targetStage_compact
  increasing := targetStage_monotone
  inhabited := carrier_nonempty
  cofinal := targetStage_cofinal
  ε := C2GlobalNativeSampling.mesh M hM
  positive := mesh_pos M hM
  small := mesh_tendsto_zero M hM
  smallMass := by
    simp_rw [nativeMeasure_stage, ← mass_actual]
    exact squeeze_zero (fun n => mul_nonneg (mesh_pos M hM n).le (mass_nonneg M hM n))
      (mesh_mass_le M hM) tendsto_one_div_add_atTop_nhds_zero_nat
  q := raw M hM
  close := raw_close M hM

end Static

section Incoming
open C2EvaporatingNativeVolume C2EvaporatingNativeSampling

def incomingSampler : C2Sampler.Parameters where
  X := C2EvaporatingNativeSampling.Physical
  loc := C2EvaporatingConformalEnd.physicalDomain_open.locallyCompactSpace
  sigmaCompact := ⟨⟨targetStage, targetStage_compact, iUnion_targetStage⟩⟩
  ν := physicalVolume
  K := targetStage
  compact := targetStage_compact
  increasing := targetStage_monotone
  inhabited := carrier_nonempty
  cofinal := targetStage_cofinal
  ε := C2EvaporatingNativeSampling.mesh
  positive := mesh_pos
  small := mesh_tendsto_zero
  smallMass := by
    simp_rw [← mass_actual]
    exact mesh_mass_tendsto_zero
  q := raw
  close := raw_close

end Incoming

def sampler : Parameter → C2Sampler.Parameters
  | .kruskal M hM => staticSampler M hM
  | .evaporating _ _ _ _ => incomingSampler

/-- All labels, including the zero weight labels, and their original causal
embeddings are retained. The time-dependent order uses the actual parameter
even though the volume in these coordinates is independent of it. -/
def Agreement (p : Parameter) : Prop :=
  ∃ e : C2Sampler.Attached (sampler p) ≃ᵐ Event (member p),
    Isometry e ∧ (C2Sampler.nativeVolume (sampler p)).map e = targetMeasure (member p) ∧
    ∀ n : ℕ, C2Sampler.targetStage (sampler p) n = e ⁻¹' stage (member p) n ∧
      C2Sampler.mesh (sampler p) n = mesh (member p) n ∧
      ∃ l : C2Sampler.Sample (sampler p) n ≃ Label (member p) n,
        (∀ i, e (C2Sampler.site (sampler p) n i) = site (member p) n (l i) ∧
          C2Sampler.weight (sampler p) n i = weight (member p) n (l i)) ∧
        ∀ c : Context (member p), ∃ a : Label (member p) n ≃ OrderedLabel (member p) c n,
          ∃ b : Event (member p) ≃ OrderedEvent (member p) c,
            (∀ i, b (site (member p) n i) = finiteEmbedding (member p) c n (a i)) ∧
            ∀ i j, @LE.le _ (targetOrder (member p) c).toPreorder.toLE
                (b (e (C2Sampler.site (sampler p) n i))) (b (e (C2Sampler.site (sampler p) n j))) ↔
              @LE.le _ (finiteOrder (member p) c n).toPreorder.toLE (a (l i)) (a (l j))

theorem agreement (p : Parameter) : Agreement p := by
  cases p <;> refine ⟨MeasurableEquiv.refl _, isometry_id, Measure.map_id, fun n =>
    ⟨rfl, rfl, Equiv.refl _, fun _ => ⟨rfl, rfl⟩, fun c =>
      ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun i j => ?_⟩⟩⟩
  all_goals exact original_order_preserved_and_reflected _ c n i j

end SixBirdsQGGR.Continuum.C2Spherical
end
