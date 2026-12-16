import SixBirdsQGGR.Process.C1NativeBoundaryNecessity
import SixBirdsQGGR.Operational.NominalParentRetention

/-! P2903 SOURCE ONLY. Actual native nominal preparation coverage pays the
previous finite MatrixImage-to-operational-family gap. The missing branch is
an actual flag-postselected quantum parent with the original zero convention.
No arbitrary Stage-2 embedding/analytic-payload coverage or global C1 negative
is assumed or claimed. Root owns all typing and axiom/generated-name checks. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise Topology NNReal
open Filter Set

namespace SixBirdsQGGR.Process.C1ActualNominalBoundary
open SixBirdsQGGR.Process.C1FiniteFamily
open SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion
open SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow
open SixBirdsQGGR.Process.C1FiniteFamily.NativeFixedLawTower
open SixBirdsQGGR.Process.C1FiniteFamily.NativeBoundaryNecessity
open SixBirdsQGGR.Operational.Experiments

/-- Actual canonical preparations in the native physical continuation state
space; this is not a definition by the represented matrix image. -/
def OperationalNativeImage : Set Payload :=
  Set.range (fun n : Physical.Nominal.Carrier => nativeReadout (Physical.matrix n.val))

/-- Every actual native nominal preparation is in the represented matrix image,
from the actual preparation/representation square. -/
theorem operational_matrix_mem (n : Physical.Nominal.Carrier) : Physical.matrix n.val ∈ MatrixImage := by
  rw [← Physical.Nominal.source_matrix n]
  change switch (Physical.Nominal.source n).target (Physical.Nominal.source n).control.matrix ∈ MatrixImage
  exact switch_mem_matrixImage _ (Physical.Nominal.source n).normalized _

/-- Reverse coverage is constructive: raw PSD/trace input is turned into an
actual density, then the canonical native preparation constructor is applied.
No physical state is defined by accepting a target matrix as a record field. -/
theorem matrixImage_operationally_covered (W : M) (hW : W ∈ MatrixImage) :
    ∃ n : Physical.Nominal.Carrier, Physical.matrix n.val = W := by
  obtain ⟨⟨psi,rho⟩,⟨hpsi,hrho⟩,rfl⟩ := hW
  refine ⟨Physical.Nominal.realize psi hpsi (densityOf rho hrho),?_⟩
  exact Physical.Nominal.realize_matrix psi hpsi (densityOf rho hrho)

/-- This equality is proved from two actual operational coverage maps. -/
theorem operational_native_image_eq : OperationalNativeImage = NativeImage MatrixImage := by
  ext y
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨Physical.matrix n.val,operational_matrix_mem n,rfl⟩
  · rintro ⟨W,hW,rfl⟩
    obtain ⟨n,hn⟩ := matrixImage_operationally_covered W hW
    exact ⟨n,congrArg nativeReadout hn⟩

/-- The payload's two parent coordinates are actual calibrated operational
geometry probabilities and flag-conditioned native quantum readouts. -/
theorem operational_parent_identification (n : Physical.Nominal.Carrier) :
    (∀ c, (nativeReadout (Physical.matrix n.val)).2.2.1 c = (Physical.Nominal.geometry n c : ℂ)) ∧
    (nativeReadout (Physical.matrix n.val)).2.2.2 = Physical.Nominal.quantumMatrix n := by
  exact ⟨fun c => (Physical.Nominal.geometry_return n c).symm,rfl⟩

/-- Every approximant is a real positive native nominal preparation with the
same represented parent sections/readouts; no actual membership is assumed. -/
def actualPositive (psi : Qubit → ℂ) (hpsi : Normalized psi) (n : ℕ) : Physical.Nominal.PositiveCarrier :=
  Physical.Nominal.positiveRealize (approximant psi hpsi (sectorDensity 1).matrix (sector_control_mem 1) n)

def actualEndpoint (psi : Qubit → ℂ) (hpsi : Normalized psi) : Physical.Nominal.Carrier :=
  Physical.Nominal.realize psi hpsi (sectorDensity 1)

abbrev actualMatrix (psi : Qubit → ℂ) (hpsi : Normalized psi) (n : ℕ) : M :=
  Physical.matrix (actualPositive psi hpsi n).val.val

abbrev endpointMatrix (psi : Qubit → ℂ) (hpsi : Normalized psi) : M :=
  Physical.matrix (actualEndpoint psi hpsi).val

theorem actual_matrix_dictionary (psi : Qubit → ℂ) (hpsi : Normalized psi) (n : ℕ) :
    actualMatrix psi hpsi n =
      (approximant psi hpsi (sectorDensity 1).matrix (sector_control_mem 1) n).matrix :=
  Physical.Nominal.realize_matrix _ _ _

theorem endpoint_matrix_dictionary (psi : Qubit → ℂ) (hpsi : Normalized psi) :
    endpointMatrix psi hpsi = switch psi (sectorDensity 1).matrix :=
  Physical.Nominal.realize_matrix _ _ _

theorem actual_positive_parent_return (psi : Qubit → ℂ) (hpsi : Normalized psi) (n : ℕ) :
    Physical.Nominal.positiveRepresent (actualPositive psi hpsi n) =
      (approximant psi hpsi (sectorDensity 1).matrix (sector_control_mem 1) n).point :=
  Physical.Nominal.positive_realize_return _

theorem actual_matrices_tendsto (psi : Qubit → ℂ) (hpsi : Normalized psi) :
    Tendsto (actualMatrix psi hpsi) atTop (𝓝 (endpointMatrix psi hpsi)) := by
  have hseq : actualMatrix psi hpsi = (fun n =>
      (approximant psi hpsi (sectorDensity 1).matrix (sector_control_mem 1) n).matrix) :=
    funext (actual_matrix_dictionary psi hpsi)
  rw [hseq,endpoint_matrix_dictionary]
  exact approximant_matrix_tendsto psi hpsi (sectorDensity 1).matrix (sector_control_mem 1)

theorem actual_mass_formula (psi : Qubit → ℂ) (hpsi : Normalized psi) (n : ℕ) :
    sectorWeight (actualMatrix psi hpsi n) 0 = ((epsilon n / 2 : ℝ) : ℂ) := by
  rw [actual_matrix_dictionary,approximant_matrix,sectorWeight_switch psi hpsi,
    regularized_boundary_diagonal]
  simp only [Matrix.diagonal_apply_eq,ite_true]

theorem actual_mass_nonzero (psi : Qubit → ℂ) (hpsi : Normalized psi) (n : ℕ) :
    sectorWeight (actualMatrix psi hpsi n) 0 ≠ 0 := by
  rw [actual_matrix_dictionary,approximant_matrix,sectorWeight_switch psi hpsi]
  exact (approximant psi hpsi (sectorDensity 1).matrix (sector_control_mem 1) n).nonzero 0

theorem actual_quantum_constant (psi : Qubit → ℂ) (hpsi : Normalized psi) (n : ℕ) :
    Physical.Nominal.quantumMatrix (actualPositive psi hpsi n).val 0 = branch psi 0 := by
  change conditionalComb (actualMatrix psi hpsi n) 0 = _
  rw [actual_matrix_dictionary]
  exact conditionalComb_switch_nonzero psi hpsi _ 0
    ((approximant psi hpsi (sectorDensity 1).matrix (sector_control_mem 1) n).nonzero 0)

theorem endpoint_mass_zero (psi : Qubit → ℂ) (hpsi : Normalized psi) :
    sectorWeight (endpointMatrix psi hpsi) 0 = 0 := by
  rw [endpoint_matrix_dictionary,sectorWeight_switch psi hpsi]
  simp [sectorDensity_entry]

theorem endpoint_quantum_zero (psi : Qubit → ℂ) (hpsi : Normalized psi) :
    Physical.Nominal.quantumMatrix (actualEndpoint psi hpsi) 0 = 0 :=
  conditionalComb_zero_weight _ 0 (endpoint_mass_zero psi hpsi)

theorem actual_geometry_formula (psi : Qubit → ℂ) (hpsi : Normalized psi) (n : ℕ) :
    (Physical.Nominal.geometry (actualPositive psi hpsi n).val 0 : ℂ) =
      ((epsilon n / 2 : ℝ) : ℂ) :=
  (Physical.Nominal.geometry_return _ 0).trans (actual_mass_formula psi hpsi n)

theorem actual_mass_tendsto_zero (psi : Qubit → ℂ) (hpsi : Normalized psi) :
    Tendsto (fun n => sectorWeight (actualMatrix psi hpsi n) 0) atTop (𝓝 (0 : ℂ)) := by
  have ht := (((continuous_apply 0).comp sectorWeight_continuous).tendsto
    (endpointMatrix psi hpsi)).comp (actual_matrices_tendsto psi hpsi)
  simpa only [Function.comp_def,endpoint_mass_zero] using ht

/-- Actual native quantum matrices have trace four for every approximant and
zero at the actual absent-sector endpoint. This is an observable finite parent
coordinate, not merely a jump in a latent parameter or an arbitrary witness. -/
theorem actual_conditional_trace_jump (psi : Qubit → ℂ) (hpsi : Normalized psi) :
    (∀ n, Matrix.trace (Physical.Nominal.quantumMatrix (actualPositive psi hpsi n).val 0) = 4) ∧
    Matrix.trace (Physical.Nominal.quantumMatrix (actualEndpoint psi hpsi) 0) = 0 := by
  constructor
  · intro n
    rw [actual_quantum_constant]
    exact branch_trace psi hpsi 0
  · rw [endpoint_quantum_zero,Matrix.trace_zero]

/-- The jump is seen by the actual native calibrated quantum probability
table, using its proved finite tomographic faithfulness. -/
theorem actual_quantum_table_jump (psi : Qubit → ℂ) (hpsi : Normalized psi) (n : ℕ) :
    Physical.Nominal.quantum (actualPositive psi hpsi n).val ≠
      Physical.Nominal.quantum (actualEndpoint psi hpsi) := by
  intro he
  have hm := (Physical.Nominal.quantum_eq_iff _ _).mp he
  have hc := congrFun hm 0
  rw [actual_quantum_constant,endpoint_quantum_zero] at hc
  exact branch_ne_zero psi hpsi 0 hc

/-- Any exact quantum-parent extractor on actual preparations is discontinuous
at this actual endpoint. The exact-return assertion is a property being ruled
out together with continuity; it is not an assumed answer field in a model. -/
theorem no_continuous_exact_quantum_extractor (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (Q : M → M) (hQ : ∀ n : Physical.Nominal.Carrier, Q (Physical.matrix n.val) = Physical.Nominal.quantumMatrix n 0) :
    ¬ ContinuousWithinAt Q MatrixImage (endpointMatrix psi hpsi) := by
  intro hc
  have hwithin : Tendsto (actualMatrix psi hpsi) atTop (𝓝[MatrixImage] (endpointMatrix psi hpsi)) :=
    tendsto_nhdsWithin_iff.mpr ⟨actual_matrices_tendsto psi hpsi,
      Eventually.of_forall (fun n => operational_matrix_mem (actualPositive psi hpsi n).val)⟩
  have ht := hc.tendsto.comp hwithin
  have hfamily (n : ℕ) : Q (actualMatrix psi hpsi n) = branch psi 0 :=
    (hQ (actualPositive psi hpsi n).val).trans (actual_quantum_constant psi hpsi n)
  have hend : Q (endpointMatrix psi hpsi) = 0 :=
    (hQ (actualEndpoint psi hpsi)).trans (endpoint_quantum_zero psi hpsi)
  have hzero : Tendsto (fun _ : ℕ => branch psi 0) atTop (𝓝 (0 : M)) := by
    simpa only [Function.comp_def,hfamily,hend] using ht
  exact branch_ne_zero psi hpsi 0 (tendsto_nhds_unique tendsto_const_nhds hzero)

/-- In particular the actual unweighted extraction admits no finite uniform
Lipschitz amplification constant, even before choosing a continuum tower. -/
theorem no_uniform_lipschitz_quantum_extractor (psi : Qubit → ℂ) (hpsi : Normalized psi)
    (Q : M → M) (hQ : ∀ n : Physical.Nominal.Carrier,
      Q (Physical.matrix n.val) = Physical.Nominal.quantumMatrix n 0)
    (L : ℝ≥0) : ¬ LipschitzWith L Q := by
  intro hL
  exact no_continuous_exact_quantum_extractor psi hpsi Q hQ
    hL.continuous.continuousAt.continuousWithinAt

/-- The whole represented matrix domain is reached by actual native canonical
preparations. Its unchanged finite full native payload image is noncompact. -/
theorem actual_operational_native_image_not_compact : ¬ IsCompact OperationalNativeImage := by
  rw [operational_native_image_eq]
  exact broad_nativeImage_not_isCompact (Parents.basisTarget 0) (Parents.basisTarget_normalized 0)

/-- Any real linear re-encoding of this SAME finite complete native payload,
with ANY norm giving a finite-dimensional real normed space, has the same
obstruction. A probability-weighted replacement is not such a re-encoding. -/
theorem any_finite_norm_reencoding_not_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Payload ≃ₗ[ℝ] E) : ¬ IsCompact (e '' OperationalNativeImage) := by
  intro hk
  have hi : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hp := hk.image hi
  have himage : e.symm '' (e '' OperationalNativeImage) = OperationalNativeImage := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z,⟨x,hx,rfl⟩,hy⟩
      have hxy : x = y := by simpa only [e.symm_apply_apply] using hy
      exact hxy ▸ hx
    · intro hy
      exact ⟨e y,⟨y,hy,rfl⟩,e.symm_apply_apply y⟩
  rw [himage] at hp
  exact actual_operational_native_image_not_compact hp

/-- Candidate-independent COROLLARY for exactly the covered candidate class
whose continuous return image is this actual full native image. It imposes no
original-C1 family identification, analytic validity or target limit by name. -/
theorem no_compact_exact_native_witness
    {W : Type*} [TopologicalSpace W] [CompactSpace W]
    (ret : W → Payload) (hcont : Continuous ret)
    (hexact : Set.range ret = OperationalNativeImage) : False := by
  have hc : IsCompact (Set.range ret) := isCompact_range hcont
  rw [hexact] at hc
  exact actual_operational_native_image_not_compact hc

end SixBirdsQGGR.Process.C1ActualNominalBoundary

#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.operational_matrix_mem
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.matrixImage_operationally_covered
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.operational_native_image_eq
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.operational_parent_identification
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_matrix_dictionary
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.endpoint_matrix_dictionary
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_positive_parent_return
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_matrices_tendsto
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_mass_formula
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_mass_nonzero
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_quantum_constant
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.endpoint_mass_zero
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.endpoint_quantum_zero
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_geometry_formula
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_mass_tendsto_zero
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_conditional_trace_jump
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_quantum_table_jump
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.no_continuous_exact_quantum_extractor
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.no_uniform_lipschitz_quantum_extractor
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.actual_operational_native_image_not_compact
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.any_finite_norm_reencoding_not_compact
#print axioms SixBirdsQGGR.Process.C1ActualNominalBoundary.no_compact_exact_native_witness
end
