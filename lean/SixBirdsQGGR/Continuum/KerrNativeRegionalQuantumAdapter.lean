import SixBirdsQGGR.Continuum.KerrNativeMixedMeasurement

/-!
P5800. ORIGINAL V2.C2.JOINT / FAMILY / CONSUMPTION. SOURCE ONLY.
The actual native all-label finite source is encoded by the ALREADY CONSTRUCTED
C2D3DistributedField site isometry. Its regional outputs are the actual
C2TensorRegions partial traces, with an earned same-stage native Born square.
No full-K-to-region trace-preserving map on arbitrary operators is asserted.
No cross-stage identification or moving-observable limit is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker Classical InnerProductSpace

namespace SixBirdsQGGR.Continuum.C2KerrNativeRegionalQuantumAdapter

/-! The finite local observable is the adjoint of the ACTUAL partial trace. -/
section RegionAlgebra
variable {E A : Type*} [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]

def regionObservable (R : Finset E)
    (O : CMatrix (C2TensorRegions.Kept (A := A) R) (C2TensorRegions.Kept (A := A) R)) :
    CMatrix (E → A) (E → A) :=
  let W := basisEncoding (C2TensorRegions.split (A := A) R).symm
  W * (O ⊗ₖ (1 : CMatrix (C2TensorRegions.Lost (A := A) R)
    (C2TensorRegions.Lost (A := A) R))) * W.conjTranspose

private theorem trace_tensor_identity {B C : Type*} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (O : CMatrix B B) (X : CMatrix (B × C) (B × C)) :
    Matrix.trace ((O ⊗ₖ (1 : CMatrix C C)) * X) =
      Matrix.trace (O * partialTraceRight X) := by
  simp (config := {congrConsts := false}) only [Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, partialTraceRight]
  simp (config := {congrConsts := false}) only [mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  simp (config := {congrConsts := false}) only [Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw (config := {congrConsts := false}) [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

theorem region_trace_pairing (σ : Density (E → A)) (R : Finset E)
    (O : CMatrix (C2TensorRegions.Kept (A := A) R) (C2TensorRegions.Kept (A := A) R)) :
    Matrix.trace (regionObservable R O * σ.matrix) =
      Matrix.trace (O * (C2TensorRegions.marginal σ R).matrix) := by
  let W := basisEncoding (C2TensorRegions.split (A := A) R).symm
  let T := O ⊗ₖ (1 : CMatrix (C2TensorRegions.Lost (A := A) R)
    (C2TensorRegions.Lost (A := A) R))
  change Matrix.trace ((W * T * W.conjTranspose) * σ.matrix) = _
  calc
    _ = Matrix.trace (σ.matrix * (W * T * W.conjTranspose)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((W.conjTranspose * σ.matrix * W) * T) :=
      trace_encoded_pairing W T σ.matrix
    _ = Matrix.trace (T * (W.conjTranspose * σ.matrix * W)) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (T * (σ.reindex (C2TensorRegions.split R)).matrix) := by
      dsimp only [W]
      rw [basisEncoding_compression]
      rfl
    _ = _ := trace_tensor_identity O (σ.reindex (C2TensorRegions.split R)).matrix

/-- The full finite region retains every off-diagonal entry. The traced
environment is a function on the EMPTY complement, not a deleted label set. -/
theorem all_region_entry (σ : Density (E → A)) (c d : E → A) :
    (C2TensorRegions.marginal σ Finset.univ).matrix
      (fun e => c e.val) (fun e => d e.val) = σ.matrix c d := by
  letI : Unique (C2TensorRegions.Lost (A := A) (Finset.univ : Finset E)) :=
    { default := fun e => False.elim (e.property (Finset.mem_univ e.val))
      uniq := fun f => by
        funext e
        exact False.elim (e.property (Finset.mem_univ e.val)) }
  rw [C2TensorRegions.marginal_entries, Fintype.sum_unique]
  have hc : (C2TensorRegions.split (A := A) (Finset.univ : Finset E)).symm
      ((fun e => c e.val), default) = c := by
    funext e
    simp (config := {congrConsts := false}) [C2TensorRegions.split]
  have hd : (C2TensorRegions.split (A := A) (Finset.univ : Finset E)).symm
      ((fun e => d e.val), default) = d := by
    funext e
    simp (config := {congrConsts := false}) [C2TensorRegions.split]
  rw [hc, hd]

end RegionAlgebra

open C2KerrCornerAttachment C2KerrNativeCellQuantum C2KerrNativeMixedContinuum
open C2KerrNativeMixedMeasurement C2KerrNativeMeasurementLimit

variable (P : Parameters) (Mat : Type) [Fintype Mat] [DecidableEq Mat]

abbrev Region (n : ℕ) := Finset (C2KerrNativeSampling.Sample P n)
abbrev RegionalBasis (n : ℕ) (R : Region P n) :=
  C2TensorRegions.Kept (A := C2D3DistributedField.Local (P := Mat)) R

/-- Concrete regional q_Q consumer, over the SAME original finite Sample.
The local alphabet is the accepted two ordered Option-material tokens and
the independent Fin 2 geometric marker. No anchor or positive-label subset. -/
def regionalState (n : ℕ) (ρ : Density (Source P Mat n)) (R : Region P n) :
    Density (RegionalBasis P Mat n R) :=
  C2TensorRegions.marginal (siteDensity P Mat n ρ) R

/-- Every complex source coefficient participates in the actual complementary
configuration trace. In particular no cross-position coherence is discarded
before the declared regional partial trace. -/
theorem regional_entries (n : ℕ) (ρ : Density (Source P Mat n)) (R : Region P n)
    (u v : RegionalBasis P Mat n R) :
    (regionalState P Mat n ρ R).matrix u v =
      ∑ c : C2TensorRegions.Lost (A := C2D3DistributedField.Local (P := Mat)) R,
        ∑ s : Source P Mat n, ∑ r : Source P Mat n,
          (C2D3DistributedField.siteEncoder
              ((C2TensorRegions.split R).symm (u, c)) r * ρ.matrix r s) *
            star (C2D3DistributedField.siteEncoder
              ((C2TensorRegions.split R).symm (v, c)) s) := by
  let U : CMatrix (Config P Mat n) (Source P Mat n) :=
    C2D3DistributedField.siteEncoder (E := C2KerrNativeSampling.Sample P n) (P := Mat)
  change (∑ c : C2TensorRegions.Lost (A := C2D3DistributedField.Local (P := Mat)) R,
    (U * ρ.matrix * U.conjTranspose) ((C2TensorRegions.split R).symm (u,c))
      ((C2TensorRegions.split R).symm (v,c))) = _
  simp (config := {congrConsts := false}) only
    [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, U]

/-- Actual full-region coefficients recover the ENTIRE original source,
including both ordered material factors, all three positions and zero labels. -/
theorem full_region_source_entry (n : ℕ) (ρ : Density (Source P Mat n))
    (r s : Source P Mat n) :
    (regionalState P Mat n ρ Finset.univ).matrix
      (fun e => C2D3DistributedField.placement r e.val)
      (fun e => C2D3DistributedField.placement s e.val) = ρ.matrix r s := by
  rw [regionalState, all_region_entry]
  have h := congrArg (fun X : CMatrix (Source P Mat n) (Source P Mat n) => X r s)
    (mixed_sourceDensityKernel_return P Mat n ρ)
  change ((basisEncoding (C2D3DistributedField.placement
      (E := C2KerrNativeSampling.Sample P n) (P := Mat))).conjTranspose *
    (siteDensity P Mat n ρ).matrix *
    basisEncoding (C2D3DistributedField.placement
      (E := C2KerrNativeSampling.Sample P n) (P := Mat))) r s = ρ.matrix r s at h
  rw [basisEncoding_compression] at h
  exact h

/-- This square compares the actual native finite-rank density with actual
regional density entries; equality to a supplied q_Q is not a hypothesis. -/
theorem native_regional_entry_square (n : ℕ) (ρ : Density (Source P Mat n))
    (r s : Source P Mat n) :
    (regionalState P Mat n ρ Finset.univ).matrix
      (fun e => C2D3DistributedField.placement r e.val)
      (fun e => C2D3DistributedField.placement s e.val) =
      inner ℂ (fieldColumn P Mat n r)
        (fieldDensity P Mat n ρ (fieldColumn P Mat n s)) := by
  rw [full_region_source_entry, fieldDensity_entry]

theorem regional_family_faithful (n : ℕ) (ρ σ : Density (Source P Mat n)) :
    (∀ R : Region P n, regionalState P Mat n ρ R = regionalState P Mat n σ R) ↔ ρ = σ := by
  constructor
  · intro h
    apply C2TensorRegions.density_ext
    ext r s
    rw [← full_region_source_entry P Mat n ρ r s,
      ← full_region_source_entry P Mat n σ r s, h Finset.univ]
  · rintro rfl R
    rfl

theorem regional_restriction (n : ℕ) (ρ : Density (Source P Mat n))
    {R S : Region P n} (h : S ⊆ R) :
    C2TensorRegions.restrict h (regionalState P Mat n ρ R) = regionalState P Mat n ρ S :=
  C2TensorRegions.restriction_consistency (siteDensity P Mat n ρ) h

theorem regional_overlap (n : ℕ) (ρ : Density (Source P Mat n)) (R S : Region P n) :
    C2TensorRegions.restrict (Finset.inter_subset_left : R ∩ S ⊆ R)
      (regionalState P Mat n ρ R) =
    C2TensorRegions.restrict (Finset.inter_subset_right : R ∩ S ⊆ S)
      (regionalState P Mat n ρ S) :=
  C2TensorRegions.overlap_consistency (siteDensity P Mat n ρ) R S

/-- Raw finite coefficient compression, followed by the declared site encoding
and regional partial trace. Defined on bounded operators, but trace-one/PSD
interpretation below is asserted ONLY for the earned finite code states. -/
def nativeRegionalMatrix (n : ℕ) (X : K P Mat →L[ℂ] K P Mat) (R : Region P n) :
    CMatrix (RegionalBasis P Mat n R) (RegionalBasis P Mat n R) :=
  let M : CMatrix (Source P Mat n) (Source P Mat n) :=
    fun r s => inner ℂ (fieldColumn P Mat n r) (X (fieldColumn P Mat n s))
  let U := C2D3DistributedField.siteEncoder (E := C2KerrNativeSampling.Sample P n) (P := Mat)
  partialTraceRight ((U * M * U.conjTranspose).submatrix
    (C2TensorRegions.split R).symm (C2TensorRegions.split R).symm)

/-- The actual native reduced matrix equals the actual regional density,
and hence inherits positivity and ordinary trace one on these code states. -/
theorem native_reduced_state_square (n : ℕ) (ρ : Density (Source P Mat n)) (R : Region P n) :
    nativeRegionalMatrix P Mat n (fieldDensity P Mat n ρ) R =
      (regionalState P Mat n ρ R).matrix := by
  have h : (fun r s : Source P Mat n =>
      inner ℂ (fieldColumn P Mat n r) (fieldDensity P Mat n ρ (fieldColumn P Mat n s))) =
      ρ.matrix := by
    funext r s
    exact fieldDensity_entry P Mat n ρ r s
  dsimp only [nativeRegionalMatrix]
  rw [h]
  rfl

/-- This observable is fixed once (n,R,O) is declared. It is an actual
bounded operator on K; no globally trace-preserving compression is postulated. -/
def regionalNativeObservable (n : ℕ) (R : Region P n)
    (O : CMatrix (RegionalBasis P Mat n R) (RegionalBasis P Mat n R)) : K P Mat →L[ℂ] K P Mat :=
  let U : CMatrix (Config P Mat n) (Source P Mat n) :=
    C2D3DistributedField.siteEncoder (E := C2KerrNativeSampling.Sample P n) (P := Mat)
  FiniteOperator.lift (fieldIsometry P Mat n)
    (U.conjTranspose * regionObservable R O * U)

/-- A full complex local matrix, not only diagonal effects: the finite
native readout implements the original regional partial trace EXACTLY. -/
theorem native_regional_born_square (n : ℕ) (ρ : Density (Source P Mat n))
    (R : Region P n)
    (O : CMatrix (RegionalBasis P Mat n R) (RegionalBasis P Mat n R)) :
    FiniteOperator.readout (fieldIsometry P Mat n)
      (regionalNativeObservable P Mat n R O) ρ.matrix =
      Matrix.trace (O * (regionalState P Mat n ρ R).matrix) := by
  rw [regionalNativeObservable, FiniteOperator.readout_return]
  calc
    _ = Matrix.trace (regionObservable R O * (siteDensity P Mat n ρ).matrix) := by
      exact (trace_encoded_pairing C2D3DistributedField.siteEncoder ρ.matrix
        (regionObservable R O)).symm
    _ = _ := region_trace_pairing (siteDensity P Mat n ρ) R O

/-- Support is earned for the actual finite lift. There is no claim that
arbitrary bounded K operators can be decoded to a trace-one source. -/
theorem native_density_code_supported (n : ℕ) (ρ : Density (Source P Mat n)) :
    (FiniteOperator.code (fieldIsometry P Mat n)).comp (fieldDensity P Mat n ρ) =
      fieldDensity P Mat n ρ ∧
    (fieldDensity P Mat n ρ).comp (FiniteOperator.code (fieldIsometry P Mat n)) =
      fieldDensity P Mat n ρ :=
  ⟨FiniteOperator.code_lift _ _, FiniteOperator.lift_code _ _⟩

/-- The SAME finite normalized source that the accepted native mixed theorem
uses. Positivity is required at this stage; no normalized zero-mass object. -/
theorem normalized_source_regional_born (v : ℕ → K P Mat) (n N : ℕ)
    (hm : 0 < sourceMass P Mat v n N) (R : Region P n)
    (O : CMatrix (RegionalBasis P Mat n R) (RegionalBasis P Mat n R)) :
    Matrix.trace (O * (regionalState P Mat n (normalizedSource P Mat v n N hm) R).matrix) =
      ((sourceMass P Mat v n N)⁻¹ : ℂ) *
        born (cutoff (fun i => fieldStage P Mat n (v i)) N)
          (regionalNativeObservable P Mat n R O) := by
  rw [← native_regional_born_square]
  change FiniteOperator.readout (fieldIsometry P Mat n)
    (regionalNativeObservable P Mat n R O)
    (((sourceMass P Mat v n N)⁻¹ : ℂ) • sourceMatrix P Mat v n N) = _
  have scale (c : ℂ) (X : CMatrix (Source P Mat n) (Source P Mat n))
      (B : K P Mat →L[ℂ] K P Mat) :
      FiniteOperator.readout (fieldIsometry P Mat n) B (c • X) =
        c * FiniteOperator.readout (fieldIsometry P Mat n) B X := by
    simp (config := {congrConsts := false}) only [FiniteOperator.readout, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  rw [scale, sourceMatrix_readout]

/-- The actual positive-mass source posterior, with its earned code support,
has the same regional partial-trace/Born square after EVERY fixed finite
original select/reject word. No independence of the ensemble is required. -/
theorem posterior_regional_born (v : ℕ → K P Mat) (w : List (Letter P)) (n N : ℕ)
    (hp : 0 < postMass P Mat v w n N) (R : Region P n)
    (O : CMatrix (RegionalBasis P Mat n R) (RegionalBasis P Mat n R)) :
    Matrix.trace (O * (regionalState P Mat n (posterior P Mat v w n N hp) R).matrix) =
      ((postMass P Mat v w n N)⁻¹ : ℂ) *
        born (cutoff (postInput P Mat v w n) N) (regionalNativeObservable P Mat n R O) := by
  change Matrix.trace (O * (regionalState P Mat n
    (normalizedSource P Mat (postInput P Mat v w n) n N hp) R).matrix) = _
  simpa (config := {congrConsts := false}) only [postInput_code_fixed] using
    normalized_source_regional_born P Mat (postInput P Mat v w n) n N hp R O

end SixBirdsQGGR.Continuum.C2KerrNativeRegionalQuantumAdapter
