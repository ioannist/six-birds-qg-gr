import SixBirdsQGGR.Operational.NominalSources
import SixBirdsQGGR.Process.C1NativeBoundaryNecessity
import SixBirdsQGGR.D3CountingMatter.ConstructedFiniteReturn

/-!
P1910 SOURCE ONLY: uncompiled until Root checks this exact module.

This is a static common-carrier adapter, not Stage-2 admissibility. The carrier
is every (p,q) in (0,1)^2, with sqrt target amplitudes and control diag(p,1-p).
Native comparison retains the original entire nativeReadout, including the
trace-four unweighted conditional comb and its absent-sector zero convention.
The alphabet is the existing native coordinate/identity-sector alphabet; native
probability-table equality uses its already proved faithful identification.
D3 uses its original two-event counting order, two geometric bond Grams,
singleton region, actual OAQEC code and all affine tangents (u,v), with lawful
ones u+2v=0. Strict min-cut claims additionally require p != 1/2.

The quantum adapter first extracts a normalized target kernel from native qQ0,
then applies a fixed Q -> Q x Q isometry. Its partial trace is dephasing.
Native pure target, trace-four comb, D3 logical Schmidt pair, and diagonal
logical marginal are distinct objects. Volume depends on BOTH original parents.
No dynamic law, coverage, physical norm, compactness, limit, or C1 completion.
-/
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
namespace SixBirdsQGGR.Stage2.NativeD3Bridge
open Process
open Operational.Experiments.Physical
open Process.C1FiniteFamily
open Process.C1FiniteFamily.CompactCompletion
open Process.C1FiniteFamily.NativeFixedLawTower

abbrev Chart := {z : D3CountingMatter.Parameter // D3CountingMatter.chart z}

def target (q : ℝ) : Qubit → ℂ := fun i => (Real.sqrt (D3CountingMatter.weight q i) : ℂ)

theorem target_normalized (q : ℝ) : Process.Normalized (target q) := by
  have hs (i : Qubit) : star (target q i) * target q i = (D3CountingMatter.weight q i : ℂ) := by
    simp [target,Complex.star_def,← Complex.ofReal_mul,
      Real.mul_self_sqrt (D3CountingMatter.weight_nonneg q i)]
  unfold Process.Normalized
  simp_rw [hs]
  simpa only [← Complex.ofReal_sum,D3CountingMatter.weight_sum,Complex.ofReal_one]

def control (z : Chart) : Density Qubit :=
  Parents.diagonalMix z.val.1 z.property.1.le z.property.2.1.le

def data (z : Chart) : Parents.Data where
  target := target z.val.2
  normalized := target_normalized z.val.2
  control := control z
  nonzero := Parents.diagonalMix_nonzero z.val.1 z.property.1 z.property.2.1

def nativeMatrix (z : Chart) : CMatrix Wire Wire := (data z).matrix
def nativeSource (z : Chart) : Nominal.PositiveCarrier :=
  Nominal.Sources.prepare ⟨target z.val.2,target_normalized z.val.2⟩
    ⟨control z,(data z).nonzero⟩ ()

theorem native_source_return (z : Chart) :
    Nominal.positiveRepresent (nativeSource z) = (data z).point :=
  Nominal.positive_realize_return (data z)

theorem native_source_matrix (z : Chart) :
    Operational.Experiments.Physical.matrix (nativeSource z).val.val = nativeMatrix z :=
  congrArg Subtype.val (native_source_return z)

theorem native_matrix_mem (z : Chart) : nativeMatrix z ∈ MatrixImage := by
  exact ⟨⟨target z.val.2,(control z).matrix⟩,
    ⟨target_normalized z.val.2,(control z).positive,(control z).trace_one⟩,rfl⟩

theorem native_geometry (z : Chart) (c : Qubit) :
    sectorWeight (nativeMatrix z) c =
      if c=0 then (z.val.1 : ℂ) else 1-z.val.1 := by
  rw [show nativeMatrix z = switch (target z.val.2) (control z).matrix from rfl,
    sectorWeight_switch _ (target_normalized _)]
  exact Parents.diagonalMix_diag _ _ _ c

theorem native_conditional (z : Chart) (c : Qubit) :
    conditionalComb (nativeMatrix z) c = branch (target z.val.2) c :=
  Parents.qQ_point (data z) c

theorem native_conditional_trace (z : Chart) (c : Qubit) :
    Matrix.trace (conditionalComb (nativeMatrix z) c) = 4 := by
  rw [native_conditional,branch_trace _ (target_normalized _)]

theorem native_control (z : Chart) :
    controlReadout (nativeMatrix z) = (control z).matrix :=
  controlReadout_switch _ (target_normalized _) _

/-- Only the ONE-QUBIT geometry marginal matches the diagonal native control.
The full D3 geometric Schmidt pair is a different, larger carrier. -/
theorem native_control_eq_geometric_qubit (z : Chart) :
    controlReadout (nativeMatrix z) = (D3CountingMatter.qubit z.val.1).matrix := by
  rw [native_control]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [control,Parents.diagonalMix,Density.mix,sectorDensity,
      D3CountingMatter.qubit,Density.diagonal,D3CountingMatter.weight,
      D3CountingMatter.safe_eq ⟨z.property.1.le,z.property.2.1.le⟩,Complex.real_smul]

theorem native_payload (z : Chart) :
    nativeReadout (nativeMatrix z) =
      (nativeMatrix z,(control z).matrix,
        (fun c => if c=0 then (z.val.1 : ℂ) else 1-z.val.1),
        branch (target z.val.2)) := by
  unfold nativeReadout
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact native_control z
    · apply Prod.ext
      · exact funext (native_geometry z)
      · exact funext (native_conditional z)

theorem original_geometry_probability (z : Chart) (c : Qubit) :
    Nominal.geometryParent (nativeSource z) c =
      if c=0 then z.val.1 else 1-z.val.1 := by
  have h := Nominal.geometry_parent_square (nativeSource z) c
  rw [native_source_return,Parents.qG_point] at h
  have hc : (control z).matrix c c =
      ((if c=0 then z.val.1 else 1-z.val.1 : ℝ) : ℂ) := by
    rw [control,Parents.diagonalMix_diag]
    split_ifs <;> simp
  exact Complex.ofReal_injective (h.trans hc)

theorem original_quantum_matrix (z : Chart) :
    Nominal.quantumMatrix (nativeSource z).val = branch (target z.val.2) := by
  funext c
  change conditionalComb (Operational.Experiments.Physical.matrix
    (nativeSource z).val.val) c = _
  rw [native_source_matrix,native_conditional]

/-- These are ORIGINAL coordinates of the unweighted native qQ, not a density
assumed as a new parent. The extracted kernel alone has trace one. -/
def extractTarget (W : CMatrix Wire Wire) : CMatrix Qubit Qubit := fun a b =>
  conditionalComb W 0 (sampleWire 0 a) (sampleWire 0 b)

theorem extractTarget_present_switch (ψ : Qubit → ℂ) (hψ : Process.Normalized ψ)
    (ρ : CMatrix Qubit Qubit) (hρ : ρ 0 0 ≠ 0) :
    extractTarget (switch ψ ρ) = pureKernel ψ := by
  ext a b
  rw [extractTarget,conditionalComb_switch_nonzero ψ hψ ρ 0 hρ]
  simpa [branch,sectorDensity_entry,pureKernel] using
    sampled_switch ψ (sectorDensity 0).matrix 0 0 a b

theorem extractTarget_absent (W : CMatrix Wire Wire) (h : sectorWeight W 0 = 0) :
    extractTarget W = 0 := by
  ext a b
  simp [extractTarget,conditionalComb_zero_weight W 0 h]

theorem extractTarget_native (z : Chart) :
    extractTarget (nativeMatrix z) = pureKernel (target z.val.2) :=
  extractTarget_present_switch _ (target_normalized _) _ ((data z).nonzero 0)

theorem extracted_kernel_trace_one (z : Chart) :
    Matrix.trace (extractTarget (nativeMatrix z)) = 1 := by
  rw [extractTarget_native]
  simpa only [Process.Normalized,Matrix.trace,Matrix.diag_apply,pureKernel,mul_comm] using
    target_normalized z.val.2

/-- Explicit normalization conversion: the native comb itself has trace four.
Its trace-one encoded branch has selected kernel entries one quarter as large. -/
theorem normalized_branch_coordinate_scale (z : Chart) (a b : Qubit) :
    extractTarget (nativeMatrix z) a b =
      4*(Process.encodedDensity (target z.val.2) (target_normalized z.val.2)
        (sectorDensity 0)).matrix (sampleWire 0 a) (sampleWire 0 b) := by
  rw [Process.encodedDensity_matrix]
  simp only [extractTarget,native_conditional,Matrix.smul_apply,smul_eq_mul,branch]
  ring

theorem original_quantum_extract (z : Chart) (a b : Qubit) :
    Nominal.quantumMatrix (nativeSource z).val 0 (sampleWire 0 a) (sampleWire 0 b) =
      pureKernel (target z.val.2) a b := by
  rw [original_quantum_matrix]
  simpa [extractTarget,native_conditional] using congrFun (congrFun (extractTarget_native z) a) b

theorem target_kernel_diagonal (q : ℝ) (a : Qubit) :
    pureKernel (target q) a a = (D3CountingMatter.weight q a : ℂ) := by
  simp [pureKernel,target,Complex.star_def,← Complex.ofReal_mul,
    Real.mul_self_sqrt (D3CountingMatter.weight_nonneg q a)]

def recoverP (W : CMatrix Wire Wire) : ℝ := (sectorWeight W 0).re
def recoverQ (W : CMatrix Wire Wire) : ℝ := (extractTarget W 0 0).re

theorem recover_parameters (z : Chart) :
    (recoverP (nativeMatrix z),recoverQ (nativeMatrix z)) = z.val := by
  apply Prod.ext
  · simp [recoverP,native_geometry]
  · rw [recoverQ,extractTarget_native,target_kernel_diagonal]
    simp [D3CountingMatter.weight,D3CountingMatter.safe_eq ⟨z.property.2.2.1.le,z.property.2.2.2.le⟩]

/-- Fixed computational-basis copying ISOMETRY, not cloning of arbitrary
unknown quantum states. It entangles coherent superpositions. -/
def copyEncoding : CMatrix (Qubit × Qubit) Qubit := fun u a =>
  if u.1=a ∧ u.2=a then 1 else 0

theorem copyEncoding_isometry : IsEncoding copyEncoding := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [copyEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]

def copyKernel (K : CMatrix Qubit Qubit) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  copyEncoding*K*copyEncodingᴴ

theorem copy_target_pair (q : ℝ) :
    copyKernel (pureKernel (target q)) = (D3CountingMatter.pair q).matrix := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [copyKernel,copyEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,pureKernel,target,D3CountingMatter.pair,Density.pure,Matrix.vecMulVec,
      D3CountingMatter.schmidt,D3CountingMatter.bond,Matrix.diagonal_apply]

theorem copied_native_pair (z : Chart) :
    copyKernel (extractTarget (nativeMatrix z)) = (D3CountingMatter.pair z.val.2).matrix := by
  rw [extractTarget_native,copy_target_pair]

def dephaseTarget (K : CMatrix Qubit Qubit) : CMatrix Qubit Qubit :=
  Matrix.diagonal (fun a => K a a)

theorem copy_partialTrace (K : CMatrix Qubit Qubit) :
    partialTraceRight (copyKernel K) = dephaseTarget K := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [partialTraceRight,copyKernel,copyEncoding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fin.sum_univ_two,dephaseTarget,Matrix.diagonal_apply]

theorem dephased_native_matter (z : Chart) :
    dephaseTarget (extractTarget (nativeMatrix z)) = (D3CountingMatter.qubit z.val.2).matrix := by
  rw [← copy_partialTrace,copied_native_pair]
  exact D3CountingMatter.pair_reduction z.val.2

/-- Actual logical input is a Schmidt PAIR, not its diagonal marginal. -/
def logicalKernel (W : CMatrix Wire Wire) : CMatrix D3CountingMatter.Logical D3CountingMatter.Logical :=
  (copyKernel (extractTarget W)).submatrix (fun u => u.2) (fun u => u.2)

theorem logicalKernel_native (z : Chart) :
    logicalKernel (nativeMatrix z) = (D3CountingMatter.logicalState z.val.2).matrix := by
  unfold logicalKernel
  rw [copied_native_pair]
  simp only [D3CountingMatter.logicalState,Density.reindex]
  rfl

/-- Reuse the ORIGINAL D3 encoder at the native geometric weight and the
logical input obtained by a fixed isometry from the ORIGINAL native qQ. -/
def fullAdapter (W : CMatrix Wire Wire) :
    CMatrix (D3CountingMatter.Physical × D3CountingMatter.Physical) (D3CountingMatter.Physical × D3CountingMatter.Physical) :=
  OAQEC.encoding (A := fun _ : Unit => Qubit) (B := fun _ : Unit => Qubit)
      (D3CountingMatter.edgeKet (recoverP W))*logicalKernel W*
    (OAQEC.encoding (A := fun _ : Unit => Qubit) (B := fun _ : Unit => Qubit)
      (D3CountingMatter.edgeKet (recoverP W)))ᴴ

theorem fullAdapter_native (z : Chart) :
    fullAdapter (nativeMatrix z) = (D3CountingMatter.fullState z.val.1 z.val.2).matrix := by
  have hp := congrArg Prod.fst (recover_parameters z)
  change recoverP (nativeMatrix z) = z.val.1 at hp
  change fullAdapter (nativeMatrix z) =
    OAQEC.encoding (D3CountingMatter.edgeKet z.val.1)*
      (D3CountingMatter.logicalState z.val.2).matrix*
      (OAQEC.encoding (D3CountingMatter.edgeKet z.val.1))ᴴ
  rw [fullAdapter,hp,logicalKernel_native]

theorem adapter_encoding_isometry (z : Chart) :
    IsEncoding (OAQEC.encoding (A := fun _ : Unit => Qubit)
      (B := fun _ : Unit => Qubit) (D3CountingMatter.edgeKet (recoverP (nativeMatrix z)))) :=
  D3CountingMatter.actual_encoding_isometry _

theorem adapter_full_reduction (z : Chart) (i k e g : Qubit) :
    partialTraceRight (fullAdapter (nativeMatrix z)) ⟨(),(i,e)⟩ ⟨(),(k,g)⟩ =
      (dephaseTarget (extractTarget (nativeMatrix z))) i k *
        (D3CountingMatter.qubit z.val.1).matrix e g := by
  rw [fullAdapter_native,dephased_native_matter]
  exact D3CountingMatter.fullState_reduction z.val.1 z.val.2 i k e g

theorem adapter_both_parent_reduction (z : Chart) (i k e g : Qubit) :
    partialTraceRight (fullAdapter (nativeMatrix z)) ⟨(),(i,e)⟩ ⟨(),(k,g)⟩ =
      (dephaseTarget (extractTarget (nativeMatrix z))) i k *
        controlReadout (nativeMatrix z) e g := by
  rw [native_control_eq_geometric_qubit]
  exact adapter_full_reduction z i k e g

theorem adapter_positive_trace_one (z : Chart) :
    (fullAdapter (nativeMatrix z)).PosSemidef ∧
      Matrix.trace (fullAdapter (nativeMatrix z)) = 1 := by
  rw [fullAdapter_native]
  exact ⟨(D3CountingMatter.fullState z.val.1 z.val.2).positive,
    (D3CountingMatter.fullState z.val.1 z.val.2).trace_one⟩

theorem adapter_geometry_extraction (z : Chart) :
    partialTraceRight ((fullAdapter (nativeMatrix z)).submatrix
      D3CountingMatter.regroup.symm D3CountingMatter.regroup.symm) = (D3CountingMatter.Geometry.boundary z.val.1).matrix := by
  rw [fullAdapter_native,D3CountingMatter.Geometry.boundary_eq_pair]
  exact D3CountingMatter.actual_geometry_extraction z.val.1 z.val.2

theorem original_geometric_grams (z : Chart) (e : Fin 2) :
    (D3CountingMatter.Geometry.originalDensity z.val.1 e).matrix =
      D3CountingMatter.Geometry.originalBond z.val.1 e*(D3CountingMatter.Geometry.originalBond z.val.1 e)ᴴ :=
  D3CountingMatter.Geometry.original_gram _ _

theorem original_geometric_capacities (z : Chart) :
    D3CountingMatter.Geometry.capacity z.val.1 = ![D3CountingMatter.h z.val.1,Real.log 2] := by
  rw [D3CountingMatter.Geometry.capacity_eq,D3CountingMatter.safe_eq ⟨z.property.1.le,z.property.2.1.le⟩]

theorem strict_cut_return (z : Chart) (hn : z.val.1 ≠ 1/2) :
    D3CountingMatter.areaEntropy z.val = CutGraph.minCut D3CountingMatter.Geometry.graph
      D3CountingMatter.Geometry.terminals D3CountingMatter.Geometry.region (D3CountingMatter.Geometry.capacity z.val.1) :=
  D3CountingMatter.registered_cut_area_return z.property hn

theorem volume_from_both_original_parents (z : Chart) :
    D3CountingMatter.volume z.val = recoverP (nativeMatrix z)+2*recoverQ (nativeMatrix z) := by
  have hp := congrArg Prod.fst (recover_parameters z)
  have hq := congrArg Prod.snd (recover_parameters z)
  change recoverP (nativeMatrix z) = z.val.1 at hp
  change recoverQ (nativeMatrix z) = z.val.2 at hq
  rw [hp,hq,D3CountingMatter.volume_eq]

theorem energy_from_original_quantum_parent (z : Chart) :
    (Matrix.trace (partialTraceRight (fullAdapter (nativeMatrix z))*
      D3CountingMatter.physicalMatterHamiltonian)).re = recoverQ (nativeMatrix z) := by
  rw [fullAdapter_native]
  change (Matrix.trace ((D3CountingMatter.fullState z.val.1 z.val.2).marginalRight.matrix*
    D3CountingMatter.physicalMatterHamiltonian)).re = recoverQ (nativeMatrix z)
  rw [D3CountingMatter.actual_physical_energy,D3CountingMatter.matterEnergy_eq,
    D3CountingMatter.safe_eq ⟨z.property.2.2.1.le,z.property.2.2.2.le⟩]
  exact (congrArg Prod.snd (recover_parameters z)).symm

/-- The extension retains the full native component; no inversion of a
coarsened D3 marginal or reconstruction of arbitrary native phase is claimed. -/
def extendedReadout (W : CMatrix Wire Wire) := (nativeReadout W,fullAdapter W)

theorem extension_recovers_original (W : CMatrix Wire Wire) :
    (extendedReadout W).1 = nativeReadout W := rfl

theorem common_carrier_square (z : Chart) :
    extendedReadout (nativeMatrix z) =
      (nativeReadout (nativeMatrix z),(D3CountingMatter.fullState z.val.1 z.val.2).matrix) := by
  exact Prod.ext rfl (fullAdapter_native z)

/-- Quantum coarsening is strictly lossy throughout this open chart. -/
theorem pure_native_differs_from_diagonal_marginal (z : Chart) :
    extractTarget (nativeMatrix z) ≠ (D3CountingMatter.qubit z.val.2).matrix := by
  intro he
  have h := congrFun (congrFun he 0) 1
  rw [extractTarget_native] at h
  have h0 : 0 < Real.sqrt (D3CountingMatter.weight z.val.2 0) :=
    Real.sqrt_pos.mpr (D3CountingMatter.weight_positive ⟨z.property.2.2.1,z.property.2.2.2⟩ 0)
  have h1 : 0 < Real.sqrt (D3CountingMatter.weight z.val.2 1) :=
    Real.sqrt_pos.mpr (D3CountingMatter.weight_positive ⟨z.property.2.2.1,z.property.2.2.2⟩ 1)
  have hr := congrArg Complex.re h
  simp [pureKernel,target,D3CountingMatter.qubit,Density.diagonal,Matrix.diagonal_apply,
    Complex.star_def,Complex.mul_re] at hr
  rcases hr with hzero | hzero
  · exact (ne_of_gt h0) hzero
  · exact (ne_of_gt h1) hzero

/-- Same native geometry, distinct original quantum mass and D3 volume. -/
theorem geometry_alone_cannot_determine_volume :
    ∃ z w : Chart,
      sectorWeight (nativeMatrix z) = sectorWeight (nativeMatrix w) ∧
      recoverQ (nativeMatrix z) ≠ recoverQ (nativeMatrix w) ∧
      D3CountingMatter.volume z.val ≠ D3CountingMatter.volume w.val := by
  let z : Chart := ⟨(1/4,1/10),by norm_num [D3CountingMatter.chart]⟩
  let w : Chart := ⟨(1/4,1/5),by norm_num [D3CountingMatter.chart]⟩
  refine ⟨z,w,?_,?_,?_⟩
  · funext c
    rw [native_geometry,native_geometry]
  · have hz := congrArg Prod.snd (recover_parameters z)
    have hw := congrArg Prod.snd (recover_parameters w)
    change recoverQ (nativeMatrix z) = (1/10:ℝ) at hz
    change recoverQ (nativeMatrix w) = (1/5:ℝ) at hw
    rw [hz,hw]
    norm_num
  · norm_num [D3CountingMatter.volume_eq,z,w]

theorem volume_does_not_factor_through_native_geometry :
    ¬ ∃ f : (Qubit → ℂ) → ℝ,
      ∀ z : Chart, f (sectorWeight (nativeMatrix z)) = D3CountingMatter.volume z.val := by
  rintro ⟨f,hf⟩
  obtain ⟨z,w,hG,_,hV⟩ := geometry_alone_cannot_determine_volume
  apply hV
  exact (hf z).symm.trans ((congrArg f hG).trans (hf w))

end SixBirdsQGGR.Stage2.NativeD3Bridge
