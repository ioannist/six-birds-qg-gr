import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.D4LawfulLikelihoodPath
import SixBirdsQGGR.Process.Parents
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Trigonometric
import SixBirdsQGGR.Process.OutcomeProbability

/-! P1214 mathematical SOURCE, never compiled by its author.
All normalized complex targets and all two-by-two density controls occur.
The retained quantum parent agrees with native qQ on Parents.Nominal and
has a different, explicitly displayed value at absent boundary sectors.
This file contains no F43 stage/test/embedding or C1 limit claim. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.C1FiniteFamily

def sampleWire (c a : Qubit) : Wire :=
  if c = 0 then (a,0,0,0,0,0) else (0,0,a,0,0,1)

/-- Four two-by-two submatrices of the ACTUAL six-qubit matrix. -/
theorem sampled_switch (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit)
    (c d a b : Qubit) :
    switch ψ ρ (sampleWire c a) (sampleWire d b) =
      ψ a * ρ c d * star (ψ b) := by
  fin_cases c <;> fin_cases d <;>
    simp [sampleWire, switch_entry, amplitude, gamma]

def targetKernel (W : CMatrix Wire Wire) : CMatrix Qubit Qubit := fun a b =>
  W (sampleWire 0 a) (sampleWire 0 b) +
  W (sampleWire 1 a) (sampleWire 1 b)

def controlReadout (W : CMatrix Wire Wire) : CMatrix Qubit Qubit := fun c d =>
  ∑ a : Qubit, W (sampleWire c a) (sampleWire d a)

def pureKernel (ψ : Qubit → ℂ) : CMatrix Qubit Qubit :=
  fun a b => ψ a * star (ψ b)

theorem targetKernel_switch (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit)
    (hρ : Matrix.trace ρ = 1) : targetKernel (switch ψ ρ) = pureKernel ψ := by
  have ht : ρ 0 0 + ρ 1 1 = 1 := by
    simpa only [Matrix.trace, Fin.sum_univ_two] using hρ
  ext a b
  simp only [targetKernel, sampled_switch, pureKernel]
  calc
    ψ a * ρ 0 0 * star (ψ b) + ψ a * ρ 1 1 * star (ψ b) =
        (ρ 0 0 + ρ 1 1) * (ψ a * star (ψ b)) := by ring
    _ = ψ a * star (ψ b) := by rw [ht, one_mul]

theorem controlReadout_switch (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : CMatrix Qubit Qubit) : controlReadout (switch ψ ρ) = ρ := by
  have hn : star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1 = 1 := by
    simpa only [Normalized, Fin.sum_univ_two] using hψ
  ext c d
  simp only [controlReadout, Fin.sum_univ_two, sampled_switch]
  calc
    ψ 0 * ρ c d * star (ψ 0) + ψ 1 * ρ c d * star (ψ 1) =
        ρ c d * (star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1) := by ring
    _ = ρ c d := by rw [hn, mul_one]

/-- Fixed linear placement of a target kernel in one process branch. -/
def kernelBranch (K : CMatrix Qubit Qubit) (c : Qubit) : CMatrix Wire Wire :=
  fun i j => if c = 0 then
    if i.2.2.2.2.2 = 0 ∧ i.2.1 = i.2.2.1 ∧ i.2.2.2.1 = i.2.2.2.2.1 then
      if j.2.2.2.2.2 = 0 ∧ j.2.1 = j.2.2.1 ∧ j.2.2.2.1 = j.2.2.2.2.1
      then K i.1 j.1 else 0
    else 0
  else
    if i.2.2.2.2.2 = 1 ∧ i.2.2.2.1 = i.1 ∧ i.2.1 = i.2.2.2.2.1 then
      if j.2.2.2.2.2 = 1 ∧ j.2.2.2.1 = j.1 ∧ j.2.1 = j.2.2.2.2.1
      then K i.2.2.1 j.2.2.1 else 0
    else 0

theorem branch_entry_column (ψ : Qubit → ℂ) (c : Qubit) (i j : Wire) :
    branch ψ c i j = gamma ψ i c * star (gamma ψ j c) := by
  fin_cases c <;>
    simp [branch, switch, Matrix.mul_apply, Matrix.conjTranspose_apply,
      sectorDensity_entry, Fin.sum_univ_two]

theorem kernelBranch_pure (ψ : Qubit → ℂ) (c : Qubit) :
    kernelBranch (pureKernel ψ) c = branch ψ c := by
  ext i j
  rw [branch_entry_column]
  fin_cases c <;> simp only [kernelBranch, gamma, pureKernel] <;>
    split_ifs <;> simp_all

/-- Canonical boundary extension. NOT conditionalComb at absent flags. -/
def retainedQuantum (W : CMatrix Wire Wire) : Qubit → CMatrix Wire Wire :=
  kernelBranch (targetKernel W)

theorem retainedQuantum_switch (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    retainedQuantum (switch ψ ρ.matrix) = branch ψ := by
  funext c
  rw [retainedQuantum, targetKernel_switch ψ ρ.matrix ρ.trace_one,
    kernelBranch_pure]

theorem control_recovery_fibers (ψ φ : Qubit → ℂ)
    (hψ : Normalized ψ) (hφ : Normalized φ)
    (ρ σ : CMatrix Qubit Qubit) (h : switch ψ ρ = switch φ σ) : ρ = σ := by
  have he := congrArg controlReadout h
  simpa only [controlReadout_switch ψ hψ, controlReadout_switch φ hφ] using he

theorem target_recovery_fibers (ψ φ : Qubit → ℂ) (ρ σ : Density Qubit)
    (h : switch ψ ρ.matrix = switch φ σ.matrix) : pureKernel ψ = pureKernel φ := by
  have he := congrArg targetKernel h
  simpa only [targetKernel_switch ψ ρ.matrix ρ.trace_one,
    targetKernel_switch φ σ.matrix σ.trace_one] using he

theorem branch_recovery_fibers (ψ φ : Qubit → ℂ) (ρ σ : Density Qubit)
    (h : switch ψ ρ.matrix = switch φ σ.matrix) : branch ψ = branch φ := by
  have he := congrArg retainedQuantum h
  simpa only [retainedQuantum_switch] using he

abbrev Payload := CMatrix Wire Wire × CMatrix Qubit Qubit ×
  (Qubit → ℂ) × (Qubit → CMatrix Wire Wire)

def completeReadout (W : CMatrix Wire Wire) : Payload :=
  (W, controlReadout W, sectorWeight W, retainedQuantum W)

/-- Exact return for EVERY original positive Parents.Data, without a
fixed target, fixed control, reality condition or diagonal margin. -/
theorem completeReadout_point (d : Parents.Data) :
    completeReadout d.matrix =
      (d.point.val, d.control.matrix, Parents.qG d.point, Parents.qQ d.point) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact controlReadout_switch d.target d.normalized d.control.matrix
    · apply Prod.ext
      · rfl
      · funext c
        exact (congrFun (retainedQuantum_switch d.target d.control) c).trans
          (Parents.qQ_point d c).symm

def Latent := {ψ : Qubit → ℂ // Normalized ψ} × Density Qubit
def latentMatrix (x : Latent) : CMatrix Wire Wire := switch x.1.val x.2.matrix
def Completed := Set.range latentMatrix
def quotient (x : Latent) : Completed := ⟨latentMatrix x, x, rfl⟩

theorem quotient_surjective : Function.Surjective quotient := by
  rintro ⟨W, x, hx⟩
  refine ⟨x, ?_⟩
  apply Subtype.ext
  exact hx

def dataLatent (d : Parents.Data) : Latent := (⟨d.target,d.normalized⟩,d.control)

theorem data_covered (d : Parents.Data) : latentMatrix (dataLatent d) = d.matrix := rfl

/-- Coverage is of the actual whole original matrix domain; no claim about
all Stage-2 embeddings, stages, protocols or physical targets is made. -/
theorem nominal_covered (W : Parents.Nominal) : ∃ x : Latent, latentMatrix x = W.val := by
  obtain ⟨d, hd⟩ := W.property
  exact ⟨dataLatent d, hd.symm⟩

theorem completeReadout_fiber_constant (x y : Latent)
    (h : latentMatrix x = latentMatrix y) :
    completeReadout (latentMatrix x) = completeReadout (latentMatrix y) := congrArg _ h

theorem branch_ne_zero (ψ : Qubit → ℂ) (hψ : Normalized ψ) (c : Qubit) :
    branch ψ c ≠ 0 := by
  intro hz
  have ht := branch_trace ψ hψ c
  rw [hz] at ht
  norm_num at ht

/-- The zero boundary control is mandatory: retained and native readouts
DO differ; the nonzero trace prevents concealing this as a convention. -/
theorem boundary_mismatch (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (c : Qubit) (hz : ρ.matrix c c = 0) :
    conditionalComb (switch ψ ρ.matrix) c = 0 ∧
      retainedQuantum (switch ψ ρ.matrix) c = branch ψ c ∧
      retainedQuantum (switch ψ ρ.matrix) c ≠ conditionalComb (switch ψ ρ.matrix) c := by
  have hn : conditionalComb (switch ψ ρ.matrix) c = 0 := by
    rw [conditionalComb_switch ψ hψ, if_pos hz]
  have hr := congrFun (retainedQuantum_switch ψ ρ) c
  refine ⟨hn, hr, ?_⟩
  rw [hr, hn]
  exact branch_ne_zero ψ hψ c

theorem present_sector_native_return (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (c : Qubit) (hc : ρ.matrix c c ≠ 0) :
    retainedQuantum (switch ψ ρ.matrix) c = conditionalComb (switch ψ ρ.matrix) c := by
  rw [conditionalComb_switch_nonzero ψ hψ ρ.matrix c hc]
  exact congrFun (retainedQuantum_switch ψ ρ) c

/-- Exact return criterion; it cannot be dropped at completed endpoints. -/
theorem retained_native_iff (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) :
    retainedQuantum (switch ψ ρ.matrix) = conditionalComb (switch ψ ρ.matrix) ↔
      ∀ c, ρ.matrix c c ≠ 0 := by
  constructor
  · intro h c hz
    exact (boundary_mismatch ψ hψ ρ c hz).2.2 (congrFun h c)
  · intro h
    funext c
    exact present_sector_native_return ψ hψ ρ c (h c)

theorem concrete_boundary_control (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    retainedQuantum (switch ψ (sectorDensity 1).matrix) 0 ≠
      conditionalComb (switch ψ (sectorDensity 1).matrix) 0 := by
  have hz : (sectorDensity 1).matrix 0 0 = 0 := by
    simp [sectorDensity_entry]
  exact (boundary_mismatch ψ hψ (sectorDensity 1) 0 hz).2.2

theorem targetKernel_continuous : Continuous targetKernel := by
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  simp only [targetKernel]
  fun_prop

theorem controlReadout_continuous : Continuous controlReadout := by
  apply continuous_pi
  intro c
  apply continuous_pi
  intro d
  simp only [controlReadout]
  fun_prop

theorem kernelBranch_continuous (c : Qubit) :
    Continuous (fun K : CMatrix Qubit Qubit => kernelBranch K c) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [kernelBranch]
  split_ifs <;> fun_prop

theorem retainedQuantum_continuous : Continuous retainedQuantum := by
  apply continuous_pi
  intro c
  exact (kernelBranch_continuous c).comp targetKernel_continuous

theorem sectorWeight_continuous : Continuous sectorWeight := by
  apply continuous_pi
  intro c
  change Continuous (fun W : CMatrix Wire Wire =>
    (∑ i : Wire, if i.2.2.2.2.2 = c ∧ i.2.2.2.2.2 = c then W i i else 0) / (4 : ℂ))
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  split_ifs <;> fun_prop

theorem completeReadout_continuous : Continuous completeReadout :=
  continuous_id.prodMk (controlReadout_continuous.prodMk
    (sectorWeight_continuous.prodMk retainedQuantum_continuous))

end SixBirdsQGGR.Process.C1FiniteFamily

/-! P1228 uncompiled mathematical SOURCE. The first import is the proposed
literal P1214 MatrixRecovery module, NOT an accepted object. Topology lives on
raw complex vectors/matrices and their ordinary finite products, never on the
Density proof structure. This file constructs the static compact completion
and density of the ENTIRE original positive-sector graph. No analytic-jet,
F43 application, Stage-2 coverage, D4 atomic-likelihood or full C1 claim. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise Topology
open Filter Set
namespace SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion
open SixBirdsQGGR.Process.C1FiniteFamily

abbrev ControlMatrix := CMatrix Qubit Qubit
abbrev RawWitness := (Qubit → ℂ) × ControlMatrix

def Targets : Set (Qubit → ℂ) := {ψ | Normalized ψ}
def Controls : Set ControlMatrix := {ρ | ρ.PosSemidef ∧ Matrix.trace ρ = 1}
def Witnesses : Set RawWitness := Targets ×ˢ Controls

def rawSwitch (x : RawWitness) : CMatrix Wire Wire := switch x.1 x.2
def MatrixImage : Set (CMatrix Wire Wire) := rawSwitch '' Witnesses
def OriginalMatrices : Set (CMatrix Wire Wire) := Set.range Parents.Data.matrix

def RetainedGraph : Set Payload := completeReadout '' MatrixImage

def originalPayload (d : Parents.Data) : Payload :=
  (d.matrix,d.control.matrix,Parents.qG d.point,Parents.qQ d.point)
def OriginalGraph : Set Payload := Set.range originalPayload

/-- A proof record is populated from the actual raw PSD and trace equations;
there is no topology on this record and no compactness/validity assumption. -/
def densityOf (ρ : ControlMatrix) (hρ : ρ ∈ Controls) : Density Qubit :=
  ⟨ρ,hρ.1,hρ.2⟩

lemma density_mem_controls (ρ : Density Qubit) : ρ.matrix ∈ Controls :=
  ⟨ρ.positive,ρ.trace_one⟩

lemma sector_control_mem (c : Qubit) : (sectorDensity c).matrix ∈ Controls :=
  density_mem_controls (sectorDensity c)

theorem zero_diagonal_endpoint_covered :
    ∃ ρ ∈ Controls, ρ 0 0 = 0 ∧ ρ 1 1 = 1 := by
  refine ⟨(sectorDensity 1).matrix,sector_control_mem 1,?_,?_⟩ <;>
    simp [sectorDensity_entry]

/-- Closedness follows from the ACTUAL finite quadratic forms, not a
necessary-only determinant relaxation or a positivity-recognition field. -/
theorem posSemidef_isClosed : IsClosed {ρ : ControlMatrix | ρ.PosSemidef} := by
  have hH : IsClosed {ρ : ControlMatrix | ρ.IsHermitian} := by
    simp only [Matrix.IsHermitian.ext_iff, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by fun_prop) (by fun_prop)
  have hQ : IsClosed {ρ : ControlMatrix | ∀ x : Qubit → ℂ,
      0 ≤ star x ⬝ᵥ (ρ *ᵥ x)} := by
    simp only [Complex.nonneg_iff, Set.setOf_forall, Set.setOf_and]
    apply isClosed_iInter
    intro x
    apply IsClosed.inter
    · exact isClosed_le continuous_const (by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop)
    · exact isClosed_eq continuous_const (by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop)
  simpa only [Matrix.posSemidef_iff_dotProduct_mulVec, Set.setOf_and] using hH.inter hQ

theorem controls_isClosed : IsClosed Controls := by
  exact posSemidef_isClosed.inter (isClosed_eq (by
    change Continuous (fun ρ : ControlMatrix => ∑ c : Qubit, ρ c c)
    fun_prop) continuous_const)

theorem targets_isClosed : IsClosed Targets := by
  exact isClosed_eq (by
    change Continuous (fun ψ : Qubit → ℂ => ∑ a, star (ψ a) * ψ a)
    fun_prop) continuous_const

/-- All diagonal boundaries are retained: real, nonnegative and at most one. -/
lemma controls_diagonal (ρ : ControlMatrix) (hρ : ρ ∈ Controls) (c : Qubit) :
    0 ≤ (ρ c c).re ∧ (ρ c c).im = 0 ∧ (ρ c c).re ≤ 1 := by
  have h0 := Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := (0 : Qubit)))
  have h1 := Complex.nonneg_iff.mp (hρ.1.diag_nonneg (i := (1 : Qubit)))
  have ht : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have h := congrArg Complex.re hρ.2
    simpa [Matrix.trace, Fin.sum_univ_two] using h
  fin_cases c
  · refine ⟨h0.1,h0.2.symm,?_⟩
    change (ρ 0 0).re ≤ 1
    linarith only [ht,h1.1]
  · refine ⟨h1.1,h1.2.symm,?_⟩
    change (ρ 1 1).re ≤ 1
    linarith only [ht,h0.1]

/-- A necessary bound is sufficient here ONLY for boundedness. Exact PSD
membership is still independently imposed by Controls and its closed proof. -/
lemma controls_offdiag_sq (ρ : ControlMatrix) (hρ : ρ ∈ Controls) :
    ‖ρ 0 1‖ ^ 2 ≤ (ρ 0 0).re * (ρ 1 1).re := by
  have h10 : ρ 1 0 = star (ρ 0 1) := (hρ.1.isHermitian.apply 1 0).symm
  have hd := (Complex.nonneg_iff.mp hρ.1.det_nonneg).1
  have hi0 := (controls_diagonal ρ hρ 0).2.1
  have hi1 := (controls_diagonal ρ hρ 1).2.1
  simp only [Matrix.det_fin_two, h10, Complex.sub_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, hi0, hi1] at hd
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith

lemma controls_diag_norm_le (ρ : ControlMatrix) (hρ : ρ ∈ Controls) (c : Qubit) :
    ‖ρ c c‖ ≤ 1 := by
  have hd := controls_diagonal ρ hρ c
  have he : ρ c c = ((ρ c c).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hd.2.1
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd.1]
  exact hd.2.2

lemma controls_entry_norm_le (ρ : ControlMatrix) (hρ : ρ ∈ Controls)
    (c d : Qubit) : ‖ρ c d‖ ≤ 1 := by
  have h0 := controls_diagonal ρ hρ 0
  have h1 := controls_diagonal ρ hρ 1
  have hoff : ‖ρ 0 1‖ ≤ 1 := by
    have hsq := controls_offdiag_sq ρ hρ
    have hprod : (ρ 0 0).re * (ρ 1 1).re ≤ 1 :=
      (mul_le_mul h0.2.2 h1.2.2 h1.1 (by norm_num)).trans (by norm_num)
    nlinarith [norm_nonneg (ρ 0 1)]
  fin_cases c <;> fin_cases d
  · exact controls_diag_norm_le ρ hρ 0
  · exact hoff
  · change ‖ρ 1 0‖ ≤ 1
    rw [(hρ.1.isHermitian.apply 1 0).symm,norm_star]
    exact hoff
  · exact controls_diag_norm_le ρ hρ 1

lemma normalized_norm_sq (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by
  have h := congrArg Complex.re hψ
  simpa [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply,
    Complex.mul_re, Complex.star_def] using h

lemma target_entry_norm_le (ψ : Qubit → ℂ) (hψ : ψ ∈ Targets) (a : Qubit) :
    ‖ψ a‖ ≤ 1 := by
  have h := normalized_norm_sq ψ hψ
  fin_cases a
  · change ‖ψ 0‖ ≤ 1
    nlinarith only [h,sq_nonneg ‖ψ 1‖,norm_nonneg (ψ 0)]
  · change ‖ψ 1‖ ≤ 1
    nlinarith only [h,sq_nonneg ‖ψ 0‖,norm_nonneg (ψ 1)]

/-- These are ordinary finite Pi norms, with their ordinary coordinate
 topology. No operator norm or undeclared Density norm is substituted. -/
theorem controls_isBounded : Bornology.IsBounded Controls := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1,fun ρ hρ => ?_⟩
  exact (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (controls_entry_norm_le ρ hρ)

theorem targets_isBounded : Bornology.IsBounded Targets := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨1,fun ψ hψ => ?_⟩
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (target_entry_norm_le ψ hψ)

theorem controls_isCompact : IsCompact Controls := by
  apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset controls_isClosed
  intro ρ hρ c d
  simpa only [Metric.mem_closedBall,dist_zero_right] using controls_entry_norm_le ρ hρ c d

theorem targets_isCompact : IsCompact Targets := by
  apply (isCompact_univ_pi (fun _ : Qubit => isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset targets_isClosed
  intro ψ hψ a _
  simpa only [Metric.mem_closedBall,dist_zero_right] using target_entry_norm_le ψ hψ a

theorem witnesses_isCompact : IsCompact Witnesses :=
  targets_isCompact.prod controls_isCompact

/-- The actual coherently represented 64x64 switch, on the full raw domain. -/
theorem rawSwitch_continuous : Continuous rawSwitch := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [rawSwitch,switch_entry,amplitude,gamma]
  split_ifs <;> fun_prop

theorem matrixImage_isCompact : IsCompact MatrixImage :=
  witnesses_isCompact.image rawSwitch_continuous

theorem matrixImage_isClosed : IsClosed MatrixImage := matrixImage_isCompact.isClosed

theorem retainedGraph_isCompact : IsCompact RetainedGraph :=
  matrixImage_isCompact.image completeReadout_continuous

theorem retainedGraph_isClosed : IsClosed RetainedGraph := retainedGraph_isCompact.isClosed

/-- This image is exactly the complete retained graph, not an arbitrary
compact envelope with unpopulated validity/target fields. -/
theorem retainedGraph_mem_iff (y : Payload) :
    y ∈ RetainedGraph ↔ y.1 ∈ MatrixImage ∧ y = completeReadout y.1 := by
  constructor
  · rintro ⟨W,hW,rfl⟩
    exact ⟨hW,rfl⟩
  · rintro ⟨hW,hy⟩
    exact ⟨y.1,hW,hy.symm⟩

/-- Exact all-target/all-density coverage, without topology on Density. -/
theorem switch_mem_matrixImage (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) : switch ψ ρ.matrix ∈ MatrixImage :=
  ⟨(ψ,ρ.matrix),⟨hψ,density_mem_controls ρ⟩,rfl⟩

theorem matrixImage_eq_completed : MatrixImage = Completed := by
  ext W
  constructor
  · rintro ⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,hW⟩
    exact ⟨(⟨ψ,hψ⟩,densityOf ρ hρ),hW⟩
  · rintro ⟨⟨⟨ψ,hψ⟩,ρ⟩,hW⟩
    exact ⟨(ψ,ρ.matrix),⟨hψ,density_mem_controls ρ⟩,hW⟩

theorem originalMatrices_subset : OriginalMatrices ⊆ MatrixImage := by
  rintro W ⟨d,rfl⟩
  exact switch_mem_matrixImage d.target d.normalized d.control

theorem every_nominal_covered (W : Parents.Nominal) : W.val ∈ MatrixImage := by
  obtain ⟨d,hd⟩ := W.property
  rw [hd]
  exact originalMatrices_subset ⟨d,rfl⟩

theorem originalPayload_eq_readout (d : Parents.Data) :
    originalPayload d = completeReadout d.matrix :=
  (completeReadout_point d).symm

theorem originalGraph_subset : OriginalGraph ⊆ RetainedGraph := by
  rintro y ⟨d,rfl⟩
  rw [originalPayload_eq_readout]
  exact ⟨d.matrix,originalMatrices_subset ⟨d,rfl⟩,rfl⟩

/-- Every completed represented point has genuine inherited matrix validity.
These proofs do not certify all analytic/Stage-2 validity or likelihood data. -/
theorem matrixImage_valid (W : CMatrix Wire Wire) (hW : W ∈ MatrixImage) :
    W.PosSemidef ∧ Matrix.trace W = 4 ∧ ProjectorValid W ∧ ProbabilityValid W := by
  obtain ⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,rfl⟩ := hW
  let d := densityOf ρ hρ
  exact ⟨switch_positive ψ d,switch_trace ψ hψ d,
    switch_projector_valid ψ hψ d,switch_probability_valid ψ hψ d⟩

/-- Maximally mixed CONTROL only, not a restriction on any input control. -/
def halfMatrix : ControlMatrix := (1/2 : ℝ) • (1 : ControlMatrix)

lemma halfMatrix_mem : halfMatrix ∈ Controls := by
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1/2),?_⟩
  norm_num [halfMatrix,Matrix.trace,Fin.sum_univ_two]

lemma halfMatrix_diag (c : Qubit) : halfMatrix c c = (1/2 : ℂ) := by
  norm_num [halfMatrix,Complex.real_smul]

def regularize (ρ : ControlMatrix) (e : ℝ) : ControlMatrix :=
  (1-e) • ρ + e • halfMatrix

lemma regularize_mem (ρ : ControlMatrix) (hρ : ρ ∈ Controls) (e : ℝ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) : regularize ρ e ∈ Controls := by
  refine ⟨(hρ.1.smul (sub_nonneg.mpr he1)).add (halfMatrix_mem.1.smul he0),?_⟩
  change Matrix.trace ((1-e) • ρ + e • halfMatrix) = 1
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,hρ.2,halfMatrix_mem.2]
  rw [← add_smul]
  simp

/-- Strict positivity of BOTH diagonal real parts is DERIVED at every
regularization, including original rho00=0 or rho11=0. -/
lemma regularize_diag_formula (ρ : ControlMatrix) (e : ℝ) (c : Qubit) :
    (regularize ρ e c c).re = (1-e) * (ρ c c).re + e/2 := by
  simp [regularize,halfMatrix_diag,Complex.real_smul,Complex.mul_re] <;> ring

lemma regularize_diag_lower (ρ : ControlMatrix) (hρ : ρ ∈ Controls) (e : ℝ)
    (he1 : e ≤ 1) (c : Qubit) : e/2 ≤ (regularize ρ e c c).re := by
  have hprod : 0 ≤ (1-e) * (ρ c c).re :=
    mul_nonneg (sub_nonneg.mpr he1) (controls_diagonal ρ hρ c).1
  rw [regularize_diag_formula]
  linarith

lemma regularize_diag_pos (ρ : ControlMatrix) (hρ : ρ ∈ Controls) (e : ℝ)
    (he0 : 0 < e) (he1 : e < 1) (c : Qubit) :
    0 < (regularize ρ e c c).re := by
  have h := regularize_diag_lower ρ hρ e he1.le c
  linarith

lemma regularize_diag_nonzero (ρ : ControlMatrix) (hρ : ρ ∈ Controls) (e : ℝ)
    (he0 : 0 < e) (he1 : e < 1) (c : Qubit) : regularize ρ e c c ≠ 0 := by
  intro hz
  have hp := regularize_diag_pos ρ hρ e he0 he1 c
  rw [hz] at hp
  norm_num at hp

theorem regularize_continuous (ρ : ControlMatrix) : Continuous (regularize ρ) := by
  unfold regularize
  fun_prop

lemma regularize_zero (ρ : ControlMatrix) : regularize ρ 0 = ρ := by
  simp [regularize]

/-- A genuine positive real sequence, tending to zero; not a rational
surrogate for the matrix domain, which remains all complex densities. -/
def epsilon (n : ℕ) : ℝ := (1 / ((n : ℝ)+1)) / 2

lemma epsilon_pos (n : ℕ) : 0 < epsilon n := by
  unfold epsilon
  positivity

lemma epsilon_lt_one (n : ℕ) : epsilon n < 1 := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hd : (0 : ℝ) < (n : ℝ)+1 := by linarith
  have hh : (1 : ℝ) / ((n : ℝ)+1) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  unfold epsilon
  linarith

lemma epsilon_tendsto : Tendsto epsilon atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [epsilon,zero_div] using h.div_const 2

lemma regularize_tendsto (ρ : ControlMatrix) :
    Tendsto (fun n => regularize ρ (epsilon n)) atTop (𝓝 ρ) := by
  have h := (regularize_continuous ρ).continuousAt.tendsto.comp epsilon_tendsto
  simpa only [regularize_zero] using h

/-- Every approximant supplies ACTUAL original Parents.Data. No nonzero
sector, analytic validity, compactness or native-return field is assumed. -/
def approximant (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : ControlMatrix) (hρ : ρ ∈ Controls) (n : ℕ) : Parents.Data where
  target := ψ
  normalized := hψ
  control := densityOf (regularize ρ (epsilon n))
    (regularize_mem ρ hρ (epsilon n) (epsilon_pos n).le (epsilon_lt_one n).le)
  nonzero := regularize_diag_nonzero ρ hρ (epsilon n) (epsilon_pos n) (epsilon_lt_one n)

lemma approximant_matrix (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : ControlMatrix) (hρ : ρ ∈ Controls) (n : ℕ) :
    (approximant ψ hψ ρ hρ n).matrix = switch ψ (regularize ρ (epsilon n)) := rfl

theorem approximant_matrix_tendsto (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : ControlMatrix) (hρ : ρ ∈ Controls) :
    Tendsto (fun n => (approximant ψ hψ ρ hρ n).matrix) atTop (𝓝 (switch ψ ρ)) := by
  simp only [approximant_matrix]
  have hp : Tendsto (fun n : ℕ => (ψ,regularize ρ (epsilon n))) atTop (𝓝 (ψ,ρ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => ψ) atTop (𝓝 ψ)).prodMk_nhds
      (regularize_tendsto ρ)
  have hs : Tendsto (fun n : ℕ => rawSwitch (ψ,regularize ρ (epsilon n)))
      atTop (𝓝 (rawSwitch (ψ,ρ))) :=
    (rawSwitch_continuous.tendsto (ψ,ρ)).comp hp
  exact hs

/-- The limit is the FULL retained payload, including recovered control and
all complex coherences, not only W, sector weights or selected branch tests. -/
theorem approximant_payload_tendsto (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : ControlMatrix) (hρ : ρ ∈ Controls) :
    Tendsto (fun n => originalPayload (approximant ψ hψ ρ hρ n)) atTop
      (𝓝 (completeReadout (switch ψ ρ))) := by
  simpa only [originalPayload_eq_readout] using
    completeReadout_continuous.continuousAt.tendsto.comp
      (approximant_matrix_tendsto ψ hψ ρ hρ)

/-- Density is proved by the actual regularizations, in both directions. -/
theorem matrixImage_eq_closure_original : MatrixImage = closure OriginalMatrices := by
  apply Set.Subset.antisymm
  · rintro W ⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,rfl⟩
    exact mem_closure_of_tendsto (approximant_matrix_tendsto ψ hψ ρ hρ)
      (Filter.Eventually.of_forall fun n => ⟨approximant ψ hψ ρ hρ n,rfl⟩)
  · exact closure_minimal originalMatrices_subset matrixImage_isClosed

theorem retainedGraph_eq_closure_original : RetainedGraph = closure OriginalGraph := by
  apply Set.Subset.antisymm
  · rintro y ⟨W,⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,rfl⟩,rfl⟩
    exact mem_closure_of_tendsto (approximant_payload_tendsto ψ hψ ρ hρ)
      (Filter.Eventually.of_forall fun n => ⟨approximant ψ hψ ρ hρ n,rfl⟩)
  · exact closure_minimal originalGraph_subset retainedGraph_isClosed

/-- The witness set and both images are actually inhabited. -/
theorem witnesses_nonempty : Witnesses.Nonempty :=
  ⟨(Parents.basisTarget 0,halfMatrix),Parents.basisTarget_normalized 0,halfMatrix_mem⟩

theorem matrixImage_nonempty : MatrixImage.Nonempty := by
  obtain ⟨x,hx⟩ := witnesses_nonempty
  exact ⟨rawSwitch x,x,hx,rfl⟩

theorem retainedGraph_nonempty : RetainedGraph.Nonempty := by
  obtain ⟨W,hW⟩ := matrixImage_nonempty
  exact ⟨completeReadout W,W,hW,rfl⟩

/-- Native boundary conditioning remains zero, while the actual retained
branch is nonzero. Static graph closure NEVER silently changes this law. -/
theorem completed_boundary_mismatch (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (c : Qubit) (hz : ρ.matrix c c = 0) :
    switch ψ ρ.matrix ∈ MatrixImage ∧
    completeReadout (switch ψ ρ.matrix) ∈ RetainedGraph ∧
    conditionalComb (switch ψ ρ.matrix) c = 0 ∧
    retainedQuantum (switch ψ ρ.matrix) c = branch ψ c ∧
    retainedQuantum (switch ψ ρ.matrix) c ≠ conditionalComb (switch ψ ρ.matrix) c := by
  have hW := switch_mem_matrixImage ψ hψ ρ
  exact ⟨hW,⟨switch ψ ρ.matrix,hW,rfl⟩,boundary_mismatch ψ hψ ρ c hz⟩

theorem concrete_completed_boundary (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    switch ψ (sectorDensity 1).matrix ∈ MatrixImage ∧
    retainedQuantum (switch ψ (sectorDensity 1).matrix) 0 ≠
      conditionalComb (switch ψ (sectorDensity 1).matrix) 0 :=
  ⟨switch_mem_matrixImage ψ hψ (sectorDensity 1),concrete_boundary_control ψ hψ⟩

end SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion

/-! P1241 uncompiled SOURCE. The first import is proposed literal P1228,
not an accepted object. ALL normalized complex targets and ALL PSD trace1
controls occur. The fixed exponential clock is physically legal for t>=0.
No legal two-sided boundary realizer or original Stage2 coverage is asserted. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise
namespace SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow
open SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion

abbrev M := CMatrix Wire Wire
def off (W : M) : M := W - dephase W
def generator (W : M) : M := dephase W - W
def blend (s : ℝ) (W : M) : M := dephase W + s • off W
def flow (t : ℝ) (W : M) : M := blend (Real.exp (-t)) W
def controlOff (ρ : CMatrix Qubit Qubit) := ρ - diagonalControl ρ
def controlBlend (s : ℝ) (ρ : CMatrix Qubit Qubit) :=
  diagonalControl ρ + s • controlOff ρ

lemma off_entry (W : M) (i j : Wire) :
    off W i j = if i.2.2.2.2.2 = j.2.2.2.2.2 then 0 else W i j := by
  by_cases h : i.2.2.2.2.2 = j.2.2.2.2.2 <;> simp [off,dephase,h]

lemma blend_entry (s : ℝ) (W : M) (i j : Wire) :
    blend s W i j = if i.2.2.2.2.2 = j.2.2.2.2.2 then W i j else (s : ℂ)*W i j := by
  by_cases h : i.2.2.2.2.2 = j.2.2.2.2.2 <;>
    simp [blend,off_entry,dephase,h,Complex.real_smul]

lemma blend_zero (W : M) : blend 0 W = dephase W := by simp [blend]
lemma blend_one (W : M) : blend 1 W = W := by simp [blend,off]

lemma dephase_blend (s : ℝ) (W : M) : dephase (blend s W) = dephase W := by
  ext i j
  by_cases h : i.2.2.2.2.2 = j.2.2.2.2.2 <;> simp [dephase,blend_entry,h]

lemma blend_mul (s r : ℝ) (W : M) : blend s (blend r W) = blend (s*r) W := by
  ext i j
  by_cases h : i.2.2.2.2.2 = j.2.2.2.2.2 <;> simp [blend_entry,h] <;> ring

lemma flow_zero (W : M) : flow 0 W = W := by simp [flow,blend_one]

theorem flow_add (t s : ℝ) (W : M) : flow t (flow s W) = flow (t+s) W := by
  simp only [flow,blend_mul,neg_add_rev,Real.exp_add]
  rw [mul_comm]

lemma flow_dephase (t : ℝ) (W : M) : flow t (dephase W) = dephase W := by
  simp [flow,blend,off,dephase_idempotent]

lemma dephase_flow (t : ℝ) (W : M) : dephase (flow t W) = dephase W :=
  dephase_blend _ _

lemma generator_eq_neg_off (W : M) : generator W = -off W := by
  simp [generator,off]

lemma flow_sub_endpoint (t : ℝ) (W : M) :
    flow t W - dephase W = Real.exp (-t) • off W := by simp [flow,blend]

lemma controlBlend_diag (s : ℝ) (ρ : CMatrix Qubit Qubit) (c : Qubit) :
    controlBlend s ρ c c = ρ c c := by simp [controlBlend,controlOff,diagonalControl]

lemma controlBlend_trace (s : ℝ) (ρ : CMatrix Qubit Qubit) :
    Matrix.trace (controlBlend s ρ) = Matrix.trace ρ := by
  simp only [Matrix.trace,Matrix.diag_apply,controlBlend_diag]

lemma controlBlend_one (ρ : CMatrix Qubit Qubit) : controlBlend 1 ρ = ρ := by
  unfold controlBlend controlOff
  module

lemma blend_switch (s : ℝ) (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    blend s (switch ψ ρ) = switch ψ (controlBlend s ρ) := by
  ext i j
  by_cases h : i.2.2.2.2.2 = j.2.2.2.2.2
  · simp [blend_entry,h,switch_entry,controlBlend,controlOff,diagonalControl,
      Matrix.diagonal_apply,h]
  · simp [blend_entry,h,switch_entry,controlBlend,controlOff,diagonalControl,
      Matrix.diagonal_apply,h,Complex.real_smul] <;> ring

def controlDensity (ρ : Density Qubit) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : Density Qubit :=
  Density.mix s h0 h1 ρ (diagonalDensity ρ)

lemma controlDensity_matrix (ρ : Density Qubit) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (controlDensity ρ s h0 h1).matrix = controlBlend s ρ.matrix := by
  ext c d
  simp [controlDensity,Density.mix,diagonalDensity,controlBlend,controlOff,Complex.real_smul]
  ring

lemma clock_mem_unit (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

def densityAt (ρ : Density Qubit) (t : ℝ) (ht : 0 ≤ t) : Density Qubit :=
  controlDensity ρ (Real.exp (-t)) (clock_mem_unit t ht).1 (clock_mem_unit t ht).2

lemma flow_switch (ψ : Qubit → ℂ) (ρ : Density Qubit) (t : ℝ) (ht : 0 ≤ t) :
    flow t (switch ψ ρ.matrix) = switch ψ (densityAt ρ t ht).matrix := by
  rw [flow,blend_switch,densityAt,controlDensity_matrix]

lemma densityAt_diag (ρ : Density Qubit) (t : ℝ) (ht : 0 ≤ t) (c : Qubit) :
    (densityAt ρ t ht).matrix c c = ρ.matrix c c := by
  rw [densityAt,controlDensity_matrix,controlBlend_diag]

theorem blend_mem_image (W : M) (hW : W ∈ MatrixImage) (s : ℝ)
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : blend s W ∈ MatrixImage := by
  obtain ⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,rfl⟩ := hW
  let d := densityOf ρ hρ
  have he : blend s (switch ψ ρ) = switch ψ (controlDensity d s h0 h1).matrix := by
    rw [controlDensity_matrix,blend_switch]
    rfl
  change blend s (switch ψ ρ) ∈ MatrixImage
  rw [he]
  exact switch_mem_matrixImage ψ hψ _

theorem flow_mem_image (W : M) (hW : W ∈ MatrixImage) (t : ℝ) (ht : 0 ≤ t) :
    flow t W ∈ MatrixImage :=
  blend_mem_image W hW _ (clock_mem_unit t ht).1 (clock_mem_unit t ht).2

theorem endpoint_mem_image (W : M) (hW : W ∈ MatrixImage) : dephase W ∈ MatrixImage := by
  simpa only [blend_zero] using blend_mem_image W hW 0 (by norm_num) (by norm_num)

theorem flow_valid (W : M) (hW : W ∈ MatrixImage) (t : ℝ) (ht : 0 ≤ t) :
    (flow t W).PosSemidef ∧ Matrix.trace (flow t W) = 4 ∧
      ProjectorValid (flow t W) ∧ ProbabilityValid (flow t W) :=
  matrixImage_valid _ (flow_mem_image W hW t ht)

theorem native_parents_constant (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (t : ℝ) (ht : 0 ≤ t) :
    sectorWeight (flow t (switch ψ ρ.matrix)) = sectorWeight (switch ψ ρ.matrix) ∧
    conditionalComb (flow t (switch ψ ρ.matrix)) = conditionalComb (switch ψ ρ.matrix) := by
  rw [flow_switch ψ ρ t ht]
  constructor <;> funext c
  · rw [sectorWeight_switch ψ hψ,sectorWeight_switch ψ hψ,densityAt_diag]
  · rw [conditionalComb_switch ψ hψ,conditionalComb_switch ψ hψ,densityAt_diag]

def dataAt (d : Parents.Data) (t : ℝ) (ht : 0 ≤ t) : Parents.Data where
  target := d.target
  normalized := d.normalized
  control := densityAt d.control t ht
  nonzero := by intro c; rw [densityAt_diag]; exact d.nonzero c

lemma dataAt_matrix (d : Parents.Data) (t : ℝ) (ht : 0 ≤ t) :
    (dataAt d t ht).matrix = flow t d.matrix := (flow_switch d.target d.control t ht).symm

def endpointData (d : Parents.Data) : Parents.Data where
  target := d.target
  normalized := d.normalized
  control := diagonalDensity d.control
  nonzero := by simpa [diagonalDensity,diagonalControl] using d.nonzero

lemma endpointData_matrix (d : Parents.Data) : (endpointData d).matrix = dephase d.matrix :=
  (dephase_switch d.target d.control.matrix).symm

theorem original_native_endpoint_return (d : Parents.Data) :
    Parents.qG (endpointData d).point = Parents.qG d.point ∧
    Parents.qQ (endpointData d).point = Parents.qQ d.point := by
  constructor <;> funext c
  · simp [Parents.qG_point,endpointData,diagonalDensity,diagonalControl]
  · rw [Parents.qQ_point,Parents.qQ_point]
    rfl

theorem absent_sector_stays_zero (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (c : Qubit) (hz : ρ.matrix c c = 0) (t : ℝ) (ht : 0 ≤ t) :
    conditionalComb (flow t (switch ψ ρ.matrix)) c = 0 ∧
    retainedQuantum (flow t (switch ψ ρ.matrix)) c ≠ 0 := by
  rw [flow_switch ψ ρ t ht]
  have hzero : (densityAt ρ t ht).matrix c c = 0 := (densityAt_diag ρ t ht c).trans hz
  have h := boundary_mismatch ψ hψ (densityAt ρ t ht) c hzero
  exact ⟨h.1,by simpa only [h.1] using h.2.2⟩

lemma dephase_continuous : Continuous (dephase : M → M) := by
  apply continuous_pi; intro i
  apply continuous_pi; intro j
  simp only [dephase]
  split_ifs <;> fun_prop

def LawJets : Set (M × M) := (fun W => (W,generator W)) '' MatrixImage

theorem lawJets_isCompact : IsCompact LawJets :=
  matrixImage_isCompact.image (continuous_id.prodMk (dephase_continuous.sub continuous_id))

theorem lawJets_isClosed : IsClosed LawJets := lawJets_isCompact.isClosed

theorem lawJets_mem_iff (W V : M) :
    (W,V) ∈ LawJets ↔ W ∈ MatrixImage ∧ V = generator W := by
  constructor
  · rintro ⟨X,hX,h⟩
    have hx := congrArg Prod.fst h
    have hv := congrArg Prod.snd h
    simp only at hx hv
    subst X
    exact ⟨hX,hv.symm⟩
  · rintro ⟨hW,rfl⟩
    exact ⟨W,hW,rfl⟩

end SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow

/-! P1241 SOURCE only. Clock analyticity is ambient analyticity for a fixed
seed; physical legality is asserted ONLY for t>=0. No holomorphic dependence
on the conjugated target parameter and no all-physical-jets closure claim. -/
noncomputable section
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise Topology
namespace SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow
open SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion
open Filter

section ScalarClock
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineExp (a b : E) (t : ℝ) : E := a + Real.exp (-t) • b
def affineJet (a b : E) (n : ℕ) (t : ℝ) : E :=
  (if n=0 then a else 0) + (((-1 : ℝ)^n * Real.exp (-t)) • b)

theorem affineJet_hasDerivAt (a b : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (affineJet a b n) (affineJet a b (n+1) t) t := by
  have hs : HasDerivAt (fun x : ℝ => (-1 : ℝ)^n * Real.exp (-x))
      ((-1 : ℝ)^(n+1) * Real.exp (-t)) t := by
    convert ((hasDerivAt_neg t).exp.const_mul ((-1 : ℝ)^n)) using 1 <;>
      simp only [pow_succ] <;> ring
  have hnext : affineJet a b (n+1) t = (((-1 : ℝ)^(n+1) * Real.exp (-t)) • b) := by
    simp only [affineJet,Nat.add_one_ne_zero,if_false,zero_add]
  rw [hnext]
  exact (hs.smul_const b).const_add (if n=0 then a else 0)

theorem affineExp_iteratedDeriv (a b : E) (n : ℕ) :
    iteratedDeriv n (affineExp a b) = affineJet a b n := by
  induction n with
  | zero => funext t; simp [affineExp,affineJet]
  | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      funext t
      exact (affineJet_hasDerivAt a b n t).deriv

lemma affineJet_succ_norm (a b : E) (n : ℕ) (t : ℝ) :
    ‖affineJet a b (n+1) t‖ = Real.exp (-t) * ‖b‖ := by
  simp [affineJet,norm_smul,norm_mul,norm_pow,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos (-t))]

theorem affineExp_analytic (a b : E) (t : ℝ) : AnalyticAt ℝ (affineExp a b) t := by
  unfold affineExp
  fun_prop

end ScalarClock

theorem flow_hasDerivAt (W : M) (t : ℝ) :
    HasDerivAt (fun s => flow s W) ((-Real.exp (-t)) • off W) t := by
  have hs : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa only [mul_neg_one] using (hasDerivAt_neg t).exp
  exact (hs.smul_const (off W)).const_add (dephase W)

theorem flow_analytic (W : M) (t : ℝ) : AnalyticAt ℝ (fun s => flow s W) t :=
  affineExp_analytic (dephase W) (off W) t

theorem flow_ode (W : M) (t : ℝ) :
    HasDerivAt (fun s => flow s W) (generator (flow t W)) t := by
  have he : generator (flow t W) = (-Real.exp (-t)) • off W := by
    change dephase (flow t W) - flow t W = _
    rw [dephase_flow]
    change dephase W - (dephase W + Real.exp (-t) • off W) = _
    module
  rw [he]
  exact flow_hasDerivAt W t

theorem every_lawJet_forward_realizer (W V : M) (h : (W,V) ∈ LawJets) :
    ∃ f : ℝ → M, f 0 = W ∧ HasDerivAt f V 0 ∧
      (∀ t, AnalyticAt ℝ f t) ∧ (∀ t, 0 ≤ t → f t ∈ MatrixImage) := by
  obtain ⟨hW,rfl⟩ := (lawJets_mem_iff W V).mp h
  refine ⟨fun t => flow t W,flow_zero W,?_,flow_analytic W,fun t ht => flow_mem_image W hW t ht⟩
  simpa [flow_zero] using flow_ode W 0

lemma amplitude_norm_le_one (ψ : Qubit → ℂ) (hψ : Normalized ψ) (i : Wire) :
    ‖amplitude ψ i‖ ≤ 1 := by
  simp only [amplitude,gamma]
  split_ifs <;> first | exact target_entry_norm_le ψ hψ _ | norm_num

lemma switch_entry_norm_le_one (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (i j : Wire) : ‖switch ψ ρ.matrix i j‖ ≤ 1 := by
  rw [switch_entry,norm_mul,norm_mul,norm_star]
  have ha := amplitude_norm_le_one ψ hψ i
  have hb := amplitude_norm_le_one ψ hψ j
  have hc := controls_entry_norm_le ρ.matrix (density_mem_controls ρ)
    i.2.2.2.2.2 j.2.2.2.2.2
  calc
    ‖amplitude ψ i‖ * ‖ρ.matrix i.2.2.2.2.2 j.2.2.2.2.2‖ * ‖amplitude ψ j‖
        ≤ 1*1*1 := by gcongr
    _ = 1 := by norm_num

theorem matrixImage_norm_le_one (W : M) (hW : W ∈ MatrixImage) : ‖W‖ ≤ 1 := by
  obtain ⟨⟨ψ,ρ⟩,⟨hψ,hρ⟩,rfl⟩ := hW
  exact (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (switch_entry_norm_le_one ψ hψ (densityOf ρ hρ))

lemma off_norm_le (W : M) : ‖off W‖ ≤ ‖W‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg W)).mpr
  intro i j
  rw [off_entry]
  split_ifs
  · simpa using norm_nonneg W
  · exact Matrix.norm_entry_le_entrywise_sup_norm W

lemma blend_sub (s : ℝ) (W Z : M) : blend s W-blend s Z = blend s (W-Z) := by
  ext i j
  by_cases h : i.2.2.2.2.2 = j.2.2.2.2.2 <;> simp [blend_entry,h,mul_sub]

lemma blend_norm_le (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (W : M) : ‖blend s W‖ ≤ ‖W‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg W)).mpr
  intro i j
  rw [blend_entry]
  split_ifs
  · exact Matrix.norm_entry_le_entrywise_sup_norm W
  · calc
      ‖(s : ℂ)*W i j‖ = s*‖W i j‖ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
      _ ≤ 1*‖W‖ := mul_le_mul h1 (Matrix.norm_entry_le_entrywise_sup_norm W)
        (norm_nonneg _) (by norm_num)
      _ = ‖W‖ := one_mul _

theorem flow_contractive (W Z : M) (t : ℝ) (ht : 0 ≤ t) :
    ‖flow t W-flow t Z‖ ≤ ‖W-Z‖ := by
  rw [flow,flow,blend_sub]
  exact blend_norm_le _ (clock_mem_unit t ht).1 (clock_mem_unit t ht).2 _

theorem all_orders_uniform (W : M) (hW : W ∈ MatrixImage) (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv (n+1) (fun s => flow s W) t‖ ≤ Real.exp (-t) := by
  change ‖iteratedDeriv (n+1) (affineExp (dephase W) (off W)) t‖ ≤ _
  rw [affineExp_iteratedDeriv,affineJet_succ_norm]
  have hb : ‖off W‖ ≤ 1 := (off_norm_le W).trans (matrixImage_norm_le_one W hW)
  simpa using mul_le_mul_of_nonneg_left hb (Real.exp_pos (-t)).le

theorem all_orders_physical_uniform (W : M) (hW : W ∈ MatrixImage)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖iteratedDeriv (n+1) (fun s => flow s W) t‖ ≤ 1 :=
  (all_orders_uniform W hW n t).trans (clock_mem_unit t ht).2

theorem matrix_tail_exact (W : M) (t : ℝ) :
    ‖flow t W - dephase W‖ = Real.exp (-t) * ‖off W‖ := by
  rw [flow_sub_endpoint,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem matrix_tail_bound (W : M) (hW : W ∈ MatrixImage) (t : ℝ) :
    ‖flow t W - dephase W‖ ≤ Real.exp (-t) := by
  rw [matrix_tail_exact]
  simpa using mul_le_mul_of_nonneg_left
    ((off_norm_le W).trans (matrixImage_norm_le_one W hW)) (Real.exp_pos (-t)).le

lemma retainedQuantum_trace (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit)
    (ht : Matrix.trace ρ = 1) : retainedQuantum (switch ψ ρ) = branch ψ := by
  funext c
  rw [retainedQuantum,targetKernel_switch ψ ρ ht,kernelBranch_pure]

lemma readout_blend (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) (s : ℝ) :
    completeReadout (blend s (switch ψ ρ.matrix)) =
      (blend s (switch ψ ρ.matrix),controlBlend s ρ.matrix,(fun c => ρ.matrix c c),branch ψ) := by
  rw [blend_switch]
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact controlReadout_switch ψ hψ _
    · apply Prod.ext
      · funext c
        change sectorWeight (switch ψ (controlBlend s ρ.matrix)) c = ρ.matrix c c
        rw [sectorWeight_switch ψ hψ,controlBlend_diag]
      · exact retainedQuantum_trace ψ _ ((controlBlend_trace s ρ.matrix).trans ρ.trace_one)

lemma readout_dephase (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    completeReadout (dephase (switch ψ ρ.matrix)) =
      (dephase (switch ψ ρ.matrix),diagonalControl ρ.matrix,(fun c => ρ.matrix c c),branch ψ) := by
  simpa [blend_zero,controlBlend] using readout_blend ψ hψ ρ 0

lemma readout_seed (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    completeReadout (switch ψ ρ.matrix) =
      (switch ψ ρ.matrix,ρ.matrix,(fun c => ρ.matrix c c),branch ψ) := by
  simpa only [blend_one,controlBlend_one] using readout_blend ψ hψ ρ 1

theorem readout_seed_norm_le_one (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ‖completeReadout (switch ψ ρ.matrix)‖ ≤ 1 := by
  have hw := matrixImage_norm_le_one _ (switch_mem_matrixImage ψ hψ ρ)
  have hc := (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (controls_entry_norm_le ρ.matrix (density_mem_controls ρ))
  have hg : ‖fun c => ρ.matrix c c‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (fun c => controls_diag_norm_le ρ.matrix (density_mem_controls ρ) c)
  have hq : ‖branch ψ‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (fun c => matrixImage_norm_le_one _ (switch_mem_matrixImage ψ hψ (sectorDensity c)))
  rw [readout_seed ψ hψ ρ]
  simpa only [Prod.norm_def] using max_le hw (max_le hc (max_le hg hq))

theorem full_payload_physical_zero (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (t : ℝ) (ht : 0 ≤ t) :
    ‖completeReadout (flow t (switch ψ ρ.matrix))‖ ≤ 1 := by
  rw [flow_switch ψ ρ t ht]
  exact readout_seed_norm_le_one ψ hψ _

def payloadResidual (ψ : Qubit → ℂ) (ρ : Density Qubit) : Payload :=
  (off (switch ψ ρ.matrix),controlOff ρ.matrix,0,0)

theorem full_payload_affine (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    (fun t => completeReadout (flow t (switch ψ ρ.matrix))) =
      affineExp (completeReadout (dephase (switch ψ ρ.matrix))) (payloadResidual ψ ρ) := by
  funext t
  rw [flow,readout_blend ψ hψ ρ,readout_dephase ψ hψ ρ]
  simp [affineExp,payloadResidual,blend,controlBlend,controlOff]

theorem full_payload_iteratedDeriv (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (n : ℕ) :
    iteratedDeriv n (fun t => completeReadout (flow t (switch ψ ρ.matrix))) =
      affineJet (completeReadout (dephase (switch ψ ρ.matrix))) (payloadResidual ψ ρ) n := by
  rw [full_payload_affine ψ hψ ρ,affineExp_iteratedDeriv]

lemma controlOff_norm_le_one (ρ : Density Qubit) : ‖controlOff ρ.matrix‖ ≤ 1 := by
  apply (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro c d
  by_cases h : c=d
  · subst d; simp [controlOff,diagonalControl]
  · simpa [controlOff,diagonalControl,Matrix.diagonal_apply,h] using
      controls_entry_norm_le ρ.matrix (density_mem_controls ρ) c d

lemma payloadResidual_norm_le_one (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ‖payloadResidual ψ ρ‖ ≤ 1 := by
  have hw := (off_norm_le (switch ψ ρ.matrix)).trans
    (matrixImage_norm_le_one _ (switch_mem_matrixImage ψ hψ ρ))
  simpa only [payloadResidual,Prod.norm_def,norm_zero] using
    max_le hw (max_le (controlOff_norm_le_one ρ) (by norm_num : max (0 : ℝ) 0 ≤ 1))

theorem full_payload_all_orders_uniform (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv (n+1) (fun s => completeReadout (flow s (switch ψ ρ.matrix))) t‖
      ≤ Real.exp (-t) := by
  rw [full_payload_iteratedDeriv ψ hψ ρ,affineJet_succ_norm]
  simpa using mul_le_mul_of_nonneg_left (payloadResidual_norm_le_one ψ hψ ρ)
    (Real.exp_pos (-t)).le

theorem full_payload_physical_all_orders (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ‖iteratedDeriv (n+1) (fun s => completeReadout (flow s (switch ψ ρ.matrix))) t‖ ≤ 1 :=
  (full_payload_all_orders_uniform ψ hψ ρ n t).trans (clock_mem_unit t ht).2

theorem full_payload_tail_bound (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (t : ℝ) :
    ‖completeReadout (flow t (switch ψ ρ.matrix)) -
      completeReadout (dephase (switch ψ ρ.matrix))‖ ≤ Real.exp (-t) := by
  have he := congrFun (full_payload_affine ψ hψ ρ) t
  rw [he,affineExp,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos (-t))]
  simpa using mul_le_mul_of_nonneg_left (payloadResidual_norm_le_one ψ hψ ρ)
    (Real.exp_pos (-t)).le

lemma controlReadout_sub (W Z : M) :
    controlReadout (W-Z) = controlReadout W - controlReadout Z := by
  ext c d
  simp [controlReadout,Finset.sum_sub_distrib]

lemma controlReadout_off (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    controlReadout (off (switch ψ ρ.matrix)) = controlOff ρ.matrix := by
  rw [off,controlReadout_sub,controlReadout_switch ψ hψ,dephase_switch,
    controlReadout_switch ψ hψ]
  rfl

theorem controlReadout_norm_le_two (W : M) : ‖controlReadout W‖ ≤ 2*‖W‖ := by
  apply (Matrix.norm_le_iff (by positivity : (0 : ℝ) ≤ 2*‖W‖)).mpr
  intro c d
  rw [controlReadout,Fin.sum_univ_two]
  calc
    ‖W (sampleWire c 0) (sampleWire d 0) + W (sampleWire c 1) (sampleWire d 1)‖
      ≤ ‖W (sampleWire c 0) (sampleWire d 0)‖ + ‖W (sampleWire c 1) (sampleWire d 1)‖ := norm_add_le _ _
    _ ≤ ‖W‖ + ‖W‖ := add_le_add (Matrix.norm_entry_le_entrywise_sup_norm W)
      (Matrix.norm_entry_le_entrywise_sup_norm W)
    _ = 2*‖W‖ := by ring

lemma payloadResidual_norm_le_two_off (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ‖payloadResidual ψ ρ‖ ≤ 2*‖off (switch ψ ρ.matrix)‖ := by
  have hc := controlReadout_norm_le_two (off (switch ψ ρ.matrix))
  rw [controlReadout_off ψ hψ ρ] at hc
  have hn := norm_nonneg (off (switch ψ ρ.matrix))
  have hz : (0 : ℝ) ≤ 2*‖off (switch ψ ρ.matrix)‖ := mul_nonneg (by norm_num) hn
  simpa only [payloadResidual,Prod.norm_def,norm_zero] using
    max_le (by linarith : ‖off (switch ψ ρ.matrix)‖ ≤ 2*‖off (switch ψ ρ.matrix)‖)
      (max_le hc (max_le hz hz))

theorem full_payload_two_transport (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (t : ℝ) :
    ‖completeReadout (flow t (switch ψ ρ.matrix)) - completeReadout (dephase (switch ψ ρ.matrix))‖
      ≤ 2*‖flow t (switch ψ ρ.matrix)-dephase (switch ψ ρ.matrix)‖ := by
  rw [congrFun (full_payload_affine ψ hψ ρ) t,affineExp,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos (-t)),matrix_tail_exact]
  calc
    Real.exp (-t)*‖payloadResidual ψ ρ‖ ≤
      Real.exp (-t)*(2*‖off (switch ψ ρ.matrix)‖) :=
        mul_le_mul_of_nonneg_left (payloadResidual_norm_le_two_off ψ hψ ρ) (Real.exp_pos (-t)).le
    _ = 2*(Real.exp (-t)*‖off (switch ψ ρ.matrix)‖) := by ring

lemma endpoint_payload_norm_le_one (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    ‖completeReadout (dephase (switch ψ ρ.matrix))‖ ≤ 1 := by
  have hw := matrixImage_norm_le_one _ (endpoint_mem_image _ (switch_mem_matrixImage ψ hψ ρ))
  have hc : ‖diagonalControl ρ.matrix‖ ≤ 1 :=
    (Matrix.norm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).mpr (by
      intro c d
      by_cases h : c=d
      · subst d; simpa [diagonalControl] using controls_diag_norm_le ρ.matrix (density_mem_controls ρ) c
      · simp [diagonalControl,Matrix.diagonal_apply,h])
  have hg : ‖fun c => ρ.matrix c c‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (fun c => controls_diag_norm_le ρ.matrix (density_mem_controls ρ) c)
  have hq : ‖branch ψ‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (fun c => matrixImage_norm_le_one _ (switch_mem_matrixImage ψ hψ (sectorDensity c)))
  rw [readout_dephase ψ hψ ρ]
  simpa only [Prod.norm_def] using max_le hw (max_le hc (max_le hg hq))

def complexFlow (z : ℂ) (W : M) : M := dephase W + Complex.exp (-z) • off W

lemma complexFlow_ofReal (t : ℝ) (W : M) : complexFlow (t : ℂ) W = flow t W := by
  ext i j
  simp [complexFlow,flow,blend,Complex.ofReal_exp,Complex.real_smul]

theorem complex_clock_entire (W : M) (z : ℂ) : AnalyticAt ℂ (fun w => complexFlow w W) z := by
  unfold complexFlow
  fun_prop

lemma complex_clock_coefficient_bound (t R : ℝ) (ht : 0 ≤ t) (z : ℂ)
    (hz : ‖z‖ ≤ R) : ‖Complex.exp (-((t : ℂ)+z))‖ ≤ Real.exp R := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hr : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz
  simp only [Complex.neg_re,Complex.add_re,Complex.ofReal_re]
  linarith [(abs_le.mp hr).1]

theorem common_complex_clock_bound (W : M) (hW : W ∈ MatrixImage)
    (t R : ℝ) (ht : 0 ≤ t) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖complexFlow ((t : ℂ)+z) W‖ ≤ 2*Real.exp R := by
  have hd := matrixImage_norm_le_one _ (endpoint_mem_image W hW)
  have ho := (off_norm_le W).trans (matrixImage_norm_le_one W hW)
  have he := complex_clock_coefficient_bound t R ht z hz
  calc
    ‖complexFlow ((t : ℂ)+z) W‖ ≤ ‖dephase W‖ +
        ‖Complex.exp (-((t : ℂ)+z))‖ * ‖off W‖ := by
          simpa [complexFlow,norm_smul] using norm_add_le (dephase W)
            (Complex.exp (-((t : ℂ)+z)) • off W)
    _ ≤ 1 + Real.exp R := add_le_add hd (by
      calc
        ‖Complex.exp (-((t : ℂ)+z))‖ * ‖off W‖
            ≤ ‖Complex.exp (-((t : ℂ)+z))‖ * 1 :=
          mul_le_mul_of_nonneg_left ho (norm_nonneg _)
        _ ≤ Real.exp R := by simpa only [mul_one] using he)
    _ ≤ 2*Real.exp R := by have := Real.one_le_exp_iff.mpr hR; linarith

def complexPayload (z : ℂ) (ψ : Qubit → ℂ) (ρ : Density Qubit) : Payload :=
  completeReadout (dephase (switch ψ ρ.matrix)) + Complex.exp (-z) • payloadResidual ψ ρ

theorem complex_payload_entire (ψ : Qubit → ℂ) (ρ : Density Qubit) (z : ℂ) :
    AnalyticAt ℂ (fun w => complexPayload w ψ ρ) z := by unfold complexPayload; fun_prop

lemma complexPayload_ofReal (t : ℝ) (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    complexPayload (t : ℂ) ψ ρ = completeReadout (flow t (switch ψ ρ.matrix)) := by
  rw [congrFun (full_payload_affine ψ hψ ρ) t]
  change completeReadout (dephase (switch ψ ρ.matrix)) +
      Complex.exp (-(t : ℂ)) • payloadResidual ψ ρ =
    completeReadout (dephase (switch ψ ρ.matrix)) +
      Real.exp (-t) • payloadResidual ψ ρ
  rw [← Complex.ofReal_neg,← Complex.ofReal_exp]
  have hs : (Real.exp (-t) : ℝ) • payloadResidual ψ ρ =
      (Real.exp (-t) : ℂ) • payloadResidual ψ ρ :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) (E := Payload)
      (Real.exp (-t)) (payloadResidual ψ ρ)
  exact congrArg
    (fun p : Payload => completeReadout (dephase (switch ψ ρ.matrix)) + p) hs.symm

theorem common_complex_payload_bound (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
    (t R : ℝ) (ht : 0 ≤ t) (hR : 0 ≤ R) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖complexPayload ((t : ℂ)+z) ψ ρ‖ ≤ 2*Real.exp R := by
  have hd := endpoint_payload_norm_le_one ψ hψ ρ
  have ho := payloadResidual_norm_le_one ψ hψ ρ
  have he := complex_clock_coefficient_bound t R ht z hz
  calc
    ‖complexPayload ((t : ℂ)+z) ψ ρ‖ ≤
        ‖completeReadout (dephase (switch ψ ρ.matrix))‖ +
        ‖Complex.exp (-((t : ℂ)+z))‖ * ‖payloadResidual ψ ρ‖ := by
          simpa [complexPayload,norm_smul] using norm_add_le
            (completeReadout (dephase (switch ψ ρ.matrix)))
            (Complex.exp (-((t : ℂ)+z)) • payloadResidual ψ ρ)
    _ ≤ 1 + Real.exp R := add_le_add hd (by
      calc
        ‖Complex.exp (-((t : ℂ)+z))‖ * ‖payloadResidual ψ ρ‖
            ≤ ‖Complex.exp (-((t : ℂ)+z))‖ * 1 :=
          mul_le_mul_of_nonneg_left ho (norm_nonneg _)
        _ ≤ Real.exp R := by simpa only [mul_one] using he)
    _ ≤ 2*Real.exp R := by have := Real.one_le_exp_iff.mpr hR; linarith

def stage (n : ℕ) (W : M) : M := blend ((1/2 : ℝ)^n) W

theorem stages_legal (W : M) (hW : W ∈ MatrixImage) (n : ℕ) : stage n W ∈ MatrixImage :=
  blend_mem_image W hW _ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n)
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1))

lemma stage_clock_coefficient (n : ℕ) : Real.exp (-((n : ℝ)*Real.log 2)) = (1/2 : ℝ)^n := by
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ)<2)]
  simp [inv_pow,one_div]

lemma stage_is_physical_clock (n : ℕ) (W : M) : stage n W = flow ((n : ℝ)*Real.log 2) W := by
  simp only [stage,flow,stage_clock_coefficient]

theorem stage_tail_bound (W : M) (hW : W ∈ MatrixImage) (n : ℕ) :
    ‖stage n W - dephase W‖ ≤ (1/2 : ℝ)^n := by
  rw [stage,blend,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n)]
  simpa using mul_le_mul_of_nonneg_left
    ((off_norm_le W).trans (matrixImage_norm_le_one W hW))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) n)

lemma stage_increment (n : ℕ) (W : M) :
    stage (n+1) W-stage n W = (-((1/2 : ℝ)^(n+1))) • off W := by
  simp only [stage,blend,pow_succ]
  module

theorem stage_increment_bound (W : M) (hW : W ∈ MatrixImage) (n : ℕ) :
    ‖stage (n+1) W-stage n W‖ ≤ (1/2 : ℝ)^(n+1) := by
  rw [stage_increment,norm_smul,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (n+1))]
  simpa using mul_le_mul_of_nonneg_left
    ((off_norm_le W).trans (matrixImage_norm_le_one W hW))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (n+1))

theorem full_payload_stage_tail (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) (n : ℕ) :
    ‖completeReadout (stage n (switch ψ ρ.matrix))-
      completeReadout (dephase (switch ψ ρ.matrix))‖ ≤ (1/2 : ℝ)^n := by
  rw [stage_is_physical_clock]
  simpa only [stage_clock_coefficient] using full_payload_tail_bound ψ hψ ρ ((n : ℝ)*Real.log 2)

theorem stages_converge (W : M) : Tendsto (fun n => stage n W) atTop (𝓝 (dephase W)) := by
  have hp : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hd : Tendsto (fun _ : ℕ => dephase W) atTop (𝓝 (dephase W)) := tendsto_const_nhds
  have ho : Tendsto (fun _ : ℕ => off W) atTop (𝓝 (off W)) := tendsto_const_nhds
  have h : Tendsto (fun n : ℕ => dephase W+(1/2 : ℝ)^n • off W)
      atTop (𝓝 (dephase W+(0 : ℝ) • off W)) := hd.add (hp.smul ho)
  simpa only [stage,blend,zero_smul,add_zero] using h

theorem full_payload_stages_converge (W : M) :
    Tendsto (fun n => completeReadout (stage n W)) atTop (𝓝 (completeReadout (dephase W))) :=
  (completeReadout_continuous.tendsto (dephase W)).comp (stages_converge W)

end SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow

/-! Exact existing finite ancillary Born readout transport, SOURCE only.
No likelihood model, fitted-parameter field, empirical sampling or uniform
growing-protocol coverage is introduced by this linear algebra theorem. -/
noncomputable section
open scoped BigOperators ComplexOrder Kronecker Matrix.Norms.Elementwise
namespace SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma extendedProcess_add_flow (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W Z : M) :
    extendedProcess σ (W+Z) = extendedProcess σ W + extendedProcess σ Z := by
  ext i j
  simp [extendedProcess,Matrix.kroneckerMap_apply,mul_add]

lemma extendedProcess_smul_flow (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (z : ℂ) (W : M) :
    extendedProcess σ (z • W) = z • extendedProcess σ W := by
  ext i j
  simp [extendedProcess,Matrix.kroneckerMap_apply,mul_comm,mul_left_comm,mul_assoc]

def bornReadout (labM : AncChoi α) (labN : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) : M →ₗ[ℂ] ℂ where
  toFun := outcomeProbability labM labN E σ
  map_add' W Z := by
    simp [outcomeProbability,extendedProcess_add_flow,Matrix.mul_add,Matrix.trace_add]
  map_smul' z W := by
    simp [outcomeProbability,extendedProcess_smul_flow,Matrix.mul_smul,Matrix.trace_smul]

theorem born_flow_exact (labM : AncChoi α) (labN : AncChoi β)
    (E : CMatrix (γ × Final) (γ × Final))
    (σ : CMatrix ((α × β) × γ) ((α × β) × γ)) (W : M) (t : ℝ) :
    outcomeProbability labM labN E σ (flow t W) =
      outcomeProbability labM labN E σ (dephase W) +
      (Real.exp (-t) : ℂ) * (outcomeProbability labM labN E σ W-
        outcomeProbability labM labN E σ (dephase W)) := by
  let L := bornReadout labM labN E σ
  change L (dephase W+Real.exp (-t) • off W) = L (dephase W)+
    (Real.exp (-t) : ℂ)*(L W-L (dephase W))
  have hs : (Real.exp (-t) • off W : M) = (Real.exp (-t) : ℂ) • off W := by
    ext i j
    simp [Complex.real_smul]
  rw [hs,map_add,map_smul,off,map_sub]
  simp [smul_eq_mul]

end SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow

/-! NEW P1237 requests: P1214 originally supplied no audit. All38 lexical
roots receive a type and complete axiom request; no typing is claimed. -/
open SixBirdsQGGR.Process.C1FiniteFamily

#check sampleWire
#check sampled_switch
#check targetKernel
#check controlReadout
#check pureKernel
#check targetKernel_switch
#check controlReadout_switch
#check kernelBranch
#check branch_entry_column
#check kernelBranch_pure
#check retainedQuantum
#check retainedQuantum_switch
#check control_recovery_fibers
#check target_recovery_fibers
#check branch_recovery_fibers
#check Payload
#check completeReadout
#check completeReadout_point
#check Latent
#check latentMatrix
#check Completed
#check quotient
#check quotient_surjective
#check dataLatent
#check data_covered
#check nominal_covered
#check completeReadout_fiber_constant
#check branch_ne_zero
#check boundary_mismatch
#check present_sector_native_return
#check retained_native_iff
#check concrete_boundary_control
#check targetKernel_continuous
#check controlReadout_continuous
#check kernelBranch_continuous
#check retainedQuantum_continuous
#check sectorWeight_continuous
#check completeReadout_continuous

#print axioms sampleWire
#print axioms sampled_switch
#print axioms targetKernel
#print axioms controlReadout
#print axioms pureKernel
#print axioms targetKernel_switch
#print axioms controlReadout_switch
#print axioms kernelBranch
#print axioms branch_entry_column
#print axioms kernelBranch_pure
#print axioms retainedQuantum
#print axioms retainedQuantum_switch
#print axioms control_recovery_fibers
#print axioms target_recovery_fibers
#print axioms branch_recovery_fibers
#print axioms Payload
#print axioms completeReadout
#print axioms completeReadout_point
#print axioms Latent
#print axioms latentMatrix
#print axioms Completed
#print axioms quotient
#print axioms quotient_surjective
#print axioms dataLatent
#print axioms data_covered
#print axioms nominal_covered
#print axioms completeReadout_fiber_constant
#print axioms branch_ne_zero
#print axioms boundary_mismatch
#print axioms present_sector_native_return
#print axioms retained_native_iff
#print axioms concrete_boundary_control
#print axioms targetKernel_continuous
#print axioms controlReadout_continuous
#print axioms kernelBranch_continuous
#print axioms retainedQuantum_continuous
#print axioms sectorWeight_continuous
#print axioms completeReadout_continuous

/-! P1228 SOURCE audit REQUESTS only. Every explicit declaration, including
aliases and definitions, has its type and complete axiom list requested.
No actual generated-public inventory or standard-axiom result is predicted. -/
open SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion

#check ControlMatrix
#check RawWitness
#check Targets
#check Controls
#check Witnesses
#check rawSwitch
#check MatrixImage
#check OriginalMatrices
#check RetainedGraph
#check originalPayload
#check OriginalGraph
#check densityOf
#check density_mem_controls
#check sector_control_mem
#check zero_diagonal_endpoint_covered
#check posSemidef_isClosed
#check controls_isClosed
#check targets_isClosed
#check controls_diagonal
#check controls_offdiag_sq
#check controls_diag_norm_le
#check controls_entry_norm_le
#check normalized_norm_sq
#check target_entry_norm_le
#check controls_isBounded
#check targets_isBounded
#check controls_isCompact
#check targets_isCompact
#check witnesses_isCompact
#check rawSwitch_continuous
#check matrixImage_isCompact
#check matrixImage_isClosed
#check retainedGraph_isCompact
#check retainedGraph_isClosed
#check retainedGraph_mem_iff
#check switch_mem_matrixImage
#check matrixImage_eq_completed
#check originalMatrices_subset
#check every_nominal_covered
#check originalPayload_eq_readout
#check originalGraph_subset
#check matrixImage_valid
#check halfMatrix
#check halfMatrix_mem
#check halfMatrix_diag
#check regularize
#check regularize_mem
#check regularize_diag_formula
#check regularize_diag_lower
#check regularize_diag_pos
#check regularize_diag_nonzero
#check regularize_continuous
#check regularize_zero
#check epsilon
#check epsilon_pos
#check epsilon_lt_one
#check epsilon_tendsto
#check regularize_tendsto
#check approximant
#check approximant_matrix
#check approximant_matrix_tendsto
#check approximant_payload_tendsto
#check matrixImage_eq_closure_original
#check retainedGraph_eq_closure_original
#check witnesses_nonempty
#check matrixImage_nonempty
#check retainedGraph_nonempty
#check completed_boundary_mismatch
#check concrete_completed_boundary

#print axioms ControlMatrix
#print axioms RawWitness
#print axioms Targets
#print axioms Controls
#print axioms Witnesses
#print axioms rawSwitch
#print axioms MatrixImage
#print axioms OriginalMatrices
#print axioms RetainedGraph
#print axioms originalPayload
#print axioms OriginalGraph
#print axioms densityOf
#print axioms density_mem_controls
#print axioms sector_control_mem
#print axioms zero_diagonal_endpoint_covered
#print axioms posSemidef_isClosed
#print axioms controls_isClosed
#print axioms targets_isClosed
#print axioms controls_diagonal
#print axioms controls_offdiag_sq
#print axioms controls_diag_norm_le
#print axioms controls_entry_norm_le
#print axioms normalized_norm_sq
#print axioms target_entry_norm_le
#print axioms controls_isBounded
#print axioms targets_isBounded
#print axioms controls_isCompact
#print axioms targets_isCompact
#print axioms witnesses_isCompact
#print axioms rawSwitch_continuous
#print axioms matrixImage_isCompact
#print axioms matrixImage_isClosed
#print axioms retainedGraph_isCompact
#print axioms retainedGraph_isClosed
#print axioms retainedGraph_mem_iff
#print axioms switch_mem_matrixImage
#print axioms matrixImage_eq_completed
#print axioms originalMatrices_subset
#print axioms every_nominal_covered
#print axioms originalPayload_eq_readout
#print axioms originalGraph_subset
#print axioms matrixImage_valid
#print axioms halfMatrix
#print axioms halfMatrix_mem
#print axioms halfMatrix_diag
#print axioms regularize
#print axioms regularize_mem
#print axioms regularize_diag_formula
#print axioms regularize_diag_lower
#print axioms regularize_diag_pos
#print axioms regularize_diag_nonzero
#print axioms regularize_continuous
#print axioms regularize_zero
#print axioms epsilon
#print axioms epsilon_pos
#print axioms epsilon_lt_one
#print axioms epsilon_tendsto
#print axioms regularize_tendsto
#print axioms approximant
#print axioms approximant_matrix
#print axioms approximant_matrix_tendsto
#print axioms approximant_payload_tendsto
#print axioms matrixImage_eq_closure_original
#print axioms retainedGraph_eq_closure_original
#print axioms witnesses_nonempty
#print axioms matrixImage_nonempty
#print axioms retainedGraph_nonempty
#print axioms completed_boundary_mismatch
#print axioms concrete_completed_boundary

/-! P1241 SOURCE audit requests only; all explicit bodies, no actual output. -/

open SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow

#check extendedProcess_add_flow
#check extendedProcess_smul_flow
#check bornReadout
#check born_flow_exact
#check M
#check off
#check generator
#check blend
#check flow
#check controlOff
#check controlBlend
#check off_entry
#check blend_entry
#check blend_zero
#check blend_one
#check dephase_blend
#check blend_mul
#check flow_zero
#check flow_add
#check flow_dephase
#check dephase_flow
#check generator_eq_neg_off
#check flow_sub_endpoint
#check controlBlend_diag
#check controlBlend_trace
#check controlBlend_one
#check blend_switch
#check controlDensity
#check controlDensity_matrix
#check clock_mem_unit
#check densityAt
#check flow_switch
#check densityAt_diag
#check blend_mem_image
#check flow_mem_image
#check endpoint_mem_image
#check flow_valid
#check native_parents_constant
#check dataAt
#check dataAt_matrix
#check endpointData
#check endpointData_matrix
#check original_native_endpoint_return
#check absent_sector_stays_zero
#check dephase_continuous
#check LawJets
#check lawJets_isCompact
#check lawJets_isClosed
#check lawJets_mem_iff
#check affineExp
#check affineJet
#check affineJet_hasDerivAt
#check affineExp_iteratedDeriv
#check affineJet_succ_norm
#check affineExp_analytic
#check flow_hasDerivAt
#check flow_analytic
#check flow_ode
#check every_lawJet_forward_realizer
#check amplitude_norm_le_one
#check switch_entry_norm_le_one
#check matrixImage_norm_le_one
#check off_norm_le
#check blend_sub
#check blend_norm_le
#check flow_contractive
#check all_orders_uniform
#check all_orders_physical_uniform
#check matrix_tail_exact
#check matrix_tail_bound
#check retainedQuantum_trace
#check readout_blend
#check readout_dephase
#check readout_seed
#check readout_seed_norm_le_one
#check full_payload_physical_zero
#check payloadResidual
#check full_payload_affine
#check full_payload_iteratedDeriv
#check controlOff_norm_le_one
#check payloadResidual_norm_le_one
#check full_payload_all_orders_uniform
#check full_payload_physical_all_orders
#check full_payload_tail_bound
#check controlReadout_sub
#check controlReadout_off
#check controlReadout_norm_le_two
#check payloadResidual_norm_le_two_off
#check full_payload_two_transport
#check endpoint_payload_norm_le_one
#check complexFlow
#check complexFlow_ofReal
#check complex_clock_entire
#check complex_clock_coefficient_bound
#check common_complex_clock_bound
#check complexPayload
#check complex_payload_entire
#check complexPayload_ofReal
#check common_complex_payload_bound
#check stage
#check stages_legal
#check stage_clock_coefficient
#check stage_is_physical_clock
#check stage_tail_bound
#check stage_increment
#check stage_increment_bound
#check full_payload_stage_tail
#check stages_converge
#check full_payload_stages_converge

#print axioms extendedProcess_add_flow
#print axioms extendedProcess_smul_flow
#print axioms bornReadout
#print axioms born_flow_exact
#print axioms M
#print axioms off
#print axioms generator
#print axioms blend
#print axioms flow
#print axioms controlOff
#print axioms controlBlend
#print axioms off_entry
#print axioms blend_entry
#print axioms blend_zero
#print axioms blend_one
#print axioms dephase_blend
#print axioms blend_mul
#print axioms flow_zero
#print axioms flow_add
#print axioms flow_dephase
#print axioms dephase_flow
#print axioms generator_eq_neg_off
#print axioms flow_sub_endpoint
#print axioms controlBlend_diag
#print axioms controlBlend_trace
#print axioms controlBlend_one
#print axioms blend_switch
#print axioms controlDensity
#print axioms controlDensity_matrix
#print axioms clock_mem_unit
#print axioms densityAt
#print axioms flow_switch
#print axioms densityAt_diag
#print axioms blend_mem_image
#print axioms flow_mem_image
#print axioms endpoint_mem_image
#print axioms flow_valid
#print axioms native_parents_constant
#print axioms dataAt
#print axioms dataAt_matrix
#print axioms endpointData
#print axioms endpointData_matrix
#print axioms original_native_endpoint_return
#print axioms absent_sector_stays_zero
#print axioms dephase_continuous
#print axioms LawJets
#print axioms lawJets_isCompact
#print axioms lawJets_isClosed
#print axioms lawJets_mem_iff
#print axioms affineExp
#print axioms affineJet
#print axioms affineJet_hasDerivAt
#print axioms affineExp_iteratedDeriv
#print axioms affineJet_succ_norm
#print axioms affineExp_analytic
#print axioms flow_hasDerivAt
#print axioms flow_analytic
#print axioms flow_ode
#print axioms every_lawJet_forward_realizer
#print axioms amplitude_norm_le_one
#print axioms switch_entry_norm_le_one
#print axioms matrixImage_norm_le_one
#print axioms off_norm_le
#print axioms blend_sub
#print axioms blend_norm_le
#print axioms flow_contractive
#print axioms all_orders_uniform
#print axioms all_orders_physical_uniform
#print axioms matrix_tail_exact
#print axioms matrix_tail_bound
#print axioms retainedQuantum_trace
#print axioms readout_blend
#print axioms readout_dephase
#print axioms readout_seed
#print axioms readout_seed_norm_le_one
#print axioms full_payload_physical_zero
#print axioms payloadResidual
#print axioms full_payload_affine
#print axioms full_payload_iteratedDeriv
#print axioms controlOff_norm_le_one
#print axioms payloadResidual_norm_le_one
#print axioms full_payload_all_orders_uniform
#print axioms full_payload_physical_all_orders
#print axioms full_payload_tail_bound
#print axioms controlReadout_sub
#print axioms controlReadout_off
#print axioms controlReadout_norm_le_two
#print axioms payloadResidual_norm_le_two_off
#print axioms full_payload_two_transport
#print axioms endpoint_payload_norm_le_one
#print axioms complexFlow
#print axioms complexFlow_ofReal
#print axioms complex_clock_entire
#print axioms complex_clock_coefficient_bound
#print axioms common_complex_clock_bound
#print axioms complexPayload
#print axioms complex_payload_entire
#print axioms complexPayload_ofReal
#print axioms common_complex_payload_bound
#print axioms stage
#print axioms stages_legal
#print axioms stage_clock_coefficient
#print axioms stage_is_physical_clock
#print axioms stage_tail_bound
#print axioms stage_increment
#print axioms stage_increment_bound
#print axioms full_payload_stage_tail
#print axioms stages_converge
#print axioms full_payload_stages_converge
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

-- P1282 SOURCE ONLY. Literal P1122 encoder precedes this generated census.
open Lean SixBirdsQGGR.Review.StarReducibilityTypeEncoding in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.C1FiniteCompactCompletion do
    throwError "P1282 unexpected main module {env.mainModule}"
  let schema := "P1282_SCIENTIFIC_ALL_PUBLIC_STRICT_EXTERNAL_V1"
  let scientificPrefixes : Array String := #[
    "SixBirdsQGGR.Process.C1FiniteFamily.",
    "SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.",
    "SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow."]
  let instrumentationPrefix := "SixBirdsQGGR.Review.StarReducibilityTypeEncoding."
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.C1FiniteFamily.sampleWire, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.sampled_switch, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.targetKernel, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.controlReadout, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.pureKernel, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.targetKernel_switch, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.controlReadout_switch, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.kernelBranch, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.branch_entry_column, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.kernelBranch_pure, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.retainedQuantum, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.retainedQuantum_switch, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.control_recovery_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.target_recovery_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.branch_recovery_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.Payload, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.completeReadout, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.completeReadout_point, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.Latent, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.latentMatrix, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.Completed, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.quotient, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.quotient_surjective, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.dataLatent, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.data_covered, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.nominal_covered, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.completeReadout_fiber_constant, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.branch_ne_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.boundary_mismatch, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.present_sector_native_return, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.retained_native_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.concrete_boundary_control, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.targetKernel_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.controlReadout_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.kernelBranch_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.retainedQuantum_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.sectorWeight_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.completeReadout_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.ControlMatrix, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.RawWitness, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.Targets, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.Controls, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.Witnesses, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.rawSwitch, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.MatrixImage, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.OriginalMatrices, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.RetainedGraph, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.originalPayload, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.OriginalGraph, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.densityOf, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.density_mem_controls, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.sector_control_mem, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.zero_diagonal_endpoint_covered, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.posSemidef_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.controls_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.targets_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.controls_diagonal, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.controls_offdiag_sq, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.controls_diag_norm_le, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.controls_entry_norm_le, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.normalized_norm_sq, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.target_entry_norm_le, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.controls_isBounded, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.targets_isBounded, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.controls_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.targets_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.witnesses_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.rawSwitch_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.matrixImage_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.matrixImage_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.retainedGraph_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.retainedGraph_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.retainedGraph_mem_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.switch_mem_matrixImage, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.matrixImage_eq_completed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.originalMatrices_subset, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.every_nominal_covered, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.originalPayload_eq_readout, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.originalGraph_subset, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.matrixImage_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.halfMatrix, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.halfMatrix_mem, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.halfMatrix_diag, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.regularize, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.regularize_mem, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.regularize_diag_formula, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.regularize_diag_lower, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.regularize_diag_pos, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.regularize_diag_nonzero, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.regularize_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.regularize_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.epsilon, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.epsilon_pos, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.epsilon_lt_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.epsilon_tendsto, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.regularize_tendsto, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.approximant, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.approximant_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.approximant_matrix_tendsto, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.approximant_payload_tendsto, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.matrixImage_eq_closure_original, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.retainedGraph_eq_closure_original, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.witnesses_nonempty, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.matrixImage_nonempty, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.retainedGraph_nonempty, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.completed_boundary_mismatch, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.CompactCompletion.concrete_completed_boundary, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.M, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.off, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.generator, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.blend, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlOff, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlBlend, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.off_entry, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.blend_entry, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.blend_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.blend_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.dephase_blend, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.blend_mul, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_add, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_dephase, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.dephase_flow, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.generator_eq_neg_off, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_sub_endpoint, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlBlend_diag, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlBlend_trace, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlBlend_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.blend_switch, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlDensity, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlDensity_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.clock_mem_unit, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.densityAt, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_switch, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.densityAt_diag, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.blend_mem_image, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_mem_image, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.endpoint_mem_image, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.native_parents_constant, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.dataAt, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.dataAt_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.endpointData, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.endpointData_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.original_native_endpoint_return, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.absent_sector_stays_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.dephase_continuous, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.LawJets, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.lawJets_isCompact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.lawJets_isClosed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.lawJets_mem_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.affineExp, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.affineJet, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.affineJet_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.affineExp_iteratedDeriv, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.affineJet_succ_norm, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.affineExp_analytic, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_hasDerivAt, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_analytic, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_ode, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.every_lawJet_forward_realizer, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.amplitude_norm_le_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.switch_entry_norm_le_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.matrixImage_norm_le_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.off_norm_le, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.blend_sub, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.blend_norm_le, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.flow_contractive, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.all_orders_uniform, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.all_orders_physical_uniform, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.matrix_tail_exact, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.matrix_tail_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.retainedQuantum_trace, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.readout_blend, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.readout_dephase, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.readout_seed, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.readout_seed_norm_le_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.full_payload_physical_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.payloadResidual, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.full_payload_affine, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.full_payload_iteratedDeriv, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlOff_norm_le_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.payloadResidual_norm_le_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.full_payload_all_orders_uniform, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.full_payload_physical_all_orders, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.full_payload_tail_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlReadout_sub, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlReadout_off, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.controlReadout_norm_le_two, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.payloadResidual_norm_le_two_off, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.full_payload_two_transport, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.endpoint_payload_norm_le_one, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.complexFlow, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.complexFlow_ofReal, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.complex_clock_entire, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.complex_clock_coefficient_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.common_complex_clock_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.complexPayload, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.complex_payload_entire, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.complexPayload_ofReal, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.common_complex_payload_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.stage, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.stages_legal, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.stage_clock_coefficient, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.stage_is_physical_clock, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.stage_tail_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.stage_increment, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.stage_increment_bound, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.full_payload_stage_tail, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.stages_converge, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.full_payload_stages_converge, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.extendedProcess_add_flow, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.extendedProcess_smul_flow, "THEOREM"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.bornReadout, "DEFINITION"),
    (`SixBirdsQGGR.Process.C1FiniteFamily.DephasingFlow.born_flow_exact, "THEOREM")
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
  logInfo m!"P1282_EXTERNAL_LOCALS_BEGIN:{(toJson (external.toList.map (·.1.toString))).compress}"
  let mut errors : Array String := #[]
  for (n, info) in external do
    try
      logInfo m!"P1282_EXTERNAL_RAW:{(Json.mkObj [
        ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
        ("raw_type",rawType info.type),
        ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
    catch _ =>
      errors := errors.push s!"raw diagnostic failed for {n}"
      logInfo m!"P1282_EXTERNAL_RAW_ERROR:{(toJson n.toString).compress}"
    try
      logInfo m!"P1282_EXTERNAL_LOCAL:{(Json.mkObj (← fields env n info true false)).compress}"
    catch ex =>
      errors := errors.push s!"diagnostic failed for {n}"
      logInfo m!"P1282_EXTERNAL_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
      logInfo m!"P1282 diagnostic detail for {n}: {ex.toMessageData}"
    try
      let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
      let (_, diagnosticState) := (diagnosticAction.run env).run {}
      let missing := diagnosticState.visited.toList.filter
        (fun dep => (env.checked.get.find? dep).isNone)
      logInfo m!"P1282_EXTERNAL_DEPENDENCIES:{(Json.mkObj [
        ("root",toJson n.toString),("includes_type_and_value",toJson true),
        ("visited",toJson diagnosticState.visited.size),
        ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
        ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
        ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
    catch _ =>
      errors := errors.push s!"dependency diagnostic failed for {n}"
      logInfo m!"P1282_EXTERNAL_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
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
    throwError "P1282 complete external census retained; audit rejected:\n{String.intercalate "\n" errors.toList}"
  let roots := scientific
  for n in roots do
    let some info := env.checked.get.find? n | throwError "unchecked export {n}"
    unless !info.isUnsafe && !info.isPartial && closed info.type do
      throwError "unsafe/partial/open export {n}"
    let common ← fields env n info false true
    logInfo m!"P1282_EXPORT:{(Json.mkObj (common ++ [
      ("classification",toJson "SCIENTIFIC"),("provenance",Json.null)])).compress}"
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "unexpected axiom {n}"
  let after ← getEnv
  let afterLocals := after.constants.toList.filterMap fun (n, _) =>
    if (after.getModuleIdxFor? n).isNone then some n else none
  unless localNames.length == afterLocals.length && localNames.all afterLocals.contains do
    logInfo m!"P1282_LATE_LOCALS_BEGIN:{(toJson ((afterLocals.filter (fun n => !(localNames.contains n))).map Name.toString)).compress}"
    for (n, info) in after.constants.toList do
      if (after.getModuleIdxFor? n).isNone && !localNames.contains n then
        try
          logInfo m!"P1282_LATE_RAW:{(Json.mkObj [
            ("name",toJson n.toString),("universe_parameters",toJson (info.levelParams.map Name.toString)),
            ("raw_type",rawType info.type),
            ("raw_value",((info.value? (allowOpaque := true)).map rawType).getD Json.null)]).compress}"
        catch _ =>
          logInfo m!"P1282_LATE_RAW_ERROR:{(toJson n.toString).compress}"
        try
          logInfo m!"P1282_LATE_LOCAL:{(Json.mkObj (← fields after n info true false)).compress}"
        catch _ =>
          logInfo m!"P1282_LATE_DIAGNOSTIC_ERROR:{(toJson n.toString).compress}"
        try
          let diagnosticAction : Lean.CollectAxioms.M Unit := Lean.CollectAxioms.collect n
          let (_, diagnosticState) := (diagnosticAction.run after).run {}
          let missing := diagnosticState.visited.toList.filter
            (fun dep => (after.checked.get.find? dep).isNone)
          logInfo m!"P1282_LATE_DEPENDENCIES:{(Json.mkObj [
            ("root",toJson n.toString),("includes_type_and_value",toJson true),
            ("visited",toJson diagnosticState.visited.size),
            ("dependency_names",toJson (diagnosticState.visited.toList.map Name.toString)),
            ("missing_references",toJson missing.length),("missing_names",toJson (missing.map Name.toString)),
            ("axioms",toJson (diagnosticState.axioms.toList.map Name.toString))]).compress}"
        catch _ =>
          logInfo m!"P1282_LATE_DEPENDENCY_ERROR:{(toJson n.toString).compress}"
    throwError "audit changed local census; all newly visible names reported, no acceptance"
  logInfo m!"P1282_MAIN_MODULE:{(toJson env.mainModule.toString).compress}"
  logInfo m!"P1282_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P1282_AUDIT:{(Json.mkObj [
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

