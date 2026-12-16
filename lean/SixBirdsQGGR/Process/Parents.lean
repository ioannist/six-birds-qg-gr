import SixBirdsQGGR.Process.SectorReadouts
import SixBirdsQGGR.Process.ProbabilityValidity
import SixBirdsQGGR.Foundation.States
import SixBirdsQGGR.Join.Siblings

/-! Both parents live on one positive-weight nominal MATRIX image. Parameter
data witness membership but are not part of a source point. Sections reset
discarded parent data; they do not invert a target ket up to global phase.
The full A0 package/protocol/cost and continuation obligations are separate. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Parents

def basisTarget (b : Qubit) : Qubit → ℂ := fun a => if a = b then 1 else 0

theorem basisTarget_normalized (b : Qubit) : Normalized (basisTarget b) := by
  simp [Normalized, basisTarget]

def diagonalMix (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : Density Qubit :=
  Density.mix p h0 h1 (sectorDensity 0) (sectorDensity 1)

theorem diagonalMix_diag (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : Qubit) :
    (diagonalMix p h0 h1).matrix c c = if c = 0 then (p : ℂ) else 1-p := by
  fin_cases c <;> simp [diagonalMix, Density.mix, sectorDensity, Complex.real_smul]

theorem diagonalMix_nonzero (p : ℝ) (h0 : 0 < p) (h1 : p < 1) (c : Qubit) :
    (diagonalMix p h0.le h1.le).matrix c c ≠ 0 := by
  rw [diagonalMix_diag]
  split_ifs
  · exact_mod_cast h0.ne'
  · have hp : (1-p : ℝ) ≠ 0 := (sub_pos.mpr h1).ne'
    exact_mod_cast hp

/-- Membership data only; no section, split, validity or parent law is assumed. -/
structure Data where
  target : Qubit → ℂ
  normalized : Normalized target
  control : Density Qubit
  nonzero : ∀ c, control.matrix c c ≠ 0

def Data.matrix (d : Data) : CMatrix Wire Wire := switch d.target d.control.matrix

def Nominal := {W : CMatrix Wire Wire // ∃ d : Data, W = d.matrix}

def Data.point (d : Data) : Nominal := ⟨d.matrix, d, rfl⟩

def sourceData (W : Nominal) : Data := Classical.choose W.property

theorem sourceData_matrix (W : Nominal) : W.val = (sourceData W).matrix :=
  Classical.choose_spec W.property

def qG (W : Nominal) : Qubit → ℂ := sectorWeight W.val
def qQ (W : Nominal) : Qubit → CMatrix Wire Wire := conditionalComb W.val

theorem qG_point (d : Data) (c : Qubit) : qG d.point c = d.control.matrix c c :=
  sectorWeight_switch d.target d.normalized d.control.matrix c

theorem qQ_point (d : Data) (c : Qubit) : qQ d.point c = branch d.target c :=
  conditionalComb_switch_nonzero d.target d.normalized d.control.matrix c (d.nonzero c)

theorem nominal_projector_valid (W : Nominal) : ProjectorValid W.val := by
  rw [sourceData_matrix]
  exact switch_projector_valid _ (sourceData W).normalized _

theorem nominal_probability_valid (W : Nominal) : ProbabilityValid W.val := by
  rw [sourceData_matrix]
  exact switch_probability_valid _ (sourceData W).normalized _

def halfData (ψ : Qubit → ℂ) (hψ : Normalized ψ) : Data where
  target := ψ
  normalized := hψ
  control := diagonalMix (1/2) (by norm_num) (by norm_num)
  nonzero := diagonalMix_nonzero (1/2) (by norm_num) (by norm_num)

def geometryReset (d : Data) : Data where
  target := basisTarget 0
  normalized := basisTarget_normalized 0
  control := diagonalDensity d.control
  nonzero := by simpa [diagonalDensity, diagonalControl] using d.nonzero

theorem geometryReset_retains (d : Data) : qG (geometryReset d).point = qG d.point := by
  funext c
  simp only [qG_point, geometryReset, diagonalDensity, diagonalControl,
    Matrix.diagonal_apply_eq]

theorem quantumReset_retains (d : Data) : qQ (halfData d.target d.normalized).point = qQ d.point := by
  funext c
  rw [qQ_point, qQ_point]
  rfl

/-- A reached q_G value is lifted with fixed target and diagonal control. -/
def geometrySection : Packages.ReachedSection qG where
  lift a := (geometryReset (sourceData (Classical.choose a.property))).point
  section_law a := by
    rw [geometryReset_retains]
    have hw : (sourceData (Classical.choose a.property)).point = Classical.choose a.property :=
      Subtype.ext (sourceData_matrix _).symm
    rw [hw]
    exact Classical.choose_spec a.property

/-- A reached q_Q value is lifted with diagonal equal weights. -/
def quantumSection : Packages.ReachedSection qQ where
  lift a := (halfData (sourceData (Classical.choose a.property)).target
    (sourceData (Classical.choose a.property)).normalized).point
  section_law a := by
    rw [quantumReset_retains]
    have hw : (sourceData (Classical.choose a.property)).point = Classical.choose a.property :=
      Subtype.ext (sourceData_matrix _).symm
    rw [hw]
    exact Classical.choose_spec a.property

theorem geometry_section_law (a : Set.range qG) : qG (geometrySection.lift a) = a.val :=
  geometrySection.section_law a

theorem quantum_section_law (a : Set.range qQ) : qQ (quantumSection.lift a) = a.val :=
  quantumSection.section_law a

theorem parent_reconstructions_idempotent (W : Nominal) :
    geometrySection.reconstruct (geometrySection.reconstruct W) = geometrySection.reconstruct W ∧
    quantumSection.reconstruct (quantumSection.reconstruct W) = quantumSection.reconstruct W :=
  ⟨geometrySection.reconstruct_idempotent W, quantumSection.reconstruct_idempotent W⟩

def weightedData (ψ : Qubit → ℂ) (hψ : Normalized ψ) (p : ℝ)
    (h0 : 0 < p) (h1 : p < 1) : Data where
  target := ψ
  normalized := hψ
  control := diagonalMix p h0.le h1.le
  nonzero := diagonalMix_nonzero p h0 h1

theorem equal_weights_independent_targets (ψ φ : Qubit → ℂ)
    (hψ : Normalized ψ) (hφ : Normalized φ) (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    qG (weightedData ψ hψ p h0 h1).point = qG (weightedData φ hφ p h0 h1).point := by
  funext c
  rw [qG_point, qG_point]
  rfl

theorem equal_combs_independent_weights (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (p r : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    qQ (weightedData ψ hψ p hp0 hp1).point = qQ (weightedData ψ hψ r hr0 hr1).point := by
  funext c
  rw [qQ_point, qQ_point]
  rfl

def targetZero : Nominal := (halfData (basisTarget 0) (basisTarget_normalized 0)).point
def targetOne : Nominal := (halfData (basisTarget 1) (basisTarget_normalized 1)).point

theorem target_split_equal_geometry : qG targetZero = qG targetOne := by
  funext c
  simp only [targetZero, targetOne, qG_point, halfData]

theorem target_split_different_quantum : qQ targetZero ≠ qQ targetOne := by
  intro h
  have he := congrFun (congrFun (congrFun h 0) (0,0,0,0,0,0)) (0,0,0,0,0,0)
  simp [targetZero, targetOne, qQ_point, halfData, branch, switch_entry,
    sectorDensity, amplitude, gamma, basisTarget] at he

def weightThird : Nominal := (weightedData (basisTarget 0) (basisTarget_normalized 0)
  (1/3) (by norm_num) (by norm_num)).point
def weightTwoThirds : Nominal := (weightedData (basisTarget 0) (basisTarget_normalized 0)
  (2/3) (by norm_num) (by norm_num)).point

theorem weight_split_equal_quantum : qQ weightThird = qQ weightTwoThirds :=
  equal_combs_independent_weights _ _ _ _ _ _ _ _

theorem weight_split_different_geometry : qG weightThird ≠ qG weightTwoThirds := by
  intro h
  have he := congrFun h 0
  norm_num [weightThird, weightTwoThirds, qG_point, weightedData, diagonalMix_diag] at he

theorem nominal_parent_siblings : Packages.SiblingReadouts qQ qG := by
  rw [Packages.siblings_iff_opposite_splits]
  exact ⟨⟨weightThird, weightTwoThirds, weight_split_equal_quantum, weight_split_different_geometry⟩,
    ⟨targetZero, targetOne, target_split_equal_geometry, target_split_different_quantum⟩⟩

/-- Fixed target weighted blocks and control weights have exactly equal fibres.
This is the equivalent-parent control, including zero-weight endpoints. -/
theorem fixed_target_weighted_blocks_iff (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ σ : CMatrix Qubit Qubit) :
    (∀ c, sectorBlock (switch ψ ρ) c = sectorBlock (switch ψ σ) c) ↔
      (∀ c, ρ c c = σ c c) := by
  constructor
  · intro h c
    have he := congrArg (fun X => Matrix.trace X / 4) (h c)
    exact (sectorWeight_switch ψ hψ ρ c).symm.trans
      (he.trans (sectorWeight_switch ψ hψ σ c))
  · intro h c
    rw [sectorBlock_switch, sectorBlock_switch, h c]

theorem diagonalMix_fixed (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    diagonalControl (diagonalMix p h0 h1).matrix = (diagonalMix p h0 h1).matrix := by
  ext a b
  by_cases h : a = b
  · subst b; simp [diagonalControl]
  · simp [diagonalControl, diagonalMix, Density.mix, sectorDensity,
      h]

theorem halfData_matrix (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    (halfData ψ hψ).matrix = (1/2 : ℂ) • branch ψ 0 + (1/2 : ℂ) • branch ψ 1 := by
  change switch ψ (diagonalMix (1/2) (by norm_num) (by norm_num)).matrix = _
  have hd := dephase_switch ψ (diagonalMix (1/2) (by norm_num) (by norm_num)).matrix
  rw [diagonalMix_fixed] at hd
  rw [← hd, dephase_branch_decomposition]
  norm_num [diagonalMix_diag, branchAB, branchBA, branch]

/-- The quantum section has this explicit matrix formula. Its chosen witness
ket disappears: a global phase or another representative cannot affect it. -/
theorem quantum_section_matrix (a : Set.range qQ) :
    (quantumSection.lift a).val = (1/2 : ℂ) • a.val 0 + (1/2 : ℂ) • a.val 1 := by
  let d := sourceData (Classical.choose a.property)
  have hw : d.point = Classical.choose a.property :=
    Subtype.ext (sourceData_matrix _).symm
  have ha : qQ d.point = a.val := by rw [hw]; exact Classical.choose_spec a.property
  change (halfData d.target d.normalized).matrix = _
  rw [halfData_matrix, ← ha, qQ_point, qQ_point]

theorem geometry_section_matrix (a : Set.range qG) :
    (geometrySection.lift a).val = switch (basisTarget 0) (Matrix.diagonal a.val) := by
  let d := sourceData (Classical.choose a.property)
  have hw : d.point = Classical.choose a.property :=
    Subtype.ext (sourceData_matrix _).symm
  have ha : qG d.point = a.val := by rw [hw]; exact Classical.choose_spec a.property
  change switch (basisTarget 0) (diagonalControl d.control.matrix) = _
  congr 1
  ext c e
  simp only [diagonalControl, Matrix.diagonal_apply]
  split_ifs
  · exact (qG_point d c).symm.trans (congrFun ha c)
  · rfl

end SixBirdsQGGR.Process.Parents
