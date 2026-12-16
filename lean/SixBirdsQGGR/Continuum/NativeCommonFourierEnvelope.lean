import SixBirdsQGGR.Continuum.NativeCutoffFourierPerturbation
import SixBirdsQGGR.Continuum.NativePerturbationRegionReturn
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Lean.Util.CollectAxioms

/-!
P6532 / original V2.C3.BRACKETS. SOURCE ONLY; ROOT alone compiles/audits.
The imports NativeCutoffFourierPerturbation and NativePerturbationRegionReturn
retain their candidate status until ROOT qualification. No parent is rebuilt.
ONE fixed envelope for all prefixes of an arbitrary fixed actual mode enumeration.
Actual earned modeLipschitz constants appear in the denominator. Coordinate
radii never shrink again when the prefix grows. No new mode/cutoff/jet law.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology BigOperators NNReal Classical

namespace SixBirdsQGGR.Continuum.NativeCommonFourierEnvelope

/-- The actual integer Fourier frequency, in its explicit finite-coordinate norm. -/
def frequencySize (m : NativeCutoffFourierPerturbation.Mode) : ℝ :=
  ‖(WithLp.toLp 2 (fun i : Fin 3 => (m.frequency i : ℝ)) : EuclideanSpace ℝ (Fin 3))‖

/-- P6517's fixed rapidly decreasing radii, indexed once from j=0. -/
def oldDelta (modes : ℕ → NativeCutoffFourierPerturbation.Mode) (epsilon : ℝ)
    (j : ℕ) : ℝ :=
  epsilon * (1 / 2 : ℝ)^j * Real.exp (-(frequencySize (modes j))^2)

/-- The ACTUAL earned global Lipschitz constant of the actual cutoff mode. -/
def L {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode) (j : ℕ) : ℝ≥0 :=
  NativeCutoffFourierPerturbation.modeLipschitz c (modes j)

/-- ONE regulator-independent coefficient envelope. No division by L_j at zero. -/
def delta {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode) (epsilon : ℝ) (j : ℕ) : ℝ :=
  oldDelta modes epsilon j / (1 + (L c modes j : ℝ))

private theorem oldDelta_nonneg (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) (j : ℕ) : 0 ≤ oldDelta modes epsilon j := by
  unfold oldDelta
  exact mul_nonneg (mul_nonneg hepsilon (pow_nonneg (by norm_num) _)) (Real.exp_pos _).le

private theorem oldDelta_le_geometric (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) (j : ℕ) :
    oldDelta modes epsilon j ≤ epsilon * (1 / 2 : ℝ)^j := by
  have he : Real.exp (-(frequencySize (modes j))^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  simpa (config := {congrConsts := false}) only [mul_one] using
    mul_le_mul_of_nonneg_left he (mul_nonneg hepsilon (pow_nonneg (by norm_num) _))

/-- The old envelope is summable with total at most 2*epsilon, for ANY enumeration. -/
theorem oldDelta_summable_budget (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    Summable (oldDelta modes epsilon) ∧
      (∑' j, oldDelta modes epsilon j) ≤ 2 * epsilon := by
  have hmajor : HasSum (fun j : ℕ => epsilon * (1 / 2 : ℝ)^j) (2 * epsilon) := by
    simpa (config := {congrConsts := false}) only [mul_comm epsilon 2] using
      (hasSum_geometric_two.mul_left epsilon)
  have hs : Summable (oldDelta modes epsilon) :=
    hmajor.summable.of_nonneg_of_le (oldDelta_nonneg modes hepsilon)
      (oldDelta_le_geometric modes hepsilon)
  refine ⟨hs, ?_⟩
  exact (hs.tsum_le_tsum (oldDelta_le_geometric modes hepsilon) hmajor.summable).trans
    hmajor.tsum_eq.le

/-- Positive epsilon gives positive radii, and EVERY coordinate is dominated
by its original P6517 radius. The L-weighted radius is also dominated by it. -/
theorem delta_pointwise {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (j : ℕ) :
    0 < delta c modes epsilon j ∧
      delta c modes epsilon j ≤ oldDelta modes epsilon j ∧
      delta c modes epsilon j * (L c modes j : ℝ) ≤ oldDelta modes epsilon j := by
  have hL : 0 ≤ (L c modes j : ℝ) := (L c modes j).coe_nonneg
  have hden : 0 < 1 + (L c modes j : ℝ) := by linarith
  have hold : 0 < oldDelta modes epsilon j := by
    unfold oldDelta
    exact mul_pos (mul_pos hepsilon (pow_pos (by norm_num) _)) (Real.exp_pos _)
  refine ⟨div_pos hold hden, ?_, ?_⟩
  · unfold delta
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg hold.le hL]
  · unfold delta
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith

/-- Both the actual radius and its actual Lipschitz-weighted sequence are
summable; the global Lipschitz budget is at most 2*epsilon. -/
theorem delta_summable_budget {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Summable (delta c modes epsilon) ∧
    Summable (fun j => delta c modes epsilon j * (L c modes j : ℝ)) ∧
    (∑' j, delta c modes epsilon j * (L c modes j : ℝ)) ≤ 2 * epsilon := by
  have hold := oldDelta_summable_budget modes hepsilon.le
  have hd : Summable (delta c modes epsilon) :=
    hold.1.of_nonneg_of_le (fun j => (delta_pointwise c modes hepsilon j).1.le)
      (fun j => (delta_pointwise c modes hepsilon j).2.1)
  have hweighted : Summable (fun j => delta c modes epsilon j * (L c modes j : ℝ)) :=
    hold.1.of_nonneg_of_le
      (fun j => mul_nonneg (delta_pointwise c modes hepsilon j).1.le (L c modes j).coe_nonneg)
      (fun j => (delta_pointwise c modes hepsilon j).2.2)
  refine ⟨hd,hweighted, ?_⟩
  exact (hweighted.tsum_le_tsum (fun j => (delta_pointwise c modes hepsilon j).2.2)
    hold.1).trans hold.2

/-- ONE exact weighted-tail domination law. Every already-earned smooth
seminorm/rapid-tail bound for oldDelta transfers by transitivity. No Frechet
compactness or new mode-derivative bound is asserted in this statement. -/
theorem weighted_tail_inheritance {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hold : Summable (fun j => oldDelta modes epsilon j * w j)) :
    Summable (fun j => delta c modes epsilon j * w j) ∧
      ∀ N : ℕ,
        (∑' j : ℕ, delta c modes epsilon (j+N) * w (j+N)) ≤
          ∑' j : ℕ, oldDelta modes epsilon (j+N) * w (j+N) := by
  have hle (j : ℕ) : delta c modes epsilon j * w j ≤ oldDelta modes epsilon j * w j :=
    mul_le_mul_of_nonneg_right (delta_pointwise c modes hepsilon j).2.1 (hw j)
  have hnew : Summable (fun j => delta c modes epsilon j * w j) :=
    hold.of_nonneg_of_le
      (fun j => mul_nonneg (delta_pointwise c modes hepsilon j).1.le (hw j)) hle
  refine ⟨hnew, ?_⟩
  intro N
  have hnewN : Summable (fun j : ℕ => delta c modes epsilon (j+N) * w (j+N)) :=
    (summable_nat_add_iff N).2 hnew
  have holdN : Summable (fun j : ℕ => oldDelta modes epsilon (j+N) * w (j+N)) :=
    (summable_nat_add_iff N).2 hold
  exact hnewN.tsum_le_tsum (fun j => hle (j+N)) holdN

/-- EVERY finite prefix uses the SAME infinite coordinate radii. The estimate
has no alphabet-cardinality/frequency/cutoff-dependent coefficient radius. -/
theorem actual_prefix_budget {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (n : ℕ) (a : Fin n → ℝ)
    (ha : ∀ j, |a j| ≤ delta c modes epsilon j.val) :
    (NativeCutoffFourierPerturbation.lipschitzBudget c (fun j : Fin n => modes j.val) a : ℝ)
      ≤ 2 * epsilon := by
  have hold := oldDelta_summable_budget modes hepsilon.le
  simp (config := {congrConsts := false}) only [NativeCutoffFourierPerturbation.lipschitzBudget,
    NNReal.coe_sum, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]
  calc
    _ = ∑ j : Fin n, |a j| * (L c modes j.val : ℝ) := by
      simp (config := {congrConsts := false}) only [coe_nnnorm, Real.norm_eq_abs, L]
    _ ≤ ∑ j : Fin n, oldDelta modes epsilon j.val := by
      apply Finset.sum_le_sum
      intro j hj
      exact (mul_le_mul_of_nonneg_right (ha j) (L c modes j.val).coe_nonneg).trans
        (delta_pointwise c modes hepsilon j.val).2.2
    _ = ∑ j ∈ Finset.range n, oldDelta modes epsilon j :=
      Fin.sum_univ_eq_sum_range (oldDelta modes epsilon) n
    _ ≤ ∑' j, oldDelta modes epsilon j :=
      hold.1.sum_le_tsum (Finset.range n) (fun j _ => oldDelta_nonneg modes hepsilon.le j)
    _ ≤ 2 * epsilon := hold.2

/-- The SINGLE prefix applicability theorem. Besides the total scalar bound,
it returns the actual P6526 displacement with one global Lipschitz constant1/4. -/
theorem common_prefix_applicability {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ 1/8) :
    ∀ n : ℕ, ∀ a : Fin n → ℝ,
      (∀ j, |a j| ≤ delta c modes epsilon j.val) →
      (NativeCutoffFourierPerturbation.lipschitzBudget c (fun j : Fin n => modes j.val) a : ℝ)
          ≤ 2 * epsilon ∧
      (NativeCutoffFourierPerturbation.lipschitzBudget c (fun j : Fin n => modes j.val) a : ℝ)
          ≤ 1/4 ∧
      LipschitzWith (1/4)
        (NativeCutoffFourierPerturbation.displacement c (fun j : Fin n => modes j.val) a) := by
  intro n a ha
  have hb := actual_prefix_budget c modes hepsilon n a ha
  have hquarter : (NativeCutoffFourierPerturbation.lipschitzBudget c
      (fun j : Fin n => modes j.val) a : ℝ) ≤ 1/4 := by linarith
  refine ⟨hb,hquarter, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact ((NativeCutoffFourierPerturbation.displacement_lipschitz c
    (fun j : Fin n => modes j.val) a).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right hquarter dist_nonneg)

/-- The SAME infinite coefficient coordinates, without any later rescaling. -/
def Coefficients {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode) (epsilon : ℝ) :=
  {a : ℕ → ℝ // ∀ j, |a j| ≤ delta c modes epsilon j}

/-- Typed return to the actual P6529 Fourier family. The prefix index changes
only how many coordinates are used, never any coordinate's allowed radius. -/
def prefixParameter {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ 1/8)
    (a : Coefficients c modes epsilon) (n : ℕ) :
    NativePerturbationRegionReturn.FourierParameter c (1/2) :=
  ⟨n, (fun j : Fin n => modes j.val), ⟨(fun j : Fin n => a.val j.val), by
    have hb := (common_prefix_applicability c modes hepsilon hsmall n
      (fun j : Fin n => a.val j.val) (fun j => a.property j.val)).2.1
    have hhalf : (NativeCutoffFourierPerturbation.lipschitzBudget c
        (fun j : Fin n => modes j.val) (fun j : Fin n => a.val j.val) : ℝ) ≤ 1/2 := by linarith
    exact_mod_cast hhalf⟩⟩

/-- The returned parameter's displacement IS the old actual prefix family. -/
theorem prefixParameter_displacement {T0 ell : ℝ}
    (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (modes : ℕ → NativeCutoffFourierPerturbation.Mode)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hsmall : epsilon ≤ 1/8)
    (a : Coefficients c modes epsilon) (n : ℕ) :
    NativePerturbationRegionReturn.fourierDisplacement c (1/2)
        (prefixParameter c modes hepsilon hsmall a n) =
      NativeCutoffFourierPerturbation.displacement c (fun j : Fin n => modes j.val)
        (fun j : Fin n => a.val j.val) := rfl

end SixBirdsQGGR.Continuum.NativeCommonFourierEnvelope
end
