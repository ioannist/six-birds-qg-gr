import SixBirdsQGGR.Replica.CapacityBridge.Cuts
import SixBirdsQGGR.Replica.CapacityBridge.Spectra
import SixBirdsQGGR.Cuts.Response

noncomputable section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
namespace SixBirdsQGGR.Capacity

def inBase (q x : ℝ) : ℝ := x / Real.log q

theorem base_log_pos (q : ℝ) (hq : 1<q) : 0<Real.log q := Real.log_pos hq

theorem base_capacities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Density ι) (q : ℝ) (hq : 1<q) :
    0 ≤ inBase q (c1 ρ) ∧ 0 ≤ inBase q (c2 ρ) :=
  ⟨div_nonneg (capacities_nonnegative ρ).1 (base_log_pos q hq).le,
   div_nonneg (capacities_nonnegative ρ).2 (base_log_pos q hq).le⟩

theorem base_flat (D : ℕ) (hD : 0<D) (q : ℝ) :
    inBase q (c1 (uniformDensity D hD)) = Real.log D/Real.log q ∧
    inBase q (c2 (uniformDensity D hD)) = Real.log D/Real.log q := by
  rw [(uniform_capacities D hD).1,(uniform_capacities D hD).2]
  exact ⟨rfl,rfl⟩

variable {E J : Type*} [Fintype E] [Fintype J] [Nonempty J]

theorem value_base (Y : J→E→ℝ) (c : E→ℝ) (q : ℝ) (hq : 1<q) :
    FiniteCuts.value Y (fun e => inBase q (c e)) = inBase q (FiniteCuts.value Y c) := by
  simpa only [inBase,div_eq_mul_inv,mul_comm] using
    value_scale Y c (Real.log q)⁻¹ (inv_nonneg.mpr (base_log_pos q hq).le)

theorem l1_base (c d : E→ℝ) (q : ℝ) (hq : 1<q) :
    (∑ e, |inBase q (c e)-inBase q (d e)|) = inBase q (∑ e, |c e-d e|) := by
  simp only [inBase, ← sub_div,abs_div,abs_of_pos (base_log_pos q hq),Finset.sum_div]

theorem common_base_bridge (Y : J→E→ℝ) (hY : ∀ j e,Y j e=0 ∨ Y j e=1)
    (c d : E→ℝ) (q : ℝ) (hq : 1<q) :
    |inBase q (FiniteCuts.value Y c)-inBase q (FiniteCuts.value Y d)| ≤
      ∑ e, |inBase q (c e)-inBase q (d e)| := by
  rw [← value_base Y c q hq,← value_base Y d q hq]
  exact binary_lipschitz Y hY _ _

theorem graph_base {V : Type*} [Fintype V] [DecidableEq V]
    (G : CutGraph.Graph V E) (T A : Finset V) (c : E→ℝ) (q : ℝ) (hq : 1<q) :
    CutGraph.minCut G T A (fun e => inBase q (c e)) = inBase q (CutGraph.minCut G T A c) :=
  value_base _ c q hq

theorem graph_common_base_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : CutGraph.Graph V E) (T A : Finset V) (c d : E→ℝ) (q : ℝ) (hq : 1<q) :
    |inBase q (CutGraph.minCut G T A c)-inBase q (CutGraph.minCut G T A d)| ≤
      ∑ e, |inBase q (c e)-inBase q (d e)| :=
  common_base_bridge _ (CutGraph.incidence_binary G T A) c d q hq

/-- Unit changes apply to derivatives only after an actual differentiability proof. -/
theorem derivative_base (f : ℝ→ℝ) (f' t q : ℝ) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x => inBase q (f x)) (inBase q f') t := hf.div_const _

/-- This uses the genuine supported T5 entropy derivative, including a possibly
rank-deficient encoded ambient density, and its positive support hypotheses. -/
theorem supported_entropy_derivative_base {ι κ X : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (V : CMatrix κ ι) (hV : IsEncoding V) (σ : Density ι) (hσ : σ.matrix.PosDef)
    (R : X →L[ℝ] EntropyVariation.SelfAdjointMatrix ι)
    (hR : ∀ v, Matrix.trace (R v : CMatrix ι ι)=0) (v : X) (q : ℝ) :
    HasDerivAt (fun t => inBase q (ModularCut.supportedEntropyAlong V σ R v t))
      (inBase q (ModularCut.modularCovector σ R v)) 0 :=
  derivative_base _ _ _ q (ModularCut.supportedEntropyAlong_hasDerivAt V hV σ hσ R hR v)

theorem cut_ledger_derivative_base (Y : J→E→ℝ) (c h : E→ℝ) (j : J)
    (hc : c ∈ FiniteCuts.rowChamber Y j) (q : ℝ) :
    HasDerivAt (fun t : ℝ => inBase q (FiniteCuts.value Y (c+t • h)))
      (inBase q (∑ e,Y j e*h e)) 0 :=
  derivative_base _ _ _ q (FiniteCuts.value_hasDerivAt_row Y j c h hc)
end SixBirdsQGGR.Capacity
