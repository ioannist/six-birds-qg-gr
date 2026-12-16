import SixBirdsQGGR.Replica.Normalization.Basic

noncomputable section
open scoped BigOperators
open Filter Topology
namespace SixBirdsQGGR.Replica.Normalization
open Real

/-- Every finite nonnegative rational family admits a common positive natural
 denominator, including an empty edge family and zero capacities. -/
theorem rational_common_denominator {E : Type*} [Fintype E] (c : E→ℚ)
    (hc : ∀ e,0≤c e) : ∃ (L : ℕ) (n : E→ℕ),0<L ∧ ∀ e,(c e : ℝ)=(n e : ℝ)/L := by
  classical
  let L : ℕ := ∏ e,(c e).den
  let m : E→ℕ := fun e => ∏ f ∈ Finset.univ.erase e,(c f).den
  refine ⟨L,fun e => (c e).num.toNat*m e,(by simpa [L] using (Finset.prod_pos (s := Finset.univ) (fun e _ => (c e).den_pos))),?_⟩
  intro e
  have hmul : m e*(c e).den=L := by
    simpa [m,L] using (Finset.prod_erase_mul Finset.univ (fun f => (c f).den) (Finset.mem_univ e))
  have hnum : ((c e).num.toNat : ℤ)=(c e).num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hc e))
  have hr : (c e : ℝ)=((c e).num : ℝ)/(c e).den := Rat.cast_def _
  rw [hr,← hmul]
  push_cast
  rw [show ((c e).num.toNat : ℝ)=((c e).num : ℝ) by exact_mod_cast hnum]
  have hm : (m e : ℝ)≠0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun f _ => (c f).den_ne_zero))
  field_simp

def scaleNat (b L k : ℕ) : ℕ := b^(L*(k+1))
def dimensionNat (b : ℕ) {E : Type*} (n : E→ℕ) (k : ℕ) (e : E) : ℕ := b^(n e*(k+1))
def scale (b L : ℕ) (k : ℕ) : ℝ := scaleNat b L k

theorem scale_gt_one (b L : ℕ) (hb : 2≤b) (hL : 0<L) (k : ℕ) : 1<scale b L k := by
  unfold scale scaleNat
  push_cast
  exact one_lt_pow₀ (by exact_mod_cast (show 1<b by omega))
    (Nat.mul_ne_zero hL.ne' (by omega))

theorem dimension_positive (b : ℕ) {E : Type*} (n : E→ℕ) (hb : 2≤b) (k : ℕ) (e : E) :
    0<dimensionNat b n k e := pow_pos (by omega) _

/-- q_k tends to infinity while the graph and capacities stay fixed. -/
theorem scale_tendsto (b L : ℕ) (hb : 2≤b) (hL : 0<L) : Tendsto (scale b L) atTop atTop := by
  have hp : 1<(b : ℝ)^L := one_lt_pow₀ (by exact_mod_cast (show 1<b by omega)) hL.ne'
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hp).comp (tendsto_add_atTop_nat 1)
  convert ht using 1
  funext k
  simp [scale,scaleNat,pow_mul]

theorem log_dimension_ratio (b L : ℕ) {E : Type*} (n : E→ℕ) (hb : 2≤b)
    (hL : 0<L) (k : ℕ) (e : E) :
    log (dimensionNat b n k e : ℝ)/log (scale b L k)=(n e : ℝ)/L := by
  simp only [dimensionNat,scale,scaleNat,Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hb' : log (b : ℝ)≠0 := (log_pos (by exact_mod_cast (show 1<b by omega))).ne'
  have hk : (k : ℝ)+1≠0 := by positivity
  have hL' : (L : ℝ)≠0 := by exact_mod_cast hL.ne'
  field_simp
  <;> ring

theorem integer_rpow_realization (b L : ℕ) {E : Type*} (n : E→ℕ) (hb : 2≤b)
    (hL : 0<L) (k : ℕ) (e : E) :
    (scale b L k)^((n e : ℝ)/L)=(dimensionNat b n k e : ℝ) := by
  rw [← log_dimension_ratio b L n hb hL k e]
  rw [rpow_def_of_pos (lt_trans zero_lt_one (scale_gt_one b L hb hL k))]
  have hq := (log_pos (scale_gt_one b L hb hL k)).ne'
  rw [mul_div_cancel₀ _ hq,exp_log (by exact_mod_cast dimension_positive b n hb k e)]

end SixBirdsQGGR.Replica.Normalization
