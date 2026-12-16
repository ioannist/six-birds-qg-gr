import BornCalculus.Boundaries.Lift
import SixBirdsQGGR.Substrate.Inputs.PlotMarkov

/-! Actual retained nonnegative positive-row K versus its separately declared
row-normalized Markov proxy. Original dynamics normalizes pK^m AFTER applying
the original power; it never substitutes powers of the row proxy. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.Retained
open Matrix
abbrev Wire := Fin 32
abbrev Kernel := Matrix Wire Wire ℝ

def rows (K : Kernel) (i : Wire) : ℝ := ∑ j,K i j
def raw (K : Kernel) (p : Wire → ℝ) (j : Wire) : ℝ := ∑ i,p i*K i j
def total (K : Kernel) (p : Wire → ℝ) : ℝ := ∑ j,raw K p j
def normalized (K : Kernel) (p : Wire → ℝ) (j : Wire) : ℝ := raw K p j/total K p
def proxy (K : Kernel) : Kernel := fun i j => K i j/rows K i

theorem total_row_formula (K : Kernel) (p : Wire → ℝ) : total K p=∑ i,p i*rows K i := by
  unfold total raw rows
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem rows_mul (A B : Kernel) (i : Wire) : rows (A*B) i=∑ j,A i j*rows B j := by
  unfold rows
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem raw_nonnegative (K : Kernel) (hK : ∀ i j,0 ≤ K i j) (p : Wire → ℝ)
    (hp : ∀ i,0 ≤ p i) (j : Wire) : 0 ≤ raw K p j :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hK i j))

theorem total_positive (K : Kernel) (hrow : ∀ i,0 < rows K i) (p : BornCalculus.Simplex32) :
    0 < total K p.val := by
  rw [total_row_formula]
  have hi : ∃ i,0 < p.val i := by
    by_contra h
    push_neg at h
    have hz := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => h i)
    rw [p.property.2] at hz
    norm_num at hz
  obtain ⟨i,hi⟩ := hi
  exact Finset.sum_pos' (fun j _ => mul_nonneg (p.property.1 j) (hrow j).le)
    ⟨i,Finset.mem_univ i,mul_pos hi (hrow i)⟩

theorem normalized_simplex (K : Kernel) (hK : ∀ i j,0 ≤ K i j) (hrow : ∀ i,0 < rows K i)
    (p : BornCalculus.Simplex32) :
    (∀ j,0 ≤ normalized K p.val j) ∧ (∑ j,normalized K p.val j)=1 := by
  have ht := total_positive K hrow p
  refine ⟨fun j => div_nonneg (raw_nonnegative K hK p.val p.property.1 j) ht.le,?_⟩
  change (∑ j,raw K p.val j/total K p.val)=1
  rw [← Finset.sum_div]
  exact div_self ht.ne'

theorem original_update_return (K : Kernel) (p : BornCalculus.Simplex32) :
    normalized K p.val=BornCalculus.normalizedKernel32 K p := by
  funext j
  simp only [normalized,raw,total,BornCalculus.normalizedKernel32,Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_comm]

theorem proxy_stochastic (K : Kernel) (hK : ∀ i j,0 ≤ K i j) (hrow : ∀ i,0 < rows K i) :
    GeoSBT.IsStochastic (proxy K) := by
  intro i
  refine ⟨fun j => div_nonneg (hK i j) (hrow i).le,?_⟩
  change (∑ j,K i j/rows K i)=1
  rw [← Finset.sum_div]
  exact div_self (hrow i).ne'

theorem mul_nonnegative_positive_rows (A B : Kernel)
    (hA : ∀ i j,0 ≤ A i j) (hAr : ∀ i,0 < rows A i)
    (hB : ∀ i j,0 ≤ B i j) (hBr : ∀ i,0 < rows B i) :
    (∀ i j,0 ≤ (A*B) i j) ∧ (∀ i,0 < rows (A*B) i) := by
  constructor
  · intro i j
    change 0 ≤ ∑ k,A i k*B k j
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (hA i k) (hB k j))
  · intro i
    rw [rows_mul]
    have hi : ∃ j,0 < A i j := by
      by_contra h
      push_neg at h
      have hz := Finset.sum_nonpos (fun j (_ : j ∈ Finset.univ) => h j)
      exact (not_le_of_gt (hAr i)) hz
    obtain ⟨j,hj⟩ := hi
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hA i k) (hBr k).le)
      ⟨j,Finset.mem_univ j,mul_pos hj (hBr j)⟩

theorem powers_admissible (K : Kernel) (hK : ∀ i j,0 ≤ K i j) (hrow : ∀ i,0 < rows K i) (m : ℕ) :
    (∀ i j,0 ≤ (K^m) i j) ∧ (∀ i,0 < rows (K^m) i) := by
  induction m with
  | zero => simp [rows,Matrix.one_apply];exact fun i j => by split_ifs <;> norm_num
  | succ m ih => simpa only [pow_succ] using mul_nonnegative_positive_rows (K^m) K ih.1 ih.2 hK hrow

def originalDynamics (K : Kernel) (hK : ∀ i j,0 ≤ K i j) (hrow : ∀ i,0 < rows K i)
    (m : ℕ) (p : BornCalculus.Simplex32) : BornCalculus.Simplex32 :=
  ⟨normalized (K^m) p.val,normalized_simplex (K^m) (powers_admissible K hK hrow m).1
    (powers_admissible K hK hrow m).2 p⟩

theorem original_power_update_return (K : Kernel) (hK : ∀ i j,0 ≤ K i j)
    (hrow : ∀ i,0 < rows K i) (m : ℕ) (p : BornCalculus.Simplex32) :
    (originalDynamics K hK hrow m p).val=BornCalculus.normalizedKernel32 (K^m) p :=
  original_update_return (K^m) p

end SixBirdsQGGR.Substrate.Retained
