import SixBirdsQGGR.Substrate.Inputs.RowCode
import SixBirdsQGGR.Substrate.Inputs.RetainedAction

/-! Constructive stationary law from integer flow potentials on the actual
sparse dyadic rows. Numeric instances must prove exponent bounds, nonzero
potential and balance; none is a field assuming a stationary law. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.InputCode.Flow
open Retained

deriving instance DecidableEq for Term

def bounded (d : ℕ) (r : Row) : Prop := r.head.exponent ≤ d ∧ ∀ t ∈ r.tail,t.exponent ≤ d
instance (d : ℕ) (r : Row) : Decidable (bounded d r) := by unfold bounded;infer_instance

def scaledTerm (d : ℕ) (t : Term) : ℕ := (t.predecessor+1)*2^(d-t.exponent)
def scaledTail (d : ℕ) (ts : List Term) (j : Fin 32) : ℕ :=
  (ts.map (fun t => if t.column=j then scaledTerm d t else 0)).sum

def matrix (d : ℕ) (F : Fin 32 → Row) (i j : Fin 32) : ℕ :=
  (if (F i).head.column=j then scaledTerm d (F i).head else 0)+scaledTail d (F i).tail j

def rowMass (d : ℕ) (F : Fin 32 → Row) (i : Fin 32) : ℕ := ∑ j,matrix d F i j

def balance (d : ℕ) (F : Fin 32 → Row) (t : Fin 32 → ℕ) : Prop :=
  (∀ i,bounded d (F i)) ∧ (∃ i,0 < t i) ∧ ∀ j,(∑ i,t i*matrix d F i j)=rowMass d F j*t j
instance (d : ℕ) (F : Fin 32 → Row) (t : Fin 32 → ℕ) : Decidable (balance d F t) := by
  unfold balance;infer_instance

def rawKernel (F : Fin 32 → Row) : Retained.Kernel := fun i j => coefficient (F i) j

theorem term_scaled (d : ℕ) (t : Term) (ht : t.exponent ≤ d) :
    t.value=(scaledTerm d t : ℝ)/(2 : ℝ)^d := by
  apply (eq_div_iff (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0))).mpr
  have hd : (2 : ℝ)^d=(2 : ℝ)^(d-t.exponent)*(2 : ℝ)^t.exponent := by
    rw [← pow_add,Nat.sub_add_cancel ht]
  rw [Term.value,scaledTerm,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,hd]
  field_simp <;> ring

theorem tail_scaled (d : ℕ) (ts : List Term) (h : ∀ t ∈ ts,t.exponent ≤ d) (j : Fin 32) :
    tailCoefficient ts j=(scaledTail d ts j : ℝ)/(2 : ℝ)^d := by
  induction ts with
  | nil => simp [tailCoefficient,scaledTail]
  | cons t ts ih =>
    have ht := h t (by simp)
    have hts : ∀ a ∈ ts,a.exponent ≤ d := fun a ha => h a (by simp [ha])
    simp only [tailCoefficient,scaledTail,List.map_cons,List.sum_cons,Nat.cast_add]
    rw [add_div]
    split_ifs with hc
    · rw [term_scaled d t ht]
      exact congrArg (fun x : ℝ => (scaledTerm d t : ℝ)/(2 : ℝ)^d+x) (ih hts)
    · simp only [Nat.cast_zero,zero_div,zero_add]
      exact ih hts

theorem kernel_scaled (d : ℕ) (F : Fin 32 → Row) (h : ∀ i,bounded d (F i)) (i j : Fin 32) :
    rawKernel F i j=(matrix d F i j : ℝ)/(2 : ℝ)^d := by
  rw [rawKernel,coefficient,matrix,Nat.cast_add,add_div,tail_scaled d _ (h i).2]
  split_ifs with hc
  · rw [term_scaled d _ (h i).1]
  · simp

theorem row_mass_positive (d : ℕ) (F : Fin 32 → Row) (i : Fin 32) : 0 < rowMass d F i := by
  have ht : 0 < scaledTerm d (F i).head := by unfold scaledTerm;positivity
  have hj : 0 < matrix d F i (F i).head.column := by
    unfold matrix
    split_ifs with h
    · omega
    · exact False.elim (h rfl)
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨(F i).head.column,Finset.mem_univ _,hj⟩

theorem real_rows_scaled (d : ℕ) (F : Fin 32 → Row) (h : ∀ i,bounded d (F i)) (i : Fin 32) :
    Retained.rows (rawKernel F) i=(rowMass d F i : ℝ)/(2 : ℝ)^d := by
  unfold Retained.rows
  simp_rw [kernel_scaled d F h]
  rw [← Finset.sum_div]
  exact congrArg (fun x : ℝ => x / (2 : ℝ)^d) (Nat.cast_sum Finset.univ (fun j => matrix d F i j)).symm

theorem proxy_scaled (d : ℕ) (F : Fin 32 → Row) (h : ∀ i,bounded d (F i)) (i j : Fin 32) :
    Retained.proxy (rawKernel F) i j=(matrix d F i j : ℝ)/(rowMass d F i : ℝ) := by
  rw [Retained.proxy,kernel_scaled d F h,real_rows_scaled d F h]
  have hr : (rowMass d F i : ℝ) ≠ 0 := by exact_mod_cast (row_mass_positive d F i).ne'
  field_simp <;> ring

def denominator (d : ℕ) (F : Fin 32 → Row) (t : Fin 32 → ℕ) : ℕ := ∑ i,rowMass d F i*t i

def stationary (d : ℕ) (F : Fin 32 → Row) (t : Fin 32 → ℕ) (i : Fin 32) : ℝ :=
  ((rowMass d F i*t i : ℕ) : ℝ)/(denominator d F t : ℝ)

theorem denominator_positive (d : ℕ) (F : Fin 32 → Row) (t : Fin 32 → ℕ)
    (h : ∃ i,0 < t i) : 0 < denominator d F t := by
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨i,Finset.mem_univ i,Nat.mul_pos (row_mass_positive d F i) hi⟩

theorem stationary_distribution (d : ℕ) (F : Fin 32 → Row) (t : Fin 32 → ℕ)
    (h : ∃ i,0 < t i) : GeoSBT.IsDistribution (stationary d F t) := by
  have hd : (denominator d F t : ℝ) ≠ 0 := by exact_mod_cast (denominator_positive d F t h).ne'
  constructor
  · intro i
    unfold stationary
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · unfold stationary
    rw [← Finset.sum_div]
    have he : (∑ i,((rowMass d F i*t i : ℕ) : ℝ))=(denominator d F t : ℝ) := (Nat.cast_sum Finset.univ (fun i => rowMass d F i*t i)).symm
    rw [he,div_self hd]

theorem stationary_return (d : ℕ) (F : Fin 32 → Row) (t : Fin 32 → ℕ) (h : balance d F t) (j : Fin 32) :
    (∑ i,stationary d F t i*Retained.proxy (rawKernel F) i j)=stationary d F t j := by
  have hd : (denominator d F t : ℝ) ≠ 0 := by exact_mod_cast (denominator_positive d F t h.2.1).ne'
  simp_rw [proxy_scaled d F h.1]
  calc
    _ = ∑ i,((t i*matrix d F i j : ℕ) : ℝ)/(denominator d F t : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      have hr : (rowMass d F i : ℝ) ≠ 0 := by exact_mod_cast (row_mass_positive d F i).ne'
      unfold stationary
      rw [Nat.cast_mul, Nat.cast_mul]
      field_simp
      <;> ring
    _ = ((∑ i,t i*matrix d F i j : ℕ) : ℝ)/(denominator d F t : ℝ) := by
      rw [← Finset.sum_div]
      exact congrArg (fun x : ℝ => x / (denominator d F t : ℝ))
        (Nat.cast_sum Finset.univ (fun i => t i*matrix d F i j)).symm
    _ = stationary d F t j := by rw [h.2.2 j];rfl

end SixBirdsQGGR.Substrate.InputCode.Flow
