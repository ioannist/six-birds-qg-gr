import SixBirdsQGGR.Substrate.Inputs.FlowCore
import SixBirdsQGGR.Substrate.Inputs.FamilyReadouts

/-! Certificates are finite natural-number arithmetic on the actual sparse
P112 dyadic codes. No metric, separation or measure law is stored as input. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Substrate.MetricBorel
open InputCode InputCode.Flow InputFamily Retained

def rowTotal (d : ℕ) (r : Row) : ℕ :=
  scaledTerm d r.head + (r.tail.map (scaledTerm d)).sum

def rowTo (d : ℕ) (r : Row) (y : Fin 4) : ℕ :=
  (if primaryLens r.head.column=y then scaledTerm d r.head else 0) +
    (r.tail.map (fun t => if primaryLens t.column=y then scaledTerm d t else 0)).sum

def block (d : ℕ) (F : Fin 32 → Row) (x y : Fin 4) : ℕ :=
  ∑ i,if primaryLens i=x then rowTo d (F i) y else 0

def cross (d : ℕ) (F : Fin 32 → Row) (x y : Fin 4) : ℕ :=
  block d F x y + block d F y x

def Certificate (d : ℕ) (F : Fin 32 → Row) : Prop :=
  (∀ i, bounded d (F i)) ∧
  (∀ i,7*2^d ≤ 8*rowTotal d (F i) ∧ rowTotal d (F i) ≤ 2*2^d) ∧
  (∀ x y : Fin 4,x<y → cross d F x y ≤ 7*2^d) ∧
  (∀ x : Fin 4,x≠1 → 0 < cross d F 1 x)

instance (d : ℕ) (F : Fin 32 → Row) : Decidable (Certificate d F) := by
  unfold Certificate
  infer_instance

theorem cross_comm (d : ℕ) (F : Fin 32 → Row) (x y : Fin 4) :
    cross d F x y=cross d F y x := Nat.add_comm _ _

theorem certificate_cross (d : ℕ) (F : Fin 32 → Row) (h : Certificate d F)
    (x y : Fin 4) (hxy : x≠y) : cross d F x y ≤ 7*2^d := by
  rcases lt_or_gt_of_ne hxy with hlt|hgt
  · exact h.2.2.1 x y hlt
  · rw [cross_comm]
    exact h.2.2.1 y x hgt

theorem row_total_return (d : ℕ) (r : Row) :
    rowTotal d r=∑ j : Fin 32,
      ((if r.head.column=j then scaledTerm d r.head else 0)+scaledTail d r.tail j) := by
  have ht : ∀ ts : List Term,(ts.map (scaledTerm d)).sum=∑ j : Fin 32,scaledTail d ts j := by
    intro ts
    induction ts with
    | nil => simp [scaledTail]
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,scaledTail]
      rw [Finset.sum_add_distrib]
      simpa using congrArg (fun n => scaledTerm d t+n) ih
  simp only [rowTotal,Finset.sum_add_distrib]
  rw [ht]
  simp

theorem row_to_return (d : ℕ) (r : Row) (y : Fin 4) :
    rowTo d r y=∑ j : Fin 32,if primaryLens j=y then
      ((if r.head.column=j then scaledTerm d r.head else 0)+scaledTail d r.tail j) else 0 := by
  have term : ∀ (t : Term),
      (if primaryLens t.column=y then scaledTerm d t else 0)=
      ∑ j : Fin 32,if primaryLens j=y then (if t.column=j then scaledTerm d t else 0) else 0 := by
    intro t
    have he : ∀ j : Fin 32,
        (if primaryLens j=y then (if t.column=j then scaledTerm d t else 0) else 0)=
        (if t.column=j then (if primaryLens t.column=y then scaledTerm d t else 0) else 0) := by
      intro j
      by_cases h : t.column=j
      · subst j;simp
      · simp [h]
    simp_rw [he]
    simp
  have tail : ∀ ts : List Term,
      (ts.map (fun t => if primaryLens t.column=y then scaledTerm d t else 0)).sum=
      ∑ j : Fin 32,if primaryLens j=y then scaledTail d ts j else 0 := by
    intro ts
    induction ts with
    | nil => simp [scaledTail]
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,scaledTail]
      have split_sum : ∀ (j : Fin 32) (a b : ℕ),
          (if primaryLens j=y then a+b else 0)=
          (if primaryLens j=y then a else 0)+(if primaryLens j=y then b else 0) := by
        intro j a b
        split_ifs <;> simp
      simp_rw [split_sum]
      rw [Finset.sum_add_distrib,← term t]
      exact congrArg (fun n => (if primaryLens t.column=y then scaledTerm d t else 0)+n)
        (by simpa only [scaledTail] using ih)
  unfold rowTo
  rw [term,tail]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem row_total_mass (d : ℕ) (F : Fin 32 → Row) (i : Fin 32) :
    rowTotal d (F i)=rowMass d F i := row_total_return d (F i)

def realBlock (K : Kernel) (x y : Fin 4) : ℝ :=
  ∑ i,if primaryLens i=x then (∑ j,if primaryLens j=y then K i j else 0) else 0

theorem block_return (d : ℕ) (F : Fin 32 → Row) (x y : Fin 4) :
    (block d F x y : ℝ)=realBlock (fun i j => (matrix d F i j : ℝ)) x y := by
  unfold block realBlock
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rw [row_to_return]
    push_cast
    simp [matrix]
  · rfl

theorem real_block_scaled (d : ℕ) (F : Fin 32 → Row) (h : ∀ i,bounded d (F i))
    (x y : Fin 4) : realBlock (rawKernel F) x y=(block d F x y : ℝ)/(2 : ℝ)^d := by
  rw [block_return]
  unfold realBlock
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hj
    · exact kernel_scaled d F h i j
    · simp
  · simp

end SixBirdsQGGR.Substrate.MetricBorel
