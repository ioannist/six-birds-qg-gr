import SixBirdsQGGR.Replica.PositiveGluing.Native

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.PositiveGluing
variable {X H I K Y E F : Type*}
variable [Fintype X] [Fintype H] [Fintype I] [Fintype K] [Fintype Y]
  [Fintype E] [Fintype F]
variable [DecidableEq X]
variable [DecidableEq H]
variable [DecidableEq I]
variable [DecidableEq K]
variable [DecidableEq Y]


/-- External and hidden spins are independent primitive assignment data. -/
def spins (x : X→Bool) (h : H→Bool) (y : Y→Bool) : X ⊕ (H ⊕ Y)→Bool :=
  Sum.elim x (Sum.elim h y)

def table (G : CutGraph.Graph (X ⊕ (H ⊕ Y)) E) (w : E→ℝ)
    (x : X→Bool) (y : Y→Bool) : ℝ := ∑ h : H→Bool,weight G w (spins x h y)

def leftVertex : X ⊕ (H ⊕ I) → X ⊕ ((H ⊕ (I ⊕ K)) ⊕ Y) :=
  Sum.elim Sum.inl (Sum.elim (fun h => Sum.inr (Sum.inl (Sum.inl h)))
    (fun i => Sum.inr (Sum.inl (Sum.inr (Sum.inl i)))))
def rightVertex : I ⊕ (K ⊕ Y) → X ⊕ ((H ⊕ (I ⊕ K)) ⊕ Y) :=
  Sum.elim (fun i => Sum.inr (Sum.inl (Sum.inr (Sum.inl i))))
    (Sum.elim (fun k => Sum.inr (Sum.inl (Sum.inr (Sum.inr k)))) (fun y => Sum.inr (Sum.inr y)))

/-- The interface vertex I is shared, while E⊕F gives explicit disjoint edge
ownership. No edge weight is counted twice or removed at gluing. -/
def glue (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) :
    CutGraph.Graph (X ⊕ ((H ⊕ (I ⊕ K)) ⊕ Y)) (E ⊕ F) where
  source := Sum.elim (fun e => leftVertex (G.source e)) (fun f => rightVertex (Q.source f))
  target := Sum.elim (fun e => leftVertex (G.target e)) (fun f => rightVertex (Q.target f))

theorem split_assignment_sum {A B R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [AddCommMonoid R] (f : (A ⊕ B→Bool)→R) :
    (∑ s : A ⊕ B→Bool,f s)=∑ a : A→Bool,∑ b : B→Bool,f (Sum.elim a b) := by
  have h := (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f
  rw [Fintype.sum_prod_type] at h
  exact h.symm

theorem spins_left (x : X→Bool) (h : H→Bool) (i : I→Bool) (k : K→Bool) (y : Y→Bool)
    (z : X ⊕ (H ⊕ I)) :
    spins x (Sum.elim h (Sum.elim i k)) y (leftVertex z)=spins x h i z := by
  rcases z with x|h|i <;> rfl

theorem spins_right (x : X→Bool) (h : H→Bool) (i : I→Bool) (k : K→Bool) (y : Y→Bool)
    (z : I ⊕ (K ⊕ Y)) :
    spins x (Sum.elim h (Sum.elim i k)) y (rightVertex z)=spins i k y z := by
  rcases z with i|k|y <;> rfl

theorem glue_weight (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (w : E→ℝ) (v : F→ℝ)
    (x : X→Bool) (h : H→Bool) (i : I→Bool) (k : K→Bool) (y : Y→Bool) :
    weight (glue G Q) (Sum.elim w v) (spins x (Sum.elim h (Sum.elim i k)) y)=
      weight G w (spins x h i)*weight Q v (spins i k y) := by
  rw [weight,Fintype.prod_sum_type]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro e _ <;>
    simp only [glue,Sum.elim_inl,Sum.elim_inr,spins_left,spins_right]

theorem table_positive (G : CutGraph.Graph (X ⊕ (H ⊕ Y)) E) (w : E→ℝ)
    (hw : ∀ e,0<w e) (x : X→Bool) (y : Y→Bool) : 0<table G w x y :=
  Finset.sum_pos (fun h _ => weight_pos G w hw _) Finset.univ_nonempty

/-- Exact full-vector transfer, derived by splitting actual hidden assignments
and distributing the primitive edge weights, before any division or logarithm. -/
theorem table_glue (G : CutGraph.Graph (X ⊕ (H ⊕ I)) E)
    (Q : CutGraph.Graph (I ⊕ (K ⊕ Y)) F) (w : E→ℝ) (v : F→ℝ)
    (x : X→Bool) (y : Y→Bool) :
    table (glue G Q) (Sum.elim w v) x y =
      ∑ i : I→Bool,table G w x i*table Q v i y := by
  unfold table
  rw [split_assignment_sum]
  simp_rw [split_assignment_sum,glue_weight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]

/-- All finite transfer contractions are associative; interfaces may differ. -/
theorem contract_assoc {A B C D : Type*} [Fintype B] [Fintype C]
    (P : Matrix A B ℝ) (Q : Matrix B C ℝ) (R : Matrix C D ℝ) :
    (P*Q)*R=P*(Q*R) := Matrix.mul_assoc _ _ _

/-- Arbitrarily many declared transfers on a common finite interface. Every
factor and intermediate sum is retained, and concatenation is actual product. -/
theorem repeated_contraction {A : Type*} [Fintype A] [DecidableEq A]
    (u v : List (Matrix A A ℝ)) : (u++v).prod=u.prod*v.prod := List.prod_append

theorem contract_nonnegative {A B C : Type*} [Fintype B]
    (P : Matrix A B ℝ) (Q : Matrix B C ℝ)
    (hP : ∀ a b,0≤P a b) (hQ : ∀ b c,0≤Q b c) :
    ∀ a c,0≤(P*Q) a c := by
  intro a c
  exact Finset.sum_nonneg (fun b _ => mul_nonneg (hP a b) (hQ b c))
end SixBirdsQGGR.Replica.PositiveGluing
