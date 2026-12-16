import SixBirdsQGGR.Replica.PositiveGluing

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.PositiveGluing.Controls
open Real FiniteSoftMin

theorem sum_unit_spins (f : (Unit→Bool)→ℝ) :
    (∑ h : Unit→Bool,f h)=f (fun _ => false)+f (fun _ => true) := by
  have h := (Equiv.funUnique Unit Bool).symm.sum_comp f
  have he (b : Bool) : uniqueElim (α := fun _ : Unit => Bool) b=(fun _ : Unit => b) := by
    funext u
    exact uniqueElim_const b u
  simpa [Equiv.funUnique,Equiv.piUnique,he,add_comm] using h.symm

/-- An actual three-vertex/two-edge path with both external spins retained. -/
def path : CutGraph.Graph (Unit ⊕ (Unit ⊕ Unit)) (Fin 2) where
  source := ![Sum.inl (),Sum.inr (Sum.inl ())]
  target := ![Sum.inr (Sum.inl ()),Sum.inr (Sum.inr ())]

theorem path_table (u v : ℝ) (a b : Bool) :
    table path ![u,v] (fun _ => a) (fun _ => b)=
      edge u a false*edge v false b+edge u a true*edge v true b := by
  rw [table,sum_unit_spins]
  simp [weight,path,spins,Fin.prod_univ_two]

theorem path_equal (u v : ℝ) : table path ![u,v] (fun _ => false) (fun _ => false)=1+u*v := by
  rw [path_table]
  simp [edge]

theorem path_different (u v : ℝ) : table path ![u,v] (fun _ => false) (fun _ => true)=u+v := by
  rw [path_table]
  simp [edge,add_comm]

/-- The actual star has one summed center and every leaf boundary coordinate. -/
def star (B : Type*) : CutGraph.Graph (B ⊕ (Unit ⊕ Empty)) B where
  source := Sum.inl
  target := fun _ => Sum.inr (Sum.inl ())

theorem star_table {B : Type*} [Fintype B] (w : B→ℝ) (b : B→Bool) :
    table (star B) w b (fun z => nomatch z)=
      (∏ j,edge (w j) (b j) false)+(∏ j,edge (w j) (b j) true) := by
  rw [table,sum_unit_spins]
  rfl

theorem path_three_edge_associative (u v w : ℝ) :
    (fun a b : Bool => ∑ i : Bool,(∑ j : Bool,edge u a j*edge v j i)*edge w i b)=
    (fun a b : Bool => ∑ j : Bool,edge u a j*(∑ i : Bool,edge v j i*edge w i b)) := by
  exact congrArg (fun M : Matrix Bool Bool ℝ => fun a b => M a b)
    (contract_assoc (edge u) (edge v) (edge w))

/-- Retaining only local scalar ratios loses the full-vector contraction:
the path ratio (u+v)/(1+uv) is not the product of its local edge ratios. -/
theorem ratio_first_rejected :
    (table path ![(1/2 : ℝ),1/3] (fun _ => false) (fun _ => true))/
      (table path ![(1/2 : ℝ),1/3] (fun _ => false) (fun _ => false)) ≠
      (1/2 : ℝ)*(1/3) := by
  rw [path_equal,path_different]
  norm_num

/-- An explicitly shared edge would be squared; endpoint sharing does not
license duplicating its edge ownership. -/
theorem shared_edge_double_count_rejected : (1/2 : ℝ)*(1/2)≠(1/2 : ℝ) := by norm_num

/-- Signed leading coefficients cancel, changing the actual logarithmic
valuation from the unsigned leading exponent zero to exponent one. -/
theorem signed_cancellation (q : ℝ) (hq : 1<q) :
    -log ((1 : ℝ)-1+q⁻¹)/log q=1 := by
  have hl := log_pos hq
  simp only [sub_self,zero_add,log_inv,neg_neg]
  exact div_self hl.ne'

theorem unsigned_three_terms_minimum : minimum ![(0 : ℝ),0,1]=0 := by
  rw [minimum_eq_of_le _ 0 (by intro k; fin_cases k <;> norm_num)]
  rfl

theorem signed_leading_minimum_rejected :
    -log ((1 : ℝ)-1+(2 : ℝ)⁻¹)/log 2 ≠ minimum ![(0 : ℝ),0,1] := by
  rw [signed_cancellation 2 (by norm_num),unsigned_three_terms_minimum]
  norm_num

theorem repeated_exponents_retained : positivePolynomial ![2,2]=
    (2 : Polynomial ℝ)*Polynomial.X^2 := by
  simp [positivePolynomial,Fin.sum_univ_two,Polynomial.monomial_one_right_eq_X_pow]
  ring

theorem zero_coordinate_not_positive : ¬0<evaluate (fun z : Fin 0 => Fin.elim0 z) (1 : ℝ) := by
  rw [evaluate_zero]
  norm_num
end SixBirdsQGGR.Replica.PositiveGluing.Controls

namespace SixBirdsQGGR.Replica.PositiveGluing.Controls
open scoped BigOperators

def parallel : CutGraph.Graph (Unit ⊕ (Empty ⊕ Unit)) (Fin 2) where
  source := fun _ => Sum.inl ()
  target := fun _ => Sum.inr (Sum.inr ())

theorem parallel_edges_retained (u v : ℝ) :
    table parallel ![u,v] (fun _ => false) (fun _ => true)=u*v := by
  simp [table,weight,parallel,spins,edge,Fin.prod_univ_two]

theorem loop_weight {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (v : E→V) (w : E→ℝ) (s : V→Bool) : weight (⟨v,v⟩ : CutGraph.Graph V E) w s=1 := by
  simp [weight,edge]

def ghost : CutGraph.Graph (Empty ⊕ (Unit ⊕ Empty)) (Fin 0) :=
  ⟨fun z => Fin.elim0 z,fun z => Fin.elim0 z⟩

theorem repeated_assignments_retained :
    table ghost (fun z => Fin.elim0 z) (fun z => nomatch z) (fun z => nomatch z)=2 := by
  rw [table,sum_unit_spins]
  norm_num [weight]
end SixBirdsQGGR.Replica.PositiveGluing.Controls
