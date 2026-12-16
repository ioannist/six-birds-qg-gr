import SixBirdsQGGR.Process.CombExchange
import SixBirdsQGGR.Process.MeasurementReturn

/-! Setting-independent finite mixtures of actual sequential circuits.
Memory dimensions may differ for every branch. Finite selector support is
explicit; general barycenters and their operational return are not asserted. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.Comb

theorem discard_add (W X : CMatrix Wire Wire) :
    discardFinal (W+X) = discardFinal W+discardFinal X := by
  ext i j
  simp [discardFinal,Finset.sum_add_distrib]

theorem orderedAB_add (W X : CMatrix Wire Wire) (hW : OrderedAB W) (hX : OrderedAB X) :
    OrderedAB (W+X) := by
  obtain ⟨h1,h2⟩ := (orderedAB_iff W).mp hW
  obtain ⟨h3,h4⟩ := (orderedAB_iff X).mp hX
  apply (orderedAB_iff _).mpr
  have ha (M N : CMatrix Lab Lab) : replaceAO (M+N) = replaceAO M+replaceAO N := by
    simpa using replaceAO_linear 1 1 M N
  have hb (M N : CMatrix Lab Lab) : replaceBO (M+N) = replaceBO M+replaceBO N := by
    simpa using replaceBO_linear 1 1 M N
  have hc (M N : CMatrix Lab Lab) : replaceB (M+N) = replaceB M+replaceB N := by
    simpa using replaceB_linear 1 1 M N
  simp only [ReducedOrderedAB,discard_add,ha,hb,hc,h1,h2,h3,h4,and_self]

theorem ordered_zero : OrderedAB 0 ∧ OrderedBA 0 := by
  constructor
  · apply (orderedAB_iff _).mpr
    constructor <;> ext i j <;> simp [discardFinal,replaceBO,replaceAO,replaceB]
  · apply (orderedBA_iff _).mpr
    constructor <;> ext i j <;> simp [discardFinal,replaceBO,replaceAO,replaceA]

theorem orderedBA_add (W X : CMatrix Wire Wire) (hW : OrderedBA W) (hX : OrderedBA X) :
    OrderedBA (W+X) := by
  obtain ⟨h1,h2⟩ := (orderedBA_iff W).mp hW
  obtain ⟨h3,h4⟩ := (orderedBA_iff X).mp hX
  apply (orderedBA_iff _).mpr
  have ha (M N : CMatrix Lab Lab) : replaceAO (M+N) = replaceAO M+replaceAO N := by
    simpa using replaceAO_linear 1 1 M N
  have hb (M N : CMatrix Lab Lab) : replaceBO (M+N) = replaceBO M+replaceBO N := by
    simpa using replaceBO_linear 1 1 M N
  have hc (M N : CMatrix Lab Lab) : replaceA (M+N) = replaceA M+replaceA N := by
    simpa using replaceA_linear 1 1 M N
  simp only [ReducedOrderedBA,discard_add,ha,hb,hc,h1,h2,h3,h4,and_self]

theorem orderedAB_sum {I : Type*} (s : Finset I) (W : I → CMatrix Wire Wire)
    (h : ∀ i ∈ s, OrderedAB (W i)) : OrderedAB (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordered_zero.1
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact orderedAB_add _ _ (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem orderedBA_sum {I : Type*} (s : Finset I) (W : I → CMatrix Wire Wire)
    (h : ∀ i ∈ s, OrderedBA (W i)) : OrderedBA (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ordered_zero.2
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact orderedBA_add _ _ (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Explicit finite-dimensional circuits; each branch owns its own memory
and Kraus dimensions. The order constructor is syntax, not an order proof. -/
inductive Branch where
  | ab (r e d u v : ℕ) (c : Circuit (Fin r) (Fin e) (Fin d) (Fin u) (Fin v))
  | ba (r e d u v : ℕ) (c : Circuit (Fin r) (Fin e) (Fin d) (Fin u) (Fin v))

def Branch.matrix : Branch → CMatrix Wire Wire
  | .ab _ _ _ _ _ c => process c
  | .ba _ _ _ _ _ c => processBA c
def Branch.left : Branch → CMatrix Wire Wire
  | .ab _ _ _ _ _ c => process c
  | .ba _ _ _ _ _ _ => 0
def Branch.right : Branch → CMatrix Wire Wire
  | .ab _ _ _ _ _ _ => 0
  | .ba _ _ _ _ _ c => processBA c

theorem branch_split (b : Branch) : b.matrix = b.left+b.right := by
  cases b <;> simp [Branch.matrix,Branch.left,Branch.right]
theorem branch_positive (b : Branch) : b.matrix.PosSemidef := by
  cases b with
  | ab _ _ _ _ _ c => exact process_positive c
  | ba _ _ _ _ _ c => exact processBA_positive c
theorem branch_parts (b : Branch) :
    b.left.PosSemidef ∧ OrderedAB b.left ∧ b.right.PosSemidef ∧ OrderedBA b.right := by
  cases b with
  | ab _ _ _ _ _ c => exact ⟨process_positive c,process_ordered c,
      Matrix.PosSemidef.zero,ordered_zero.2⟩
  | ba _ _ _ _ _ c => exact ⟨Matrix.PosSemidef.zero,ordered_zero.1,
      processBA_positive c,processBA_ordered c⟩
theorem branch_trace (b : Branch) : Matrix.trace b.matrix = 4 := by
  cases b with
  | ab _ _ _ _ _ c => exact process_trace c
  | ba _ _ _ _ _ c => exact processBA_trace c

variable {I : Type*} [Fintype I]

def mixture (p : I → ℝ) (b : I → Branch) : CMatrix Wire Wire :=
  ∑ i, (p i : ℂ) • (b i).matrix

/-- Every finite classical mixture of the constructed circuit matrices is
in the full tripartite final-party causal cone, without trace assumptions. -/
theorem mixture_cone (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (b : I → Branch) :
    CausalCone (mixture p b) := by
  refine ⟨∑ i, (p i : ℂ) • (b i).left,∑ i, (p i : ℂ) • (b i).right,?_,?_,?_,?_,?_⟩
  · exact Matrix.posSemidef_sum _ (fun i _ => (branch_parts (b i)).1.smul
      (by exact_mod_cast hp i))
  · exact orderedAB_sum _ _ (fun i _ => orderedAB_smul _ _ (branch_parts (b i)).2.1)
  · exact Matrix.posSemidef_sum _ (fun i _ => (branch_parts (b i)).2.2.1.smul
      (by exact_mod_cast hp i))
  · exact orderedBA_sum _ _ (fun i _ => orderedBA_smul _ _ (branch_parts (b i)).2.2.2)
  · simp only [mixture,branch_split,smul_add,Finset.sum_add_distrib]

theorem mixture_trace (p : I → ℝ) (hs : ∑ i, p i = 1) (b : I → Branch) :
    Matrix.trace (mixture p b) = 4 := by
  simp only [mixture,Matrix.trace_sum,Matrix.trace_smul,branch_trace,smul_eq_mul,← Finset.sum_mul]
  have h : (∑ i, (p i : ℂ)) = 1 := by exact_mod_cast hs
  rw [h,one_mul]

theorem mixture_measured_bound (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (b : I → Branch) :
    0 ≤ MeasurementReturn.measured WitnessModel.witness (mixture p b) :=
  MeasurementReturn.measured_cone_bound _ (mixture_cone p hp b)

theorem mixture_not_coherent (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (b : I → Branch) :
    mixture p b ≠ WitnessModel.coherent := by
  intro h
  have hb := mixture_measured_bound p hp b
  rw [h,MeasurementReturn.measured_coherent] at hb
  have hr := (Complex.nonneg_iff.mp hb).1
  norm_num [Complex.div_re] at hr

end SixBirdsQGGR.Process.Comb
