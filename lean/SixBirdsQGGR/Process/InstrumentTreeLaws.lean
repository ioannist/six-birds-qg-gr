import SixBirdsQGGR.Process.InstrumentTrees
import SixBirdsQGGR.Process.Continuation

/-! Chronological tree semantics, report coarsening and total-process returns.
No selected leaf is asserted to be a normalized process. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.InstrumentTrees
open FinalOperations

theorem apply_identity (W : CMatrix Wire Wire) :
    FinalOperations.apply (fun _ : Unit => (1 : CMatrix Final Final)) W = W := by
  ext i j
  simp [FinalOperations.apply,krausMap,FinalOperations.block]

theorem apply_comp {α β : Type*} [Fintype α] [Fintype β]
    (K : α → CMatrix Final Final) (L : β → CMatrix Final Final)
    (W : CMatrix Wire Wire) :
    FinalOperations.apply (fun p : α × β => L p.2 * K p.1) W =
      FinalOperations.apply L (FinalOperations.apply K W) := by
  have hc (X : CMatrix Final Final) :
      krausMap (fun p : α × β => L p.2 * K p.1) X = krausMap L (krausMap K X) := by
    simp only [krausMap,Fintype.sum_prod_type,Matrix.conjTranspose_mul,
      Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    exact Finset.sum_comm
  have hb (i j : Lab) : FinalOperations.block (FinalOperations.apply K W) i j =
      krausMap K (FinalOperations.block W i j) := by ext f g; rfl
  ext i j
  change krausMap _ _ _ _ = krausMap L _ _ _
  rw [hb,hc]

theorem branch_stop (W : CMatrix Wire Wire) (l : Leaves .stop) :
    branch .stop l W = W := apply_identity W

theorem total_stop (W : CMatrix Wire Wire) : total .stop W = W := by
  rw [← forget]
  simp only [Leaves,Fintype.sum_unique,branch_stop]

theorem branch_step (I : Instrument) (next : Fin I.reports → Protocol)
    (o : Fin I.reports) (l : Leaves (next o)) (W : CMatrix Wire Wire) :
    branch (.step I next) ⟨o,l⟩ W = branch (next o) l (I.branch o W) :=
  apply_comp (I.operator o) (operator (next o) l) W

theorem total_step (I : Instrument) (next : Fin I.reports → Protocol)
    (W : CMatrix Wire Wire) :
    total (.step I next) W = ∑ o, total (next o) (I.branch o W) := by
  rw [← forget]
  change (∑ l : (o : Fin I.reports) × Leaves (next o), branch (.step I next) l W) = _
  rw [Fintype.sum_sigma]
  simp_rw [branch_step,forget]

def group {α : Type*} [Fintype α] [DecidableEq α] (T : Protocol)
    (f : Leaves T → α) (a : α) (W : CMatrix Wire Wire) : CMatrix Wire Wire :=
  ∑ l, if f l = a then branch T l W else 0

theorem group_positive {α : Type*} [Fintype α] [DecidableEq α] (T : Protocol)
    (f : Leaves T → α) (a : α) (W : CMatrix Wire Wire) (hW : W.PosSemidef) :
    (group T f a W).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro l _
  split_ifs
  · exact branch_positive T l W hW
  · exact Matrix.PosSemidef.zero

theorem group_forget {α : Type*} [Fintype α] [DecidableEq α] (T : Protocol)
    (f : Leaves T → α) (W : CMatrix Wire Wire) :
    (∑ a, group T f a W) = total T W := by
  unfold group
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact forget T W

theorem group_refine {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (T : Protocol) (f : Leaves T → α)
    (g : α → β) (b : β) (W : CMatrix Wire Wire) :
    (∑ a, if g a = b then group T f a W else 0) = group T (g ∘ f) b W := by
  classical
  unfold group
  have hs (a : α) :
      (if g a = b then ∑ l, if f l = a then branch T l W else 0 else 0) =
        ∑ l, if f l = a then (if g a = b then branch T l W else 0) else 0 := by
    by_cases h : g a = b <;> simp [h]
  simp only [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Function.comp_def]
  simp

theorem group_root (I : Instrument) (next : Fin I.reports → Protocol)
    (o : Fin I.reports) (W : CMatrix Wire Wire) :
    group (.step I next) (fun l => l.1) o W = total (next o) (I.branch o W) := by
  unfold group
  change (∑ l : (o : Fin I.reports) × Leaves (next o),
    if l.1 = o then branch (.step I next) l W else 0) = _
  rw [Fintype.sum_sigma]
  have hs (a : Fin I.reports) :
      (∑ l : Leaves (next a), if a = o then branch (.step I next) ⟨a,l⟩ W else 0) =
        if a = o then ∑ l : Leaves (next a), branch (.step I next) ⟨a,l⟩ W else 0 := by
    by_cases h : a = o <;> simp [h]
  simp only [hs]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,ite_true]
  simp_rw [branch_step]
  exact forget _ _

theorem total_reachable (T : Protocol) (W : CMatrix Wire Wire)
    (hW : Continuation.Reachable W) : Continuation.Reachable (total T W) := by
  have h := Continuation.reachable_word W hW [channel T]
  simpa only [Continuation.run,total_channel] using h

end SixBirdsQGGR.Process.InstrumentTrees
