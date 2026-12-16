import SixBirdsQGGR.Verdict.Positive.Circuit

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open ProcessEmbedding

/-- Population and matter readout of an arbitrary joint matrix, with
no positivity or normalization requirement on a difference of inputs. -/
def popAll (M : Mat Full) (k : Addr) := ∑ a : Pair, M (a,k) (a,k)

theorem popAll_idx (M : Mat Full) (s : Slot) (k : Pair) :
    popAll M (idx s k) = pop (part M s s) k := rfl

theorem read_all (M : Mat Full) :
    partialTraceRight M = ∑ s, project true (part M s s) := by
  ext i j
  change (∑ k : Addr, M (i,k) (j,k)) = _
  rw [sum_addr, Matrix.sum_apply]
  rfl

theorem transported_hidden {U : Mat Full} (h : Transports U)
    (X : Mat Addr) (hd : ∀ i, X i i = 0) :
    partialTraceRight (act U (mix ⊗ₖ X)) = 0 ∧
    ∀ k, popAll (act U (mix ⊗ₖ X)) k = 0 := by
  obtain ⟨σ,V,rfl,hv⟩ := h
  have hh (t : Slot) : Blind (part (act (blockOp σ V) (mix ⊗ₖ X)) t t) := by
    obtain ⟨s,rfl⟩ := σ.surjective t
    rw [part_act,part_tensor]
    exact motion_hidden (hv s) (sub X s s) (fun i => hd (idx s i))
  constructor
  · rw [read_all]
    apply Finset.sum_eq_zero
    intro t _
    ext i j
    exact (hh t).1 i j
  · intro k
    obtain ⟨t,i,rfl⟩ := idx_ex k
    rw [popAll_idx]
    exact (hh t).2 i

theorem recovers_move (s : Slot) : Recovers (edgeTransport s (exchange s)) := by
  by_cases h : s = firstSlot
  · subst s; rw [exchange,Equiv.swap_apply_left]
    intro X hx
    simp only [edge_act] at hx
    exact recovers_cross false X hx
  by_cases h' : s = lastSlot
  · subst s; rw [exchange,Equiv.swap_apply_right]
    intro X hx
    simp only [edge_act] at hx
    exact recovers_cross true X hx
  rw [exchange,Equiv.swap_apply_of_ne_of_ne h h',edge_id]
  exact recovers_id

def output (X : Mat Addr) := act (circuit alpha native) (mix ⊗ₖ X)

theorem output_diag (X : Mat Addr) (s : Slot) :
    part (output X) (exchange s) (exchange s) =
      act (edgeTransport s (exchange s)) (mix ⊗ₖ sub X s s) := by
  rw [output,native_word,slide,part_act,part_tensor]; rfl

theorem recovers (X : Mat Addr) (h : ∀ k, popAll (output X) k = 0) : ∀ k, X k k = 0 := by
  intro k
  obtain ⟨s,i,rfl⟩ := idx_ex k
  change sub X s s i i = 0
  apply recovers_move s _ _ i
  intro j
  specialize h (idx (exchange s) j)
  rw [popAll_idx,output_diag] at h
  exact h

theorem popAll_sub (M N : Mat Full) (k : Addr) :
    popAll (M-N) k = popAll M k - popAll N k := by
  simp only [popAll, Matrix.sub_apply, Finset.sum_sub_distrib]

theorem output_sub (X Y : Mat Addr) : output (X-Y) = output X - output Y := by
  rw [output,kron_sub,act_sub]; rfl

theorem input_population (X Y : Mat Addr) (hx : (output X).IsHermitian)
    (hy : (output Y).IsHermitian) (h : ∀ k, (popAll (output X) k).re = (popAll (output Y) k).re) :
    ∀ k, X k k = Y k k := by
  have real (M : Mat Full) (hm : M.IsHermitian) (k : Addr) : (popAll M k).im = 0 := by
    rw [popAll,Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hh := congrArg Complex.im (congrFun (congrFun hm.eq (i,k)) (i,k))
    rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_im] at hh
    linarith
  have hh (k : Addr) : popAll (output (X-Y)) k = 0 := by
    rw [output_sub,popAll_sub]
    exact sub_eq_zero.mpr (Complex.ext (h k) ((real _ hx k).trans (real _ hy k).symm))
  exact fun k => sub_eq_zero.mp (recovers _ hh k)

theorem future_eq (X Y : Mat Addr) (h : ∀ k, X k k = Y k k) (w : List Code) :
    partialTraceRight (act (circuit alpha w) (output X)) =
      partialTraceRight (act (circuit alpha w) (output Y)) ∧
    ∀ k, popAll (act (circuit alpha w) (output X)) k = popAll (act (circuit alpha w) (output Y)) k := by
  obtain ⟨hl,hr⟩ := transported_hidden (transports_mul (all_words w) (all_words native))
    (X - Y) (fun k => sub_eq_zero.mpr (h k))
  rw [act_mul,← output,output_sub,act_sub] at hl hr
  constructor
  · ext a b
    have hh := congrFun (congrFun hl a) b
    change (∑ k : Addr, (_ - _ : Mat Full) (a,k) (b,k)) = (0 : ℂ) at hh
    simp only [Matrix.sub_apply,Finset.sum_sub_distrib,sub_eq_zero] at hh
    exact hh
  · intro k
    exact sub_eq_zero.mp ((popAll_sub _ _ k).symm.trans (hr k))


def label (k : Addr) := (layout k).1

theorem order_idx (s : Slot) (i : Pair) : label (idx s i) = s.1 := by
  rw [label,layout_idx]

theorem sub_pinch (X : Mat Addr) (s t : Slot) :
    sub (pinching label X) s t = if s.1 = t.1 then sub X s t else 0 := by
  ext i j
  change (if label (idx s i) = label (idx t j) then X (idx s i) (idx t j) else 0) = _
  rw [order_idx,order_idx]; split <;> rfl

theorem part_pinch (X : Mat Full) (s t : Slot) :
    part (pinching (fun k : Full => label k.2) X) s t = if s.1 = t.1 then part X s t else 0 := by
  ext i j
  change (if label (idx s i.2) = label (idx t j.2) then X (joinIdx s i) (joinIdx t j) else 0) = _
  rw [order_idx,order_idx]; split <;> rfl

/-- Dephasing the input order realizes the exact comparison matrix,
including all coherences between different stages within an order. -/
theorem pinch_return (X : Mat Addr) :
    output (pinching label X) = pinching (fun k : Full => label k.2) (output X) := by
  obtain ⟨σ,U,hu,h⟩ := all_words native
  apply part_ext; intro s t
  obtain ⟨a,rfl⟩ := σ.surjective s
  obtain ⟨b,rfl⟩ := σ.surjective t
  rw [part_pinch,← (h a).1,← (h b).1,output,output,hu,part_act,part_act,part_tensor,part_tensor,
    sub_pinch]
  split <;> simp

