import SixBirdsQGGR.Process.CombAbstractRealization
import SixBirdsQGGR.Process.FinalReduction

/-! Derive the recursive deterministic-comb prefixes from the existing actual
Araújo order equations. Positivity and trace-one source normalization are
derived from the process, not additional realization premises. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Process.Comb.Abstract

def lab (z : Prefix) (y : Qubit) : Lab := (z.1,z.2.1,z.2.2,y)
def prefixSlice (M : CMatrix Lab Lab) : CMatrix Prefix Prefix :=
  M.submatrix (fun z => lab z 0) (fun z => lab z 0)

def sourceSlice (M : CMatrix Lab Lab) : CMatrix Qubit Qubit :=
  fun a b => ∑ q, prefixSlice M (a,0,q) (b,0,q)

theorem bo_slice (M : CMatrix Lab Lab) (h : replaceBO M=M) (z w : Prefix) (y v : Qubit) :
    M (lab z y) (lab w v)=if y=v then prefixSlice M z w else 0 := by
  have he := congrArg (fun X : CMatrix Lab Lab => X (lab z y) (lab w v)) h
  have hz := congrArg (fun X : CMatrix Lab Lab => X (lab z 0) (lab w 0)) h
  dsimp only [replaceBO,lab] at he hz
  simp only [ite_true] at hz
  by_cases hv : y=v
  · rw [if_pos hv] at he ⊢
    exact he.symm.trans hz
  · rw [if_neg hv] at he ⊢
    exact he.symm

theorem replaceB_slice (M : CMatrix Lab Lab) (h : replaceBO M=M) (i j : Lab) :
    replaceB M i j=if i.2.2=j.2.2 then
      (∑ q, prefixSlice M (i.1,i.2.1,q) (j.1,j.2.1,q))/2 else 0 := by
  have hd (a b x y q v : Qubit) : M (a,x,q,v) (b,y,q,v)=prefixSlice M (a,x,q) (b,y,q) :=
    by simpa only [if_pos rfl] using bo_slice M h (a,x,q) (b,y,q) v v
  simp only [replaceB,hd,Fin.sum_univ_two]
  split_ifs <;> ring

theorem prefix_slice_marginal (M : CMatrix Lab Lab) (hBO : replaceBO M=M)
    (hA : replaceAO (replaceB M)=replaceB M) (a b x y : Qubit) :
    (∑ q, prefixSlice M (a,x,q) (b,y,q))=if x=y then sourceSlice M a b else 0 := by
  have he := congrArg (fun X : CMatrix Lab Lab => X (a,x,0,0) (b,y,0,0)) hA
  have hz := congrArg (fun X : CMatrix Lab Lab => X (a,0,0,0) (b,0,0,0)) hA
  simp only [replaceAO,replaceB_slice M hBO,ite_true,Fin.sum_univ_two] at he hz
  by_cases hv : x=y
  · rw [if_pos hv] at he ⊢
    simp only [sourceSlice,Fin.sum_univ_two]
    linear_combination -2 * he + 2 * hz
  · rw [if_neg hv] at he ⊢
    simp only [Fin.sum_univ_two]
    linear_combination -2 * he

theorem prefix_slice_positive (M : CMatrix Lab Lab) (hp : M.PosSemidef) :
    (prefixSlice M).PosSemidef := hp.submatrix (fun z => lab z 0)

theorem source_slice_positive (M : CMatrix Lab Lab) (hp : M.PosSemidef) :
    (sourceSlice M).PosSemidef := by
  have h := Matrix.posSemidef_sum Finset.univ (fun q _ =>
    hp.submatrix (fun a => lab (a,0,q) 0))
  convert h using 1

theorem source_slice_trace (M : CMatrix Lab Lab) (hBO : replaceBO M=M)
    (hA : replaceAO (replaceB M)=replaceB M) :
    Matrix.trace M=4*Matrix.trace (sourceSlice M) := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type]
  change (∑ a, ∑ x, ∑ b, ∑ y, M (lab (a,x,b) y) (lab (a,x,b) y))=_
  simp_rw [show ∀ z y, M (lab z y) (lab z y)=prefixSlice M z z from
    fun z y => by simpa only [if_pos rfl] using bo_slice M hBO z z y y]
  have hs (a x : Qubit) :
      (∑ b, ∑ _y : Qubit, prefixSlice M (a,x,b) (a,x,b))=2*sourceSlice M a a := by
    have h := prefix_slice_marginal M hBO hA a a x x
    simp only [ite_true,Fin.sum_univ_two] at h ⊢
    linear_combination 2 * h
  simp_rw [hs]
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
  ring

def fromOrdered (W : CMatrix Wire Wire) (hp : W.PosSemidef) (ho : OrderedAB W)
    (ht : Matrix.trace W=4) : Data where
  matrix := W
  positive := hp
  prefixMatrix := prefixSlice (discardFinal W)
  prefix_positive := prefix_slice_positive _ (discardFinal_positive W hp)
  source := {
    matrix := sourceSlice (discardFinal W)
    positive := source_slice_positive _ (discardFinal_positive W hp)
    trace_one := by
      obtain ⟨hBO,hA⟩ := (orderedAB_iff W).mp ho
      have hs := source_slice_trace (discardFinal W) hBO hA
      have htr : Matrix.trace (discardFinal W)=4 := (discardFinal_trace W).trans ht
      linear_combination (1/4:ℂ)*htr-(1/4:ℂ)*hs }
  final_marginal := by
    intro z w y v
    have he := bo_slice (discardFinal W) ((orderedAB_iff W).mp ho).1 z w y v
    simpa only [discardFinal,lab,attach,Fintype.sum_prod_type] using he
  prefix_marginal := prefix_slice_marginal _ ((orderedAB_iff W).mp ho).1 ((orderedAB_iff W).mp ho).2

end SixBirdsQGGR.Process.Comb.Abstract
