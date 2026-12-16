import SixBirdsQGGR.Process.InstrumentTreeLaws

/-! Attach a report-history-dependent experiment to every leaf. The public and
hidden concatenation maps are actual equivalences, so no histories disappear
when the composed tree is compiled. All branches remain unnormalized. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.InstrumentTrees
open FinalOperations

def graft : (T : Protocol) → (Leaves T → Protocol) → Protocol
  | .stop, U => U ()
  | .step I next, U => .step I (fun o => graft (next o) (fun l => U ⟨o,l⟩))

def graftLeaf : (T : Protocol) → (U : Leaves T → Protocol) →
    (l : Leaves T) → Leaves (U l) → Leaves (graft T U)
  | .stop, _, _, m => m
  | .step _ next, U, ⟨o,l⟩, m => ⟨o,graftLeaf (next o) (fun k => U ⟨o,k⟩) l m⟩

def splitLeaf : (T : Protocol) → (U : Leaves T → Protocol) →
    Leaves (graft T U) → (l : Leaves T) × Leaves (U l)
  | .stop, _, m => ⟨(),m⟩
  | .step _ next, U, ⟨o,k⟩ =>
      let p := splitLeaf (next o) (fun l => U ⟨o,l⟩) k
      ⟨⟨o,p.1⟩,p.2⟩

theorem split_graft_leaf (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) : splitLeaf T U (graftLeaf T U l m) = ⟨l,m⟩ := by
  induction T with
  | stop => cases l; rfl
  | step I next ih =>
    rcases l with ⟨o,l⟩
    simp only [graftLeaf,splitLeaf]
    rw [ih o (fun a => U ⟨o,a⟩) l m]

theorem graft_split_leaf (T : Protocol) (U : Leaves T → Protocol)
    (k : Leaves (graft T U)) :
    graftLeaf T U (splitLeaf T U k).1 (splitLeaf T U k).2 = k := by
  induction T with
  | stop => rfl
  | step I next ih =>
    rcases k with ⟨o,k⟩
    simp only [splitLeaf,graftLeaf,ih]

def graftLeavesEquiv (T : Protocol) (U : Leaves T → Protocol) :
    ((l : Leaves T) × Leaves (U l)) ≃ Leaves (graft T U) where
  toFun p := graftLeaf T U p.1 p.2
  invFun := splitLeaf T U
  left_inv p := split_graft_leaf T U p.1 p.2
  right_inv := graft_split_leaf T U

def graftHiddenEquiv : (T : Protocol) → (U : Leaves T → Protocol) →
    (l : Leaves T) → (m : Leaves (U l)) →
    (Hidden T l × Hidden (U l) m) ≃ Hidden (graft T U) (graftLeaf T U l m)
  | .stop, _, (), _ =>
    { toFun := fun p => p.2
      invFun := fun h => ((),h)
      left_inv := by rintro ⟨⟨⟩,h⟩; rfl
      right_inv := fun _ => rfl }
  | .step I next, U, ⟨o,l⟩, m =>
    (Equiv.prodAssoc (Fin I.noise) (Hidden (next o) l) (Hidden (U ⟨o,l⟩) m)).trans
      (Equiv.prodCongr (Equiv.refl (Fin I.noise))
        (graftHiddenEquiv (next o) (fun k => U ⟨o,k⟩) l m))

theorem graft_operator (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) (h : Hidden T l) (k : Hidden (U l) m) :
    operator (graft T U) (graftLeaf T U l m) (graftHiddenEquiv T U l m (h,k)) =
      operator (U l) m k * operator T l h := by
  induction T with
  | stop => cases l; cases h; simp [graft,graftLeaf,graftHiddenEquiv,operator]
  | step I next ih =>
    rcases l with ⟨o,l⟩
    rcases h with ⟨r,h⟩
    change operator (graft (next o) (fun a => U ⟨o,a⟩))
      (graftLeaf (next o) (fun a => U ⟨o,a⟩) l m)
      (graftHiddenEquiv (next o) (fun a => U ⟨o,a⟩) l m (h,k)) * I.operator o r = _
    rw [ih]
    simp only [operator,Matrix.mul_assoc]

theorem kraus_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (K : β → CMatrix Final Final) (X : CMatrix Final Final) :
    krausMap (fun a => K (e a)) X = krausMap K X :=
  e.sum_comp (fun a => K a * X * (K a).conjTranspose)

theorem kraus_comp {α β : Type*} [Fintype α] [Fintype β]
    (K : α → CMatrix Final Final) (L : β → CMatrix Final Final)
    (X : CMatrix Final Final) :
    krausMap (fun p : α × β => L p.2 * K p.1) X = krausMap L (krausMap K X) := by
  simp only [krausMap,Fintype.sum_prod_type,Matrix.conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

theorem apply_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (K : β → CMatrix Final Final) (W : CMatrix Wire Wire) :
    FinalOperations.apply (fun a => K (e a)) W = FinalOperations.apply K W := by
  ext i j
  exact congrArg (fun X : CMatrix Final Final => X (finalIndex i) (finalIndex j))
    (kraus_reindex e K (FinalOperations.block W (labIndex i) (labIndex j)))

theorem branch_graft (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) (W : CMatrix Wire Wire) :
    branch (graft T U) (graftLeaf T U l m) W = branch (U l) m (branch T l W) := by
  change FinalOperations.apply (operator (graft T U) (graftLeaf T U l m)) W = _
  rw [← apply_reindex (graftHiddenEquiv T U l m)]
  have he : (fun p : Hidden T l × Hidden (U l) m =>
      operator (graft T U) (graftLeaf T U l m) (graftHiddenEquiv T U l m p)) =
      (fun p => operator (U l) m p.2 * operator T l p.1) := by
    funext p
    exact graft_operator T U l m p.1 p.2
  rw [he]
  exact apply_comp _ _ W

theorem total_graft (T : Protocol) (U : Leaves T → Protocol) (W : CMatrix Wire Wire) :
    total (graft T U) W = ∑ l, total (U l) (branch T l W) := by
  rw [← forget,← (graftLeavesEquiv T U).sum_comp]
  simp only [Fintype.sum_sigma,graftLeavesEquiv,Equiv.coe_fn_mk,branch_graft,forget]

def publicPrefix (T : Protocol) (U : Leaves T → Protocol) (k : Leaves (graft T U)) : Leaves T :=
  (splitLeaf T U k).1

theorem prefix_graft (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (m : Leaves (U l)) : publicPrefix T U (graftLeaf T U l m) = l := by
  simp only [publicPrefix,split_graft_leaf]

theorem group_prefix (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (W : CMatrix Wire Wire) :
    group (graft T U) (publicPrefix T U) l W = total (U l) (branch T l W) := by
  unfold group
  rw [← (graftLeavesEquiv T U).sum_comp]
  simp only [Fintype.sum_sigma,graftLeavesEquiv,Equiv.coe_fn_mk,prefix_graft,branch_graft]
  have hs (a : Leaves T) :
      (∑ m : Leaves (U a), if a=l then branch (U a) m (branch T a W) else 0) =
        if a=l then total (U a) (branch T a W) else 0 := by
    by_cases h : a=l <;> simp [h,forget]
  simp only [hs]
  simp

theorem prefix_trace (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (W : CMatrix Wire Wire) :
    Matrix.trace (group (graft T U) (publicPrefix T U) l W) = Matrix.trace (branch T l W) := by
  rw [group_prefix,total_trace]

theorem prefix_discard (T : Protocol) (U : Leaves T → Protocol)
    (l : Leaves T) (W : CMatrix Wire Wire) :
    discardFinal (group (graft T U) (publicPrefix T U) l W) = discardFinal (branch T l W) := by
  rw [group_prefix,total_discard]

theorem apply_sum {α β : Type*} [Fintype α] [Fintype β]
    (K : α → CMatrix Final Final) (W : β → CMatrix Wire Wire) :
    FinalOperations.apply K (∑ b, W b) = ∑ b, FinalOperations.apply K (W b) := by
  simp only [apply_lift,krausMap,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_comm

theorem total_common_suffix (T V : Protocol) (W : CMatrix Wire Wire) :
    total (graft T (fun _ => V)) W = total V (total T W) := by
  rw [total_graft,← forget T W]
  exact (apply_sum (family V) (fun l => branch T l W)).symm

end SixBirdsQGGR.Process.InstrumentTrees
