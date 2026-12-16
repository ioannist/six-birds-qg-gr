import SixBirdsQGGR.Operational.L0.FutureProtocols

/-! Independently declared finite scalar path-kernel apparatus grammar. A
letter contains raw coefficients and scalar conservation, with no geometry
state space, PSD effect availability or representation-return field. Matrix
instruments are compiled only after the native tree/action definitions. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.DeclaredFinal
open Process

structure Letter where
  reports : ℕ
  noise : ℕ
  coefficient : Fin reports → Fin noise → Final → Final → ℂ
  conservative : ∀ i j : Final,
    (∑ o,∑ h,∑ f : Final,star (coefficient o h f i)*coefficient o h f j) = if i=j then 1 else 0

inductive Tree where
  | stop
  | step (letter : Letter) (next : Fin letter.reports → Tree)

def Leaves : Tree → Type
  | .stop => Unit
  | .step L next => (o : Fin L.reports) × Leaves (next o)

instance leavesFintype (T : Tree) : Fintype (Leaves T) := by
  induction T with
  | stop => exact inferInstanceAs (Fintype Unit)
  | step L next ih => letI (o : Fin L.reports) := ih o;exact inferInstanceAs (Fintype ((o : Fin L.reports) × Leaves (next o)))

def Hidden : (T : Tree) → Leaves T → Type
  | .stop,_ => Unit
  | .step L next,⟨o,n⟩ => Fin L.noise × Hidden (next o) n

instance hiddenFintype (T : Tree) (n : Leaves T) : Fintype (Hidden T n) := by
  induction T with
  | stop => exact inferInstanceAs (Fintype Unit)
  | step L next ih =>
    rcases n with ⟨o,n⟩
    letI := ih o n
    exact inferInstanceAs (Fintype (Fin L.noise × Hidden (next o) n))

/-- Native chronological scalar convolution, retaining public and hidden labels. -/
def kernel : (T : Tree) → (n : Leaves T) → Hidden T n → Final → Final → ℂ
  | .stop,_,_,i,j => if i=j then 1 else 0
  | .step L next,⟨o,n⟩,(h,k),i,j => ∑ f : Final,kernel (next o) n k i f * L.coefficient o h f j

def action {D : Type*} (T : Tree) (n : Leaves T)
    (X : (D × Final) → (D × Final) → ℂ) : (D × Final) → (D × Final) → ℂ :=
  fun p q => ∑ h : Hidden T n,∑ f : Final,∑ g : Final,
    kernel T n h p.2 f * X (p.1,f) (q.1,g) * star (kernel T n h q.2 g)

def total {D : Type*} (T : Tree) (X : (D × Final) → (D × Final) → ℂ) := ∑ n : Leaves T,action T n X

def compileLetter (L : Letter) : FinalOperations.Instrument where
  reports := L.reports
  noise := L.noise
  operator := L.coefficient
  complete := by
    ext i j
    simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using L.conservative i j

def compile : Tree → InstrumentTrees.Protocol
  | .stop => .stop
  | .step L next => .step (compileLetter L) (fun o => compile (next o))

def leafEquiv : (T : Tree) → Leaves T ≃ InstrumentTrees.Leaves (compile T)
  | .stop => Equiv.refl Unit
  | .step L next => Equiv.sigmaCongrRight (fun o => leafEquiv (next o))

def hiddenEquiv : (T : Tree) → (n : Leaves T) → Hidden T n ≃ InstrumentTrees.Hidden (compile T) (leafEquiv T n)
  | .stop,_ => Equiv.refl Unit
  | .step L next,⟨o,n⟩ => Equiv.prodCongr (Equiv.refl (Fin L.noise)) (hiddenEquiv (next o) n)

theorem compiled_kernel (T : Tree) (n : Leaves T) (h : Hidden T n) (i j : Final) :
    InstrumentTrees.operator (compile T) (leafEquiv T n) (hiddenEquiv T n h) i j = kernel T n h i j := by
  induction T generalizing i j with
  | stop => rfl
  | step L next ih =>
    rcases n with ⟨o,n⟩
    rcases h with ⟨h,k⟩
    change (∑ f : Final,InstrumentTrees.operator (compile (next o)) (leafEquiv (next o) n)
      (hiddenEquiv (next o) n k) i f * L.coefficient o h f j) = _
    simp only [kernel]
    apply Finset.sum_congr rfl
    intro f _
    rw [ih]

theorem native_leaf_return {D : Type*} [Fintype D] (T : Tree) (n : Leaves T)
    (X : CMatrix (D × Final) (D × Final)) :
    action T n X = ExportedFuture.treeLeaf (compile T) (leafEquiv T n) X := by
  ext p q
  simp only [action,ExportedFuture.treeLeaf,ExportedFuture.rightAction]
  rw [← (hiddenEquiv T n).sum_comp]
  simp_rw [compiled_kernel]

theorem native_total_return {D : Type*} [Fintype D] (T : Tree)
    (X : CMatrix (D × Final) (D × Final)) :
    total T X = ExportedFuture.treeTotal (compile T) X := by
  ext p q
  simp only [total,Finset.sum_apply]
  simp_rw [native_leaf_return]
  have h := congrArg (fun Y : CMatrix (D × Final) (D × Final) => Y p q)
    (ExportedFuture.tree_forget (compile T) X)
  simp only [Matrix.sum_apply] at h
  rw [← (leafEquiv T).sum_comp] at h
  exact h

theorem native_total_trace {D : Type*} [Fintype D] (T : Tree)
    (X : CMatrix (D × Final) (D × Final)) : Matrix.trace (total T X) = Matrix.trace X := by
  rw [native_total_return,ExportedFuture.tree_total_trace]

theorem native_leaf_positive {D : Type*} [Fintype D] (T : Tree) (n : Leaves T)
    (X : CMatrix (D × Final) (D × Final)) (hX : X.PosSemidef) : Matrix.PosSemidef (action T n X) := by
  rw [native_leaf_return]
  exact ExportedFuture.tree_leaf_positive _ _ _ hX

def letters : Tree → List Letter
  | .stop => []
  | .step L next => L :: (List.ofFn (fun o => letters (next o))).flatten

def Allowed (A : List Letter) (T : Tree) : Prop := ∀ L ∈ letters T,L ∈ A

theorem allowed_own_letters (T : Tree) : Allowed (letters T) T := fun _ h => h

end SixBirdsQGGR.Operational.History.DeclaredFinal
