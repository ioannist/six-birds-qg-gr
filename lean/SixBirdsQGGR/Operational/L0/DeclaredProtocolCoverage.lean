import SixBirdsQGGR.Operational.L0.DeclaredFinalAlphabet
import SixBirdsQGGR.Operational.L0.PhysicalReturns

/-! Coverage of every supplied finite apparatus description by the independent
scalar-kernel grammar. A whole declared finite setting family has one finite
alphabet before any tested setting is selected. This is a descriptor compiler,
not an inference of hardware/all-CPTP availability from state representation. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Operational.History.DeclaredFinal
open Process Experiments Experiments.Physical

def describe (I : FinalOperations.Instrument) : Letter where
  reports := I.reports
  noise := I.noise
  coefficient := I.operator
  conservative i j := by
    have h := congrArg (fun M : CMatrix Final Final => M i j) I.complete
    simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using h

theorem compile_describe (I : FinalOperations.Instrument) : compileLetter (describe I) = I := rfl

def render : InstrumentTrees.Protocol → Tree
  | .stop => .stop
  | .step I next => .step (describe I) (fun o => render (next o))

theorem compile_render (T : InstrumentTrees.Protocol) : compile (render T) = T := by
  induction T with
  | stop => rfl
  | step I next ih =>
    change InstrumentTrees.Protocol.step I (fun o => compile (render (next o))) = .step I next
    congr 1
    funext o
    exact ih o

def renderLeafEquiv : (T : InstrumentTrees.Protocol) → Leaves (render T) ≃ InstrumentTrees.Leaves T
  | .stop => Equiv.refl Unit
  | .step I next => Equiv.sigmaCongrRight (fun o => renderLeafEquiv (next o))

def renderHiddenEquiv : (T : InstrumentTrees.Protocol) → (n : Leaves (render T)) →
    Hidden (render T) n ≃ InstrumentTrees.Hidden T (renderLeafEquiv T n)
  | .stop,_ => Equiv.refl Unit
  | .step I next,⟨o,n⟩ => Equiv.prodCongr (Equiv.refl (Fin I.noise)) (renderHiddenEquiv (next o) n)

theorem rendered_kernel (T : InstrumentTrees.Protocol) (n : Leaves (render T))
    (h : Hidden (render T) n) (i j : Final) :
    kernel (render T) n h i j = InstrumentTrees.operator T (renderLeafEquiv T n) (renderHiddenEquiv T n h) i j := by
  induction T generalizing i j with
  | stop => rfl
  | step I next ih =>
    rcases n with ⟨o,n⟩
    rcases h with ⟨h,k⟩
    change (∑ f : Final,kernel (render (next o)) n k i f*I.operator o h f j) =
      (InstrumentTrees.operator (next o) (renderLeafEquiv (next o) n) (renderHiddenEquiv (next o) n k)*I.operator o h) i j
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro f _
    rw [ih]

theorem rendered_native_return {D : Type*} [Fintype D] (T : InstrumentTrees.Protocol)
    (n : Leaves (render T)) (X : CMatrix (D × Final) (D × Final)) :
    action (render T) n X = ExportedFuture.treeLeaf T (renderLeafEquiv T n) X := by
  ext p q
  simp only [action,ExportedFuture.treeLeaf,ExportedFuture.rightAction]
  rw [← (renderHiddenEquiv T n).sum_comp]
  simp_rw [rendered_kernel]

def familyAlphabet {k : ℕ} (F : Fin k → InstrumentTrees.Protocol) : List Letter :=
  (List.ofFn (fun x => letters (render (F x)))).flatten

theorem family_alphabet_covers {k : ℕ} (F : Fin k → InstrumentTrees.Protocol) (x : Fin k) :
    Allowed (familyAlphabet F) (render (F x)) := by
  intro L hL
  exact List.mem_flatten.mpr ⟨letters (render (F x)),List.mem_ofFn.mpr ⟨x,rfl⟩,hL⟩

/-- The compiled raw coefficients and all native leaf labels return the actual
original continuation process and actual exported output, for arbitrary source. -/
theorem actual_public_rendered_return {A B : LocalMemory.Alphabet} {i : Fin A.states} {j : Fin B.states}
    {γ : Type*} [Fintype γ] (x : PublicState) (T : InstrumentTrees.Protocol) (n : Leaves (render T))
    (L : LocalMemory.Program A i) (R : LocalMemory.Program B j)
    (l : LocalMemory.Leaves L) (r : LocalMemory.Leaves R)
    (σ : CMatrix ((A.memory i × B.memory j) × γ) ((A.memory i × B.memory j) × γ)) :
    action (render T) n (ExportedFuture.publicOutput x L R l r σ) =
      ExportedFuture.publicOutput (x.advance (fun _ => T) (renderLeafEquiv T n)) L R l r σ := by
  rw [rendered_native_return,ExportedFuture.public_output_return,
    ExportedFuture.public_output_return,PublicState.advance_raw,ExportedFuture.process_tree_leaf_return]

end SixBirdsQGGR.Operational.History.DeclaredFinal
