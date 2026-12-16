import SixBirdsQGGR.Foundation.SparseGram

/-! Equal source kernels give an equivalence of reachable labels, not of
whole physical output carriers. Both probability and tangent fiber sums
transport together; unreachable labels contribute zero to any readout H
with H(0,0)=0. No positivity or normalization is needed for this algebra. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR
variable {U A B : Type*}

def kernelRangeEquiv (f : U → A) (g : U → B)
    (h : ∀ u v,f u=f v ↔ g u=g v) : Set.range f ≃ Set.range g := by
  classical
  let fw (a : Set.range f) : Set.range g :=
    ⟨g (Classical.choose a.property),⟨Classical.choose a.property,rfl⟩⟩
  let bw (b : Set.range g) : Set.range f :=
    ⟨f (Classical.choose b.property),⟨Classical.choose b.property,rfl⟩⟩
  refine ⟨fw,bw,?_,?_⟩
  · intro a
    apply Subtype.ext
    exact ((h _ _).mpr (Classical.choose_spec (fw a).property)).trans
      (Classical.choose_spec a.property)
  · intro b
    apply Subtype.ext
    exact ((h _ _).mp (Classical.choose_spec (bw b).property)).trans
      (Classical.choose_spec b.property)

theorem kernelRangeEquiv_apply (f : U → A) (g : U → B)
    (h : ∀ u v,f u=f v ↔ g u=g v) (u : U) :
    kernelRangeEquiv f g h ⟨f u,⟨u,rfl⟩⟩=⟨g u,⟨u,rfl⟩⟩ := by
  apply Subtype.ext
  exact (h _ u).mp (Classical.choose_spec (show f u∈Set.range f from ⟨u,rfl⟩))

variable [Fintype U] [DecidableEq A] [DecidableEq B]

theorem fiberSum_equal_kernel_at {R : Type*} [AddCommMonoid R]
    (f : U → A) (g : U → B) (h : ∀ u v,f u=f v ↔ g u=g v) (w : U → R) (u : U) :
    fiberSum f w (f u)=fiberSum g w (g u) := by
  simp only [fiberSum,h]

theorem fiberSum_equal_kernel_range {R : Type*} [AddCommMonoid R]
    (f : U → A) (g : U → B) (h : ∀ u v,f u=f v ↔ g u=g v) (w : U → R)
    (a : Set.range f) :
    fiberSum f w a.val=fiberSum g w (kernelRangeEquiv f g h a).val := by
  obtain ⟨u,hu⟩ := a.property
  have ha : a=⟨f u,⟨u,rfl⟩⟩ := Subtype.ext hu.symm
  rw [ha,kernelRangeEquiv_apply]
  exact fiberSum_equal_kernel_at f g h w u

variable [Fintype A] [Fintype B]

theorem sum_fiber_readout_range {R D M : Type*}
    [AddCommMonoid R] [AddCommMonoid D] [AddCommMonoid M]
    (f : U → A) (w : U → R) (dw : U → D) (H : R → D → M) (hH : H 0 0=0) :
    (∑ a,H (fiberSum f w a) (fiberSum f dw a))=
      ∑ a : Set.range f,H (fiberSum f w a.val) (fiberSum f dw a.val) := by
  classical
  have hs := Fintype.sum_subtype_add_sum_subtype (fun a => a∈Set.range f)
    (fun a => H (fiberSum f w a) (fiberSum f dw a))
  have hz : (∑ a : {a : A // a∉Set.range f},
      H (fiberSum f w a.val) (fiberSum f dw a.val))=0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [fiberSum_zero_of_not_range f w a.val a.property,
      fiberSum_zero_of_not_range f dw a.val a.property,hH]
  rw [hz,add_zero] at hs
  have hi : (Subtype.fintype fun a : A => a∈Set.range f)=Set.fintypeRange f := Subsingleton.elim _ _
  simpa only [hi] using hs.symm

theorem sum_fiber_readout_equal_kernel {R D M : Type*}
    [AddCommMonoid R] [AddCommMonoid D] [AddCommMonoid M]
    (f : U → A) (g : U → B) (h : ∀ u v,f u=f v ↔ g u=g v)
    (w : U → R) (dw : U → D) (H : R → D → M) (hH : H 0 0=0) :
    (∑ a,H (fiberSum f w a) (fiberSum f dw a))=
      ∑ b,H (fiberSum g w b) (fiberSum g dw b) := by
  rw [sum_fiber_readout_range f w dw H hH,sum_fiber_readout_range g w dw H hH]
  apply Fintype.sum_equiv (kernelRangeEquiv f g h)
  intro a
  rw [fiberSum_equal_kernel_range f g h w a,fiberSum_equal_kernel_range f g h dw a]

theorem fiber_entropy_equal_kernel (f : U → A) (g : U → B)
    (h : ∀ u v,f u=f v ↔ g u=g v) (w : U → ℝ) :
    (∑ a,Real.negMulLog (fiberSum f w a))=∑ b,Real.negMulLog (fiberSum g w b) := by
  exact sum_fiber_readout_equal_kernel f g h w w (fun p _ => Real.negMulLog p)
    Real.negMulLog_zero

theorem fiber_entropy_slope_equal_kernel (f : U → A) (g : U → B)
    (h : ∀ u v,f u=f v ↔ g u=g v) (w dw : U → ℝ) :
    (-∑ a,fiberSum f dw a*Real.log (fiberSum f w a))=
      -∑ b,fiberSum g dw b*Real.log (fiberSum g w b) := by
  congr 1
  exact sum_fiber_readout_equal_kernel f g h w dw (fun p dp => dp*Real.log p) (by simp)

end SixBirdsQGGR
