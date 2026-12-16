import SixBirdsQGGR.Replica.Moments.LocalContractions

noncomputable section
open scoped BigOperators
namespace SixBirdsQGGR.Replica.NativeMoments
universe u
variable {E : Type*} [Fintype E] [DecidableEq E]
variable {δ : E→Type u} [∀ e,Fintype (δ e)]

def bundlePair : ((∀ e,δ e)×(∀ e,δ e)) ≃ (∀ e,δ e×δ e) where
  toFun p := fun e => (p.1 e,p.2 e)
  invFun q := (fun e => (q e).1,fun e => (q e).2)
  left_inv p := rfl
  right_inv q := by funext e; exact Prod.eta (q e)

def bundleQuad : ((∀ e,δ e)×(∀ e,δ e)×(∀ e,δ e)×(∀ e,δ e)) ≃ (∀ e,Quad (δ e)) where
  toFun p := fun e => (p.1 e,p.2.1 e,p.2.2.1 e,p.2.2.2 e)
  invFun q := (fun e => (q e).1,fun e => (q e).2.1,fun e => (q e).2.2.1,fun e => (q e).2.2.2)
  left_inv p := rfl
  right_inv q := by
    funext e
    change ((q e).1,(q e).2.1,(q e).2.2.1,(q e).2.2.2)=q e
    rcases q e with ⟨a,b,c,d⟩
    rfl

theorem sum_pair_functions (f : (∀ e,δ e)→(∀ e,δ e)→ℂ) :
    (∑ x : ∀ e,δ e,∑ y : ∀ e,δ e,f x y)=
      ∑ p : ∀ e,δ e×δ e,f (fun e => (p e).1) (fun e => (p e).2) := by
  have h := (bundlePair (δ := δ)).symm.sum_comp (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type] at h
  exact h.symm

theorem sum_quad_functions (f : (∀ e,δ e)→(∀ e,δ e)→(∀ e,δ e)→(∀ e,δ e)→ℂ) :
    (∑ a : ∀ e,δ e,∑ b : ∀ e,δ e,∑ c : ∀ e,δ e,∑ d : ∀ e,δ e,f a b c d)=
    ∑ p : ∀ e,Quad (δ e),f (fun e => (p e).1) (fun e => (p e).2.1)
      (fun e => (p e).2.2.1) (fun e => (p e).2.2.2) := by
  have h := (bundleQuad (δ := δ)).symm.sum_comp (fun p => f p.1 p.2.1 p.2.2.1 p.2.2.2)
  simp only [Fintype.sum_prod_type] at h
  exact h.symm
end SixBirdsQGGR.Replica.NativeMoments
