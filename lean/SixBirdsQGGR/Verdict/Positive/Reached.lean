import SixBirdsQGGR.Verdict.Positive.Model

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open Packages

abbrev Reach := State candidate
abbrev Seed := Preparation candidate

def sample (ρ : Density Addr) : Seed := ⟨prepare ρ,prepare_ok ρ⟩
def realized (ρ : Density Addr) : Reach := actualState candidate (sample ρ)

theorem sample_eta (p : Seed) : p = sample p.val.mediator := by
  apply Subtype.ext
  obtain ⟨⟨A,R,t,ht⟩,hp,hq,_⟩ := p
  change A = matter at hp
  have he : t = Parents.basisTarget 0 := congrArg Subtype.val hq
  subst A t; rfl

theorem reached (j : Reach) : ∃ ρ, j = realized ρ := by
  obtain ⟨p,hp⟩ := j.property
  refine ⟨p.val.mediator,?_⟩
  have hh : j = actualState candidate p := Subtype.ext hp.symm
  exact hh.trans (congrArg (actualState candidate) (sample_eta p))

theorem native_state (ρ : Density Addr) :
    (realized ρ).val.1 = output ρ.matrix := native_output _

theorem order_state (ρ : Density Addr) :
    (realized ρ).val.2 = switch (Parents.basisTarget 0) (reduce ρ.matrix) := rfl

theorem output_hermitian (ρ : Density Addr) : (output ρ.matrix).IsHermitian := by
  rw [← native_output]
  exact (FrozenCarrier.nativeOutput core (prepare ρ)).positive.isHermitian

theorem dephase_reached (ρ : Density Addr) :
    (realized (ρ.pinch label)).val = dephaseObject candidate (realized ρ).val := by
  apply Prod.ext
  · rw [native_state]
    change output (pinching label ρ.matrix) =
      pinching (fun k : Full => label k.2) (realized ρ).val.1
    rw [native_state,pinch_return]
  · change (realized (ρ.pinch label)).val.2 = dephase (realized ρ).val.2
    rw [order_state,order_state,dephase_switch]
    apply congrArg (switch _)
    ext i j
    rw [diagonalControl,Matrix.diagonal_apply]
    change reduce (pinching label ρ.matrix) i j = _
    rw [reduce_pinched]
    split <;> simp_all

theorem dephase_action (j : Reach) : ∃ k : Reach, k.val = dephaseObject candidate j.val := by
  obtain ⟨ρ,rfl⟩ := reached j
  exact ⟨_,dephase_reached ρ⟩

def samePop (ρ σ : Density Addr) := ∀ i, ρ.matrix i i = σ.matrix i i

theorem input_from_geometry {ρ σ : Density Addr}
    (h : geometry candidate (realized ρ) = geometry candidate (realized σ)) : samePop ρ σ := by
  apply input_population _ _ (output_hermitian _) (output_hermitian _)
  intro k
  have he := congrArg (geometryAnswer candidate (.inl (.inl k))) h
  change (popAll (realized ρ).val.1 k).re = (popAll (realized σ).val.1 k).re at he
  rwa [native_state,native_state] at he

theorem same_order {ρ σ : Density Addr} (h : samePop ρ σ) :
    dephase (realized ρ).val.2 = dephase (realized σ).val.2 := by
  rw [order_state,order_state,dephase_switch,dephase_switch,diagonalControl,diagonalControl]
  exact congrArg (switch _) (congrArg Matrix.diagonal (funext (reduce_diag h)))

