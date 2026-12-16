import SixBirdsQGGR.OperatorAlgebra.HierarchyOrder

noncomputable section
namespace SixBirdsQGGR.Hierarchy

def conjugate {X Y : Type*} (e : X ≃ Y) (F : X → X) (y : Y) : Y := e (F (e.symm y))

theorem conjugate_idempotent {X Y : Type*} (e : X ≃ Y) (F : X → X)
    (hF : ∀ x, F (F x)=F x) (y : Y) :
    conjugate e F (conjugate e F y)=conjugate e F y := by simp only [conjugate,Equiv.symm_apply_apply,hF]

theorem conjugate_commute {X Y : Type*} (e : X ≃ Y) (F G : X → X)
    (hFG : ∀ x, F (G x)=G (F x)) (y : Y) :
    conjugate e F (conjugate e G y)=conjugate e G (conjugate e F y) := by
  simp only [conjugate,Equiv.symm_apply_apply,hFG]

theorem conjugate_refines {X Y : Type*} (e : X ≃ Y) (F Q : X → X)
    (hFQ : ∀ x, F (Q x)=F x) (y : Y) :
    conjugate e F (conjugate e Q y)=conjugate e F y := by
  simp only [conjugate,Equiv.symm_apply_apply,hFQ]

theorem factors_conjugate_iff {X Y : Type*} (e : X ≃ Y) (F G : X → X) :
    Factors (conjugate e F) (conjugate e G) ↔ Factors F G := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun x => e.symm (f (e x)),fun x => ?_⟩
    simpa only [conjugate,Equiv.symm_apply_apply] using congrArg e.symm (hf (e x))
  · rintro ⟨f,hf⟩
    refine ⟨fun y => e (f (e.symm y)),fun y => ?_⟩
    simpa only [conjugate,Equiv.symm_apply_apply] using congrArg e (hf (e.symm y))

end SixBirdsQGGR.Hierarchy
