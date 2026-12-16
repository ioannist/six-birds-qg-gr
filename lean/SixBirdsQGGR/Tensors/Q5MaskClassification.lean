import SixBirdsQGGR.Tensors.Q5MaskRegions
import SixBirdsQGGR.Tensors.Q5CoherentRegions

/-! Classification of every eight-terminal mask. Three distinct coordinate
forms determine the original triple. Outside the six explicit exceptional
splits, at least one actual physical projection is injective. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsQGGR.Q5

def formValue (u : Bridge) : Fin 4 → Fin 3 := ![u 0,u 1,u 2,parity u]
def terminalForm (i : Fin 8) : Fin 4 := ⟨i.val%4,by omega⟩
def maskForms (S : Finset (Fin 8)) : Finset (Fin 4) := S.image terminalForm

theorem physicalLabel_form (u : Bridge) (i : Fin 8) :
    physicalCoordinates (placement u,placement u) i=formValue u (terminalForm i) := by
  fin_cases i <;> rfl

theorem three_forms_determine (u v : Bridge) (m : Fin 4)
    (he : ∀ i,i≠m → formValue u i=formValue v i) : u=v := by
  fin_cases m
  · have h1 : u 1=v 1 := he 1 (by decide)
    have h2 : u 2=v 2 := he 2 (by decide)
    have hp : parity u=parity v := he 3 (by decide)
    have h0 : u 0=v 0 := by
      unfold parity at hp
      rw [h1,h2] at hp
      exact add_right_cancel (add_right_cancel hp)
    funext i; fin_cases i <;> assumption
  · have h0 : u 0=v 0 := he 0 (by decide)
    have h2 : u 2=v 2 := he 2 (by decide)
    have hp : parity u=parity v := he 3 (by decide)
    have h1 : u 1=v 1 := by
      unfold parity at hp
      rw [h0,h2] at hp
      exact add_left_cancel (add_right_cancel hp)
    funext i; fin_cases i <;> assumption
  · have h0 : u 0=v 0 := he 0 (by decide)
    have h1 : u 1=v 1 := he 1 (by decide)
    have hp : parity u=parity v := he 3 (by decide)
    have h2 : u 2=v 2 := by
      unfold parity at hp
      rw [h0,h1] at hp
      exact add_left_cancel hp
    funext i; fin_cases i <;> assumption
  · have h0 : u 0=v 0 := he 0 (by decide)
    have h1 : u 1=v 1 := he 1 (by decide)
    have h2 : u 2=v 2 := he 2 (by decide)
    funext i; fin_cases i <;> assumption

theorem three_forms_cover (T : Finset (Fin 4)) (hT : 3≤T.card) :
    ∃ m : Fin 4,∀ i,i≠m → i∈T := by
  have hc : ∀ T : Finset (Fin 4),3≤T.card → ∃ m : Fin 4,∀ i,i≠m → i∈T := by decide
  exact hc T hT

theorem maskProjection_injective (S : Finset (Fin 8)) (hS : 3≤(maskForms S).card) :
    Function.Injective (maskProjection S) := by
  intro u v he
  obtain ⟨m,hm⟩ := three_forms_cover (maskForms S) hS
  apply three_forms_determine u v m
  intro i hi
  obtain ⟨t,ht,hti⟩ := Finset.mem_image.mp (hm i hi)
  have hp := congrFun he ⟨t,ht⟩
  change physicalCoordinates (placement u,placement u) t=physicalCoordinates (placement v,placement v) t at hp
  simpa only [physicalLabel_form,hti] using hp

def exceptionalMasks : Finset (Finset (Fin 8)) :=
  Finset.univ.image (fun p : Fin 3 × Bool => sixCoherentTerminals p.1 p.2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem mask_form_classification (S : Finset (Fin 8)) :
    3≤(maskForms S).card ∨ 3≤(maskForms Sᶜ).card ∨ S∈exceptionalMasks := by
  have hc : ∀ S : Finset (Fin 8),
      3≤(maskForms S).card ∨ 3≤(maskForms Sᶜ).card ∨ S∈exceptionalMasks := by decide
  exact hc S

theorem nonexceptional_projection_injective (S : Finset (Fin 8)) (hS : S∉exceptionalMasks) :
    Function.Injective (maskProjection S) ∨ Function.Injective (maskProjection Sᶜ) := by
  rcases mask_form_classification S with h | h | h
  · exact Or.inl (maskProjection_injective S h)
  · exact Or.inr (maskProjection_injective Sᶜ h)
  · exact False.elim (hS h)

theorem exceptionalMasks_card : exceptionalMasks.card=6 := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem diagonal_mask_count :
    (Finset.univ.filter (fun S : Finset (Fin 8) => S≠∅ ∧ S≠Finset.univ ∧ S∉exceptionalMasks)).card=248 := by
  decide

end SixBirdsQGGR.Q5
