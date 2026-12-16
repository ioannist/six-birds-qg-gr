import SixBirdsQGGR.Tensors.Q5RationalPurity

/-! Physical copies retain their full coordinates, but their source collision
predicate depends only on which of the four coordinate forms they observe.
This equality reduces exact arithmetic to sixteen source calculations. -/
namespace SixBirdsQGGR.Q5
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def formCollision (T : Finset (Fin 4)) (u v : Bridge) : Prop :=
  ∀ f : Fin 4,f∈T → formValue u f=formValue v f

instance formCollision_decidable (T : Finset (Fin 4)) (u v : Bridge) : Decidable (formCollision T u v) :=
  inferInstanceAs (Decidable (∀ f : Fin 4,f∈T → formValue u f=formValue v f))

theorem sourceCollision_iff_formCollision (S : Finset (Fin 8)) (u v : Bridge) :
    sourceCollision S u v ↔ formCollision (maskForms S) u v := by
  constructor
  · intro hu f hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    exact hu i hi
  · intro hu i hi
    exact hu (terminalForm i) (Finset.mem_image_of_mem terminalForm hi)

def formPurityNumerator (T : Finset (Fin 4)) : ℕ :=
  ∑ u : Bridge,∑ v : Bridge,if formCollision T u v then sourceWeight u*sourceWeight v else 0

theorem maskPurityNumerator_forms (S : Finset (Fin 8)) :
    maskPurityNumerator S=formPurityNumerator (maskForms S) := by
  simp only [maskPurityNumerator,formPurityNumerator,sourceCollision_iff_formCollision]

def serialForms (m : Fin 16) : Finset (Fin 4) := Finset.univ.filter (fun i => m.val.testBit i.val)
def formsNumber (T : Finset (Fin 4)) : ℕ := ∑ i∈T,2^i.val

theorem formsNumber_lt (T : Finset (Fin 4)) : formsNumber T < 16 := by
  have hc : ∀ T : Finset (Fin 4),formsNumber T < 16 := by decide
  exact hc T

def encodedForms (T : Finset (Fin 4)) : Fin 16 := ⟨formsNumber T,formsNumber_lt T⟩

theorem serialForms_encoded (T : Finset (Fin 4)) : serialForms (encodedForms T)=T := by
  have hc : ∀ T : Finset (Fin 4),serialForms (encodedForms T)=T := by decide
  exact hc T

theorem encodedForms_serial (m : Fin 16) : encodedForms (serialForms m)=m := by
  have hc : ∀ m : Fin 16,encodedForms (serialForms m)=m := by decide
  exact hc m

end SixBirdsQGGR.Q5
