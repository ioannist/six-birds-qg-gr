import SixBirdsQGGR.Tensors.Q5MaskClassification

/-! Kernel-checked correspondence between ordinary binary mask numbers and
all eight labelled physical terminals. Endpoints and coherent masks retain
their exact indices. -/
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def serialMask (m : Fin 256) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => m.val.testBit i.val)

def maskNumber (S : Finset (Fin 8)) : ℕ := ∑ i∈S,2^i.val

theorem maskNumber_lt (S : Finset (Fin 8)) : maskNumber S < 256 := by
  have hc : ∀ S : Finset (Fin 8),maskNumber S < 256 := by decide
  exact hc S

def encodedMask (S : Finset (Fin 8)) : Fin 256 := ⟨maskNumber S,maskNumber_lt S⟩

theorem serialMask_encoded (S : Finset (Fin 8)) : serialMask (encodedMask S)=S := by
  have hc : ∀ S : Finset (Fin 8),serialMask (encodedMask S)=S := by decide
  exact hc S

theorem encodedMask_serial (m : Fin 256) : encodedMask (serialMask m)=m := by
  have hc : ∀ m : Fin 256,encodedMask (serialMask m)=m := by decide
  exact hc m

def serialMaskEquiv : Fin 256 ≃ Finset (Fin 8) where
  toFun := serialMask
  invFun := encodedMask
  left_inv := encodedMask_serial
  right_inv := serialMask_encoded

theorem serialMask_mem (m : Fin 256) (i : Fin 8) :
    i∈serialMask m ↔ m.val.testBit i.val=true := by simp [serialMask]

def coherentMaskNumber (j : Fin 3) (opposite : Bool) : Fin 256 :=
  if opposite then ![204,170,153] j else ![51,85,102] j

theorem encodedMask_coherent (j : Fin 3) (opposite : Bool) :
    encodedMask (sixCoherentTerminals j opposite)=coherentMaskNumber j opposite := by
  have hc : ∀ (j : Fin 3) (b : Bool),
      encodedMask (sixCoherentTerminals j b)=coherentMaskNumber j b := by decide
  exact hc j opposite

theorem serialMask_coherent (j : Fin 3) (opposite : Bool) :
    serialMask (coherentMaskNumber j opposite)=sixCoherentTerminals j opposite := by
  rw [← encodedMask_coherent,serialMask_encoded]

theorem serialMask_empty_iff (m : Fin 256) : serialMask m=∅ ↔ m=0 := by
  have hc : ∀ m : Fin 256,serialMask m=∅ ↔ m=0 := by decide
  exact hc m

theorem serialMask_full_iff (m : Fin 256) : serialMask m=Finset.univ ↔ m=255 := by
  have hc : ∀ m : Fin 256,serialMask m=Finset.univ ↔ m=255 := by decide
  exact hc m

end SixBirdsQGGR.Q5
