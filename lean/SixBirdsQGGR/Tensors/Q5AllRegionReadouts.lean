import SixBirdsQGGR.Tensors.Q5CoherentMaskEntropy

/-! Actual entropy and actual entropy-curve derivative at zero, on every
original physical mask. The full density coordinates remain physical; the
finite scalar class retains both probability and actual tangent. -/
noncomputable section
open scoped BigOperators
open SixBirdsQGGR.Certificates
namespace SixBirdsQGGR.Q5
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def diagonalEntropyClass (S : Finset (Fin 8)) : Fin 19 :=
  formClass (encodedForms (maskForms (diagonalReadoutMask S)))

def physicalEntropyClass (S : Finset (Fin 8)) : Fin 19 :=
  if S=sixCoherentTerminals 0 false ∨ S=sixCoherentTerminals 0 true then coherentClass 0
  else if S=sixCoherentTerminals 1 false ∨ S=sixCoherentTerminals 1 true then coherentClass 1
  else if S=sixCoherentTerminals 2 false ∨ S=sixCoherentTerminals 2 true then coherentClass 2
  else diagonalEntropyClass S

theorem physicalEntropyClass_coherent (j : Fin 3) (b : Bool) :
    physicalEntropyClass (sixCoherentTerminals j b)=coherentClass j := by
  have h : ∀ (j : Fin 3) (b : Bool),
    physicalEntropyClass (sixCoherentTerminals j b)=coherentClass j := by decide
  exact h j b

theorem physicalEntropyClass_nonexceptional (S : Finset (Fin 8)) (hS : S∉exceptionalMasks) :
    physicalEntropyClass S=diagonalEntropyClass S := by
  have h : ∀ S : Finset (Fin 8),S∉exceptionalMasks →
    physicalEntropyClass S=diagonalEntropyClass S := by decide
  exact h S hS

theorem physicalEntropyClass_proper_ne_zero (S : Finset (Fin 8))
    (h0 : S≠∅) (h1 : S≠Finset.univ) : physicalEntropyClass S≠0 := by
  have h : ∀ S : Finset (Fin 8),S≠∅ → S≠Finset.univ → physicalEntropyClass S≠0 := by decide
  exact h S h0 h1

theorem all_region_original_entropy_readout_zero (S : Finset (Fin 8)) :
    vonNeumannEntropy (regionalState (maskRegion S) 0).marginalRight.matrix=
      readoutEntropy (physicalEntropyClass S) 0 := by
  by_cases hS : S∈exceptionalMasks
  · obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp hS
    rw [physicalEntropyClass_coherent]
    exact coherent_mask_entropy_readout_zero j b
  · rw [physicalEntropyClass_nonexceptional S hS,diagonalEntropyClass,
      readoutEntropy_form,serialForms_encoded]
    exact nonexceptional_original_form_entropy S hS 0

theorem all_region_original_entropy_hasDerivAt_zero (S : Finset (Fin 8)) :
    HasDerivAt (fun t => vonNeumannEntropy (regionalState (maskRegion S) t).marginalRight.matrix)
      (readoutEntropySlope (physicalEntropyClass S) 0) 0 := by
  by_cases hS : S∈exceptionalMasks
  · obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp hS
    rw [physicalEntropyClass_coherent]
    exact coherent_mask_entropy_readout_hasDerivAt_zero j b
  · rw [physicalEntropyClass_nonexceptional S hS,diagonalEntropyClass,
      readoutEntropySlope_form,serialForms_encoded]
    exact nonexceptional_original_form_hasDerivAt S hS 0 (by norm_num)

theorem all_region_original_entropy_deriv_zero (S : Finset (Fin 8)) :
    deriv (fun t => vonNeumannEntropy (regionalState (maskRegion S) t).marginalRight.matrix) 0=
      readoutEntropySlope (physicalEntropyClass S) 0 :=
  (all_region_original_entropy_hasDerivAt_zero S).deriv

end SixBirdsQGGR.Q5
