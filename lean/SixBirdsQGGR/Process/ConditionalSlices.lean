import SixBirdsQGGR.Process.SectorReadouts
import SixBirdsQGGR.Process.Choi

/-! Explicit 32-coordinate conditional-comb comparison and actual identity
channel bridge. Zero padding into the fixed 64-coordinate carrier is faithful. -/
noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

abbrev SectorWire := Lab × Qubit

def sectorSlice (W : CMatrix Wire Wire) (c : Qubit) : CMatrix SectorWire SectorWire :=
  W.submatrix (fun p => attach p.1 (p.2,c)) (fun p => attach p.1 (p.2,c))

def padSector (B : CMatrix SectorWire SectorWire) (c : Qubit) : CMatrix Wire Wire :=
  fun i j => if i.2.2.2.2.2 = c ∧ j.2.2.2.2.2 = c then
    B (labIndex i, i.2.2.2.2.1) (labIndex j, j.2.2.2.2.1) else 0

theorem sectorSlice_padSector (B : CMatrix SectorWire SectorWire) (c : Qubit) :
    sectorSlice (padSector B c) c = B := by
  ext ⟨⟨a,b,d,e⟩,t⟩ ⟨⟨a',b',d',e'⟩,u⟩
  simp [sectorSlice, padSector, attach, labIndex]

theorem padSector_injective (c : Qubit) : Function.Injective (fun B => padSector B c) := by
  intro B D h
  have he := congrArg (fun W => sectorSlice W c) h
  simpa only [sectorSlice_padSector] using he

theorem sectorBlock_pad_slice (W : CMatrix Wire Wire) (c : Qubit) :
    sectorBlock W c = padSector (sectorSlice W c) c := by
  ext ⟨a,b,d,e,t,f⟩ ⟨a',b',d',e',u,g⟩
  by_cases hf : f = c <;> by_cases hg : g = c <;>
    simp [sectorBlock, padSector, sectorSlice, attach, labIndex, hf, hg]

theorem sectorSlice_smul (a : ℂ) (W : CMatrix Wire Wire) (c : Qubit) :
    sectorSlice (a • W) c = a • sectorSlice W c := rfl

theorem sectorSlice_block (W : CMatrix Wire Wire) (c : Qubit) :
    sectorSlice (sectorBlock W c) c = sectorSlice W c := by
  rw [sectorBlock_pad_slice, sectorSlice_padSector]

theorem conditional_slice_nonzero (W : CMatrix Wire Wire) (c : Qubit)
    (hc : sectorWeight W c ≠ 0) :
    sectorSlice (conditionalComb W c) c =
      (sectorWeight W c)⁻¹ • sectorSlice W c := by
  rw [conditionalComb, if_neg hc, sectorSlice_smul, sectorSlice_block]

theorem conditional_zero_slice (W : CMatrix Wire Wire) (c : Qubit)
    (hc : sectorWeight W c = 0) : sectorSlice (conditionalComb W c) c = 0 := by
  rw [conditionalComb_zero_weight W c hc]
  rfl

theorem identityChoi_is_identity_channel :
    identityChoi = sourceChoi (fun _ : Unit => (1 : CMatrix Qubit Qubit)) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [identityChoi, sourceChoi_entry, Matrix.vecMulVec, Matrix.one_apply, eq_comm]

theorem identity_channel_complete :
    (∑ _ : Unit, (1 : CMatrix Qubit Qubit).conjTranspose * 1) = 1 := by simp

end SixBirdsQGGR.Process
