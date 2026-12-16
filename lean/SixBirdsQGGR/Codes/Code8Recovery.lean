import SixBirdsQGGR.Codes.Code8
import SixBirdsQGGR.Codes.Recovery

noncomputable section
namespace SixBirdsQGGR.Code8

def sideZero (a : Fin 2) : Fin 6 := ⟨a.val, by omega⟩
def sideOne (a e : Fin 2) : Fin 6 := ⟨2+2*a.val+e.val, by omega⟩

/-- Compression of an arbitrary physical operator traces the actual edge resource. -/
def compressedFamily (r : ℂ) (M : CMatrix (Fin 6) (Fin 6)) :
    Fin 2 → CMatrix (Fin 2) (Fin 2) := fun g i j =>
  if g=0 then M (sideZero i) (sideZero j) else
    star r*M (sideOne i 0) (sideOne j 0)*r + star r*M (sideOne i 1) (sideOne j 1)*r

set_option maxHeartbeats 2000000 in
theorem compression_arbitrary_left (r : ℂ) (M : CMatrix (Fin 6) (Fin 6)) :
    (encoding r).conjTranspose*liftLeft M*encoding r=logicalLeft (compressedFamily r M) := by
  ext i j
  rw [compression_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [firstRow, secondRow, firstWeight, secondWeight, leftIndex, rightIndex, bit,
      liftLeft, logicalLeft, compressedFamily, sideZero, sideOne, Fin.ext_iff] <;> ring

set_option maxHeartbeats 2000000 in
theorem compression_arbitrary_right (r : ℂ) (M : CMatrix (Fin 6) (Fin 6)) :
    (encoding r).conjTranspose*liftRight M*encoding r=logicalRight (compressedFamily r M) := by
  ext i j
  rw [compression_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [firstRow, secondRow, firstWeight, secondWeight, leftIndex, rightIndex, bit,
      liftRight, logicalRight, compressedFamily, sideZero, sideOne, Fin.ext_iff] <;> ring

theorem recoverable_left_iff (O : CMatrix (Fin 8) (Fin 8)) :
    (∃ M : CMatrix (Fin 6) (Fin 6), liftLeft M*encoding edgeCoefficient=encoding edgeCoefficient*O) ↔
      ∃ F : Fin 2 → CMatrix (Fin 2) (Fin 2), O=logicalLeft F := by
  constructor
  · rintro ⟨M,h⟩
    exact ⟨compressedFamily edgeCoefficient M,
      (compression_of_intertwining _ actual_encoding_isometry _ O h).symm.trans
        (compression_arbitrary_left _ M)⟩
  · rintro ⟨F,rfl⟩
    exact ⟨physicalBlock F, intertwine_left _ F⟩

theorem recoverable_right_iff (O : CMatrix (Fin 8) (Fin 8)) :
    (∃ M : CMatrix (Fin 6) (Fin 6), liftRight M*encoding edgeCoefficient=encoding edgeCoefficient*O) ↔
      ∃ F : Fin 2 → CMatrix (Fin 2) (Fin 2), O=logicalRight F := by
  constructor
  · rintro ⟨M,h⟩
    exact ⟨compressedFamily edgeCoefficient M,
      (compression_of_intertwining _ actual_encoding_isometry _ O h).symm.trans
        (compression_arbitrary_right _ M)⟩
  · rintro ⟨F,rfl⟩
    exact ⟨physicalBlock F, intertwine_right _ F⟩

end SixBirdsQGGR.Code8
