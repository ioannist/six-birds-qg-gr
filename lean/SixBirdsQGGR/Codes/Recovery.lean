import SixBirdsQGGR.Codes.Code16Flat

noncomputable section
open Matrix
namespace SixBirdsQGGR

theorem compression_of_intertwining {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (V : CMatrix κ ι) (hV : IsEncoding V) (P : CMatrix κ κ) (O : CMatrix ι ι)
    (h : P*V=V*O) : V.conjTranspose*P*V=O := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hV, Matrix.one_mul]

theorem range_invariance_of_intertwining {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : CMatrix κ ι) (P : CMatrix κ κ) (O : CMatrix ι ι) (h : P*V=V*O) (v : ι → ℂ) :
    P *ᵥ (V *ᵥ v)=V *ᵥ (O *ᵥ v) := by
  simpa only [Matrix.mulVec_mulVec] using congrArg (fun M => M *ᵥ v) h

namespace CopyCode
variable {G A B : Type*} [Fintype G] [Fintype A] [Fintype B]
  [DecidableEq G] [DecidableEq A] [DecidableEq B]

/-- Every physical left operator compresses into the declared left logical wedge. -/
theorem compression_arbitrary_left (M : CMatrix (G × A) (G × A)) :
    (encoding (G := G) (A := A) (B := B)).conjTranspose *
      (Matrix.kronecker M (1 : CMatrix (G × B) (G × B)))*encoding =
      logicalLeft (B := B) (fun g i j => M (g,i) (g,j)) := by
  simp only [encoding, basisEncoding_compression]
  ext ⟨g,a,b⟩ ⟨h,c,d⟩
  by_cases hg : g=h <;> by_cases hb : b=d <;> simp_all [indices, logicalLeft]

theorem compression_arbitrary_right (M : CMatrix (G × B) (G × B)) :
    (encoding (G := G) (A := A) (B := B)).conjTranspose *
      (Matrix.kronecker (1 : CMatrix (G × A) (G × A)) M)*encoding =
      logicalRight (A := A) (fun g i j => M (g,i) (g,j)) := by
  simp only [encoding, basisEncoding_compression]
  ext ⟨g,a,b⟩ ⟨h,c,d⟩
  by_cases hg : g=h <;> by_cases ha : a=c <;> simp_all [indices, logicalRight]

/-- Exact characterization of all operators recoverable from the left physical side. -/
theorem recoverable_left_iff (O : CMatrix (G × (A × B)) (G × (A × B))) :
    (∃ M : CMatrix (G × A) (G × A), Matrix.kronecker M (1 : CMatrix (G × B) (G × B))*encoding=encoding*O) ↔
      ∃ F : G → CMatrix A A, O=logicalLeft F := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨fun g i j => M (g,i) (g,j), ?_⟩
    exact (compression_of_intertwining _ encoding_isometry _ O h).symm.trans
      (compression_arbitrary_left M)
  · rintro ⟨F,rfl⟩
    exact ⟨blockLift F, intertwine_left F⟩

theorem recoverable_right_iff (O : CMatrix (G × (A × B)) (G × (A × B))) :
    (∃ M : CMatrix (G × B) (G × B), Matrix.kronecker (1 : CMatrix (G × A) (G × A)) M*encoding=encoding*O) ↔
      ∃ F : G → CMatrix B B, O=logicalRight F := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨fun g i j => M (g,i) (g,j), ?_⟩
    exact (compression_of_intertwining _ encoding_isometry _ O h).symm.trans
      (compression_arbitrary_right M)
  · rintro ⟨F,rfl⟩
    exact ⟨blockLift F, intertwine_right F⟩

end CopyCode
end SixBirdsQGGR
