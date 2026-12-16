import SixBirdsQGGR.Foundation.BasisEncoding

noncomputable section
namespace SixBirdsQGGR.CopyCode

variable {G A B : Type*} [Fintype G] [Fintype A] [Fintype B]
  [DecidableEq G] [DecidableEq A] [DecidableEq B]

/-- Copy the classical sector label into both physical wedges. -/
def indices (x : G × (A × B)) : (G × A) × (G × B) :=
  ((x.1, x.2.1), (x.1, x.2.2))

theorem indices_injective : Function.Injective (indices (G := G) (A := A) (B := B)) := by
  intro x y h
  rcases x with ⟨g, a, b⟩
  rcases y with ⟨g', a', b'⟩
  simp only [indices, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, _, rfl⟩
  rfl

def encoding : CMatrix ((G × A) × (G × B)) (G × (A × B)) := basisEncoding indices

theorem encoding_isometry : IsEncoding (encoding (G := G) (A := A) (B := B)) :=
  basisEncoding_isometry _ indices_injective

def blockLift {D : Type*} [DecidableEq G] (O : G → CMatrix D D) : CMatrix (G × D) (G × D) :=
  fun x y => if x.1 = y.1 then O x.1 x.2 y.2 else 0

def logicalLeft (O : G → CMatrix A A) : CMatrix (G × (A × B)) (G × (A × B)) :=
  fun x y => if x.1 = y.1 ∧ x.2.2 = y.2.2 then O x.1 x.2.1 y.2.1 else 0

def logicalRight (O : G → CMatrix B B) : CMatrix (G × (A × B)) (G × (A × B)) :=
  fun x y => if x.1 = y.1 ∧ x.2.1 = y.2.1 then O x.1 x.2.2 y.2.2 else 0

/-- Recovery of an arbitrary left wedge operator family, not selected states. -/
theorem recovery_left (O : G → CMatrix A A) :
    (encoding (G := G) (A := A) (B := B)).conjTranspose *
      (Matrix.kronecker (blockLift O) (1 : CMatrix (G × B) (G × B))) *
      encoding (G := G) (A := A) (B := B) = logicalLeft (B := B) O := by
  simp only [encoding, basisEncoding_compression]
  ext x y
  rcases x with ⟨g, a, b⟩
  rcases y with ⟨g', a', b'⟩
  by_cases hg : g = g'
  · subst g'
    by_cases hb : b = b' <;> simp [indices, blockLift, logicalLeft, Matrix.kronecker_apply, hb]
  · simp [indices, blockLift, logicalLeft, Matrix.kronecker_apply, hg]

/-- Recovery of an arbitrary right wedge operator family. -/
theorem recovery_right (O : G → CMatrix B B) :
    (encoding (G := G) (A := A) (B := B)).conjTranspose *
      (Matrix.kronecker (1 : CMatrix (G × A) (G × A)) (blockLift O)) *
      encoding (G := G) (A := A) (B := B) = logicalRight (A := A) O := by
  simp only [encoding, basisEncoding_compression]
  ext x y
  rcases x with ⟨g, a, b⟩
  rcases y with ⟨g', a', b'⟩
  by_cases hg : g = g'
  · subst g'
    by_cases ha : a = a' <;> simp [indices, blockLift, logicalRight, Matrix.kronecker_apply, ha]
  · simp [indices, blockLift, logicalRight, Matrix.kronecker_apply, hg]

/-- Strong left recovery includes invariance of the encoded range. -/
theorem intertwine_left (O : G → CMatrix A A) :
    (Matrix.kronecker (blockLift O) (1 : CMatrix (G × B) (G × B)))*
      encoding (G := G) (A := A) (B := B) =
      encoding (G := G) (A := A) (B := B)*logicalLeft (B := B) O := by
  ext ⟨⟨g,a⟩,⟨h,b⟩⟩ ⟨k,c,d⟩
  simp only [encoding, mul_basisEncoding]
  by_cases hgh : g=h
  · subst h
    change _=(basisEncoding (indices (G := G) (A := A) (B := B))*logicalLeft (B := B) O)
      (indices (g,(a,b))) (k,(c,d))
    rw [basisEncoding_mul_at _ indices_injective]
    by_cases hg : g=k <;> by_cases hb : b=d <;>
      simp_all [indices, blockLift, logicalLeft]
  · have hz : ∀ x : G × (A × B), basisEncoding indices ((g,a),(h,b)) x=0 := by
      rintro ⟨l,e,f⟩
      simp only [basisEncoding, indices, Prod.mk.injEq]
      split_ifs with he
      · exact (hgh (he.1.1.trans he.2.1.symm)).elim
      · rfl
    rw [Matrix.mul_apply]
    simp only [hz, zero_mul, Finset.sum_const_zero]
    by_cases hg : g=k <;> by_cases hh : h=k <;>
      simp_all [indices, blockLift]

theorem intertwine_right (O : G → CMatrix B B) :
    (Matrix.kronecker (1 : CMatrix (G × A) (G × A)) (blockLift O))*
      encoding (G := G) (A := A) (B := B) =
      encoding (G := G) (A := A) (B := B)*logicalRight (A := A) O := by
  ext ⟨⟨g,a⟩,⟨h,b⟩⟩ ⟨k,c,d⟩
  simp only [encoding, mul_basisEncoding]
  by_cases hgh : g=h
  · subst h
    change _=(basisEncoding (indices (G := G) (A := A) (B := B))*logicalRight (A := A) O)
      (indices (g,(a,b))) (k,(c,d))
    rw [basisEncoding_mul_at _ indices_injective]
    by_cases hg : g=k <;> by_cases ha : a=c <;>
      simp_all [indices, blockLift, logicalRight]
  · have hz : ∀ x : G × (A × B), basisEncoding indices ((g,a),(h,b)) x=0 := by
      rintro ⟨l,e,f⟩
      simp only [basisEncoding, indices, Prod.mk.injEq]
      split_ifs with he
      · exact (hgh (he.1.1.trans he.2.1.symm)).elim
      · rfl
    rw [Matrix.mul_apply]
    simp only [hz, zero_mul, Finset.sum_const_zero]
    by_cases hg : g=k <;> by_cases hh : h=k <;>
      simp_all [indices, blockLift]

/-- The proposal's 16-dimensional rational instance, with physical sides 8 and 8. -/
abbrev code16 := encoding (G := Fin 4) (A := Fin 2) (B := Fin 2)

theorem code16_isometry : IsEncoding code16 := encoding_isometry

end SixBirdsQGGR.CopyCode
