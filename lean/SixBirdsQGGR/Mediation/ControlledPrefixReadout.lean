import SixBirdsQGGR.Mediation.Classification

/-! The literal controlled-unitary output fixes the allowable relative
mediator phases. The final two-qubit checks preserve PPT both for a common
local phase and for independent phases on the two opposite-corner blocks. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Mediation.ControlledPrefixReadout
open ControlledSchur

/-- If the original matter marginal erases the off-diagonal mediator
direction, a nonzero matter entry makes that same relative entry vanish. -/
theorem relative_entry_of_hidden {A M : Type*} [Fintype A] [DecidableEq A]
    [Fintype M] [DecidableEq M] (U : A → CMatrix M M) (R : CMatrix A A)
    (x y : A) (g h : M) (hne : R x y ≠ 0)
    (hide : partialTraceRight (controlled U * (R ⊗ₖ Matrix.single h g 1) *
      (controlled U)ᴴ) = 0) :
    ((U y)ᴴ * U x) g h = 0 := by
  rw [partial_trace_schur] at hide
  have eq := congrArg (fun X : CMatrix A A => X x y) hide
  change gram (Matrix.single h g 1) U x y * R x y = 0 at eq
  have hz := (mul_eq_zero.mp eq).resolve_right hne
  simpa [gram, Matrix.mul_assoc, Matrix.trace_single_mul] using hz

/-- A diagonal relative unitary means each input column remains parallel
at the two matter branches. The proportionality scalar is a unit phase. -/
theorem relative_diagonal_columns {M : Type*} [Fintype M] [DecidableEq M]
    (U V : CMatrix M M) (hU : IsEncoding U) (hV : IsEncoding V)
    (z : M → ℂ) (relative : Vᴴ * U = Matrix.diagonal z) :
    (∀ i j, U i j = V i j * z j) ∧ (∀ j, z j * star (z j) = 1) := by
  have vu : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have eq : U = V * Matrix.diagonal z := by
    rw [← relative, ← Matrix.mul_assoc, vu, Matrix.one_mul]
  have phases : (Matrix.diagonal z)ᴴ * Matrix.diagonal z = 1 := by
    rw [← relative, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc Uᴴ V, ← Matrix.mul_assoc V Vᴴ U, vu, Matrix.one_mul]
    exact hU
  constructor
  · intro i j
    rw [eq, Matrix.mul_diagonal]
  · intro j
    have h := congrArg (fun X : CMatrix M M => X j j) phases
    simpa [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, mul_comm] using h

abbrev Pair := Fin 2 × Fin 2

def phase (z : Pair → ℂ) (R : CMatrix Pair Pair) : CMatrix Pair Pair :=
  Matrix.diagonal z * R * (Matrix.diagonal z)ᴴ

private theorem phase_entry (z : Pair → ℂ) (R : CMatrix Pair Pair) (i j : Pair) :
    phase z R i j = z i * R i j * star (z j) := by
  simp [phase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- For one common pair of local phases, the partial transpose simply uses
the conjugated second phase. -/
theorem local_phase_ppt (a b : Fin 2 → ℂ) (R : CMatrix Pair Pair)
    (hp : (Classification.partialTranspose R).PosSemidef) :
    (Classification.partialTranspose (phase (fun q => a q.1 * b q.2) R)).PosSemidef := by
  have h : Classification.partialTranspose (phase (fun q => a q.1 * b q.2) R) =
      phase (fun q => a q.1 * star (b q.2)) (Classification.partialTranspose R) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Classification.partialTranspose, phase_entry, star_mul', star_star]
    ring
  rw [h]
  exact hp.mul_mul_conjTranspose_same _

private def flip (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

/-- For the two opposite-corner coherence blocks, arbitrary unit phases on
the four indices preserve PPT. The transposed matrix's phases can be read
from the same phase function with the second bit flipped. -/
theorem parity_phase_ppt (z : Pair → ℂ) (R : CMatrix Pair Pair)
    (hz : ∀ q, z q * star (z q) = 1)
    (support : ∀ i j, i ≠ j → (i.1 = j.1 ∨ i.2 = j.2) → R i j = 0)
    (hp : (Classification.partialTranspose R).PosSemidef) :
    (Classification.partialTranspose (phase z R)).PosSemidef := by
  have h : Classification.partialTranspose (phase z R) =
      phase (fun q => z (q.1, flip q.2)) (Classification.partialTranspose R) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Classification.partialTranspose, phase_entry]
    by_cases hi : i = k
    · subst k
      by_cases hj : j = l
      · subst l
        calc
          _ = R (i,j) (i,j) := by rw [mul_right_comm, hz, one_mul]
          _ = _ := by rw [mul_right_comm, hz, one_mul]
      · rw [support (i,l) (i,j) (by simpa [Prod.ext_iff] using Ne.symm hj) (.inl rfl)]
        simp
    · by_cases hj : j = l
      · subst l
        rw [support (i,j) (k,j) (by simpa [Prod.ext_iff] using hi) (.inr rfl)]
        simp
      · have hf₁ : flip j = l := by fin_cases j <;> fin_cases l <;> simp_all [flip]
        have hf₂ : flip l = j := by fin_cases j <;> fin_cases l <;> simp_all [flip]
        rw [hf₁, hf₂]
  rw [h]
  exact hp.mul_mul_conjTranspose_same _

private def componentShape (label : Pair → Fin 4) : Prop :=
  (∃ c, ∀ x y, label x = label y → x ≠ y → label x = c) ∨
    (∀ x y, label x = label y → x.1 = y.1) ∨
    (∀ x y, label x = label y → x.2 = y.2) ∨
    (∀ x y, label x = label y → x ≠ y → x.1 ≠ y.1 ∧ x.2 ≠ y.2)

private instance (f : Pair → Fin 4) : Decidable (componentShape f) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private def labelsOf (a b c d : Fin 4) (q : Pair) : Fin 4 :=
  if q.1 = 0 then (if q.2 = 0 then a else b) else (if q.2 = 0 then c else d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem all_label_shapes :
    ∀ a b c d, componentShape (labelsOf a b c d) := by decide

private theorem component_shape (label : Pair → Fin 4) : componentShape label := by
  have h : labelsOf (label (0,0)) (label (0,1)) (label (1,0)) (label (1,1)) = label := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [labelsOf]
  rw [← h]
  exact all_label_shapes _ _ _ _

/-- A different pair of local phases may be used in every coherence
component. On two qubits this still preserves positivity under partial
transpose. The finite partition proof also covers isolated basis states. -/
theorem component_phase_ppt (R : CMatrix Pair Pair) (z : Pair → ℂ)
    (label : Pair → Fin 4) (hz : ∀ x, z x * star (z x) = 1)
    (hR : R.PosSemidef) (hp : (Classification.partialTranspose R).PosSemidef)
    (block : ∀ x y, label x ≠ label y → R x y = 0)
    (factors : ∀ c, ∃ a b : Fin 2 → ℂ,
      (∀ i, a i * star (a i) = 1) ∧ (∀ j, b j * star (b j) = 1) ∧
      ∀ q, label q = c → z q = a q.1 * b q.2) :
    (Classification.partialTranspose (phase z R)).PosSemidef := by
  have outPositive : (phase z R).PosSemidef := hR.mul_mul_conjTranspose_same _
  have outBlock (x y : Pair) (h : label x ≠ label y) : phase z R x y = 0 := by
    rw [phase_entry, block x y h, mul_zero, zero_mul]
  rcases component_shape label with ⟨c, active⟩ | first | second | corners
  · obtain ⟨a,b,ha,hb,factor⟩ := factors c
    have localUnit (x : Pair) : (a x.1 * b x.2) * star (a x.1 * b x.2) = 1 := by
      rw [star_mul', show (a x.1 * b x.2) * (star (a x.1) * star (b x.2)) =
        (a x.1 * star (a x.1)) * (b x.2 * star (b x.2)) by ring, ha, hb, one_mul]
    have eq : phase z R = phase (fun x => a x.1 * b x.2) R := by
      ext x y
      simp only [phase_entry]
      by_cases same : x = y
      · subst y
        calc
          _ = R x x := by rw [mul_right_comm, hz, one_mul]
          _ = _ := by rw [mul_right_comm, localUnit, one_mul]
      · by_cases labels : label x = label y
        · have hx := active x y labels same
          rw [factor x hx, factor y (labels.symm.trans hx)]
        · simp [block _ _ labels]
    rw [eq]
    exact local_phase_ppt a b R hp
  · have eq : Classification.partialTranspose (phase z R) = (phase z R)ᵀ := by
      ext ⟨i,j⟩ ⟨k,l⟩
      change phase z R (i,l) (k,j) = phase z R (k,l) (i,j)
      by_cases same : i = k
      · subst k
        rfl
      · rw [outBlock _ _ (fun h => same (first _ _ h)),
          outBlock _ _ (fun h => same (first _ _ h).symm)]
    rw [eq]
    exact outPositive.transpose
  · have eq : Classification.partialTranspose (phase z R) = phase z R := by
      ext ⟨i,j⟩ ⟨k,l⟩
      change phase z R (i,l) (k,j) = phase z R (i,j) (k,l)
      by_cases same : j = l
      · subst l
        rfl
      · rw [outBlock _ _ (fun h => same (second _ _ h).symm),
          outBlock _ _ (fun h => same (second _ _ h))]
    rw [eq]
    exact outPositive
  · apply parity_phase_ppt z R hz _ hp
    intro x y ne sides
    apply block x y
    intro h
    rcases sides with same | same
    · exact (corners x y h ne).1 same
    · exact (corners x y h ne).2 same

end SixBirdsQGGR.Mediation.ControlledPrefixReadout

#print axioms SixBirdsQGGR.Mediation.ControlledPrefixReadout.relative_entry_of_hidden
#print axioms SixBirdsQGGR.Mediation.ControlledPrefixReadout.relative_diagonal_columns
#print axioms SixBirdsQGGR.Mediation.ControlledPrefixReadout.local_phase_ppt
#print axioms SixBirdsQGGR.Mediation.ControlledPrefixReadout.parity_phase_ppt
#print axioms SixBirdsQGGR.Mediation.ControlledPrefixReadout.component_phase_ppt
