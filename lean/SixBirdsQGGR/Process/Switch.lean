import SixBirdsQGGR.Foundation.Quantum

/-! The represented six-qubit switch family. The tensor order is
`A_I, A_O, B_I, B_O, F_t, F_c`, with ordinary (unnormalized) process trace 4.
The target is an arbitrary normalized complex qubit ket; the control is an
independently chosen density matrix, including zero-weight boundary states.
No independent operational-cone recognition is asserted here. -/

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process

abbrev Qubit := Fin 2
abbrev Wire := Qubit × Qubit × Qubit × Qubit × Qubit × Qubit

/-- A→B and B→A branches, including their orthogonal final-control flags.
The two unnormalized identity wires each have squared norm two. -/
def gamma (ψ : Qubit → ℂ) : CMatrix Wire Qubit := fun i c =>
  if c = 0 then
    if i.2.2.2.2.2 = 0 ∧ i.2.1 = i.2.2.1 ∧ i.2.2.2.1 = i.2.2.2.2.1
    then ψ i.1 else 0
  else
    if i.2.2.2.2.2 = 1 ∧ i.2.2.2.1 = i.1 ∧ i.2.1 = i.2.2.2.2.1
    then ψ i.2.2.1 else 0

/-- Ordinary ket normalization, with no reality restriction on amplitudes. -/
def Normalized (ψ : Qubit → ℂ) : Prop := ∑ a, star (ψ a) * ψ a = 1

/-- The actual family matrix; positivity is proved below, not assumed here. -/
def switch (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) : CMatrix Wire Wire :=
  gamma ψ * ρ * (gamma ψ).conjTranspose

/-- The two branch columns have Gram matrix 4I for every normalized target. -/
theorem gamma_gram (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    (gamma ψ).conjTranspose * gamma ψ = (4 : ℂ) • (1 : CMatrix Qubit Qubit) := by
  have hn : star (ψ 0) * ψ 0 + star (ψ 1) * ψ 1 = 1 := by
    simpa [Normalized, Fin.sum_univ_two] using hψ
  simp only [← starRingEnd_apply] at hn
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, gamma,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    linear_combination 4 * hn

theorem switch_positive (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    (switch ψ ρ.matrix).PosSemidef :=
  ρ.positive.mul_mul_conjTranspose_same (gamma ψ)

theorem switch_trace (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    Matrix.trace (switch ψ ρ.matrix) = 4 := by
  rw [switch, Matrix.trace_mul_cycle, gamma_gram ψ hψ, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, ρ.trace_one]
  norm_num

/-- Compression recovers the full control matrix, including its coherence.
The factor 16 is the square of the branch Gram scale 4. -/
theorem switch_compression (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : CMatrix Qubit Qubit) :
    (gamma ψ).conjTranspose * switch ψ ρ * gamma ψ = (16 : ℂ) • ρ := by
  simp only [switch, ← Matrix.mul_assoc]
  rw [gamma_gram ψ hψ, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    gamma_gram ψ hψ, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  norm_num

theorem switch_injective (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    Function.Injective (switch ψ) := by
  intro ρ σ h
  have he := congrArg (fun W => (gamma ψ).conjTranspose * W * gamma ψ) h
  dsimp only at he
  rw [switch_compression ψ hψ, switch_compression ψ hψ] at he
  exact (smul_right_injective _ (by norm_num : (16 : ℂ) ≠ 0)) he


/-- Branch amplitude on its own final-control sector. -/
def amplitude (ψ : Qubit → ℂ) (i : Wire) : ℂ := gamma ψ i i.2.2.2.2.2

theorem gamma_flag (ψ : Qubit → ℂ) (i : Wire) (c : Qubit) :
    gamma ψ i c = if i.2.2.2.2.2 = c then amplitude ψ i else 0 := by
  rcases i with ⟨ai, ao, bi, bo, ft, fc⟩
  fin_cases fc <;> fin_cases c <;> simp [gamma, amplitude]

/-- Full complex entry formula, including off-diagonal control coherences. -/
theorem switch_entry (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) (i j : Wire) :
    switch ψ ρ i j =
      amplitude ψ i * ρ i.2.2.2.2.2 j.2.2.2.2.2 * star (amplitude ψ j) := by
  rcases j with ⟨ai, ao, bi, bo, ft, fc⟩
  fin_cases fc <;>
    simp [switch, Matrix.mul_apply, Matrix.conjTranspose_apply, gamma_flag, ite_mul]

/-- Erase coherences between the two final-control flags, retaining all lab
and final-target coordinates. -/
def dephase (W : CMatrix Wire Wire) : CMatrix Wire Wire := fun i j =>
  if i.2.2.2.2.2 = j.2.2.2.2.2 then W i j else 0

/-- The control-space operation corresponding to physical flag dephasing. -/
def diagonalControl (ρ : CMatrix Qubit Qubit) : CMatrix Qubit Qubit :=
  Matrix.diagonal (fun c => ρ c c)

theorem dephase_switch (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    dephase (switch ψ ρ) = switch ψ (diagonalControl ρ) := by
  ext i j
  simp only [dephase, switch_entry, diagonalControl, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · simp

theorem dephase_idempotent (W : CMatrix Wire Wire) : dephase (dephase W) = dephase W := by
  ext i j
  by_cases h : i.2.2.2.2.2 = j.2.2.2.2.2 <;> simp [dephase, h]

abbrev Lab := Qubit × Qubit × Qubit × Qubit

/-- Forget both final systems, with the ordinary partial trace. -/
def discardFinal (W : CMatrix Wire Wire) : CMatrix Lab Lab := fun i j =>
  ∑ t : Qubit, ∑ c : Qubit,
    W (i.1, i.2.1, i.2.2.1, i.2.2.2, t, c)
      (j.1, j.2.1, j.2.2.1, j.2.2.2, t, c)

/-- Final-control coherence is invisible after the final observer is traced.
This is a matrix identity, with no positivity or normalization premises. -/
theorem discardFinal_dephase (W : CMatrix Wire Wire) :
    discardFinal (dephase W) = discardFinal W := by
  ext i j
  simp [discardFinal, dephase]

theorem discardFinal_switch_diagonal (ψ : Qubit → ℂ) (ρ : CMatrix Qubit Qubit) :
    discardFinal (switch ψ ρ) = discardFinal (switch ψ (diagonalControl ρ)) := by
  rw [← dephase_switch, discardFinal_dephase]

/-- Dephasing maps every control density to another actual density, including
boundary densities. No positive-weight assumption is used. -/
def diagonalDensity (ρ : Density Qubit) : Density Qubit where
  matrix := diagonalControl ρ.matrix
  positive := Matrix.PosSemidef.diagonal (fun _ => ρ.positive.diag_nonneg)
  trace_one := by simpa [diagonalControl, Matrix.trace] using ρ.trace_one

theorem dephase_switch_positive (ψ : Qubit → ℂ) (ρ : Density Qubit) :
    (dephase (switch ψ ρ.matrix)).PosSemidef := by
  rw [dephase_switch]
  exact switch_positive ψ (diagonalDensity ρ)

theorem dephase_switch_trace (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    Matrix.trace (dephase (switch ψ ρ.matrix)) = 4 := by
  rw [dephase_switch]
  exact switch_trace ψ hψ (diagonalDensity ρ)

/-- Scaling the raw process encoding by 1/2 gives a genuine isometry. -/
def encoding (ψ : Qubit → ℂ) : CMatrix Wire Qubit := (1 / 2 : ℂ) • gamma ψ

theorem encoding_isometry (ψ : Qubit → ℂ) (hψ : Normalized ψ) :
    IsEncoding (encoding ψ) := by
  unfold IsEncoding encoding
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, gamma_gram ψ hψ]
  simp [smul_smul]
  norm_num

/-- The normalized process is an actual density, distinct from trace-four W. -/
def encodedDensity (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) : Density Wire :=
  ρ.encode (encoding ψ) (encoding_isometry ψ hψ)

theorem encodedDensity_matrix (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit) :
    (encodedDensity ψ hψ ρ).matrix = (1 / 4 : ℂ) • switch ψ ρ.matrix := by
  simp only [encodedDensity, Density.encode, encoding, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num [switch]

end SixBirdsQGGR.Process
