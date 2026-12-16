import SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalShadows

/-! Original admission and generator clauses for the
same represented journal. The calibrated force and spectral laws are separate. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace SixBirdsQGGR.Verdict.CoherentJournal
open Matrix Process Mediation ProcessEmbedding ConcreteSemantics

private theorem projector_legal (i : Fin 16) :
    let E : CMatrix (Matter × Fin 16) (Matter × Fin 16) :=
      Matrix.diagonal (fun p => if p.2 = i then 1 else 0)
    E.PosSemidef ∧ (1 - E).PosSemidef := by
  dsimp
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro p
    change 0 ≤ (if p.2 = i then 1 else 0 : ℂ)
    split_ifs <;> norm_num
  · rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro p
    change 0 ≤ (1 : ℂ) - (if p.2 = i then 1 else 0)
    split_ifs <;> norm_num

section JournalModel
variable (control : Density Qubit) (target : {v : Qubit → ℂ // Normalized v})
  (force : ForceSource) (spectral : SpectralSource) (temporal : TemporalSource)

local notation "JModel" => representedModel control target force spectral temporal

theorem journal_admitted (row : Row) : admitted row JModel := by
  refine ⟨trivial, ?_, ?_, ?_⟩
  · simp [allowed, selected, allowedMediator, representedModel, core16]
  · intro c X hX a b
    exact StarSubalgebra.mem_top
  · intro q hq
    change q ∈ List.ofFn (fun n : Fin 16 => Query.native
      (Matrix.diagonal fun p : Matter × Fin 16 => if p.2 = n then 1 else 0)) at hq
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hq
    exact projector_legal i

theorem journal_generator_law (hG : 0 < force.coupling) : GeneratorLaw JModel := by
  intro i
  let U := alphabet16.operation i
  change (QuantumSixStateGenerators.unitaryGenerator U).IsHermitian ∧
    0 ≤ force.coupling⁻¹ ∧
    (true = true → U = NormedSpace.exp
      ((-Complex.I * ((force.coupling : ℂ) * (↑(force.coupling⁻¹) : ℂ))) •
        QuantumSixStateGenerators.unitaryGenerator U)) ∧ _
  refine ⟨QuantumSixStateGenerators.unitaryGenerator_hermitian U,
    inv_nonneg.mpr hG.le, ?_, ?_⟩
  · intro _
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hG.ne', Complex.ofReal_one, mul_one]
    exact (QuantumSixStateGenerators.unitaryGenerator_exp U (alphabet16.unitary i)).symm
  · intro h
    change true = false at h
    cases h

#print axioms journal_admitted
#print axioms journal_generator_law

end JournalModel
end SixBirdsQGGR.Verdict.CoherentJournal
