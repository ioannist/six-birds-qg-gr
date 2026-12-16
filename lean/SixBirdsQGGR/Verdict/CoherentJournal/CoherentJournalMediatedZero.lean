import SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalHybridRow

/-! The actual native journal uses nonlocal matter–mediator generators even
though the original hybrid point yields zero intrinsic matter entanglement. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder Matrix.Norms.Operator
open Matrix SixBirdsQGGR Process Mediation
open SixBirdsQGGR.Verdict.ConcreteSemantics

namespace SixBirdsQGGR.Verdict.CoherentJournal

private theorem ready_entry (b a : Bit) (i : Fin 4) :
    localGate (b,i) (a,3) = localRoot i b a := by
  unfold localGate
  exact (@Subtype.property (CMatrix (Bit × Fin 4) (Bit × Fin 4))
    (fun U => IsEncoding U ∧ ∀ (r : Bit × Fin 4) (j : Bit),
      U r (j,3) = localRoot r.2 r.1 j) _).2 (b,i) a

section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
private def liftLeft : CMatrix I I →ₐ[ℂ] CMatrix (I × J) (I × J) where
  toFun A := A ⊗ₖ (1 : CMatrix J J)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    simpa using Matrix.mul_kronecker_mul A B (1 : CMatrix J J) 1
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]

private def liftRight : CMatrix J J →ₐ[ℂ] CMatrix (I × J) (I × J) where
  toFun B := (1 : CMatrix I I) ⊗ₖ B
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    simpa using Matrix.mul_kronecker_mul (1 : CMatrix I I) 1 A B
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.kronecker_smul, Matrix.one_kronecker_one]

private theorem exp_product (A : CMatrix I I) (B : CMatrix J J) :
    NormedSpace.exp (A ⊗ₖ (1 : CMatrix J J) + (1 : CMatrix I I) ⊗ₖ B) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B := by
  have h : Commute (A ⊗ₖ (1 : CMatrix J J)) ((1 : CMatrix I I) ⊗ₖ B) := by
    show _ * _ = _ * _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp
  rw [Matrix.exp_add_of_commute _ _ h]
  change NormedSpace.exp (liftLeft A) * NormedSpace.exp (liftRight B) = _
  let L : CMatrix I I →ₐ[ℂ] CMatrix (I × J) (I × J) := liftLeft
  let R : CMatrix J J →ₐ[ℂ] CMatrix (I × J) (I × J) := liftRight
  have hl := NormedSpace.map_exp L.toRingHom L.toLinearMap.continuous_of_finiteDimensional A
  have hr := NormedSpace.map_exp R.toRingHom R.toLinearMap.continuous_of_finiteDimensional B
  change NormedSpace.exp (L.toRingHom A) * NormedSpace.exp (R.toRingHom B) = _
  rw [← hl, ← hr]
  change (NormedSpace.exp A ⊗ₖ (1 : CMatrix J J)) *
    ((1 : CMatrix I I) ⊗ₖ NormedSpace.exp B) = _
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]
end
private def slotMass (r : Fin 4) (a : Bit) : ℂ :=
  ∑ b : Bit, star (localGate (b,r) (a,3)) * localGate (b,r) (a,3)

private theorem slotMass_effect (r : Fin 4) (a : Bit) : slotMass r a = effect r a a := by
  have gram := InstrumentEnvironment.root_gram (effect r) (effect_posDef r).posSemidef
  unfold slotMass
  simp only [ready_entry]
  exact congrArg (fun X : Local => X a a) gram

private theorem slotMass_total (a : Bit) : ∑ r, slotMass r a = 1 := by
  simp only [slotMass_effect, ← Matrix.sum_apply, effect_sum, Matrix.one_apply_eq]

private theorem localGate_nonproduct :
    ¬ ∃ (A : Local) (B : CMatrix (Fin 4) (Fin 4)), localGate = A ⊗ₖ B := by
  rintro ⟨A, B, he⟩
  let q (a : Bit) : ℂ := ∑ b : Bit, star (A b a) * A b a
  let p (r : Fin 4) : ℂ := star (B r 3) * B r 3
  have sep (r : Fin 4) (a : Bit) : slotMass r a = q a * p r := by
    unfold slotMass q p
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [he, Matrix.kronecker_apply, StarMul.star_mul]
    ring
  have total (a : Bit) : q a * (∑ r, p r) = 1 := by
    rw [Finset.mul_sum]
    simpa only [sep] using slotMass_total a
  have hp : (∑ r, p r) ≠ 0 := by
    intro hz
    simpa [hz] using total 0
  have hq : q 0 = q 1 := mul_right_cancel₀ hp ((total 0).trans (total 1).symm)
  have h3 : effect 3 0 0 = effect 3 1 1 := by
    rw [← slotMass_effect, ← slotMass_effect, sep, sep, hq]
  change (((1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • z)) : Local) 0 0 =
    (((1 / 4 : ℝ) • (1 + (1 / 32 : ℝ) • z)) : Local) 1 1 at h3
  norm_num [z, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Complex.real_smul, smul_eq_mul] at h3

private theorem alphabet_nonproduct (i : Bit) :
    ¬ ∃ (A : Local) (G : CMatrix (Fin 16) (Fin 16)), alphabet16.operation i = A ⊗ₖ G := by
  rintro ⟨A, G, he⟩
  apply localGate_nonproduct
  fin_cases i
  · let index (r : Fin 4) := labelLayout.symm (r,0)
    refine ⟨A, fun a b => G (index a) (index b), ?_⟩
    ext ⟨a,j⟩ ⟨b,k⟩
    have entry := congrArg (fun M : CMatrix (Bit × Fin 16) (Bit × Fin 16) =>
      M (a,index j) (b,index k)) he
    change (nativeAlphabet.operation 0) (a,labelLayout (index j)) (b,labelLayout (index k)) =
      A a b * G (index j) (index k) at entry
    simp only [index, Equiv.apply_symm_apply] at entry
    change localGate (a,j) (b,k) * (1 : CMatrix (Fin 4) (Fin 4)) 0 0 =
      _ at entry
    simpa only [Matrix.one_apply_eq, mul_one, Matrix.kronecker_apply] using entry
  · let index (r : Fin 4) := labelLayout.symm (0,r)
    refine ⟨A, fun a b => G (index a) (index b), ?_⟩
    ext ⟨a,j⟩ ⟨b,k⟩
    have entry := congrArg (fun M : CMatrix (Bit × Fin 16) (Bit × Fin 16) =>
      M (a,index j) (b,index k)) he
    change (nativeAlphabet.operation 1) (a,labelLayout (index j)) (b,labelLayout (index k)) =
      A a b * G (index j) (index k) at entry
    simp only [index, Equiv.apply_symm_apply] at entry
    change localGate (a,j) (b,k) * (1 : CMatrix (Fin 4) (Fin 4)) 0 0 =
      _ at entry
    simpa only [Matrix.one_apply_eq, mul_one, Matrix.kronecker_apply] using entry

section Journal
variable (control : Density Qubit) (target : {v : Qubit → ℂ // Normalized v})
  (force : ForceSource) (spectral : SpectralSource) (temporal : TemporalSource)

local notation "JModel" => representedModel control target force spectral temporal

theorem journal_nonlocal_generator (i : Fin (JModel).core.primitiveCount) :
    NonlocalGenerator JModel i := by
  change ¬ ∃ (A : Local) (B : CMatrix (Fin 16) (Fin 16)),
    QuantumSixStateGenerators.unitaryGenerator (alphabet16.operation i) =
      A ⊗ₖ (1 : CMatrix (Fin 16) (Fin 16)) + (1 : Local) ⊗ₖ B
  rintro ⟨A, B, hadd⟩
  apply alphabet_nonproduct i
  refine ⟨NormedSpace.exp ((-Complex.I) • A), NormedSpace.exp ((-Complex.I) • B), ?_⟩
  rw [← QuantumSixStateGenerators.unitaryGenerator_exp _ (alphabet16.unitary i), hadd,
    smul_add, ← Matrix.smul_kronecker, ← Matrix.kronecker_smul, exp_product]

theorem journal_mediated_design : MediatedDesign JModel :=
  ⟨rfl,
    ⟨(0 : Bit), rfl, rfl, journal_nonlocal_generator control target force spectral temporal (0 : Bit)⟩,
    ⟨(1 : Bit), rfl, rfl, journal_nonlocal_generator control target force spectral temporal (1 : Bit)⟩⟩

theorem journal_within_refinement : refinementFamily.Within JModel := by
  refine ⟨journal_mediated_design control target force spectral temporal, ?_⟩
  change 16 + 2 + nativeWord.length + 0 + 0 + (List.ofFn fun i : Fin 16 =>
    Query.native (Matrix.diagonal fun p : Matter × Fin 16 => if p.2 = i then 1 else 0)).length ≤ horizon
  simp [nativeWord, horizon]

end Journal

section NamedHybrid
variable (target : {v : Qubit → ℂ // Normalized v}) (spectral : SpectralSource)
  (temporal : TemporalSource) (p : HybridSpectralTest.EnvironmentalParameters) (sourceMass : ℝ)

local notation "HModel" => hybridModel target spectral temporal p sourceMass

/-- The same named compatible journal belongs to the actual mediated
refinement class, even with zero intrinsic entanglement at its tested point. -/
theorem named_hybrid_mediated_zero
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency) :
    HModel ∈ B hybridRow ∧ refinementFamily.Within HModel ∧ entanglementSignal HModel = 0 := by
  exact ⟨conditional_hybrid_compatibility target spectral temporal p sourceMass hnamed
    hPlanck hmB hspectral hPSD, journal_within_refinement _ _ _ _ _, journal_point_negativity _ _ _ _ _⟩

include target temporal in
/-- No positive intrinsic-entanglement floor covers all compatible
mediated refinements of this row when its declared source inputs hold. -/
theorem named_hybrid_no_uniform_positive_intrinsic
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ B hybridRow,
      refinementFamily.Within m → δ ≤ entanglementSignal m := by
  rintro ⟨δ, hδ, floor⟩
  obtain ⟨hcompat, hwithin, hzero⟩ := named_hybrid_mediated_zero
    target spectral temporal p sourceMass hnamed hPlanck hmB hspectral hPSD
  have bound := floor HModel hcompat hwithin
  rw [hzero] at bound
  exact (not_le_of_gt hδ) bound

end NamedHybrid

#print axioms journal_nonlocal_generator
#print axioms journal_mediated_design
#print axioms journal_within_refinement
#print axioms named_hybrid_mediated_zero
#print axioms named_hybrid_no_uniform_positive_intrinsic
end SixBirdsQGGR.Verdict.CoherentJournal
