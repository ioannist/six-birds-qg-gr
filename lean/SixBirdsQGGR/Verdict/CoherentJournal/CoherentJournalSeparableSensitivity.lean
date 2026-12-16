import SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalMediatedZero

/-! Intrinsic sensitivity on every allowed separable input to the actual
coherent journal, with PPT stability under its weighted terminal operations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace SixBirdsQGGR.Verdict.CoherentJournal
open Matrix Process Mediation ProcessEmbedding ConcreteSemantics

theorem weightedTerminal_partialTranspose_positive
    (R : CMatrix Matter Matter) (hR : Classification.SeparableMatrix R)
    (w : Label → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (Classification.partialTranspose
      (∑ j : Label, w j • (branch j * R * (branch j)ᴴ))).PosSemidef := by
  obtain ⟨n,p,A,B,hp,_,rfl⟩ := hR
  rw [Classification.partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro j _
  rw [Classification.partialTranspose_smul, Matrix.mul_sum, Matrix.sum_mul,
    Classification.partialTranspose_sum]
  apply Matrix.PosSemidef.smul _ (hw j)
  apply Matrix.posSemidef_sum
  intro i _
  rw [Matrix.mul_smul, Matrix.smul_mul, Classification.partialTranspose_smul,
    branch, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Classification.partialTranspose_kronecker]
  exact (((A i).positive.mul_mul_conjTranspose_same _).kronecker
    ((B i).positive.mul_mul_conjTranspose_same _).transpose).smul (hp i)

private theorem matterChannel_ppt (R : CMatrix Matter Matter)
    (hsep : Classification.SeparableMatrix R) :
    (Classification.partialTranspose (matterChannel R)).PosSemidef := by
  simpa only [matterChannel, one_smul] using
    weightedTerminal_partialTranspose_positive _ hsep (fun _ => 1) (fun _ => zero_le_one)

private theorem zero_of_ppt_density (X : Density Matter)
    (hP : (Classification.partialTranspose X.matrix).PosSemidef) :
    negativity (Classification.partialTranspose X.matrix) = 0 := by
  have htr : (Classification.partialTranspose X.matrix).trace = 1 := X.trace_one
  rw [negativity_eq_sum_negative _ hP.isHermitian htr]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_left (neg_nonpos.mpr (hP.eigenvalues_nonneg i))

section Represented
variable (control : Density Qubit) (target : {v : Qubit → ℂ // Normalized v})
  (force : ForceSource) (spectral : SpectralSource) (temporal : TemporalSource)

local notation "JModel" => representedModel control target force spectral temporal

theorem journal_marginal_of_allowed (p : FrozenCarrier.Preparation (JModel).core)
    (hp : allowed JModel p) :
    (FrozenCarrier.nativeOutput (JModel).core p).marginalRight.matrix = matterChannel p.matter.matrix := by
  have hM : p.mediator = ready16 := hp.2.2.1
  change partialTraceRight ((nativeState alphabet16 nativeWord (p.matter.tensor p.mediator)).matrix) = _
  rw [hM, actual_native_journal16]
  exact marginal_relabel JModel labelLayout p.matter.matrix

theorem journal_zero_on_all_allowed_separable (p : FrozenCarrier.Preparation (JModel).core)
    (hp : allowed JModel p) (hsep : Classification.SeparableMatrix p.matter.matrix) :
    negativity (Classification.partialTranspose
      (FrozenCarrier.nativeOutput (JModel).core p).marginalRight.matrix) = 0 := by
  refine zero_of_ppt_density (FrozenCarrier.nativeOutput (JModel).core p).marginalRight ?_
  rw [journal_marginal_of_allowed control target force spectral temporal p hp]
  exact matterChannel_ppt p.matter.matrix hsep

end Represented

section NamedHybrid
variable (target : {v : Qubit → ℂ // Normalized v}) (spectral : SpectralSource)
  (temporal : TemporalSource) (p : HybridSpectralTest.EnvironmentalParameters) (sourceMass : ℝ)

local notation "HModel" => hybridModel target spectral temporal p sourceMass

include target temporal in
/-- Even permitting the optimizing separable preparation to depend on the
compatible mediated candidate cannot give a positive intrinsic signal floor
for this same original native word. -/
theorem named_hybrid_no_optimized_positive_intrinsic
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ B hybridRow, refinementFamily.Within m →
      ∃ q : FrozenCarrier.Preparation m.core, allowed m q ∧
        Classification.SeparableMatrix q.matter.matrix ∧
        δ ≤ negativity (Classification.partialTranspose
          (FrozenCarrier.nativeOutput m.core q).marginalRight.matrix) := by
  rintro ⟨δ,hδ,hfloor⟩
  obtain ⟨hcompat,hwithin,_⟩ := named_hybrid_mediated_zero
    target spectral temporal p sourceMass hnamed hPlanck hmB hspectral hPSD
  obtain ⟨q,hq,hsep,hδq⟩ := hfloor HModel hcompat hwithin
  have hz : negativity (Classification.partialTranspose
      (FrozenCarrier.nativeOutput (HModel).core q).marginalRight.matrix) = 0 :=
    journal_zero_on_all_allowed_separable Classification.mixedEnvironment target
      (HModel).force spectral temporal q hq hsep
  rw [hz] at hδq
  exact (not_le_of_gt hδ) hδq

end NamedHybrid

#print axioms weightedTerminal_partialTranspose_positive
#print axioms journal_marginal_of_allowed
#print axioms journal_zero_on_all_allowed_separable
#print axioms named_hybrid_no_optimized_positive_intrinsic
end SixBirdsQGGR.Verdict.CoherentJournal
