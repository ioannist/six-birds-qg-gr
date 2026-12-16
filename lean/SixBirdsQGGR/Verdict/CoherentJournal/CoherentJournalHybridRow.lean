import SixBirdsQGGR.Verdict.CoherentJournal.CoherentJournalAdmission

/-! The original hybrid row on the same native journal, with an explicit
normalized Newton source and a supplied named spectral source law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

namespace SixBirdsQGGR.Verdict.CoherentJournal
open Matrix Process Mediation ProcessEmbedding ConcreteSemantics

private theorem product_channel_ppt (A B : Density Bit) :
    (Classification.partialTranspose (matterChannel (A.matrix ⊗ₖ B.matrix))).PosSemidef := by
  rw [matterChannel, Classification.partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro j _
  rw [branch, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Classification.partialTranspose_kronecker]
  exact (A.positive.mul_mul_conjTranspose_same _).kronecker
    (B.positive.mul_mul_conjTranspose_same _).transpose

private theorem zero_negativity_of_trace_one_positive (P : CMatrix Matter Matter)
    (hP : P.PosSemidef) (htrace : P.trace = 1) : negativity P = 0 := by
  rw [negativity_eq_sum_negative P hP.isHermitian htrace]
  apply Finset.sum_eq_zero
  intro i _
  exact max_eq_left (neg_nonpos.mpr (hP.eigenvalues_nonneg i))

section Point
variable (control : Density Qubit) (target : {v : Qubit → ℂ // Normalized v})
  (force : ForceSource) (spectral : SpectralSource) (temporal : TemporalSource)

local notation "JModel" => representedModel control target force spectral temporal

theorem journal_point_marginal :
    (FrozenCarrier.nativeOutput (JModel).core (JModel).point).marginalRight.matrix =
      matterChannel ((Density.basis (0 : Bit)).matrix ⊗ₖ (Density.basis (0 : Bit)).matrix) := by
  change partialTraceRight ((nativeState alphabet16 nativeWord
    ((Density.basis ((0,0) : Matter)).tensor ready16)).matrix) = _
  rw [actual_native_journal16]
  change partialTraceRight (relabel JModel labelLayout (journalOutput (Density.basis (0,0)).matrix)) = _
  rw [marginal_relabel]
  apply congrArg matterChannel
  change (Density.basis ((0,0) : Matter)).matrix =
    (Density.basis (0 : Bit)).matrix ⊗ₖ (Density.basis (0 : Bit)).matrix
  simp only [Density.basis_matrix, Matrix.single_kronecker_single, one_mul]

private theorem trace_partial_transpose (R : CMatrix Matter Matter) :
    (Classification.partialTranspose R).trace = R.trace := by
  rfl

theorem journal_point_negativity : entanglementSignal JModel = 0 := by
  change negativity (Classification.partialTranspose
    (FrozenCarrier.nativeOutput (JModel).core (JModel).point).marginalRight.matrix) = 0
  apply zero_negativity_of_trace_one_positive
  · rw [journal_point_marginal control target force spectral temporal]
    exact product_channel_ppt (Density.basis 0) (Density.basis 0)
  · rw [trace_partial_transpose]
    exact (FrozenCarrier.nativeOutput (JModel).core (JModel).point).marginalRight.trace_one

end Point

def hybridRow : Row := ⟨.pos,.unresolved,.neg,.unknown,.pos,.gpt⟩

def calibratedNewton (g testMass sourceMass length : ℝ) : ForceSource :=
  ⟨g,testMass,sourceMass,length,fun r => -(g*testMass*sourceMass)/r,
    g*testMass*sourceMass/length^2⟩

theorem calibratedNewton_law {g testMass sourceMass length : ℝ}
    (hg : 0 < g) (hm : 0 < testMass) (hs : 0 < sourceMass) (hl : 0 < length) :
    NewtonSourceLaw (calibratedNewton g testMass sourceMass length) := by
  refine ⟨hg.le,hm,hs,hl,div_pos (mul_pos (mul_pos hg hm) hs) (sq_pos_of_pos hl),?_⟩
  intro r _
  change -(g*testMass*sourceMass)/r = -g*testMass*sourceMass/r
  rw [neg_mul, neg_mul]

private theorem calibratedNewton_derivative {g testMass sourceMass length : ℝ} (hl : 0 < length) :
    HasDerivAt (calibratedNewton g testMass sourceMass length).potential
      (calibratedNewton g testMass sourceMass length).forceUnit length := by
  simpa [calibratedNewton, id] using
    (hasDerivAt_const length (-(g*testMass*sourceMass))).div (hasDerivAt_id length) hl.ne'

section NamedSource
variable (target : {v : Qubit → ℂ // Normalized v}) (spectral : SpectralSource)
  (temporal : TemporalSource) (p : HybridSpectralTest.EnvironmentalParameters)
  (sourceMass : ℝ)

def hybridModel : Model :=
  representedModel Classification.mixedEnvironment target
    (calibratedNewton (1/p.mp^2) spectral.mass sourceMass spectral.length) spectral temporal

local notation "HModel" => hybridModel target spectral temporal p sourceMass

theorem conditional_hybrid_compatibility
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency) :
    HModel ∈ B hybridRow := by
  have hg : 0 < 1 / p.mp^2 := div_pos zero_lt_one (sq_pos_of_pos hPlanck)
  have hmA := hspectral.1
  have hL := hspectral.2.1
  have hNewton := calibratedNewton_law hg hmA hmB hL
  have hGen : GeneratorLaw HModel :=
    journal_generator_law _ _ _ _ _ hg
  have hForce : forceSignal HModel = 1 := by
    let f := calibratedNewton (1/p.mp^2) spectral.mass sourceMass spectral.length
    change |deriv f.potential spectral.length|/f.forceUnit = 1
    rw [(calibratedNewton_derivative hL).deriv, abs_of_pos hNewton.2.2.2.2.1,
      div_self hNewton.2.2.2.2.1.ne']
  have hGIE : entanglementSignal HModel = 0 := journal_point_negativity _ _ _ _ _
  refine ⟨journal_admitted _ _ _ _ _ hybridRow, ⟨⟨trivial,?_⟩, hNewton, hGen, ?_, ?_⟩,
    ?_, ?_,trivial,?_⟩
  · intro h
    cases h
  · intro h
    exact (h rfl).elim
  · intro _
    refine ⟨hspectral,rfl,rfl,?_⟩
    change (match spectral.source with
      | .original q | .einstein q => 1/p.mp^2 = 1/q.mp^2
      | .environmental q => 1/p.mp^2 = 1/q.mp^2
      | .otherNoise => True)
    rw [hnamed]
  · change (1/40 : ℝ) + 1/1000 < forceSignal HModel
    rw [hForce]
    norm_num
  · change entanglementSignal HModel + 1/1000 ≤ (1/100 : ℝ)
    rw [hGIE]
    norm_num
  · change HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < predictedPSD spectral HybridSpectralTest.testedFrequency
    have hBand : HybridSpectralTest.testedFrequency ∈ Set.Icc (90 : ℝ) 110 := by
      norm_num [HybridSpectralTest.testedFrequency]
    have audit := hspectral.2.2.2.2.2.2 _ hBand
    rw [audit.2.2.2.2.2.2.1]
    exact hPSD

include target temporal in
theorem conditional_hybrid_supports_both_shadows
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency) :
    Label.shadowG ∈ V hybridRow ∧ Label.shadowQ ∈ V hybridRow := by
  have hm := conditional_hybrid_compatibility target spectral temporal p sourceMass
    hnamed hPlanck hmB hspectral hPSD
  have hshadows := mixed_control_journal_shadow_predicates target (HModel).force spectral temporal
  exact ⟨⟨HModel,hm,hshadows.2⟩,⟨HModel,hm,hshadows.1⟩⟩

include target temporal in
theorem conditional_hybrid_no_conclusive_label
    (hnamed : spectral.source = .environmental p) (hPlanck : 0 < p.mp)
    (hmB : 0 < sourceMass) (hspectral : SpectralLaw spectral)
    (hPSD : HybridSpectralTest.psdThreshold + HybridSpectralTest.relativeMargin *
      HybridSpectralTest.psdThreshold < namedPSD spectral HybridSpectralTest.testedFrequency)
    (label : Verdict.Label) : semantics.report hybridRow ≠ .conclusive label := by
  obtain ⟨hG,hQ⟩ := conditional_hybrid_supports_both_shadows target spectral temporal p
    sourceMass hnamed hPlanck hmB hspectral hPSD
  intro h
  have hunique := ((semantics.report_eq_iff hybridRow _).mp h).2.2.2.1
  have hg := (hunique .shadowG).mp hG
  have hq := (hunique .shadowQ).mp hQ
  exact (by decide : Verdict.Label.shadowG ≠ Verdict.Label.shadowQ) (hg.trans hq.symm)

#print axioms journal_point_marginal
#print axioms journal_point_negativity
#print axioms calibratedNewton_law
#print axioms conditional_hybrid_compatibility
#print axioms conditional_hybrid_supports_both_shadows
#print axioms conditional_hybrid_no_conclusive_label

end NamedSource
end SixBirdsQGGR.Verdict.CoherentJournal
