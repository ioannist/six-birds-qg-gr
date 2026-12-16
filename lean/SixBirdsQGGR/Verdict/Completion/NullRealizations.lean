import SixBirdsQGGR.Verdict.Completion.NullLaw
import SixBirdsQGGR.Verdict.Instances

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 650000
set_option maxRecDepth 2000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.Completion.NullTest
open Process Mediation Packages ConcreteSemantics FixedMediatorWords RowWitnesses


/-! Each spectral and optional direct choice reuses one two-level
identity carrier. For an already entangled initial state we use
an original positive witness as a source of a density matrix.
No positive reading is stipulated by the constructor. -/

def slot (k : Mechanism) : Option FrozenCarrier.DirectPrimitive :=
  if k = .direct then some RowTransports.idDirect else none

def spec (t : Tri) : SpectralSource :=
  if t = .pos then OriginalNoiseAlternative.Noise.spectral else OriginalNullWitness.spectral

def idle (k : Mechanism) (t : Tri) (rho : Density Classification.Path) : Model where
  core := {OriginalNullWitness.core with direct := slot k, background := .quantum}
  point := ⟨rho,OriginalNullWitness.halfMediator,Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩
  domain := ⟨none,none,none,false⟩
  referenceMediator := OriginalNullWitness.halfMediator
  temporal := OriginalNullWitness.temporal
  temporalWord := []
  force := OriginalNullWitness.force
  spectral := spec t
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator _ := OriginalNullWitness.generatorMatrix
  gravityCode _ := true
  duration _ := 1
  contextCount := 0
  contexts := Fin.elim0
  menu := []
  capacity := 1

theorem idle_matrix (k : Mechanism) (t : Tri) (rho : Density Classification.Path) :
    fullNativeCircuit (idle k t rho) = 1 := by
  let T := OriginalNullWitness.core
  change ProcessEmbedding.circuit OriginalNullWitness.alphabet T.word *
    (match slot k with
    | none => (1 : CMatrix (Classification.Path × Fin 2) (Classification.Path × Fin 2))
    | some D => D.operation ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))) = 1
  rw [OriginalNullWitness.native_circuit_identity]
  unfold slot
  split <;> simp only [Matrix.one_mul, RowTransports.idDirect, Matrix.one_kronecker_one]

theorem idle_null (k : Mechanism) (t : Tri) (rho : Density Classification.Path) :
    NullDescription (idle k t rho) := by
  refine ⟨rfl,⟨1,1,1,by simp [IsEncoding],by simp [IsEncoding],by simp [IsEncoding],?_⟩,
    OriginalNullWitness.actual_null_description.2.2⟩
  rw [idle_matrix,Matrix.one_kronecker_one,Matrix.one_kronecker_one]

theorem idle_matter (k : Mechanism) (t : Tri) (rho : Density Classification.Path) :
    (FrozenCarrier.nativeOutput (idle k t rho).core
      (idle k t rho).point).marginalRight.matrix = rho.matrix := by
  let m := idle k t rho
  have ht := nativeMatterChannel_density_return m m.point.matter
  change nativeMatterChannel m m.point.matter.matrix =
    (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix at ht
  change (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix = m.point.matter.matrix
  rw [← ht,nativeMatterChannel,SectorGramComparator.nativeChannel,idle_matrix]
  simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  ext i j
  change (∑ k, m.point.matter.matrix i j * m.point.mediator.matrix k k) = _
  rw [← Finset.mul_sum, show ∑ k, m.point.mediator.matrix k k = 1 from m.point.mediator.trace_one,
    mul_one]

theorem idle_force (k : Mechanism) (t : Tri) (rho : Density Classification.Path) :
    forceSignal (idle k t rho) = 0 := OriginalNullWitness.force_signal_zero

theorem idle_spectral (k : Mechanism) (t : Tri) (rho : Density Classification.Path) :
    SpectralLaw (idle k t rho).spectral ∧ HybridCouplingLaw (idle k t rho) ∧
    thresholdCompatible t
      (predictedPSD (idle k t rho).spectral HybridSpectralTest.testedFrequency)
      HybridSpectralTest.psdThreshold
      (HybridSpectralTest.relativeMargin * HybridSpectralTest.psdThreshold) := by
  cases t with
  | pos =>
    exact ⟨OriginalNoiseAlternative.Noise.actual_spectral_law, ⟨rfl,rfl,trivial⟩,
      OriginalNoiseAlternative.Noise.actual_CQ_positive⟩
  | neg =>
    exact ⟨OriginalNullWitness.actual_spectral_law, ⟨rfl,rfl,trivial⟩,
      (OriginalNullWitness.actual_observation .gpt).2.2.2⟩
  | unknown => exact ⟨OriginalNullWitness.actual_spectral_law, ⟨rfl,rfl,trivial⟩, trivial⟩

theorem idle_compatible (r : Row) (rho : Density Classification.Path)
    (hf : r.med ≠ .pos) (ho : r.order ≠ .pos)
    (hseq : r.mechanism = .seqAGBG → Classification.SeparableMatrix rho.matrix)
    (hk : temporalKnown r → rho = OriginalNullWitness.matter)
    (hg : thresholdCompatible r.gie
      (negativity (Classification.partialTranspose rho.matrix)) (1/100) (1/1000)) :
    idle r.mechanism r.hybrid rho ∈ B r := by
  have hy := idle_spectral r.mechanism r.hybrid rho
  refine (compatible_return _ _).mpr ⟨?_,⟨⟨?_,hseq⟩,OriginalNullWitness.actual_newton_law,
    OriginalNullWitness.actual_generator_law,?_,fun _ => ⟨hy.1,hy.2.1⟩⟩,?_,?_,?_,hy.2.2⟩
  · exact ⟨trivial,⟨trivial,trivial,trivial,trivial, by simp [idle]⟩,
      OriginalNullWitness.operational_closure,fun _ h => (List.not_mem_nil h).elim⟩
  · cases r.mechanism with
    | direct => exact ⟨RowTransports.idDirect,rfl⟩
    | seqAGBG => rfl
    | unresolved => trivial
  · intro h
    rw [hk h]
    exact ⟨OriginalNullWitness.actual_zych_law,OriginalNullWitness.shared_temporal_attachment,
      OriginalNullWitness.actual_point_separable⟩
  · rw [idle_force]
    cases he : r.med with
    | pos => exact (hf he).elim
    | neg => change (0 : ℝ) + 1/1000 ≤ 1/40; norm_num
    | unknown => trivial
  · rw [entanglementSignal,idle_matter]
    exact hg
  · cases he : r.order with
    | pos => exact (ho he).elim
    | unknown => trivial
    | neg =>
      rw [hk (by unfold temporalKnown; rw [he]; decide)]
      exact OriginalNullWitness.actual_temporal_negative

theorem idle_default (r : Row) (hf : r.med ≠ .pos) (ho : r.order ≠ .pos)
    (hg : r.gie ≠ .pos) : idle r.mechanism r.hybrid OriginalNullWitness.matter ∈ B r := by
  refine idle_compatible _ _ hf ho (fun _ => OriginalNullWitness.actual_point_separable)
    (fun _ => rfl) ?_
  rw [negativity_zero_of_separable _ OriginalNullWitness.actual_point_separable]
  cases he : r.gie with
  | pos => exact (hg he).elim
  | neg => change (0 : ℝ) + 1/1000 ≤ 1/100; norm_num
  | unknown => trivial

def frozenNull (r : Row) : Prop :=
  r.med ≠ .pos ∧ r.order ≠ .pos ∧
    (r.gie = .pos → r.order = .unknown ∧ r.mechanism ≠ .seqAGBG)

theorem frozen_exact (r : Row) : semantics.NullCompatible r ↔ frozenNull r := by
  constructor
  · rintro ⟨_,m,h,hn⟩
    obtain ⟨hf,ho,hg⟩ := null_conditions (r := r) h hn
    refine ⟨hf,ho,fun hp => ⟨?_,fun hs => hg hp (h.2.1.1.2 hs)⟩⟩
    by_contra ht
    exact hg hp (h.2.1.2.2.2.1 ht).2.2
  · rintro ⟨hf,ho,hg⟩
    by_cases hp : r.gie = .pos
    · obtain ⟨m,hm⟩ := Instances.every_row_inhabited r
      let rho := (FrozenCarrier.nativeOutput m.core m.point).marginalRight
      refine ⟨trivial,idle r.mechanism r.hybrid rho,
        idle_compatible r rho hf ho ?_ ?_ hm.2.2.2.1,idle_null _ _ _⟩
      · exact fun h => ((hg hp).2 h).elim
      · exact fun h => (h (hg hp).1).elim
    · exact ⟨trivial,_,idle_default r hf ho hp,idle_null _ _ _⟩

end SixBirdsQGGR.Verdict.Completion.NullTest
end
