import SixBirdsQGGR.Completion.NullOrder
import SixBirdsQGGR.Verdict.OriginalNullWitness

/-!
Direct and unresolved mechanisms have different admission rules. For the
former choose an explicit identity in the direct slot, solely for testing the
old predicate. A pre-entangled input reproduces the old GIE+ readout exactly
when neither the temporal nor the sequential test requires separability.
-/

noncomputable section
set_option autoImplicit false
set_option smartUnfolding false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Completion.Reasons
open Verdict Process Mediation Packages Verdict.ConcreteSemantics


open OriginalNullWitness

def priorEntangled : Density Classification.Path :=
  (FrozenCarrier.nativeOutput PositivePackage.Physics.model.core
    PositivePackage.Physics.model.point).marginalRight

theorem prior_signal :
    negativity (Classification.partialTranspose priorEntangled.matrix) = 1/2 :=
  PositivePackage.Physics.actual_negativity

def input (o : Tri) : Density Classification.Path :=
  if o = .pos then priorEntangled else matter

def idle : FrozenCarrier.DirectPrimitive := ⟨1,by simp [IsEncoding]⟩

def noInteraction (a : Mechanism) : FrozenCarrier.Theory :=
  {core with direct := if a = .direct then some idle else none, background := .quantum}

def alternative (a : Mechanism) (o : Tri) (s : SpectralSource) : Model where
  core := noInteraction a
  point := ⟨input o,halfMediator,point.target,point.target_normalized⟩
  domain := ⟨none,none,none,false⟩
  referenceMediator := halfMediator
  temporal := temporal
  temporalWord := []
  force := force
  spectral := s
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator _ := generatorMatrix
  gravityCode _ := true
  duration _ := 1
  contextCount := 0
  contexts := Fin.elim0
  menu := []
  capacity := 1

theorem mechanism (a : Mechanism) : FrozenCarrier.mechanismCompatible a (noInteraction a) := by
  cases a with
  | direct => exact ⟨idle,rfl⟩
  | seqAGBG => rfl
  | unresolved => trivial

theorem alt_admitted (r : Row) (s : SpectralSource) :
    admitted r (alternative r.mechanism r.gie s) := by
  refine ⟨trivial,⟨trivial,trivial,trivial,trivial,?_⟩,?_,?_⟩
  · intro h
    exact (Bool.false_ne_true h).elim
  · intro c X _ i j
    trivial
  · intro q h
    exact (List.not_mem_nil h).elim

theorem alt_identity (a : Mechanism) (o : Tri) (s : SpectralSource) :
    fullNativeCircuit (alternative a o s) = 1 := by
  unfold fullNativeCircuit
  change ProcessEmbedding.circuit alphabet core.word *
    (match (noInteraction a).direct with
    | none => (1 : CMatrix (Classification.Path × Fin 2) (Classification.Path × Fin 2))
    | some d => d.operation ⊗ₖ (1 : CMatrix (Fin 2) (Fin 2))) = 1
  rw [native_circuit_identity,Matrix.one_mul]
  cases a <;> simp [noInteraction,idle]

theorem alt_null (a : Mechanism) (o : Tri) (s : SpectralSource) :
    NullDescription (alternative a o s) := by
  refine ⟨rfl,⟨1,1,1,by simp [IsEncoding],by simp [IsEncoding],
    by simp [IsEncoding],?_⟩,actual_null_description.2.2⟩
  rw [alt_identity,Matrix.one_kronecker_one,Matrix.one_kronecker_one]

theorem alt_output (a : Mechanism) (o : Tri) (s : SpectralSource) :
    (FrozenCarrier.nativeOutput (alternative a o s).core
      (alternative a o s).point).marginalRight.matrix = (input o).matrix := by
  let m := alternative a o s
  rw [← nativeMatterChannel_density_return m m.point.matter]
  change partialTraceRight (fullNativeCircuit (alternative a o s) *
    (m.point.matter.matrix ⊗ₖ m.point.mediator.matrix) * (fullNativeCircuit (alternative a o s))ᴴ) = _
  rw [alt_identity,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  change partialTraceRight ((input o).matrix ⊗ₖ halfMediator.matrix) = _
  ext i j
  simp only [partialTraceRight,Matrix.kroneckerMap_apply,← Finset.mul_sum]
  rw [show (∑ b, halfMediator.matrix b b)=1 from halfMediator.trace_one,mul_one]

theorem alt_separable (a : Mechanism) (o : Tri) (s : SpectralSource) (ho : o ≠ .pos) :
    Classification.SeparableMatrix (alternative a o s).point.matter.matrix := by
  change Classification.SeparableMatrix (input o).matrix
  rw [input,if_neg ho]
  exact actual_point_separable

theorem alt_gie (a : Mechanism) (o : Tri) (s : SpectralSource) :
    thresholdCompatible o (entanglementSignal (alternative a o s)) (1/100) (1/1000) := by
  rw [entanglementSignal,alt_output]
  cases o with
  | pos =>
    change (1/100 : ℝ)+1/1000 < negativity (Classification.partialTranspose priorEntangled.matrix)
    rw [prior_signal]
    norm_num
  | neg =>
    change negativity (Classification.partialTranspose matter.matrix) + (1/1000:ℝ) ≤ 1/100
    rw [RowWitnesses.negativity_zero_of_separable matter actual_point_separable]
    norm_num
  | unknown => trivial

theorem alt_temporal (a : Mechanism) (o : Tri) (s : SpectralSource) (t : Tri)
    (ht : t ≠ .pos) (h : o = .pos → t = .unknown) :
    temporalCompatible t (alternative a o s) := by
  cases t with
  | pos => exact (ht rfl).elim
  | unknown => trivial
  | neg =>
    cases o with
    | pos => cases h rfl
    | neg | unknown => exact actual_temporal_negative

end SixBirdsQGGR.Completion.Reasons
