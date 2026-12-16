import SixBirdsQGGR.Verdict.Positive.Bell
import SixBirdsQGGR.Verdict.Positive.Generators
import SixBirdsQGGR.Verdict.OriginalDisjointControl

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical
namespace SixBirdsQGGR.Verdict.Positive
open ConcreteSemantics Mediation Process

open PositivePackage.Physics

def core : FrozenCarrier.Theory where
  mediatorSize := 48
  mediator_positive := by decide
  primitiveCount := 7
  alphabet := alpha
  word := native
  direct := none
  order := .shared 24 layout
  background := .quantum

def prepare (ρ : Density Addr) : FrozenCarrier.Preparation core :=
  ⟨matter,ρ,Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩

def effect (i : Addr) : Mat Full :=
  Matrix.diagonal fun k => if k.2 = i then 1 else 0

def test (i : Addr) : Query core := .native (effect i)

def candidate : Model where
  core := core
  point := prepare mediator
  domain := ⟨some matter,some ⟨Parents.basisTarget 0,Parents.basisTarget_normalized 0⟩,
    none,false⟩
  referenceMediator := mediator
  temporal := timing
  temporalWord := temporal
  force := PositivePackage.Physics.force
  spectral := OriginalNullWitness.spectral
  access := ⊤
  pathSectorCount := 1
  pathSector _ := 0
  generator := generator
  gravityCode _ := true
  duration _ := Real.pi
  contextCount := 0
  contexts := Fin.elim0
  menu := List.ofFn test
  capacity := 1 + 48 * (2 + native.length)

theorem legal_effect (i : Addr) : (effect i).PosSemidef ∧ (1 - effect i).PosSemidef := by
  have he : 1 - effect i = Matrix.diagonal (fun k : Full => if k.2 = i then 0 else (1:ℂ)) := by
    ext a b
    by_cases h : a=b
    · subst b; simp [effect]; split <;> simp
    · simp [effect, h]
  rw [he,effect]
  constructor <;> apply Matrix.posSemidef_diagonal_iff.mpr <;> intro k <;>
    split <;> norm_num

theorem prepare_ok (ρ : Density Addr) : allowed candidate (prepare ρ) :=
  ⟨rfl,rfl, trivial, trivial, fun h => by contradiction⟩

theorem test_mem (i : Addr) : test i ∈ candidate.menu := by
  change test i ∈ List.ofFn test
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem admission (r : Row) : admitted r candidate := by
  refine ⟨trivial,prepare_ok mediator,fun _ _ _ _ _ => ?_,?_⟩
  · change True; trivial
  · intro q hq
    change q ∈ List.ofFn test at hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact legal_effect i

theorem temporal_attachment : SharedWordLaw candidate := ⟨24, layout, rfl,timing_circuit⟩

theorem source_generator : GeneratorLaw candidate := by
  intro c
  refine ⟨generator_hermitian c,Real.pi_pos.le,fun _ => ?_,fun h => by contradiction⟩
  change op c = NormedSpace.exp ((-Complex.I * ((↑(1:ℝ) : ℂ) * (Real.pi : ℂ))) • generator c)
  rw [Complex.ofReal_one,one_mul,generator_exp]

theorem sources (κ : Comparator) :
    SourceHypotheses (OriginalDisjointControl.row κ) candidate :=
  ⟨⟨rfl,fun _ => matter_sep⟩, PositivePackage.Physics.actual_newton,source_generator,
    fun _ => ⟨timing_law,temporal_attachment,matter_sep⟩, fun h => (h rfl).elim⟩

theorem native_output (ρ : Density Addr) :
    (FrozenCarrier.nativeOutput core (prepare ρ)).matrix = output ρ.matrix := by
  change act (ProcessEmbedding.circuit alpha native) (matter.matrix ⊗ₖ ρ.matrix) = _
  rw [matter_eq]; rfl

theorem order_output (ρ : Density Addr) :
    FrozenCarrier.orderProcess core (prepare ρ) =
      switch (Parents.basisTarget 0) (reduce ρ.matrix) := rfl

