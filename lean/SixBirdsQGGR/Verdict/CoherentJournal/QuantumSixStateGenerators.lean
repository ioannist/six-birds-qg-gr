import SixBirdsQGGR.Verdict.CoherentJournal.QuantumSixStateNativeSignal
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Actual finite matrix generators for all twenty-seven native and four
temporal letters of the shared six-state headline experiment. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1600
open scoped Matrix Kronecker ComplexOrder Classical BigOperators Matrix.Norms.L2Operator

namespace SixBirdsQGGR.Verdict.QuantumSixStateGenerators
open Mediation FixedMediatorWords ProcessEmbedding ConcreteSemantics
open NativeFullPreparationRecord (perm perm_entry perm_adjoint perm_valid)
open QuantumSixStatePopulation (M adjacent receiver receiver_unitary)
open QuantumSixStateCore (alphabet core)

local instance finiteMatrixCStar (I : Type*) [Fintype I] [DecidableEq I] :
    CStarAlgebra (CMatrix I I) where

private def conjugateAngle (z : ℂ) : ℂ := (star z : ℂ).arg

/-- The argument of the conjugated eigenvalue gives the sign convention
for exp(-iG), with the positive pi branch at eigenvalue -1. -/
def unitaryGenerator {I : Type*} [Fintype I] [DecidableEq I] (U : CMatrix I I) :
    CMatrix I I := cfc conjugateAngle U

theorem unitaryGenerator_hermitian {I : Type*} [Fintype I] [DecidableEq I]
    (U : CMatrix I I) : (unitaryGenerator U).IsHermitian := by
  apply Matrix.isHermitian_iff_isSelfAdjoint.mpr
  change star (cfc conjugateAngle U) = cfc conjugateAngle U
  rw [← cfc_star]
  apply congrArg (fun f : ℂ → ℂ => cfc f U)
  funext z
  simp [conjugateAngle]

private theorem unitary_member {I : Type*} [Fintype I] [DecidableEq I]
    (U : CMatrix I I) (hu : IsEncoding U) : U ∈ unitary (CMatrix I I) := by
  change Uᴴ * U = 1 ∧ U * Uᴴ = 1
  exact ⟨hu, mul_eq_one_comm.mp hu⟩

private theorem scalar_conjugate_angle (z : ℂ) (hz : ‖z‖ = 1) :
    NormedSpace.exp ((-Complex.I) * conjugateAngle z) = z := by
  have hn : ‖star z‖ = 1 := by simpa using hz
  have hz0 : star z ≠ 0 := by
    intro h
    simp [h] at hn
  have hlog : Complex.I * conjugateAngle z = Complex.log (star z) := by
    apply Complex.ext
    · simp [conjugateAngle, Complex.mul_re, Complex.log_re, hz]
    · simp [conjugateAngle, Complex.mul_im, Complex.log_im]
  have he : Complex.exp (Complex.I * conjugateAngle z) = star z := by
    rw [hlog, Complex.exp_log hz0]
  have hs : star (Complex.I * conjugateAngle z) = -Complex.I * conjugateAngle z := by
    simp [conjugateAngle]
  rw [← Complex.exp_eq_exp_ℂ, ← hs]
  change Complex.exp ((starRingEnd ℂ) (Complex.I * conjugateAngle z)) = z
  rw [Complex.exp_conj, he]
  simp

/-- A matrix unitary has a finite, hence discrete, spectrum. The angle is
continuous on that spectrum even when it contains the branch endpoint. -/
theorem unitaryGenerator_exp {I : Type*} [Fintype I] [DecidableEq I]
    (U : CMatrix I I) (hu : IsEncoding U) :
    NormedSpace.exp ((-Complex.I) • unitaryGenerator U) = U := by
  have hU := unitary_member U hu
  have hn : IsStarNormal U := isStarNormal_of_mem_unitary hU
  have hangle : ContinuousOn conjugateAngle (spectrum ℂ U) :=
    (Matrix.finite_spectrum U).continuousOn _
  have hself : IsSelfAdjoint (unitaryGenerator U) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp (unitaryGenerator_hermitian U)
  have hnorm : IsStarNormal ((-Complex.I) • unitaryGenerator U) := by
    haveI : IsStarNormal (unitaryGenerator U) := hself.isStarNormal
    infer_instance
  rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) hnorm]
  unfold unitaryGenerator
  rw [← cfc_smul (-Complex.I) conjugateAngle U hangle]
  have hscaled : ContinuousOn (fun z => (-Complex.I) • conjugateAngle z) (spectrum ℂ U) :=
    hangle.const_smul _
  rw [← cfc_comp' (NormedSpace.exp : ℂ → ℂ) (fun z => (-Complex.I) • conjugateAngle z) U
    (hg := NormedSpace.exp_continuous.continuousOn) (hf := hscaled) (ha := hn)]
  conv_rhs => rw [← cfc_id' ℂ U hn]
  apply cfc_congr
  intro z hz
  exact scalar_conjugate_angle z (spectrum.norm_eq_one_of_unitary hU hz)

private theorem reflection_generator {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (U : CMatrix I I) (hu : IsEncoding U) (hsq : U * U = 1) :
    unitaryGenerator U = ((Real.pi : ℂ)/2) • (1 - U) := by
  have hn : IsStarNormal U := isStarNormal_of_mem_unitary (unitary_member U hu)
  have hfin := Matrix.finite_spectrum U
  have hp : cfc (fun z : ℂ => z^2) U = 1 := by
    rw [cfc_pow_id U 2 hn, pow_two, hsq]
  have hmap : spectrum ℂ (cfc (fun z : ℂ => z^2) U) =
      (fun z : ℂ => z^2) '' spectrum ℂ U :=
    cfc_map_spectrum (f := fun z : ℂ => z^2) (a := U) (ha := hn)
      (hf := hfin.continuousOn _)
  have hs (z : ℂ) (hz : z ∈ spectrum ℂ U) : z^2 = 1 := by
    have hs' : z^2 ∈ spectrum ℂ (cfc (fun z : ℂ => z^2) U) := by
      rw [hmap]
      exact ⟨z,hz,rfl⟩
    rwa [hp, spectrum.one_eq] at hs'
  have he : cfc conjugateAngle U = cfc (fun z : ℂ => ((Real.pi : ℂ)/2) * (1-z)) U := by
    apply cfc_congr
    intro z hz
    rcases sq_eq_one_iff.mp (hs z hz) with rfl | rfl
    · simp [conjugateAngle]
    · simp [conjugateAngle, Complex.arg_neg_one]
      ring
  rw [unitaryGenerator, he, cfc_const_mul ((Real.pi : ℂ)/2) (fun z : ℂ => 1-z) U
      (hfin.continuousOn _),
    cfc_sub (fun _ : ℂ => 1) (fun z : ℂ => z) U (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const_one ℂ U hn, cfc_id' ℂ U hn]

abbrev Local := Qubit × M

def force : ForceSource := PositivePackage.Physics.force

def duration : Fin 31 → ℝ := fun _ => 1

def gravityCode : Fin 31 → Bool := fun _ => true

def generator (i : Fin 31) : CMatrix Local Local := unitaryGenerator (alphabet.operation i)

theorem actual_force_coupling : force.coupling = 1 := rfl

theorem actual_newton_law : NewtonSourceLaw force := PositivePackage.Physics.actual_newton

/-- The represented model uses the same positive coupling and duration in
the exponential of every actual primitive. -/
theorem actual_letter_exponential (i : Fin 31) :
    alphabet.operation i =
      NormedSpace.exp ((-Complex.I * ((force.coupling : ℂ) * (duration i : ℂ))) • generator i) := by
  simpa [actual_force_coupling, duration, generator] using
    (unitaryGenerator_exp (alphabet.operation i) (alphabet.unitary i)).symm

/-- The two receiver orientations additionally admit the literal product
branch of the original law, independently of the chosen common coding. -/
theorem receiver_tensor_witness :
    (∃ A G, IsEncoding A ∧ IsEncoding G ∧ alphabet.operation 25 = A ⊗ₖ G) ∧
    (∃ A G, IsEncoding A ∧ IsEncoding G ∧ alphabet.operation 26 = A ⊗ₖ G) := by
  have hI : IsEncoding (1 : CMatrix Qubit Qubit) := by simp [IsEncoding]
  exact ⟨⟨1, receiver, hI, receiver_unitary, rfl⟩,
    ⟨1, receiverᴴ, hI, encoding_adjoint _ receiver_unitary, rfl⟩⟩

private def boundary : CMatrix Local Local := perm (adjacent 5)

private theorem boundary_involution : (adjacent 5).symm = adjacent 5 := by
  apply Equiv.ext
  rintro ⟨a,m⟩
  fin_cases a <;> fin_cases m <;> decide

private theorem boundary_square : boundary * boundary = 1 := by
  have h : boundaryᴴ * boundary = 1 := perm_valid (adjacent 5)
  have hs : boundaryᴴ = boundary := by rw [boundary, perm_adjoint, boundary_involution]
  rwa [hs] at h

theorem actual_boundary_generator (i : Fin 31) (hi : i = 5 ∨ i = 16) :
    generator i = ((Real.pi : ℂ)/2) • (1 - boundary) := by
  have hop : alphabet.operation i = boundary := by rcases hi with rfl | rfl <;> rfl
  rw [generator, hop]
  exact reflection_generator boundary (perm_valid (adjacent 5)) boundary_square

/-- The designated boundary entry simultaneously changes the active matter
qubit and mediator label. It is absent in either one-factor summand. -/
theorem actual_nonlocal_generator (i : Fin 31) (hi : i = 5 ∨ i = 16) :
    ¬ ∃ A G, generator i = A ⊗ₖ (1 : CMatrix M M) + (1 : CMatrix Qubit Qubit) ⊗ₖ G := by
  rintro ⟨A, G, h⟩
  let u : Local := (0,5)
  let v : Local := (1,0)
  have hb : boundary u v = 1 := by
    rw [boundary, perm_entry, if_pos (by decide)]
  have hx := congrArg (fun X : CMatrix Local Local => X u v) h
  rw [actual_boundary_generator i hi] at hx
  change (((Real.pi : ℂ)/2) • (1 - boundary)) u v =
    (A ⊗ₖ (1 : CMatrix M M) + (1 : CMatrix Qubit Qubit) ⊗ₖ G) u v at hx
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sub_apply, Matrix.one_apply, hb] at hx
  dsimp [u,v] at hx
  norm_num at hx

/-- Exact adapter to both original model-level generator predicates. -/
theorem same_experiment_generators (m : Model) (hc : m.core = core)
    (hf : m.force = force) (hg : HEq m.generator generator)
    (hd : HEq m.duration duration) (hb : HEq m.gravityCode gravityCode) :
    GeneratorLaw m ∧ MediatedDesign m ∧ NewtonSourceLaw m.force := by
  cases m with
  | mk C p dom ref t word f s access sectorCount sector g code d contextCount contexts menu capacity =>
    change C = core at hc
    subst C
    change f = force at hf
    subst f
    change HEq g generator at hg
    have hg' : g = generator := eq_of_heq hg
    subst g
    change HEq d duration at hd
    have hd' : d = duration := eq_of_heq hd
    subst d
    change HEq code gravityCode at hb
    have hb' : code = gravityCode := eq_of_heq hb
    subst code
    refine ⟨?_, ?_, actual_newton_law⟩
    · intro i
      refine ⟨unitaryGenerator_hermitian (alphabet.operation i), by norm_num [duration],
        fun _ => actual_letter_exponential i, ?_⟩
      intro h
      change true = false at h
      cases h
    · exact ⟨rfl,
        ⟨5, rfl, rfl, actual_nonlocal_generator 5 (Or.inl rfl)⟩,
        ⟨16, rfl, rfl, actual_nonlocal_generator 16 (Or.inr rfl)⟩⟩

#print axioms unitaryGenerator_exp
#print axioms actual_newton_law
#print axioms actual_letter_exponential
#print axioms receiver_tensor_witness
#print axioms actual_boundary_generator
#print axioms actual_nonlocal_generator
#print axioms same_experiment_generators

end SixBirdsQGGR.Verdict.QuantumSixStateGenerators
end
