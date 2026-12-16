import SixBirdsQGGR.Verdict.OriginalWeakPhase

/-! The fixed original nonlocal gates on a variable diagonal mediator,
at a coupling shared with the named environmental calibration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open scoped BigOperators Matrix Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.CalibratedWeakResponse
open Process Mediation ConcreteSemantics

def force (g testMass sourceMass length unit : ℝ) : ForceSource :=
  ⟨g,testMass,sourceMass,length,fun r => -g*testMass*sourceMass/r,unit⟩

theorem force_newton_law {g testMass sourceMass length unit : ℝ}
    (coupling_pos : 0 < g) (testMass_pos : 0 < testMass)
    (sourceMass_pos : 0 < sourceMass) (length_pos : 0 < length) (unit_pos : 0 < unit) :
    NewtonSourceLaw (force g testMass sourceMass length unit) :=
  ⟨coupling_pos.le, testMass_pos, sourceMass_pos, length_pos, unit_pos, fun _ _ => rfl⟩

def model (f : ForceSource) (s : SpectralSource)
    (p : ℝ) (lower : 0 ≤ p) (upper : p ≤ 1) : Model :=
  let mediator := Parents.diagonalMix p lower upper
  { OriginalWeakPhase.model with
    point := { OriginalWeakPhase.point with mediator := mediator }
    domain := ⟨none,none,some mediator,true⟩
    referenceMediator := mediator
    force := f
    spectral := s
    duration := fun c => OriginalWeakPhase.coupling * OriginalWeakPhase.duration c / f.coupling }

theorem actual_native_mixture (p : FrozenCarrier.Preparation OriginalWeakPhase.core)
    (x y : Classification.Path) :
    (FrozenCarrier.nativeOutput OriginalWeakPhase.core p).marginalRight.matrix x y =
      (p.mediator.matrix 0 0 * (OriginalWeakPhase.nativePhase (x,0) * star (OriginalWeakPhase.nativePhase (y,0))) +
       p.mediator.matrix 1 1 * (OriginalWeakPhase.nativePhase (x,1) * star (OriginalWeakPhase.nativePhase (y,1)))) *
        p.matter.matrix x y := by
  change (∑ m : Qubit, (ProcessEmbedding.circuit OriginalWeakPhase.alphabet OriginalWeakPhase.word *
    (p.matter.matrix ⊗ₖ p.mediator.matrix) *
    (ProcessEmbedding.circuit OriginalWeakPhase.alphabet OriginalWeakPhase.word)ᴴ) (x,m) (y,m)) = _
  rw [OriginalWeakPhase.native_operator, Matrix.diagonal_conjTranspose, Fin.sum_univ_two]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply, Pi.star_apply]
  ring

theorem same_generators_at_calibrated_coupling
    (f : ForceSource) (s : SpectralSource) (p : ℝ) (lower : 0 ≤ p) (upper : p ≤ 1)
    (coupling_pos : 0 < f.coupling) : GeneratorLaw (model f s p lower upper) := by
  intro c
  obtain ⟨hermitian, duration_nonneg, exponential, _⟩ := OriginalWeakPhase.actual_generator_law c
  refine ⟨hermitian, div_nonneg (mul_nonneg OriginalWeakPhase.coupling_pos.le duration_nonneg)
    coupling_pos.le, ?_, ?_⟩
  · intro _
    have product_eq :
        f.coupling * (OriginalWeakPhase.coupling * OriginalWeakPhase.duration c / f.coupling) =
          OriginalWeakPhase.coupling * OriginalWeakPhase.duration c := by
      field_simp [coupling_pos.ne']
    change OriginalWeakPhase.alphabet.operation c = NormedSpace.exp
      ((-Complex.I * ((f.coupling : ℂ) *
        ((OriginalWeakPhase.coupling * OriginalWeakPhase.duration c / f.coupling : ℝ) : ℂ))) •
          OriginalWeakPhase.generator c)
    rw [← Complex.ofReal_mul, product_eq]
    simpa only [Complex.ofReal_mul] using exponential rfl
  · intro impossible
    change true = false at impossible
    cases impossible

theorem calibrated_durations_positive
    (f : ForceSource) (s : SpectralSource) (p : ℝ) (lower : 0 ≤ p) (upper : p ≤ 1)
    (coupling_pos : 0 < f.coupling) (c : Fin 2) : 0 < (model f s p lower upper).duration c := by
  change 0 < OriginalWeakPhase.coupling * OriginalWeakPhase.duration c / f.coupling
  apply div_pos (mul_pos OriginalWeakPhase.coupling_pos ?_) coupling_pos
  unfold OriginalWeakPhase.duration
  split
  · exact div_pos Real.pi_pos OriginalWeakPhase.coupling_pos
  · exact div_pos OriginalWeakPhase.angle_pos OriginalWeakPhase.coupling_pos

theorem named_environmental_coupling (s : SpectralSource)
    (parameters : HybridSpectralTest.EnvironmentalParameters)
    (named_source : s.source = .environmental parameters)
    (sourceMass unit p : ℝ) (lower : 0 ≤ p) (upper : p ≤ 1) :
    HybridCouplingLaw (model
      (force (1/parameters.mp^2) s.mass sourceMass s.length unit) s p lower upper) := by
  refine ⟨rfl,rfl,?_⟩
  change (match s.source with
    | .original q | .einstein q => 1/parameters.mp^2 = 1/q.mp^2
    | .environmental q => 1/parameters.mp^2 = 1/q.mp^2
    | .otherNoise => True)
  rw [named_source]

theorem same_original_mediated_family (f : ForceSource) (s : SpectralSource)
    (p : ℝ) (lower : 0 ≤ p) (upper : p ≤ 1) :
    refinementFamily.Within (model f s p lower upper) :=
  OriginalWeakPhase.actual_within_original_family

#print axioms actual_native_mixture
#print axioms force_newton_law
#print axioms same_generators_at_calibrated_coupling
#print axioms calibrated_durations_positive
#print axioms named_environmental_coupling
#print axioms same_original_mediated_family

end SixBirdsQGGR.Verdict.CalibratedWeakResponse
