import Lean.Util.CollectAxioms
import SixBirdsQGGR.Process.RecombinationReadout
import SixBirdsQGGR.Operational.NominalControls
import SixBirdsQGGR.Operational.L0.ContinuationAssembly

/-! SOURCE ONLY. Full COMPLEX control-operator descent and complete-channel
controls, with actual final-control lifts on the six-qubit switch. No owning
installation, accepted binary alias or full both-track L5 completion. -/

noncomputable section
open scoped BigOperators ComplexOrder Kronecker

namespace SixBirdsQGGR.Process.ControlDescent

open Process FinalOperations Operational.History.Wiring
open Operational.History.Output

universe u ua ub uc va vb vc

/-- Functional descent on the range of an idempotent lens. No assertion of
uniqueness of an extension outside that range is made. -/
theorem descent_iff_fibers {A : Type u} (D : A → A)
    (hD : ∀ x, D (D x) = D x) (T : A → A) :
    (∃ F : A → A, ∀ x, F (D x) = D (T x)) ↔
      (∀ x y, D x = D y → D (T x) = D (T y)) := by
  constructor
  · rintro ⟨F, hF⟩ x y hxy
    exact (hF x).symm.trans ((congrArg F hxy).trans (hF y))
  · intro hf
    exact ⟨D ∘ T, fun x => hf (D x) x (hD x)⟩

theorem fibers_iff_composition {A : Type u} (D : A → A)
    (hD : ∀ x, D (D x) = D x) (T : A → A) :
    (∀ x y, D x = D y → D (T x) = D (T y)) ↔ D ∘ T = D ∘ T ∘ D := by
  constructor
  · intro hf
    funext x
    exact hf x (D x) (hD x).symm
  · intro he x y hxy
    calc
      D (T x) = D (T (D x)) := congrFun he x
      _ = D (T (D y)) := congrArg (fun z => D (T z)) hxy
      _ = D (T y) := (congrFun he y).symm

def controlReadout (R : CMatrix Qubit Qubit) : Qubit → ℂ := fun c => R c c
def controlSection (d : Qubit → ℂ) : CMatrix Qubit Qubit := Matrix.diagonal d

theorem control_section (d : Qubit → ℂ) : controlReadout (controlSection d) = d := by
  funext c
  simp [controlReadout, controlSection]

theorem control_dephase_return (R : CMatrix Qubit Qubit) :
    controlSection (controlReadout R) = diagonalControl R := rfl

theorem control_idempotent (R : CMatrix Qubit Qubit) :
    diagonalControl (diagonalControl R) = diagonalControl R := by
  change controlSection (controlReadout (controlSection (controlReadout R))) =
    controlSection (controlReadout R)
  rw [control_section]

theorem control_readout_dephase (R : CMatrix Qubit Qubit) :
    controlReadout (diagonalControl R) = controlReadout R :=
  control_section (controlReadout R)

theorem control_readout_eq_iff (R S : CMatrix Qubit Qubit) :
    controlReadout R = controlReadout S ↔ diagonalControl R = diagonalControl S := by
  constructor
  · exact fun h => congrArg controlSection h
  · intro h
    simpa only [control_readout_dephase] using congrArg controlReadout h

/-- A genuine coarse law on ALL complex diagonal readout vectors, with the
explicit diagonal section, is equivalent to the native dephasing criterion. -/
theorem control_readout_descent_iff (T : CMatrix Qubit Qubit → CMatrix Qubit Qubit) :
    (∃ F : (Qubit → ℂ) → (Qubit → ℂ), ∀ R, F (controlReadout R) = controlReadout (T R)) ↔
      diagonalControl ∘ T = diagonalControl ∘ T ∘ diagonalControl := by
  rw [← fibers_iff_composition diagonalControl control_idempotent T]
  constructor
  · rintro ⟨F,hF⟩ R S hRS
    apply (control_readout_eq_iff _ _).mp
    exact (hF R).symm.trans
      ((congrArg F ((control_readout_eq_iff R S).mpr hRS)).trans (hF S))
  · intro hf
    refine ⟨fun d => controlReadout (T (controlSection d)), fun R => ?_⟩
    exact (control_readout_eq_iff _ _).mpr
      (hf (diagonalControl R) R (control_idempotent R))

/-- ALL complex2x2 operators and ANY update, without a Hermitian replacement. -/
theorem full_control_descent (T : CMatrix Qubit Qubit → CMatrix Qubit Qubit) :
    ((∃ F : CMatrix Qubit Qubit → CMatrix Qubit Qubit,
      ∀ R, F (diagonalControl R) = diagonalControl (T R)) ↔
      (∀ R S, diagonalControl R = diagonalControl S →
        diagonalControl (T R) = diagonalControl (T S))) ∧
    ((∀ R S, diagonalControl R = diagonalControl S →
        diagonalControl (T R) = diagonalControl (T S)) ↔
      diagonalControl ∘ T = diagonalControl ∘ T ∘ diagonalControl) :=
  ⟨descent_iff_fibers diagonalControl control_idempotent T,
    fibers_iff_composition diagonalControl control_idempotent T⟩

def zKraus (b : Qubit) : CMatrix Qubit Qubit := (sectorDensity b).matrix

theorem z_complete : (∑ b, (zKraus b).conjTranspose * zKraus b) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [zKraus, sectorDensity_entry, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]

theorem z_map (R : CMatrix Qubit Qubit) : krausMap zKraus R = diagonalControl R := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [krausMap, zKraus, sectorDensity_entry, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, diagonalControl, Matrix.diagonal_apply]

/-- Literally |0><+| and |1><-|, with the existing normalized Hadamard. -/
def xKraus (b : Qubit) : CMatrix Qubit Qubit := zKraus b * Recombination.hadamard

theorem x_kraus_entry (b a c : Qubit) :
    xKraus b a c = if a = b then Recombination.hadamard b c else 0 := by
  by_cases h : a = b <;> simp [xKraus, zKraus, sectorDensity, Matrix.diagonal_mul, h]

theorem x_complete : (∑ b, (xKraus b).conjTranspose * xKraus b) = 1 := by
  calc
    _ = Recombination.hadamard.conjTranspose *
        (∑ b, (zKraus b).conjTranspose * zKraus b) * Recombination.hadamard := by
      simp only [xKraus, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_assoc]
    _ = 1 := by rw [z_complete, Matrix.mul_one]; exact Recombination.hadamard_complete

def xChannel : KrausChannel Qubit := KrausChannel.ofFamily xKraus x_complete
def xRecord (R : CMatrix Qubit Qubit) := krausMap xKraus R

theorem x_channel_return (R : CMatrix Qubit Qubit) : krausMap xChannel.operator R = xRecord R :=
  KrausChannel.ofFamily_krausMap xKraus x_complete R

theorem x_formula (R : CMatrix Qubit Qubit) :
    xRecord R = diagonalControl (Recombination.hadamard * R * Recombination.hadamard.conjTranspose) := by
  rw [← z_map]
  simp only [xRecord, krausMap, xKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem x_outputs_diagonal (R : CMatrix Qubit Qubit) : diagonalControl (xRecord R) = xRecord R := by
  simp only [x_formula, control_idempotent]

theorem x_trace (R : CMatrix Qubit Qubit) : Matrix.trace (xRecord R) = Matrix.trace R :=
  trace_krausMap xKraus x_complete R

theorem x_complete_positive {A : Type*} [Fintype A] [DecidableEq A]
    (R : CMatrix (Qubit × A) (Qubit × A)) (hR : R.PosSemidef) :
    (matrixAmplification xRecord R).PosSemidef :=
  matrixAmplification_kraus_positive xKraus R hR

theorem hadamard_one_entry (R : CMatrix Qubit Qubit) :
    (Recombination.hadamard * R * Recombination.hadamard.conjTranspose) 1 1 =
      (R 0 0 - R 0 1 - R 1 0 + R 1 1) / 2 := by
  have hc : (quarterScale : ℂ) ^ 2 = 1 / 2 := by
    calc
      _ = ((quarterScale ^ 2 : ℝ) : ℂ) := by simp
      _ = _ := by rw [quarter_scale_squared]; norm_num
  calc
    _ = (quarterScale : ℂ) ^ 2 * (R 0 0 - R 0 1 - R 1 0 + R 1 1) := by
      simp [Recombination.hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
      ring
    _ = _ := by rw [hc]; ring

theorem plus_dephased_half_identity :
    diagonalControl WitnessModel.control.matrix = (1 / 2 : ℂ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [diagonalControl, Matrix.diagonal_apply, WitnessModel.control_entry]

theorem x_plus : xRecord WitnessModel.control.matrix = (sectorDensity 0).matrix := by
  rw [x_formula]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [diagonalControl, Matrix.diagonal_apply, Recombination.hadamard_zero_entry,
      hadamard_one_entry, WitnessModel.control_entry, sectorDensity_entry]

theorem x_mixed : xRecord (diagonalControl WitnessModel.control.matrix) =
    diagonalControl WitnessModel.control.matrix := by
  rw [x_formula]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [diagonalControl, Matrix.diagonal_apply, Recombination.hadamard_zero_entry,
      hadamard_one_entry, WitnessModel.control_entry]

theorem x_not_fiber_compatible :
    ¬ ∀ R S : CMatrix Qubit Qubit, diagonalControl R = diagonalControl S →
      diagonalControl (xRecord R) = diagonalControl (xRecord S) := by
  intro hf
  have h := hf WitnessModel.control.matrix (diagonalControl WitnessModel.control.matrix)
    (control_idempotent _).symm
  rw [x_outputs_diagonal, x_outputs_diagonal, x_plus, x_mixed] at h
  have h00 := congrArg (fun R : CMatrix Qubit Qubit => R 0 0) h
  norm_num [sectorDensity_entry, diagonalControl, Matrix.diagonal_apply,
    WitnessModel.control_entry] at h00

theorem x_not_descending :
    ¬ ∃ F : CMatrix Qubit Qubit → CMatrix Qubit Qubit,
      ∀ R, F (diagonalControl R) = diagonalControl (xRecord R) := by
  intro h
  exact x_not_fiber_compatible ((full_control_descent xRecord).1.mp h)

def phaseValue (c : Qubit) : ℂ := if c = 0 then 1 else Complex.I
def phaseControl : CMatrix Qubit Qubit := Matrix.diagonal phaseValue
def phaseMap (R : CMatrix Qubit Qubit) := phaseControl * R * phaseControl.conjTranspose

theorem phase_complete : IsEncoding phaseControl := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [IsEncoding, phaseControl, phaseValue, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.ext_iff]

def phaseChannel : KrausChannel Qubit := KrausChannel.ofIsometry phaseControl phase_complete

theorem phase_channel_return (R : CMatrix Qubit Qubit) :
    krausMap phaseChannel.operator R = phaseMap R := by
  simp [phaseChannel, KrausChannel.ofIsometry, krausMap, phaseMap]

theorem phase_trace (R : CMatrix Qubit Qubit) : Matrix.trace (phaseMap R) = Matrix.trace R := by
  rw [← phase_channel_return]
  exact trace_krausMap phaseChannel.operator phaseChannel.complete R

theorem phase_complete_positive {A : Type*} [Fintype A] [DecidableEq A]
    (R : CMatrix (Qubit × A) (Qubit × A)) (hR : R.PosSemidef) :
    (matrixAmplification phaseMap R).PosSemidef := by
  have he : krausMap phaseChannel.operator = phaseMap := funext phase_channel_return
  rw [← he]
  exact phaseChannel.completely_positive R hR

theorem phase_all_operators (R : CMatrix Qubit Qubit) :
    diagonalControl (phaseMap R) = diagonalControl R := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    norm_num [diagonalControl, phaseMap, phaseControl, phaseValue, Matrix.diagonal_apply,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem phase_descending : diagonalControl ∘ phaseMap = diagonalControl ∘ phaseMap ∘ diagonalControl := by
  funext R
  change diagonalControl (phaseMap R) = diagonalControl (phaseMap (diagonalControl R))
  simp only [phase_all_operators, control_idempotent]

/-- The SAME local Kraus operators act on the actual final control, retaining target. -/
def xFinalKraus (b : Qubit) : CMatrix Final Final := sectorEffect b * Recombination.finalH

theorem x_final_tensor (b : Qubit) :
    xFinalKraus b = (1 : CMatrix Qubit Qubit) ⊗ₖ xKraus b := by
  simp only [xFinalKraus, sector_effect_tensor, Recombination.finalH,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, xKraus, zKraus]

theorem x_final_complete : (∑ b, (xFinalKraus b).conjTranspose * xFinalKraus b) = 1 := by
  calc
    _ = Recombination.finalH.conjTranspose *
        (∑ b : Qubit, (sectorEffect b).conjTranspose * sectorEffect b) * Recombination.finalH := by
      simp only [xFinalKraus, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_assoc]
    _ = 1 := by rw [sector_kraus_complete, Matrix.mul_one]; exact Recombination.final_h_complete

def xFinalChannel : KrausChannel Final := KrausChannel.ofFamily xFinalKraus x_final_complete
def xFinalMap (W : CMatrix Wire Wire) := FinalOperations.apply xFinalKraus W

theorem z_final_map (W : CMatrix Wire Wire) :
    FinalOperations.apply (fun c : Qubit => sectorEffect c) W = dephase W := by
  calc
    _ = ∑ c : Qubit, FinalOperations.apply (fun _ : Unit => sectorEffect c) W := by
      ext i j
      simp [FinalOperations.apply, krausMap, Matrix.sum_apply]
    _ = ∑ c : Qubit, computationalInstrument.branch c W := by
      apply Finset.sum_congr rfl
      intro c _
      rw [sector_apply, computational_branch]
    _ = computationalInstrument.total W := computationalInstrument.forget W
    _ = dephase W := computational_total W

theorem x_final_formula (W : CMatrix Wire Wire) : xFinalMap W = dephase (Recombination.update W) := by
  have hb (a b : Lab) : block (Recombination.update W) a b =
      Recombination.finalH * block W a b * Recombination.finalH.conjTranspose := by
    ext f g
    exact Recombination.update_entry W a b f g
  rw [← z_final_map]
  ext i j
  change krausMap xFinalKraus (block W (labIndex i) (labIndex j)) (finalIndex i) (finalIndex j) =
    krausMap (fun c : Qubit => sectorEffect c) (block (Recombination.update W)
      (labIndex i) (labIndex j)) (finalIndex i) (finalIndex j)
  rw [hb]
  simp only [krausMap, xFinalKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem x_final_channel_return (W : CMatrix Wire Wire) :
    FinalOperations.apply xFinalChannel.operator W = xFinalMap W := by
  ext i j
  exact congrArg (fun R : CMatrix Final Final => R (finalIndex i) (finalIndex j))
    (KrausChannel.ofFamily_krausMap xFinalKraus x_final_complete
      (block W (labIndex i) (labIndex j)))

theorem x_final_valid (W : CMatrix Wire Wire) (hW : ProjectorValid W) : ProjectorValid (xFinalMap W) :=
  apply_projector_valid xFinalKraus x_final_complete W hW

theorem x_final_probability_valid (W : CMatrix Wire Wire) (hp : W.PosSemidef)
    (hW : ProbabilityValid.{ua,ub,uc,va,vb,vc} W) :
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (xFinalMap W) :=
  apply_probability_valid xFinalKraus x_final_complete W hp hW

theorem x_final_reachable (W : CMatrix Wire Wire) (hW : Continuation.Reachable W) :
    Continuation.Reachable (xFinalMap W) := by
  rw [← x_final_channel_return]
  exact Continuation.reachable_word W hW [xFinalChannel]

theorem x_final_outputs_dephased (W : CMatrix Wire Wire) : dephase (xFinalMap W) = xFinalMap W := by
  simp only [x_final_formula, dephase_idempotent]

theorem x_final_future_one :
    bornFinal identityChoi identityChoi (sectorEffect 0) (xFinalMap WitnessModel.coherent) = 1 := by
  rw [x_final_formula, Recombination.sector_readout_dephase, Recombination.coherent_future_one]

theorem x_final_future_half :
    bornFinal identityChoi identityChoi (sectorEffect 0) (xFinalMap WitnessModel.classical) = 1 / 2 := by
  rw [x_final_formula, Recombination.sector_readout_dephase, Recombination.classical_future_half]

theorem x_final_density_readout (ψ : Qubit → ℂ) (hψ : Normalized ψ)
    (ρ : Density Qubit) (c : Qubit) :
    bornFinal identityChoi identityChoi (sectorEffect c) (xFinalMap (switch ψ ρ.matrix)) =
      (Recombination.hadamard * ρ.matrix * Recombination.hadamard.conjTranspose) c c := by
  rw [x_final_formula, Recombination.sector_readout_dephase,
    Recombination.density_sector_readout ψ hψ ρ c]

theorem x_final_not_fiber_compatible :
    ¬ ∀ W V : CMatrix Wire Wire, dephase W = dephase V →
      dephase (xFinalMap W) = dephase (xFinalMap V) := by
  intro hf
  have h := hf WitnessModel.coherent WitnessModel.classical WitnessModel.equal_dephasing
  simp only [x_final_formula, dephase_idempotent] at h
  exact Recombination.future_dephase_split h

def phaseFinal : CMatrix Final Final := Matrix.diagonal (fun f => phaseValue f.2)

theorem phase_final_tensor : phaseFinal = (1 : CMatrix Qubit Qubit) ⊗ₖ phaseControl := by
  ext ⟨t,a⟩ ⟨u,b⟩
  simp [phaseFinal, phaseControl, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, ite_and] <;> split_ifs <;> simp_all

theorem phase_final_complete : IsEncoding phaseFinal := by
  have hp : phaseControl.conjTranspose * phaseControl = 1 := phase_complete
  rw [phase_final_tensor]
  change ((1 : CMatrix Qubit Qubit) ⊗ₖ phaseControl).conjTranspose *
    ((1 : CMatrix Qubit Qubit) ⊗ₖ phaseControl) = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hp]
  simp

def phaseFinalChannel : KrausChannel Final := KrausChannel.ofIsometry phaseFinal phase_final_complete
def phaseFinalMap (W : CMatrix Wire Wire) := FinalOperations.apply phaseFinalChannel.operator W

theorem phase_final_entry (W : CMatrix Wire Wire) (i j : Wire) :
    phaseFinalMap W i j = phaseValue i.2.2.2.2.2 * W i j * star (phaseValue j.2.2.2.2.2) := by
  simp [phaseFinalMap, phaseFinalChannel, KrausChannel.ofIsometry, FinalOperations.apply,
    krausMap, phaseFinal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, block, finalIndex, labIndex, attach]

/-- Full64x64 COMPLEX operator statement, not only Hermitian/density inputs. -/
theorem phase_final_all_operators (W : CMatrix Wire Wire) : dephase (phaseFinalMap W) = dephase W := by
  ext ⟨a,b,c,d,t,g⟩ ⟨e,f,h,k,u,v⟩
  fin_cases g <;> fin_cases v <;> apply Complex.ext <;>
    norm_num [dephase, phase_final_entry, phaseValue, Complex.mul_re, Complex.mul_im] <;> ring

theorem phase_final_descending : dephase ∘ phaseFinalMap = dephase ∘ phaseFinalMap ∘ dephase := by
  funext W
  change dephase (phaseFinalMap W) = dephase (phaseFinalMap (dephase W))
  simp only [phase_final_all_operators, dephase_idempotent]

theorem phase_final_valid (W : CMatrix Wire Wire) (hW : ProjectorValid W) :
    ProjectorValid (phaseFinalMap W) :=
  apply_projector_valid phaseFinalChannel.operator phaseFinalChannel.complete W hW

theorem phase_final_probability_valid (W : CMatrix Wire Wire) (hp : W.PosSemidef)
    (hW : ProbabilityValid.{ua,ub,uc,va,vb,vc} W) :
    ProbabilityValid.{ua,ub,uc,va,vb,vc} (phaseFinalMap W) :=
  apply_probability_valid phaseFinalChannel.operator phaseFinalChannel.complete W hp hW

theorem phase_final_reachable (W : CMatrix Wire Wire) (hW : Continuation.Reachable W) :
    Continuation.Reachable (phaseFinalMap W) :=
  Continuation.reachable_word W hW [phaseFinalChannel]

theorem phase_final_sector_readout (M N : Choi) (W : CMatrix Wire Wire) (c : Qubit) :
    bornFinal M N (sectorEffect c) (phaseFinalMap W) = bornFinal M N (sectorEffect c) W := by
  calc
    _ = bornFinal M N (sectorEffect c) (dephase (phaseFinalMap W)) :=
      (Recombination.sector_readout_dephase M N (phaseFinalMap W) c).symm
    _ = bornFinal M N (sectorEffect c) (dephase W) :=
      congrArg (bornFinal M N (sectorEffect c)) (phase_final_all_operators W)
    _ = _ := Recombination.sector_readout_dephase M N W c

theorem recombination_not_fiber_compatible :
    ¬ ∀ W V : CMatrix Wire Wire, dephase W = dephase V →
      dephase (Recombination.update W) = dephase (Recombination.update V) := by
  intro hf
  exact Recombination.future_dephase_split
    (hf WitnessModel.coherent WitnessModel.classical WitnessModel.equal_dephasing)

theorem full_process_descent (T : CMatrix Wire Wire → CMatrix Wire Wire) :
    (∃ F : CMatrix Wire Wire → CMatrix Wire Wire, ∀ W, F (dephase W) = dephase (T W)) ↔
      dephase ∘ T = dephase ∘ T ∘ dephase :=
  (descent_iff_fibers dephase dephase_idempotent T).trans
    (fibers_iff_composition dephase dephase_idempotent T)

theorem full_wire_card : Fintype.card Wire = 64 := by
  norm_num [Wire, Qubit]

theorem x_final_no_coarse_evolution :
    ¬ ∃ F : CMatrix Wire Wire → CMatrix Wire Wire,
      ∀ W, F (dephase W) = dephase (xFinalMap W) := by
  intro h
  exact x_final_not_fiber_compatible ((descent_iff_fibers dephase dephase_idempotent xFinalMap).mp h)

theorem recombination_no_coarse_evolution :
    ¬ ∃ F : CMatrix Wire Wire → CMatrix Wire Wire,
      ∀ W, F (dephase W) = dephase (Recombination.update W) := by
  intro h
  exact recombination_not_fiber_compatible
    ((descent_iff_fibers dephase dephase_idempotent Recombination.update).mp h)

/-- Both ORIGINAL native nominal parent-retention squares, including boundaries.
This is static retention under D, not autonomy under every continuation T. -/
theorem both_native_parent_returns (n : Operational.Experiments.Physical.Nominal.Carrier) :
    Operational.Experiments.Physical.matrix
        (Operational.Experiments.Physical.Nominal.dephaseNominal n).val =
      dephase (Operational.Experiments.Physical.matrix n.val) ∧
    Operational.Experiments.Physical.Nominal.geometry
        (Operational.Experiments.Physical.Nominal.dephaseNominal n) =
      Operational.Experiments.Physical.Nominal.geometry n ∧
    Operational.Experiments.Physical.Nominal.quantum
        (Operational.Experiments.Physical.Nominal.dephaseNominal n) =
      Operational.Experiments.Physical.Nominal.quantum n :=
  ⟨Operational.Experiments.Physical.Nominal.dephase_nominal_matrix n,
    Operational.Experiments.Physical.Nominal.geometry_dephase n,
    Operational.Experiments.Physical.Nominal.quantum_dephase n⟩

/-- All native continuation states: retain both actual queried parent tables.
Only the nominal regime identifies these with fixed-order conditional combs. -/
theorem both_continuation_parent_returns (s : Operational.Experiments.Physical.State) :
    Operational.Experiments.Physical.matrix (Operational.History.ContinuationAssembly.q s) =
        dephase (Operational.Experiments.Physical.matrix s) ∧
      Operational.History.ContinuationReadouts.quantum (Operational.History.ContinuationAssembly.q s) =
        Operational.History.ContinuationReadouts.quantum s ∧
      Operational.History.ContinuationReadouts.geometry (Operational.History.ContinuationAssembly.q s) =
        Operational.History.ContinuationReadouts.geometry s :=
  ⟨Operational.History.ContinuationAssembly.q_matrix s,
    Operational.History.ContinuationAssembly.q_retains_actual_readouts s⟩

def nativeX (s : Operational.Experiments.Physical.State) : Operational.Experiments.Physical.State :=
  Operational.Experiments.Physical.advance s (InstrumentTrees.channelProtocol xFinalChannel) ⟨(0 : Fin 1), ()⟩

def nativePhase (s : Operational.Experiments.Physical.State) : Operational.Experiments.Physical.State :=
  Operational.Experiments.Physical.advance s (InstrumentTrees.channelProtocol phaseFinalChannel) ⟨(0 : Fin 1), ()⟩

theorem native_x_square (s : Operational.Experiments.Physical.State) :
    Operational.Experiments.Physical.matrix (nativeX s) =
      xFinalMap (Operational.Experiments.Physical.matrix s) := by
  rw [nativeX, Operational.Experiments.Physical.advance_return,
    Operational.Experiments.Physical.Nominal.channel_protocol_branch, x_final_channel_return]

theorem native_phase_square (s : Operational.Experiments.Physical.State) :
    Operational.Experiments.Physical.matrix (nativePhase s) =
      phaseFinalMap (Operational.Experiments.Physical.matrix s) := by
  rw [nativePhase, Operational.Experiments.Physical.advance_return,
    Operational.Experiments.Physical.Nominal.channel_protocol_branch]
  rfl

def nativePlus : Operational.Experiments.Physical.State :=
  (Operational.Experiments.Physical.Nominal.realize
    WitnessModel.target WitnessModel.target_normalized WitnessModel.control).val

def nativeMixed : Operational.Experiments.Physical.State :=
  (Operational.Experiments.Physical.Nominal.realize WitnessModel.target
    WitnessModel.target_normalized (diagonalDensity WitnessModel.control)).val

theorem native_plus_matrix : Operational.Experiments.Physical.matrix nativePlus = WitnessModel.coherent :=
  Operational.Experiments.Physical.Nominal.realize_matrix
    WitnessModel.target WitnessModel.target_normalized WitnessModel.control

theorem native_mixed_matrix : Operational.Experiments.Physical.matrix nativeMixed = WitnessModel.classical :=
  (Operational.Experiments.Physical.Nominal.realize_matrix WitnessModel.target
    WitnessModel.target_normalized (diagonalDensity WitnessModel.control)).trans
    (dephase_switch WitnessModel.target WitnessModel.control.matrix).symm

theorem native_geometry_return (s : Operational.Experiments.Physical.State) (c : Qubit) :
    Operational.History.ContinuationReadouts.geometry s c =
      (bornFinal identityChoi identityChoi (sectorEffect c)
        (Operational.Experiments.Physical.matrix s)).re := by
  rw [Operational.History.ContinuationReadouts.geometry_return]
  change Operational.History.ContinuationReadouts.processNormalizer
    (Operational.Experiments.Physical.matrix s) c [] [] 0 = _
  rw [Operational.History.ContinuationReadouts.process_normalizer_formula]
  simp [Operational.TrustedLab.Outcomes, Operational.TrustedLab.empty_choi,
    ← Operational.History.Output.identity_choi]

theorem native_bad_future_probabilities :
    Operational.History.ContinuationReadouts.geometry (nativeX nativePlus) 0 = 1 ∧
      Operational.History.ContinuationReadouts.geometry (nativeX nativeMixed) 0 = 1 / 2 := by
  constructor
  · norm_num [native_geometry_return, native_x_square, native_plus_matrix, x_final_future_one]
  · norm_num [native_geometry_return, native_x_square, native_mixed_matrix, x_final_future_half]

theorem native_equal_refinement :
    Operational.History.ContinuationAssembly.q nativePlus =
      Operational.History.ContinuationAssembly.q nativeMixed := by
  apply Operational.Experiments.Physical.matrix_injective
  rw [Operational.History.ContinuationAssembly.q_matrix,
    Operational.History.ContinuationAssembly.q_matrix, native_plus_matrix, native_mixed_matrix]
  exact WitnessModel.equal_dephasing

theorem native_x_split :
    Operational.History.ContinuationAssembly.q (nativeX nativePlus) ≠
      Operational.History.ContinuationAssembly.q (nativeX nativeMixed) := by
  intro h
  have hm := congrArg Operational.Experiments.Physical.matrix h
  simp only [Operational.History.ContinuationAssembly.q_matrix, native_x_square,
    native_plus_matrix, native_mixed_matrix, x_final_outputs_dephased] at hm
  have he := congrArg (bornFinal identityChoi identityChoi (sectorEffect 0)) hm
  rw [x_final_future_one, x_final_future_half] at he
  norm_num at he

theorem native_x_no_coarse_evolution :
    ¬ ∃ F : Operational.Experiments.Physical.State → Operational.Experiments.Physical.State,
      ∀ s, F (Operational.History.ContinuationAssembly.q s) =
        Operational.History.ContinuationAssembly.q (nativeX s) := by
  intro h
  have hf := (descent_iff_fibers Operational.History.ContinuationAssembly.q
    Operational.History.ContinuationAssembly.q_idempotent nativeX).mp h
  exact native_x_split (hf nativePlus nativeMixed native_equal_refinement)

theorem native_phase_descending :
    Operational.History.ContinuationAssembly.q ∘ nativePhase =
      Operational.History.ContinuationAssembly.q ∘ nativePhase ∘
        Operational.History.ContinuationAssembly.q := by
  funext s
  apply Operational.Experiments.Physical.matrix_injective
  simp only [Function.comp_def, Operational.History.ContinuationAssembly.q_matrix,
    native_phase_square, phase_final_all_operators, dephase_idempotent]

/-- Actual switch witnesses, lawful full continuations, and the retained native
identity-laboratory test distinguish future control-zero probabilities1 and1/2. -/
theorem actual_switch_bad_continuation :
    dephase WitnessModel.coherent = dephase WitnessModel.classical ∧
    Continuation.Reachable (xFinalMap WitnessModel.coherent) ∧
    Continuation.Reachable (xFinalMap WitnessModel.classical) ∧
    ProjectorValid (xFinalMap WitnessModel.coherent) ∧
    ProjectorValid (xFinalMap WitnessModel.classical) ∧
    bornFinal identityChoi identityChoi (sectorEffect 0) (xFinalMap WitnessModel.coherent) = 1 ∧
    bornFinal identityChoi identityChoi (sectorEffect 0) (xFinalMap WitnessModel.classical) = 1 / 2 :=
  ⟨WitnessModel.equal_dephasing,
    x_final_reachable _ Recombination.coherent_reachable,
    x_final_reachable _ Recombination.classical_reachable,
    x_final_valid _ (Continuation.reachable_projector_valid _ Recombination.coherent_reachable),
    x_final_valid _ (Continuation.reachable_projector_valid _ Recombination.classical_reachable),
    x_final_future_one, x_final_future_half⟩

end SixBirdsQGGR.Process.ControlDescent

#print axioms SixBirdsQGGR.Process.ControlDescent.full_control_descent
#print axioms SixBirdsQGGR.Process.ControlDescent.control_readout_descent_iff
#print axioms SixBirdsQGGR.Process.ControlDescent.x_complete_positive
#print axioms SixBirdsQGGR.Process.ControlDescent.x_not_descending
#print axioms SixBirdsQGGR.Process.ControlDescent.phase_descending
#print axioms SixBirdsQGGR.Process.ControlDescent.x_final_tensor
#print axioms SixBirdsQGGR.Process.ControlDescent.x_final_formula
#print axioms SixBirdsQGGR.Process.ControlDescent.phase_final_all_operators
#print axioms SixBirdsQGGR.Process.ControlDescent.full_process_descent
#print axioms SixBirdsQGGR.Process.ControlDescent.both_native_parent_returns
#print axioms SixBirdsQGGR.Process.ControlDescent.both_continuation_parent_returns
#print axioms SixBirdsQGGR.Process.ControlDescent.native_bad_future_probabilities
#print axioms SixBirdsQGGR.Process.ControlDescent.native_x_no_coarse_evolution
#print axioms SixBirdsQGGR.Process.ControlDescent.native_phase_descending
#print axioms SixBirdsQGGR.Process.ControlDescent.actual_switch_bad_continuation

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.ControlDescent do throwError "P804 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.ControlDescent.descent_iff_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.fibers_iff_composition, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.controlReadout, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.controlSection, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.control_section, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.control_dephase_return, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.control_idempotent, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.control_readout_dephase, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.control_readout_eq_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.control_readout_descent_iff, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.full_control_descent, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.zKraus, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.z_complete, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.z_map, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.xKraus, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.x_kraus_entry, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_complete, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.xChannel, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.xRecord, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.x_channel_return, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_formula, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_outputs_diagonal, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_trace, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_complete_positive, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.hadamard_one_entry, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.plus_dephased_half_identity, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_plus, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_mixed, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_not_fiber_compatible, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_not_descending, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phaseValue, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.phaseControl, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.phaseMap, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_complete, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phaseChannel, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_channel_return, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_trace, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_complete_positive, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_all_operators, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_descending, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.xFinalKraus, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_tensor, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_complete, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.xFinalChannel, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.xFinalMap, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.z_final_map, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_formula, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_channel_return, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_probability_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_reachable, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_outputs_dephased, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_future_one, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_future_half, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_density_readout, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_not_fiber_compatible, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phaseFinal, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_final_tensor, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_final_complete, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phaseFinalChannel, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.phaseFinalMap, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_final_entry, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_final_all_operators, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_final_descending, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_final_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_final_probability_valid, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_final_reachable, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.phase_final_sector_readout, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.recombination_not_fiber_compatible, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.full_process_descent, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.full_wire_card, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.x_final_no_coarse_evolution, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.recombination_no_coarse_evolution, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.both_native_parent_returns, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.both_continuation_parent_returns, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.nativeX, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.nativePhase, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.native_x_square, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.native_phase_square, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.nativePlus, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.nativeMixed, "DEFINITION"),
    (`SixBirdsQGGR.Process.ControlDescent.native_plus_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.native_mixed_matrix, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.native_geometry_return, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.native_bad_future_probabilities, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.native_equal_refinement, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.native_x_split, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.native_x_no_coarse_evolution, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.native_phase_descending, "THEOREM"),
    (`SixBirdsQGGR.Process.ControlDescent.actual_switch_bad_continuation, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P804 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P804 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P804 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P804 unsafe/partial {n}"
    logInfo m!"P804_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P804 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P804 unexpected axiom {n}"
  logInfo m!"P804_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P804_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P804_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

