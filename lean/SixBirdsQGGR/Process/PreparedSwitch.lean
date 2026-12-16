import SixBirdsQGGR.Process.QuantumFinalCompletion
import SixBirdsQGGR.Operational.HistoryInstrumentTrees
import SixBirdsQGGR.Foundation.Heisenberg

noncomputable section
open scoped BigOperators ComplexOrder
namespace SixBirdsQGGR.Process.CausalCompletion
open Operational.History.Output

variable {X Y A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- Classical ordered A/B devices and a subsequently prepared quantum F state.
F's preparation has no final-setting argument, so every final continuation sees
one common density. Unknown calibrated device meanings are not part of this class. -/
structure PreparedSampler (X Y A B : Type*) [Fintype A] [Fintype B] where
  weight : ℝ
  nonnegative : 0 ≤ weight
  le_one : weight ≤ 1
  ab : ABKernel X Y A B
  ba : ABKernel Y X B A
  final : X → Y → A → B → Density Final

def PreparedSampler.mass (K : PreparedSampler X Y A B) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  K.weight * K.ab.joint x y a b + (1-K.weight) * K.ba.joint y x b a

def PreparedSampler.output (K : PreparedSampler X Y A B) (x : X) (y : Y) (a : A) (b : B) : CMatrix Final Final :=
  K.mass x y a b • (K.final x y a b).matrix

theorem PreparedSampler.mass_nonnegative (K : PreparedSampler X Y A B) (x y a b) :
    0 ≤ K.mass x y a b :=
  add_nonneg (mul_nonneg K.nonnegative (K.ab.joint_nonnegative _ _ _ _))
    (mul_nonneg (sub_nonneg.mpr K.le_one) (K.ba.joint_nonnegative _ _ _ _))

theorem PreparedSampler.mass_normalized (K : PreparedSampler X Y A B) (x y) :
    (∑ a, ∑ b, K.mass x y a b) = 1 := by
  simp only [PreparedSampler.mass,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [K.ab.joint_normalized]
  have hba : (∑ a, ∑ b, K.ba.joint y x b a) = 1 := by
    rw [Finset.sum_comm]
    exact K.ba.joint_normalized _ _
  rw [hba]
  ring

theorem PreparedSampler.output_positive (K : PreparedSampler X Y A B) (x y a b) :
    (K.output x y a b).PosSemidef :=
  (K.final x y a b).positive.smul (K.mass_nonnegative _ _ _ _)

theorem PreparedSampler.output_mass (K : PreparedSampler X Y A B) (x y a b) :
    CausalCompletion.mass (K.output x y a b) = K.mass x y a b := by
  simp [CausalCompletion.mass,PreparedSampler.output,Matrix.trace_smul,(K.final x y a b).trace_one,
    Complex.real_smul]

theorem PreparedSampler.output_normalized (K : PreparedSampler X Y A B) (x y) :
    (∑ a, ∑ b, CausalCompletion.mass (K.output x y a b)) = 1 := by
  simp_rw [K.output_mass]
  exact K.mass_normalized _ _

variable (ψ : Qubit → ℂ) (hψ : Normalized ψ) (ρ : Density Qubit)
  (M : X → A → Choi) (N : Y → B → Choi)
  (hpM : ∀ x a, (M x a).PosSemidef) (hpN : ∀ y b, (N y b).PosSemidef)
  (htM : ∀ x, ChoiTP (∑ a, M x a)) (htN : ∀ y, ChoiTP (∑ b, N y b))

/-- Explicit fallback |00><00| on the unchanged four-dimensional final input. -/
def finalFallback : Density Final := Density.tensor (sectorDensity 0) (sectorDensity 0)

def preparedSwitch : PreparedSampler X Y A B where
  weight := (ρ.matrix 0 0).re
  nonnegative := (control_weight_interval ρ).1
  le_one := (control_weight_interval ρ).2
  ab := switchAB ψ hψ M N hpM hpN htM htN
  ba := switchBA ψ hψ M N hpM hpN htM htN
  final := finalDensity ψ ρ M N hpM hpN finalFallback

theorem preparedSwitch_output_return (x y a b) :
    (preparedSwitch ψ hψ ρ M N hpM hpN htM htN).output x y a b =
      processOutput (M x a) (N y b) (switch ψ ρ.matrix) :=
  prepared_final_return ψ hψ ρ M N hpM hpN htM htN finalFallback x y a b

theorem preparedSwitch_selector :
    (preparedSwitch ψ hψ ρ M N hpM hpN htM htN).weight = (ρ.matrix 0 0).re := rfl

theorem preparedSwitch_effect_return (x y a b) (E : CMatrix Final Final) :
    Matrix.trace (E * (preparedSwitch ψ hψ ρ M N hpM hpN htM htN).output x y a b) =
      bornFinal (M x a) (N y b) E (switch ψ ρ.matrix) := by
  rw [preparedSwitch_output_return,process_output_pairing]

/-- One constructed final state returns every arbitrary finite adaptive F tree,
including the entire quantum output on each labelled selected path. -/
theorem preparedSwitch_tree_return (x y a b) (T : InstrumentTrees.Protocol)
    (l : InstrumentTrees.Leaves T) :
    treeLeaf T l ((preparedSwitch ψ hψ ρ M N hpM hpN htM htN).output x y a b) =
      processOutput (M x a) (N y b) (InstrumentTrees.branch T l (switch ψ ρ.matrix)) := by
  rw [preparedSwitch_output_return,tree_leaf_return]

/-- Every finite chronological nonselective F word also returns its full matrix. -/
theorem preparedSwitch_future_return (x y a b) (u : List (KrausChannel Final)) :
    evolveWord ((preparedSwitch ψ hψ ρ M N hpM hpN htM htN).output x y a b) u =
      processOutput (M x a) (N y b) (Continuation.run (switch ψ ρ.matrix) u) := by
  rw [preparedSwitch_output_return,process_output_future]

/-- The sampling interpretation of the tree return: weighted final conditional
density after the exact selected continuation has the original full output. -/
theorem preparedSwitch_weighted_tree_return (x y a b) (T : InstrumentTrees.Protocol)
    (l : InstrumentTrees.Leaves T) :
    (preparedSwitch ψ hψ ρ M N hpM hpN htM htN).mass x y a b •
      treeLeaf T l ((preparedSwitch ψ hψ ρ M N hpM hpN htM htN).final x y a b).matrix =
      processOutput (M x a) (N y b) (InstrumentTrees.branch T l (switch ψ ρ.matrix)) := by
  rw [← preparedSwitch_tree_return ψ hψ ρ M N hpM hpN htM htN x y a b T l]
  simp only [treeLeaf,evolve_return,PreparedSampler.output]
  exact ((HS.krausLinear (InstrumentTrees.operator T l)).map_smul _ _).symm

/-- Arbitrary rectangular selected CP continuations, including compressed finite
controller paths with changing output carrier, retain the entire output matrix. -/
theorem preparedSwitch_rectangular_return {J R : Type*} [Fintype J] [Fintype R]
    (x y a b) (K : R → CMatrix J Final) :
    (preparedSwitch ψ hψ ρ M N hpM hpN htM htN).mass x y a b •
      krausMap K ((preparedSwitch ψ hψ ρ M N hpM hpN htM htN).final x y a b).matrix =
      krausMap K (processOutput (M x a) (N y b) (switch ψ ρ.matrix)) := by
  rw [← preparedSwitch_output_return ψ hψ ρ M N hpM hpN htM htN x y a b]
  exact ((HS.krausLinear K).map_smul _ _).symm

/-- The exclusion already holds for equality of operational real probabilities;
it does not require a separately assumed equality of complex trace encodings. -/
theorem no_trusted_cone_real_frame_match :
    ¬ ∃ W : CMatrix Wire Wire, CausalCone W ∧
      ∀ r : ProductFrame.Settings, ∀ a b f : Qubit,
        (MeasurementReturn.probability r a b f W).re =
          frameSampler.joint r.1 r.2.1 r.2.2 a b f := by
  rintro ⟨W,hW,h⟩
  have hp := (Complex.nonneg_iff.mp (MeasurementReturn.measured_cone_bound W hW)).1
  have hs : (MeasurementReturn.measured WitnessModel.witness W).re =
      ∑ r : ProductFrame.Settings, (8*(ProductFrame.coefficient WitnessModel.witness r).re) *
        frameSampler.joint r.1 r.2.1 r.2.2 0 0 0 := by
    simp only [MeasurementReturn.measured,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h]
  rw [frameSampler_negative_statistic] at hs
  rw [hs] at hp
  norm_num at hp

end SixBirdsQGGR.Process.CausalCompletion
