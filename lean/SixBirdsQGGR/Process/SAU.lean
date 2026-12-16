import Lean.Util.CollectAxioms
import SixBirdsQGGR.Adequacy.Interface
import SixBirdsQGGR.Process.SignedSAULinearRepair
import SixBirdsQGGR.Process.ValidProcessSpan

/-! SOURCE ONLY. The stable identity-energy interface is applied on the actual
inherited valid-process difference span, with the same signed assay/task.
The two new producer ACTUAL gates remain unpaid at authoring time. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace SixBirdsQGGR.Process.SAU
open SixBirdsNeedles.XiCore
open Operational.Experiments.Physical.Nominal

/-! Reuse the accepted inherited HS structures; introduce no new structure. -/
attribute [local instance] TangentEnergy.spaceNormedAddCommGroup
  TangentEnergy.spaceInnerProductSpace TangentEnergy.spaceFiniteDimensional
  TangentEnergy.spaceCompleteSpace

/-- The actual adapter is an isometric inclusion, without an onto claim. -/
theorem inherited_hs_isometry (x : TangentEnergy.Space) :
    ‖TangentEnergy.inclusion x‖ = ‖x‖ := TangentEnergy.inclusion.norm_map x

theorem inherited_hs_inner (x y : TangentEnergy.Space) :
    inner ℝ x y = (Matrix.trace (TangentEnergy.matrix x * TangentEnergy.matrix y)).re :=
  TangentEnergy.inner_trace x y

/-- This is the represented affine-hull direction space, on the original HS carrier. -/
theorem exact_direction_span (x : TangentEnergy.H) :
    x ∈ TangentEnergy.validProcessDifferenceSpan ↔
      Matrix.trace (HS.toMatrix x) = 0 ∧ FullConstraints (HS.toMatrix x) :=
  ValidProcessSpan.mem_difference_span_iff x

theorem energy_is_identity :
    TangentEnergy.energy = (SixBirdsQGGR.Adequacy.Interface.identityEnergy : TangentEnergy.Space →L[ℝ] TangentEnergy.Space) := rfl

theorem energy_cost_matches (x : TangentEnergy.Space) :
    SixBirdsQGGR.Adequacy.Interface.cost TangentEnergy.energy x = TangentEnergy.cost x := rfl

theorem energy_cost_norm (x : TangentEnergy.Space) :
    SixBirdsQGGR.Adequacy.Interface.cost TangentEnergy.energy x = ‖x‖ ^ 2 := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.identity_cost x

theorem all_probes_null_legal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (T : TangentEnergy.Space →L[ℝ] F) : SixBirdsQGGR.Adequacy.Interface.NullLegal TangentEnergy.energy T := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.identity_null_legal T

theorem whole_tangent_legal : TangentEnergy.energy.kerᗮ = ⊤ := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.identity_legal_space

/-- The stable mixed currency uses the actual target and native probe. -/
theorem native_block : SixBirdsQGGR.Adequacy.Interface.block TangentEnergy.energy TangentEnergy.D TangentEnergy.L =
    TangentEnergy.D ∘L TangentEnergy.L.adjoint := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.block_identity _ _

theorem native_explanation :
    SixBirdsQGGR.Adequacy.Interface.explanation TangentEnergy.energy TangentEnergy.L TangentEnergy.D =
      decoder TangentEnergy.D TangentEnergy.L := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.explanation_identity _ _

theorem native_residual :
    SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy TangentEnergy.L TangentEnergy.D =
      xi TangentEnergy.D TangentEnergy.L := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.residual_identity _ _

theorem native_residual_nonzero :
    SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy TangentEnergy.L TangentEnergy.D ≠ 0 := by
  rw [native_residual]
  exact TangentEnergy.actual_residual_nonzero

/-- Every finite scalar linear supplement uses the actual singular Schur identity. -/
theorem process_schur {m : ℕ}
    (M : TangentEnergy.Space →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy (joint TangentEnergy.L M) TangentEnergy.D =
      SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy TangentEnergy.L TangentEnergy.D -
        SixBirdsQGGR.Adequacy.Interface.conditionalBlock TangentEnergy.energy TangentEnergy.D M TangentEnergy.L ∘L
          pinv (SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy TangentEnergy.L M) ∘L
            (SixBirdsQGGR.Adequacy.Interface.conditionalBlock TangentEnergy.energy TangentEnergy.D M TangentEnergy.L).adjoint := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.schur_chain _ _ _

theorem original_lower_fibers (n m : SignedSAU.Carrier) :
    SignedSAU.lowerView n = SignedSAU.lowerView m ↔
      TangentEnergy.L (TangentEnergy.nativeVector n) =
        TangentEnergy.L (TangentEnergy.nativeVector m) :=
  SignedSAULinearRepair.lower_fibers n m

theorem all_lower_predictors_error_one (g : SignedSAU.Lower → ℝ) :
    1 ≤ max |SignedSAU.task Join.coherent - g (SignedSAU.lowerView Join.coherent)|
      |SignedSAU.task Join.classical - g (SignedSAU.lowerView Join.classical)| :=
  SignedSAU.all_predictor_error_one g

/-- Exact assay expectation realizes this same supplement on every native source. -/
theorem actual_assay_supplement (n : SignedSAU.Carrier) :
    SignedSAULinearRepair.supplement (TangentEnergy.nativeVector n) =
      SignedSAULinearRepair.assayCoordinates n := SignedSAULinearRepair.supplement_native_value n

theorem repaired_interface_zero :
    SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy
      (joint TangentEnergy.L SignedSAULinearRepair.supplement) TangentEnergy.D = 0 := by
  rw [energy_is_identity, SixBirdsQGGR.Adequacy.Interface.residual_identity]
  exact SignedSAULinearRepair.supplement_exact

/-- Restore the original signed target with its actual 31/16 offset. -/
theorem interface_decoder_task (n : SignedSAU.Carrier) :
    (31 / 16 : ℝ) +
      (SixBirdsQGGR.Adequacy.Interface.explanation TangentEnergy.energy
        (joint TangentEnergy.L SignedSAULinearRepair.supplement) TangentEnergy.D
          (SignedSAULinearRepair.observedAssay n)) 0 = SignedSAU.task n := by
  rw [energy_is_identity, SixBirdsQGGR.Adequacy.Interface.explanation_identity,
    ← SignedSAULinearRepair.classical_offset_value]
  change SignedSAULinearRepair.repairedReadout (SignedSAULinearRepair.observedAssay n) = _
  exact SignedSAULinearRepair.repaired_native_task n

theorem interface_decoder_assay (n : SignedSAU.Carrier) :
    (31 / 16 : ℝ) +
      (SixBirdsQGGR.Adequacy.Interface.explanation TangentEnergy.energy
        (joint TangentEnergy.L SignedSAULinearRepair.supplement) TangentEnergy.D
          (SignedSAULinearRepair.observedAssay n)) 0 =
      SignedSAU.expectation SignedSAU.actualAnswer n := by
  rw [SignedSAU.actual_answer_task]
  exact interface_decoder_task n

theorem explicit_schur_zero :
    SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy TangentEnergy.L TangentEnergy.D -
      SixBirdsQGGR.Adequacy.Interface.conditionalBlock TangentEnergy.energy TangentEnergy.D
        SignedSAULinearRepair.supplement TangentEnergy.L ∘L
        pinv (SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy TangentEnergy.L SignedSAULinearRepair.supplement) ∘L
          (SixBirdsQGGR.Adequacy.Interface.conditionalBlock TangentEnergy.energy TangentEnergy.D
            SignedSAULinearRepair.supplement TangentEnergy.L).adjoint = 0 := by
  rw [← process_schur SignedSAULinearRepair.supplement]
  exact repaired_interface_zero

theorem same_hidden_rank_one :
    MinimumRepair.hiddenRank TangentEnergy.L.toLinearMap TangentEnergy.D.toLinearMap = 1 :=
  SignedSAULinearRepair.hidden_rank_one

theorem every_interface_repair_at_least_one {m : ℕ}
    (M : TangentEnergy.Space →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hz : SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy (joint TangentEnergy.L M) TangentEnergy.D = 0) :
    1 ≤ m := by
  rw [energy_is_identity, SixBirdsQGGR.Adequacy.Interface.residual_identity] at hz
  exact SignedSAULinearRepair.any_exact_repair_at_least_one M hz

theorem attained_one_output :
    SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy
        (joint TangentEnergy.L SignedSAULinearRepair.supplement) TangentEnergy.D = 0 ∧
      ∀ (m : ℕ) (M : TangentEnergy.Space →L[ℝ] EuclideanSpace ℝ (Fin m)),
        SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy (joint TangentEnergy.L M) TangentEnergy.D = 0 → 1 ≤ m :=
  ⟨repaired_interface_zero,fun _ M hz => every_interface_repair_at_least_one M hz⟩

/-- Six SAU fields and the stable linear return refer to exactly the same task/data. -/
theorem same_task_certificate (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε < 1) :
    SignedSAU.Certificate (SignedSAU.profile ε) SignedSAU.witnessBridge SignedSAU.actualAnswer ∧
      (∀ n : SignedSAU.Carrier,
        SignedSAULinearRepair.supplement (TangentEnergy.nativeVector n) =
          SignedSAULinearRepair.assayCoordinates n) ∧
      SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy
        (joint TangentEnergy.L SignedSAULinearRepair.supplement) TangentEnergy.D = 0 ∧
      (∀ n : SignedSAU.Carrier, (31 / 16 : ℝ) +
        (SixBirdsQGGR.Adequacy.Interface.explanation TangentEnergy.energy
          (joint TangentEnergy.L SignedSAULinearRepair.supplement) TangentEnergy.D
            (SignedSAULinearRepair.observedAssay n)) 0 = SignedSAU.task n) ∧
      (∀ (m : ℕ) (M : TangentEnergy.Space →L[ℝ] EuclideanSpace ℝ (Fin m)),
        SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy (joint TangentEnergy.L M) TangentEnergy.D = 0 → 1 ≤ m) :=
  ⟨SignedSAU.certificate ε h0 h1,actual_assay_supplement,repaired_interface_zero,
    interface_decoder_task,fun _ M hz => every_interface_repair_at_least_one M hz⟩

/-! Interface controls are exercised on this actual represented tangent space. -/
theorem zero_target_control :
    SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy TangentEnergy.L
      (0 : TangentEnergy.Space →L[ℝ] EuclideanSpace ℝ (Fin 1)) = 0 := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.zero_target_control TangentEnergy.L

theorem duplicate_native_control :
    SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy (joint TangentEnergy.L TangentEnergy.L) TangentEnergy.D =
      SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy TangentEnergy.L TangentEnergy.D := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.duplicate_control _ _

theorem identity_refinement_control :
    SixBirdsQGGR.Adequacy.Interface.residual TangentEnergy.energy (ContinuousLinearMap.id ℝ TangentEnergy.Space) TangentEnergy.D = 0 := by
  rw [energy_is_identity]
  exact SixBirdsQGGR.Adequacy.Interface.identity_native_control TangentEnergy.D

theorem zero_energy_null_legal_control :
    SixBirdsQGGR.Adequacy.Interface.NullLegal (0 : TangentEnergy.Space →L[ℝ] TangentEnergy.Space) TangentEnergy.D ↔
      TangentEnergy.D = 0 := SixBirdsQGGR.Adequacy.Interface.zero_energy_null_legal_iff TangentEnergy.D

theorem zero_energy_rejects_actual_target :
    ¬ SixBirdsQGGR.Adequacy.Interface.NullLegal (0 : TangentEnergy.Space →L[ℝ] TangentEnergy.Space) TangentEnergy.D := by
  intro h
  have hd : TangentEnergy.D = 0 := zero_energy_null_legal_control.mp h
  apply TangentEnergy.actual_residual_nonzero
  rw [hd]
  exact TangentEnergy.zero_target_control

theorem zero_energy_cost_control (x : TangentEnergy.Space) :
    SixBirdsQGGR.Adequacy.Interface.cost (0 : TangentEnergy.Space →L[ℝ] TangentEnergy.Space) x = 0 :=
  SixBirdsQGGR.Adequacy.Interface.zero_energy_cost x

end SixBirdsQGGR.Process.SAU

#print axioms SixBirdsQGGR.Process.SAU.exact_direction_span
#print axioms SixBirdsQGGR.Process.SAU.energy_is_identity
#print axioms SixBirdsQGGR.Process.SAU.all_probes_null_legal
#print axioms SixBirdsQGGR.Process.SAU.native_residual
#print axioms SixBirdsQGGR.Process.SAU.process_schur
#print axioms SixBirdsQGGR.Process.SAU.all_lower_predictors_error_one
#print axioms SixBirdsQGGR.Process.SAU.interface_decoder_task
#print axioms SixBirdsQGGR.Process.SAU.explicit_schur_zero
#print axioms SixBirdsQGGR.Process.SAU.every_interface_repair_at_least_one
#print axioms SixBirdsQGGR.Process.SAU.same_task_certificate
#print axioms SixBirdsQGGR.Process.SAU.zero_energy_rejects_actual_target

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Process.SAU do throwError "P942 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Process.SAU.inherited_hs_isometry, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.inherited_hs_inner, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.exact_direction_span, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.energy_is_identity, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.energy_cost_matches, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.energy_cost_norm, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.all_probes_null_legal, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.whole_tangent_legal, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.native_block, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.native_explanation, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.native_residual, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.native_residual_nonzero, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.process_schur, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.original_lower_fibers, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.all_lower_predictors_error_one, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.actual_assay_supplement, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.repaired_interface_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.interface_decoder_task, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.interface_decoder_assay, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.explicit_schur_zero, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.same_hidden_rank_one, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.every_interface_repair_at_least_one, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.attained_one_output, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.same_task_certificate, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.zero_target_control, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.duplicate_native_control, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.identity_refinement_control, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.zero_energy_null_legal_control, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.zero_energy_rejects_actual_target, "THEOREM"),
    (`SixBirdsQGGR.Process.SAU.zero_energy_cost_control, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P942 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P942 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P942 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P942 unsafe/partial {n}"
    logInfo m!"P942_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P942 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P942 unexpected axiom {n}"
  logInfo m!"P942_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P942_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P942_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

