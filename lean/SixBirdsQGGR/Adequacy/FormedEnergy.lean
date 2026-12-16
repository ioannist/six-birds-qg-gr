import Lean.Util.CollectAxioms
import SixBirdsQGGR.Adequacy.Interface

/-! SOURCE ONLY. The genuine future Interface producer must be checked before
this consumer can be checked. A is an independently supplied continuous linear
equivalence. C=A.adjoint*A is constructed ENERGY, not an assumed covariance,
square root, currency equality or adequacy law. No singular quotient is used. -/
noncomputable section
open scoped InnerProductSpace InnerProduct
namespace SixBirdsQGGR.Adequacy.FormedEnergy
open SixBirdsNeedles.XiCore
open SixBirdsQGGR.Adequacy.Interface

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

local instance completeE : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance completeF : CompleteSpace F := FiniteDimensional.complete ℝ F
local instance completeG : CompleteSpace G := FiniteDimensional.complete ℝ G
local instance completeH : CompleteSpace H := FiniteDimensional.complete ℝ H

def energy (A : E ≃L[ℝ] E) : E →L[ℝ] E := (A : E →L[ℝ] E).adjoint ∘L A

def inverseEnergy (A : E ≃L[ℝ] E) : E →L[ℝ] E :=
  (A.symm : E →L[ℝ] E) ∘L (A.symm : E →L[ℝ] E).adjoint

def whiten (A : E ≃L[ℝ] E) (T : E →L[ℝ] F) : E →L[ℝ] F :=
  T ∘L (A.symm : E →L[ℝ] E)

theorem energy_cost (A : E ≃L[ℝ] E) (u : E) : cost (energy A) u = ‖A u‖ ^ 2 := by
  change ⟪u,(A : E →L[ℝ] E).adjoint (A u)⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪A u,A u⟫_ℝ = ‖A u‖ ^ 2
  exact real_inner_self_eq_norm_sq _

theorem energy_cost_nonnegative (A : E ≃L[ℝ] E) (u : E) : 0 ≤ cost (energy A) u := by
  rw [energy_cost]
  exact sq_nonneg _

theorem energy_cost_zero_iff (A : E ≃L[ℝ] E) (u : E) :
    cost (energy A) u = 0 ↔ u = 0 := by
  rw [energy_cost, sq_eq_zero_iff, norm_eq_zero]
  exact A.map_eq_zero_iff

theorem energy_self_adjoint (A : E ≃L[ℝ] E) : (energy A).adjoint = energy A := by
  simp [energy, ContinuousLinearMap.adjoint_comp]

theorem energy_nonnegative (A : E ≃L[ℝ] E) : Loewner 0 (energy A) := by
  intro u
  simpa [cost] using energy_cost_nonnegative A u

theorem energy_kernel (A : E ≃L[ℝ] E) : (energy A).ker = ⊥ := by
  ext u
  constructor
  · intro hu
    have hc : cost (energy A) u = 0 := by
      change ⟪u,energy A u⟫_ℝ = 0
      rw [show energy A u = 0 from hu, inner_zero_right]
    exact (energy_cost_zero_iff A u).mp hc
  · intro hu
    change u = 0 at hu
    simp [hu]

theorem energy_legal_space (A : E ≃L[ℝ] E) : (energy A).kerᗮ = ⊤ := by
  rw [energy_kernel]
  simp

theorem energy_null_legal (A : E ≃L[ℝ] E) (T : E →L[ℝ] F) : NullLegal (energy A) T := by
  unfold NullLegal
  rw [energy_kernel]
  exact bot_le

theorem inverse_adjoint_right (A : E ≃L[ℝ] E) :
    (A : E →L[ℝ] E).adjoint ∘L (A.symm : E →L[ℝ] E).adjoint =
      ContinuousLinearMap.id ℝ E := by
  have h := congrArg ContinuousLinearMap.adjoint (ContinuousLinearEquiv.coe_symm_comp_coe A)
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using h

theorem inverse_adjoint_left (A : E ≃L[ℝ] E) :
    (A.symm : E →L[ℝ] E).adjoint ∘L (A : E →L[ℝ] E).adjoint =
      ContinuousLinearMap.id ℝ E := by
  have h := congrArg ContinuousLinearMap.adjoint (ContinuousLinearEquiv.coe_comp_coe_symm A)
  simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] using h

theorem energy_inverse_right (A : E ≃L[ℝ] E) :
    energy A ∘L inverseEnergy A = ContinuousLinearMap.id ℝ E := by
  calc
    energy A ∘L inverseEnergy A =
        ((A : E →L[ℝ] E).adjoint ∘L
          ((A : E →L[ℝ] E) ∘L (A.symm : E →L[ℝ] E))) ∘L
            (A.symm : E →L[ℝ] E).adjoint := by
      simp only [energy, inverseEnergy, ContinuousLinearMap.comp_assoc]
    _ = ContinuousLinearMap.id ℝ E := by
      rw [ContinuousLinearEquiv.coe_comp_coe_symm]
      simpa using inverse_adjoint_right A

theorem energy_inverse_left (A : E ≃L[ℝ] E) :
    inverseEnergy A ∘L energy A = ContinuousLinearMap.id ℝ E := by
  calc
    inverseEnergy A ∘L energy A =
        ((A.symm : E →L[ℝ] E) ∘L
          ((A.symm : E →L[ℝ] E).adjoint ∘L (A : E →L[ℝ] E).adjoint)) ∘L
            (A : E →L[ℝ] E) := by
      simp only [energy, inverseEnergy, ContinuousLinearMap.comp_assoc]
    _ = ContinuousLinearMap.id ℝ E := by
      rw [inverse_adjoint_left]
      simp

/-- All four actual Penrose equations follow from these two inverse laws. -/
theorem energy_pinv (A : E ≃L[ℝ] E) : pinv (energy A) = inverseEnergy A := by
  symm
  apply pinv_unique (energy A) (inverseEnergy A)
  · rw [energy_inverse_left]
    simp
  · rw [energy_inverse_right]
    simp
  · rw [energy_inverse_right]
    simp
  · rw [energy_inverse_left]
    simp

/-- Derived mixed currencies; no desired transport identity is supplied. -/
theorem block_whiten (A : E ≃L[ℝ] E) (T : E →L[ℝ] G) (S : E →L[ℝ] F) :
    block (energy A) T S = (whiten A T) ∘L (whiten A S).adjoint := by
  simp only [block, energy_pinv, inverseEnergy, whiten,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

theorem explanation_whiten (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    explanation (energy A) L D = decoder (whiten A D) (whiten A L) := by
  simp only [explanation, block_whiten, decoder, gram, ContinuousLinearMap.comp_assoc]

theorem residual_whiten (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D = xi (whiten A D) (whiten A L) := by
  simp only [_root_.SixBirdsQGGR.Adequacy.Interface.residual, block_whiten, explanation_whiten, xi, gram,
    ContinuousLinearMap.comp_assoc]

theorem conditional_whiten (A : E ≃L[ℝ] E) (D : E →L[ℝ] G)
    (M : E →L[ℝ] H) (L : E →L[ℝ] F) :
    conditionalBlock (energy A) D M L = conditionalCross (whiten A D) (whiten A M) (whiten A L) := by
  simp only [conditionalBlock, block_whiten, explanation_whiten, conditionalCross,
    ContinuousLinearMap.comp_assoc]

theorem whiten_joint (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (M : E →L[ℝ] H) :
    whiten A (joint L M) = joint (whiten A L) (whiten A M) := by
  ext u
  rfl

theorem whiten_postcompose (A : E ≃L[ℝ] E) (B : F →L[ℝ] G) (L : E →L[ℝ] F) :
    whiten A (B ∘L L) = B ∘L whiten A L := by
  ext u
  rfl

theorem whiten_injective (A : E ≃L[ℝ] E) (T S : E →L[ℝ] F) :
    whiten A T = whiten A S ↔ T = S := by
  constructor
  · intro h
    ext u
    have hu := congrArg (fun Q : E →L[ℝ] F => Q (A u)) h
    simpa [whiten] using hu
  · rintro rfl
    rfl

theorem whiten_range (A : E ≃L[ℝ] E) (T : E →L[ℝ] F) : (whiten A T).range = T.range := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨A.symm u,rfl⟩
  · rintro ⟨u,rfl⟩
    refine ⟨A u,?_⟩
    change T (A.symm (A u)) = T u
    rw [A.symm_apply_apply]

theorem whiten_kernel_criterion (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    (whiten A L).ker ≤ (whiten A D).ker ↔ L.ker ≤ D.ker := by
  constructor
  · intro h u hu
    have hl : A u ∈ (whiten A L).ker := by
      change L (A.symm (A u)) = 0
      simpa using hu
    have hd := h hl
    change D (A.symm (A u)) = 0 at hd
    simpa using hd
  · intro h u hu
    change D (A.symm u) = 0
    exact h hu

theorem weighted_projection (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D = gram (whiten A D ∘L (whiten A L).ker.starProjection) := by
  rw [residual_whiten, projection_identity]
  rfl

theorem weighted_nonnegative (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    Loewner 0 (_root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D) := by
  rw [residual_whiten]
  exact xi_nonneg _ _

theorem weighted_zero_iff_kernel (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D = 0 ↔ L.ker ≤ D.ker := by
  have h := exact_adequacy (whiten A D) (whiten A L)
  rw [residual_whiten]
  exact (h.1.trans (h.2.1.trans h.2.2)).trans (whiten_kernel_criterion A L D)

theorem weighted_zero_iff_factor (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D = 0 ↔ ∃ B : F →L[ℝ] G, D = B ∘L L := by
  exact (weighted_zero_iff_kernel A L D).trans ((exact_adequacy D L).2.2.symm)

theorem weighted_zero_iff_explanation (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D = 0 ↔ D = explanation (energy A) L D ∘L L := by
  calc
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D = 0 ↔ xi (whiten A D) (whiten A L) = 0 := by rw [residual_whiten]
    _ ↔ whiten A D = decoder (whiten A D) (whiten A L) ∘L whiten A L :=
      (exact_adequacy (whiten A D) (whiten A L)).1
    _ ↔ whiten A D = whiten A (explanation (energy A) L D ∘L L) := by
      rw [whiten_postcompose, explanation_whiten]
    _ ↔ D = explanation (energy A) L D ∘L L := whiten_injective A _ _

theorem weighted_schur_chain (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G)
    (M : E →L[ℝ] H) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) (joint L M) D = _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D -
      conditionalBlock (energy A) D M L ∘L pinv (_root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L M) ∘L
        (conditionalBlock (energy A) D M L).adjoint := by
  simpa only [residual_whiten, conditional_whiten, whiten_joint] using
    chain_rule (whiten A D) (whiten A L) (whiten A M)

theorem weighted_extension_decreases (A : E ≃L[ℝ] E) (L : E →L[ℝ] F)
    (D : E →L[ℝ] G) (M : E →L[ℝ] H) :
    Loewner (_root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) (joint L M) D) (_root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D) := by
  simpa only [residual_whiten, whiten_joint] using
    extension_monotone (whiten A D) (whiten A L) (whiten A M)

theorem weighted_saturation (A : E ≃L[ℝ] E) (L : E →L[ℝ] F)
    (D : E →L[ℝ] G) (B : F →L[ℝ] H) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) (joint L (B ∘L L)) D = _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D := by
  simpa only [residual_whiten, whiten_joint, whiten_postcompose] using
    same_family_saturation (whiten A D) (whiten A L) B

def minimumLift (A : E ≃L[ℝ] E) (T : E →L[ℝ] F) (z : F) : E :=
  A.symm (pinv (whiten A T) z)

theorem minimum_lift_cost (A : E ≃L[ℝ] E) (T : E →L[ℝ] F) (z : F) :
    cost (energy A) (minimumLift A T z) = ‖pinv (whiten A T) z‖ ^ 2 := by
  rw [energy_cost]
  simp only [minimumLift, A.apply_symm_apply]

theorem minimum_lift_attains (A : E ≃L[ℝ] E) (T : E →L[ℝ] F) (z : F) (hz : z ∈ T.range) :
    T (minimumLift A T z) = z ∧ ∀ u, T u = z →
      cost (energy A) (minimumLift A T z) ≤ cost (energy A) u := by
  have hzw : z ∈ (whiten A T).range := by rw [whiten_range]; exact hz
  obtain ⟨hp,hn⟩ := pinv_minimum_norm (whiten A T) hzw
  refine ⟨hp,?_⟩
  intro u hu
  have huw : whiten A T (A u) = z := by simpa [whiten] using hu
  have hb := hn (A u) huw
  rw [minimum_lift_cost, energy_cost]
  nlinarith [norm_nonneg (pinv (whiten A T) z), norm_nonneg (A u)]

theorem minimum_lift_currency (A : E ≃L[ℝ] E) (T : E →L[ℝ] F) (z : F) (hz : z ∈ T.range) :
    cost (energy A) (minimumLift A T z) = ⟪z,pinv (block (energy A) T T) z⟫_ℝ := by
  have hzw : z ∈ (whiten A T).range := by rw [whiten_range]; exact hz
  rw [minimum_lift_cost, block_whiten]
  exact (minimum_spend_gram (whiten A T) hzw).symm

theorem hidden_range_whiten (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    LinearMap.range (MinimumRepair.hiddenMap (whiten A L).toLinearMap (whiten A D).toLinearMap) =
      LinearMap.range (MinimumRepair.hiddenMap L.toLinearMap D.toLinearMap) := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨⟨A.symm u.val,?_⟩,rfl⟩
    exact u.property
  · rintro ⟨u,rfl⟩
    refine ⟨⟨A u.val,?_⟩,?_⟩
    · change L (A.symm (A u.val)) = 0
      simpa using u.property
    · change D (A.symm (A u.val)) = D u.val
      rw [A.symm_apply_apply]

theorem hidden_rank_whiten (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    MinimumRepair.hiddenRank (whiten A L).toLinearMap (whiten A D).toLinearMap =
      MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap := by
  unfold MinimumRepair.hiddenRank
  rw [hidden_range_whiten]

def repair {k r : ℕ} (A : E ≃L[ℝ] E) (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (idx : Fin r → Fin k) :
    E →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  MinimumRepair.addedMeasurement (whiten A L) (whiten A D) idx ∘L (A : E →L[ℝ] E)

theorem whiten_repair {k r : ℕ} (A : E ≃L[ℝ] E) (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (idx : Fin r → Fin k) :
    whiten A (repair A L D idx) = MinimumRepair.addedMeasurement (whiten A L) (whiten A D) idx := by
  simp [whiten, repair, ContinuousLinearMap.comp_assoc]

/-- The SAME original-carrier supplement uses exactly the original hidden rank. -/
theorem attained_weighted_repair {k : ℕ} (A : E ≃L[ℝ] E) (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ idx : Fin (MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap) ↪ Fin k,
      LinearIndependent ℝ
        (MinimumRepair.coordinateRows (MinimumRepair.residualCoordinates (whiten A L) (whiten A D)) ∘ idx) ∧
      _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) (joint L (repair A L D idx)) D = 0 := by
  have h := MinimumRepair.exists_minimum_repair (whiten A L) (whiten A D)
  rw [hidden_rank_whiten] at h
  obtain ⟨idx,hi,hz⟩ := h
  refine ⟨idx,hi,?_⟩
  rw [residual_whiten, whiten_joint, whiten_repair]
  exact hz

theorem every_weighted_repair_lower_bound {k m : ℕ} (A : E ≃L[ℝ] E) (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (M : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hz : _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) (joint L M) D = 0) :
    MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap ≤ m := by
  apply every_exact_repair_lower_bound L D M
  exact (zero_iff_kernel (joint L M) D).mpr ((weighted_zero_iff_kernel A (joint L M) D).mp hz)

theorem attained_weighted_schur_repair {k : ℕ} (A : E ≃L[ℝ] E) (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ idx : Fin (MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap) ↪ Fin k,
      LinearIndependent ℝ
        (MinimumRepair.coordinateRows (MinimumRepair.residualCoordinates (whiten A L) (whiten A D)) ∘ idx) ∧
      _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D - conditionalBlock (energy A) D (repair A L D idx) L ∘L
        pinv (_root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L (repair A L D idx)) ∘L
          (conditionalBlock (energy A) D (repair A L D idx) L).adjoint = 0 := by
  obtain ⟨idx,hi,hz⟩ := attained_weighted_repair A L D
  refine ⟨idx,hi,?_⟩
  rw [← weighted_schur_chain]
  exact hz

theorem identity_energy_control : energy (ContinuousLinearEquiv.refl ℝ E) = identityEnergy := by
  simp [energy, identityEnergy]

theorem identity_whiten_control (T : E →L[ℝ] F) : whiten (ContinuousLinearEquiv.refl ℝ E) T = T := by
  simp [whiten]

theorem zero_target_control (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L (0 : E →L[ℝ] G) = 0 := by
  apply (weighted_zero_iff_kernel A L 0).mpr
  intro u _hu
  simp

theorem duplicate_control (A : E ≃L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) (joint L L) D = _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) L D := by
  simpa using weighted_saturation A L D (ContinuousLinearMap.id ℝ F)

theorem identity_native_control (A : E ≃L[ℝ] E) (D : E →L[ℝ] G) :
    _root_.SixBirdsQGGR.Adequacy.Interface.residual (energy A) (ContinuousLinearMap.id ℝ E) D = 0 := by
  apply (weighted_zero_iff_kernel A _ D).mpr
  intro u hu
  change u = 0 at hu
  simp [hu]

end SixBirdsQGGR.Adequacy.FormedEnergy

#print axioms SixBirdsQGGR.Adequacy.FormedEnergy.energy_pinv
#print axioms SixBirdsQGGR.Adequacy.FormedEnergy.block_whiten
#print axioms SixBirdsQGGR.Adequacy.FormedEnergy.weighted_zero_iff_explanation
#print axioms SixBirdsQGGR.Adequacy.FormedEnergy.weighted_schur_chain
#print axioms SixBirdsQGGR.Adequacy.FormedEnergy.minimum_lift_attains
#print axioms SixBirdsQGGR.Adequacy.FormedEnergy.attained_weighted_repair
#print axioms SixBirdsQGGR.Adequacy.FormedEnergy.every_weighted_repair_lower_bound

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Adequacy.FormedEnergy do throwError "P938 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Adequacy.FormedEnergy.completeE, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.completeF, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.completeG, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.completeH, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.inverseEnergy, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.whiten, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_cost, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_cost_nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_cost_zero_iff, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_self_adjoint, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_kernel, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_legal_space, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_null_legal, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.inverse_adjoint_right, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.inverse_adjoint_left, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_inverse_right, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_inverse_left, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.energy_pinv, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.block_whiten, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.explanation_whiten, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.residual_whiten, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.conditional_whiten, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.whiten_joint, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.whiten_postcompose, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.whiten_injective, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.whiten_range, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.whiten_kernel_criterion, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.weighted_projection, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.weighted_nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.weighted_zero_iff_kernel, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.weighted_zero_iff_factor, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.weighted_zero_iff_explanation, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.weighted_schur_chain, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.weighted_extension_decreases, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.weighted_saturation, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.minimumLift, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.minimum_lift_cost, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.minimum_lift_attains, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.minimum_lift_currency, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.hidden_range_whiten, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.hidden_rank_whiten, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.repair, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.whiten_repair, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.attained_weighted_repair, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.every_weighted_repair_lower_bound, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.attained_weighted_schur_repair, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.identity_energy_control, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.identity_whiten_control, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.zero_target_control, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.duplicate_control, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.FormedEnergy.identity_native_control, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P938 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P938 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P938 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P938 unsafe/partial {n}"
    logInfo m!"P938_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P938 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P938 unexpected axiom {n}"
  logInfo m!"P938_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P938_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P938_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

