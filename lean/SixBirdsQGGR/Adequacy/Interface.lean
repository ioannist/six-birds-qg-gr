import Lean.Util.CollectAxioms
import SixBirdsQGGR.Adequacy.LinearRepair

/-! SOURCE candidate: stable energy/probe interface for the chosen real Hilbert
inner product, with constructed C=id. Raw C-formulas are exposed, but adequacy,
cost and repair results below assert only that identity-energy branch.
No process/circuit application or degenerate-energy quotient is assumed. -/
noncomputable section
open scoped InnerProductSpace InnerProduct
namespace SixBirdsQGGR.Adequacy.Interface
open SixBirdsNeedles.XiCore

variable {E F G H E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

local instance completeE : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance completeF : CompleteSpace F := FiniteDimensional.complete ℝ F
local instance completeG : CompleteSpace G := FiniteDimensional.complete ℝ G
local instance completeH : CompleteSpace H := FiniteDimensional.complete ℝ H
local instance completeEPrime : CompleteSpace E₂ := FiniteDimensional.complete ℝ E₂

/-- C denotes an energy operator: cost is inner(u,C u), not a covariance. -/
def identityEnergy : E →L[ℝ] E := ContinuousLinearMap.id ℝ E

def cost (C : E →L[ℝ] E) (u : E) : ℝ := ⟪u,C u⟫_ℝ

def NullLegal (C : E →L[ℝ] E) (T : E →L[ℝ] F) : Prop := C.ker ≤ T.ker

/-- Typed original energy currency, using C's constructed pseudoinverse. -/
def block (C : E →L[ℝ] E) (T : E →L[ℝ] G) (S : E →L[ℝ] F) : F →L[ℝ] G :=
  T ∘L pinv C ∘L S.adjoint

def explanation (C : E →L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) : F →L[ℝ] G :=
  block C D L ∘L pinv (block C L L)

def residual (C : E →L[ℝ] E) (L : E →L[ℝ] F) (D : E →L[ℝ] G) : G →L[ℝ] G :=
  block C D D - explanation C L D ∘L block C L D

def conditionalBlock (C : E →L[ℝ] E) (D : E →L[ℝ] G)
    (M : E →L[ℝ] H) (L : E →L[ℝ] F) : H →L[ℝ] G :=
  block C D M - explanation C L D ∘L block C L M

theorem identity_cost (u : E) : cost (identityEnergy : E →L[ℝ] E) u = ‖u‖ ^ 2 := by
  simp [cost, identityEnergy, real_inner_self_eq_norm_sq]

theorem identity_cost_nonnegative (u : E) : 0 ≤ cost (identityEnergy : E →L[ℝ] E) u := by
  rw [identity_cost]
  exact sq_nonneg _

theorem identity_cost_zero_iff (u : E) :
    cost (identityEnergy : E →L[ℝ] E) u = 0 ↔ u = 0 := by
  rw [identity_cost, sq_eq_zero_iff, norm_eq_zero]

theorem identity_self_adjoint : (identityEnergy : E →L[ℝ] E).adjoint = identityEnergy := by
  simp [identityEnergy]

theorem identity_energy_kernel : (identityEnergy : E →L[ℝ] E).ker = ⊥ := by
  ext u
  simp [identityEnergy]

theorem identity_energy_nonnegative : Loewner 0 (identityEnergy : E →L[ℝ] E) := by
  intro u
  simpa [identityEnergy, real_inner_self_eq_norm_sq] using sq_nonneg ‖u‖

theorem identity_legal_space : (identityEnergy : E →L[ℝ] E).kerᗮ = ⊤ := by
  rw [identity_energy_kernel]
  simp

theorem identity_null_legal (T : E →L[ℝ] F) : NullLegal identityEnergy T := by
  intro u hu
  change u = 0 at hu
  change T u = 0
  rw [hu, map_zero]

/-- Degenerate energy is not a free extension: only the zero probe is null legal. -/
theorem zero_energy_null_legal_iff (T : E →L[ℝ] F) :
    NullLegal (0 : E →L[ℝ] E) T ↔ T = 0 := by
  constructor
  · intro h
    ext u
    change T u = 0
    exact h (by simp)
  · rintro rfl
    intro u _hu
    simp

theorem zero_energy_cost (u : E) : cost (0 : E →L[ℝ] E) u = 0 := by
  simp [cost]

/-- The inverse is obtained from the actual Penrose equation, not supplied. -/
theorem identity_pinv : pinv (identityEnergy : E →L[ℝ] E) = identityEnergy := by
  simpa [identityEnergy] using penrose_one (identityEnergy : E →L[ℝ] E)

theorem block_identity (T : E →L[ℝ] G) (S : E →L[ℝ] F) :
    block identityEnergy T S = T ∘L S.adjoint := by
  rw [block, identity_pinv]
  simp [identityEnergy]

theorem explanation_identity (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    explanation identityEnergy L D = decoder D L := by
  simp only [explanation, block_identity, decoder, gram, ContinuousLinearMap.comp_assoc]

theorem residual_identity (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    residual identityEnergy L D = xi D L := by
  simp only [residual, block_identity, explanation_identity, xi, gram,
    ContinuousLinearMap.comp_assoc]

theorem conditional_identity (D : E →L[ℝ] G) (M : E →L[ℝ] H) (L : E →L[ℝ] F) :
    conditionalBlock identityEnergy D M L = conditionalCross D M L := by
  simp only [conditionalBlock, block_identity, explanation_identity, conditionalCross,
    ContinuousLinearMap.comp_assoc]

/-- Feasibility and cost minimum are attained, for actual represented responses. -/
theorem minimum_cost_lift (T : E →L[ℝ] F) (z : F) (hz : z ∈ T.range) :
    T (pinv T z) = z ∧ ∀ u, T u = z →
      cost (identityEnergy : E →L[ℝ] E) (pinv T z) ≤ cost identityEnergy u := by
  obtain ⟨hp,hn⟩ := pinv_minimum_norm T hz
  refine ⟨hp,?_⟩
  intro u hu
  rw [identity_cost, identity_cost]
  have h := hn u hu
  nlinarith [norm_nonneg (pinv T z), norm_nonneg u]

theorem minimum_cost_currency (T : E →L[ℝ] F) (z : F) (hz : z ∈ T.range) :
    cost (identityEnergy : E →L[ℝ] E) (pinv T z) =
      ⟪z,pinv (block identityEnergy T T) z⟫_ℝ := by
  rw [identity_cost, block_identity]
  exact (minimum_spend_gram T hz).symm

/-! Stable native residual returns, including singular native response blocks. -/
theorem projection (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    residual identityEnergy L D = gram (D ∘L L.ker.starProjection) := by
  rw [residual_identity, projection_identity]
  rfl

theorem nonnegative (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    Loewner 0 (residual identityEnergy L D) := by
  rw [residual_identity]
  exact xi_nonneg D L

theorem exact_adequacy_fields (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    (residual identityEnergy L D = 0 ↔ D = explanation identityEnergy L D ∘L L) ∧
    (D = explanation identityEnergy L D ∘L L ↔ ∃ A : F →L[ℝ] G, D = A ∘L L) ∧
    ((∃ A : F →L[ℝ] G, D = A ∘L L) ↔ L.ker ≤ D.ker) := by
  simpa only [residual_identity, explanation_identity] using exact_adequacy D L

theorem zero_iff_kernel (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    residual identityEnergy L D = 0 ↔ L.ker ≤ D.ker := by
  have h := exact_adequacy_fields L D
  exact h.1.trans (h.2.1.trans h.2.2)

theorem zero_iff_factor (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    residual identityEnergy L D = 0 ↔ ∃ A : F →L[ℝ] G, D = A ∘L L := by
  have h := exact_adequacy_fields L D
  exact h.1.trans h.2.1

theorem optimal_error (L : E →L[ℝ] F) (D : E →L[ℝ] G) (A : F →L[ℝ] G) :
    block identityEnergy (D - A ∘L L) (D - A ∘L L) =
      residual identityEnergy L D +
        gram ((A - explanation identityEnergy L D) ∘L L) := by
  rw [block_identity, residual_identity, explanation_identity]
  exact optimal_residual_identity D L A

theorem schur_chain (L : E →L[ℝ] F) (D : E →L[ℝ] G) (M : E →L[ℝ] H) :
    residual identityEnergy (joint L M) D = residual identityEnergy L D -
      conditionalBlock identityEnergy D M L ∘L
        pinv (residual identityEnergy L M) ∘L
          (conditionalBlock identityEnergy D M L).adjoint := by
  simpa only [residual_identity, conditional_identity] using chain_rule D L M

theorem extension_decreases (L : E →L[ℝ] F) (D : E →L[ℝ] G) (M : E →L[ℝ] H) :
    Loewner (residual identityEnergy (joint L M) D) (residual identityEnergy L D) := by
  simpa only [residual_identity] using extension_monotone D L M

theorem same_family_saturated (L : E →L[ℝ] F) (D : E →L[ℝ] G) (B : F →L[ℝ] H) :
    residual identityEnergy (joint L (B ∘L L)) D = residual identityEnergy L D := by
  simpa only [residual_identity] using same_family_saturation D L B

theorem duplicate_control (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    residual identityEnergy (joint L L) D = residual identityEnergy L D := by
  simpa using same_family_saturated L D (ContinuousLinearMap.id ℝ F)

theorem zero_target_control (L : E →L[ℝ] F) :
    residual identityEnergy L (0 : E →L[ℝ] G) = 0 := by
  apply (zero_iff_kernel L 0).mpr
  intro u _hu
  simp

theorem identity_native_control (D : E →L[ℝ] G) :
    residual identityEnergy (ContinuousLinearMap.id ℝ E) D = 0 := by
  apply (zero_iff_kernel _ D).mpr
  intro u hu
  change u = 0 at hu
  change D u = 0
  rw [hu, map_zero]

/-! New carrier transport: actual isometry derives all mixed block identities. -/
def pullProbe (U : E ≃ₗᵢ[ℝ] E₂) (T : E →L[ℝ] F) : E₂ →L[ℝ] F :=
  T ∘L (U.symm : E₂ →L[ℝ] E)

theorem transport_cost (U : E ≃ₗᵢ[ℝ] E₂) (u : E) :
    cost (identityEnergy : E₂ →L[ℝ] E₂) (U u) =
      cost (identityEnergy : E →L[ℝ] E) u := by
  rw [identity_cost, identity_cost, U.norm_map]

theorem inverse_coisometry (U : E ≃ₗᵢ[ℝ] E₂) :
    (U.symm : E₂ →L[ℝ] E) ∘L (U.symm : E₂ →L[ℝ] E).adjoint =
      ContinuousLinearMap.id ℝ E := by
  rw [U.symm.adjoint_eq_symm]
  ext u
  exact U.symm_apply_apply u

theorem cross_transport (U : E ≃ₗᵢ[ℝ] E₂) (T : E →L[ℝ] G) (S : E →L[ℝ] F) :
    (pullProbe U T) ∘L (pullProbe U S).adjoint = T ∘L S.adjoint := by
  calc
    (pullProbe U T) ∘L (pullProbe U S).adjoint =
        (T ∘L ((U.symm : E₂ →L[ℝ] E) ∘L (U.symm : E₂ →L[ℝ] E).adjoint)) ∘L
          S.adjoint := by
      simp only [pullProbe, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
    _ = T ∘L S.adjoint := by rw [inverse_coisometry]; simp

theorem block_transport (U : E ≃ₗᵢ[ℝ] E₂) (T : E →L[ℝ] G) (S : E →L[ℝ] F) :
    block (identityEnergy : E₂ →L[ℝ] E₂) (pullProbe U T) (pullProbe U S) =
      block (identityEnergy : E →L[ℝ] E) T S := by
  simpa only [block_identity] using cross_transport U T S

theorem explanation_transport (U : E ≃ₗᵢ[ℝ] E₂) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    explanation (identityEnergy : E₂ →L[ℝ] E₂) (pullProbe U L) (pullProbe U D) =
      explanation (identityEnergy : E →L[ℝ] E) L D := by
  simp only [explanation, block_transport]

/-- No equality of residuals or Gram blocks is an input hypothesis. -/
theorem residual_transport (U : E ≃ₗᵢ[ℝ] E₂) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    residual (identityEnergy : E₂ →L[ℝ] E₂) (pullProbe U L) (pullProbe U D) =
      residual (identityEnergy : E →L[ℝ] E) L D := by
  simp only [residual, block_transport, explanation_transport]

theorem transport_adequacy_iff (U : E ≃ₗᵢ[ℝ] E₂) (L : E →L[ℝ] F) (D : E →L[ℝ] G) :
    residual (identityEnergy : E₂ →L[ℝ] E₂) (pullProbe U L) (pullProbe U D) = 0 ↔
      residual (identityEnergy : E →L[ℝ] E) L D = 0 := by
  rw [residual_transport]

theorem transport_budget_iff (U : E ≃ₗᵢ[ℝ] E₂) (L : E →L[ℝ] F) (D : E →L[ℝ] G)
    (Ω : G →L[ℝ] G) :
    Loewner (residual (identityEnergy : E₂ →L[ℝ] E₂) (pullProbe U L) (pullProbe U D)) Ω ↔
      Loewner (residual (identityEnergy : E →L[ℝ] E) L D) Ω := by
  rw [residual_transport]

/-! Attained linear repair, including k=0/rank=0; arbitrary linear supplements. -/
theorem attained_minimum_repair {k : ℕ} (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ idx : Fin (MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap) ↪ Fin k,
      LinearIndependent ℝ (MinimumRepair.coordinateRows (MinimumRepair.residualCoordinates L D) ∘ idx) ∧
      residual identityEnergy (joint L (MinimumRepair.addedMeasurement L D idx)) D = 0 := by
  obtain ⟨idx, hi, hz⟩ := MinimumRepair.exists_minimum_repair L D
  exact ⟨idx,hi,by simpa only [residual_identity] using hz⟩

theorem attained_schur_repair {k : ℕ} (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ∃ idx : Fin (MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap) ↪ Fin k,
      LinearIndependent ℝ (MinimumRepair.coordinateRows (MinimumRepair.residualCoordinates L D) ∘ idx) ∧
      residual identityEnergy L D -
        conditionalBlock identityEnergy D (MinimumRepair.addedMeasurement L D idx) L ∘L
          pinv (residual identityEnergy L (MinimumRepair.addedMeasurement L D idx)) ∘L
            (conditionalBlock identityEnergy D (MinimumRepair.addedMeasurement L D idx) L).adjoint = 0 := by
  obtain ⟨idx,hi,hz⟩ := attained_minimum_repair L D
  refine ⟨idx,hi,?_⟩
  rw [← schur_chain]
  exact hz

theorem every_exact_repair_lower_bound {k m : ℕ} (L : E →L[ℝ] F)
    (D : E →L[ℝ] EuclideanSpace ℝ (Fin k))
    (M : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hz : residual identityEnergy (joint L M) D = 0) :
    MinimumRepair.hiddenRank L.toLinearMap D.toLinearMap ≤ m := by
  apply MinimumRepair.any_exact_repair_lower_bound L D M
  simpa only [residual_identity] using hz

end SixBirdsQGGR.Adequacy.Interface

#print axioms SixBirdsQGGR.Adequacy.Interface.identity_pinv
#print axioms SixBirdsQGGR.Adequacy.Interface.exact_adequacy_fields
#print axioms SixBirdsQGGR.Adequacy.Interface.schur_chain
#print axioms SixBirdsQGGR.Adequacy.Interface.residual_transport
#print axioms SixBirdsQGGR.Adequacy.Interface.attained_minimum_repair
#print axioms SixBirdsQGGR.Adequacy.Interface.every_exact_repair_lower_bound

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Adequacy.Interface do throwError "P897 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Adequacy.Interface.completeE, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.completeF, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.completeG, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.completeH, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.completeEPrime, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identityEnergy, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.Interface.cost, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.Interface.NullLegal, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.Interface.block, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.Interface.explanation, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.Interface.residual, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.Interface.conditionalBlock, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_cost, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_cost_nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_cost_zero_iff, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_self_adjoint, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_energy_kernel, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_energy_nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_legal_space, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_null_legal, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.zero_energy_null_legal_iff, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.zero_energy_cost, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_pinv, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.block_identity, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.explanation_identity, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.residual_identity, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.conditional_identity, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.minimum_cost_lift, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.minimum_cost_currency, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.projection, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.exact_adequacy_fields, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.zero_iff_kernel, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.zero_iff_factor, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.optimal_error, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.schur_chain, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.extension_decreases, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.same_family_saturated, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.duplicate_control, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.zero_target_control, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.identity_native_control, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.pullProbe, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.Interface.transport_cost, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.inverse_coisometry, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.cross_transport, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.block_transport, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.explanation_transport, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.residual_transport, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.transport_adequacy_iff, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.transport_budget_iff, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.attained_minimum_repair, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.attained_schur_repair, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.Interface.every_exact_repair_lower_bound, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P897 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P897 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P897 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P897 unsafe/partial {n}"
    logInfo m!"P897_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P897 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P897 unexpected axiom {n}"
  logInfo m!"P897_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P897_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P897_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

