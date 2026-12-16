import Lean.Util.CollectAxioms
import SixBirdsNeedles.XiCore.Residual
import Mathlib.Analysis.InnerProductSpace.Positive

/-! SOURCE ONLY: arbitrary PSD ENERGY on a finite real Hilbert carrier.
The rectangular analysis map is constructed from the proved spectral rank-one
decomposition. No factor, inverse law, injectivity or positive definiteness is
supplied. Singular energies and zero-dimensional source/target are allowed. -/
noncomputable section
open scoped BigOperators InnerProductSpace InnerProduct
namespace SixBirdsQGGR.Adequacy.PSDEnergyFactorization
open SixBirdsNeedles.XiCore InnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

local instance completeE : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Explicit finite analysis coordinates, before taking the genuine continuous map. -/
def analysisLinear {m : ℕ} (v : Fin m → E) : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 (fun i => ⟪v i,x⟫_ℝ)
  map_add' x y := by
    ext i
    change ⟪v i,x+y⟫_ℝ = ⟪v i,x⟫_ℝ + ⟪v i,y⟫_ℝ
    rw [inner_add_right]
  map_smul' r x := by
    ext i
    change ⟪v i,r • x⟫_ℝ = r * ⟪v i,x⟫_ℝ
    rw [inner_smul_right]

def analysis {m : ℕ} (v : Fin m → E) : E →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (analysisLinear v).toContinuousLinearMap

theorem analysis_apply {m : ℕ} (v : Fin m → E) (x : E) (i : Fin m) :
    analysis v x i = ⟪v i,x⟫_ℝ := rfl

theorem analysis_inner {m : ℕ} (v : Fin m → E) (x y : E) :
    ⟪analysis v x,analysis v y⟫_ℝ = ∑ i, ⟪v i,x⟫_ℝ * ⟪v i,y⟫_ℝ := by
  simp [PiLp.inner_apply, analysis_apply, RCLike.inner_apply', mul_comm]

/-- This is a proved operator equality for the actual constructed coordinates. -/
theorem analysis_adjoint_comp {m : ℕ} (v : Fin m → E) :
    (analysis v).adjoint ∘L analysis v = ∑ i, rankOne ℝ (v i) (v i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  change ⟪(analysis v).adjoint (analysis v x),y⟫_ℝ =
    ⟪(∑ i, rankOne ℝ (v i) (v i)) x,y⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_left, analysis_inner] <;>
    simp [ContinuousLinearMap.sum_apply, sum_inner, rankOne_apply, inner_smul_left]

/-- Choice is applied to the independently proved positive rank-one decomposition. -/
def factorSize (C : E →L[ℝ] E) (hC : C.IsPositive) : ℕ :=
  (ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hC).choose

def factorVectors (C : E →L[ℝ] E) (hC : C.IsPositive) : Fin (factorSize C hC) → E :=
  (ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hC).choose_spec.choose

theorem factorVectors_spec (C : E →L[ℝ] E) (hC : C.IsPositive) :
    C = ∑ i, rankOne ℝ (factorVectors C hC i) (factorVectors C hC i) :=
  (ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hC).choose_spec.choose_spec

def factor (C : E →L[ℝ] E) (hC : C.IsPositive) :
    E →L[ℝ] EuclideanSpace ℝ (Fin (factorSize C hC)) := analysis (factorVectors C hC)

theorem factor_adjoint_comp (C : E →L[ℝ] E) (hC : C.IsPositive) :
    (factor C hC).adjoint ∘L factor C hC = C := by
  change (analysis (factorVectors C hC)).adjoint ∘L analysis (factorVectors C hC) = C
  rw [analysis_adjoint_comp]
  exact (factorVectors_spec C hC).symm

/-- No invertible factor is required; the codomain dimension is finite, possibly zero. -/
theorem positive_has_rectangular_factor (C : E →L[ℝ] E) (hC : C.IsPositive) :
    ∃ m : ℕ, ∃ A : E →L[ℝ] EuclideanSpace ℝ (Fin m), A.adjoint ∘L A = C :=
  ⟨factorSize C hC, factor C hC, factor_adjoint_comp C hC⟩

/-- C is an energy: the actual cost equals the analysis norm squared. -/
theorem factor_cost (C : E →L[ℝ] E) (hC : C.IsPositive) (u : E) :
    ⟪u,C u⟫_ℝ = ‖factor C hC u‖ ^ 2 := by
  have he := congrArg (fun T : E →L[ℝ] E => T u) (factor_adjoint_comp C hC)
  change (factor C hC).adjoint (factor C hC u) = C u at he
  rw [← he]
  change ⟪u,(factor C hC).adjoint (factor C hC u)⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪factor C hC u,factor C hC u⟫_ℝ = ‖factor C hC u‖ ^ 2
  exact real_inner_self_eq_norm_sq _

theorem factor_cost_nonnegative (C : E →L[ℝ] E) (hC : C.IsPositive) (u : E) :
    0 ≤ ⟪u,C u⟫_ℝ := by
  rw [factor_cost C hC]
  exact sq_nonneg _

theorem factor_kernel (C : E →L[ℝ] E) (hC : C.IsPositive) : C.ker = (factor C hC).ker := by
  have h := ker_gram (factor C hC).adjoint
  simpa only [gram, ContinuousLinearMap.adjoint_adjoint, factor_adjoint_comp] using h

theorem factor_apply_zero_iff (C : E →L[ℝ] E) (hC : C.IsPositive) (u : E) :
    factor C hC u = 0 ↔ C u = 0 := by
  change u ∈ (factor C hC).ker ↔ u ∈ C.ker
  rw [factor_kernel C hC]

theorem cost_zero_iff_energy_kernel (C : E →L[ℝ] E) (hC : C.IsPositive) (u : E) :
    ⟪u,C u⟫_ℝ = 0 ↔ C u = 0 := by
  rw [factor_cost C hC, sq_eq_zero_iff, norm_eq_zero]
  exact factor_apply_zero_iff C hC u

theorem null_legal_iff_factor_kernel (C : E →L[ℝ] E) (hC : C.IsPositive) (T : E →L[ℝ] F) :
    C.ker ≤ T.ker ↔ (factor C hC).ker ≤ T.ker := by
  rw [factor_kernel C hC]

/-- The singular inverse factor is derived from the actual XiCore Gram theorem. -/
theorem factor_pinv (C : E →L[ℝ] E) (hC : C.IsPositive) :
    pinv C = pinv (factor C hC) ∘L (pinv (factor C hC)).adjoint := by
  have h := pinv_gram (factor C hC).adjoint
  simpa only [gram, ContinuousLinearMap.adjoint_adjoint, factor_adjoint_comp, pinv_adjoint] using h

/-- Quadratic nonnegativity does not replace this explicit self-adjointness premise. -/
theorem positive_of_selfAdjoint_loewner (C : E →L[ℝ] E)
    (hs : IsSelfAdjoint C) (hl : Loewner 0 C) : C.IsPositive := by
  apply (ContinuousLinearMap.isPositive_iff' C).mpr
  refine ⟨hs,?_⟩
  intro x
  have hx : 0 ≤ ⟪x,C x⟫_ℝ := by
    simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero] using hl x
  rw [real_inner_comm]
  exact hx

theorem loewner_of_positive (C : E →L[ℝ] E) (hC : C.IsPositive) : Loewner 0 C := by
  intro x
  simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, map_zero] using
    hC.re_inner_nonneg_right x

theorem positive_iff_selfAdjoint_loewner (C : E →L[ℝ] E) :
    C.IsPositive ↔ IsSelfAdjoint C ∧ Loewner 0 C := by
  exact ⟨fun h => ⟨h.isSelfAdjoint,loewner_of_positive C h⟩,
    fun h => positive_of_selfAdjoint_loewner C h.1 h.2⟩

theorem selfAdjoint_loewner_has_factor (C : E →L[ℝ] E)
    (hs : IsSelfAdjoint C) (hl : Loewner 0 C) :
    ∃ m : ℕ, ∃ A : E →L[ℝ] EuclideanSpace ℝ (Fin m), A.adjoint ∘L A = C :=
  positive_has_rectangular_factor C (positive_of_selfAdjoint_loewner C hs hl)

theorem analysis_empty_control (v : Fin 0 → E) : analysis v = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  ext i
  exact Fin.elim0 i

theorem zero_energy_factor_control : factor (0 : E →L[ℝ] E) ContinuousLinearMap.isPositive_zero = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  exact (factor_apply_zero_iff 0 ContinuousLinearMap.isPositive_zero u).mpr rfl

theorem zero_dimensional_carrier_control [Subsingleton E] (C : E →L[ℝ] E) (hC : C.IsPositive) :
    factor C hC = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  rw [Subsingleton.elim u (0 : E), map_zero]
  rfl

end SixBirdsQGGR.Adequacy.PSDEnergyFactorization

#print axioms SixBirdsQGGR.Adequacy.PSDEnergyFactorization.analysis_adjoint_comp
#print axioms SixBirdsQGGR.Adequacy.PSDEnergyFactorization.positive_has_rectangular_factor
#print axioms SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factor_kernel
#print axioms SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factor_pinv
#print axioms SixBirdsQGGR.Adequacy.PSDEnergyFactorization.positive_iff_selfAdjoint_loewner
#print axioms SixBirdsQGGR.Adequacy.PSDEnergyFactorization.zero_energy_factor_control

set_option maxRecDepth 16384
set_option pp.fullNames true
set_option pp.universes true
open Lean in
run_cmd do
  let env ← getEnv
  unless env.mainModule == `SixBirdsQGGR.Adequacy.PSDEnergyFactorization do throwError "P972 unexpected main module {env.mainModule}"
  let inventory : Array (Name × String) := #[
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.completeE, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.analysisLinear, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.analysis, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.analysis_apply, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.analysis_inner, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.analysis_adjoint_comp, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factorSize, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factorVectors, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factorVectors_spec, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factor, "DEFINITION"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factor_adjoint_comp, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.positive_has_rectangular_factor, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factor_cost, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factor_cost_nonnegative, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factor_kernel, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factor_apply_zero_iff, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.cost_zero_iff_energy_kernel, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.null_legal_iff_factor_kernel, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.factor_pinv, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.positive_of_selfAdjoint_loewner, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.loewner_of_positive, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.positive_iff_selfAdjoint_loewner, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.selfAdjoint_loewner_has_factor, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.analysis_empty_control, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.zero_energy_factor_control, "THEOREM"),
    (`SixBirdsQGGR.Adequacy.PSDEnergyFactorization.zero_dimensional_carrier_control, "THEOREM")]
  for (n, wanted) in inventory do
    let some info := env.checked.get.find? n | throwError "P972 missing {n}"
    let actual : String := match info with
      | .thmInfo _ => "THEOREM"
      | .defnInfo _ => "DEFINITION"
      | .inductInfo _ => "INDUCTIVE"
      | .ctorInfo _ => "CONSTRUCTOR"
      | _ => "OTHER"
    unless actual == wanted do throwError "P972 wrong kind {n}: {actual}, wanted {wanted}"
    if (env.getModuleIdxFor? n).isSome then throwError "P972 root imported rather than locally constructed {n}"
    if info.isUnsafe || info.isPartial then throwError "P972 unsafe/partial {n}"
    logInfo m!"P972_CHECKED_{actual} {n} : {info.type}"
  let roots := inventory.map Prod.fst
  let action : Lean.CollectAxioms.M Unit := roots.forM Lean.CollectAxioms.collect
  let (_, st) := (action.run env).run {}
  for n in st.visited do
    unless (env.checked.get.find? n).isSome do throwError "P972 missing transitive {n}"
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do throwError "P972 unexpected axiom {n}"
  logInfo m!"P972_MAIN_MODULE:{env.mainModule}"
  logInfo m!"P972_IMPORTS:{(toJson (env.header.moduleNames.toList.map Name.toString)).compress}"
  logInfo m!"P972_AUDIT:{(Json.mkObj [("status",toJson "PASS"),("roots",toJson roots.size),
    ("missing_references",toJson (0 : Nat)),("visited",toJson st.visited.size),
    ("axioms",toJson (st.axioms.toList.map Name.toString))]).compress}"

