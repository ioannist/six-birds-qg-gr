import SixBirdsQGGR.Continuum.EinsteinGlobal
import SixBirdsQGGR.Continuum.EinsteinLocal
import SixBirdsQGGR.Continuum.ActualOriginalLocalReturn
import SixBirdsQGGR.Continuum.ActualNativePhysicalDictionaryReturn
import SixBirdsQGGR.Continuum.ActualConstraintBrackets
import SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn

/-!
# Direct-Import Bridge for Global Nonlinear Einstein–Lambda Return (`V2.C4.GLOBAL`)

Owned Lean module: `SixBirdsQGGR.Continuum.EinsteinGlobalBridge`.
Zero-duplication direct-import composition connecting:
- `SixBirdsQGGR.Continuum.EinsteinGlobal` (`V2.C4.GLOBAL` core module: 73 theorems including
  `contracted_bianchi_C3`, `ricci_symm`, `einstein_symm`, `spatialScalarCurv_eq_two_einstein`,
  `geomFixedVolAreaDeficit_limit`, `geomModularEnergy_limit`,
  `global_einstein_lambda_return_from_geometric_balls`, `radLambda_geometric_balls_global_return`,
  `sds_geometric_balls_global_return`, `radFLRW_geometric_balls_zero_lambda_return`,
  `actualSphereArea_sub_rncSphereArea_o4`, `actualBallVolume_sub_rncBallVolume_o5`,
  `actualFixedVolRadius_sub_fixedVolRadius_o3`,
  `actualFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4`,
  `actualBallModularEnergy_sub_geomModularEnergy_o4`, `geodesicNormalChart_isRNC2JetChart`,
  `hstat_geom_of_actual_geodesic_balls_stationarity`,
  `global_einstein_lambda_return_from_actual_geodesic_balls`,
  `global_einstein_lambda_return_from_canonical_geodesic_balls`,
  `global_einstein_lambda_return_from_physical_readouts_o4`, and nonzero-Weyl `sds_*`)
- `SixBirdsQGGR.Continuum.EinsteinLocal` (`V2.C4.LOCAL` / `P1484`)
- `SixBirdsQGGR.Continuum.ActualOriginalLocalReturn` (`V2.C4.LOCAL` / `P6702`)
- `SixBirdsQGGR.Continuum.ActualNativePhysicalDictionaryReturn` (`V2.C4.DICTIONARY` + `V2.C4.LOCAL` / `P6727`)
- `SixBirdsQGGR.Continuum.ActualConstraintBrackets` (`V2.C3.BRACKETS`)
- `SixBirdsQGGR.Continuum.ActualFiniteConstraintReturn` (`V2.C3.BRACKETS`)

## Exported Bridge Theorems
1. `minkowski_eq_p1484_lorentz` & `futureUnit_iff_p1484_futureUnit`: exact linear-algebraic
   identification of `EinsteinGlobal.minkowski` / `FutureUnit` / `pair` with
   `P1484.lorentz` / `P1484.FutureUnit`.
2. `global_einstein_lambda_return_via_p1484`: invokes accepted `P1484.cft_local_einstein`
   verbatim at every `x ∈ U` via orthonormal frame pullback and lifts to a single globally
   constant `Λ₀` using `EinsteinGlobal.contracted_bianchi_C3` and `EinsteinGlobal.einstein_symm`
   (NO `hBianchi`, `hsym_G`, `hginv_sym`, `hg_diff`, or `hG_diff` assumed).
3. `p6702_native_small_balls_bridge_to_einstein_global`: composes accepted
   `P6702.every_future_frame_actual_native_application` and `P6702.actual_physical_local_return`
   directly into `EinsteinGlobal`'s `r⁻¹ ^ 4` small-ball interface on `E4`.
4. `p6727_native_dictionary_bridge_to_einstein_global`: composes accepted
   `P6727.actual_dictionary_same_geometry_local_return` (`V2.C4.DICTIONARY` + `V2.C4.LOCAL`)
   directly into `EinsteinGlobal`'s `E4` tensor/pairing interface, carrying the literal
   `eta = 1 / (4 G_N ħ)` Harlow area, bulk entropy, and modular first-jet sequential limits.
5. `c3_brackets_and_c4_global_joint_return`: jointly packages accepted `V2.C3.BRACKETS`
   (`ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_three_brackets`,
   `original_native_domain_beta_jacobi`, and `ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude_pos`)
   with `EinsteinGlobal.global_einstein_lambda_return_from_small_balls_C3`.
6. `sds_nonzero_lambda_and_weyl_witness`: explicit nonzero-`Λ₀` AND nonzero-Weyl
   Schwarzschild–de Sitter witness consuming `EinsteinGlobal.sds_einstein_lambda`,
   `EinsteinGlobal.sds_contracted_bianchi` (via `contracted_bianchi_C3`), and `EinsteinGlobal.sds_weyl_nonzero`.
7. `geomBallCoeff_eq_p6702_coefficient`: definitional equality `geomBallCoeff = P6702.coefficient = 4π/15`.
8. `global_einstein_lambda_from_geometric_balls_via_p1484`: non-circular geometric fixed-volume
   small-ball local-to-global theorem deriving both `geomFixedVolAreaDeficit_limit` and
   `geomModularEnergy_limit` internally (NO abstract `δA`/`δQ`/`harea_lim`/`hmod_lim`/`hBianchi`!)
   and invoking accepted `P1484.cft_local_einstein` verbatim.
9. `c3_brackets_and_c4_global_geometric_balls_joint_return`: non-circular joint accepted
   `V2.C3.BRACKETS` + `V2.C4.GLOBAL` geometric fixed-volume ball return.
10. `p6727_selected_d3_modular_sub_geomModularEnergy_o4` &
    `p6727_selected_d3_modular_sub_actualBallModularEnergy_o4`: exact `o(r⁴)` agreement on the
    same balls between accepted `P6727` selected D3 modular readout (`p6727SelectedD3ModularReadout`)
    and BOTH `geomModularEnergy` and `actualBallModularEnergy` (zero field equation assumed).
11. `p6702_actual_fixed_vol_area_and_p6727_d3_modular_same_ball_bridge`: joint same-ball bridge
    matching `P6702` fixed-volume area derivative, `P6727` selected D3 modular readout,
    `geomModularEnergy`, `actualBallModularEnergy`, and `η = 1/(4 G_N ħ)` stationarity to `o(r⁴)`.
12. `global_einstein_lambda_from_actual_geodesic_balls_via_p1484` &
    `global_einstein_lambda_from_canonical_geodesic_balls_via_p1484`: transfers stipulated
    physical stationarity on actual `IsRNC2JetChart` (or canonical `geodesicNormalChart`)
    geodesic balls into `hstat_geom` and invokes accepted `P1484.cft_local_einstein` verbatim.
13. `c3_brackets_and_c4_global_actual_geodesic_balls_joint_return`: joint accepted `V2.C3.BRACKETS`
    + canonical actual geodesic-ball `V2.C4.GLOBAL` return.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1000

noncomputable section

open Set Filter Topology Matrix
open scoped BigOperators ContDiff
open SixBirdsQGGR.Continuum.EinsteinGlobal

namespace SixBirdsQGGR.Continuum.EinsteinGlobalBridge

/-- Exact index equivalence `Fin 4 ≃ Option (Fin 3) = P6614.Index` identifying `0 ↔ none` (time)
and `1, 2, 3 ↔ some 0, some 1, some 2` (space). -/
def idxEquiv : Fin 4 ≃ P6614.Index where
  toFun
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some 0
    | ⟨2, _⟩ => some 1
    | ⟨3, _⟩ => some 2
  invFun
    | none => 0
    | some ⟨0, _⟩ => 1
    | some ⟨1, _⟩ => 2
    | some ⟨2, _⟩ => 3
  left_inv := fun μ => by fin_cases μ <;> rfl
  right_inv := fun a => by
    cases a with
    | none => rfl
    | some k => fin_cases k <;> rfl

/-- Exact linear isomorphism `E4 ≃ₗ[ℝ] P1484.Vector (Fin 3)` (`= P6614.Coord`). -/
def coordEquiv : E4 ≃ₗ[ℝ] P1484.Vector (Fin 3) where
  toFun u a := u (idxEquiv.symm a)
  invFun v μ := v (idxEquiv μ)
  left_inv u := by ext μ; simp
  right_inv v := by ext a; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact matrix-to-`P1484.Tensor (Fin 3)` conversion preserving symmetric bilinear pairings. -/
def matToP1484Tensor (M : Mat4) : P1484.Tensor (Fin 3) :=
  Matrix.toBilin' (fun a b => M (idxEquiv.symm a) (idxEquiv.symm b))

lemma matToP1484Tensor_apply (M : Mat4) (u v : E4) :
    matToP1484Tensor M (coordEquiv u) (coordEquiv v) = pair M u v := by
  unfold matToP1484Tensor pair
  simp [Matrix.toBilin'_apply, Fintype.sum_option, Fin.sum_univ_three, Fin.sum_univ_four,
    coordEquiv, idxEquiv]
  ring

lemma matToP1484Tensor_isSymm (M : Mat4) (hM : ∀ μ ν, M μ ν = M ν μ) :
    (matToP1484Tensor M).IsSymm := by
  constructor
  intro v w
  have hv : v = coordEquiv (coordEquiv.symm v) := (coordEquiv.apply_symm_apply v).symm
  have hw : w = coordEquiv (coordEquiv.symm w) := (coordEquiv.apply_symm_apply w).symm
  rw [hv, hw, matToP1484Tensor_apply, matToP1484Tensor_apply]
  unfold pair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro ν _
  rw [hM μ ν]; ring

/-- **Exact Identification of `EinsteinGlobal.minkowski` with `P1484.lorentz`**. -/
theorem minkowski_eq_p1484_lorentz :
    matToP1484Tensor minkowski = (P1484.lorentz : P1484.Tensor (Fin 3)) := by
  unfold matToP1484Tensor P1484.lorentz
  apply congrArg (fun M : Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ => Matrix.toBilin' M)
  ext a b
  cases a with
  | none =>
    cases b with
    | none => simp [idxEquiv, minkowski, P1484.signature]
    | some k => fin_cases k <;> simp [idxEquiv, minkowski]
  | some j =>
    cases b with
    | none => fin_cases j <;> simp [idxEquiv, minkowski]
    | some k => fin_cases j <;> fin_cases k <;> simp [idxEquiv, minkowski, P1484.signature]

/-- **Exact Identification of `EinsteinGlobal.FutureUnit` with `P1484.FutureUnit`**. -/
theorem futureUnit_iff_p1484_futureUnit (u : E4) :
    FutureUnit u ↔ P1484.FutureUnit (coordEquiv u) := by
  unfold FutureUnit P1484.FutureUnit
  simp [Fin.sum_univ_three, coordEquiv, idxEquiv]
  intro _
  constructor <;> intro h <;> linarith

/-- **Direct Local-to-Global Theorem Calling Accepted `P1484.cft_local_einstein` Verbatim**:
pulls the curved tensors at each `x ∈ U` back along `E x hx` into `P1484.Tensor (Fin 3)`,
invokes the accepted `V2.C4.LOCAL` theorem `P1484.cft_local_einstein` directly, and then
lifts to a single globally constant `Λ₀` via `EinsteinGlobal.contracted_bianchi_C3`,
`EinsteinGlobal.einstein_symm`, and `EinsteinGlobal.isPreconnected_const_of_coordDeriv_eq_zero`
(ZERO `hBianchi`, `hsym_G`, `hginv_sym`, `hg_diff`, or `hG_diff` assumed). -/
theorem global_einstein_lambda_return_via_p1484
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (c area modular : E4 → E4 → ℝ)
    (hc : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v → c x v ≠ 0)
    (harea : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v →
      area x v = -(c x v) * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v))
    (hmodular : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v →
      modular x v = c x v * pair (T x) v v)
    (hstationary : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v →
      eta * area x v + (2 * Real.pi / hbar) * modular x v = 0) :
    ∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x := by
  have hsym_nhds : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym_g y hy
  have hinvL_nhds : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, g y * ginv y = 1 := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvL y hy
  have hinvR_nhds : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ginv y * g y = 1 := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvR y hy
  have hsym_G : ∀ x ∈ U, ∀ μ ν, einstein g ginv x μ ν = einstein g ginv x ν μ := fun x hx =>
    einstein_symm g ginv x (hg_C3 x hx) (hsym_nhds x hx) (hinvL_nhds x hx) (hinvR_nhds x hx)
  -- Step 1: Pointwise tensor equation earned by invoking P1484.cft_local_einstein verbatim
  have hpt : ∀ x ∈ U, einstein g ginv x + Λ x • g x = (8 * Real.pi * GN) • T x := by
    intro x hx
    let F := (E x hx).frame
    let Epb := matToP1484Tensor (pullbackMat F (einstein g ginv x))
    let Tpb := matToP1484Tensor (pullbackMat F (T x))
    have hpb_symm : ∀ B : Mat4, (∀ a b, B a b = B b a) →
        ∀ i j, pullbackMat F B i j = pullbackMat F B j i := by
      intro B hB i j; unfold pullbackMat pair; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro ν _
      rw [hB μ ν]; ring
    have hfu_of : ∀ w : P1484.Vector (Fin 3), P1484.FutureUnit w →
        CurvedFutureUnit (E x hx) (F (coordEquiv.symm w)) := by
      intro w hw
      unfold CurvedFutureUnit
      change FutureUnit (F.symm (F (coordEquiv.symm w)))
      rw [LinearEquiv.symm_apply_apply, futureUnit_iff_p1484_futureUnit, coordEquiv.apply_symm_apply]
      exact hw
    have hp1484 := P1484.cft_local_einstein Epb Tpb
      (matToP1484Tensor_isSymm _ (hpb_symm _ (hsym_G x hx)))
      (matToP1484Tensor_isSymm _ (hpb_symm _ (hsym_T x hx)))
      (Λ x) eta hbar GN heta hhbar hGN hunits
      (fun w => c x (F (coordEquiv.symm w)))
      (fun w => area x (F (coordEquiv.symm w)))
      (fun w => modular x (F (coordEquiv.symm w)))
      (fun w hw => hc x hx _ (hfu_of w hw))
      (fun w hw => by
        dsimp only
        rw [harea x hx _ (hfu_of w hw)]
        have hE : Epb w w = pair (einstein g ginv x) (F (coordEquiv.symm w)) (F (coordEquiv.symm w)) := by
          have hw' : w = coordEquiv (coordEquiv.symm w) := (coordEquiv.apply_symm_apply w).symm
          conv_lhs => rw [hw']
          rw [matToP1484Tensor_apply, pair_basis_expand]
        have hL : P1484.lorentz w w = pair (g x) (F (coordEquiv.symm w)) (F (coordEquiv.symm w)) := by
          rw [← minkowski_eq_p1484_lorentz]
          have hw' : w = coordEquiv (coordEquiv.symm w) := (coordEquiv.apply_symm_apply w).symm
          conv_lhs => rw [hw']
          rw [matToP1484Tensor_apply, ← (E x hx).orthonormal]
        rw [hE, hL])
      (fun w hw => by
        dsimp only
        rw [hmodular x hx _ (hfu_of w hw)]
        have hT : Tpb w w = pair (T x) (F (coordEquiv.symm w)) (F (coordEquiv.symm w)) := by
          have hw' : w = coordEquiv (coordEquiv.symm w) := (coordEquiv.apply_symm_apply w).symm
          conv_lhs => rw [hw']
          rw [matToP1484Tensor_apply, pair_basis_expand]
        rw [hT])
      (fun w hw => hstationary x hx _ (hfu_of w hw))
    ext μ ν
    have hval := LinearMap.BilinForm.congr_fun hp1484
      (coordEquiv (F.symm (basisVec μ))) (coordEquiv (F.symm (basisVec ν)))
    change Epb (coordEquiv (F.symm (basisVec μ))) (coordEquiv (F.symm (basisVec ν))) +
        Λ x * P1484.lorentz (coordEquiv (F.symm (basisVec μ))) (coordEquiv (F.symm (basisVec ν))) =
      (8 * Real.pi * GN) * Tpb (coordEquiv (F.symm (basisVec μ))) (coordEquiv (F.symm (basisVec ν))) at hval
    rw [← minkowski_eq_p1484_lorentz] at hval
    simp only [Epb, Tpb, matToP1484Tensor_apply, pair_basis_expand, LinearEquiv.apply_symm_apply] at hval
    have hgor := (E x hx).orthonormal (F.symm (basisVec μ)) (F.symm (basisVec ν))
    change pair (g x) (F (F.symm (basisVec μ))) (F (F.symm (basisVec ν))) =
      pair minkowski (F.symm (basisVec μ)) (F.symm (basisVec ν)) at hgor
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hgor
    rw [← hgor] at hval
    have hpb : ∀ M : Mat4, pair M (basisVec μ) (basisVec ν) = M μ ν :=
      fun M => by simp [pair, basisVec_apply]
    simp only [hpb] at hval
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact hval
  -- Step 2: Lift to constant Λ₀ via derived `contracted_bianchi_C3` and `hCons`
  have hginv_sym : ∀ x ∈ U, ∀ a b, ginv x a b = ginv x b a := fun x hx =>
    ginv_symm_of_symm (g x) (ginv x) (hsym_g x hx) (hinvL x hx)
  have hg_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) x := fun x hx μ ν =>
    (hg_C3 x hx μ ν).differentiableAt (by norm_num)
  have hG_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => einstein g ginv y μ ν) x :=
    fun x hx μ ν =>
      (einstein_contDiffAt g ginv x (hg_C3 x hx) (hinvL_nhds x hx) (hinvR_nhds x hx) μ ν).differentiableAt
        (by norm_num)
  have hBianchi : ∀ x ∈ U, ∀ ν, covDiv g ginv (einstein g ginv) x ν = 0 := fun x hx =>
    contracted_bianchi_C3 g ginv x (hg_C3 x hx) (hsym_nhds x hx) (hinvL_nhds x hx) (hinvR_nhds x hx)
  have hdΛ : ∀ x ∈ U, ∀ ν : Fin 4, coordDeriv Λ ν x = 0 := by
    intro x hx ν
    have hnhds : (fun y => einstein g ginv y + Λ y • g y) =ᶠ[𝓝 x]
        (fun y => (8 * Real.pi * GN) • T y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hpt y hy
    have hdiv_eq : covDiv g ginv (fun y => einstein g ginv y + Λ y • g y) x ν =
        covDiv g ginv (fun y => (8 * Real.pi * GN) • T y) x ν := by
      unfold covDiv covDeriv
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro α _
      have hcd : coordDeriv (fun y => (einstein g ginv y + Λ y • g y) μ ν) α x =
          coordDeriv (fun y => ((8 * Real.pi * GN) • T y) μ ν) α x := by
        apply coordDeriv_congr_nhds α
        filter_upwards [hnhds] with y hy; rw [hy]
      dsimp only
      rw [hcd, hpt x hx]
    have hΛg_diff : ∀ μ ν, DifferentiableAt ℝ (fun y => (Λ y • g y) μ ν) x := by
      intro μ ν
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact (hΛ_diff x hx).mul (hg_diff x hx μ ν)
    rw [covDiv_add g ginv (einstein g ginv) (fun y => Λ y • g y) x ν (hG_diff x hx) hΛg_diff,
        covDiv_const_smul g ginv T (8 * Real.pi * GN) x ν (hT_diff x hx),
        hBianchi x hx ν, hCons x hx ν, zero_add, mul_zero,
        covDiv_smul_metric_nhds g ginv Λ x ν (hsym_nhds x hx) (hinvL x hx) (hinvR x hx)
          (hginv_sym x hx) (hg_diff x hx) (hΛ_diff x hx)] at hdiv_eq
    exact hdiv_eq
  refine ⟨Λ x₀, fun x hx => ?_, fun x hx => ?_⟩
  · exact isPreconnected_const_of_coordDeriv_eq_zero hU hconn Λ hΛ_diff hdΛ x hx x₀ hx₀
  · have hconst := isPreconnected_const_of_coordDeriv_eq_zero hU hconn Λ hΛ_diff hdΛ x hx x₀ hx₀
    rw [← hconst]
    exact hpt x hx

/-- Pulled-back `E4`-matrix form of `P6702`'s linear Einstein tensor. -/
def p6702EinsteinMat (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : E4) : Mat4 :=
  fun μ ν => P6614.einsteinLinear (P6614.metric s hbar GN) (coordEquiv x) (idxEquiv μ) (idxEquiv ν)

/-- Pulled-back `E4`-matrix form of `P6702`'s stress tensor. -/
def p6702StressMat (s : P6614.SpinTwoSource) (hbar : ℝ) (x : E4) : Mat4 :=
  fun μ ν => P6614.stress s hbar (coordEquiv x) (idxEquiv μ) (idxEquiv ν)

lemma p6702_einsteinForm_eq_mat (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : E4) :
    P6702.einsteinForm s hbar GN (coordEquiv x) = matToP1484Tensor (p6702EinsteinMat s hbar GN x) := by
  unfold P6702.einsteinForm matToP1484Tensor p6702EinsteinMat
  apply congrArg (fun M : Matrix P6614.Index P6614.Index ℝ => Matrix.toBilin' M)
  ext a b
  simp only [Equiv.apply_symm_apply]

lemma p6702_stressForm_eq_mat (s : P6614.SpinTwoSource) (hbar : ℝ) (x : E4) :
    P6702.stressForm s hbar (coordEquiv x) = matToP1484Tensor (p6702StressMat s hbar x) := by
  unfold P6702.stressForm matToP1484Tensor p6702StressMat
  apply congrArg (fun M : Matrix P6614.Index P6614.Index ℝ => Matrix.toBilin' M)
  ext a b
  simp only [Equiv.apply_symm_apply]

lemma p6702_einstein_mat_of_form (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : E4)
    (hloc : P6702.einsteinForm s hbar GN (coordEquiv x) + (0 : ℝ) • P1484.lorentz =
      (8 * Real.pi * GN) • P6702.stressForm s hbar (coordEquiv x)) :
    p6702EinsteinMat s hbar GN x + (0 : ℝ) • minkowski =
      (8 * Real.pi * GN) • p6702StressMat s hbar x := by
  rw [p6702_einsteinForm_eq_mat, p6702_stressForm_eq_mat, ← minkowski_eq_p1484_lorentz] at hloc
  ext μ ν
  have hv := LinearMap.BilinForm.congr_fun hloc
    (coordEquiv (basisVec μ)) (coordEquiv (basisVec ν))
  have hL :
      (matToP1484Tensor (p6702EinsteinMat s hbar GN x) + (0 : ℝ) • matToP1484Tensor minkowski)
        (coordEquiv (basisVec μ)) (coordEquiv (basisVec ν)) =
      p6702EinsteinMat s hbar GN x μ ν + (0 : ℝ) * minkowski μ ν := by
    change matToP1484Tensor (p6702EinsteinMat s hbar GN x) (coordEquiv (basisVec μ)) (coordEquiv (basisVec ν)) +
        (0 : ℝ) * matToP1484Tensor minkowski (coordEquiv (basisVec μ)) (coordEquiv (basisVec ν)) = _
    rw [matToP1484Tensor_apply, matToP1484Tensor_apply]
    simp [pair, basisVec_apply]
  have hR :
      ((8 * Real.pi * GN) • matToP1484Tensor (p6702StressMat s hbar x))
        (coordEquiv (basisVec μ)) (coordEquiv (basisVec ν)) =
      (8 * Real.pi * GN) * p6702StressMat s hbar x μ ν := by
    change (8 * Real.pi * GN) * matToP1484Tensor (p6702StressMat s hbar x)
      (coordEquiv (basisVec μ)) (coordEquiv (basisVec ν)) = _
    rw [matToP1484Tensor_apply]
    simp [pair, basisVec_apply]
  rw [hL, hR] at hv
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact hv

/-- **Direct Composition with Accepted `V2.C4.LOCAL` (`P6702.every_future_frame_actual_native_application`)**:
for every `P6614.SpinTwoSource` `s`, `hbar > 0`, `GN > 0`, and every spacetime point `x ∈ E4` and
future-unit vector `u`, the actual `P6702` native small-ball area-derivative and CK modular `r⁻⁴`
limits match `EinsteinGlobal`'s `r⁻¹ ^ 4` small-ball return interface on `E4` and recover
`p6702EinsteinMat(x) + 0 • minkowski = (8π G_N) • p6702StressMat(x)` at every `x ∈ E4`. -/
theorem p6702_native_small_balls_bridge_to_einstein_global
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (hhbar : 0 < hbar) (hGN : 0 < GN) :
    (∀ x u : E4, FutureUnit u →
      ∃ (G : P6651.Aug → P6651.Aug)
        (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ρ : ℝ),
        0 < ρ ∧
        ∃ R : ℝ → ℝ → ℝ,
          Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
            deriv (P6683.originalArea s hbar GN G hG hGc
              (P6702.frameParameter (coordEquiv x) (coordEquiv u), r) (R r)) 0)
            (𝓝[>] 0) (𝓝 (-P6702.coefficient * pair (p6702EinsteinMat s hbar GN x) u u)) ∧
          Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
            P6658Source.ckEnergy s hbar (coordEquiv x) (coordEquiv u)
              (P6702.spatialFrame (coordEquiv x) (coordEquiv u)) r)
            (𝓝[>] 0) (𝓝 (P6702.coefficient * pair (p6702StressMat s hbar x) u u))) ∧
    (∀ x : E4, p6702EinsteinMat s hbar GN x + (0 : ℝ) • minkowski =
      (8 * Real.pi * GN) • p6702StressMat s hbar x) := by
  refine ⟨fun x u hu => ?_, fun x => ?_⟩
  · obtain ⟨G, hG, hGc, ρ, hρ, _, R, _, hA, hM, _⟩ :=
      P6702.every_future_frame_actual_native_application s hbar GN hhbar hGN
        (coordEquiv x) (coordEquiv u) ((futureUnit_iff_p1484_futureUnit u).mp hu)
    refine ⟨G, hG, hGc, ρ, hρ, R, ?_, ?_⟩
    · have hpairE : P6702.einsteinForm s hbar GN (coordEquiv x) (coordEquiv u) (coordEquiv u) =
          pair (p6702EinsteinMat s hbar GN x) u u := by
        rw [p6702_einsteinForm_eq_mat, matToP1484Tensor_apply]
      rw [← hpairE]; simpa only [inv_pow] using hA
    · have hpairT : P6702.stressForm s hbar (coordEquiv x) (coordEquiv u) (coordEquiv u) =
          pair (p6702StressMat s hbar x) u u := by
        rw [p6702_stressForm_eq_mat, matToP1484Tensor_apply]
      rw [← hpairT]; simpa only [inv_pow] using hM
  · exact p6702_einstein_mat_of_form s hbar GN x
      (P6702.actual_physical_local_return s hbar GN hhbar hGN (coordEquiv x))

/-- **Direct Composition with Accepted `V2.C4.DICTIONARY` + `V2.C4.LOCAL`
(`P6727.actual_dictionary_same_geometry_local_return`)**:
for any compact family `K` of future-oriented Lorentz frames, transfers the literal `P6727`
same-geometry native Harlow area, bulk entropy, and modular first-jet sequential limits
(`eta = 1 / (4 G_N ħ)`) together with the matched `E4`-matrix tensor equation
`p6702EinsteinMat + 0 • minkowski = (8π G_N) • p6702StressMat` at every reference origin in `K`. -/
theorem p6727_native_dictionary_bridge_to_einstein_global
    (s : P6614.SpinTwoSource) (hbar GN v4 : ℝ) (hhbar : 0 < hbar) (hGN : 0 < GN)
    (hv4 : 0 < v4) (M : ℝ) (hM : 0 < M)
    (K : Set P6674.Family) (hK : IsCompact K)
    (hL : ∀ p ∈ K, P6656.FutureLorentz p.2) :
    ∃ (G : P6651.Aug → P6651.Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ρ : ℝ),
      0 < ρ ∧
      P6702.NativeBranches s hbar GN G hG hGc ρ K ∧
      ∀ (p : P6674.Family) (hp : p ∈ K), ∃ R : ℝ → ℝ → ℝ,
        (p6702EinsteinMat s hbar GN (coordEquiv.symm (P6674.referenceOrigin p)) + (0 : ℝ) • minkowski =
          (8 * Real.pi * GN) • p6702StressMat s hbar (coordEquiv.symm (P6674.referenceOrigin p))) ∧
        ∀ (r : ℝ) (hr : 0 < r), r < ρ →
          let B : P6727.Ball := ⟨p, hL p hp, r, hr⟩
          let area : ℝ → ℝ := fun e =>
            (1 / (4 * GN * hbar)) * P6683.originalArea s hbar GN G hG hGc (p, r) (R r) e
          (Tendsto (fun d : ℕ => _root_.limUnder atTop
            (fun j => P6727.selected s B hbar d j (area 0) 0)) atTop (𝓝 (area 0))) ∧
          (Tendsto (fun d : ℕ => _root_.limUnder atTop
            (fun j => deriv (P6727.selected s B hbar d j (area 0)) 0)) atTop (𝓝 (deriv area 0))) ∧
          (Tendsto (fun d : ℕ => _root_.limUnder atTop
            (fun j => deriv (P6727.entropy .bulk s B hbar GN v4 hv4 M hM d j 0) 0)) atTop
              (𝓝 ((2 * Real.pi / hbar) * P6658Source.ckEnergy s hbar B.origin B.time B.space r))) ∧
          (Tendsto (fun d : ℕ => _root_.limUnder atTop
            (fun j => deriv (P6727.modular .bulk s B hbar GN v4 hv4 M hM d j) 0)) atTop
              (𝓝 ((2 * Real.pi / hbar) * P6658Source.ckEnergy s hbar B.origin B.time B.space r))) := by
  obtain ⟨G, hG, hGc, ρ, hρ, _, hbranches, hphys⟩ :=
    P6727.actual_dictionary_same_geometry_local_return s hbar GN v4 hhbar hGN hv4 M hM K hK hL
  refine ⟨G, hG, hGc, ρ, hρ, hbranches, fun p hp => ?_⟩
  obtain ⟨R, _, hEin, hballs⟩ := hphys p hp
  refine ⟨R, ?_, fun r hr hrρ => ?_⟩
  · have heq : coordEquiv (coordEquiv.symm (P6674.referenceOrigin p)) = P6674.referenceOrigin p :=
      coordEquiv.apply_symm_apply _
    exact p6702_einstein_mat_of_form s hbar GN (coordEquiv.symm (P6674.referenceOrigin p))
      (by simpa only [heq] using hEin)
  · obtain ⟨h1, h2, _, h4, h5, _⟩ := hballs r hr hrρ
    exact ⟨h1, h2, h4, h5⟩

/-- **Joint Accepted `V2.C3.BRACKETS` + `V2.C4.GLOBAL` Return**:
directly imports and packages:
1. Accepted `V2.C3.BRACKETS` whole-native common-domain HDA three-brackets & variable-β Jacobi
   (`ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_three_brackets`,
   `original_native_domain_beta_jacobi`),
2. Accepted `V2.C3.BRACKETS` nonvanishing finite-source anomaly control
   (`ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude_pos`),
3. The Bianchi-free `C³` small-ball local-to-global nonlinear Einstein–Λ return
   (`EinsteinGlobal.global_einstein_lambda_return_from_small_balls_C3`) with spacetime-constant `Λ₀`. -/
theorem c3_brackets_and_c4_global_joint_return
    -- C3 bracket parameters
    {T0 ell : ℝ} (cB : NativeCutoffFourierPerturbation.Cutoff T0 ell) (M_c3 : ℝ) (hM_c3 : 0 < M_c3)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT_c3 : T0 ^ 2 < 1) (hell : 0 < ell)
    (N L : ActualConstraintBrackets.ActualPeriodicBracketReturn.Src → ℝ)
    (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (Y Z : ActualConstraintBrackets.ActualPeriodicBracketReturn.Src →
      ActualConstraintBrackets.ActualPeriodicBracketReturn.Src)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hZs : tsupport Z ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    -- C4 global parameters (C³ metric, NO assumed hBianchi / hsym_G / hginv_sym!)
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (c : E4 → E4 → ℝ) (δA δQ : E4 → E4 → ℝ → ℝ)
    (hc : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v → c x v ≠ 0)
    (harea_lim : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v →
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 * δA x v r) (𝓝[>] 0)
        (𝓝 (-(c x v) * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v))))
    (hmod_lim : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v →
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 * δQ x v r) (𝓝[>] 0)
        (𝓝 (c x v * pair (T x) v v)))
    (hstat_lim : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v →
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 * (eta * δA x v r + (2 * Real.pi / hbar) * δQ x v r))
        (𝓝[>] 0) (𝓝 0)) :
    (let K₀ := C2D3CompletedFieldReturn.K M_c3 hM_c3
     let H_N := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.H cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell N hN hNs)
     let H_L := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.H cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell L hL hLs)
     let D_β := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.D_beta cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs)
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N H_L = D_β ∧
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_L D_β) +
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_L
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket D_β H_N) +
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket D_β
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N H_L) = 0) ∧
    (0 < ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude ell) ∧
    (∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_three_brackets
      cB M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs Y Z hY hZ hYs hZs).1
  · exact ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_beta_jacobi
      cB M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs
  · exact ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude_pos hell
  · exact global_einstein_lambda_return_from_small_balls_C3 g ginv T Λ U hU hconn x₀ hx₀ E
      hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
      eta hbar GN heta hhbar hGN hunits c δA δQ hc harea_lim hmod_lim hstat_lim

/-- **Simultaneous Nonzero `Λ₀ > 0` AND Nonzero Weyl Curvature Witness (4D Schwarzschild–de Sitter)**:
explicit point `x = ![0, 1, π/2, 0]` for `M = 1/10`, `Λ₀ = 1/10` (`f(1) = 23/30 > 0`),
directly instantiating `EinsteinGlobal.sds_einstein_lambda`, `EinsteinGlobal.sds_contracted_bianchi`
(via `contracted_bianchi_C3`), and `EinsteinGlobal.sds_weyl_nonzero`. -/
theorem sds_nonzero_lambda_and_weyl_witness :
    let M : ℝ := 1 / 10
    let Λ₀ : ℝ := 1 / 10
    let x : E4 := ![0, 1, Real.pi / 2, 0]
    0 < sdsLapse M Λ₀ (x 1) ∧
    Λ₀ ≠ 0 ∧
    einstein (sdsMetric M Λ₀) (sdsInv M Λ₀) x + Λ₀ • sdsMetric M Λ₀ x = 0 ∧
    (∀ ν, covDiv (sdsMetric M Λ₀) (sdsInv M Λ₀) (einstein (sdsMetric M Λ₀) (sdsInv M Λ₀)) x ν = 0) ∧
    weyl (sdsMetric M Λ₀) (sdsInv M Λ₀) 2 3 2 3 x ≠ 0 := by
  intro M Λ₀ x
  have hf_pos : 0 < sdsLapse M Λ₀ (x 1) := by
    simp [x, M, Λ₀, sdsLapse]; norm_num
  have hr : x 1 ≠ 0 := by simp [x]
  have hs : Real.sin (x 2) ≠ 0 := by simp [x, Real.sin_pi_div_two]
  exact ⟨hf_pos, by norm_num [Λ₀],
    sds_einstein_lambda M Λ₀ x hf_pos.ne' hr hs,
    fun ν => sds_contracted_bianchi M Λ₀ x hf_pos.ne' hr hs ν,
    sds_weyl_nonzero M Λ₀ (by norm_num [M]) x hf_pos.ne' hr hs⟩

/-! ### Non-Circular Geometric Fixed-Volume Ball Bridge Theorems -/

/-- **Exact Coefficient Identity**: the curved fixed-volume geodesic small-ball constant
`EinsteinGlobal.geomBallCoeff = 4π/15` matches accepted `V2.C4.LOCAL` (`P6702.coefficient`)
definitionally. -/
theorem geomBallCoeff_eq_p6702_coefficient :
    geomBallCoeff = P6702.coefficient := rfl

/-- **Non-Circular Geometric Fixed-Volume Balls Local-to-Global Theorem Calling Accepted
`P1484.cft_local_einstein` Verbatim**:
derives BOTH the curved fixed-volume small-ball area deficit `r⁻⁴` limit
(`geomFixedVolAreaDeficit_limit`, via exact 4D Lorentzian Gauss–Codazzi and RNC sphere/ball
integrals) AND the curved ball-integrated CK modular energy `r⁻⁴` limit
(`geomModularEnergy_limit`) internally with ZERO field equation assumed, and invokes
`global_einstein_lambda_return_via_p1484` (which calls accepted `P1484.cft_local_einstein`
verbatim) to return a single spacetime-constant `Λ₀` and global nonlinear Einstein–Λ equation
from physical entanglement stationarity alone. -/
theorem global_einstein_lambda_from_geometric_balls_via_p1484
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hstat_geom : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * geomFixedVolAreaDeficit g ginv Λ x (E x hx) hv r +
          (2 * Real.pi / hbar) * geomModularEnergy g ginv T x (E x hx) hv r))
        (𝓝[>] 0) (𝓝 0)) :
    ∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x := by
  have hsym_nhds : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym_g y hy
  have hinvL_nhds : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, g y * ginv y = 1 := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvL y hy
  have hinvR_nhds : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ginv y * g y = 1 := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvR y hy
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y := fun y hy μ ν =>
    (hT_diff y hy μ ν).continuousAt
  refine global_einstein_lambda_return_via_p1484 g ginv T Λ U hU hconn x₀ hx₀ E
    hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits
    (fun _ _ => geomBallCoeff)
    (fun x v => -geomBallCoeff * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v))
    (fun x v => geomBallCoeff * pair (T x) v v)
    (fun _ _ _ _ => geomBallCoeff_pos.ne')
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (fun x hx v hv => ?_)
  have hA := geomFixedVolAreaDeficit_limit g ginv Λ x (E x hx) hv
    (hg_C3 x hx) (hsym_nhds x hx) (hinvL_nhds x hx) (hinvR_nhds x hx)
  have hQ := geomModularEnergy_limit g ginv T U hU x hx (E x hx) hv hT_cont
  have hcomb :
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * geomFixedVolAreaDeficit g ginv Λ x (E x hx) hv r +
          (2 * Real.pi / hbar) * geomModularEnergy g ginv T x (E x hx) hv r))
        (𝓝[>] 0)
        (𝓝 (eta * (-geomBallCoeff * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v)) +
          (2 * Real.pi / hbar) * (geomBallCoeff * pair (T x) v v))) := by
    have h1 := (hA.const_mul eta).add (hQ.const_mul (2 * Real.pi / hbar))
    exact h1.congr fun r => by ring
  exact tendsto_nhds_unique hcomb (hstat_geom x hx v hv)

/-- **Non-Circular Joint Accepted `V2.C3.BRACKETS` + `V2.C4.GLOBAL` Geometric-Balls Return**:
jointly packages accepted `V2.C3.BRACKETS` (`ActualConstraintBrackets` three-brackets &
variable-β Jacobi + `ActualFiniteConstraintReturn` anomaly positivity) together with the
non-circular geometric fixed-volume small-ball global return
(`global_einstein_lambda_return_from_geometric_balls`, NO abstract `δA`/`δQ`/`harea_lim`/`hmod_lim`!). -/
theorem c3_brackets_and_c4_global_geometric_balls_joint_return
    {T0 ell : ℝ} (cB : NativeCutoffFourierPerturbation.Cutoff T0 ell) (M_c3 : ℝ) (hM_c3 : 0 < M_c3)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT_c3 : T0 ^ 2 < 1) (hell : 0 < ell)
    (N L : ActualConstraintBrackets.ActualPeriodicBracketReturn.Src → ℝ)
    (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (Y Z : ActualConstraintBrackets.ActualPeriodicBracketReturn.Src →
      ActualConstraintBrackets.ActualPeriodicBracketReturn.Src)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hZs : tsupport Z ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hstat_geom : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * geomFixedVolAreaDeficit g ginv Λ x (E x hx) hv r +
          (2 * Real.pi / hbar) * geomModularEnergy g ginv T x (E x hx) hv r))
        (𝓝[>] 0) (𝓝 0)) :
    (let K₀ := C2D3CompletedFieldReturn.K M_c3 hM_c3
     let H_N := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.H cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell N hN hNs)
     let H_L := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.H cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell L hL hLs)
     let D_β := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.D_beta cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs)
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N H_L = D_β ∧
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_L D_β) +
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_L
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket D_β H_N) +
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket D_β
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N H_L) = 0) ∧
    (0 < ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude ell) ∧
    (∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_three_brackets
      cB M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs Y Z hY hZ hYs hZs).1
  · exact ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_beta_jacobi
      cB M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs
  · exact ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude_pos hell
  · exact global_einstein_lambda_return_from_geometric_balls g ginv T Λ U hU hconn x₀ hx₀ E
      hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
      eta hbar GN heta hhbar hGN hunits hstat_geom

/-! ### Actual Geodesic-Ball & Selected Physical D3 Modular Bridges (`o(r⁴)` Repair) -/

/-- Canonical flat orthonormal tetrad `LorentzTetradAt (fun _ => minkowski) x` (`frame = id`). -/
def minkowskiTetrad (x : E4) : LorentzTetradAt (fun _ => minkowski) x where
  frame := LinearEquiv.refl ℝ E4
  orthonormal := fun _ _ => rfl

private lemma minkowski_mul_minkowski : minkowski * minkowski = (1 : Mat4) := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowski, Matrix.mul_apply, Fin.sum_univ_four]

private lemma minkowski_symm (a b : Fin 4) : minkowski a b = minkowski b a := by
  fin_cases a <;> fin_cases b <;> simp [minkowski]

private lemma continuous_coordEquiv : Continuous (coordEquiv : E4 → P1484.Vector (Fin 3)) := by
  apply continuous_pi; intro a
  exact continuous_apply (idxEquiv.symm a)

private lemma p6702StressMat_continuousAt (s : P6614.SpinTwoSource) (hbar : ℝ) (y : E4) (μ ν : Fin 4) :
    ContinuousAt (fun z => p6702StressMat s hbar z μ ν) y := by
  unfold p6702StressMat
  exact ((P6614.actual_stress_smooth s hbar (idxEquiv μ) (idxEquiv ν)).continuous.comp
    continuous_coordEquiv).continuousAt

/-- **Selected Physical D3 Modular Readout on `P6717.originalBall`** (directly from accepted
`P6727.modular .bulk`, normalized by `ħ / (2π)` to energy units matching `geomModularEnergy`
and `actualBallModularEnergy`). -/
def p6727SelectedD3ModularReadout
    (s : P6614.SpinTwoSource) (hbar GN v4 : ℝ) (hv4 : 0 < v4) (M : ℝ) (hM : 0 < M)
    (x u : E4) (hu : FutureUnit u) (r : ℝ) : ℝ :=
  if hr : 0 < r then
    (hbar / (2 * Real.pi)) *
      _root_.limUnder atTop (fun d : ℕ =>
        _root_.limUnder atTop (fun j : ℕ =>
          deriv (P6727.modular .bulk s
            (P6717.originalBall (coordEquiv x) (coordEquiv u)
              ((futureUnit_iff_p1484_futureUnit u).mp hu) r hr)
            hbar GN v4 hv4 M hM d j) 0))
  else 0

/-- **Exact `r > 0` Identification of `p6727SelectedD3ModularReadout` with `P6658Source.ckEnergy`**
via accepted `P6727.bulk_modular_sequential_return`. -/
lemma p6727SelectedD3ModularReadout_eq_ckEnergy
    (s : P6614.SpinTwoSource) (hbar GN v4 : ℝ) (hhbar : 0 < hbar) (hv4 : 0 < v4)
    (M : ℝ) (hM : 0 < M) (x u : E4) (hu : FutureUnit u) {r : ℝ} (hr : 0 < r) :
    p6727SelectedD3ModularReadout s hbar GN v4 hv4 M hM x u hu r =
      P6658Source.ckEnergy s hbar (coordEquiv x) (coordEquiv u)
        (P6702.spatialFrame (coordEquiv x) (coordEquiv u)) r := by
  unfold p6727SelectedD3ModularReadout
  rw [dif_pos hr]
  let B := P6717.originalBall (coordEquiv x) (coordEquiv u)
    ((futureUnit_iff_p1484_futureUnit u).mp hu) r hr
  have hlim := (P6727.bulk_modular_sequential_return s B hbar GN v4 hhbar hv4 M hM).2
  have heq : _root_.limUnder atTop (fun d : ℕ =>
      _root_.limUnder atTop (fun j : ℕ => deriv (P6727.modular .bulk s B hbar GN v4 hv4 M hM d j) 0)) =
      (2 * Real.pi / hbar) * P6658Source.ckEnergy s hbar B.origin B.time B.space B.radius :=
    hlim.limUnder_eq
  rw [heq]
  have hB_o : B.origin = coordEquiv x := P6717.originalBall_origin _ _ _ _ _
  have hB_t : B.time = coordEquiv u := P6717.originalBall_time _ _ _ _ _
  have hB_s : B.space = P6702.spatialFrame (coordEquiv x) (coordEquiv u) := P6717.originalBall_space _ _ _ _ _
  have hB_r : B.radius = r := rfl
  rw [hB_o, hB_t, hB_s, hB_r]
  field_simp [hhbar.ne', Real.pi_ne_zero]

/-- **Exact `o(r⁴)` Selected Physical D3 Modular Bridge to `geomModularEnergy`**:
on the same small balls centered at `x` with future-unit normal `u`, the accepted `P6727`
selected D3 modular readout (`p6727SelectedD3ModularReadout`) agrees with `geomModularEnergy`
to `o(r⁴)` as `r → 0⁺` (ZERO field equation assumed!). -/
theorem p6727_selected_d3_modular_sub_geomModularEnergy_o4
    (s : P6614.SpinTwoSource) (hbar GN v4 : ℝ) (hhbar : 0 < hbar) (hv4 : 0 < v4)
    (M : ℝ) (hM : 0 < M) (x u : E4) (hu : FutureUnit u) :
    let E := minkowskiTetrad x
    let hv : CurvedFutureUnit E u := hu
    Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
      (p6727SelectedD3ModularReadout s hbar GN v4 hv4 M hM x u hu r -
        geomModularEnergy (fun _ => minkowski) (fun _ => minkowski) (p6702StressMat s hbar) x E hv r))
      (𝓝[>] 0) (𝓝 0) := by
  intro E hv
  have hck := P6702.ck_leading_limit s hbar (coordEquiv x) (coordEquiv u)
    (P6702.spatialFrame (coordEquiv x) (coordEquiv u))
  have hp6727_lim : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * p6727SelectedD3ModularReadout s hbar GN v4 hv4 M hM x u hu r)
      (𝓝[>] 0) (𝓝 (geomBallCoeff * pair (p6702StressMat s hbar x) u u)) := by
    have hpairT : P6702.stressForm s hbar (coordEquiv x) (coordEquiv u) (coordEquiv u) =
        pair (p6702StressMat s hbar x) u u := by
      rw [p6702_stressForm_eq_mat, matToP1484Tensor_apply]
    rw [← hpairT, geomBallCoeff_eq_p6702_coefficient]
    refine hck.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [p6727SelectedD3ModularReadout_eq_ckEnergy s hbar GN v4 hhbar hv4 M hM x u hu (mem_Ioi.mp hr),
        inv_pow]
  have hgeom_lim := geomModularEnergy_limit (fun _ => minkowski) (fun _ => minkowski)
    (p6702StressMat s hbar) Set.univ isOpen_univ x (Set.mem_univ x) E hv
    (fun y _ μ ν => p6702StressMat_continuousAt s hbar y μ ν)
  have hsub := hp6727_lim.sub hgeom_lim
  rw [sub_self] at hsub
  exact hsub.congr fun r => by ring

/-- **Exact `o(r⁴)` Selected Physical D3 Modular Bridge to `actualBallModularEnergy`**:
on the same small geodesic balls (`geodesicNormalChart`), the accepted `P6727` selected D3 modular
readout agrees with `actualBallModularEnergy` to `o(r⁴)` as `r → 0⁺` (ZERO field equation assumed!). -/
theorem p6727_selected_d3_modular_sub_actualBallModularEnergy_o4
    (s : P6614.SpinTwoSource) (hbar GN v4 : ℝ) (hhbar : 0 < hbar) (hv4 : 0 < v4)
    (M : ℝ) (hM : 0 < M) (x u : E4) (hu : FutureUnit u) :
    let E := minkowskiTetrad x
    let hv : CurvedFutureUnit E u := hu
    let Ψ := geodesicNormalChart (fun _ => minkowski) (fun _ => minkowski) x (adaptedTetrad E hv)
    Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
      (p6727SelectedD3ModularReadout s hbar GN v4 hv4 M hM x u hu r -
        actualBallModularEnergy (fun _ => minkowski) (p6702StressMat s hbar) Ψ u r))
      (𝓝[>] 0) (𝓝 0) := by
  intro E hv Ψ
  have hg_C3 : ∀ μ ν, ContDiffAt ℝ 3 (fun _ : E4 => minkowski μ ν) x := fun _ _ => contDiffAt_const
  have hsym : ∀ᶠ _ : E4 in 𝓝 x, ∀ a b, minkowski a b = minkowski b a :=
    Filter.Eventually.of_forall fun _ => minkowski_symm
  have hinv : ∀ᶠ _ : E4 in 𝓝 x, minkowski * minkowski = (1 : Mat4) :=
    Filter.Eventually.of_forall fun _ => minkowski_mul_minkowski
  have hΨ : IsRNC2JetChart (fun _ => minkowski) (fun _ => minkowski) x (adaptedTetrad E hv) Ψ :=
    geodesicNormalChart_isRNC2JetChart (fun _ => minkowski) (fun _ => minkowski) x (adaptedTetrad E hv)
      hg_C3 hsym hinv hinv
  have h1 := p6727_selected_d3_modular_sub_geomModularEnergy_o4 s hbar GN v4 hhbar hv4 M hM x u hu
  have h2 := actualBallModularEnergy_sub_geomModularEnergy_o4 (fun _ => minkowski) (fun _ => minkowski)
    (p6702StressMat s hbar) Set.univ isOpen_univ x (Set.mem_univ x) E hv Ψ hΨ hg_C3 hsym hinv hinv
    (fun y _ μ ν => p6702StressMat_continuousAt s hbar y μ ν)
  have hdiff := h1.sub h2
  rw [sub_self] at hdiff
  exact hdiff.congr fun r => by ring

/-- **Same-Ball Physical Area + Selected D3 Modular Bridge (`P6702` + `P6727` + `EinsteinGlobal`)**:
for every `P6614.SpinTwoSource` `s`, `0 < hbar`, `0 < GN`, `0 < v4`, `0 < M`, and every `(x, u)`
with `FutureUnit u`, on the SAME small balls:
1. The actual `P6702` fixed-volume area derivative matches `-geomBallCoeff * pair (p6702EinsteinMat ...) u u` to `o(r⁴)`;
2. The accepted `P6727` selected D3 modular readout agrees with BOTH `geomModularEnergy` and
   `actualBallModularEnergy` to `o(r⁴)`;
3. The combined physical entropy-stationarity functional with `η = 1 / (4 G_N ħ)` vanishes to `o(r⁴)`. -/
theorem p6702_actual_fixed_vol_area_and_p6727_d3_modular_same_ball_bridge
    (s : P6614.SpinTwoSource) (hbar GN v4 : ℝ) (hhbar : 0 < hbar) (hGN : 0 < GN)
    (hv4 : 0 < v4) (M : ℝ) (hM : 0 < M) (x u : E4) (hu : FutureUnit u) :
    let E := minkowskiTetrad x
    let hv : CurvedFutureUnit E u := hu
    let Ψ := geodesicNormalChart (fun _ => minkowski) (fun _ => minkowski) x (adaptedTetrad E hv)
    ∃ (G : P6651.Aug → P6651.Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ρ : ℝ),
      0 < ρ ∧
      ∃ R : ℝ → ℝ → ℝ,
        Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
          deriv (P6683.originalArea s hbar GN G hG hGc
            (P6702.frameParameter (coordEquiv x) (coordEquiv u), r) (R r)) 0)
          (𝓝[>] 0) (𝓝 (-geomBallCoeff * pair (p6702EinsteinMat s hbar GN x) u u)) ∧
        Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
          (p6727SelectedD3ModularReadout s hbar GN v4 hv4 M hM x u hu r -
            geomModularEnergy (fun _ => minkowski) (fun _ => minkowski) (p6702StressMat s hbar) x E hv r))
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
          (p6727SelectedD3ModularReadout s hbar GN v4 hv4 M hM x u hu r -
            actualBallModularEnergy (fun _ => minkowski) (p6702StressMat s hbar) Ψ u r))
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
          ((1 / (4 * GN * hbar)) *
            deriv (P6683.originalArea s hbar GN G hG hGc
              (P6702.frameParameter (coordEquiv x) (coordEquiv u), r) (R r)) 0 +
           (2 * Real.pi / hbar) *
            p6727SelectedD3ModularReadout s hbar GN v4 hv4 M hM x u hu r))
          (𝓝[>] 0) (𝓝 0) := by
  intro E hv Ψ
  obtain ⟨hballs, hEin⟩ := p6702_native_small_balls_bridge_to_einstein_global s hbar GN hhbar hGN
  obtain ⟨G, hG, hGc, ρ, hρ, R, hA, hM_ck⟩ := hballs x u hu
  refine ⟨G, hG, hGc, ρ, hρ, R, ?_, ?_, ?_, ?_⟩
  · simpa only [geomBallCoeff_eq_p6702_coefficient] using hA
  · exact p6727_selected_d3_modular_sub_geomModularEnergy_o4 s hbar GN v4 hhbar hv4 M hM x u hu
  · exact p6727_selected_d3_modular_sub_actualBallModularEnergy_o4 s hbar GN v4 hhbar hv4 M hM x u hu
  · have hQ : Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        p6727SelectedD3ModularReadout s hbar GN v4 hv4 M hM x u hu r)
        (𝓝[>] 0) (𝓝 (P6702.coefficient * pair (p6702StressMat s hbar x) u u)) := by
      refine hM_ck.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [p6727SelectedD3ModularReadout_eq_ckEnergy s hbar GN v4 hhbar hv4 M hM x u hu (mem_Ioi.mp hr)]
    have hcomb := (hA.const_mul (1 / (4 * GN * hbar))).add (hQ.const_mul (2 * Real.pi / hbar))
    have hpair_eq : pair (p6702EinsteinMat s hbar GN x) u u =
        (8 * Real.pi * GN) * pair (p6702StressMat s hbar x) u u := by
      have hx := hEin x
      have hx' : p6702EinsteinMat s hbar GN x = (8 * Real.pi * GN) • p6702StressMat s hbar x := by
        simpa only [zero_smul, add_zero] using hx
      rw [hx']
      unfold pair
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
    have hzero : (1 / (4 * GN * hbar)) * (-P6702.coefficient * pair (p6702EinsteinMat s hbar GN x) u u) +
        (2 * Real.pi / hbar) * (P6702.coefficient * pair (p6702StressMat s hbar x) u u) = 0 := by
      rw [hpair_eq]; field_simp [hGN.ne', hhbar.ne']; ring
    rw [hzero] at hcomb
    exact hcomb.congr fun r => by ring

/-- **Actual Geodesic-Balls Local-to-Global Theorem Calling Accepted `P1484.cft_local_einstein` Verbatim**:
transfers stipulated physical entanglement-equilibrium stationarity on ANY family of `IsRNC2JetChart`
actual geodesic balls (`actualFixedVolAreaDeficit` and `actualBallModularEnergy`) directly into
`hstat_geom` via `hstat_geom_of_actual_geodesic_balls_stationarity`, and invokes
`global_einstein_lambda_from_geometric_balls_via_p1484` (which calls accepted `P1484.cft_local_einstein`
verbatim) to return a single spacetime-constant `Λ₀` and global nonlinear Einstein–Λ equation. -/
theorem global_einstein_lambda_from_actual_geodesic_balls_via_p1484
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (Ψ : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v → (Fin 3 → ℝ) → E4)
    (hΨ : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      IsRNC2JetChart g ginv x (adaptedTetrad (E x hx) hv) (Ψ x hx v hv))
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hstat_actual : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * actualFixedVolAreaDeficit g (Ψ x hx v hv) (Λ x) r +
          (2 * Real.pi / hbar) * actualBallModularEnergy g T (Ψ x hx v hv) v r))
        (𝓝[>] 0) (𝓝 0)) :
    ∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x := by
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y := fun y hy μ ν =>
    (hT_diff y hy μ ν).continuousAt
  have hstat_geom := hstat_geom_of_actual_geodesic_balls_stationarity
    g ginv T Λ U hU E Ψ hΨ hg_C3 hsym_g hinvL hinvR hT_cont eta hbar hstat_actual
  exact global_einstein_lambda_from_geometric_balls_via_p1484
    g ginv T Λ U hU hconn x₀ hx₀ E hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits hstat_geom

/-- **Canonical Actual Geodesic-Balls Local-to-Global Theorem Calling Accepted `P1484.cft_local_einstein`
Verbatim (ZERO Chart Hypothesis!)**:
constructs `geodesicNormalChart` internally for every `(x, v)` via `geodesicNormalChart_isRNC2JetChart`,
transfers stipulated physical stationarity into `hstat_geom`, and invokes accepted
`P1484.cft_local_einstein` verbatim. -/
theorem global_einstein_lambda_from_canonical_geodesic_balls_via_p1484
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hstat_geod : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * actualFixedVolAreaDeficit g
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) (Λ x) r +
          (2 * Real.pi / hbar) * actualBallModularEnergy g T
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) v r))
        (𝓝[>] 0) (𝓝 0)) :
    ∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x :=
  global_einstein_lambda_from_actual_geodesic_balls_via_p1484
    g ginv T Λ U hU hconn x₀ hx₀ E
    (fun x hx _ hv => geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv))
    (fun x hx _ hv => geodesicNormalChart_isRNC2JetChart g ginv x (adaptedTetrad (E x hx) hv)
      (hg_C3 x hx)
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym_g y hy)
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvL y hy)
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvR y hy))
    hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits hstat_geod

/-- **Joint Accepted `V2.C3.BRACKETS` + `V2.C4.GLOBAL` Canonical Actual Geodesic-Balls Return**:
jointly packages accepted `V2.C3.BRACKETS` (`ActualConstraintBrackets` three-brackets &
variable-β Jacobi + `ActualFiniteConstraintReturn` anomaly positivity) with the non-circular
canonical actual geodesic-ball global return (`global_einstein_lambda_return_from_canonical_geodesic_balls`,
ZERO chart hypothesis, ZERO abstract `δA`/`δQ`/`harea_lim`/`hmod_lim`/`hBianchi`!). -/
theorem c3_brackets_and_c4_global_actual_geodesic_balls_joint_return
    {T0 ell : ℝ} (cB : NativeCutoffFourierPerturbation.Cutoff T0 ell) (M_c3 : ℝ) (hM_c3 : 0 < M_c3)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT_c3 : T0 ^ 2 < 1) (hell : 0 < ell)
    (N L : ActualConstraintBrackets.ActualPeriodicBracketReturn.Src → ℝ)
    (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (Y Z : ActualConstraintBrackets.ActualPeriodicBracketReturn.Src →
      ActualConstraintBrackets.ActualPeriodicBracketReturn.Src)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hZs : tsupport Z ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hstat_geod : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * actualFixedVolAreaDeficit g
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) (Λ x) r +
          (2 * Real.pi / hbar) * actualBallModularEnergy g T
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) v r))
        (𝓝[>] 0) (𝓝 0)) :
    (let K₀ := C2D3CompletedFieldReturn.K M_c3 hM_c3
     let H_N := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.H cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell N hN hNs)
     let H_L := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.H cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell L hL hLs)
     let D_β := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.D_beta cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs)
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N H_L = D_β ∧
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_L D_β) +
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_L
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket D_β H_N) +
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket D_β
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N H_L) = 0) ∧
    (0 < ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude ell) ∧
    (∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_three_brackets
      cB M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs Y Z hY hZ hYs hZs).1
  · exact ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_beta_jacobi
      cB M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs
  · exact ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude_pos hell
  · exact global_einstein_lambda_return_from_canonical_geodesic_balls g ginv T Λ U hU hconn x₀ hx₀ E
      hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
      eta hbar GN heta hhbar hGN hunits hstat_geod

/-!
## 3. Exact Flat Geodesic Exponential Identification with `P6727.modular .bulk`, & Zero-`hA_bridge`/Zero-`hQ_bridge` Primary Bridge Endpoints
-/

/-- The `4×4` orthonormal frame matrix built from `P6702.spatialFrame (coordEquiv x) (coordEquiv u)`:
column `0` is `u` and spatial column `a.succ` is `coordEquiv.symm (P6702.spatialFrame (coordEquiv x) (coordEquiv u) (P6658.spatialBasis a))`. -/
def p6702FlatFrameMat (x u : E4) : Mat4 :=
  fun μ α =>
    coordEquiv.symm
      (P6658Einstein.frameColumn (coordEquiv u)
        (P6702.spatialFrame (coordEquiv x) (coordEquiv u)) (idxEquiv α)) μ

private lemma p6702FlatFrameMat_col (x u : E4) (α : Fin 4) :
    (p6702FlatFrameMat x u).mulVec (basisVec α) =
      coordEquiv.symm
        (P6658Einstein.frameColumn (coordEquiv u)
          (P6702.spatialFrame (coordEquiv x) (coordEquiv u)) (idxEquiv α)) := by
  ext μ
  simp [Matrix.mulVec, dotProduct, p6702FlatFrameMat, basisVec_apply]

private lemma p6702FlatFrameMat_transpose_mul_minkowski_mul
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x u : E4) (hu : FutureUnit u) :
    (p6702FlatFrameMat x u)ᵀ * minkowski * (p6702FlatFrameMat x u) = minkowski := by
  have hpair := P6702.frameParameter_pairing s hbar GN (coordEquiv x) (coordEquiv u)
    ((futureUnit_iff_p1484_futureUnit u).mp hu)
  ext α β
  have hpair_ab := hpair (idxEquiv α) (idxEquiv β)
  rw [P6702.eta_form_literal, ← minkowski_eq_p1484_lorentz] at hpair_ab
  have hcol : ∀ γ : Fin 4,
      P6658Einstein.frameColumn (coordEquiv u)
        (P6702.spatialFrame (coordEquiv x) (coordEquiv u)) (idxEquiv γ) =
      coordEquiv ((p6702FlatFrameMat x u).mulVec (basisVec γ)) := by
    intro γ; rw [p6702FlatFrameMat_col]; simp
  rw [hcol α, hcol β, matToP1484Tensor_apply] at hpair_ab
  have hlhs : ((p6702FlatFrameMat x u)ᵀ * minkowski * (p6702FlatFrameMat x u)) α β =
      pair minkowski ((p6702FlatFrameMat x u).mulVec (basisVec α))
        ((p6702FlatFrameMat x u).mulVec (basisVec β)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pair, Matrix.mulVec, dotProduct,
      basisVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [hlhs, hpair_ab]
  fin_cases α <;> fin_cases β <;>
    simp [P6619.eta, idxEquiv, minkowski, P6614.sign]

/-- Exact orthonormal Minkowski tetrad at `x` adapted to future-unit `u` whose spatial axes are
precisely `P6702.spatialFrame (coordEquiv x) (coordEquiv u)`. -/
def p6702FlatTetrad (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (x u : E4) (hu : FutureUnit u) : LorentzTetradAt (fun _ => minkowski) x := by
  let M : Mat4 := p6702FlatFrameMat x u
  let Minv : Mat4 := minkowski * Mᵀ * minkowski
  have hL : Minv * M = 1 := by
    have hM := p6702FlatFrameMat_transpose_mul_minkowski_mul s hbar GN x u hu
    calc Minv * M = minkowski * (Mᵀ * minkowski * M) := by simp [Minv, Matrix.mul_assoc]
      _ = minkowski * minkowski := by rw [hM]
      _ = 1 := minkowski_mul_minkowski
  have hR : M * Minv = 1 := mul_eq_one_comm.mp hL
  refine
    { frame :=
        { toFun := M.mulVec
          map_add' := M.mulVec_add
          map_smul' := M.mulVec_smul
          invFun := Minv.mulVec
          left_inv := fun v => by rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]
          right_inv := fun v => by rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec] }
      orthonormal := fun v w => ?_ }
  have hM := p6702FlatFrameMat_transpose_mul_minkowski_mul s hbar GN x u hu
  have hpair_eq : ∀ A : Mat4, ∀ a b : E4, pair A a b = dotProduct a (A.mulVec b) := fun A a b => by
    simp only [pair, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  change pair minkowski (M.mulVec v) (M.mulVec w) = pair minkowski v w
  rw [hpair_eq, hpair_eq, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]

private lemma p6702FlatTetrad_frame_apply (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (x u : E4) (hu : FutureUnit u) (v : E4) :
    (p6702FlatTetrad s hbar GN x u hu).frame v = (p6702FlatFrameMat x u).mulVec v := rfl

/-- Exact flat geodesic exponential map centered at `x` along the spatial 3-slice of `P6702.spatialFrame`
(`P6717.originalBall`): `ξ ↦ x + E_spatial(ξ)`. -/
def p6702FlatExpChart (x u : E4) (ξ : Fin 3 → ℝ) : E4 :=
  coordEquiv.symm
    (coordEquiv x + P6702.spatialFrame (coordEquiv x) (coordEquiv u) (WithLp.toLp 2 ξ))

/-- **Exact Geodesic ODE Exponential Property of `p6702FlatExpChart`**:
`p6702FlatExpChart x u` satisfies `IsGeodesicExpChart (fun _ => minkowski) (fun _ => minkowski) x
(p6702FlatTetrad s hbar GN x u hu)` identically on flat Minkowski (ZERO field equation assumed!). -/
theorem p6702FlatExpChart_isGeodesicExpChart
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x u : E4) (hu : FutureUnit u) :
    IsGeodesicExpChart (fun _ => minkowski) (fun _ => minkowski) x
      (p6702FlatTetrad s hbar GN x u hu) (p6702FlatExpChart x u) := by
  let L : (Fin 3 → ℝ) →L[ℝ] E4 :=
    { toFun := fun ξ => coordEquiv.symm (P6702.spatialFrame (coordEquiv x) (coordEquiv u) (WithLp.toLp 2 ξ))
      map_add' := fun ξ₁ ξ₂ => by simp [map_add]
      map_smul' := fun c ξ => by simp [map_smul]
      cont := by
        have h1 : Continuous (fun ξ : Fin 3 → ℝ => WithLp.toLp 2 ξ) :=
          (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
        have h2 : Continuous (P6702.spatialFrame (coordEquiv x) (coordEquiv u)) :=
          (P6702.spatialFrame (coordEquiv x) (coordEquiv u)).continuous
        have h3 : Continuous (coordEquiv.symm : P1484.Vector (Fin 3) → E4) := by
          apply continuous_pi; intro μ; exact continuous_apply (idxEquiv μ)
        exact h3.comp (h2.comp h1) }
  have hchart_eq : ∀ ξ, p6702FlatExpChart x u ξ = x + L ξ := by
    intro ξ; unfold p6702FlatExpChart; ext μ; simp [L]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ
    have hproj : ContDiffAt ℝ 3 (fun ξ : Fin 3 → ℝ => x μ + L ξ μ) 0 :=
      contDiffAt_const.add
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).comp L).contDiff.contDiffAt)
    simpa [hchart_eq] using hproj
  · rw [hchart_eq]; simp
  · intro a
    ext μ
    unfold spatialChartJac
    have hfd : fderiv ℝ (p6702FlatExpChart x u) 0 = L := by
      have h := (hasFDerivAt_const x (0 : Fin 3 → ℝ)).add (L.hasFDerivAt (x := 0))
      rw [zero_add] at h
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall hchart_eq)).fderiv
    rw [hfd, p6702FlatTetrad_frame_apply, p6702FlatFrameMat_col]
    have hidx : idxEquiv a.succ = some a := by fin_cases a <;> rfl
    have hbas : WithLp.toLp 2 (Pi.single a (1 : ℝ)) = P6658.spatialBasis a := rfl
    simp [L, hidx, P6658Einstein.frameColumn, hbas]
  · refine ⟨1, zero_lt_one, fun w t _ μ => ?_⟩
    have hgam0 : ∀ α β y, christoffel (fun _ => minkowski) (fun _ => minkowski) μ α β y = 0 := by
      intro α β y
      simp [christoffel, metricDeriv, coordDeriv_const]
    have hline : (fun s : ℝ => p6702FlatExpChart x u (s • w) μ) = fun s => x μ + s * (L w μ) := by
      funext s; rw [hchart_eq]; simp [L.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hline]
    have hd1 : deriv (fun s : ℝ => x μ + s * (L w μ)) = fun _ => L w μ := by
      funext s
      have h := (hasDerivAt_const s (x μ)).add ((hasDerivAt_id s).mul_const (L w μ))
      have hd := h.deriv
      simp only [zero_add, one_mul] at hd
      exact hd
    rw [hd1, deriv_const]
    simp [hgam0]

/-- **EXACT `r > 0` Identification of `selectedD3CurvedBallModular` with Accepted `P6727.modular .bulk`**
on flat Minkowski with the exact `P6702.spatialFrame` exponential chart `p6702FlatExpChart x u`:
for EVERY `P6614.SpinTwoSource` `s`, `0 < hbar`, `GN`, `0 < v4`, `0 < M`, every `(x, u)` with
`FutureUnit u`, and EVERY `r > 0` (exact identity, ZERO linearized Einstein equation assumed!),
`selectedD3CurvedBallModular (p6702StressMat s hbar) (p6702FlatExpChart x u) u hbar r` equals the
exact sequential bulk modular limit of `P6727.modular .bulk` on `P6717.originalBall`! -/
theorem selectedD3CurvedBallModular_eq_p6727_on_flat
    (s : P6614.SpinTwoSource) (hbar GN v4 : ℝ) (hhbar : 0 < hbar) (hv4 : 0 < v4)
    (M : ℝ) (hM : 0 < M) (x u : E4) (hu : FutureUnit u) {r : ℝ} (hr : 0 < r) :
    selectedD3CurvedBallModular (p6702StressMat s hbar) (p6702FlatExpChart x u) u hbar r =
      _root_.limUnder atTop (fun d : ℕ =>
        _root_.limUnder atTop (fun j : ℕ =>
          deriv (P6727.modular .bulk s
            (P6717.originalBall (coordEquiv x) (coordEquiv u)
              ((futureUnit_iff_p1484_futureUnit u).mp hu) r hr)
            hbar GN v4 hv4 M hM d j) 0)) := by
  let B := P6717.originalBall (coordEquiv x) (coordEquiv u)
    ((futureUnit_iff_p1484_futureUnit u).mp hu) r hr
  have hlim := (P6727.bulk_modular_sequential_return s B hbar GN v4 hhbar hv4 M hM).2
  rw [hlim.limUnder_eq]
  have hB_o : B.origin = coordEquiv x := P6717.originalBall_origin _ _ _ _ _
  have hB_t : B.time = coordEquiv u := P6717.originalBall_time _ _ _ _ _
  have hB_s : B.space = P6702.spatialFrame (coordEquiv x) (coordEquiv u) := P6717.originalBall_space _ _ _ _ _
  have hB_r : B.radius = r := rfl
  rw [hB_o, hB_t, hB_s, hB_r]
  unfold selectedD3CurvedBallModular P6658Source.ckEnergy P6658Source.ballWeight
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
  congr 1
  have hlp : WithLp.toLp 2 (fun a : Fin 3 => y a) = y := rfl
  have hpt : p6702FlatExpChart x u (fun a => y a) =
      coordEquiv.symm (coordEquiv x + P6702.spatialFrame (coordEquiv x) (coordEquiv u) y) := by
    unfold p6702FlatExpChart; rw [hlp]
  rw [hpt]
  have hp := matToP1484Tensor_apply
    (p6702StressMat s hbar (coordEquiv.symm (coordEquiv x + P6702.spatialFrame (coordEquiv x) (coordEquiv u) y))) u u
  rw [← hp, ← p6702_stressForm_eq_mat]
  simp [P6702.stressForm]

/-- **Primary Geodesic-Exp + Exact Physical MSS + Selected D3 Modular Local-to-Global Theorem
Calling Accepted `P1484.cft_local_einstein` Verbatim (ZERO `hA_bridge`, ZERO `hQ_bridge`, ZERO
Jet-Model Reference!)**:
transfers stipulated physical stationarity on ANY family of exact geodesic ODE exponential charts
`Ψ` (`IsGeodesicExpChart`) using exact physical `S³`/`ℝ³`/`H³` MSS reference spheres
(`physGeodesicFixedVolAreaDeficit`) and `selectedD3CurvedBallModular` into `hstat_geom`, and
invokes accepted `P1484.cft_local_einstein` verbatim to return a single spacetime-constant `Λ₀`
and the global nonlinear Einstein–Λ equation. -/
theorem global_einstein_lambda_from_geodesic_exp_and_d3_modular_via_p1484
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (Ψ : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v → (Fin 3 → ℝ) → E4)
    (hΨ : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      IsGeodesicExpChart g ginv x (adaptedTetrad (E x hx) hv) (Ψ x hx v hv))
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hstat_phys : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * physGeodesicFixedVolAreaDeficit g (Ψ x hx v hv) (Λ x) r +
          selectedD3CurvedBallModular T (Ψ x hx v hv) v hbar
            (physFixedVolRadius g (Ψ x hx v hv) (Λ x) r)))
        (𝓝[>] 0) (𝓝 0)) :
    ∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x := by
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y := fun y hy μ ν =>
    (hT_diff y hy μ ν).continuousAt
  have hstat_geom := hstat_geom_of_geodesic_exp_and_d3_modular_stationarity
    g ginv T Λ U hU E Ψ hΨ hg_C3 hsym_g hinvL hinvR hT_cont eta hbar hhbar hstat_phys
  exact global_einstein_lambda_from_geometric_balls_via_p1484
    g ginv T Λ U hU hconn x₀ hx₀ E hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits hstat_geom

/-- **Unconditional Canonical-Geodesic Physical-MSS + Same-Volume-Ball Selected D3 Modular
Local-to-Global Theorem Calling Accepted `P1484.cft_local_einstein` Verbatim (ZERO Chart Hypothesis,
ZERO `hA_bridge`, ZERO `hQ_bridge`, ZERO Jet-Model Reference!)**. -/
theorem global_einstein_lambda_from_canonical_geodesic_and_d3_modular_via_p1484
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hstat_phys : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * physGeodesicFixedVolAreaDeficit g
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) (Λ x) r +
          selectedD3CurvedBallModular T
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) v hbar
            (physFixedVolRadius g
              (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) (Λ x) r)))
        (𝓝[>] 0) (𝓝 0)) :
    ∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x := by
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y := fun y hy μ ν =>
    (hT_diff y hy μ ν).continuousAt
  have hstat_geom : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * geomFixedVolAreaDeficit g ginv Λ x (E x hx) hv r +
          (2 * Real.pi / hbar) * geomModularEnergy g ginv T x (E x hx) hv r))
        (𝓝[>] 0) (𝓝 0) := by
    intro x hx v hv
    have hsym_nhds : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym_g y hy
    have hinvL_nhds : ∀ᶠ y in 𝓝 x, g y * ginv y = 1 :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvL y hy
    have hinvR_nhds : ∀ᶠ y in 𝓝 x, ginv y * g y = 1 :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvR y hy
    let Ψ := geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)
    have hRNC : IsRNC2JetChart g ginv x (adaptedTetrad (E x hx) hv) Ψ :=
      geodesicNormalChart_isRNC2JetChart g ginv x (adaptedTetrad (E x hx) hv)
        (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds
    have hA_o4 := (physGeodesicFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
      g ginv Λ x (E x hx) hv Ψ hRNC (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds).const_mul eta
    have hQ_o4 := selectedD3CurvedBallModular_at_physFixedVolRadius_sub_geomModularEnergy_o4
      g ginv T Λ U hU x hx (E x hx) hv Ψ hRNC
      (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds hT_cont hbar hhbar
    have hsub := (hstat_phys x hx v hv).sub (hA_o4.add hQ_o4)
    rw [mul_zero, add_zero, sub_zero] at hsub
    exact hsub.congr fun r => by ring
  exact global_einstein_lambda_from_geometric_balls_via_p1484
    g ginv T Λ U hU hconn x₀ hx₀ E hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits hstat_geom

/-- **Joint Accepted `V2.C3.BRACKETS` + `V2.C4.GLOBAL` Uniform-Ball Exact Geodesic-Exp +
Physical-MSS + Same-Volume-Ball Selected D3 Modular Return (ZERO `hA_bridge`, ZERO `hQ_bridge`,
ZERO Jet-Model Reference!)**. -/
theorem c3_brackets_and_c4_global_geodesic_exp_d3_joint_return
    {T0 ell : ℝ} (cB : NativeCutoffFourierPerturbation.Cutoff T0 ell) (M_c3 : ℝ) (hM_c3 : 0 < M_c3)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT_c3 : T0 ^ 2 < 1) (hell : 0 < ell)
    (N L : ActualConstraintBrackets.ActualPeriodicBracketReturn.Src → ℝ)
    (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hLs : tsupport L ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (Y Z : ActualConstraintBrackets.ActualPeriodicBracketReturn.Src →
      ActualConstraintBrackets.ActualPeriodicBracketReturn.Src)
    (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (hZs : tsupport Z ⊆ ActualSmoothConstraintDomain.ZeroCollar.openCube)
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (Ψ : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v → (Fin 3 → ℝ) → E4)
    (hΨ : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      IsGeodesicExpChart g ginv x (adaptedTetrad (E x hx) hv) (Ψ x hx v hv))
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hCons : ∀ x ∈ U, ∀ ν, covDiv g ginv T x ν = 0)
    (eta hbar GN : ℝ) (heta : eta ≠ 0) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hstat_phys : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * physGeodesicFixedVolAreaDeficit g (Ψ x hx v hv) (Λ x) r +
          selectedD3CurvedBallModular T (Ψ x hx v hv) v hbar
            (physFixedVolRadius g (Ψ x hx v hv) (Λ x) r)))
        (𝓝[>] 0) (𝓝 0)) :
    (let K₀ := C2D3CompletedFieldReturn.K M_c3 hM_c3
     let H_N := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.H cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell N hN hNs)
     let H_L := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.H cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell L hL hLs)
     let D_β := ActualConstraintBrackets.ActualPeriodicBracketReturn.onDomain cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.D_beta cB K₀ M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs)
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N H_L = D_β ∧
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_L D_β) +
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_L
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket D_β H_N) +
     ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket D_β
       (ActualConstraintBrackets.ActualPeriodicBracketReturn.opBracket H_N H_L) = 0) ∧
    (0 < ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude ell) ∧
    (∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_three_brackets
      cB M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs Y Z hY hZ hYs hZs).1
  · exact ActualConstraintBrackets.ActualPeriodicBracketReturn.original_native_domain_beta_jacobi
      cB M_c3 hM_c3 pole z hz hT_c3 hell N L hN hL hNs hLs
  · exact ActualFiniteConstraintReturn.ActualFiniteAnomalyControl.amplitude_pos hell
  · exact global_einstein_lambda_return_from_geodesic_exp_and_d3_modular g ginv T Λ U hU hconn x₀ hx₀ E
      Ψ hΨ hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
      eta hbar GN heta hhbar hGN hunits hstat_phys

end SixBirdsQGGR.Continuum.EinsteinGlobalBridge
end
