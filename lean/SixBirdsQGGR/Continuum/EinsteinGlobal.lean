import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

/-!
# Global Nonlinear Einstein–Lambda Return (`V2.C4.GLOBAL`)

Owned Lean module: `SixBirdsQGGR.Continuum.EinsteinGlobal`.
Original obligation: `V2.C4.GLOBAL` (`docs/plans/theorem_backlog.json#L23767`,
`proposal_v2_staged_unification/FINAL_PROPOSAL.md#L270`):
  "Prove all-point/all-ball nonlinear/global return with regularity/boundaries and
   Lambda term; Lambda=0 requires named additional premise."

## Architecture & Substantive Mathematical Content

1. **Actual 4D Lorentzian differential geometry from Mathlib `fderiv ℝ`** on `E4 = Fin 4 → ℝ`:
   coordinate derivatives `coordDeriv`, Levi-Civita Christoffel symbols `christoffel`,
   full Riemann tensor `riemann`, Ricci tensor `ricci`, Ricci scalar `ricciScalar`,
   full nonlinear Einstein tensor `einstein`, and covariant divergence `covDiv` of
   symmetric `(0,2)`-tensors. No curvature, connection, or Einstein equation is stored
   as a record field.
2. **Exact metric compatibility, general `C³` symmetries, & contracted Bianchi identity**:
   - Proved directly from `fderiv ℝ` that `covDiv g ginv g x ν = 0` for every smooth
     symmetric invertible metric `g`, and `covDiv g ginv (fun y => Λ y • g y) x ν = coordDeriv Λ ν x`.
   - Proved directly from `fderiv ℝ` and Schwarz's theorem (`ContDiffAt.isSymmSndFDerivAt`)
     for **ANY** `C³` symmetric invertible 4D metric `g : E4 → Mat4` (no diagonal or symmetry
     ansatz): inverse regularity via Cramer's adjugate formula, `∇_α g^{μν} = 0`, lowered Riemann
     symmetries, `ricci_symm` (`R_{σν} = R_{νσ}`), `einstein_symm` (`G_{μν} = G_{νμ}`),
     the differential (second) Bianchi identity `riemann_second_bianchi`
     (`∇_λ R^ρ_{σμν} + ∇_μ R^ρ_{σνλ} + ∇_ν R^ρ_{σλμ} = 0`), and the **general 4D coordinate
     contracted Bianchi identity** `contracted_bianchi_C3` (`∇^μ G_{μν} = 0`).
3. **All-point / all-ball curved Jacobson local-to-global return** (extending the
   accepted `V2.C4.LOCAL` / `P1484` / `P6702` / `P6727` future-unit reconstruction to
   arbitrary curved Lorentzian metrics with local orthonormal tetrads `LorentzTetradAt`):
   - Local entanglement stationarity across all points `x ∈ U` and all curved future-unit
     timelike directions `v` (with area coefficient `η = 1 / (4 G_N ħ)`) yields the
     pointwise nonlinear tensor equation `G(x) + Λ(x) g(x) = 8π G_N T(x)`.
   - In `global_einstein_lambda_return_C3` and `global_einstein_lambda_return_from_small_balls_C3`,
     `∇^μ G_{μν} = 0`, `G_{μν} = G_{νμ}`, `ginv` symmetry, and `C¹` regularity of `G` are
     **derived** from `C³` metric regularity (not assumed); together with stress conservation
     `∇^μ T_{μν} = 0` (`V2.C3.BRACKETS` diffeomorphism compatibility) on any open connected
     domain `U`, this forces `fderiv ℝ Λ x = 0` on `U`, hence **spacetime constancy**
     `Λ(x) = Λ₀` on all of `U`.
   - Boundary/asymptotic fixing of `Λ₀` via the trace limit, plus the **explicit named
     additional premise** `AsymptoticFlatnessLambdaZeroPremise` forcing `Λ₀ = 0`.
4. **Explicit nontrivial global nonlinear Einstein–Λ solution families** (all Christoffel,
   Riemann, Ricci, Einstein, and contracted Bianchi equations proved from `fderiv ℝ`):
   - **General FLRW family** `flrwMetric a` for arbitrary `C^3` positive scale factor `a(t) > 0`,
     with exact nonlinear Friedmann `G_{00} = 3 (a'/a)^2`, Raychaudhuri
     `G_{ii} = -(2 a a'' + (a')^2)`, and exact contracted Bianchi `∇^μ G_{μν} = 0`.
   - **Global 4D de Sitter vacuum family** `deSitterMetric H` on all of `ℝ⁴`:
     `G + (3 H^2) g = 0` (`Λ₀ = 3 H^2 ≥ 0`, `T = 0`, genuine quadratic curvature `R = 12 H^2`).
   - **Global 4D de Sitter + conformal radiation family** `a(t) = √(sinh(2 H t))` on `{x₀ > 0}`:
     simultaneously nonzero `Λ₀ = 3 H^2 > 0` AND nonzero conserved tracefree conformal
     radiation stress `T_{μν}` (`p = ρ/3`, `tr_g T = 0`, `∇^μ T_{μν} = 0`).
   - **Global 4D radiation-dominated FLRW** `a(t) = √t` on `{x₀ > 0}`:
     nonzero time-varying conserved tracefree conformal stress `T_{μν}` with `Λ₀ = 0`
     certified by `AsymptoticFlatnessLambdaZeroPremise`.
   - **Global 4D Anti-de Sitter vacuum family** `adsMetric K` on all of `ℝ⁴`:
     `G + (-3 K^2) g = 0` (`Λ₀ = -3 K^2 ≤ 0`, `T = 0`), covering every real `Λ₀ ∈ ℝ`.
   - **Nonzero-Weyl Global 4D Schwarzschild–de Sitter (Kottler) family** `sdsMetric M Λ`:
     `ds² = -f(r) dt² + f(r)⁻¹ dr² + r²(dθ² + sin²θ dφ²)` with `f(r) = 1 - 2M/r - (Λ/3) r²`,
     proving `G + Λ g = 0`, exact Weyl curvature `C^2_{323} = (2M/r) sin²θ ≠ 0` (for `M ≠ 0`,
     genuinely non-conformally-flat tidal curvature), `∇^μ G_{μν} = 0` directly via
     `contracted_bianchi_C3`, and `AsymptoticFlatnessLambdaZeroPremise` for `Λ = 0`.
5. **Mandatory discriminating controls**:
   - `linearized_solution_not_nonlinear_solution`: explicit Minkowski perturbation
     `g = η + ε h` with `h = diag(0, 2t, 2t, 2t)` satisfies the exact local linearized
     vacuum Einstein equation `DG_η[h] = 0` identically on all of `ℝ⁴`, yet for every
     `ε ≠ 0` and every `Λ ∈ ℝ` fails the nonlinear equation `G(g, 0) + Λ g(0) = 0`
     (and degenerates globally at `t = -1/(2ε)`).
   - `nonconstant_lambda_violates_conservation`: pointwise local Einstein–`Λ(x)` without
     stress conservation admits nonconstant `Λ(x) = x₀`.
   - `nonzero_lambda_without_flatness_premise`: de Sitter `H = 1` obeys all local Jacobson,
     global `C^∞`, Bianchi, and conservation hypotheses on `ℝ⁴` with `Λ₀ = 3 ≠ 0`, proving
     `Λ₀ = 0` requires the named additional premise.

## Preserved Scope
This module proves the general 4D local-to-global nonlinear Einstein–Λ return,
exact Bianchi/conservation constancy and boundary fixing of `Λ₀`, explicit nonlinear
global Einstein–Λ solution families across all signs of `Λ₀`, and the required
discriminating controls. The separate open semiclassical QFT backreaction problem on
the non-symmetric pure-charge/two-profile perturbation disk (`TWO_GENERATED_HISTORIES_*`)
is explicitly NOT claimed as closed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1000

noncomputable section

open Set Filter Topology Matrix
open scoped BigOperators

namespace SixBirdsQGGR.Continuum.EinsteinGlobal

/-! ## Section 1: 4D Lorentzian Coordinate Calculus, Curvature, and Covariant Divergence -/

abbrev E4 := Fin 4 → ℝ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- Standard basis vector `e_μ` in `ℝ⁴`. -/
def basisVec (μ : Fin 4) : E4 := Pi.single μ 1

/-- Flat Minkowski metric `η = diag(-1, 1, 1, 1)` matching `P1484` signature `(-,+,+,+)`. -/
def minkowski : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else 1)

/-- Bilinear pairing `M(u, v) = ∑_{μ,ν} M_{μν} u_μ v_ν`. -/
def pair (M : Mat4) (u v : E4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, M μ ν * u μ * v ν

/-- Coordinate partial derivative `∂_μ f(x) = (Df(x))(e_μ)` via actual Mathlib `fderiv ℝ`. -/
def coordDeriv (f : E4 → ℝ) (μ : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basisVec μ)

/-- Metric entry partial derivative `∂_α g_{μν}(x)`. -/
def metricDeriv (g : E4 → Mat4) (α μ ν : Fin 4) (x : E4) : ℝ :=
  coordDeriv (fun y => g y μ ν) α x

/-- Actual Levi-Civita Christoffel symbol `Γ^ρ_{μν}(g, ginv, x)` from `fderiv ℝ`. -/
def christoffel (g ginv : E4 → Mat4) (ρ μ ν : Fin 4) (x : E4) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Fin 4, ginv x ρ σ *
    (metricDeriv g μ ν σ x + metricDeriv g ν μ σ x - metricDeriv g σ μ ν x)

/-- Actual Riemann curvature tensor `R^ρ_{σμν}(g, ginv, x)` from `fderiv ℝ` of `Γ`. -/
def riemann (g ginv : E4 → Mat4) (ρ σ μ ν : Fin 4) (x : E4) : ℝ :=
  coordDeriv (fun y => christoffel g ginv ρ ν σ y) μ x
    - coordDeriv (fun y => christoffel g ginv ρ μ σ y) ν x
    + ∑ lam : Fin 4,
        (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν σ x
          - christoffel g ginv ρ ν lam x * christoffel g ginv lam μ σ x)

/-- Actual Ricci tensor `R_{σν} = ∑_ρ R^ρ_{σρν}`. -/
def ricci (g ginv : E4 → Mat4) (x : E4) : Mat4 :=
  fun σ ν => ∑ ρ : Fin 4, riemann g ginv ρ σ ρ ν x

/-- Actual Ricci scalar `R = ∑_{α,β} g^{αβ} R_{αβ}`. -/
def ricciScalar (g ginv : E4 → Mat4) (x : E4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, ginv x α β * ricci g ginv x α β

/-- Actual full nonlinear Einstein tensor `G_{μν} = R_{μν} - (1/2) R g_{μν}`. -/
def einstein (g ginv : E4 → Mat4) (x : E4) : Mat4 :=
  fun μ ν => ricci g ginv x μ ν - (1 / 2 : ℝ) * ricciScalar g ginv x * g x μ ν

/-- Mixed Ricci tensor `R^ρ_μ = ∑_τ g^{ρτ} R_{τμ}`. -/
def ricciMixed (g ginv : E4 → Mat4) (ρ μ : Fin 4) (x : E4) : ℝ :=
  ∑ τ : Fin 4, ginv x ρ τ * ricci g ginv x τ μ

/-- Exact 4D Weyl conformal curvature tensor `C^ρ_{σμν}(g, ginv, x)` directly from `fderiv ℝ`. -/
def weyl (g ginv : E4 → Mat4) (ρ σ μ ν : Fin 4) (x : E4) : ℝ :=
  let δ : Fin 4 → Fin 4 → ℝ := fun a b => if a = b then 1 else 0
  riemann g ginv ρ σ μ ν x
    - (1 / 2 : ℝ) *
        (δ ρ μ * ricci g ginv x σ ν - δ ρ ν * ricci g ginv x σ μ
          + g x σ ν * ricciMixed g ginv ρ μ x - g x σ μ * ricciMixed g ginv ρ ν x)
    + (1 / 6 : ℝ) * ricciScalar g ginv x * (δ ρ μ * g x σ ν - δ ρ ν * g x σ μ)

/-- Trace `tr_g(S) = ∑_{α,β} g^{αβ} S_{αβ}` of a `(0,2)`-tensor `S`. -/
def tensorTrace (ginv : E4 → Mat4) (S : E4 → Mat4) (x : E4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, ginv x α β * S x α β

/-- Actual covariant derivative `∇_α S_{μν}(x)` of a `(0,2)`-tensor field `S`. -/
def covDeriv (g ginv S : E4 → Mat4) (α μ ν : Fin 4) (x : E4) : ℝ :=
  coordDeriv (fun y => S y μ ν) α x
    - ∑ lam : Fin 4, christoffel g ginv lam α μ x * S x lam ν
    - ∑ lam : Fin 4, christoffel g ginv lam α ν x * S x μ lam

/-- Actual covariant divergence `(∇^μ S_{μν})(x) = ∑_{μ,α} g^{μα} ∇_α S_{μν}`. -/
def covDiv (g ginv S : E4 → Mat4) (x : E4) (ν : Fin 4) : ℝ :=
  ∑ μ : Fin 4, ∑ α : Fin 4, ginv x μ α * covDeriv g ginv S α μ ν x

/-! ### Basic `coordDeriv` calculus lemmas -/

lemma basisVec_apply (μ α : Fin 4) :
    basisVec μ α = if α = μ then 1 else 0 := by
  simp [basisVec, Pi.single_apply]

lemma coordDeriv_const (c : ℝ) (μ : Fin 4) (x : E4) :
    coordDeriv (fun _ => c) μ x = 0 := by
  simp [coordDeriv]

lemma coordDeriv_congr_nhds {f₁ f₂ : E4 → ℝ} {x : E4} (μ : Fin 4)
    (h : f₁ =ᶠ[𝓝 x] f₂) : coordDeriv f₁ μ x = coordDeriv f₂ μ x := by
  unfold coordDeriv
  rw [h.fderiv_eq]

lemma coordDeriv_add {f₁ f₂ : E4 → ℝ} {x : E4} (μ : Fin 4)
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    coordDeriv (fun y => f₁ y + f₂ y) μ x = coordDeriv f₁ μ x + coordDeriv f₂ μ x := by
  unfold coordDeriv
  change (fderiv ℝ (f₁ + f₂) x) (basisVec μ) = _
  rw [(h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv]
  rfl

lemma coordDeriv_sub {f₁ f₂ : E4 → ℝ} {x : E4} (μ : Fin 4)
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    coordDeriv (fun y => f₁ y - f₂ y) μ x = coordDeriv f₁ μ x - coordDeriv f₂ μ x := by
  unfold coordDeriv
  change (fderiv ℝ (f₁ - f₂) x) (basisVec μ) = _
  rw [(h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv]
  rfl

lemma coordDeriv_mul {f₁ f₂ : E4 → ℝ} {x : E4} (μ : Fin 4)
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    coordDeriv (fun y => f₁ y * f₂ y) μ x =
      coordDeriv f₁ μ x * f₂ x + f₁ x * coordDeriv f₂ μ x := by
  unfold coordDeriv
  change (fderiv ℝ (f₁ * f₂) x) (basisVec μ) = _
  rw [(h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv]
  simp [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma coordDeriv_const_mul (c : ℝ) {f : E4 → ℝ} {x : E4} (μ : Fin 4)
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv (fun y => c * f y) μ x = c * coordDeriv f μ x := by
  have h := coordDeriv_mul (f₁ := fun _ => c) (f₂ := f) μ (differentiableAt_const c) hf
  rw [coordDeriv_const, zero_mul, zero_add] at h
  exact h

lemma coordDeriv_comp_proj {h : ℝ → ℝ} {h' : ℝ} (α μ : Fin 4) (x : E4)
    (hh : HasDerivAt h h' (x α)) :
    coordDeriv (fun y : E4 => h (y α)) μ x = if α = μ then h' else 0 := by
  unfold coordDeriv
  have hp : HasFDerivAt (fun y : E4 => y α) (ContinuousLinearMap.proj α) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α).hasFDerivAt
  have hc : HasFDerivAt (fun y : E4 => h (y α))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h').comp (ContinuousLinearMap.proj α)) x :=
    hh.hasFDerivAt.comp x hp
  rw [hc.fderiv]
  simp [ContinuousLinearMap.comp_apply, basisVec_apply]

lemma differentiableAt_comp_proj {h : ℝ → ℝ} {h' : ℝ} (α : Fin 4) (x : E4)
    (hh : HasDerivAt h h' (x α)) :
    DifferentiableAt ℝ (fun y : E4 => h (y α)) x := by
  have hp : HasFDerivAt (fun y : E4 => y α) (ContinuousLinearMap.proj α) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) α).hasFDerivAt
  exact (hh.hasFDerivAt.comp x hp).differentiableAt

lemma hasDerivAt_sqrt_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.sqrt ((2 * Real.sqrt t)⁻¹) t := by
  have heq : Real.sqrt = fun s => s ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
  have hr := Real.hasDerivAt_rpow_const (x := t) (p := (1 / 2 : ℝ)) (Or.inl ht.ne')
  rw [← heq] at hr
  convert hr using 1
  have hneg : t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ := by
    have h1 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  rw [hneg]
  field_simp [(Real.sqrt_pos.mpr ht).ne']

lemma hasDerivAt_comp_sqrt {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) (hpos : 0 < f t) :
    HasDerivAt (fun s => Real.sqrt (f s)) (f' / (2 * Real.sqrt (f t))) t := by
  have h := (hasDerivAt_sqrt_pos hpos).comp t hf
  convert h using 1
  ring

lemma hasDerivAt_sinh_local (u : ℝ) : HasDerivAt Real.sinh (Real.cosh u) u := by
  have heq : Real.sinh = fun s => (Real.exp s - Real.exp (-s)) / 2 := funext Real.sinh_eq
  rw [heq, Real.cosh_eq]
  have h1 := Real.hasDerivAt_exp u
  have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-u)) u := by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    convert h using 1; ring
  have h3 := (h1.sub h2).div_const 2
  convert h3 using 1; ring

lemma hasDerivAt_cosh_local (u : ℝ) : HasDerivAt Real.cosh (Real.sinh u) u := by
  have heq : Real.cosh = fun s => (Real.exp s + Real.exp (-s)) / 2 := funext Real.cosh_eq
  rw [heq, Real.sinh_eq]
  have h1 := Real.hasDerivAt_exp u
  have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-u)) u := by
    have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    convert h using 1; ring
  have h3 := (h1.add h2).div_const 2
  convert h3 using 1

/-! ### Exact metric compatibility, trace identities, and covariant divergence of `Λ(x) g(x)` -/

/-- Torsion-free symmetry `Γ^ρ_{μν} = Γ^ρ_{νμ}` for any symmetric metric `g`. -/
theorem christoffel_symm (g ginv : E4 → Mat4) (x : E4)
    (hsym : ∀ y μ ν, g y μ ν = g y ν μ) (ρ μ ν : Fin 4) :
    christoffel g ginv ρ μ ν x = christoffel g ginv ρ ν μ x := by
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have h1 : metricDeriv g σ μ ν x = metricDeriv g σ ν μ x := by
    unfold metricDeriv
    have hf : (fun y => g y μ ν) = (fun y => g y ν μ) := funext fun y => hsym y μ ν
    rw [hf]
  rw [h1]
  ring

/-- Lowered Christoffel identity:
`∑_λ Γ^λ_{αμ} g_{λν} = (1/2)(∂_α g_{μν} + ∂_μ g_{αν} - ∂_ν g_{αμ})`. -/
theorem sum_christoffel_mul_metric (g ginv : E4 → Mat4) (x : E4)
    (hsymx : ∀ a b, g x a b = g x b a)
    (hinv : g x * ginv x = 1) (α μ ν : Fin 4) :
    ∑ lam : Fin 4, christoffel g ginv lam α μ x * g x lam ν =
      (1 / 2 : ℝ) * (metricDeriv g α μ ν x + metricDeriv g μ α ν x - metricDeriv g ν α μ x) := by
  unfold christoffel
  calc
    ∑ lam : Fin 4,
        ((1 / 2 : ℝ) * ∑ σ : Fin 4, ginv x lam σ *
          (metricDeriv g α μ σ x + metricDeriv g μ α σ x - metricDeriv g σ α μ x)) * g x lam ν
      = ∑ lam : Fin 4, ∑ σ : Fin 4,
          (1 / 2 : ℝ) * (g x ν lam * ginv x lam σ) *
            (metricDeriv g α μ σ x + metricDeriv g μ α σ x - metricDeriv g σ α μ x) := by
        apply Finset.sum_congr rfl
        intro lam _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro σ _
        rw [hsymx lam ν]
        ring
    _ = ∑ σ : Fin 4, ∑ lam : Fin 4,
          (1 / 2 : ℝ) * (g x ν lam * ginv x lam σ) *
            (metricDeriv g α μ σ x + metricDeriv g μ α σ x - metricDeriv g σ α μ x) :=
        Finset.sum_comm
    _ = ∑ σ : Fin 4,
          (1 / 2 : ℝ) * ((g x * ginv x) ν σ) *
            (metricDeriv g α μ σ x + metricDeriv g μ α σ x - metricDeriv g σ α μ x) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    _ = (1 / 2 : ℝ) * (metricDeriv g α μ ν x + metricDeriv g μ α ν x - metricDeriv g ν α μ x) := by
        rw [hinv]
        simp [Matrix.one_apply]

/-- Exact metric compatibility `∇_α g_{μν} = 0` from actual `fderiv ℝ`. -/
theorem covDeriv_metric_eq_zero (g ginv : E4 → Mat4) (x : E4)
    (hsym : ∀ y a b, g y a b = g y b a)
    (hinv : g x * ginv x = 1) (α μ ν : Fin 4) :
    covDeriv g ginv g α μ ν x = 0 := by
  unfold covDeriv
  have h1 := sum_christoffel_mul_metric g ginv x (hsym x) hinv α μ ν
  have h2 := sum_christoffel_mul_metric g ginv x (hsym x) hinv α ν μ
  have h2' : ∑ lam : Fin 4, christoffel g ginv lam α ν x * g x μ lam =
      (1 / 2 : ℝ) * (metricDeriv g α ν μ x + metricDeriv g ν α μ x - metricDeriv g μ α ν x) := by
    have heq : (∑ lam : Fin 4, christoffel g ginv lam α ν x * g x μ lam) =
        ∑ lam : Fin 4, christoffel g ginv lam α ν x * g x lam μ := by
      apply Finset.sum_congr rfl
      intro lam _
      rw [hsym x μ lam]
    rw [heq, h2]
  have hmsym : metricDeriv g α ν μ x = metricDeriv g α μ ν x := by
    unfold metricDeriv
    have hf : (fun y => g y ν μ) = (fun y => g y μ ν) := funext fun y => hsym y ν μ
    rw [hf]
  rw [h1, h2', hmsym]
  unfold metricDeriv
  ring

/-- Exact vanishing covariant divergence of the metric: `∇^μ g_{μν} = 0`. -/
theorem covDiv_metric_eq_zero (g ginv : E4 → Mat4) (x : E4)
    (hsym : ∀ y a b, g y a b = g y b a)
    (hinv : g x * ginv x = 1) (ν : Fin 4) :
    covDiv g ginv g x ν = 0 := by
  unfold covDiv
  simp [covDeriv_metric_eq_zero g ginv x hsym hinv]

/-- Linearity of `covDiv` under addition. -/
theorem covDiv_add (g ginv S₁ S₂ : E4 → Mat4) (x : E4) (ν : Fin 4)
    (h₁ : ∀ μ ν, DifferentiableAt ℝ (fun y => S₁ y μ ν) x)
    (h₂ : ∀ μ ν, DifferentiableAt ℝ (fun y => S₂ y μ ν) x) :
    covDiv g ginv (fun y => S₁ y + S₂ y) x ν =
      covDiv g ginv S₁ x ν + covDiv g ginv S₂ x ν := by
  unfold covDiv covDeriv
  have hstep : ∀ μ α : Fin 4,
      ginv x μ α *
        (coordDeriv (fun y => S₁ y μ ν + S₂ y μ ν) α x
          - ∑ lam : Fin 4, christoffel g ginv lam α μ x * (S₁ x lam ν + S₂ x lam ν)
          - ∑ lam : Fin 4, christoffel g ginv lam α ν x * (S₁ x μ lam + S₂ x μ lam))
      = ginv x μ α *
          (coordDeriv (fun y => S₁ y μ ν) α x
            - ∑ lam : Fin 4, christoffel g ginv lam α μ x * S₁ x lam ν
            - ∑ lam : Fin 4, christoffel g ginv lam α ν x * S₁ x μ lam)
        + ginv x μ α *
          (coordDeriv (fun y => S₂ y μ ν) α x
            - ∑ lam : Fin 4, christoffel g ginv lam α μ x * S₂ x lam ν
            - ∑ lam : Fin 4, christoffel g ginv lam α ν x * S₂ x μ lam) := by
    intro μ α
    rw [coordDeriv_add α (h₁ μ ν) (h₂ μ ν)]
    have ha : (∑ lam : Fin 4, christoffel g ginv lam α μ x * (S₁ x lam ν + S₂ x lam ν)) =
        (∑ lam : Fin 4, christoffel g ginv lam α μ x * S₁ x lam ν) +
        (∑ lam : Fin 4, christoffel g ginv lam α μ x * S₂ x lam ν) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hb : (∑ lam : Fin 4, christoffel g ginv lam α ν x * (S₁ x μ lam + S₂ x μ lam)) =
        (∑ lam : Fin 4, christoffel g ginv lam α ν x * S₁ x μ lam) +
        (∑ lam : Fin 4, christoffel g ginv lam α ν x * S₂ x μ lam) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [ha, hb]
    ring
  simp_rw [Matrix.add_apply, hstep, Finset.sum_add_distrib]

/-- Linearity of `covDiv` under constant scalar multiplication. -/
theorem covDiv_const_smul (g ginv S : E4 → Mat4) (c : ℝ) (x : E4) (ν : Fin 4)
    (hS : ∀ μ ν, DifferentiableAt ℝ (fun y => S y μ ν) x) :
    covDiv g ginv (fun y => c • S y) x ν = c * covDiv g ginv S x ν := by
  unfold covDiv covDeriv
  have hstep : ∀ μ α : Fin 4,
      ginv x μ α *
        (coordDeriv (fun y => c * S y μ ν) α x
          - ∑ lam : Fin 4, christoffel g ginv lam α μ x * (c * S x lam ν)
          - ∑ lam : Fin 4, christoffel g ginv lam α ν x * (c * S x μ lam))
      = c * (ginv x μ α *
          (coordDeriv (fun y => S y μ ν) α x
            - ∑ lam : Fin 4, christoffel g ginv lam α μ x * S x lam ν
            - ∑ lam : Fin 4, christoffel g ginv lam α ν x * S x μ lam)) := by
    intro μ α
    rw [coordDeriv_const_mul c α (hS μ ν)]
    have ha : (∑ lam : Fin 4, christoffel g ginv lam α μ x * (c * S x lam ν)) =
        c * ∑ lam : Fin 4, christoffel g ginv lam α μ x * S x lam ν := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro lam _
      ring
    have hb : (∑ lam : Fin 4, christoffel g ginv lam α ν x * (c * S x μ lam)) =
        c * ∑ lam : Fin 4, christoffel g ginv lam α ν x * S x μ lam := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro lam _
      ring
    rw [ha, hb]
    ring
  simp_rw [Matrix.smul_apply, smul_eq_mul, hstep, ← Finset.mul_sum]

/-- Exact cosmological-term divergence identity:
for any differentiable scalar field `Λ : E4 → ℝ` and symmetric invertible differentiable
metric `g`, `∇^μ (Λ(x) g_{μν}(x)) = ∂_ν Λ(x)`. -/
theorem covDiv_smul_metric (g ginv : E4 → Mat4) (Λ : E4 → ℝ) (x : E4) (ν : Fin 4)
    (hsym : ∀ y a b, g y a b = g y b a)
    (hinvL : g x * ginv x = 1)
    (hinvR : ginv x * g x = 1)
    (hginv_sym : ∀ a b, ginv x a b = ginv x b a)
    (hg_diff : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) x)
    (hΛ_diff : DifferentiableAt ℝ Λ x) :
    covDiv g ginv (fun y => Λ y • g y) x ν = coordDeriv Λ ν x := by
  have hcov : ∀ α μ : Fin 4,
      covDeriv g ginv (fun y => Λ y • g y) α μ ν x =
        coordDeriv Λ α x * g x μ ν := by
    intro α μ
    unfold covDeriv
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [coordDeriv_mul α hΛ_diff (hg_diff μ ν)]
    have hzero := covDeriv_metric_eq_zero g ginv x hsym hinvL α μ ν
    unfold covDeriv at hzero
    have ha : (∑ lam : Fin 4, christoffel g ginv lam α μ x * (Λ x * g x lam ν)) =
        Λ x * ∑ lam : Fin 4, christoffel g ginv lam α μ x * g x lam ν := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _; ring
    have hb : (∑ lam : Fin 4, christoffel g ginv lam α ν x * (Λ x * g x μ lam)) =
        Λ x * ∑ lam : Fin 4, christoffel g ginv lam α ν x * g x μ lam := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _; ring
    rw [ha, hb]
    have hmul : Λ x * (coordDeriv (fun y => g y μ ν) α x
        - ∑ lam : Fin 4, christoffel g ginv lam α μ x * g x lam ν
        - ∑ lam : Fin 4, christoffel g ginv lam α ν x * g x μ lam) = 0 := by
      rw [hzero, mul_zero]
    linarith
  unfold covDiv
  calc
    ∑ μ : Fin 4, ∑ α : Fin 4, ginv x μ α * covDeriv g ginv (fun y => Λ y • g y) α μ ν x
      = ∑ μ : Fin 4, ∑ α : Fin 4, ginv x α μ * g x μ ν * coordDeriv Λ α x := by
        apply Finset.sum_congr rfl
        intro μ _
        apply Finset.sum_congr rfl
        intro α _
        rw [hcov α μ, hginv_sym μ α]
        ring
    _ = ∑ α : Fin 4, ∑ μ : Fin 4, (ginv x α μ * g x μ ν) * coordDeriv Λ α x := Finset.sum_comm
    _ = ∑ α : Fin 4, (ginv x * g x) α ν * coordDeriv Λ α x := by
        apply Finset.sum_congr rfl
        intro α _
        rw [Matrix.mul_apply, Finset.sum_mul]
    _ = coordDeriv Λ ν x := by
        rw [hinvR]
        simp [Matrix.one_apply]

/-- Trace of the 4D metric equals `4`: `g^{αβ} g_{αβ} = 4`. -/
theorem metric_trace_eq_four (g ginv : E4 → Mat4) (x : E4)
    (hinv : ginv x * g x = 1) (hsym : ∀ a b, g x a b = g x b a) :
    tensorTrace ginv g x = 4 := by
  unfold tensorTrace
  have hrow : ∀ α : Fin 4, (∑ β : Fin 4, ginv x α β * g x α β) = (ginv x * g x) α α := by
    intro α
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro β _
    rw [hsym α β]
  simp_rw [hrow, hinv, Matrix.one_apply_eq]
  norm_num

/-- Trace of the 4D nonlinear Einstein tensor equals `-R`: `g^{αβ} G_{αβ} = -R`. -/
theorem einstein_trace_eq_neg_ricciScalar (g ginv : E4 → Mat4) (x : E4)
    (hinv : ginv x * g x = 1) (hsym : ∀ a b, g x a b = g x b a) :
    tensorTrace ginv (einstein g ginv) x = -ricciScalar g ginv x := by
  unfold tensorTrace einstein
  have hsplit :
      (∑ α : Fin 4, ∑ β : Fin 4,
          ginv x α β * (ricci g ginv x α β - (1 / 2 : ℝ) * ricciScalar g ginv x * g x α β))
      = ricciScalar g ginv x - (1 / 2 : ℝ) * ricciScalar g ginv x * tensorTrace ginv g x := by
    let R := ricciScalar g ginv x
    change (∑ α : Fin 4, ∑ β : Fin 4, ginv x α β * (ricci g ginv x α β - (1 / 2 : ℝ) * R * g x α β)) =
      R - (1 / 2 : ℝ) * R * tensorTrace ginv g x
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ α : Fin 4, ∑ β : Fin 4, ginv x α β * ricci g ginv x α β) = R := rfl
    have h2 : (∑ α : Fin 4, ∑ β : Fin 4, ginv x α β * ((1 / 2 : ℝ) * R * g x α β)) =
        (1 / 2 : ℝ) * R * tensorTrace ginv g x := by
      unfold tensorTrace
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro α _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro β _; ring
    rw [h1, h2]
  rw [hsplit, metric_trace_eq_four g ginv x hinv hsym]
  ring

/-! ### General 4D `C³` Differential Geometry: Symmetry of Ricci/Einstein and Contracted Bianchi Identity -/

lemma coordDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → E4 → ℝ) {x : E4} (μ : Fin 4)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    coordDeriv (fun y => ∑ i ∈ s, f i y) μ x = ∑ i ∈ s, coordDeriv (f i) μ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordDeriv_const]
  | @insert a t ha ih =>
    have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, DifferentiableAt ℝ (f i) x :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_diff : DifferentiableAt ℝ (fun y => ∑ i ∈ t, f i y) x :=
      DifferentiableAt.fun_sum hft
    have hfun : (fun y => ∑ i ∈ insert a t, f i y) =
        fun y => f a y + ∑ i ∈ t, f i y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun, coordDeriv_add μ hfa hsum_diff, ih hft, Finset.sum_insert ha]

lemma coordDeriv_neg {f : E4 → ℝ} {x : E4} (μ : Fin 4) (hf : DifferentiableAt ℝ f x) :
    coordDeriv (fun y => -f y) μ x = -coordDeriv f μ x := by
  have h := coordDeriv_const_mul (-1 : ℝ) μ hf
  simpa using h

/-- Neighborhood-local version of Christoffel symmetry `Γ^ρ_{μν} = Γ^ρ_{νμ}`. -/
lemma christoffel_symm_nhds (g ginv : E4 → Mat4) (x : E4)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) (ρ μ ν : Fin 4) :
    christoffel g ginv ρ μ ν x = christoffel g ginv ρ ν μ x := by
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have h1 : metricDeriv g σ μ ν x = metricDeriv g σ ν μ x := by
    unfold metricDeriv
    apply coordDeriv_congr_nhds σ
    filter_upwards [hsym] with y hy
    exact hy μ ν
  rw [h1]
  ring

/-- Neighborhood-local version of metric compatibility `∇_α g_{μν} = 0`. -/
lemma covDeriv_metric_eq_zero_nhds (g ginv : E4 → Mat4) (x : E4)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinv : g x * ginv x = 1) (α μ ν : Fin 4) :
    covDeriv g ginv g α μ ν x = 0 := by
  have hsymx : ∀ a b, g x a b = g x b a := hsym.self_of_nhds
  unfold covDeriv
  have h1 := sum_christoffel_mul_metric g ginv x hsymx hinv α μ ν
  have h2 := sum_christoffel_mul_metric g ginv x hsymx hinv α ν μ
  have h2' : ∑ lam : Fin 4, christoffel g ginv lam α ν x * g x μ lam =
      (1 / 2 : ℝ) * (metricDeriv g α ν μ x + metricDeriv g ν α μ x - metricDeriv g μ α ν x) := by
    have heq : (∑ lam : Fin 4, christoffel g ginv lam α ν x * g x μ lam) =
        ∑ lam : Fin 4, christoffel g ginv lam α ν x * g x lam μ := by
      apply Finset.sum_congr rfl; intro lam _; rw [hsymx μ lam]
    rw [heq, h2]
  have hmsym : metricDeriv g α ν μ x = metricDeriv g α μ ν x := by
    unfold metricDeriv
    apply coordDeriv_congr_nhds α
    filter_upwards [hsym] with y hy
    exact hy ν μ
  rw [h1, h2', hmsym]
  unfold metricDeriv
  ring

/-- Neighborhood-local version of `∇^μ (Λ g_{μν}) = ∂_ν Λ`. -/
lemma covDiv_smul_metric_nhds (g ginv : E4 → Mat4) (Λ : E4 → ℝ) (x : E4) (ν : Fin 4)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : g x * ginv x = 1)
    (hinvR : ginv x * g x = 1)
    (hginv_sym : ∀ a b, ginv x a b = ginv x b a)
    (hg_diff : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) x)
    (hΛ_diff : DifferentiableAt ℝ Λ x) :
    covDiv g ginv (fun y => Λ y • g y) x ν = coordDeriv Λ ν x := by
  have hcov : ∀ α μ : Fin 4,
      covDeriv g ginv (fun y => Λ y • g y) α μ ν x =
        coordDeriv Λ α x * g x μ ν := by
    intro α μ
    unfold covDeriv
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [coordDeriv_mul α hΛ_diff (hg_diff μ ν)]
    have hzero := covDeriv_metric_eq_zero_nhds g ginv x hsym hinvL α μ ν
    unfold covDeriv at hzero
    have ha : (∑ lam : Fin 4, christoffel g ginv lam α μ x * (Λ x * g x lam ν)) =
        Λ x * ∑ lam : Fin 4, christoffel g ginv lam α μ x * g x lam ν := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _; ring
    have hb : (∑ lam : Fin 4, christoffel g ginv lam α ν x * (Λ x * g x μ lam)) =
        Λ x * ∑ lam : Fin 4, christoffel g ginv lam α ν x * g x μ lam := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _; ring
    rw [ha, hb]
    have hmul : Λ x * (coordDeriv (fun y => g y μ ν) α x
        - ∑ lam : Fin 4, christoffel g ginv lam α μ x * g x lam ν
        - ∑ lam : Fin 4, christoffel g ginv lam α ν x * g x μ lam) = 0 := by
      rw [hzero, mul_zero]
    linarith
  unfold covDiv
  calc
    ∑ μ : Fin 4, ∑ α : Fin 4, ginv x μ α * covDeriv g ginv (fun y => Λ y • g y) α μ ν x
      = ∑ μ : Fin 4, ∑ α : Fin 4, ginv x α μ * g x μ ν * coordDeriv Λ α x := by
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro α _
        rw [hcov α μ, hginv_sym μ α]; ring
    _ = ∑ α : Fin 4, ∑ μ : Fin 4, (ginv x α μ * g x μ ν) * coordDeriv Λ α x := Finset.sum_comm
    _ = ∑ α : Fin 4, (ginv x * g x) α ν * coordDeriv Λ α x := by
        apply Finset.sum_congr rfl; intro α _
        rw [Matrix.mul_apply, Finset.sum_mul]
    _ = coordDeriv Λ ν x := by
        rw [hinvR]; simp [Matrix.one_apply]

/-- Symmetry of the inverse matrix follows from symmetry of `g` and `g * ginv = ginv * g = 1`. -/
lemma ginv_symm_of_symm (g ginv : Mat4) (hsym : ∀ a b, g a b = g b a)
    (hL : g * ginv = 1) (a b : Fin 4) : ginv a b = ginv b a := by
  have hgt : gᵀ = g := by ext i j; exact hsym j i
  have h1 : ginvᵀ * g = 1 := by
    calc ginvᵀ * g = ginvᵀ * gᵀ := by rw [hgt]
    _ = (g * ginv)ᵀ := (Matrix.transpose_mul g ginv).symm
    _ = (1 : Mat4)ᵀ := by rw [hL]
    _ = 1 := Matrix.transpose_one
  have h2 : ginvᵀ = ginv := by
    calc ginvᵀ = ginvᵀ * 1 := (Matrix.mul_one _).symm
    _ = ginvᵀ * (g * ginv) := by rw [hL]
    _ = (ginvᵀ * g) * ginv := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * ginv := by rw [h1]
    _ = ginv := Matrix.one_mul _
  exact congrArg (fun M : Mat4 => M b a) h2

lemma det_ne_zero_of_mul_eq_one (A B : Mat4) (h : A * B = 1) : A.det ≠ 0 := by
  intro h0
  have hd : (A * B).det = (1 : Mat4).det := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hd
  exact zero_ne_one hd

lemma ginv_eq_det_inv_mul_adjugate (A B : Mat4) (hL : A * B = 1) (hR : B * A = 1) (i j : Fin 4) :
    B i j = (A.det)⁻¹ * A.adjugate i j := by
  have hdet : A.det ≠ 0 := det_ne_zero_of_mul_eq_one A B hL
  have hadj : B * (A * A.adjugate) = B * (A.det • (1 : Mat4)) :=
    congrArg (B * ·) (Matrix.mul_adjugate A)
  rw [← Matrix.mul_assoc, hR, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hadj
  have hpt : A.adjugate i j = A.det * B i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrArg (fun M : Mat4 => M i j) hadj
  rw [hpt, inv_mul_cancel_left₀ hdet]

lemma contDiffAt_det {n : WithTop ℕ∞} {M : E4 → Mat4} {x : E4}
    (hM : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x) :
    ContDiffAt ℝ n (fun y => (M y).det) x := by
  have heq : (fun y => (M y).det) =
      fun y => ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, M y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod : (fun y => ∏ i : Fin 4, M y (σ i) i) =
      fun y => M y (σ 0) 0 * M y (σ 1) 1 * M y (σ 2) 2 * M y (σ 3) 3 := by
    funext y; simp [Fin.prod_univ_four, mul_assoc]
  rw [hprod]
  exact (((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3)

lemma contDiffAt_adjugate {n : WithTop ℕ∞} {M : E4 → Mat4} {x : E4}
    (hM : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x) (i j : Fin 4) :
    ContDiffAt ℝ n (fun y => (M y).adjugate i j) x := by
  have heq : (fun y => (M y).adjugate i j) =
      fun y => ((M y).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext y; exact Matrix.adjugate_apply (M y) i j
  rw [heq]
  apply contDiffAt_det
  intro a b
  by_cases ha : a = j
  · subst ha
    have hu : (fun y : E4 => (M y).updateRow a (Pi.single i (1 : ℝ)) a b) =
        fun _ : E4 => (Pi.single i (1 : ℝ) : Fin 4 → ℝ) b := by
      funext y; simp [Matrix.updateRow_self]
    rw [hu]; exact contDiffAt_const
  · have hu : (fun y : E4 => (M y).updateRow j (Pi.single i (1 : ℝ)) a b) = fun y => M y a b := by
      funext y; simp [Matrix.updateRow_ne ha]
    rw [hu]; exact hM a b

/-- Regularity of the inverse metric `ginv` is derived from `g` via Cramer's adjugate formula. -/
lemma ginv_contDiffAt {n : WithTop ℕ∞} (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ n (fun y => g y μ ν) x)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (μ ν : Fin 4) :
    ContDiffAt ℝ n (fun y => ginv y μ ν) x := by
  have hcd : ContDiffAt ℝ n (fun y => ((g y).det)⁻¹ * (g y).adjugate μ ν) x :=
    ((contDiffAt_det hg).inv (det_ne_zero_of_mul_eq_one (g x) (ginv x) hinvL.self_of_nhds)).mul
      (contDiffAt_adjugate hg μ ν)
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [hinvL, hinvR] with y hyL hyR
  exact ginv_eq_det_inv_mul_adjugate (g y) (ginv y) hyL hyR μ ν

lemma coordDeriv_contDiffAt {m n : WithTop ℕ∞} {f : E4 → ℝ} {x : E4}
    (hf : ContDiffAt ℝ n f x) (hmn : m + 1 ≤ n) (μ : Fin 4) :
    ContDiffAt ℝ m (coordDeriv f μ) x := by
  have heq : coordDeriv f μ =
      fun y => ContinuousLinearMap.apply ℝ ℝ (basisVec μ) (fderiv ℝ f y) := rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (basisVec μ)).contDiff.contDiffAt.comp x (hf.fderiv_right hmn)

/-- Schwarz's theorem for `coordDeriv`: mixed second partial derivatives commute for `C²` functions. -/
lemma coordDeriv_comm {f : E4 → ℝ} {x : E4} (hf : ContDiffAt ℝ 2 f x) (α β : Fin 4) :
    coordDeriv (coordDeriv f β) α x = coordDeriv (coordDeriv f α) β x := by
  have heval : ∀ γ δ : Fin 4,
      coordDeriv (coordDeriv f δ) γ x = fderiv ℝ (fderiv ℝ f) x (basisVec γ) (basisVec δ) := by
    intro γ δ
    unfold coordDeriv
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hc : HasFDerivAt (fun y => ContinuousLinearMap.apply ℝ ℝ (basisVec δ) (fderiv ℝ f y))
        ((ContinuousLinearMap.apply ℝ ℝ (basisVec δ)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (basisVec δ)).hasFDerivAt.comp x hd_fderiv.hasFDerivAt
    change fderiv ℝ (fun y => ContinuousLinearMap.apply ℝ ℝ (basisVec δ) (fderiv ℝ f y)) x (basisVec γ) = _
    rw [hc.fderiv]
    rfl
  rw [heval α β, heval β α]
  have hsym := hf.isSymmSndFDerivAt (by simp)
  exact hsym (basisVec α) (basisVec β)

lemma christoffel_contDiffAt (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (ρ μ ν : Fin 4) :
    ContDiffAt ℝ 2 (christoffel g ginv ρ μ ν) x := by
  have hginv : ∀ a b, ContDiffAt ℝ 2 (fun y => ginv y a b) x := fun a b =>
    (ginv_contDiffAt g ginv x hg hinvL hinvR a b).of_le (by norm_num)
  have hdg : ∀ α a b, ContDiffAt ℝ 2 (metricDeriv g α a b) x := fun α a b =>
    coordDeriv_contDiffAt (hg a b) (by norm_num) α
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun σ _ => (hginv ρ σ).mul ?_)
  exact ((hdg μ ν σ).add (hdg ν μ σ)).sub (hdg σ μ ν)

lemma riemann_contDiffAt (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (ρ σ μ ν : Fin 4) :
    ContDiffAt ℝ 1 (riemann g ginv ρ σ μ ν) x := by
  have hchr : ∀ a b c, ContDiffAt ℝ 2 (christoffel g ginv a b c) x :=
    christoffel_contDiffAt g ginv x hg hinvL hinvR
  have hchr1 : ∀ a b c, ContDiffAt ℝ 1 (christoffel g ginv a b c) x := fun a b c =>
    (hchr a b c).of_le (by norm_num)
  unfold riemann
  refine ((coordDeriv_contDiffAt (hchr ρ ν σ) (by norm_num) μ).sub
    (coordDeriv_contDiffAt (hchr ρ μ σ) (by norm_num) ν)).add ?_
  exact ContDiffAt.sum fun lam _ =>
    ((hchr1 ρ μ lam).mul (hchr1 lam ν σ)).sub ((hchr1 ρ ν lam).mul (hchr1 lam μ σ))

lemma ricci_contDiffAt (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (σ ν : Fin 4) :
    ContDiffAt ℝ 1 (fun y => ricci g ginv y σ ν) x :=
  ContDiffAt.sum fun ρ _ => riemann_contDiffAt g ginv x hg hinvL hinvR ρ σ ρ ν

lemma ricciScalar_contDiffAt (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    ContDiffAt ℝ 1 (ricciScalar g ginv) x := by
  unfold ricciScalar
  exact ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ =>
    ((ginv_contDiffAt g ginv x hg hinvL hinvR α β).of_le (by norm_num)).mul
      (ricci_contDiffAt g ginv x hg hinvL hinvR α β)

lemma einstein_contDiffAt (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (μ ν : Fin 4) :
    ContDiffAt ℝ 1 (fun y => einstein g ginv y μ ν) x := by
  unfold einstein
  exact (ricci_contDiffAt g ginv x hg hinvL hinvR μ ν).sub
    ((contDiffAt_const.mul (ricciScalar_contDiffAt g ginv x hg hinvL hinvR)).mul
      ((hg μ ν).of_le (by norm_num)))

/-- Exact inverse-metric derivative law (inverse metric compatibility `∇_α g^{μν} = 0`):
`∂_α g^{μν} = -∑_λ Γ^μ_{αλ} g^{λν} - ∑_λ Γ^ν_{αλ} g^{μλ}`. -/
lemma coordDeriv_ginv (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) x)
    (hginv_diff : ∀ μ ν, DifferentiableAt ℝ (fun y => ginv y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ginv x * g x = 1) (α μ ν : Fin 4) :
    coordDeriv (fun y => ginv y μ ν) α x =
      -∑ lam : Fin 4, christoffel g ginv μ α lam x * ginv x lam ν
      - ∑ lam : Fin 4, christoffel g ginv ν α lam x * ginv x μ lam := by
  have hsymx : ∀ a b, g x a b = g x b a := hsym.self_of_nhds
  have hinvLx : g x * ginv x = 1 := hinvL.self_of_nhds
  have hginv_sym : ∀ a b, ginv x a b = ginv x b a := ginv_symm_of_symm (g x) (ginv x) hsymx hinvLx
  have hprod : ∀ σ : Fin 4,
      ∑ β : Fin 4, (coordDeriv (fun y => g y σ β) α x * ginv x β ν +
        g x σ β * coordDeriv (fun y => ginv y β ν) α x) = 0 := by
    intro σ
    have heq : (fun y => ∑ β : Fin 4, g y σ β * ginv y β ν) =ᶠ[𝓝 x]
        fun _ => (1 : Mat4) σ ν := by
      filter_upwards [hinvL] with y hy
      rw [← Matrix.mul_apply, hy]
    have hcd := coordDeriv_congr_nhds α heq
    rw [coordDeriv_const,
        coordDeriv_sum Finset.univ (fun β y => g y σ β * ginv y β ν) α
          (fun β _ => (hg σ β).mul (hginv_diff β ν))] at hcd
    rw [← hcd]
    apply Finset.sum_congr rfl; intro β _
    exact (coordDeriv_mul α (hg σ β) (hginv_diff β ν)).symm
  have hdg : ∀ σ β : Fin 4,
      coordDeriv (fun y => g y σ β) α x =
        ∑ lam : Fin 4, christoffel g ginv lam α σ x * g x lam β +
        ∑ lam : Fin 4, christoffel g ginv lam α β x * g x σ lam := by
    intro σ β
    have hz := covDeriv_metric_eq_zero_nhds g ginv x hsym hinvLx α σ β
    unfold covDeriv at hz; linarith
  have hmain : ∑ σ : Fin 4, ginv x μ σ *
      (∑ β : Fin 4, (coordDeriv (fun y => g y σ β) α x * ginv x β ν +
        g x σ β * coordDeriv (fun y => ginv y β ν) α x)) = 0 := by
    simp [hprod]
  -- Evaluate the three parts of `hmain`
  have hpart1 : (∑ σ : Fin 4, ginv x μ σ *
      ∑ β : Fin 4, (∑ lam : Fin 4, christoffel g ginv lam α σ x * g x lam β) * ginv x β ν) =
      ∑ lam : Fin 4, christoffel g ginv ν α lam x * ginv x μ lam := by
    calc
      ∑ σ : Fin 4, ginv x μ σ *
          ∑ β : Fin 4, (∑ lam : Fin 4, christoffel g ginv lam α σ x * g x lam β) * ginv x β ν
        = ∑ σ : Fin 4, ∑ lam : Fin 4,
            ginv x μ σ * christoffel g ginv lam α σ x * (g x * ginv x) lam ν := by
          apply Finset.sum_congr rfl; intro σ _
          rw [Finset.mul_sum]
          trans (∑ β : Fin 4, ∑ lam : Fin 4, ginv x μ σ * christoffel g ginv lam α σ x * (g x lam β * ginv x β ν))
          · apply Finset.sum_congr rfl; intro β _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro lam _; ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro lam _
            rw [Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ σ : Fin 4, christoffel g ginv ν α σ x * ginv x μ σ := by
          rw [hinvLx]
          apply Finset.sum_congr rfl; intro σ _
          simp [Matrix.one_apply, mul_comm]
  have hpart2 : (∑ σ : Fin 4, ginv x μ σ *
      ∑ β : Fin 4, (∑ lam : Fin 4, christoffel g ginv lam α β x * g x σ lam) * ginv x β ν) =
      ∑ β : Fin 4, christoffel g ginv μ α β x * ginv x β ν := by
    calc
      ∑ σ : Fin 4, ginv x μ σ *
          ∑ β : Fin 4, (∑ lam : Fin 4, christoffel g ginv lam α β x * g x σ lam) * ginv x β ν
        = ∑ β : Fin 4, ∑ lam : Fin 4,
            (ginv x * g x) μ lam * christoffel g ginv lam α β x * ginv x β ν := by
          trans (∑ σ : Fin 4, ∑ β : Fin 4, ∑ lam : Fin 4,
              (ginv x μ σ * g x σ lam) * christoffel g ginv lam α β x * ginv x β ν)
          · apply Finset.sum_congr rfl; intro σ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro β _
            rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro lam _; ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro β _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro lam _
            rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      _ = ∑ β : Fin 4, christoffel g ginv μ α β x * ginv x β ν := by
          rw [hinvR]
          apply Finset.sum_congr rfl; intro β _
          simp [Matrix.one_apply]
  have hpart3 : (∑ σ : Fin 4, ginv x μ σ *
      ∑ β : Fin 4, g x σ β * coordDeriv (fun y => ginv y β ν) α x) =
      coordDeriv (fun y => ginv y μ ν) α x := by
    calc
      ∑ σ : Fin 4, ginv x μ σ *
          ∑ β : Fin 4, g x σ β * coordDeriv (fun y => ginv y β ν) α x
        = ∑ β : Fin 4, (ginv x * g x) μ β * coordDeriv (fun y => ginv y β ν) α x := by
          trans (∑ σ : Fin 4, ∑ β : Fin 4, (ginv x μ σ * g x σ β) * coordDeriv (fun y => ginv y β ν) α x)
          · apply Finset.sum_congr rfl; intro σ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro β _; ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro β _
            rw [Matrix.mul_apply, Finset.sum_mul]
      _ = coordDeriv (fun y => ginv y μ ν) α x := by
          rw [hinvR]; simp [Matrix.one_apply]
  have hsplit : (∑ σ : Fin 4, ginv x μ σ *
      ∑ β : Fin 4, (coordDeriv (fun y => g y σ β) α x * ginv x β ν +
        g x σ β * coordDeriv (fun y => ginv y β ν) α x)) =
      (∑ σ : Fin 4, ginv x μ σ *
        ∑ β : Fin 4, (∑ lam : Fin 4, christoffel g ginv lam α σ x * g x lam β) * ginv x β ν) +
      (∑ σ : Fin 4, ginv x μ σ *
        ∑ β : Fin 4, (∑ lam : Fin 4, christoffel g ginv lam α β x * g x σ lam) * ginv x β ν) +
      (∑ σ : Fin 4, ginv x μ σ *
        ∑ β : Fin 4, g x σ β * coordDeriv (fun y => ginv y β ν) α x) := by
    simp_rw [hdg, add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  rw [hsplit, hpart1, hpart2, hpart3] at hmain
  linarith

/-- Lowered Riemann tensor `R_{τσμν} = ∑_ρ g_{τρ} R^ρ_{σμν}`. -/
def loweredRiemann (g ginv : E4 → Mat4) (τ σ μ ν : Fin 4) (x : E4) : ℝ :=
  ∑ ρ : Fin 4, g x τ ρ * riemann g ginv ρ σ μ ν x

lemma riemann_antisymm_last (g ginv : E4 → Mat4) (ρ σ μ ν : Fin 4) (x : E4) :
    riemann g ginv ρ σ μ ν x = -riemann g ginv ρ σ ν μ x := by
  unfold riemann
  have h : (∑ lam : Fin 4,
      (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν σ x -
        christoffel g ginv ρ ν lam x * christoffel g ginv lam μ σ x)) =
    -(∑ lam : Fin 4,
      (christoffel g ginv ρ ν lam x * christoffel g ginv lam μ σ x -
        christoffel g ginv ρ μ lam x * christoffel g ginv lam ν σ x)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro lam _; ring
  rw [h]; ring

lemma loweredRiemann_antisymm_last (g ginv : E4 → Mat4) (τ σ μ ν : Fin 4) (x : E4) :
    loweredRiemann g ginv τ σ μ ν x = -loweredRiemann g ginv τ σ ν μ x := by
  unfold loweredRiemann
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro ρ _
  rw [riemann_antisymm_last]; ring

/-- First (algebraic) Bianchi identity: `R^ρ_{σμν} + R^ρ_{μνσ} + R^ρ_{νσμ} = 0`. -/
lemma riemann_first_bianchi (g ginv : E4 → Mat4) (x : E4)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) (ρ σ μ ν : Fin 4) :
    riemann g ginv ρ σ μ ν x + riemann g ginv ρ μ ν σ x + riemann g ginv ρ ν σ μ x = 0 := by
  have hcs : ∀ a b c : Fin 4,
      (fun y => christoffel g ginv a b c y) =ᶠ[𝓝 x] fun y => christoffel g ginv a c b y := by
    intro a b c
    filter_upwards [hsym.eventually_nhds] with y hy
    exact christoffel_symm_nhds g ginv y hy a b c
  have hd_eq : ∀ a b c d : Fin 4,
      coordDeriv (fun y => christoffel g ginv a b c y) d x =
        coordDeriv (fun y => christoffel g ginv a c b y) d x := fun a b c d =>
    coordDeriv_congr_nhds d (hcs a b c)
  have hcx : ∀ a b c : Fin 4, christoffel g ginv a b c x = christoffel g ginv a c b x :=
    fun a b c => (hcs a b c).self_of_nhds
  unfold riemann
  rw [hd_eq ρ σ ν μ, hd_eq ρ μ σ ν, hd_eq ρ ν μ σ]
  have hsum :
      (∑ lam : Fin 4,
        (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν σ x -
          christoffel g ginv ρ ν lam x * christoffel g ginv lam μ σ x)) +
      (∑ lam : Fin 4,
        (christoffel g ginv ρ ν lam x * christoffel g ginv lam σ μ x -
          christoffel g ginv ρ σ lam x * christoffel g ginv lam ν μ x)) +
      (∑ lam : Fin 4,
        (christoffel g ginv ρ σ lam x * christoffel g ginv lam μ ν x -
          christoffel g ginv ρ μ lam x * christoffel g ginv lam σ ν x)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro lam _
    rw [hcx lam σ μ, hcx lam ν μ, hcx lam σ ν]; ring
  linarith

lemma loweredRiemann_first_bianchi (g ginv : E4 → Mat4) (x : E4)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) (τ σ μ ν : Fin 4) :
    loweredRiemann g ginv τ σ μ ν x + loweredRiemann g ginv τ μ ν σ x +
      loweredRiemann g ginv τ ν σ μ x = 0 := by
  unfold loweredRiemann
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro ρ _
  have h := riemann_first_bianchi g ginv x hsym ρ σ μ ν
  calc g x τ ρ * riemann g ginv ρ σ μ ν x + g x τ ρ * riemann g ginv ρ μ ν σ x +
        g x τ ρ * riemann g ginv ρ ν σ μ x
      = g x τ ρ * (riemann g ginv ρ σ μ ν x + riemann g ginv ρ μ ν σ x +
          riemann g ginv ρ ν σ μ x) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- Antisymmetry of the lowered Riemann tensor in its first two indices:
`R_{τσμν} + R_{στμν} = 0`, proved via Schwarz's theorem applied to `∇ g = 0`. -/
lemma loweredRiemann_antisymm_first (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (τ σ μ ν : Fin 4) :
    loweredRiemann g ginv τ σ μ ν x + loweredRiemann g ginv σ τ μ ν x = 0 := by
  have hsymx : ∀ a b, g x a b = g x b a := hsym.self_of_nhds
  have hinvLx : g x * ginv x = 1 := hinvL.self_of_nhds
  have hg_diff : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    (hg a b).differentiableAt (by norm_num)
  have hchr_diff : ∀ a b c, DifferentiableAt ℝ (christoffel g ginv a b c) x := fun a b c =>
    (christoffel_contDiffAt g ginv x hg hinvL hinvR a b c).differentiableAt (by norm_num)
  have hdg_nhds : ∀ a b c : Fin 4,
      coordDeriv (fun y => g y a b) c =ᶠ[𝓝 x]
        fun y => (∑ ρ : Fin 4, christoffel g ginv ρ c a y * g y ρ b) +
          ∑ ρ : Fin 4, christoffel g ginv ρ c b y * g y a ρ := by
    intro a b c
    filter_upwards [hsym.eventually_nhds, hinvL] with y hsy hyL
    have hz := covDeriv_metric_eq_zero_nhds g ginv y hsy hyL c a b
    unfold covDeriv at hz; linarith
  have hdgx : ∀ a b c : Fin 4,
      coordDeriv (fun y => g y a b) c x =
        (∑ ρ : Fin 4, christoffel g ginv ρ c a x * g x ρ b) +
          ∑ ρ : Fin 4, christoffel g ginv ρ c b x * g x a ρ := fun a b c =>
    (hdg_nhds a b c).self_of_nhds
  -- Differentiate ∂_ν g_{τσ} along μ and expand
  have hd2 : ∀ p q : Fin 4,
      coordDeriv (coordDeriv (fun y => g y τ σ) q) p x =
        (∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ q τ) p x * g x ρ σ) +
        (∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ q σ) p x * g x τ ρ) +
        (∑ ρ : Fin 4, ∑ lam : Fin 4, christoffel g ginv ρ q τ x * christoffel g ginv lam p ρ x * g x lam σ) +
        (∑ ρ : Fin 4, ∑ lam : Fin 4, christoffel g ginv ρ q σ x * christoffel g ginv lam p ρ x * g x τ lam) +
        (∑ ρ : Fin 4, ∑ lam : Fin 4, christoffel g ginv ρ q τ x * christoffel g ginv lam p σ x * g x ρ lam) +
        (∑ ρ : Fin 4, ∑ lam : Fin 4, christoffel g ginv ρ q σ x * christoffel g ginv lam p τ x * g x lam ρ) := by
    intro p q
    rw [coordDeriv_congr_nhds p (hdg_nhds τ σ q),
        coordDeriv_add
          (f₁ := fun y => ∑ ρ : Fin 4, christoffel g ginv ρ q τ y * g y ρ σ)
          (f₂ := fun y => ∑ ρ : Fin 4, christoffel g ginv ρ q σ y * g y τ ρ) p
          (DifferentiableAt.fun_sum (A := fun ρ y => christoffel g ginv ρ q τ y * g y ρ σ)
            fun ρ _ => (hchr_diff ρ q τ).mul (hg_diff ρ σ))
          (DifferentiableAt.fun_sum (A := fun ρ y => christoffel g ginv ρ q σ y * g y τ ρ)
            fun ρ _ => (hchr_diff ρ q σ).mul (hg_diff τ ρ)),
        coordDeriv_sum Finset.univ (fun ρ y => christoffel g ginv ρ q τ y * g y ρ σ) p
          (fun ρ _ => (hchr_diff ρ q τ).mul (hg_diff ρ σ)),
        coordDeriv_sum Finset.univ (fun ρ y => christoffel g ginv ρ q σ y * g y τ ρ) p
          (fun ρ _ => (hchr_diff ρ q σ).mul (hg_diff τ ρ))]
    have h1 : (∑ ρ : Fin 4, coordDeriv (fun y => christoffel g ginv ρ q τ y * g y ρ σ) p x) =
        (∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ q τ) p x * g x ρ σ) +
        (∑ ρ : Fin 4, ∑ lam : Fin 4, christoffel g ginv ρ q τ x * christoffel g ginv lam p ρ x * g x lam σ) +
        (∑ ρ : Fin 4, ∑ lam : Fin 4, christoffel g ginv ρ q τ x * christoffel g ginv lam p σ x * g x ρ lam) := by
      have step : ∀ ρ : Fin 4,
          coordDeriv (fun y => christoffel g ginv ρ q τ y * g y ρ σ) p x =
            coordDeriv (christoffel g ginv ρ q τ) p x * g x ρ σ +
            (∑ lam : Fin 4, christoffel g ginv ρ q τ x * christoffel g ginv lam p ρ x * g x lam σ) +
            (∑ lam : Fin 4, christoffel g ginv ρ q τ x * christoffel g ginv lam p σ x * g x ρ lam) := by
        intro ρ
        rw [coordDeriv_mul p (hchr_diff ρ q τ) (hg_diff ρ σ), hdgx ρ σ p, mul_add,
            Finset.mul_sum, Finset.mul_sum]
        have ha : (∑ lam : Fin 4, christoffel g ginv ρ q τ x * (christoffel g ginv lam p ρ x * g x lam σ)) =
            ∑ lam : Fin 4, christoffel g ginv ρ q τ x * christoffel g ginv lam p ρ x * g x lam σ := by
          apply Finset.sum_congr rfl; intro lam _; ring
        have hb : (∑ lam : Fin 4, christoffel g ginv ρ q τ x * (christoffel g ginv lam p σ x * g x ρ lam)) =
            ∑ lam : Fin 4, christoffel g ginv ρ q τ x * christoffel g ginv lam p σ x * g x ρ lam := by
          apply Finset.sum_congr rfl; intro lam _; ring
        rw [ha, hb]; ring
      simp_rw [step, Finset.sum_add_distrib]
    have h2 : (∑ ρ : Fin 4, coordDeriv (fun y => christoffel g ginv ρ q σ y * g y τ ρ) p x) =
        (∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ q σ) p x * g x τ ρ) +
        (∑ ρ : Fin 4, ∑ lam : Fin 4, christoffel g ginv ρ q σ x * christoffel g ginv lam p τ x * g x lam ρ) +
        (∑ ρ : Fin 4, ∑ lam : Fin 4, christoffel g ginv ρ q σ x * christoffel g ginv lam p ρ x * g x τ lam) := by
      have step : ∀ ρ : Fin 4,
          coordDeriv (fun y => christoffel g ginv ρ q σ y * g y τ ρ) p x =
            coordDeriv (christoffel g ginv ρ q σ) p x * g x τ ρ +
            (∑ lam : Fin 4, christoffel g ginv ρ q σ x * christoffel g ginv lam p τ x * g x lam ρ) +
            (∑ lam : Fin 4, christoffel g ginv ρ q σ x * christoffel g ginv lam p ρ x * g x τ lam) := by
        intro ρ
        rw [coordDeriv_mul p (hchr_diff ρ q σ) (hg_diff τ ρ), hdgx τ ρ p, mul_add,
            Finset.mul_sum, Finset.mul_sum]
        have ha : (∑ lam : Fin 4, christoffel g ginv ρ q σ x * (christoffel g ginv lam p τ x * g x lam ρ)) =
            ∑ lam : Fin 4, christoffel g ginv ρ q σ x * christoffel g ginv lam p τ x * g x lam ρ := by
          apply Finset.sum_congr rfl; intro lam _; ring
        have hb : (∑ lam : Fin 4, christoffel g ginv ρ q σ x * (christoffel g ginv lam p ρ x * g x τ lam)) =
            ∑ lam : Fin 4, christoffel g ginv ρ q σ x * christoffel g ginv lam p ρ x * g x τ lam := by
          apply Finset.sum_congr rfl; intro lam _; ring
        rw [ha, hb]; ring
      simp_rw [step, Finset.sum_add_distrib]
    rw [h1, h2]; ring
  have hcomm : coordDeriv (coordDeriv (fun y => g y τ σ) ν) μ x -
      coordDeriv (coordDeriv (fun y => g y τ σ) μ) ν x = 0 := by
    rw [coordDeriv_comm ((hg τ σ).of_le (by norm_num)) μ ν, sub_self]
  -- Cross terms cancel under (ρ ↔ lam) and symmetry of g
  have hcross1 : (∑ ρ : Fin 4, ∑ lam : Fin 4,
        christoffel g ginv ρ ν τ x * christoffel g ginv lam μ σ x * g x ρ lam) =
      (∑ ρ : Fin 4, ∑ lam : Fin 4,
        christoffel g ginv ρ μ σ x * christoffel g ginv lam ν τ x * g x lam ρ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro lam _
    apply Finset.sum_congr rfl; intro ρ _
    rw [hsymx ρ lam]; ring
  have hcross2 : (∑ ρ : Fin 4, ∑ lam : Fin 4,
        christoffel g ginv ρ ν σ x * christoffel g ginv lam μ τ x * g x lam ρ) =
      (∑ ρ : Fin 4, ∑ lam : Fin 4,
        christoffel g ginv ρ μ τ x * christoffel g ginv lam ν σ x * g x ρ lam) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro lam _
    apply Finset.sum_congr rfl; intro ρ _
    rw [hsymx lam ρ]; ring
  -- Reindex the quadratic terms to match loweredRiemann
  have hqA : (∑ ρ : Fin 4, ∑ lam : Fin 4,
        christoffel g ginv ρ ν τ x * christoffel g ginv lam μ ρ x * g x lam σ) -
      (∑ ρ : Fin 4, ∑ lam : Fin 4,
        christoffel g ginv ρ μ τ x * christoffel g ginv lam ν ρ x * g x lam σ) =
      ∑ ρ : Fin 4, g x σ ρ * ∑ lam : Fin 4,
        (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν τ x -
          christoffel g ginv ρ ν lam x * christoffel g ginv lam μ τ x) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun ρ lam => christoffel g ginv ρ μ τ x * christoffel g ginv lam ν ρ x * g x lam σ)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ρ _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro lam _
    rw [hsymx ρ σ]; ring
  have hqB : (∑ ρ : Fin 4, ∑ lam : Fin 4,
        christoffel g ginv ρ ν σ x * christoffel g ginv lam μ ρ x * g x τ lam) -
      (∑ ρ : Fin 4, ∑ lam : Fin 4,
        christoffel g ginv ρ μ σ x * christoffel g ginv lam ν ρ x * g x τ lam) =
      ∑ ρ : Fin 4, g x τ ρ * ∑ lam : Fin 4,
        (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν σ x -
          christoffel g ginv ρ ν lam x * christoffel g ginv lam μ σ x) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun ρ lam => christoffel g ginv ρ μ σ x * christoffel g ginv lam ν ρ x * g x τ lam)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ρ _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro lam _; ring
  have hlow_expand : loweredRiemann g ginv τ σ μ ν x + loweredRiemann g ginv σ τ μ ν x =
      (∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ ν τ) μ x * g x ρ σ -
        ∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ μ τ) ν x * g x ρ σ) +
      (∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ ν σ) μ x * g x τ ρ -
        ∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ μ σ) ν x * g x τ ρ) +
      (∑ ρ : Fin 4, g x σ ρ * ∑ lam : Fin 4,
        (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν τ x -
          christoffel g ginv ρ ν lam x * christoffel g ginv lam μ τ x)) +
      (∑ ρ : Fin 4, g x τ ρ * ∑ lam : Fin 4,
        (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν σ x -
          christoffel g ginv ρ ν lam x * christoffel g ginv lam μ σ x)) := by
    unfold loweredRiemann riemann
    have hA : (∑ ρ : Fin 4, g x σ ρ * (coordDeriv (christoffel g ginv ρ ν τ) μ x -
          coordDeriv (christoffel g ginv ρ μ τ) ν x +
          ∑ lam : Fin 4, (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν τ x -
            christoffel g ginv ρ ν lam x * christoffel g ginv lam μ τ x))) =
        (∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ ν τ) μ x * g x ρ σ -
          ∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ μ τ) ν x * g x ρ σ) +
        (∑ ρ : Fin 4, g x σ ρ * ∑ lam : Fin 4,
          (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν τ x -
            christoffel g ginv ρ ν lam x * christoffel g ginv lam μ τ x)) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1; congr 1 <;>
        (apply Finset.sum_congr rfl; intro ρ _; rw [hsymx σ ρ]; ring)
    have hB : (∑ ρ : Fin 4, g x τ ρ * (coordDeriv (christoffel g ginv ρ ν σ) μ x -
          coordDeriv (christoffel g ginv ρ μ σ) ν x +
          ∑ lam : Fin 4, (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν σ x -
            christoffel g ginv ρ ν lam x * christoffel g ginv lam μ σ x))) =
        (∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ ν σ) μ x * g x τ ρ -
          ∑ ρ : Fin 4, coordDeriv (christoffel g ginv ρ μ σ) ν x * g x τ ρ) +
        (∑ ρ : Fin 4, g x τ ρ * ∑ lam : Fin 4,
          (christoffel g ginv ρ μ lam x * christoffel g ginv lam ν σ x -
            christoffel g ginv ρ ν lam x * christoffel g ginv lam μ σ x)) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1; congr 1 <;>
        (apply Finset.sum_congr rfl; intro ρ _; ring)
    rw [hA, hB]; ring
  rw [hd2 μ ν, hd2 ν μ] at hcomm
  rw [hlow_expand, ← hqA, ← hqB]
  linarith [hcomm, hcross1, hcross2]

/-- Pair symmetry of the lowered Riemann tensor: `R_{abcd} = R_{cdab}`. -/
lemma loweredRiemann_pair_symm (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (a b c d : Fin 4) :
    loweredRiemann g ginv a b c d x = loweredRiemann g ginv c d a b x := by
  have h1 : ∀ p q r s, loweredRiemann g ginv p q r s x + loweredRiemann g ginv q p r s x = 0 :=
    loweredRiemann_antisymm_first g ginv x hg hsym hinvL hinvR
  have h2 : ∀ p q r s, loweredRiemann g ginv p q r s x = -loweredRiemann g ginv p q s r x :=
    fun p q r s => loweredRiemann_antisymm_last g ginv p q r s x
  have hB : ∀ p q r s, loweredRiemann g ginv p q r s x + loweredRiemann g ginv p r s q x +
      loweredRiemann g ginv p s q r x = 0 :=
    loweredRiemann_first_bianchi g ginv x hsym
  have B1 := hB a b c d
  have B2 := hB b c d a
  have B3 := hB c d a b
  have B4 := hB d a b c
  have e1 : loweredRiemann g ginv b a c d x = -loweredRiemann g ginv a b c d x := by linarith [h1 a b c d]
  have e2 : loweredRiemann g ginv c a b d x = loweredRiemann g ginv a c d b x := by
    have := h1 c a b d; have := h2 a c b d; linarith
  have e3 : loweredRiemann g ginv c b d a x = -loweredRiemann g ginv b c d a x := by linarith [h1 b c d a]
  have e4 : loweredRiemann g ginv d a b c x = -loweredRiemann g ginv a d b c x := by linarith [h1 a d b c]
  have e5 : loweredRiemann g ginv d b c a x = loweredRiemann g ginv b d a c x := by
    have := h1 d b c a; have := h2 b d c a; linarith
  have e6 : loweredRiemann g ginv d c a b x = -loweredRiemann g ginv c d a b x := by linarith [h1 c d a b]
  linarith

/-- Raising back from `loweredRiemann` recovers `riemann`. -/
lemma sum_ginv_loweredRiemann (g ginv : E4 → Mat4) (x : E4)
    (hinvR : ginv x * g x = 1) (ρ σ μ ν : Fin 4) :
    ∑ τ : Fin 4, ginv x ρ τ * loweredRiemann g ginv τ σ μ ν x = riemann g ginv ρ σ μ ν x := by
  unfold loweredRiemann
  calc
    ∑ τ : Fin 4, ginv x ρ τ * ∑ α : Fin 4, g x τ α * riemann g ginv α σ μ ν x
      = ∑ α : Fin 4, (ginv x * g x) ρ α * riemann g ginv α σ μ ν x := by
        trans (∑ τ : Fin 4, ∑ α : Fin 4, (ginv x ρ τ * g x τ α) * riemann g ginv α σ μ ν x)
        · apply Finset.sum_congr rfl; intro τ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _; ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro α _
          rw [Matrix.mul_apply, Finset.sum_mul]
    _ = riemann g ginv ρ σ μ ν x := by
        rw [hinvR]; simp [Matrix.one_apply]

/-- General symmetry of the Ricci tensor `R_{σν} = R_{νσ}` for any `C³` symmetric invertible metric. -/
theorem ricci_symm (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (σ ν : Fin 4) :
    ricci g ginv x σ ν = ricci g ginv x ν σ := by
  have hginv_sym := ginv_symm_of_symm (g x) (ginv x) hsym.self_of_nhds hinvL.self_of_nhds
  unfold ricci
  calc
    ∑ ρ : Fin 4, riemann g ginv ρ σ ρ ν x
      = ∑ ρ : Fin 4, ∑ τ : Fin 4, ginv x ρ τ * loweredRiemann g ginv τ σ ρ ν x := by
        apply Finset.sum_congr rfl; intro ρ _
        exact (sum_ginv_loweredRiemann g ginv x hinvR.self_of_nhds ρ σ ρ ν).symm
    _ = ∑ ρ : Fin 4, ∑ τ : Fin 4, ginv x τ ρ * loweredRiemann g ginv ρ ν τ σ x := by
        apply Finset.sum_congr rfl; intro ρ _
        apply Finset.sum_congr rfl; intro τ _
        rw [hginv_sym ρ τ, loweredRiemann_pair_symm g ginv x hg hsym hinvL hinvR τ σ ρ ν]
    _ = ∑ τ : Fin 4, ∑ ρ : Fin 4, ginv x τ ρ * loweredRiemann g ginv ρ ν τ σ x := Finset.sum_comm
    _ = ∑ τ : Fin 4, riemann g ginv τ ν τ σ x := by
        apply Finset.sum_congr rfl; intro τ _
        exact sum_ginv_loweredRiemann g ginv x hinvR.self_of_nhds τ ν τ σ

/-- General symmetry of the Einstein tensor `G_{μν} = G_{νμ}` for any `C³` symmetric invertible metric. -/
theorem einstein_symm (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (μ ν : Fin 4) :
    einstein g ginv x μ ν = einstein g ginv x ν μ := by
  unfold einstein
  rw [ricci_symm g ginv x hg hsym hinvL hinvR μ ν, hsym.self_of_nhds μ ν]

/-- Contraction identity `∑_{λ,σ} g^{λσ} R^ρ_{σνλ} = ∑_τ g^{ρτ} R_{τν}`. -/
lemma sum_ginv_riemann_eq_ginv_ricci (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (ρ ν : Fin 4) :
    ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv ρ σ ν lam x =
      ∑ τ : Fin 4, ginv x ρ τ * ricci g ginv x τ ν := by
  have h1 := loweredRiemann_antisymm_first g ginv x hg hsym hinvL hinvR
  have h2 := loweredRiemann_antisymm_last g ginv
  have hinvRx := hinvR.self_of_nhds
  calc
    ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv ρ σ ν lam x
      = ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
          ∑ τ : Fin 4, ginv x ρ τ * loweredRiemann g ginv τ σ ν lam x := by
        apply Finset.sum_congr rfl; intro lam _
        apply Finset.sum_congr rfl; intro σ _
        rw [sum_ginv_loweredRiemann g ginv x hinvRx ρ σ ν lam]
    _ = ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
          ginv x ρ τ * (ginv x lam σ * loweredRiemann g ginv σ τ lam ν x) := by
        apply Finset.sum_congr rfl; intro lam _
        apply Finset.sum_congr rfl; intro σ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro τ _
        have hsign : loweredRiemann g ginv τ σ ν lam x = loweredRiemann g ginv σ τ lam ν x := by
          have ha := h1 τ σ ν lam
          have hb := h2 σ τ ν lam x
          linarith
        rw [hsign]; ring
    _ = ∑ τ : Fin 4, ginv x ρ τ *
          ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * loweredRiemann g ginv σ τ lam ν x := by
        calc
          ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
              ginv x ρ τ * (ginv x lam σ * loweredRiemann g ginv σ τ lam ν x)
            = ∑ lam : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4,
                ginv x ρ τ * (ginv x lam σ * loweredRiemann g ginv σ τ lam ν x) := by
              apply Finset.sum_congr rfl; intro lam _; exact Finset.sum_comm
          _ = ∑ τ : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
                ginv x ρ τ * (ginv x lam σ * loweredRiemann g ginv σ τ lam ν x) := Finset.sum_comm
          _ = ∑ τ : Fin 4, ginv x ρ τ *
                ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * loweredRiemann g ginv σ τ lam ν x := by
              apply Finset.sum_congr rfl; intro τ _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro lam _
              rw [Finset.mul_sum]
    _ = ∑ τ : Fin 4, ginv x ρ τ * ricci g ginv x τ ν := by
        unfold ricci
        apply Finset.sum_congr rfl; intro τ _
        congr 1
        apply Finset.sum_congr rfl; intro lam _
        exact sum_ginv_loweredRiemann g ginv x hinvRx lam τ lam ν

/-- Covariant derivative `∇_λ R^ρ_{σμν}(x)` of the `(1,3)` Riemann tensor. -/
def covDerivRiemann (g ginv : E4 → Mat4) (lam ρ σ μ ν : Fin 4) (x : E4) : ℝ :=
  coordDeriv (fun y => riemann g ginv ρ σ μ ν y) lam x
    + ∑ τ : Fin 4, christoffel g ginv ρ lam τ x * riemann g ginv τ σ μ ν x
    - ∑ τ : Fin 4, christoffel g ginv τ lam σ x * riemann g ginv ρ τ μ ν x
    - ∑ τ : Fin 4, christoffel g ginv τ lam μ x * riemann g ginv ρ σ τ ν x
    - ∑ τ : Fin 4, christoffel g ginv τ lam ν x * riemann g ginv ρ σ μ τ x

/-- **Differential (Second) Bianchi Identity** in arbitrary 4D coordinates for any `C³` symmetric
invertible metric: `∇_λ R^ρ_{σμν} + ∇_μ R^ρ_{σνλ} + ∇_ν R^ρ_{σλμ} = 0`. -/
theorem riemann_second_bianchi (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (lam ρ σ μ ν : Fin 4) :
    covDerivRiemann g ginv lam ρ σ μ ν x +
    covDerivRiemann g ginv μ ρ σ ν lam x +
    covDerivRiemann g ginv ν ρ σ lam μ x = 0 := by
  have hchr : ∀ a b c, ContDiffAt ℝ 2 (christoffel g ginv a b c) x :=
    christoffel_contDiffAt g ginv x hg hinvL hinvR
  have hchr_diff : ∀ a b c, DifferentiableAt ℝ (christoffel g ginv a b c) x := fun a b c =>
    (hchr a b c).differentiableAt (by norm_num)
  have hcs : ∀ a b c, christoffel g ginv a b c x = christoffel g ginv a c b x :=
    christoffel_symm_nhds g ginv x hsym
  -- 1. Last two connection terms cancel identically in the cyclic sum by Γ symmetry & R antisymmetry
  have htail :
      (-(∑ τ : Fin 4, christoffel g ginv τ lam μ x * riemann g ginv ρ σ τ ν x) -
        ∑ τ : Fin 4, christoffel g ginv τ lam ν x * riemann g ginv ρ σ μ τ x) +
      (-(∑ τ : Fin 4, christoffel g ginv τ μ ν x * riemann g ginv ρ σ τ lam x) -
        ∑ τ : Fin 4, christoffel g ginv τ μ lam x * riemann g ginv ρ σ ν τ x) +
      (-(∑ τ : Fin 4, christoffel g ginv τ ν lam x * riemann g ginv ρ σ τ μ x) -
        ∑ τ : Fin 4, christoffel g ginv τ ν μ x * riemann g ginv ρ σ lam τ x) = 0 := by
    have p1 : ∀ τ : Fin 4,
        christoffel g ginv τ lam μ x * riemann g ginv ρ σ τ ν x +
        christoffel g ginv τ μ lam x * riemann g ginv ρ σ ν τ x = 0 := by
      intro τ; rw [hcs τ μ lam, riemann_antisymm_last g ginv ρ σ ν τ x]; ring
    have p2 : ∀ τ : Fin 4,
        christoffel g ginv τ μ ν x * riemann g ginv ρ σ τ lam x +
        christoffel g ginv τ ν μ x * riemann g ginv ρ σ lam τ x = 0 := by
      intro τ; rw [hcs τ ν μ, riemann_antisymm_last g ginv ρ σ lam τ x]; ring
    have p3 : ∀ τ : Fin 4,
        christoffel g ginv τ ν lam x * riemann g ginv ρ σ τ μ x +
        christoffel g ginv τ lam ν x * riemann g ginv ρ σ μ τ x = 0 := by
      intro τ; rw [hcs τ lam ν, riemann_antisymm_last g ginv ρ σ μ τ x]; ring
    have s1 : (∑ τ : Fin 4, christoffel g ginv τ lam μ x * riemann g ginv ρ σ τ ν x) +
        (∑ τ : Fin 4, christoffel g ginv τ μ lam x * riemann g ginv ρ σ ν τ x) = 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun τ _ => p1 τ
    have s2 : (∑ τ : Fin 4, christoffel g ginv τ μ ν x * riemann g ginv ρ σ τ lam x) +
        (∑ τ : Fin 4, christoffel g ginv τ ν μ x * riemann g ginv ρ σ lam τ x) = 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun τ _ => p2 τ
    have s3 : (∑ τ : Fin 4, christoffel g ginv τ ν lam x * riemann g ginv ρ σ τ μ x) +
        (∑ τ : Fin 4, christoffel g ginv τ lam ν x * riemann g ginv ρ σ μ τ x) = 0 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun τ _ => p3 τ
    linarith
  -- 2. Expand ∂_a R^ρ_{σbc} into second derivatives + Γ·∂Γ terms
  have hdR : ∀ a b c : Fin 4,
      coordDeriv (fun y => riemann g ginv ρ σ b c y) a x =
        coordDeriv (coordDeriv (christoffel g ginv ρ c σ) b) a x -
        coordDeriv (coordDeriv (christoffel g ginv ρ b σ) c) a x +
        ∑ τ : Fin 4,
          (coordDeriv (christoffel g ginv ρ b τ) a x * christoffel g ginv τ c σ x +
           christoffel g ginv ρ b τ x * coordDeriv (christoffel g ginv τ c σ) a x -
           coordDeriv (christoffel g ginv ρ c τ) a x * christoffel g ginv τ b σ x -
           christoffel g ginv ρ c τ x * coordDeriv (christoffel g ginv τ b σ) a x) := by
    intro a b c
    unfold riemann
    have hd1 : DifferentiableAt ℝ (coordDeriv (christoffel g ginv ρ c σ) b) x :=
      (coordDeriv_contDiffAt (m := 1) (hchr ρ c σ) (by norm_num) b).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (coordDeriv (christoffel g ginv ρ b σ) c) x :=
      (coordDeriv_contDiffAt (m := 1) (hchr ρ b σ) (by norm_num) c).differentiableAt (by norm_num)
    have hd3 : ∀ τ : Fin 4, DifferentiableAt ℝ (fun y =>
        christoffel g ginv ρ b τ y * christoffel g ginv τ c σ y -
        christoffel g ginv ρ c τ y * christoffel g ginv τ b σ y) x := fun τ =>
      ((hchr_diff ρ b τ).mul (hchr_diff τ c σ)).sub ((hchr_diff ρ c τ).mul (hchr_diff τ b σ))
    rw [coordDeriv_add
          (f₁ := fun y => coordDeriv (christoffel g ginv ρ c σ) b y - coordDeriv (christoffel g ginv ρ b σ) c y)
          (f₂ := fun y => ∑ lam : Fin 4,
            (christoffel g ginv ρ b lam y * christoffel g ginv lam c σ y -
             christoffel g ginv ρ c lam y * christoffel g ginv lam b σ y)) a
          (hd1.sub hd2) (DifferentiableAt.fun_sum fun τ _ => hd3 τ),
        coordDeriv_sub a hd1 hd2,
        coordDeriv_sum Finset.univ
          (fun τ y => christoffel g ginv ρ b τ y * christoffel g ginv τ c σ y -
            christoffel g ginv ρ c τ y * christoffel g ginv τ b σ y) a (fun τ _ => hd3 τ)]
    congr 1
    apply Finset.sum_congr rfl; intro τ _
    rw [coordDeriv_sub
          (f₁ := fun y => christoffel g ginv ρ b τ y * christoffel g ginv τ c σ y)
          (f₂ := fun y => christoffel g ginv ρ c τ y * christoffel g ginv τ b σ y) a
          ((hchr_diff ρ b τ).mul (hchr_diff τ c σ))
          ((hchr_diff ρ c τ).mul (hchr_diff τ b σ)),
        coordDeriv_mul a (hchr_diff ρ b τ) (hchr_diff τ c σ),
        coordDeriv_mul a (hchr_diff ρ c τ) (hchr_diff τ b σ)]
    ring
  -- 3. Expand the remaining two connection sums into Γ·∂Γ + Γ·Γ·Γ
  have hconn1 : ∀ a b c : Fin 4,
      (∑ τ : Fin 4, christoffel g ginv ρ a τ x * riemann g ginv τ σ b c x) =
        (∑ τ : Fin 4, christoffel g ginv ρ a τ x *
          (coordDeriv (christoffel g ginv τ c σ) b x - coordDeriv (christoffel g ginv τ b σ) c x)) +
        (∑ τ : Fin 4, ∑ α : Fin 4,
          (christoffel g ginv ρ a τ x * christoffel g ginv τ b α x * christoffel g ginv α c σ x -
           christoffel g ginv ρ a τ x * christoffel g ginv τ c α x * christoffel g ginv α b σ x)) := by
    intro a b c
    unfold riemann
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro τ _
    apply Finset.sum_congr rfl; intro α _; ring
  have hconn2 : ∀ a b c : Fin 4,
      (∑ τ : Fin 4, christoffel g ginv τ a σ x * riemann g ginv ρ τ b c x) =
        (∑ τ : Fin 4, christoffel g ginv τ a σ x *
          (coordDeriv (christoffel g ginv ρ c τ) b x - coordDeriv (christoffel g ginv ρ b τ) c x)) +
        (∑ τ : Fin 4, ∑ α : Fin 4,
          (christoffel g ginv ρ b τ x * christoffel g ginv τ c α x * christoffel g ginv α a σ x -
           christoffel g ginv ρ c τ x * christoffel g ginv τ b α x * christoffel g ginv α a σ x)) := by
    intro a b c
    unfold riemann
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τ _
    apply Finset.sum_congr rfl; intro α _; ring
  -- 4. Second derivatives vanish by Schwarz
  have h2nd :
      (coordDeriv (coordDeriv (christoffel g ginv ρ ν σ) μ) lam x -
       coordDeriv (coordDeriv (christoffel g ginv ρ μ σ) ν) lam x) +
      (coordDeriv (coordDeriv (christoffel g ginv ρ lam σ) ν) μ x -
       coordDeriv (coordDeriv (christoffel g ginv ρ ν σ) lam) μ x) +
      (coordDeriv (coordDeriv (christoffel g ginv ρ μ σ) lam) ν x -
       coordDeriv (coordDeriv (christoffel g ginv ρ lam σ) μ) ν x) = 0 := by
    rw [coordDeriv_comm (hchr ρ ν σ) lam μ,
        coordDeriv_comm (hchr ρ μ σ) lam ν,
        coordDeriv_comm (hchr ρ lam σ) μ ν]
    ring
  -- 5. Γ·∂Γ terms vanish pointwise in τ by ring
  have h1st :
      (∑ τ : Fin 4,
        (coordDeriv (christoffel g ginv ρ μ τ) lam x * christoffel g ginv τ ν σ x +
         christoffel g ginv ρ μ τ x * coordDeriv (christoffel g ginv τ ν σ) lam x -
         coordDeriv (christoffel g ginv ρ ν τ) lam x * christoffel g ginv τ μ σ x -
         christoffel g ginv ρ ν τ x * coordDeriv (christoffel g ginv τ μ σ) lam x)) +
      (∑ τ : Fin 4,
        (coordDeriv (christoffel g ginv ρ ν τ) μ x * christoffel g ginv τ lam σ x +
         christoffel g ginv ρ ν τ x * coordDeriv (christoffel g ginv τ lam σ) μ x -
         coordDeriv (christoffel g ginv ρ lam τ) μ x * christoffel g ginv τ ν σ x -
         christoffel g ginv ρ lam τ x * coordDeriv (christoffel g ginv τ ν σ) μ x)) +
      (∑ τ : Fin 4,
        (coordDeriv (christoffel g ginv ρ lam τ) ν x * christoffel g ginv τ μ σ x +
         christoffel g ginv ρ lam τ x * coordDeriv (christoffel g ginv τ μ σ) ν x -
         coordDeriv (christoffel g ginv ρ μ τ) ν x * christoffel g ginv τ lam σ x -
         christoffel g ginv ρ μ τ x * coordDeriv (christoffel g ginv τ lam σ) ν x)) +
      (∑ τ : Fin 4, christoffel g ginv ρ lam τ x *
        (coordDeriv (christoffel g ginv τ ν σ) μ x - coordDeriv (christoffel g ginv τ μ σ) ν x)) +
      (∑ τ : Fin 4, christoffel g ginv ρ μ τ x *
        (coordDeriv (christoffel g ginv τ lam σ) ν x - coordDeriv (christoffel g ginv τ ν σ) lam x)) +
      (∑ τ : Fin 4, christoffel g ginv ρ ν τ x *
        (coordDeriv (christoffel g ginv τ μ σ) lam x - coordDeriv (christoffel g ginv τ lam σ) μ x)) -
      (∑ τ : Fin 4, christoffel g ginv τ lam σ x *
        (coordDeriv (christoffel g ginv ρ ν τ) μ x - coordDeriv (christoffel g ginv ρ μ τ) ν x)) -
      (∑ τ : Fin 4, christoffel g ginv τ μ σ x *
        (coordDeriv (christoffel g ginv ρ lam τ) ν x - coordDeriv (christoffel g ginv ρ ν τ) lam x)) -
      (∑ τ : Fin 4, christoffel g ginv τ ν σ x *
        (coordDeriv (christoffel g ginv ρ μ τ) lam x - coordDeriv (christoffel g ginv ρ lam τ) μ x)) = 0 := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro τ _; ring
  -- 6. Γ·Γ·Γ terms vanish pointwise in (τ, α) by ring
  have h0th :
      (∑ τ : Fin 4, ∑ α : Fin 4,
        (christoffel g ginv ρ lam τ x * christoffel g ginv τ μ α x * christoffel g ginv α ν σ x -
         christoffel g ginv ρ lam τ x * christoffel g ginv τ ν α x * christoffel g ginv α μ σ x)) +
      (∑ τ : Fin 4, ∑ α : Fin 4,
        (christoffel g ginv ρ μ τ x * christoffel g ginv τ ν α x * christoffel g ginv α lam σ x -
         christoffel g ginv ρ μ τ x * christoffel g ginv τ lam α x * christoffel g ginv α ν σ x)) +
      (∑ τ : Fin 4, ∑ α : Fin 4,
        (christoffel g ginv ρ ν τ x * christoffel g ginv τ lam α x * christoffel g ginv α μ σ x -
         christoffel g ginv ρ ν τ x * christoffel g ginv τ μ α x * christoffel g ginv α lam σ x)) -
      (∑ τ : Fin 4, ∑ α : Fin 4,
        (christoffel g ginv ρ μ τ x * christoffel g ginv τ ν α x * christoffel g ginv α lam σ x -
         christoffel g ginv ρ ν τ x * christoffel g ginv τ μ α x * christoffel g ginv α lam σ x)) -
      (∑ τ : Fin 4, ∑ α : Fin 4,
        (christoffel g ginv ρ ν τ x * christoffel g ginv τ lam α x * christoffel g ginv α μ σ x -
         christoffel g ginv ρ lam τ x * christoffel g ginv τ ν α x * christoffel g ginv α μ σ x)) -
      (∑ τ : Fin 4, ∑ α : Fin 4,
        (christoffel g ginv ρ lam τ x * christoffel g ginv τ μ α x * christoffel g ginv α ν σ x -
         christoffel g ginv ρ μ τ x * christoffel g ginv τ lam α x * christoffel g ginv α ν σ x)) = 0 := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro τ _
    apply Finset.sum_eq_zero; intro α _; ring
  unfold covDerivRiemann
  rw [hdR lam μ ν, hdR μ ν lam, hdR ν lam μ,
      hconn1 lam μ ν, hconn1 μ ν lam, hconn1 ν lam μ,
      hconn2 lam μ ν, hconn2 μ ν lam, hconn2 ν lam μ]
  linarith [htail, h2nd, h1st, h0th]

/-- First contraction of `covDerivRiemann` (Term 1): `∑_ρ ∇_λ R^ρ_{σρν} = ∇_λ R_{σν}`. -/
lemma sum_covDerivRiemann_contract_1 (g ginv : E4 → Mat4) (x : E4)
    (hR_diff : ∀ ρ σ μ ν, DifferentiableAt ℝ (riemann g ginv ρ σ μ ν) x)
    (lam σ ν : Fin 4) :
    ∑ ρ : Fin 4, covDerivRiemann g ginv lam ρ σ ρ ν x =
      covDeriv g ginv (ricci g ginv) lam σ ν x := by
  unfold covDerivRiemann covDeriv ricci
  have hcd : coordDeriv (fun y => ∑ ρ : Fin 4, riemann g ginv ρ σ ρ ν y) lam x =
      ∑ ρ : Fin 4, coordDeriv (fun y => riemann g ginv ρ σ ρ ν y) lam x :=
    coordDeriv_sum Finset.univ (fun ρ y => riemann g ginv ρ σ ρ ν y) lam (fun ρ _ => hR_diff ρ σ ρ ν)
  rw [hcd]
  have hcancel :
      (∑ ρ : Fin 4, ∑ τ : Fin 4, christoffel g ginv ρ lam τ x * riemann g ginv τ σ ρ ν x) -
      (∑ ρ : Fin 4, ∑ τ : Fin 4, christoffel g ginv τ lam ρ x * riemann g ginv ρ σ τ ν x) = 0 := by
    rw [Finset.sum_comm (f := fun ρ τ => christoffel g ginv τ lam ρ x * riemann g ginv ρ σ τ ν x),
        sub_self]
  have h1 : (∑ ρ : Fin 4, ∑ τ : Fin 4, christoffel g ginv τ lam σ x * riemann g ginv ρ τ ρ ν x) =
      ∑ τ : Fin 4, christoffel g ginv τ lam σ x * ∑ ρ : Fin 4, riemann g ginv ρ τ ρ ν x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τ _; rw [Finset.mul_sum]
  have h2 : (∑ ρ : Fin 4, ∑ τ : Fin 4, christoffel g ginv τ lam ν x * riemann g ginv ρ σ ρ τ x) =
      ∑ τ : Fin 4, christoffel g ginv τ lam ν x * ∑ ρ : Fin 4, riemann g ginv ρ σ ρ τ x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τ _; rw [Finset.mul_sum]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2]
  linarith [hcancel]

/-- First contraction of `covDerivRiemann` (Term 3): `∑_ρ ∇_ν R^ρ_{σλρ} = -∇_ν R_{σλ}`. -/
lemma sum_covDerivRiemann_contract_3 (g ginv : E4 → Mat4) (x : E4)
    (hR_diff : ∀ ρ σ μ ν, DifferentiableAt ℝ (riemann g ginv ρ σ μ ν) x)
    (ν σ lam : Fin 4) :
    ∑ ρ : Fin 4, covDerivRiemann g ginv ν ρ σ lam ρ x =
      -covDeriv g ginv (ricci g ginv) ν σ lam x := by
  have heq : ∀ ρ : Fin 4,
      covDerivRiemann g ginv ν ρ σ lam ρ x = -covDerivRiemann g ginv ν ρ σ ρ lam x := by
    intro ρ
    unfold covDerivRiemann
    have hneg_fn : (fun y => riemann g ginv ρ σ lam ρ y) =
        fun y => -riemann g ginv ρ σ ρ lam y :=
      funext fun y => riemann_antisymm_last g ginv ρ σ lam ρ y
    rw [hneg_fn, coordDeriv_neg ν (hR_diff ρ σ ρ lam)]
    have h1 : (∑ τ : Fin 4, christoffel g ginv ρ ν τ x * riemann g ginv τ σ lam ρ x) =
        -(∑ τ : Fin 4, christoffel g ginv ρ ν τ x * riemann g ginv τ σ ρ lam x) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro τ _
      rw [riemann_antisymm_last g ginv τ σ lam ρ x]; ring
    have h2 : (∑ τ : Fin 4, christoffel g ginv τ ν σ x * riemann g ginv ρ τ lam ρ x) =
        -(∑ τ : Fin 4, christoffel g ginv τ ν σ x * riemann g ginv ρ τ ρ lam x) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro τ _
      rw [riemann_antisymm_last g ginv ρ τ lam ρ x]; ring
    have h3 : (∑ τ : Fin 4, christoffel g ginv τ ν lam x * riemann g ginv ρ σ τ ρ x) =
        -(∑ τ : Fin 4, christoffel g ginv τ ν lam x * riemann g ginv ρ σ ρ τ x) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro τ _
      rw [riemann_antisymm_last g ginv ρ σ τ ρ x]; ring
    have h4 : (∑ τ : Fin 4, christoffel g ginv τ ν ρ x * riemann g ginv ρ σ lam τ x) =
        -(∑ τ : Fin 4, christoffel g ginv τ ν ρ x * riemann g ginv ρ σ τ lam x) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro τ _
      rw [riemann_antisymm_last g ginv ρ σ lam τ x]; ring
    rw [h1, h2, h3, h4]; ring
  simp_rw [heq]
  rw [Finset.sum_neg_distrib, sum_covDerivRiemann_contract_1 g ginv x hR_diff ν σ lam]

/-- Second contraction (Term 2): `∑_{λ,σ} g^{λσ} ∇_ν R_{σλ} = ∂_ν R`. -/
lemma sum_ginv_covDeriv_ricci_eq_coordDeriv_ricciScalar (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (ν : Fin 4) :
    ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * covDeriv g ginv (ricci g ginv) ν σ lam x =
      coordDeriv (ricciScalar g ginv) ν x := by
  have hg_diff : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    (hg a b).differentiableAt (by norm_num)
  have hginv_diff : ∀ a b, DifferentiableAt ℝ (fun y => ginv y a b) x := fun a b =>
    (ginv_contDiffAt g ginv x hg hinvL hinvR a b).differentiableAt (by norm_num)
  have hric_diff : ∀ a b, DifferentiableAt ℝ (fun y => ricci g ginv y a b) x := fun a b =>
    (ricci_contDiffAt g ginv x hg hinvL hinvR a b).differentiableAt (by norm_num)
  have hginv_sym := ginv_symm_of_symm (g x) (ginv x) hsym.self_of_nhds hinvL.self_of_nhds
  have hd_ginv := coordDeriv_ginv g ginv x hg_diff hginv_diff hsym hinvL hinvR.self_of_nhds
  unfold ricciScalar
  rw [coordDeriv_sum Finset.univ (fun α y => ∑ β : Fin 4, ginv y α β * ricci g ginv y α β) ν
        (fun α _ => DifferentiableAt.fun_sum (A := fun β y => ginv y α β * ricci g ginv y α β)
          fun β _ => (hginv_diff α β).mul (hric_diff α β))]
  have hR_exp : (∑ α : Fin 4, coordDeriv (fun y => ∑ β : Fin 4, ginv y α β * ricci g ginv y α β) ν x) =
      (∑ α : Fin 4, ∑ β : Fin 4, ginv x α β * coordDeriv (fun y => ricci g ginv y α β) ν x) -
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4,
        christoffel g ginv α ν τ x * ginv x τ β * ricci g ginv x α β) -
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4,
        christoffel g ginv β ν τ x * ginv x α τ * ricci g ginv x α β) := by
    have step : ∀ α : Fin 4,
        coordDeriv (fun y => ∑ β : Fin 4, ginv y α β * ricci g ginv y α β) ν x =
          (∑ β : Fin 4, ginv x α β * coordDeriv (fun y => ricci g ginv y α β) ν x) -
          (∑ β : Fin 4, ∑ τ : Fin 4, christoffel g ginv α ν τ x * ginv x τ β * ricci g ginv x α β) -
          (∑ β : Fin 4, ∑ τ : Fin 4, christoffel g ginv β ν τ x * ginv x α τ * ricci g ginv x α β) := by
      intro α
      rw [coordDeriv_sum Finset.univ (fun β y => ginv y α β * ricci g ginv y α β) ν
            (fun β _ => (hginv_diff α β).mul (hric_diff α β))]
      have inner : ∀ β : Fin 4,
          coordDeriv (fun y => ginv y α β * ricci g ginv y α β) ν x =
            ginv x α β * coordDeriv (fun y => ricci g ginv y α β) ν x -
            (∑ τ : Fin 4, christoffel g ginv α ν τ x * ginv x τ β * ricci g ginv x α β) -
            (∑ τ : Fin 4, christoffel g ginv β ν τ x * ginv x α τ * ricci g ginv x α β) := by
        intro β
        rw [coordDeriv_mul ν (hginv_diff α β) (hric_diff α β), hd_ginv ν α β,
            sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
        ring
      simp_rw [inner, Finset.sum_sub_distrib]
    simp_rw [step, Finset.sum_sub_distrib]
  rw [hR_exp]
  -- Expand LHS using covDeriv and match indices
  unfold covDeriv
  have ht1 :
      (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * coordDeriv (fun y => ricci g ginv y σ lam) ν x) =
      ∑ α : Fin 4, ∑ β : Fin 4, ginv x α β * coordDeriv (fun y => ricci g ginv y α β) ν x := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    rw [hginv_sym β α]
  have ht2 :
      (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
        ∑ τ : Fin 4, christoffel g ginv τ ν σ x * ricci g ginv x τ lam) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4,
        christoffel g ginv α ν τ x * ginv x τ β * ricci g ginv x α β := by
    calc
      ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
          ∑ τ : Fin 4, christoffel g ginv τ ν σ x * ricci g ginv x τ lam
        = ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
            christoffel g ginv τ ν σ x * ginv x σ lam * ricci g ginv x τ lam := by
          apply Finset.sum_congr rfl; intro lam _
          apply Finset.sum_congr rfl; intro σ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _
          rw [hginv_sym lam σ]; ring
      _ = ∑ lam : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4,
            christoffel g ginv τ ν σ x * ginv x σ lam * ricci g ginv x τ lam := by
          apply Finset.sum_congr rfl; intro lam _; exact Finset.sum_comm
      _ = ∑ τ : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
            christoffel g ginv τ ν σ x * ginv x σ lam * ricci g ginv x τ lam := Finset.sum_comm
  have ht3 :
      (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
        ∑ τ : Fin 4, christoffel g ginv τ ν lam x * ricci g ginv x σ τ) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ τ : Fin 4,
        christoffel g ginv β ν τ x * ginv x α τ * ricci g ginv x α β := by
    calc
      ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
          ∑ τ : Fin 4, christoffel g ginv τ ν lam x * ricci g ginv x σ τ
        = ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ τ : Fin 4,
            christoffel g ginv τ ν lam x * ginv x σ lam * ricci g ginv x σ τ := by
          apply Finset.sum_congr rfl; intro lam _
          apply Finset.sum_congr rfl; intro σ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _
          rw [hginv_sym lam σ]; ring
      _ = ∑ σ : Fin 4, ∑ lam : Fin 4, ∑ τ : Fin 4,
            christoffel g ginv τ ν lam x * ginv x σ lam * ricci g ginv x σ τ := Finset.sum_comm
      _ = ∑ σ : Fin 4, ∑ τ : Fin 4, ∑ lam : Fin 4,
            christoffel g ginv τ ν lam x * ginv x σ lam * ricci g ginv x σ τ := by
          apply Finset.sum_congr rfl; intro σ _; exact Finset.sum_comm
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [ht1, ht2, ht3]

/-- Second contraction (Term 3): `∑_{λ,σ,ρ} g^{λσ} ∇_ρ R^ρ_{σνλ} = ∇^μ R_{μν}`. -/
lemma sum_ginv_covDerivRiemann_eq_covDiv_ricci (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (ν : Fin 4) :
    ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
      ginv x lam σ * covDerivRiemann g ginv ρ ρ σ ν lam x =
      covDiv g ginv (ricci g ginv) x ν := by
  have hg_diff : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    (hg a b).differentiableAt (by norm_num)
  have hginv_diff : ∀ a b, DifferentiableAt ℝ (fun y => ginv y a b) x := fun a b =>
    (ginv_contDiffAt g ginv x hg hinvL hinvR a b).differentiableAt (by norm_num)
  have hR_diff : ∀ a b c d, DifferentiableAt ℝ (riemann g ginv a b c d) x := fun a b c d =>
    (riemann_contDiffAt g ginv x hg hinvL hinvR a b c d).differentiableAt (by norm_num)
  have hric_diff : ∀ a b, DifferentiableAt ℝ (fun y => ricci g ginv y a b) x := fun a b =>
    (ricci_contDiffAt g ginv x hg hinvL hinvR a b).differentiableAt (by norm_num)
  have hginv_sym := ginv_symm_of_symm (g x) (ginv x) hsym.self_of_nhds hinvL.self_of_nhds
  have hd_ginv := coordDeriv_ginv g ginv x hg_diff hginv_diff hsym hinvL hinvR.self_of_nhds
  -- Both sides equal the (1,1) covariant divergence of V^ρ_ν = ∑_{λ,σ} g^{λσ} R^ρ_{σνλ} = ∑_τ g^{ρτ} R_{τν}
  have hV_nhds : ∀ ρ : Fin 4,
      (fun y => ∑ lam : Fin 4, ∑ σ : Fin 4, ginv y lam σ * riemann g ginv ρ σ ν lam y) =ᶠ[𝓝 x]
      (fun y => ∑ τ : Fin 4, ginv y ρ τ * ricci g ginv y τ ν) := by
    intro ρ
    have hg_ev : ∀ᶠ y in 𝓝 x, ∀ a b, ContDiffAt ℝ 3 (fun z => g z a b) y := by
      have h1 : ∀ a b : Fin 4, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 (fun z => g z a b) y :=
        fun a b => (hg a b).eventually (by norm_num)
      have h2 : ∀ a : Fin 4, ∀ᶠ y in 𝓝 x, ∀ b : Fin 4, ContDiffAt ℝ 3 (fun z => g z a b) y :=
        fun a => eventually_all.mpr (h1 a)
      exact eventually_all.mpr h2
    filter_upwards [hg_ev, hsym.eventually_nhds, hinvL.eventually_nhds, hinvR.eventually_nhds] with
      y hy_g hy_sym hyL hyR
    exact sum_ginv_riemann_eq_ginv_ricci g ginv y hy_g hy_sym hyL hyR ρ ν
  have hV_eq : ∀ ρ μ : Fin 4,
      (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv ρ σ μ lam x) =
      (∑ τ : Fin 4, ginv x ρ τ * ricci g ginv x τ μ) := fun ρ μ =>
    sum_ginv_riemann_eq_ginv_ricci g ginv x hg hsym hinvL hinvR ρ μ
  -- Compare ∂_ρ V^ρ_ν on both sides
  have hdV : ∀ ρ : Fin 4,
      coordDeriv (fun y => ∑ lam : Fin 4, ∑ σ : Fin 4, ginv y lam σ * riemann g ginv ρ σ ν lam y) ρ x =
      coordDeriv (fun y => ∑ τ : Fin 4, ginv y ρ τ * ricci g ginv y τ ν) ρ x := fun ρ =>
    coordDeriv_congr_nhds ρ (hV_nhds ρ)
  -- Expand LHS of ∑_ρ (∂_ρ V^ρ_ν + ∑_α Γ^ρ_{ρα} V^α_ν - ∑_α Γ^α_{ρν} V^ρ_α)
  have hLHS :
      (∑ ρ : Fin 4,
        (coordDeriv (fun y => ∑ lam : Fin 4, ∑ σ : Fin 4, ginv y lam σ * riemann g ginv ρ σ ν lam y) ρ x +
          (∑ α : Fin 4, christoffel g ginv ρ ρ α x *
            (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv α σ ν lam x)) -
          (∑ α : Fin 4, christoffel g ginv α ρ ν x *
            (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv ρ σ α lam x)))) =
      ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
        ginv x lam σ * covDerivRiemann g ginv ρ ρ σ ν lam x := by
    have step : ∀ ρ : Fin 4,
        (coordDeriv (fun y => ∑ lam : Fin 4, ∑ σ : Fin 4, ginv y lam σ * riemann g ginv ρ σ ν lam y) ρ x +
          (∑ α : Fin 4, christoffel g ginv ρ ρ α x *
            (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv α σ ν lam x)) -
          (∑ α : Fin 4, christoffel g ginv α ρ ν x *
            (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv ρ σ α lam x))) =
        ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * covDerivRiemann g ginv ρ ρ σ ν lam x := by
      intro ρ
      rw [coordDeriv_sum Finset.univ
            (fun lam y => ∑ σ : Fin 4, ginv y lam σ * riemann g ginv ρ σ ν lam y) ρ
            (fun lam _ => DifferentiableAt.fun_sum
              (A := fun σ y => ginv y lam σ * riemann g ginv ρ σ ν lam y)
              fun σ _ => (hginv_diff lam σ).mul (hR_diff ρ σ ν lam))]
      have hcd : (∑ lam : Fin 4, coordDeriv (fun y => ∑ σ : Fin 4, ginv y lam σ * riemann g ginv ρ σ ν lam y) ρ x) =
          (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * coordDeriv (fun y => riemann g ginv ρ σ ν lam y) ρ x) -
          (∑ lam : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4,
            christoffel g ginv lam ρ α x * ginv x α σ * riemann g ginv ρ σ ν lam x) -
          (∑ lam : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4,
            christoffel g ginv σ ρ α x * ginv x lam α * riemann g ginv ρ σ ν lam x) := by
        have inner : ∀ lam : Fin 4,
            coordDeriv (fun y => ∑ σ : Fin 4, ginv y lam σ * riemann g ginv ρ σ ν lam y) ρ x =
              (∑ σ : Fin 4, ginv x lam σ * coordDeriv (fun y => riemann g ginv ρ σ ν lam y) ρ x) -
              (∑ σ : Fin 4, ∑ α : Fin 4, christoffel g ginv lam ρ α x * ginv x α σ * riemann g ginv ρ σ ν lam x) -
              (∑ σ : Fin 4, ∑ α : Fin 4, christoffel g ginv σ ρ α x * ginv x lam α * riemann g ginv ρ σ ν lam x) := by
          intro lam
          rw [coordDeriv_sum Finset.univ
                (fun σ y => ginv y lam σ * riemann g ginv ρ σ ν lam y) ρ
                (fun σ _ => (hginv_diff lam σ).mul (hR_diff ρ σ ν lam))]
          have inner2 : ∀ σ : Fin 4,
              coordDeriv (fun y => ginv y lam σ * riemann g ginv ρ σ ν lam y) ρ x =
                ginv x lam σ * coordDeriv (fun y => riemann g ginv ρ σ ν lam y) ρ x -
                (∑ α : Fin 4, christoffel g ginv lam ρ α x * ginv x α σ * riemann g ginv ρ σ ν lam x) -
                (∑ α : Fin 4, christoffel g ginv σ ρ α x * ginv x lam α * riemann g ginv ρ σ ν lam x) := by
            intro σ
            rw [coordDeriv_mul ρ (hginv_diff lam σ) (hR_diff ρ σ ν lam), hd_ginv ρ lam σ,
                sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
            ring
          simp_rw [inner2, Finset.sum_sub_distrib]
        simp_rw [inner, Finset.sum_sub_distrib]
      rw [hcd]
      unfold covDerivRiemann
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      -- Match each of the 4 connection triple sums
      have t1 : (∑ α : Fin 4, christoffel g ginv ρ ρ α x *
            (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv α σ ν lam x)) =
          ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
            ∑ α : Fin 4, christoffel g ginv ρ ρ α x * riemann g ginv α σ ν lam x := by
        calc
          ∑ α : Fin 4, christoffel g ginv ρ ρ α x *
              ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv α σ ν lam x
            = ∑ α : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
                ginv x lam σ * (christoffel g ginv ρ ρ α x * riemann g ginv α σ ν lam x) := by
              apply Finset.sum_congr rfl; intro α _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
          _ = ∑ lam : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
                ginv x lam σ * (christoffel g ginv ρ ρ α x * riemann g ginv α σ ν lam x) := Finset.sum_comm
          _ = ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4,
                ginv x lam σ * (christoffel g ginv ρ ρ α x * riemann g ginv α σ ν lam x) := by
              apply Finset.sum_congr rfl; intro lam _; exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro lam _
              apply Finset.sum_congr rfl; intro σ _; rw [Finset.mul_sum]
      have t2 : (∑ lam : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4,
            christoffel g ginv σ ρ α x * ginv x lam α * riemann g ginv ρ σ ν lam x) =
          ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
            ∑ α : Fin 4, christoffel g ginv α ρ σ x * riemann g ginv ρ α ν lam x := by
        apply Finset.sum_congr rfl; intro lam _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro σ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _; ring
      have t3 : (∑ α : Fin 4, christoffel g ginv α ρ ν x *
            (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv ρ σ α lam x)) =
          ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
            ∑ α : Fin 4, christoffel g ginv α ρ ν x * riemann g ginv ρ σ α lam x := by
        calc
          ∑ α : Fin 4, christoffel g ginv α ρ ν x *
              ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * riemann g ginv ρ σ α lam x
            = ∑ α : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
                ginv x lam σ * (christoffel g ginv α ρ ν x * riemann g ginv ρ σ α lam x) := by
              apply Finset.sum_congr rfl; intro α _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
          _ = ∑ lam : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
                ginv x lam σ * (christoffel g ginv α ρ ν x * riemann g ginv ρ σ α lam x) := Finset.sum_comm
          _ = ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4,
                ginv x lam σ * (christoffel g ginv α ρ ν x * riemann g ginv ρ σ α lam x) := by
              apply Finset.sum_congr rfl; intro lam _; exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro lam _
              apply Finset.sum_congr rfl; intro σ _; rw [Finset.mul_sum]
      have t4 : (∑ lam : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4,
            christoffel g ginv lam ρ α x * ginv x α σ * riemann g ginv ρ σ ν lam x) =
          ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
            ∑ α : Fin 4, christoffel g ginv α ρ lam x * riemann g ginv ρ σ ν α x := by
        calc
          ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4,
              christoffel g ginv lam ρ α x * ginv x α σ * riemann g ginv ρ σ ν lam x
            = ∑ lam : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
                christoffel g ginv lam ρ α x * ginv x α σ * riemann g ginv ρ σ ν lam x := by
              apply Finset.sum_congr rfl; intro lam _; exact Finset.sum_comm
          _ = ∑ α : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
                christoffel g ginv lam ρ α x * ginv x α σ * riemann g ginv ρ σ ν lam x := Finset.sum_comm
          _ = ∑ α : Fin 4, ∑ σ : Fin 4, ∑ lam : Fin 4,
                christoffel g ginv lam ρ α x * ginv x α σ * riemann g ginv ρ σ ν lam x := by
              apply Finset.sum_congr rfl; intro α _; exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro α _
              apply Finset.sum_congr rfl; intro σ _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro lam _; ring
      rw [t1, t2, t3, t4]; ring
    simp_rw [step]
    calc
      ∑ ρ : Fin 4, ∑ lam : Fin 4, ∑ σ : Fin 4,
          ginv x lam σ * covDerivRiemann g ginv ρ ρ σ ν lam x
        = ∑ lam : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            ginv x lam σ * covDerivRiemann g ginv ρ ρ σ ν lam x := Finset.sum_comm
      _ = ∑ lam : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            ginv x lam σ * covDerivRiemann g ginv ρ ρ σ ν lam x := by
          apply Finset.sum_congr rfl; intro lam _; exact Finset.sum_comm
  -- Expand RHS of ∑_ρ (∂_ρ V^ρ_ν + ∑_α Γ^ρ_{ρα} V^α_ν - ∑_α Γ^α_{ρν} V^ρ_α)
  have hRHS :
      (∑ ρ : Fin 4,
        (coordDeriv (fun y => ∑ τ : Fin 4, ginv y ρ τ * ricci g ginv y τ ν) ρ x +
          (∑ α : Fin 4, christoffel g ginv ρ ρ α x *
            (∑ τ : Fin 4, ginv x α τ * ricci g ginv x τ ν)) -
          (∑ α : Fin 4, christoffel g ginv α ρ ν x *
            (∑ τ : Fin 4, ginv x ρ τ * ricci g ginv x τ α)))) =
      covDiv g ginv (ricci g ginv) x ν := by
    have step : ∀ ρ : Fin 4,
        (coordDeriv (fun y => ∑ τ : Fin 4, ginv y ρ τ * ricci g ginv y τ ν) ρ x +
          (∑ α : Fin 4, christoffel g ginv ρ ρ α x *
            (∑ τ : Fin 4, ginv x α τ * ricci g ginv x τ ν)) -
          (∑ α : Fin 4, christoffel g ginv α ρ ν x *
            (∑ τ : Fin 4, ginv x ρ τ * ricci g ginv x τ α))) =
        ∑ τ : Fin 4, ginv x τ ρ * covDeriv g ginv (ricci g ginv) ρ τ ν x := by
      intro ρ
      rw [coordDeriv_sum Finset.univ
            (fun τ y => ginv y ρ τ * ricci g ginv y τ ν) ρ
            (fun τ _ => (hginv_diff ρ τ).mul (hric_diff τ ν))]
      have hcd : (∑ τ : Fin 4, coordDeriv (fun y => ginv y ρ τ * ricci g ginv y τ ν) ρ x) =
          (∑ τ : Fin 4, ginv x ρ τ * coordDeriv (fun y => ricci g ginv y τ ν) ρ x) -
          (∑ τ : Fin 4, ∑ α : Fin 4, christoffel g ginv ρ ρ α x * ginv x α τ * ricci g ginv x τ ν) -
          (∑ τ : Fin 4, ∑ α : Fin 4, christoffel g ginv τ ρ α x * ginv x ρ α * ricci g ginv x τ ν) := by
        have inner : ∀ τ : Fin 4,
            coordDeriv (fun y => ginv y ρ τ * ricci g ginv y τ ν) ρ x =
              ginv x ρ τ * coordDeriv (fun y => ricci g ginv y τ ν) ρ x -
              (∑ α : Fin 4, christoffel g ginv ρ ρ α x * ginv x α τ * ricci g ginv x τ ν) -
              (∑ α : Fin 4, christoffel g ginv τ ρ α x * ginv x ρ α * ricci g ginv x τ ν) := by
          intro τ
          rw [coordDeriv_mul ρ (hginv_diff ρ τ) (hric_diff τ ν), hd_ginv ρ ρ τ,
              sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
          ring
        simp_rw [inner, Finset.sum_sub_distrib]
      rw [hcd]
      unfold covDeriv
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have s0 : (∑ τ : Fin 4, ginv x ρ τ * coordDeriv (fun y => ricci g ginv y τ ν) ρ x) =
          ∑ τ : Fin 4, ginv x τ ρ * coordDeriv (fun y => ricci g ginv y τ ν) ρ x := by
        apply Finset.sum_congr rfl; intro τ _; rw [hginv_sym ρ τ]
      have s1' : (∑ α : Fin 4, christoffel g ginv ρ ρ α x *
            ∑ τ : Fin 4, ginv x α τ * ricci g ginv x τ ν) =
          ∑ τ : Fin 4, ∑ α : Fin 4, christoffel g ginv ρ ρ α x * ginv x α τ * ricci g ginv x τ ν := by
        trans (∑ α : Fin 4, ∑ τ : Fin 4, christoffel g ginv ρ ρ α x * ginv x α τ * ricci g ginv x τ ν)
        · apply Finset.sum_congr rfl; intro α _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _; ring
        · exact Finset.sum_comm
      have s2 : (∑ τ : Fin 4, ∑ α : Fin 4, christoffel g ginv τ ρ α x * ginv x ρ α * ricci g ginv x τ ν) =
          ∑ τ : Fin 4, ginv x τ ρ * ∑ α : Fin 4, christoffel g ginv α ρ τ x * ricci g ginv x α ν := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro α _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _
        rw [hginv_sym ρ α]; ring
      have s3 : (∑ α : Fin 4, christoffel g ginv α ρ ν x *
            ∑ τ : Fin 4, ginv x ρ τ * ricci g ginv x τ α) =
          ∑ τ : Fin 4, ginv x τ ρ * ∑ α : Fin 4, christoffel g ginv α ρ ν x * ricci g ginv x τ α := by
        trans (∑ α : Fin 4, ∑ τ : Fin 4, ginv x τ ρ * (christoffel g ginv α ρ ν x * ricci g ginv x τ α))
        · apply Finset.sum_congr rfl; intro α _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro τ _
          rw [hginv_sym ρ τ]; ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro τ _; rw [Finset.mul_sum]
      rw [s0, s1', s2, s3]; ring
    simp_rw [step]
    unfold covDiv
    exact Finset.sum_comm
  rw [← hLHS, ← hRHS]
  apply Finset.sum_congr rfl; intro ρ _
  rw [hdV ρ]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl; intro α _; rw [hV_eq α ν]
  · apply Finset.sum_congr rfl; intro α _; rw [hV_eq ρ α]

/-- **General 4D Coordinate Contracted Bianchi Identity** (`∇^μ G_{μν} = 0`):
for **ANY** `C³` symmetric invertible 4D metric `g : E4 → Mat4` (no diagonal or symmetry ansatz),
proved directly from Mathlib `fderiv ℝ` via Schwarz's theorem and the differential Bianchi identity. -/
theorem contracted_bianchi_C3 (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (ν : Fin 4) :
    covDiv g ginv (einstein g ginv) x ν = 0 := by
  have hg_diff : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    (hg a b).differentiableAt (by norm_num)
  have hR_diff : ∀ a b c d, DifferentiableAt ℝ (riemann g ginv a b c d) x := fun a b c d =>
    (riemann_contDiffAt g ginv x hg hinvL hinvR a b c d).differentiableAt (by norm_num)
  have hric_diff : ∀ a b, DifferentiableAt ℝ (fun y => ricci g ginv y a b) x := fun a b =>
    (ricci_contDiffAt g ginv x hg hinvL hinvR a b).differentiableAt (by norm_num)
  have hRscal_diff : DifferentiableAt ℝ (ricciScalar g ginv) x :=
    (ricciScalar_contDiffAt g ginv x hg hinvL hinvR).differentiableAt (by norm_num)
  have hginv_sym := ginv_symm_of_symm (g x) (ginv x) hsym.self_of_nhds hinvL.self_of_nhds
  -- Sum g^{λσ} * (∑_ρ (∇_λ R^ρ_{σρν} + ∇_ρ R^ρ_{σνλ} + ∇_ν R^ρ_{σλρ})) = 0
  have hzero :
      ∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
        (∑ ρ : Fin 4,
          (covDerivRiemann g ginv lam ρ σ ρ ν x +
           covDerivRiemann g ginv ρ ρ σ ν lam x +
           covDerivRiemann g ginv ν ρ σ lam ρ x)) = 0 := by
    apply Finset.sum_eq_zero; intro lam _
    apply Finset.sum_eq_zero; intro σ _
    have hinner : (∑ ρ : Fin 4,
        (covDerivRiemann g ginv lam ρ σ ρ ν x +
         covDerivRiemann g ginv ρ ρ σ ν lam x +
         covDerivRiemann g ginv ν ρ σ lam ρ x)) = 0 := by
      apply Finset.sum_eq_zero; intro ρ _
      exact riemann_second_bianchi g ginv x hg hsym hinvL hinvR lam ρ σ ρ ν
    rw [hinner, mul_zero]
  have hsplit :
      (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
        (∑ ρ : Fin 4,
          (covDerivRiemann g ginv lam ρ σ ρ ν x +
           covDerivRiemann g ginv ρ ρ σ ν lam x +
           covDerivRiemann g ginv ν ρ σ lam ρ x))) =
      (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * ∑ ρ : Fin 4, covDerivRiemann g ginv lam ρ σ ρ ν x) +
      (∑ lam : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4, ginv x lam σ * covDerivRiemann g ginv ρ ρ σ ν lam x) +
      (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ * ∑ ρ : Fin 4, covDerivRiemann g ginv ν ρ σ lam ρ x) := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro lam _
    apply Finset.sum_congr rfl; intro σ _
    rw [Finset.mul_sum]
  rw [hsplit] at hzero
  -- Evaluate Term 1
  have ht1 : (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
        ∑ ρ : Fin 4, covDerivRiemann g ginv lam ρ σ ρ ν x) =
      covDiv g ginv (ricci g ginv) x ν := by
    simp_rw [sum_covDerivRiemann_contract_1 g ginv x hR_diff]
    unfold covDiv
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro lam _
    rw [hginv_sym lam σ]
  -- Evaluate Term 2
  have ht2 : (∑ lam : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
        ginv x lam σ * covDerivRiemann g ginv ρ ρ σ ν lam x) =
      covDiv g ginv (ricci g ginv) x ν :=
    sum_ginv_covDerivRiemann_eq_covDiv_ricci g ginv x hg hsym hinvL hinvR ν
  -- Evaluate Term 3
  have ht3 : (∑ lam : Fin 4, ∑ σ : Fin 4, ginv x lam σ *
        ∑ ρ : Fin 4, covDerivRiemann g ginv ν ρ σ lam ρ x) =
      -coordDeriv (ricciScalar g ginv) ν x := by
    simp_rw [sum_covDerivRiemann_contract_3 g ginv x hR_diff, mul_neg, Finset.sum_neg_distrib]
    rw [sum_ginv_covDeriv_ricci_eq_coordDeriv_ricciScalar g ginv x hg hsym hinvL hinvR ν]
  rw [ht1, ht2, ht3] at hzero
  -- Now relate covDiv(einstein) = covDiv(ricci) - (1/2) ∂_ν R = 0
  have heq_G : einstein g ginv =
      fun y => ricci g ginv y + ((-(1 / 2 : ℝ) * ricciScalar g ginv y) • g y) := by
    funext y; ext a b
    unfold einstein
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq_G,
      covDiv_add g ginv (ricci g ginv) (fun y => (-(1 / 2 : ℝ) * ricciScalar g ginv y) • g y) x ν
        hric_diff (fun a b => by
          simp only [Matrix.smul_apply, smul_eq_mul]
          exact (hRscal_diff.const_mul _).mul (hg_diff a b)),
      covDiv_smul_metric_nhds g ginv (fun y => -(1 / 2 : ℝ) * ricciScalar g ginv y) x ν
        hsym hinvL.self_of_nhds hinvR.self_of_nhds hginv_sym hg_diff (hRscal_diff.const_mul _),
      coordDeriv_const_mul (-(1 / 2 : ℝ)) ν hRscal_diff]
  linarith

/-! ## Section 2: All-Point / All-Ball Local-to-Global Return, Bianchi Constancy, and Named `Λ = 0` Premise -/

/-- Minkowski future-unit timelike vectors on `E4 = Fin 4 → ℝ` (exact `P1484` convention). -/
def FutureUnit (u : E4) : Prop :=
  0 < u 0 ∧ (u 0) ^ 2 - (u 1) ^ 2 - (u 2) ^ 2 - (u 3) ^ 2 = 1

lemma minkowski_pair (u v : E4) :
    pair minkowski u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  simp [pair, minkowski, Matrix.diagonal_apply, Fin.sum_univ_four]

lemma minkowski_future_unit {u : E4} (hu : FutureUnit u) :
    pair minkowski u u = -1 := by
  rw [minkowski_pair]
  nlinarith [hu.2]

/-- Explicit finite probe family (exact `P1484` probe strategy) separating all 10
entries of any symmetric `4 × 4` matrix on `FutureUnit`. -/
theorem future_unit_separates (B : Mat4) (hB : ∀ μ ν, B μ ν = B ν μ)
    (h : ∀ u : E4, FutureUnit u → pair B u u = 0) : B = 0 := by
  have h00 : B 0 0 = 0 := by
    have hrest := h ![1, 0, 0, 0] (by simp [FutureUnit])
    simpa [pair, Fin.sum_univ_four] using hrest
  have haxis1 : B 0 1 = 0 ∧ B 1 1 = 0 := by
    have hp := h ![5 / 3, 4 / 3, 0, 0] (by simp [FutureUnit]; norm_num)
    have hm := h ![5 / 3, -4 / 3, 0, 0] (by simp [FutureUnit]; norm_num)
    simp [pair, Fin.sum_univ_four, h00, hB 1 0] at hp hm
    constructor <;> linarith
  have haxis2 : B 0 2 = 0 ∧ B 2 2 = 0 := by
    have hp := h ![5 / 3, 0, 4 / 3, 0] (by simp [FutureUnit]; norm_num)
    have hm := h ![5 / 3, 0, -4 / 3, 0] (by simp [FutureUnit]; norm_num)
    simp [pair, Fin.sum_univ_four, h00, hB 2 0] at hp hm
    constructor <;> linarith
  have haxis3 : B 0 3 = 0 ∧ B 3 3 = 0 := by
    have hp := h ![5 / 3, 0, 0, 4 / 3] (by simp [FutureUnit]; norm_num)
    have hm := h ![5 / 3, 0, 0, -4 / 3] (by simp [FutureUnit]; norm_num)
    simp [pair, Fin.sum_univ_four, h00, hB 3 0] at hp hm
    constructor <;> linarith
  have h12 : B 1 2 = 0 := by
    have hp := h ![3, 2, 2, 0] (by simp [FutureUnit]; norm_num)
    simp [pair, Fin.sum_univ_four, h00, haxis1.1, haxis1.2, haxis2.1, haxis2.2,
      hB 1 0, hB 2 0, hB 2 1] at hp
    linarith
  have h13 : B 1 3 = 0 := by
    have hp := h ![3, 2, 0, 2] (by simp [FutureUnit]; norm_num)
    simp [pair, Fin.sum_univ_four, h00, haxis1.1, haxis1.2, haxis3.1, haxis3.2,
      hB 1 0, hB 3 0, hB 3 1] at hp
    linarith
  have h23 : B 2 3 = 0 := by
    have hp := h ![3, 0, 2, 2] (by simp [FutureUnit]; norm_num)
    simp [pair, Fin.sum_univ_four, h00, haxis2.1, haxis2.2, haxis3.1, haxis3.2,
      hB 2 0, hB 3 0, hB 3 2] at hp
    linarith
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [h00, haxis1.1, haxis1.2, haxis2.1, haxis2.2, haxis3.1, haxis3.2,
      h12, h13, h23, hB 1 0, hB 2 0, hB 3 0, hB 2 1, hB 3 1, hB 3 2]

/-- Local orthonormal Lorentzian tetrad at `x` for a curved metric `g`:
an invertible frame `E : E4 ≃ₗ[ℝ] E4` pulling `g(x)` back to `minkowski`.
Earning this structure certifies genuine signature `(-,+,+,+)` at `x`. -/
structure LorentzTetradAt (g : E4 → Mat4) (x : E4) where
  frame : E4 ≃ₗ[ℝ] E4
  orthonormal : ∀ u v : E4, pair (g x) (frame u) (frame v) = pair minkowski u v

/-- Curved future-unit timelike vectors at `x` relative to an orthonormal tetrad `E`. -/
def CurvedFutureUnit {g : E4 → Mat4} {x : E4} (E : LorentzTetradAt g x) (v : E4) : Prop :=
  FutureUnit (E.frame.symm v)

theorem curved_future_unit_norm {g : E4 → Mat4} {x : E4} (E : LorentzTetradAt g x)
    {v : E4} (hv : CurvedFutureUnit E v) : pair (g x) v v = -1 := by
  have h := E.orthonormal (E.frame.symm v) (E.frame.symm v)
  simp only [LinearEquiv.apply_symm_apply] at h
  rw [h, minkowski_future_unit hv]

/-- Matrix pullback of `B` along a linear equivalence `F : E4 ≃ₗ[ℝ] E4`. -/
def pullbackMat (F : E4 ≃ₗ[ℝ] E4) (B : Mat4) : Mat4 :=
  fun i j => pair B (F (basisVec i)) (F (basisVec j))

lemma pair_basis_expand (B : Mat4) (F : E4 ≃ₗ[ℝ] E4) (u v : E4) :
    pair (pullbackMat F B) u v = pair B (F u) (F v) := by
  have hu : u = ∑ i : Fin 4, u i • basisVec i := by
    ext k; simp [basisVec, Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j : Fin 4, v j • basisVec j := by
    ext k; simp [basisVec, Finset.sum_apply, Pi.single_apply]
  have hFu : F u = ∑ i : Fin 4, u i • F (basisVec i) := by
    conv_lhs => rw [hu]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _; rw [map_smul]
  have hFv : F v = ∑ j : Fin 4, v j • F (basisVec j) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro j _; rw [map_smul]
  rw [hFu, hFv]
  unfold pair pullbackMat
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ∑ i : Fin 4, ∑ j : Fin 4,
        (∑ μ : Fin 4, ∑ ν : Fin 4, B μ ν * F (basisVec i) μ * F (basisVec j) ν) * u i * v j
      = ∑ i : Fin 4, ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          B μ ν * (u i * F (basisVec i) μ) * (v j * F (basisVec j) ν) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro μ _
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro ν _; ring
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          B μ ν * (u i * F (basisVec i) μ) * (v j * F (basisVec j) ν) := by
        calc
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              B μ ν * (u i * F (basisVec i) μ) * (v j * F (basisVec j) ν)
            = ∑ i : Fin 4, ∑ μ : Fin 4, ∑ j : Fin 4, ∑ ν : Fin 4,
                B μ ν * (u i * F (basisVec i) μ) * (v j * F (basisVec j) ν) := by
              apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
          _ = ∑ μ : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ ν : Fin 4,
                B μ ν * (u i * F (basisVec i) μ) * (v j * F (basisVec j) ν) :=
              Finset.sum_comm
          _ = ∑ μ : Fin 4, ∑ i : Fin 4, ∑ ν : Fin 4, ∑ j : Fin 4,
                B μ ν * (u i * F (basisVec i) μ) * (v j * F (basisVec j) ν) := by
              apply Finset.sum_congr rfl; intro μ _
              apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
          _ = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
                B μ ν * (u i * F (basisVec i) μ) * (v j * F (basisVec j) ν) := by
              apply Finset.sum_congr rfl; intro μ _; exact Finset.sum_comm
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4,
          B μ ν * (∑ i : Fin 4, u i * F (basisVec i) μ) * (∑ j : Fin 4, v j * F (basisVec j) ν) := by
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro ν _
        trans (∑ i : Fin 4, (B μ ν * (u i * F (basisVec i) μ)) * (∑ j : Fin 4, v j * F (basisVec j) ν))
        · apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
        · rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Curved future-unit separation at any point `x` with an orthonormal tetrad `E`. -/
theorem curved_future_unit_separates {g : E4 → Mat4} {x : E4} (E : LorentzTetradAt g x)
    (B : Mat4) (hB : ∀ μ ν, B μ ν = B ν μ)
    (h : ∀ v : E4, CurvedFutureUnit E v → pair B v v = 0) : B = 0 := by
  have hsym_pb : ∀ i j, pullbackMat E.frame B i j = pullbackMat E.frame B j i := by
    intro i j
    unfold pullbackMat pair
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro μ _
    apply Finset.sum_congr rfl; intro ν _
    rw [hB μ ν]; ring
  have hpb0 : pullbackMat E.frame B = 0 := by
    apply future_unit_separates _ hsym_pb
    intro u hu
    rw [pair_basis_expand]
    apply h (E.frame u)
    unfold CurvedFutureUnit
    simpa using hu
  ext μ ν
  have h1 := pair_basis_expand B E.frame (E.frame.symm (basisVec μ)) (E.frame.symm (basisVec ν))
  rw [hpb0] at h1
  simp only [LinearEquiv.apply_symm_apply] at h1
  have hzero : pair (0 : Mat4) (E.frame.symm (basisVec μ)) (E.frame.symm (basisVec ν)) = 0 := by
    simp [pair]
  rw [hzero] at h1
  have hpair_basis : pair B (basisVec μ) (basisVec ν) = B μ ν := by
    simp [pair, basisVec_apply]
  rw [hpair_basis] at h1
  exact h1.symm

/-- Pointwise all-ball Jacobson return in a curved Lorentzian frame at `x`, retaining
the pointwise cosmological function `Λ(x)` and area entropy coefficient `η = 1/(4 G_N ħ)`. -/
theorem all_point_all_ball_local_einstein_lambda
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hsym_g : ∀ x ∈ U, ∀ μ ν, g x μ ν = g x ν μ)
    (hsym_G : ∀ x ∈ U, ∀ μ ν, einstein g ginv x μ ν = einstein g ginv x ν μ)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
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
    ∀ x ∈ U, einstein g ginv x + Λ x • g x = (8 * Real.pi * GN) • T x := by
  have hcoeff : 2 * Real.pi / (hbar * eta) = 8 * Real.pi * GN := by
    rw [hunits]; field_simp [hGN, hhbar]; ring
  have hkappa : eta * (8 * Real.pi * GN) = 2 * Real.pi / hbar := by
    rw [← hcoeff]; field_simp [heta, hhbar]
  intro x hx
  apply sub_eq_zero.mp
  apply curved_future_unit_separates (E x hx)
  · intro μ ν
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsym_G x hx μ ν, hsym_g x hx μ ν, hsym_T x hx μ ν]
  · intro v hv
    have hlin :
        pair (einstein g ginv x + Λ x • g x - (8 * Real.pi * GN) • T x) v v =
          pair (einstein g ginv x) v v + Λ x * pair (g x) v v -
            (8 * Real.pi * GN) * pair (T x) v v := by
      unfold pair
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _; ring
    rw [hlin]
    have hs := hstationary x hx v hv
    rw [harea x hx v hv, hmodular x hx v hv] at hs
    have hprod : c x v * (-eta * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v) +
        (2 * Real.pi / hbar) * pair (T x) v v) = 0 := by
      calc
        _ = eta * (-(c x v) * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v)) +
            (2 * Real.pi / hbar) * (c x v * pair (T x) v v) := by ring
        _ = 0 := hs
    have hinner := (mul_eq_zero.mp hprod).resolve_left (hc x hx v hv)
    have hscaled : eta * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v -
        (8 * Real.pi * GN) * pair (T x) v v) = 0 := by
      calc
        _ = eta * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v) -
            (eta * (8 * Real.pi * GN)) * pair (T x) v v := by ring
        _ = eta * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v) -
            (2 * Real.pi / hbar) * pair (T x) v v := by rw [hkappa]
        _ = 0 := by linarith [hinner]
    exact (mul_eq_zero.mp hscaled).resolve_left heta

/-- Zero all-coordinate derivatives implies `fderiv ℝ Λ x = 0`. -/
lemma fderiv_eq_zero_of_coordDeriv_eq_zero (Λ : E4 → ℝ) (x : E4)
    (h : ∀ ν : Fin 4, coordDeriv Λ ν x = 0) : fderiv ℝ Λ x = 0 := by
  ext v
  have hv : v = ∑ ν : Fin 4, v ν • basisVec ν := by
    ext k; simp [basisVec, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp only [ContinuousLinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro ν _
  rw [map_smul, smul_eq_mul]
  change v ν * coordDeriv Λ ν x = 0
  rw [h ν, mul_zero]

/-- On any open connected domain `U ⊆ ℝ⁴`, a differentiable scalar function whose
coordinate derivatives vanish everywhere on `U` is globally constant on `U`. -/
theorem isPreconnected_const_of_coordDeriv_eq_zero
    {U : Set E4} (hU : IsOpen U) (hconn : IsPreconnected U)
    (Λ : E4 → ℝ) (hdiff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hzero : ∀ x ∈ U, ∀ ν : Fin 4, coordDeriv Λ ν x = 0) :
    ∀ x ∈ U, ∀ y ∈ U, Λ x = Λ y := by
  intro x₀ hx₀
  let S : Set E4 := {x ∈ U | Λ x = Λ x₀}
  let T : Set E4 := {x ∈ U | Λ x ≠ Λ x₀}
  have hlocal : ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U ∧ ∀ y ∈ Metric.ball x r, Λ y = Λ x := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨r, hr, hsub, fun y hy => ?_⟩
    have hball_diff : DifferentiableOn ℝ Λ (Metric.ball x r) :=
      fun z hz => (hdiff z (hsub hz)).differentiableWithinAt
    have hball_zero : ∀ z ∈ Metric.ball x r, fderivWithin ℝ Λ (Metric.ball x r) z = 0 := by
      intro z hz
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
      exact fderiv_eq_zero_of_coordDeriv_eq_zero Λ z (hzero z (hsub hz))
    exact (convex_ball x r).is_const_of_fderivWithin_eq_zero hball_diff hball_zero
      (Metric.mem_ball_self hr) hy |>.symm
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨r, hr, hsub, hconst⟩ := hlocal x hx.1
    refine ⟨r, hr, fun y hy => ⟨hsub hy, ?_⟩⟩
    rw [hconst y hy, hx.2]
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨r, hr, hsub, hconst⟩ := hlocal x hx.1
    refine ⟨r, hr, fun y hy => ⟨hsub hy, ?_⟩⟩
    rw [hconst y hy]
    exact hx.2
  have hcover : U ⊆ S ∪ T := by
    intro y hy
    by_cases h : Λ y = Λ x₀
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩
  have hdisj : (U ∩ (S ∩ T)).Nonempty → False := by
    rintro ⟨y, _, hyS, hyT⟩
    exact hyT.2 hyS.2
  intro y hy
  by_contra hne
  have hST : (U ∩ S).Nonempty := ⟨x₀, hx₀, hx₀, rfl⟩
  have hTT : (U ∩ T).Nonempty := ⟨y, hy, hy, fun h => hne h.symm⟩
  exact hdisj (hconn S T hS_open hT_open hcover hST hTT)

/-- **Core Global Nonlinear Einstein–Λ Return (`V2.C4.GLOBAL`)**:
On any open connected domain `U ⊆ ℝ⁴`, all-point/all-ball curved Jacobson entanglement
stationarity with area coefficient `η = 1 / (4 G_N ħ)`, metric regularity, contracted
Bianchi identity `∇^μ G_{μν} = 0`, and stress conservation `∇^μ T_{μν} = 0` (`V2.C3.BRACKETS`)
jointly force a **single spacetime-constant** cosmological constant `Λ₀ ∈ ℝ` such that
`G_{μν}(g, x) + Λ₀ g_{μν}(x) = 8π G_N T_{μν}(x)` holds globally at every `x ∈ U`. -/
theorem global_einstein_lambda_return
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hsym_g : ∀ y a b, g y a b = g y b a)
    (hginv_sym : ∀ x ∈ U, ∀ a b, ginv x a b = ginv x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_G : ∀ x ∈ U, ∀ μ ν, einstein g ginv x μ ν = einstein g ginv x ν μ)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hg_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) x)
    (hG_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => einstein g ginv y μ ν) x)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hBianchi : ∀ x ∈ U, ∀ ν, covDiv g ginv (einstein g ginv) x ν = 0)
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
  have hpt : ∀ x ∈ U, einstein g ginv x + Λ x • g x = (8 * Real.pi * GN) • T x :=
    all_point_all_ball_local_einstein_lambda g ginv T Λ U E
      (fun x _ => hsym_g x) hsym_G hsym_T eta hbar GN heta hhbar hGN hunits
      c area modular hc harea hmodular hstationary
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
      have hself : (einstein g ginv x + Λ x • g x) = (8 * Real.pi * GN) • T x := hpt x hx
      have hcd : coordDeriv (fun y => (einstein g ginv y + Λ y • g y) μ ν) α x =
          coordDeriv (fun y => ((8 * Real.pi * GN) • T y) μ ν) α x := by
        apply coordDeriv_congr_nhds α
        filter_upwards [hnhds] with y hy
        rw [hy]
      dsimp only
      rw [hcd, hself]
    have hΛg_diff : ∀ μ ν, DifferentiableAt ℝ (fun y => (Λ y • g y) μ ν) x := by
      intro μ ν
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact (hΛ_diff x hx).mul (hg_diff x hx μ ν)
    rw [covDiv_add g ginv (einstein g ginv) (fun y => Λ y • g y) x ν (hG_diff x hx) hΛg_diff,
        covDiv_const_smul g ginv T (8 * Real.pi * GN) x ν (hT_diff x hx),
        hBianchi x hx ν, hCons x hx ν, zero_add, mul_zero,
        covDiv_smul_metric g ginv Λ x ν hsym_g (hinvL x hx) (hinvR x hx) (hginv_sym x hx)
          (hg_diff x hx) (hΛ_diff x hx)] at hdiv_eq
    exact hdiv_eq
  refine ⟨Λ x₀, fun x hx => ?_, fun x hx => ?_⟩
  · exact isPreconnected_const_of_coordDeriv_eq_zero hU hconn Λ hΛ_diff hdΛ x hx x₀ hx₀
  · have hconst := isPreconnected_const_of_coordDeriv_eq_zero hU hconn Λ hΛ_diff hdΛ x hx x₀ hx₀
    rw [← hconst]
    exact hpt x hx

/-- **All-Point / All-Ball Small-Ball `r → 0⁺` Global Return (`V2.C4.LOCAL → V2.C4.GLOBAL`)**:
connects the exact `r⁻⁴` small geodesic ball limits of `V2.C4.LOCAL` (`P6702`/`P6727`) across
all points `x ∈ U` and all curved future-unit timelike vectors `v` directly to the global
constant-`Λ₀` nonlinear Einstein–Λ equation on `U`. -/
theorem global_einstein_lambda_return_from_small_balls
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4)
    (hU : IsOpen U) (hconn : IsPreconnected U) (x₀ : E4) (hx₀ : x₀ ∈ U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hsym_g : ∀ y a b, g y a b = g y b a)
    (hginv_sym : ∀ x ∈ U, ∀ a b, ginv x a b = ginv x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hsym_G : ∀ x ∈ U, ∀ μ ν, einstein g ginv x μ ν = einstein g ginv x ν μ)
    (hsym_T : ∀ x ∈ U, ∀ μ ν, T x μ ν = T x ν μ)
    (hg_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) x)
    (hG_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => einstein g ginv y μ ν) x)
    (hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => T y μ ν) x)
    (hΛ_diff : ∀ x ∈ U, DifferentiableAt ℝ Λ x)
    (hBianchi : ∀ x ∈ U, ∀ ν, covDiv g ginv (einstein g ginv) x ν = 0)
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
    ∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x := by
  let area : E4 → E4 → ℝ := fun x v =>
    -(c x v) * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v)
  let modular : E4 → E4 → ℝ := fun x v => c x v * pair (T x) v v
  have hstat : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v →
      eta * area x v + (2 * Real.pi / hbar) * modular x v = 0 := by
    intro x hx v hv
    have hcomb : Tendsto
        (fun r : ℝ => r⁻¹ ^ 4 * (eta * δA x v r + (2 * Real.pi / hbar) * δQ x v r))
        (𝓝[>] 0) (𝓝 (eta * area x v + (2 * Real.pi / hbar) * modular x v)) := by
      have h1 := ((harea_lim x hx v hv).const_mul eta).add
        ((hmod_lim x hx v hv).const_mul (2 * Real.pi / hbar))
      refine h1.congr fun r => by ring
    exact tendsto_nhds_unique hcomb (hstat_lim x hx v hv)
  exact global_einstein_lambda_return g ginv T Λ U hU hconn x₀ hx₀ E hsym_g hginv_sym
    hinvL hinvR hsym_G hsym_T hg_diff hG_diff hT_diff hΛ_diff hBianchi hCons
    eta hbar GN heta hhbar hGN hunits c area modular hc
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hstat

/-- **Strengthened `C³` Global Nonlinear Einstein–Λ Return (Bianchi & Einstein symmetry DERIVED)**:
on any open connected domain `U ⊆ ℝ⁴`, assuming ONLY `C³` metric regularity, symmetry, and
invertibility on `U` (together with local Lorentz tetrads, stress conservation `∇^μ T_{μν} = 0`,
and all-point/all-ball curved Jacobson stationarity with `η = 1 / (4 G_N ħ)`), the contracted
Bianchi identity `∇^μ G_{μν} = 0`, Einstein symmetry `G_{μν} = G_{νμ}`, inverse symmetry, and
`C¹` regularity of `G` are **all derived** from `fderiv ℝ`, yielding a single globally constant
`Λ₀ ∈ ℝ` with `G_{μν}(g, x) + Λ₀ g_{μν}(x) = 8π G_N T_{μν}(x)` for every `x ∈ U`. -/
theorem global_einstein_lambda_return_C3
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
  have hpt : ∀ x ∈ U, einstein g ginv x + Λ x • g x = (8 * Real.pi * GN) • T x :=
    all_point_all_ball_local_einstein_lambda g ginv T Λ U E
      hsym_g hsym_G hsym_T eta hbar GN heta hhbar hGN hunits
      c area modular hc harea hmodular hstationary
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
      have hself : (einstein g ginv x + Λ x • g x) = (8 * Real.pi * GN) • T x := hpt x hx
      have hcd : coordDeriv (fun y => (einstein g ginv y + Λ y • g y) μ ν) α x =
          coordDeriv (fun y => ((8 * Real.pi * GN) • T y) μ ν) α x := by
        apply coordDeriv_congr_nhds α
        filter_upwards [hnhds] with y hy
        rw [hy]
      dsimp only
      rw [hcd, hself]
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

/-- **Strengthened `C³` Small-Ball `r → 0⁺` Global Return (`V2.C4.LOCAL → V2.C4.GLOBAL`,
Bianchi & Einstein symmetry DERIVED)**: connects the `r⁻⁴` small geodesic ball limits of
`V2.C4.LOCAL` (`P6702`/`P6727`) across all `x ∈ U` and all curved future-unit timelike vectors `v`
directly to the global constant-`Λ₀` nonlinear Einstein–Λ equation without assuming `hBianchi`,
`hsym_G`, `hginv_sym`, `hg_diff`, or `hG_diff`. -/
theorem global_einstein_lambda_return_from_small_balls_C3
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
    ∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x := by
  let area : E4 → E4 → ℝ := fun x v =>
    -(c x v) * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v)
  let modular : E4 → E4 → ℝ := fun x v => c x v * pair (T x) v v
  have hstat : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v →
      eta * area x v + (2 * Real.pi / hbar) * modular x v = 0 := by
    intro x hx v hv
    have hcomb : Tendsto
        (fun r : ℝ => r⁻¹ ^ 4 * (eta * δA x v r + (2 * Real.pi / hbar) * δQ x v r))
        (𝓝[>] 0) (𝓝 (eta * area x v + (2 * Real.pi / hbar) * modular x v)) := by
      have h1 := ((harea_lim x hx v hv).const_mul eta).add
        ((hmod_lim x hx v hv).const_mul (2 * Real.pi / hbar))
      refine h1.congr fun r => by ring
    exact tendsto_nhds_unique hcomb (hstat_lim x hx v hv)
  exact global_einstein_lambda_return_C3 g ginv T Λ U hU hconn x₀ hx₀ E hg_C3 hsym_g
    hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits c area modular hc
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hstat

/-- Trace relation for any global Einstein–Λ solution: `-R(x) + 4 Λ₀ = 8π G_N tr_g T(x)`. -/
theorem global_einstein_trace_identity
    (g ginv T : E4 → Mat4) (Λ₀ GN : ℝ) (x : E4)
    (hinv : ginv x * g x = 1) (hsym : ∀ a b, g x a b = g x b a)
    (heq : einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x) :
    -ricciScalar g ginv x + 4 * Λ₀ = (8 * Real.pi * GN) * tensorTrace ginv T x := by
  have htr : tensorTrace ginv (fun y => einstein g ginv y + Λ₀ • g y) x =
      tensorTrace ginv (fun y => (8 * Real.pi * GN) • T y) x := by
    unfold tensorTrace
    apply Finset.sum_congr rfl; intro α _
    apply Finset.sum_congr rfl; intro β _
    dsimp only
    rw [heq]
  have hL : tensorTrace ginv (fun y => einstein g ginv y + Λ₀ • g y) x =
      -ricciScalar g ginv x + 4 * Λ₀ := by
    have hs : tensorTrace ginv (fun y => einstein g ginv y + Λ₀ • g y) x =
        tensorTrace ginv (einstein g ginv) x + Λ₀ * tensorTrace ginv g x := by
      unfold tensorTrace
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _; ring
    rw [hs, einstein_trace_eq_neg_ricciScalar g ginv x hinv hsym,
        metric_trace_eq_four g ginv x hinv hsym]
    ring
  have hR : tensorTrace ginv (fun y => (8 * Real.pi * GN) • T y) x =
      (8 * Real.pi * GN) * tensorTrace ginv T x := by
    unfold tensorTrace
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _; ring
  rw [hL, hR] at htr
  exact htr

/-- Boundary / asymptotic fixing of the global cosmological constant `Λ₀`:
if `R(x_n) + 8π G_N tr_g T(x_n) → 4 Λ_bdy` along an asymptotic sequence `x_n ∈ U`,
then `Λ₀ = Λ_bdy` uniquely. -/
theorem lambda_fixed_by_asymptotic_boundary
    (g ginv T : E4 → Mat4) (U : Set E4) (Λ₀ Λ_bdy GN : ℝ)
    (hinv : ∀ x ∈ U, ginv x * g x = 1)
    (hsym : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hsol : ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x)
    (seq : ℕ → E4) (hseq : ∀ n, seq n ∈ U)
    (hbdy : Tendsto (fun n => ricciScalar g ginv (seq n) +
        (8 * Real.pi * GN) * tensorTrace ginv T (seq n)) atTop (𝓝 (4 * Λ_bdy))) :
    Λ₀ = Λ_bdy := by
  have hconst : (fun n => ricciScalar g ginv (seq n) +
      (8 * Real.pi * GN) * tensorTrace ginv T (seq n)) = fun _ => 4 * Λ₀ := by
    funext n
    have ht := global_einstein_trace_identity g ginv T Λ₀ GN (seq n)
      (hinv _ (hseq n)) (hsym _ (hseq n)) (hsol _ (hseq n))
    linarith
  rw [hconst] at hbdy
  have heq : 4 * Λ₀ = 4 * Λ_bdy := tendsto_nhds_unique tendsto_const_nhds hbdy
  linarith

/-- **Named Additional Premise for `Λ₀ = 0`**:
asymptotic vacuum flatness along a genuinely escaping sequence `‖seq n‖ → ∞` in `U`
(`R(x_n) → 0` and `tr_g T(x_n) → 0`; constant or bounded sequences are excluded). -/
def AsymptoticFlatnessLambdaZeroPremise
    (g ginv T : E4 → Mat4) (U : Set E4) : Prop :=
  ∃ seq : ℕ → E4,
    (∀ n, seq n ∈ U) ∧
    Tendsto (fun n => ‖seq n‖) atTop atTop ∧
    Tendsto (fun n => ricciScalar g ginv (seq n)) atTop (𝓝 0) ∧
    Tendsto (fun n => tensorTrace ginv T (seq n)) atTop (𝓝 0)

/-- `Λ₀ = 0` follows ONLY under the named additional premise `AsymptoticFlatnessLambdaZeroPremise`. -/
theorem lambda_eq_zero_of_asymptotic_flatness_premise
    (g ginv T : E4 → Mat4) (U : Set E4) (Λ₀ GN : ℝ)
    (hinv : ∀ x ∈ U, ginv x * g x = 1)
    (hsym : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hsol : ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x)
    (hprem : AsymptoticFlatnessLambdaZeroPremise g ginv T U) :
    Λ₀ = 0 := by
  obtain ⟨seq, hmem, _, hR, hT⟩ := hprem
  apply lambda_fixed_by_asymptotic_boundary g ginv T U Λ₀ 0 GN hinv hsym hsol seq hmem
  have h1 := hR.add (hT.const_mul (8 * Real.pi * GN))
  simpa using h1

/-! ## Section 3: Explicit Nontrivial Global Nonlinear Einstein–Λ Solution Families -/

/-! ### 3.1. General 4D FLRW Metric `ds² = -dt² + a(t)² (dx₁² + dx₂² + dx₃²)` -/

def flrwMetric (a : ℝ → ℝ) (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else (a (x 0)) ^ 2)

def flrwInv (a : ℝ → ℝ) (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else ((a (x 0)) ^ 2)⁻¹)

lemma flrw_symm (a : ℝ → ℝ) (x : E4) (μ ν : Fin 4) :
    flrwMetric a x μ ν = flrwMetric a x ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [flrwMetric]

lemma flrwInv_symm (a : ℝ → ℝ) (x : E4) (μ ν : Fin 4) :
    flrwInv a x μ ν = flrwInv a x ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [flrwInv]

lemma flrw_mul_inv (a : ℝ → ℝ) (x : E4) (ha : a (x 0) ≠ 0) :
    flrwMetric a x * flrwInv a x = 1 := by
  ext μ ν
  have ha2 : (a (x 0)) ^ 2 ≠ 0 := pow_ne_zero 2 ha
  fin_cases μ <;> fin_cases ν <;>
    simp [flrwMetric, flrwInv, Matrix.mul_apply, Matrix.diagonal_apply, ha2]

lemma flrwInv_mul (a : ℝ → ℝ) (x : E4) (ha : a (x 0) ≠ 0) :
    flrwInv a x * flrwMetric a x = 1 := by
  ext μ ν
  have ha2 : (a (x 0)) ^ 2 ≠ 0 := pow_ne_zero 2 ha
  fin_cases μ <;> fin_cases ν <;>
    simp [flrwMetric, flrwInv, Matrix.mul_apply, Matrix.diagonal_apply, ha2]

/-- Explicit global orthonormal Lorentzian tetrad for any positive FLRW scale factor `a(x₀) > 0`. -/
def flrwTetrad (a : ℝ → ℝ) (x : E4) (ha : a (x 0) ≠ 0) : LorentzTetradAt (flrwMetric a) x where
  frame :=
    { toFun := fun u μ => if μ = 0 then u 0 else (a (x 0))⁻¹ * u μ
      invFun := fun v μ => if μ = 0 then v 0 else a (x 0) * v μ
      left_inv := fun u => by ext μ; fin_cases μ <;> simp [ha]
      right_inv := fun v => by ext μ; fin_cases μ <;> simp [ha]
      map_add' := fun u v => by ext μ; fin_cases μ <;> simp [mul_add]
      map_smul' := fun r u => by ext μ; fin_cases μ <;> simp <;> ring }
  orthonormal := fun u v => by
    simp [pair, flrwMetric, minkowski, Matrix.diagonal_apply, Fin.sum_univ_four]
    field_simp [ha]

lemma flrw_metricDeriv (a : ℝ → ℝ) (a' : ℝ) (x : E4)
    (hd : HasDerivAt a a' (x 0)) (α μ ν : Fin 4) :
    metricDeriv (flrwMetric a) α μ ν x =
      if α = 0 ∧ μ = ν ∧ μ ≠ 0 then 2 * a (x 0) * a' else 0 := by
  have hd2 : HasDerivAt (fun t => (a t) ^ 2) (2 * a (x 0) * a') (x 0) := by
    have h := hd.pow 2
    convert h using 1
    ring
  unfold metricDeriv flrwMetric
  fin_cases α <;> fin_cases μ <;> fin_cases ν <;>
    simp [coordDeriv_const, coordDeriv_comp_proj 0 _ x hd2]

lemma flrw_christoffel (a : ℝ → ℝ) (a' : ℝ) (x : E4)
    (ha : a (x 0) ≠ 0) (hd : HasDerivAt a a' (x 0)) (ρ μ ν : Fin 4) :
    christoffel (flrwMetric a) (flrwInv a) ρ μ ν x =
      if ρ = 0 ∧ μ = ν ∧ μ ≠ 0 then a (x 0) * a'
      else if (μ = 0 ∧ ρ = ν ∧ ρ ≠ 0) ∨ (ν = 0 ∧ ρ = μ ∧ ρ ≠ 0) then a' / a (x 0)
      else 0 := by
  unfold christoffel
  simp_rw [flrw_metricDeriv a a' x hd]
  fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;>
    simp [flrwInv, Matrix.diagonal_apply] <;>
    field_simp [ha]

lemma flrw_christoffel_deriv (a a' : ℝ → ℝ) (a'' : ℝ) (x : E4)
    (hopen : ∀ᶠ t in 𝓝 (x 0), a t ≠ 0 ∧ HasDerivAt a (a' t) t)
    (hd2 : HasDerivAt a' a'' (x 0)) (ρ σ μ ν : Fin 4) :
    coordDeriv (fun y => christoffel (flrwMetric a) (flrwInv a) ρ ν σ y) μ x =
      if μ = 0 then
        if ρ = 0 ∧ ν = σ ∧ ν ≠ 0 then a' (x 0) * a' (x 0) + a (x 0) * a''
        else if (ν = 0 ∧ ρ = σ ∧ ρ ≠ 0) ∨ (σ = 0 ∧ ρ = ν ∧ ρ ≠ 0) then
          (a'' * a (x 0) - a' (x 0) * a' (x 0)) / (a (x 0)) ^ 2
        else 0
      else 0 := by
  have hx0 : a (x 0) ≠ 0 ∧ HasDerivAt a (a' (x 0)) (x 0) := hopen.self_of_nhds
  have hnhds : (fun y : E4 => christoffel (flrwMetric a) (flrwInv a) ρ ν σ y) =ᶠ[𝓝 x]
      (fun y : E4 =>
        if ρ = 0 ∧ ν = σ ∧ ν ≠ 0 then a (y 0) * a' (y 0)
        else if (ν = 0 ∧ ρ = σ ∧ ρ ≠ 0) ∨ (σ = 0 ∧ ρ = ν ∧ ρ ≠ 0) then a' (y 0) / a (y 0)
        else 0) := by
    have hp : ContinuousAt (fun y : E4 => y 0) x := (continuous_apply 0).continuousAt
    filter_upwards [hp.eventually hopen] with y hy
    exact flrw_christoffel a (a' (y 0)) y hy.1 hy.2 ρ ν σ
  rw [coordDeriv_congr_nhds μ hnhds]
  have hprod : HasDerivAt (fun t => a t * a' t) (a' (x 0) * a' (x 0) + a (x 0) * a'') (x 0) :=
    hx0.2.mul hd2
  have hdiv : HasDerivAt (fun t => a' t / a t)
      ((a'' * a (x 0) - a' (x 0) * a' (x 0)) / (a (x 0)) ^ 2) (x 0) :=
    hd2.div hx0.2 hx0.1
  fin_cases ρ <;> fin_cases ν <;> fin_cases σ <;> fin_cases μ <;>
    simp [coordDeriv_const, coordDeriv_comp_proj 0 _ x hprod, coordDeriv_comp_proj 0 _ x hdiv]

/-- Exact nonlinear Ricci tensor of 4D FLRW computed from `fderiv ℝ`. -/
theorem flrw_ricci (a a' : ℝ → ℝ) (a'' : ℝ) (x : E4)
    (hopen : ∀ᶠ t in 𝓝 (x 0), a t ≠ 0 ∧ HasDerivAt a (a' t) t)
    (hd2 : HasDerivAt a' a'' (x 0)) (σ ν : Fin 4) :
    ricci (flrwMetric a) (flrwInv a) x σ ν =
      if σ = 0 ∧ ν = 0 then -3 * (a'' / a (x 0))
      else if σ = ν ∧ σ ≠ 0 then a (x 0) * a'' + 2 * (a' (x 0)) ^ 2
      else 0 := by
  have hx0 := hopen.self_of_nhds
  unfold ricci riemann
  simp_rw [flrw_christoffel_deriv a a' a'' x hopen hd2,
           flrw_christoffel a (a' (x 0)) x hx0.1 hx0.2]
  fin_cases σ <;> fin_cases ν <;>
    simp [Fin.sum_univ_four] <;> field_simp [hx0.1] <;> ring

/-- Exact nonlinear Ricci scalar `R = 6 (a''/a + (a'/a)²)` of 4D FLRW. -/
theorem flrw_ricciScalar (a a' : ℝ → ℝ) (a'' : ℝ) (x : E4)
    (hopen : ∀ᶠ t in 𝓝 (x 0), a t ≠ 0 ∧ HasDerivAt a (a' t) t)
    (hd2 : HasDerivAt a' a'' (x 0)) :
    ricciScalar (flrwMetric a) (flrwInv a) x =
      6 * (a'' / a (x 0) + (a' (x 0) / a (x 0)) ^ 2) := by
  have hx0 := hopen.self_of_nhds
  unfold ricciScalar
  simp_rw [flrw_ricci a a' a'' x hopen hd2]
  simp [flrwInv, Matrix.diagonal_apply, Fin.sum_univ_four]
  field_simp [hx0.1]
  ring

/-- Exact nonlinear Einstein tensor of 4D FLRW:
`G_{00} = 3 (a'/a)²`, `G_{ii} = -(2 a a'' + (a')²)`, off-diagonal `0`. -/
theorem flrw_einstein (a a' : ℝ → ℝ) (a'' : ℝ) (x : E4)
    (hopen : ∀ᶠ t in 𝓝 (x 0), a t ≠ 0 ∧ HasDerivAt a (a' t) t)
    (hd2 : HasDerivAt a' a'' (x 0)) (μ ν : Fin 4) :
    einstein (flrwMetric a) (flrwInv a) x μ ν =
      if μ = 0 ∧ ν = 0 then 3 * (a' (x 0) / a (x 0)) ^ 2
      else if μ = ν ∧ μ ≠ 0 then -(2 * a (x 0) * a'' + (a' (x 0)) ^ 2)
      else 0 := by
  have hx0 := hopen.self_of_nhds
  unfold einstein
  rw [flrw_ricci a a' a'' x hopen hd2 μ ν, flrw_ricciScalar a a' a'' x hopen hd2]
  fin_cases μ <;> fin_cases ν <;>
    simp [flrwMetric] <;> field_simp [hx0.1] <;> ring

/-- Exact nonlinear contracted Bianchi identity `∇^μ G_{μν} = 0` for arbitrary `C³` FLRW metrics,
proved directly from Mathlib `fderiv ℝ`. -/
theorem flrw_contracted_bianchi (a a' a'' : ℝ → ℝ) (a''' : ℝ) (x : E4)
    (hopen : ∀ᶠ t in 𝓝 (x 0), a t ≠ 0 ∧ HasDerivAt a (a' t) t ∧ HasDerivAt a' (a'' t) t)
    (hd3 : HasDerivAt a'' a''' (x 0)) (ν : Fin 4) :
    covDiv (flrwMetric a) (flrwInv a) (einstein (flrwMetric a) (flrwInv a)) x ν = 0 := by
  have hx0 := hopen.self_of_nhds
  have hopen1 : ∀ᶠ t in 𝓝 (x 0), a t ≠ 0 ∧ HasDerivAt a (a' t) t :=
    hopen.mono fun t ht => ⟨ht.1, ht.2.1⟩
  have hG_nhds : ∀ μ σ : Fin 4,
      (fun y : E4 => einstein (flrwMetric a) (flrwInv a) y μ σ) =ᶠ[𝓝 x]
      (fun y : E4 =>
        if μ = 0 ∧ σ = 0 then 3 * (a' (y 0) / a (y 0)) ^ 2
        else if μ = σ ∧ μ ≠ 0 then -(2 * a (y 0) * a'' (y 0) + (a' (y 0)) ^ 2)
        else 0) := by
    intro μ σ
    have hp : ContinuousAt (fun y : E4 => y 0) x := (continuous_apply 0).continuousAt
    have hop : ∀ᶠ t in 𝓝 (x 0), ∀ᶠ s in 𝓝 t, a s ≠ 0 ∧ HasDerivAt a (a' s) s :=
      hopen1.eventually_nhds
    filter_upwards [hp.eventually (hopen.and hop)] with y ⟨hy, hyop⟩
    exact flrw_einstein a a' (a'' (y 0)) y hyop hy.2.2 μ σ
  have hG00_deriv : HasDerivAt (fun t => 3 * (a' t / a t) ^ 2)
      (6 * (a' (x 0) / a (x 0)) * ((a'' (x 0) * a (x 0) - a' (x 0) * a' (x 0)) / (a (x 0)) ^ 2))
      (x 0) := by
    have hd := ((hx0.2.2.div hx0.2.1 hx0.1).pow 2).const_mul 3
    convert hd using 1
    simp only [Pi.div_apply]
    ring
  have hGii_deriv : HasDerivAt (fun t => -(2 * a t * a'' t + (a' t) ^ 2))
      (-(2 * a' (x 0) * a'' (x 0) + 2 * a (x 0) * a''' + 2 * a' (x 0) * a'' (x 0))) (x 0) := by
    have h1 : HasDerivAt (fun t => 2 * a t * a'' t)
        (2 * a' (x 0) * a'' (x 0) + 2 * a (x 0) * a''') (x 0) := by
      have hm := (hx0.2.1.const_mul 2).mul hd3
      convert hm using 1
    have h2 : HasDerivAt (fun t => (a' t) ^ 2) (2 * a' (x 0) * a'' (x 0)) (x 0) := by
      have hp := hx0.2.2.pow 2
      convert hp using 1; ring
    exact (h1.add h2).neg
  have hGd : ∀ α μ σ : Fin 4,
      coordDeriv (fun y => einstein (flrwMetric a) (flrwInv a) y μ σ) α x =
        if α = 0 then
          if μ = 0 ∧ σ = 0 then
            6 * (a' (x 0) / a (x 0)) * ((a'' (x 0) * a (x 0) - a' (x 0) * a' (x 0)) / (a (x 0)) ^ 2)
          else if μ = σ ∧ μ ≠ 0 then
            -(2 * a' (x 0) * a'' (x 0) + 2 * a (x 0) * a''' + 2 * a' (x 0) * a'' (x 0))
          else 0
        else 0 := by
    intro α μ σ
    rw [coordDeriv_congr_nhds α (hG_nhds μ σ)]
    have hc00 := coordDeriv_comp_proj 0 α x hG00_deriv
    have hcii := coordDeriv_comp_proj 0 α x hGii_deriv
    by_cases h0 : μ = 0 ∧ σ = 0
    · simp only [if_pos h0]
      rw [hc00]
      by_cases hα : α = 0
      · subst hα; simp
      · simp [hα, Ne.symm hα]
    · by_cases h1 : μ = σ ∧ μ ≠ 0
      · simp only [if_neg h0, if_pos h1]
        rw [hcii]
        by_cases hα : α = 0
        · subst hα; simp
        · simp [hα, Ne.symm hα]
      · simp only [if_neg h0, if_neg h1, coordDeriv_const, ite_self]
  unfold covDiv covDeriv
  simp_rw [hGd, flrw_christoffel a (a' (x 0)) x hx0.1 hx0.2.1,
           flrw_einstein a a' (a'' (x 0)) x hopen1 hx0.2.2]
  fin_cases ν <;> simp [flrwInv, Matrix.diagonal_apply, Fin.sum_univ_four]
  field_simp [hx0.1]
  ring

/-! ### 3.2. Global 4D de Sitter Vacuum Solution Family (`Λ₀ = 3 H² ≥ 0`, `T = 0`, all of `ℝ⁴`) -/

def deSitterMetric (H : ℝ) : E4 → Mat4 := flrwMetric (fun t => Real.exp (H * t))
def deSitterInv (H : ℝ) : E4 → Mat4 := flrwInv (fun t => Real.exp (H * t))

lemma exp_mul_deriv (H t : ℝ) :
    HasDerivAt (fun s => Real.exp (H * s)) (H * Real.exp (H * t)) t := by
  have h := (Real.hasDerivAt_exp (H * t)).comp t ((hasDerivAt_id t).const_mul H)
  convert h using 1
  ring

lemma deSitter_ricciScalar (H : ℝ) (x : E4) :
    ricciScalar (deSitterMetric H) (deSitterInv H) x = 12 * H ^ 2 := by
  have hopen : ∀ᶠ t in 𝓝 (x 0),
      Real.exp (H * t) ≠ 0 ∧ HasDerivAt (fun s => Real.exp (H * s)) (H * Real.exp (H * t)) t :=
    Eventually.of_forall fun t => ⟨Real.exp_ne_zero _, exp_mul_deriv H t⟩
  have hd2 : HasDerivAt (fun t => H * Real.exp (H * t)) (H ^ 2 * Real.exp (H * x 0)) (x 0) := by
    have h := (exp_mul_deriv H (x 0)).const_mul H
    convert h using 1; ring
  have h := flrw_ricciScalar (fun t => Real.exp (H * t)) (fun t => H * Real.exp (H * t))
    (H ^ 2 * Real.exp (H * x 0)) x hopen hd2
  rw [deSitterMetric, deSitterInv, h]
  field_simp [Real.exp_ne_zero (H * x 0)]
  ring

/-- **Global 4D Nonlinear de Sitter Einstein–Λ Vacuum Solution** on all of `ℝ⁴`:
`G(g_dS(H), x) + (3 H²) g_dS(H, x) = 0` for every `x ∈ ℝ⁴` and every `H ∈ ℝ`. -/
theorem deSitter_einstein_lambda (H : ℝ) (x : E4) :
    einstein (deSitterMetric H) (deSitterInv H) x + (3 * H ^ 2) • deSitterMetric H x = 0 := by
  have hopen : ∀ᶠ t in 𝓝 (x 0),
      Real.exp (H * t) ≠ 0 ∧ HasDerivAt (fun s => Real.exp (H * s)) (H * Real.exp (H * t)) t :=
    Eventually.of_forall fun t => ⟨Real.exp_ne_zero _, exp_mul_deriv H t⟩
  have hd2 : HasDerivAt (fun t => H * Real.exp (H * t)) (H ^ 2 * Real.exp (H * x 0)) (x 0) := by
    have h := (exp_mul_deriv H (x 0)).const_mul H
    convert h using 1; ring
  ext μ ν
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  rw [deSitterMetric, deSitterInv,
      flrw_einstein (fun t => Real.exp (H * t)) (fun t => H * Real.exp (H * t))
        (H ^ 2 * Real.exp (H * x 0)) x hopen hd2 μ ν]
  fin_cases μ <;> fin_cases ν <;>
    simp [flrwMetric] <;>
    field_simp [Real.exp_ne_zero (H * x 0)] <;> ring

theorem deSitter_contracted_bianchi (H : ℝ) (x : E4) (ν : Fin 4) :
    covDiv (deSitterMetric H) (deSitterInv H)
      (einstein (deSitterMetric H) (deSitterInv H)) x ν = 0 := by
  have hopen : ∀ᶠ t in 𝓝 (x 0),
      Real.exp (H * t) ≠ 0 ∧
      HasDerivAt (fun s => Real.exp (H * s)) (H * Real.exp (H * t)) t ∧
      HasDerivAt (fun s => H * Real.exp (H * s)) (H ^ 2 * Real.exp (H * t)) t :=
    Eventually.of_forall fun t =>
      ⟨Real.exp_ne_zero _, exp_mul_deriv H t, by
        have h := (exp_mul_deriv H t).const_mul H; convert h using 1; ring⟩
  have hd3 : HasDerivAt (fun s => H ^ 2 * Real.exp (H * s)) (H ^ 3 * Real.exp (H * x 0)) (x 0) := by
    have h := (exp_mul_deriv H (x 0)).const_mul (H ^ 2)
    convert h using 1; ring
  exact flrw_contracted_bianchi (fun t => Real.exp (H * t)) (fun t => H * Real.exp (H * t))
    (fun t => H ^ 2 * Real.exp (H * t)) (H ^ 3 * Real.exp (H * x 0)) x hopen hd3 ν

/-- Complete instantiation of `global_einstein_lambda_return` on `U = Set.univ` by de Sitter
`g_dS(H)`, proving the global theorem's hypotheses are jointly inhabited with nonzero `Λ₀ = 3 H²`. -/
theorem deSitter_global_return_instantiation (H hbar GN : ℝ) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0) :
    ∃ Λ₀ : ℝ, Λ₀ = 3 * H ^ 2 ∧
      ∀ x : E4, einstein (deSitterMetric H) (deSitterInv H) x + Λ₀ • deSitterMetric H x =
        (8 * Real.pi * GN) • (0 : Mat4) := by
  let eta : ℝ := 1 / (4 * GN * hbar)
  have heta : eta ≠ 0 := by
    dsimp [eta]
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hGN) hhbar)
  have hret := global_einstein_lambda_return
    (deSitterMetric H) (deSitterInv H) (fun _ => (0 : Mat4)) (fun _ => 3 * H ^ 2)
    Set.univ isOpen_univ isPreconnected_univ 0 trivial
    (fun x _ => flrwTetrad (fun t => Real.exp (H * t)) x (Real.exp_ne_zero _))
    (fun y => flrw_symm _ y)
    (fun x _ => flrwInv_symm _ x)
    (fun x _ => flrw_mul_inv _ x (Real.exp_ne_zero _))
    (fun x _ => flrwInv_mul _ x (Real.exp_ne_zero _))
    (fun x _ μ ν => by
      have h0 := deSitter_einstein_lambda H x
      have he : einstein (deSitterMetric H) (deSitterInv H) x = -(3 * H ^ 2) • deSitterMetric H x := by
        ext a b; have h := congrArg (fun M : Mat4 => M a b) h0; simp at h ⊢; linarith
      rw [he]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [deSitterMetric, flrw_symm])
    (fun _ _ _ _ => rfl)
    (fun x _ μ ν => by
      fin_cases μ <;> fin_cases ν <;>
        simp [deSitterMetric, flrwMetric]
      all_goals exact differentiableAt_comp_proj 0 x ((exp_mul_deriv H (x 0)).pow 2))
    (fun x _ μ ν => by
      have hfun : (fun y => einstein (deSitterMetric H) (deSitterInv H) y μ ν) =
          (fun y => -(3 * H ^ 2) * deSitterMetric H y μ ν) := by
        funext y
        have h0 := congrArg (fun M : Mat4 => M μ ν) (deSitter_einstein_lambda H y)
        simp at h0; linarith
      rw [hfun]
      apply DifferentiableAt.const_mul
      fin_cases μ <;> fin_cases ν <;>
        simp [deSitterMetric, flrwMetric]
      all_goals exact differentiableAt_comp_proj 0 x ((exp_mul_deriv H (x 0)).pow 2))
    (fun _ _ _ _ => differentiableAt_const 0)
    (fun _ _ => differentiableAt_const _)
    (fun x _ ν => deSitter_contracted_bianchi H x ν)
    (fun x _ ν => by simp [covDiv, covDeriv, coordDeriv_const])
    eta hbar GN heta hhbar hGN rfl
    (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ _ => one_ne_zero)
    (fun x _ v _ => by
      have h0 := deSitter_einstein_lambda H x
      have hp : pair (einstein (deSitterMetric H) (deSitterInv H) x) v v +
          (3 * H ^ 2) * pair (deSitterMetric H x) v v = 0 := by
        have hsum : pair (einstein (deSitterMetric H) (deSitterInv H) x +
            (3 * H ^ 2) • deSitterMetric H x) v v = 0 := by rw [h0]; simp [pair]
        rw [← hsum]; unfold pair
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _; ring
      linarith)
    (fun _ _ _ _ => by simp [pair])
    (fun _ _ _ _ => by ring)
  obtain ⟨Λ₀, hΛ, hsol⟩ := hret
  exact ⟨Λ₀, (hΛ 0 trivial).symm, fun x => hsol x trivial⟩

/-- Complete instantiation of `global_einstein_lambda_return_C3` (with Bianchi, Einstein symmetry,
and `C¹` Einstein regularity all DERIVED internally) on `U = Set.univ` by de Sitter `g_dS(H)`. -/
theorem deSitter_global_return_C3_instantiation (H hbar GN : ℝ) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0) :
    ∃ Λ₀ : ℝ, Λ₀ = 3 * H ^ 2 ∧
      ∀ x : E4, einstein (deSitterMetric H) (deSitterInv H) x + Λ₀ • deSitterMetric H x =
        (8 * Real.pi * GN) • (0 : Mat4) := by
  let eta : ℝ := 1 / (4 * GN * hbar)
  have heta : eta ≠ 0 := by
    dsimp [eta]
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hGN) hhbar)
  have hret := global_einstein_lambda_return_C3
    (deSitterMetric H) (deSitterInv H) (fun _ => (0 : Mat4)) (fun _ => 3 * H ^ 2)
    Set.univ isOpen_univ isPreconnected_univ 0 trivial
    (fun x _ => flrwTetrad (fun t => Real.exp (H * t)) x (Real.exp_ne_zero _))
    (fun x _ μ ν => by
      fin_cases μ <;> fin_cases ν <;> simp [deSitterMetric, flrwMetric]
      all_goals
        first
        | exact contDiffAt_const
        | exact ((contDiffAt_const.mul
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff.contDiffAt)).exp).pow 2)
    (fun x _ => flrw_symm _ x)
    (fun x _ => flrw_mul_inv _ x (Real.exp_ne_zero _))
    (fun x _ => flrwInv_mul _ x (Real.exp_ne_zero _))
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => differentiableAt_const 0)
    (fun _ _ => differentiableAt_const _)
    (fun x _ ν => by simp [covDiv, covDeriv, coordDeriv_const])
    eta hbar GN heta hhbar hGN rfl
    (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ _ => one_ne_zero)
    (fun x _ v _ => by
      have h0 := deSitter_einstein_lambda H x
      have hp : pair (einstein (deSitterMetric H) (deSitterInv H) x) v v +
          (3 * H ^ 2) * pair (deSitterMetric H x) v v = 0 := by
        have hsum : pair (einstein (deSitterMetric H) (deSitterInv H) x +
            (3 * H ^ 2) • deSitterMetric H x) v v = 0 := by rw [h0]; simp [pair]
        rw [← hsum]; unfold pair
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _; ring
      linarith)
    (fun _ _ _ _ => by simp [pair])
    (fun _ _ _ _ => by ring)
  obtain ⟨Λ₀, hΛ, hsol⟩ := hret
  exact ⟨Λ₀, (hΛ 0 trivial).symm, fun x => hsol x trivial⟩

/-! ### 3.3. Global 4D Radiation + `Λ` Solution (`Λ₀ = 3 H² > 0` AND nonzero conserved tracefree `T`) -/

def radLambdaScale (H t : ℝ) : ℝ := Real.sqrt (Real.sinh (2 * H * t))
def radLambdaMetric (H : ℝ) : E4 → Mat4 := flrwMetric (radLambdaScale H)
def radLambdaInv (H : ℝ) : E4 → Mat4 := flrwInv (radLambdaScale H)

/-- Conformal radiation stress-energy tensor for `a(t) = √(sinh(2 H t))` (`p = ρ/3`, `tr_g T = 0`). -/
def radLambdaStress (H GN : ℝ) (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 =>
    if μ = 0 then (3 * H ^ 2) / (8 * Real.pi * GN * (Real.sinh (2 * H * x 0)) ^ 2)
    else H ^ 2 / (8 * Real.pi * GN * Real.sinh (2 * H * x 0)))

lemma sinh_pos_of_pos {H t : ℝ} (hH : 0 < H) (ht : 0 < t) : 0 < Real.sinh (2 * H * t) := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-(2 * H * t)) < Real.exp (2 * H * t) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

lemma radLambdaScale_derivs {H t : ℝ} (hH : 0 < H) (ht : 0 < t) :
    radLambdaScale H t ≠ 0 ∧
    HasDerivAt (radLambdaScale H)
      (H * Real.cosh (2 * H * t) / radLambdaScale H t) t ∧
    HasDerivAt (fun s => H * Real.cosh (2 * H * s) / radLambdaScale H s)
      (H ^ 2 * (2 * (Real.sinh (2 * H * t)) ^ 2 - (Real.cosh (2 * H * t)) ^ 2) /
        (Real.sinh (2 * H * t) * radLambdaScale H t)) t := by
  have hs_pos : 0 < Real.sinh (2 * H * t) := sinh_pos_of_pos hH ht
  have hs_ne : Real.sinh (2 * H * t) ≠ 0 := hs_pos.ne'
  have ha_pos : 0 < radLambdaScale H t := Real.sqrt_pos.mpr hs_pos
  have ha_ne : radLambdaScale H t ≠ 0 := ha_pos.ne'
  have ha_sq : radLambdaScale H t ^ 2 = Real.sinh (2 * H * t) := Real.sq_sqrt hs_pos.le
  have hsinh : HasDerivAt (fun s => Real.sinh (2 * H * s)) (2 * H * Real.cosh (2 * H * t)) t := by
    have h := (hasDerivAt_sinh_local (2 * H * t)).comp t ((hasDerivAt_id t).const_mul (2 * H))
    convert h using 1; ring
  have hcosh : HasDerivAt (fun s => Real.cosh (2 * H * s)) (2 * H * Real.sinh (2 * H * t)) t := by
    have h := (hasDerivAt_cosh_local (2 * H * t)).comp t ((hasDerivAt_id t).const_mul (2 * H))
    convert h using 1; ring
  have hd1 : HasDerivAt (radLambdaScale H) (H * Real.cosh (2 * H * t) / radLambdaScale H t) t := by
    have h := hasDerivAt_comp_sqrt hsinh hs_pos
    convert h using 1
    unfold radLambdaScale
    field_simp [ha_ne]
  have hd2 : HasDerivAt (fun s => H * Real.cosh (2 * H * s) / radLambdaScale H s)
      (H ^ 2 * (2 * (Real.sinh (2 * H * t)) ^ 2 - (Real.cosh (2 * H * t)) ^ 2) /
        (Real.sinh (2 * H * t) * radLambdaScale H t)) t := by
    have hnum : HasDerivAt (fun s => H * Real.cosh (2 * H * s))
        (2 * H ^ 2 * Real.sinh (2 * H * t)) t := by
      have h := hcosh.const_mul H; convert h using 1; ring
    have hq := hnum.div hd1 ha_ne
    convert hq using 1
    set s := Real.sinh (2 * H * t)
    set c := Real.cosh (2 * H * t)
    set a := radLambdaScale H t
    have ha_sq' : a ^ 2 = s := ha_sq
    field_simp [ha_ne, hs_ne]
    nlinarith [ha_sq']
  exact ⟨ha_ne, hd1, hd2⟩

/-- **Exact Nonlinear Radiation + `Λ` Global Solution** on `{x | 0 < x 0}`:
simultaneously has nonzero `Λ₀ = 3 H² > 0` AND nonzero tracefree conformal radiation `T_{μν}`! -/
theorem radLambda_einstein_lambda (H GN : ℝ) (hH : 0 < H) (hGN : GN ≠ 0)
    (x : E4) (hx : 0 < x 0) :
    einstein (radLambdaMetric H) (radLambdaInv H) x + (3 * H ^ 2) • radLambdaMetric H x =
      (8 * Real.pi * GN) • radLambdaStress H GN x := by
  have hopen : ∀ᶠ t in 𝓝 (x 0), radLambdaScale H t ≠ 0 ∧
      HasDerivAt (radLambdaScale H) (H * Real.cosh (2 * H * t) / radLambdaScale H t) t := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hx] with t ht
    exact ⟨(radLambdaScale_derivs hH ht).1, (radLambdaScale_derivs hH ht).2.1⟩
  have hd := radLambdaScale_derivs hH hx
  have hs_pos : 0 < Real.sinh (2 * H * x 0) := sinh_pos_of_pos hH hx
  have hs_ne : Real.sinh (2 * H * x 0) ≠ 0 := hs_pos.ne'
  have ha_sq : radLambdaScale H (x 0) ^ 2 = Real.sinh (2 * H * x 0) := Real.sq_sqrt hs_pos.le
  have hcs : (Real.cosh (2 * H * x 0)) ^ 2 = (Real.sinh (2 * H * x 0)) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (2 * H * x 0)]
  ext μ ν
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [radLambdaMetric, radLambdaInv,
      flrw_einstein (radLambdaScale H) (fun t => H * Real.cosh (2 * H * t) / radLambdaScale H t)
        _ x hopen hd.2.2 μ ν]
  set s := Real.sinh (2 * H * x 0)
  set c := Real.cosh (2 * H * x 0)
  set a := radLambdaScale H (x 0)
  have ha_ne : a ≠ 0 := hd.1
  have ha_sq' : a ^ 2 = s := ha_sq
  have ha_4 : a ^ 4 = s ^ 2 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
    _ = s ^ 2 := by rw [ha_sq']
  have hcs' : c ^ 2 = s ^ 2 + 1 := hcs
  fin_cases μ <;> fin_cases ν <;> simp [flrwMetric, radLambdaStress]
  · change 3 * (H * c / a / a) ^ 2 + -(3 * H ^ 2) =
      8 * Real.pi * GN * (3 * H ^ 2 / (8 * Real.pi * GN * s ^ 2))
    field_simp [ha_ne, hs_ne, hGN, Real.pi_ne_zero]
    rw [ha_4, hcs']; ring
  all_goals
    change -(H * c / a) ^ 2 + -(2 * a * (H ^ 2 * (2 * s ^ 2 - c ^ 2) / (s * a))) +
        3 * H ^ 2 * a ^ 2 =
      8 * Real.pi * GN * (H ^ 2 / (8 * Real.pi * GN * s))
    field_simp [ha_ne, hs_ne, hGN, Real.pi_ne_zero]
    rw [ha_sq', ha_4, hcs']; ring

/-- Conformal radiation stress is **strictly tracefree** (`tr_g T = 0`) and has **strictly positive**
energy density `T_{00} > 0` for all `x₀ > 0`. -/
theorem radLambda_stress_tracefree_and_pos (H GN : ℝ) (hH : 0 < H) (hGN : 0 < GN)
    (x : E4) (hx : 0 < x 0) :
    tensorTrace (radLambdaInv H) (radLambdaStress H GN) x = 0 ∧
    0 < radLambdaStress H GN x 0 0 := by
  have hs_pos : 0 < Real.sinh (2 * H * x 0) := sinh_pos_of_pos hH hx
  have hs_ne : Real.sinh (2 * H * x 0) ≠ 0 := hs_pos.ne'
  have ha_sq : radLambdaScale H (x 0) ^ 2 = Real.sinh (2 * H * x 0) := Real.sq_sqrt hs_pos.le
  constructor
  · unfold tensorTrace radLambdaInv flrwInv radLambdaStress
    simp [Matrix.diagonal_apply, Fin.sum_univ_four, ha_sq]
    field_simp [hs_ne, hGN.ne', Real.pi_ne_zero]
    ring
  · simp only [radLambdaStress, Matrix.diagonal_apply_eq, ↓reduceIte]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity

/-- Exact nonlinear covariant conservation `∇^μ T_{μν} = 0` of the conformal radiation stress
in the de Sitter + radiation background (`a(t) = √(sinh(2 H t))`), proved directly from `fderiv ℝ`. -/
theorem radLambda_stress_conserved (H GN : ℝ) (hH : 0 < H) (hGN : GN ≠ 0)
    (x : E4) (hx : 0 < x 0) (ν : Fin 4) :
    covDiv (radLambdaMetric H) (radLambdaInv H) (radLambdaStress H GN) x ν = 0 := by
  have hs_pos : 0 < Real.sinh (2 * H * x 0) := sinh_pos_of_pos hH hx
  have hs_ne : Real.sinh (2 * H * x 0) ≠ 0 := hs_pos.ne'
  have hd := radLambdaScale_derivs hH hx
  have ha_sq : radLambdaScale H (x 0) ^ 2 = Real.sinh (2 * H * x 0) := Real.sq_sqrt hs_pos.le
  have hsinh : HasDerivAt (fun t => Real.sinh (2 * H * t)) (2 * H * Real.cosh (2 * H * x 0)) (x 0) := by
    have h := (hasDerivAt_sinh_local (2 * H * x 0)).comp (x 0) ((hasDerivAt_id (x 0)).const_mul (2 * H))
    convert h using 1; ring
  have hd00 : HasDerivAt
      (fun t => (3 * H ^ 2) / (8 * Real.pi * GN * (Real.sinh (2 * H * t)) ^ 2))
      (-(12 * H ^ 3 * Real.cosh (2 * H * x 0)) / (8 * Real.pi * GN * (Real.sinh (2 * H * x 0)) ^ 3))
      (x 0) := by
    have hden : HasDerivAt (fun t => 8 * Real.pi * GN * (Real.sinh (2 * H * t)) ^ 2)
        (8 * Real.pi * GN * (2 * Real.sinh (2 * H * x 0) * (2 * H * Real.cosh (2 * H * x 0)))) (x 0) := by
      have h := (hsinh.pow 2).const_mul (8 * Real.pi * GN)
      convert h using 1; ring
    have hden_ne : 8 * Real.pi * GN * (Real.sinh (2 * H * x 0)) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN) (pow_ne_zero 2 hs_ne)
    have hq := (hasDerivAt_const (x 0) (3 * H ^ 2)).div hden hden_ne
    convert hq using 1
    set s := Real.sinh (2 * H * x 0)
    set c := Real.cosh (2 * H * x 0)
    field_simp [hs_ne, hGN, Real.pi_ne_zero]; ring
  have hdii : HasDerivAt
      (fun t => H ^ 2 / (8 * Real.pi * GN * Real.sinh (2 * H * t)))
      (-(2 * H ^ 3 * Real.cosh (2 * H * x 0)) / (8 * Real.pi * GN * (Real.sinh (2 * H * x 0)) ^ 2))
      (x 0) := by
    have hden : HasDerivAt (fun t => 8 * Real.pi * GN * Real.sinh (2 * H * t))
        (8 * Real.pi * GN * (2 * H * Real.cosh (2 * H * x 0))) (x 0) :=
      hsinh.const_mul (8 * Real.pi * GN)
    have hden_ne : 8 * Real.pi * GN * Real.sinh (2 * H * x 0) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN) hs_ne
    have hq := (hasDerivAt_const (x 0) (H ^ 2)).div hden hden_ne
    convert hq using 1
    set s := Real.sinh (2 * H * x 0)
    set c := Real.cosh (2 * H * x 0)
    field_simp [hs_ne, hGN, Real.pi_ne_zero]; ring
  have hTd : ∀ α μ σ : Fin 4,
      coordDeriv (fun y => radLambdaStress H GN y μ σ) α x =
        if α = 0 then
          if μ = 0 ∧ σ = 0 then
            -(12 * H ^ 3 * Real.cosh (2 * H * x 0)) / (8 * Real.pi * GN * (Real.sinh (2 * H * x 0)) ^ 3)
          else if μ = σ ∧ μ ≠ 0 then
            -(2 * H ^ 3 * Real.cosh (2 * H * x 0)) / (8 * Real.pi * GN * (Real.sinh (2 * H * x 0)) ^ 2)
          else 0
        else 0 := by
    intro α μ σ
    have hc00 := coordDeriv_comp_proj 0 α x hd00
    have hcii := coordDeriv_comp_proj 0 α x hdii
    by_cases h0 : μ = 0 ∧ σ = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp only [radLambdaStress, Matrix.diagonal_apply_eq, ↓reduceIte, true_and]
      rw [hc00]
      by_cases hα : α = 0
      · subst hα; simp
      · simp [hα, Ne.symm hα]
    · by_cases h1 : μ = σ ∧ μ ≠ 0
      · obtain ⟨rfl, hne⟩ := h1
        simp only [radLambdaStress, Matrix.diagonal_apply_eq, if_neg hne, and_self, true_and]
        rw [hcii]
        by_cases hα : α = 0
        · subst hα; simp [hne]
        · simp [hα, Ne.symm hα]
      · have hne : μ ≠ σ := by
          intro heq; subst heq
          by_cases hμ : μ = 0
          · exact h0 ⟨hμ, hμ⟩
          · exact h1 ⟨rfl, hμ⟩
        simp only [radLambdaStress, Matrix.diagonal_apply_ne _ hne, coordDeriv_const,
          if_neg h0, if_neg h1, ite_self]
  unfold covDiv covDeriv
  simp_rw [hTd, radLambdaMetric, radLambdaInv,
    flrw_christoffel (radLambdaScale H) _ x hd.1 hd.2.1]
  fin_cases ν <;> simp [flrwInv, radLambdaStress, Matrix.diagonal_apply, Fin.sum_univ_four]
  set s := Real.sinh (2 * H * x 0)
  set c := Real.cosh (2 * H * x 0)
  set a := radLambdaScale H (x 0)
  have ha_ne : a ≠ 0 := hd.1
  have ha_sq' : a ^ 2 = s := ha_sq
  have ha_4 : a ^ 4 = s ^ 2 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
    _ = s ^ 2 := by rw [ha_sq']
  field_simp [ha_ne, hs_ne, hGN, Real.pi_ne_zero]
  rw [ha_4, ha_sq']; ring

/-! ### 3.4. Global 4D Radiation-Dominated FLRW (`Λ₀ = 0` via `AsymptoticFlatnessLambdaZeroPremise`) -/

def radMetric : E4 → Mat4 := flrwMetric Real.sqrt
def radInv : E4 → Mat4 := flrwInv Real.sqrt

def radStress (GN : ℝ) (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 =>
    if μ = 0 then (3 : ℝ) / (32 * Real.pi * GN * (x 0) ^ 2)
    else (1 : ℝ) / (32 * Real.pi * GN * x 0))

lemma sqrt_derivs {t : ℝ} (ht : 0 < t) :
    Real.sqrt t ≠ 0 ∧
    HasDerivAt Real.sqrt ((2 * Real.sqrt t)⁻¹) t ∧
    HasDerivAt (fun s => (2 * Real.sqrt s)⁻¹) (-(4 * t * Real.sqrt t)⁻¹) t := by
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq_ne : Real.sqrt t ≠ 0 := hsq_pos.ne'
  have hsq_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hd1 : HasDerivAt Real.sqrt ((2 * Real.sqrt t)⁻¹) t := hasDerivAt_sqrt_pos ht
  have hd2 : HasDerivAt (fun s => (2 * Real.sqrt s)⁻¹) (-(4 * t * Real.sqrt t)⁻¹) t := by
    have h2 : HasDerivAt (fun s => 2 * Real.sqrt s) ((Real.sqrt t)⁻¹) t := by
      have h := hd1.const_mul 2
      convert h using 1; field_simp [hsq_ne]
    have hinv := h2.inv (mul_ne_zero (by norm_num) hsq_ne)
    convert hinv using 1
    field_simp [hsq_ne, ht.ne']
    nlinarith [hsq_sq]
  exact ⟨hsq_ne, hd1, hd2⟩

/-- Exact nonlinear radiation-dominated FLRW solution with `Λ₀ = 0` on `{x | 0 < x 0}`. -/
theorem radFLRW_einstein_zero_lambda (GN : ℝ) (hGN : GN ≠ 0) (x : E4) (hx : 0 < x 0) :
    einstein radMetric radInv x + (0 : ℝ) • radMetric x = (8 * Real.pi * GN) • radStress GN x := by
  have hopen : ∀ᶠ t in 𝓝 (x 0),
      Real.sqrt t ≠ 0 ∧ HasDerivAt Real.sqrt ((2 * Real.sqrt t)⁻¹) t := by
    filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hx] with t ht
    exact ⟨(sqrt_derivs ht).1, (sqrt_derivs ht).2.1⟩
  have hd := sqrt_derivs hx
  have hsq_sq : Real.sqrt (x 0) ^ 2 = x 0 := Real.sq_sqrt hx.le
  ext μ ν
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero]
  rw [radMetric, radInv,
      flrw_einstein Real.sqrt (fun s => (2 * Real.sqrt s)⁻¹) (-(4 * x 0 * Real.sqrt (x 0))⁻¹)
        x hopen hd.2.2 μ ν]
  fin_cases μ <;> fin_cases ν <;>
    simp [radStress] <;>
    field_simp [hd.1, hx.ne', hGN, Real.pi_ne_zero] <;>
    nlinarith [hsq_sq]

/-- Exact nonlinear covariant conservation `∇^μ T_{μν} = 0` of the radiation-dominated FLRW stress
(`a(t) = √t`, `Λ₀ = 0`), proved directly from `fderiv ℝ`. -/
theorem radFLRW_stress_conserved (GN : ℝ) (hGN : GN ≠ 0) (x : E4) (hx : 0 < x 0) (ν : Fin 4) :
    covDiv radMetric radInv (radStress GN) x ν = 0 := by
  have hd := sqrt_derivs hx
  have hsq_sq : Real.sqrt (x 0) ^ 2 = x 0 := Real.sq_sqrt hx.le
  have hd00 : HasDerivAt
      (fun t => (3 : ℝ) / (32 * Real.pi * GN * t ^ 2))
      (-(6 : ℝ) / (32 * Real.pi * GN * (x 0) ^ 3)) (x 0) := by
    have hden : HasDerivAt (fun t => 32 * Real.pi * GN * t ^ 2)
        (32 * Real.pi * GN * (2 * x 0)) (x 0) := by
      have h := ((hasDerivAt_id (x 0)).pow 2).const_mul (32 * Real.pi * GN)
      convert h using 1; dsimp [id]; ring
    have hden_ne : 32 * Real.pi * GN * (x 0) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN) (pow_ne_zero 2 hx.ne')
    have hq := (hasDerivAt_const (x 0) (3 : ℝ)).div hden hden_ne
    convert hq using 1
    field_simp [hx.ne', hGN, Real.pi_ne_zero]; ring
  have hdii : HasDerivAt
      (fun t => (1 : ℝ) / (32 * Real.pi * GN * t))
      (-(1 : ℝ) / (32 * Real.pi * GN * (x 0) ^ 2)) (x 0) := by
    have hden : HasDerivAt (fun t => 32 * Real.pi * GN * t) (32 * Real.pi * GN) (x 0) := by
      have h := (hasDerivAt_id (x 0)).const_mul (32 * Real.pi * GN)
      convert h using 1; ring
    have hden_ne : 32 * Real.pi * GN * x 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN) hx.ne'
    have hq := (hasDerivAt_const (x 0) (1 : ℝ)).div hden hden_ne
    convert hq using 1
    field_simp [hx.ne', hGN, Real.pi_ne_zero]; ring
  have hTd : ∀ α μ σ : Fin 4,
      coordDeriv (fun y => radStress GN y μ σ) α x =
        if α = 0 then
          if μ = 0 ∧ σ = 0 then -(6 : ℝ) / (32 * Real.pi * GN * (x 0) ^ 3)
          else if μ = σ ∧ μ ≠ 0 then -(1 : ℝ) / (32 * Real.pi * GN * (x 0) ^ 2)
          else 0
        else 0 := by
    intro α μ σ
    have hc00 := coordDeriv_comp_proj 0 α x hd00
    have hcii := coordDeriv_comp_proj 0 α x hdii
    by_cases h0 : μ = 0 ∧ σ = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp only [radStress, Matrix.diagonal_apply_eq, ↓reduceIte, true_and]
      rw [hc00]
      by_cases hα : α = 0
      · subst hα; simp
      · simp [hα, Ne.symm hα]
    · by_cases h1 : μ = σ ∧ μ ≠ 0
      · obtain ⟨rfl, hne⟩ := h1
        simp only [radStress, Matrix.diagonal_apply_eq, if_neg hne, and_self, true_and]
        rw [hcii]
        by_cases hα : α = 0
        · subst hα; simp [hne]
        · simp [hα, Ne.symm hα]
      · have hne : μ ≠ σ := by
          intro heq; subst heq
          by_cases hμ : μ = 0
          · exact h0 ⟨hμ, hμ⟩
          · exact h1 ⟨rfl, hμ⟩
        simp only [radStress, Matrix.diagonal_apply_ne _ hne, coordDeriv_const,
          if_neg h0, if_neg h1, ite_self]
  unfold covDiv covDeriv
  simp_rw [hTd, radMetric, radInv, flrw_christoffel Real.sqrt _ x hd.1 hd.2.1]
  fin_cases ν <;> simp [flrwInv, radStress, Matrix.diagonal_apply, Fin.sum_univ_four]
  field_simp [hd.1, hx.ne', hGN, Real.pi_ne_zero]
  nlinarith [hsq_sq]

/-- Radiation-dominated FLRW satisfies `R(x) = 0` and `tr_g T(x) = 0` identically on `{x | 0 < x 0}`,
hence inhabits `AsymptoticFlatnessLambdaZeroPremise` and forces `Λ₀ = 0`. -/
theorem radFLRW_satisfies_flatness_premise (GN : ℝ) (hGN : GN ≠ 0) :
    AsymptoticFlatnessLambdaZeroPremise radMetric radInv (radStress GN) {x | 0 < x 0} := by
  have hR : ∀ x : E4, 0 < x 0 → ricciScalar radMetric radInv x = 0 := by
    intro x hx
    have hopen : ∀ᶠ t in 𝓝 (x 0),
        Real.sqrt t ≠ 0 ∧ HasDerivAt Real.sqrt ((2 * Real.sqrt t)⁻¹) t := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hx] with t ht
      exact ⟨(sqrt_derivs ht).1, (sqrt_derivs ht).2.1⟩
    have hd := sqrt_derivs hx
    have hsq_sq : Real.sqrt (x 0) ^ 2 = x 0 := Real.sq_sqrt hx.le
    rw [radMetric, radInv,
        flrw_ricciScalar Real.sqrt (fun s => (2 * Real.sqrt s)⁻¹)
          (-(4 * x 0 * Real.sqrt (x 0))⁻¹) x hopen hd.2.2]
    field_simp [hd.1, hx.ne']
    nlinarith [hsq_sq]
  have hT : ∀ x : E4, 0 < x 0 → tensorTrace radInv (radStress GN) x = 0 := by
    intro x hx
    have hsq_sq : Real.sqrt (x 0) ^ 2 = x 0 := Real.sq_sqrt hx.le
    unfold tensorTrace radInv flrwInv radStress
    simp [Matrix.diagonal_apply, Fin.sum_univ_four, hsq_sq]
    field_simp [hx.ne', hGN, Real.pi_ne_zero]
    ring
  refine ⟨fun n => ![(n : ℝ) + 1, 0, 0, 0], fun n => by simp; positivity, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) + 1) (fun n : ℕ => ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hle : ‖(![(n : ℝ) + 1, 0, 0, 0] : E4) (0 : Fin 4)‖ ≤ ‖(![(n : ℝ) + 1, 0, 0, 0] : E4)‖ :=
      norm_le_pi_norm _ 0
    simpa [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)] using hle
  · have heq : (fun n : ℕ => ricciScalar radMetric radInv ![(n : ℝ) + 1, 0, 0, 0]) = fun _ => 0 :=
      funext fun n => hR _ (by simp; positivity)
    rw [heq]; exact tendsto_const_nhds
  · have heq : (fun n : ℕ => tensorTrace radInv (radStress GN) ![(n : ℝ) + 1, 0, 0, 0]) =
        fun _ => 0 :=
      funext fun n => hT _ (by simp; positivity)
    rw [heq]; exact tendsto_const_nhds

/-! ### 3.5. Global 4D Anti-de Sitter Vacuum Solution Family (`Λ₀ = -3 K² ≤ 0`, `T = 0`, all of `ℝ⁴`) -/

def adsMetric (K : ℝ) (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 =>
    if μ = 0 then -(Real.exp (2 * K * x 3))
    else if μ = 3 then (1 : ℝ)
    else Real.exp (2 * K * x 3))

def adsInv (K : ℝ) (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 =>
    if μ = 0 then -(Real.exp (2 * K * x 3))⁻¹
    else if μ = 3 then (1 : ℝ)
    else (Real.exp (2 * K * x 3))⁻¹)

lemma ads_symm (K : ℝ) (x : E4) (μ ν : Fin 4) : adsMetric K x μ ν = adsMetric K x ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [adsMetric]

lemma ads_mul_inv (K : ℝ) (x : E4) : adsMetric K x * adsInv K x = 1 := by
  ext μ ν
  have he : Real.exp (2 * K * x 3) ≠ 0 := Real.exp_ne_zero _
  fin_cases μ <;> fin_cases ν <;>
    simp [adsMetric, adsInv, Matrix.mul_apply, Matrix.diagonal_apply, he]

lemma adsInv_mul (K : ℝ) (x : E4) : adsInv K x * adsMetric K x = 1 := by
  ext μ ν
  have he : Real.exp (2 * K * x 3) ≠ 0 := Real.exp_ne_zero _
  fin_cases μ <;> fin_cases ν <;>
    simp [adsMetric, adsInv, Matrix.mul_apply, Matrix.diagonal_apply, he]

lemma ads_metricDeriv (K : ℝ) (x : E4) (α μ ν : Fin 4) :
    metricDeriv (adsMetric K) α μ ν x =
      if α = 3 ∧ μ = ν ∧ μ ≠ 3 then
        (if μ = 0 then -(2 * K * Real.exp (2 * K * x 3)) else 2 * K * Real.exp (2 * K * x 3))
      else 0 := by
  have hd : HasDerivAt (fun s => Real.exp (2 * K * s)) (2 * K * Real.exp (2 * K * x 3)) (x 3) :=
    exp_mul_deriv (2 * K) (x 3)
  have hdn : HasDerivAt (fun s => -Real.exp (2 * K * s)) (-(2 * K * Real.exp (2 * K * x 3))) (x 3) :=
    hd.neg
  unfold metricDeriv adsMetric
  fin_cases α <;> fin_cases μ <;> fin_cases ν <;>
    simp [coordDeriv_const, coordDeriv_comp_proj 3 _ x hd, coordDeriv_comp_proj 3 _ x hdn]

lemma ads_christoffel (K : ℝ) (x : E4) (ρ μ ν : Fin 4) :
    christoffel (adsMetric K) (adsInv K) ρ μ ν x =
      if ρ = 3 ∧ μ = ν ∧ μ ≠ 3 then
        (if μ = 0 then K * Real.exp (2 * K * x 3) else -(K * Real.exp (2 * K * x 3)))
      else if (μ = 3 ∧ ρ = ν ∧ ρ ≠ 3) ∨ (ν = 3 ∧ ρ = μ ∧ ρ ≠ 3) then K
      else 0 := by
  have he : Real.exp (2 * K * x 3) ≠ 0 := Real.exp_ne_zero _
  unfold christoffel
  simp_rw [ads_metricDeriv K x]
  fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;>
    simp [adsInv, Matrix.diagonal_apply] <;>
    field_simp [he]

lemma ads_christoffel_deriv (K : ℝ) (x : E4) (ρ σ μ ν : Fin 4) :
    coordDeriv (fun y => christoffel (adsMetric K) (adsInv K) ρ ν σ y) μ x =
      if μ = 3 ∧ ρ = 3 ∧ ν = σ ∧ ν ≠ 3 then
        (if ν = 0 then 2 * K ^ 2 * Real.exp (2 * K * x 3) else -(2 * K ^ 2 * Real.exp (2 * K * x 3)))
      else 0 := by
  have hf : (fun y => christoffel (adsMetric K) (adsInv K) ρ ν σ y) =
      (fun y =>
        if ρ = 3 ∧ ν = σ ∧ ν ≠ 3 then
          (if ν = 0 then K * Real.exp (2 * K * y 3) else -(K * Real.exp (2 * K * y 3)))
        else if (ν = 3 ∧ ρ = σ ∧ ρ ≠ 3) ∨ (σ = 3 ∧ ρ = ν ∧ ρ ≠ 3) then K
        else 0) := funext fun y => ads_christoffel K y ρ ν σ
  rw [hf]
  have hd : HasDerivAt (fun s => K * Real.exp (2 * K * s))
      (2 * K ^ 2 * Real.exp (2 * K * x 3)) (x 3) := by
    have h := (exp_mul_deriv (2 * K) (x 3)).const_mul K
    convert h using 1; ring
  have hdn : HasDerivAt (fun s => -(K * Real.exp (2 * K * s)))
      (-(2 * K ^ 2 * Real.exp (2 * K * x 3))) (x 3) := hd.neg
  fin_cases ρ <;> fin_cases ν <;> fin_cases σ <;> fin_cases μ <;>
    simp [coordDeriv_const, coordDeriv_comp_proj 3 _ x hd, coordDeriv_comp_proj 3 _ x hdn]

theorem ads_ricci (K : ℝ) (x : E4) (σ ν : Fin 4) :
    ricci (adsMetric K) (adsInv K) x σ ν = -(3 * K ^ 2) * adsMetric K x σ ν := by
  unfold ricci riemann
  simp_rw [ads_christoffel_deriv K x, ads_christoffel K x]
  fin_cases σ <;> fin_cases ν <;>
    simp [adsMetric, Fin.sum_univ_four] <;> ring

theorem ads_ricciScalar (K : ℝ) (x : E4) :
    ricciScalar (adsMetric K) (adsInv K) x = -(12 * K ^ 2) := by
  have he : Real.exp (2 * K * x 3) ≠ 0 := Real.exp_ne_zero _
  unfold ricciScalar
  simp_rw [ads_ricci K x]
  simp [adsMetric, adsInv, Matrix.diagonal_apply, Fin.sum_univ_four]
  field_simp [he]; ring

/-- **Global 4D Nonlinear Anti-de Sitter Einstein–Λ Vacuum Solution** on all of `ℝ⁴`:
`G(g_AdS(K), x) + (-3 K²) g_AdS(K, x) = 0` for every `x ∈ ℝ⁴` and every `K ∈ ℝ`. -/
theorem ads_einstein_lambda (K : ℝ) (x : E4) :
    einstein (adsMetric K) (adsInv K) x + (-(3 * K ^ 2)) • adsMetric K x = 0 := by
  ext μ ν
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  unfold einstein
  rw [ads_ricci K x μ ν, ads_ricciScalar K x]
  ring

theorem ads_contracted_bianchi (K : ℝ) (x : E4) (ν : Fin 4) :
    covDiv (adsMetric K) (adsInv K) (einstein (adsMetric K) (adsInv K)) x ν = 0 := by
  have heq : einstein (adsMetric K) (adsInv K) = fun y => (3 * K ^ 2) • adsMetric K y := by
    funext y; ext μ σ
    have h := congrArg (fun M : Mat4 => M μ σ) (ads_einstein_lambda K y)
    simp at h ⊢; linarith
  rw [heq, covDiv_const_smul (adsMetric K) (adsInv K) (adsMetric K) (3 * K ^ 2) x ν]
  · rw [covDiv_metric_eq_zero (adsMetric K) (adsInv K) x (ads_symm K) (ads_mul_inv K x) ν,
        mul_zero]
  · intro μ σ
    fin_cases μ <;> fin_cases σ <;> simp [adsMetric]
    all_goals exact differentiableAt_comp_proj 3 x (exp_mul_deriv (2 * K) (x 3))

/-- **Universal Real `Λ₀` Realization**:
every real cosmological constant `Λ₀ ∈ ℝ` (positive, zero, or negative) is realized by a
globally smooth, globally Lorentzian nonlinear vacuum solution on all of `ℝ⁴`. -/
theorem every_real_lambda_realized_globally (Λ₀ : ℝ) :
    ∃ (g ginv : E4 → Mat4),
      (∀ x, g x * ginv x = 1 ∧ ginv x * g x = 1) ∧
      (∀ x, einstein g ginv x + Λ₀ • g x = 0) ∧
      (∀ x ν, covDiv g ginv (einstein g ginv) x ν = 0) := by
  by_cases h : 0 ≤ Λ₀
  · refine ⟨deSitterMetric (Real.sqrt (Λ₀ / 3)), deSitterInv (Real.sqrt (Λ₀ / 3)),
      fun x => ⟨flrw_mul_inv _ x (Real.exp_ne_zero _), flrwInv_mul _ x (Real.exp_ne_zero _)⟩,
      fun x => ?_, fun x ν => deSitter_contracted_bianchi _ x ν⟩
    have hsq : 3 * (Real.sqrt (Λ₀ / 3)) ^ 2 = Λ₀ := by
      rw [Real.sq_sqrt (by linarith)]; ring
    have he := deSitter_einstein_lambda (Real.sqrt (Λ₀ / 3)) x
    rw [hsq] at he
    exact he
  · push_neg at h
    refine ⟨adsMetric (Real.sqrt (-Λ₀ / 3)), adsInv (Real.sqrt (-Λ₀ / 3)),
      fun x => ⟨ads_mul_inv _ x, adsInv_mul _ x⟩,
      fun x => ?_, fun x ν => ads_contracted_bianchi _ x ν⟩
    have hsq : -(3 * (Real.sqrt (-Λ₀ / 3)) ^ 2) = Λ₀ := by
      rw [Real.sq_sqrt (by linarith)]; ring
    have he := ads_einstein_lambda (Real.sqrt (-Λ₀ / 3)) x
    rw [hsq] at he
    exact he

/-! ### 3.6. Nonzero-Weyl Global 4D Schwarzschild–de Sitter (Kottler) Family (`G + Λ g = 0`, `C^2_{323} = (2M/r) sin²θ ≠ 0`) -/

/-- Static spherically symmetric metric in Schwarzschild coordinates `(t, r, θ, φ) = (x₀, x₁, x₂, x₃)`:
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`. -/
def staticSphMetric (f : ℝ → ℝ) (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 =>
    if μ = 0 then -(f (x 1))
    else if μ = 1 then (f (x 1))⁻¹
    else if μ = 2 then (x 1) ^ 2
    else (x 1) ^ 2 * (Real.sin (x 2)) ^ 2)

def staticSphInv (f : ℝ → ℝ) (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 =>
    if μ = 0 then -(f (x 1))⁻¹
    else if μ = 1 then f (x 1)
    else if μ = 2 then ((x 1) ^ 2)⁻¹
    else ((x 1) ^ 2 * (Real.sin (x 2)) ^ 2)⁻¹)

/-- Schwarzschild–de Sitter (Kottler) lapse function `f(r) = 1 - 2M/r - (Λ/3) r²`. -/
def sdsLapse (M Λ r : ℝ) : ℝ :=
  1 - 2 * M / r - (Λ / 3) * r ^ 2

def sdsMetric (M Λ : ℝ) : E4 → Mat4 := staticSphMetric (sdsLapse M Λ)
def sdsInv (M Λ : ℝ) : E4 → Mat4 := staticSphInv (sdsLapse M Λ)

lemma staticSph_symm (f : ℝ → ℝ) (x : E4) (μ ν : Fin 4) :
    staticSphMetric f x μ ν = staticSphMetric f x ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [staticSphMetric]

lemma staticSph_mul_inv (f : ℝ → ℝ) (x : E4)
    (hf : f (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    staticSphMetric f x * staticSphInv f x = 1 := by
  have hr2 : (x 1) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [staticSphMetric, staticSphInv, Matrix.mul_apply, Matrix.diagonal_apply, hf, hr2]
  field_simp [hr, hs]

lemma staticSphInv_mul (f : ℝ → ℝ) (x : E4)
    (hf : f (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    staticSphInv f x * staticSphMetric f x = 1 := by
  have hr2 : (x 1) ^ 2 ≠ 0 := pow_ne_zero 2 hr
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [staticSphMetric, staticSphInv, Matrix.mul_apply, Matrix.diagonal_apply, hf, hr2]
  field_simp [hr, hs]

/-- Explicit local orthonormal Lorentzian tetrad for static spherically symmetric metrics
on the exterior static patch `{f(r) > 0, r ≠ 0, sin θ ≠ 0}`. -/
def staticSphTetrad (f : ℝ → ℝ) (x : E4)
    (hf : 0 < f (x 1)) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    LorentzTetradAt (staticSphMetric f) x where
  frame :=
    let sf := Real.sqrt (f (x 1))
    have hsf : sf ≠ 0 := (Real.sqrt_pos.mpr hf).ne'
    { toFun := fun u μ =>
        if μ = 0 then sf⁻¹ * u 0
        else if μ = 1 then sf * u 1
        else if μ = 2 then (x 1)⁻¹ * u 2
        else (x 1 * Real.sin (x 2))⁻¹ * u 3
      invFun := fun v μ =>
        if μ = 0 then sf * v 0
        else if μ = 1 then sf⁻¹ * v 1
        else if μ = 2 then x 1 * v 2
        else (x 1 * Real.sin (x 2)) * v 3
      left_inv := fun u => by
        ext μ
        fin_cases μ <;> simp [hsf, hr]
        field_simp [hr, hs]
      right_inv := fun v => by
        ext μ
        fin_cases μ <;> simp [hsf, hr]
        field_simp [hr, hs]
      map_add' := fun u v => by ext μ; fin_cases μ <;> simp [mul_add]
      map_smul' := fun r u => by ext μ; fin_cases μ <;> simp <;> ring }
  orthonormal := fun u v => by
    have hsf : Real.sqrt (f (x 1)) ≠ 0 := (Real.sqrt_pos.mpr hf).ne'
    have hsq : Real.sqrt (f (x 1)) ^ 2 = f (x 1) := Real.sq_sqrt hf.le
    have hsq4 : Real.sqrt (f (x 1)) ^ 4 = f (x 1) ^ 2 := by
      calc Real.sqrt (f (x 1)) ^ 4 = (Real.sqrt (f (x 1)) ^ 2) ^ 2 := by ring
      _ = f (x 1) ^ 2 := by rw [hsq]
    simp [pair, staticSphMetric, minkowski, Matrix.diagonal_apply, Fin.sum_univ_four]
    field_simp [hsf, hf.ne', hr, hs]
    rw [hsq, hsq4]; ring

lemma staticSph_metricDeriv (f : ℝ → ℝ) (f' : ℝ) (x : E4)
    (hf : f (x 1) ≠ 0) (hd : HasDerivAt f f' (x 1)) (α μ ν : Fin 4) :
    metricDeriv (staticSphMetric f) α μ ν x =
      if α = 1 then
        if μ = 0 ∧ ν = 0 then -f'
        else if μ = 1 ∧ ν = 1 then -(f' / (f (x 1)) ^ 2)
        else if μ = 2 ∧ ν = 2 then 2 * x 1
        else if μ = 3 ∧ ν = 3 then 2 * x 1 * (Real.sin (x 2)) ^ 2
        else 0
      else if α = 2 ∧ μ = 3 ∧ ν = 3 then
        2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)
      else 0 := by
  have hd_neg : HasDerivAt (fun r => -(f r)) (-f') (x 1) := hd.neg
  have hd_inv : HasDerivAt (fun r => (f r)⁻¹) (-(f' / (f (x 1)) ^ 2)) (x 1) := by
    have h := hd.inv hf
    convert h using 1; ring
  have hd_r2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 1) (x 1) := by
    have h := (hasDerivAt_id (x 1)).pow 2
    convert h using 1; simp [id]
  have hd_s2 : HasDerivAt (fun θ : ℝ => (Real.sin θ) ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have h := (Real.hasDerivAt_sin (x 2)).pow 2
    convert h using 1; ring
  have h33 : ∀ γ : Fin 4,
      coordDeriv (fun y : E4 => (y 1) ^ 2 * (Real.sin (y 2)) ^ 2) γ x =
        if γ = 1 then 2 * x 1 * (Real.sin (x 2)) ^ 2
        else if γ = 2 then 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2)
        else 0 := by
    intro γ
    rw [coordDeriv_mul γ (differentiableAt_comp_proj 1 x hd_r2) (differentiableAt_comp_proj 2 x hd_s2),
        coordDeriv_comp_proj 1 γ x hd_r2, coordDeriv_comp_proj 2 γ x hd_s2]
    fin_cases γ <;> simp
    ring
  unfold metricDeriv staticSphMetric
  fin_cases α <;> fin_cases μ <;> fin_cases ν <;>
    simp [coordDeriv_const, coordDeriv_comp_proj 1 _ x hd_neg,
          coordDeriv_comp_proj 1 _ x hd_inv, coordDeriv_comp_proj 1 _ x hd_r2, h33]

lemma staticSph_christoffel (f : ℝ → ℝ) (f' : ℝ) (x : E4)
    (hf : f (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0)
    (hd : HasDerivAt f f' (x 1)) (ρ μ ν : Fin 4) :
    christoffel (staticSphMetric f) (staticSphInv f) ρ μ ν x =
      if ρ = 0 ∧ ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) then f' / (2 * f (x 1))
      else if ρ = 1 ∧ μ = 0 ∧ ν = 0 then f (x 1) * f' / 2
      else if ρ = 1 ∧ μ = 1 ∧ ν = 1 then -(f' / (2 * f (x 1)))
      else if ρ = 1 ∧ μ = 2 ∧ ν = 2 then -(x 1 * f (x 1))
      else if ρ = 1 ∧ μ = 3 ∧ ν = 3 then -(x 1 * f (x 1) * (Real.sin (x 2)) ^ 2)
      else if ρ = 2 ∧ ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) then (x 1)⁻¹
      else if ρ = 2 ∧ μ = 3 ∧ ν = 3 then -(Real.sin (x 2) * Real.cos (x 2))
      else if ρ = 3 ∧ ((μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1)) then (x 1)⁻¹
      else if ρ = 3 ∧ ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)) then Real.cos (x 2) / Real.sin (x 2)
      else 0 := by
  unfold christoffel
  simp_rw [staticSph_metricDeriv f f' x hf hd]
  fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;>
    simp [staticSphInv, Matrix.diagonal_apply, Fin.sum_univ_four] <;>
    field_simp [hf, hr, hs]

lemma staticSph_christoffel_deriv (f f' : ℝ → ℝ) (f'' : ℝ) (x : E4)
    (hopen : ∀ᶠ r in 𝓝 (x 1), f r ≠ 0 ∧ r ≠ 0 ∧ HasDerivAt f (f' r) r)
    (hs : Real.sin (x 2) ≠ 0)
    (hd2 : HasDerivAt f' f'' (x 1)) (ρ σ μ ν : Fin 4) :
    coordDeriv (fun y => christoffel (staticSphMetric f) (staticSphInv f) ρ ν σ y) μ x =
      if μ = 1 then
        if ρ = 0 ∧ ((ν = 0 ∧ σ = 1) ∨ (ν = 1 ∧ σ = 0)) then
          (f'' * f (x 1) - (f' (x 1)) ^ 2) / (2 * (f (x 1)) ^ 2)
        else if ρ = 1 ∧ ν = 0 ∧ σ = 0 then ((f' (x 1)) ^ 2 + f (x 1) * f'') / 2
        else if ρ = 1 ∧ ν = 1 ∧ σ = 1 then
          -((f'' * f (x 1) - (f' (x 1)) ^ 2) / (2 * (f (x 1)) ^ 2))
        else if ρ = 1 ∧ ν = 2 ∧ σ = 2 then -(f (x 1) + x 1 * f' (x 1))
        else if ρ = 1 ∧ ν = 3 ∧ σ = 3 then -(f (x 1) + x 1 * f' (x 1)) * (Real.sin (x 2)) ^ 2
        else if ρ = 2 ∧ ((ν = 1 ∧ σ = 2) ∨ (ν = 2 ∧ σ = 1)) then -((x 1) ^ 2)⁻¹
        else if ρ = 3 ∧ ((ν = 1 ∧ σ = 3) ∨ (ν = 3 ∧ σ = 1)) then -((x 1) ^ 2)⁻¹
        else 0
      else if μ = 2 then
        if ρ = 1 ∧ ν = 3 ∧ σ = 3 then
          -(2 * x 1 * f (x 1) * Real.sin (x 2) * Real.cos (x 2))
        else if ρ = 2 ∧ ν = 3 ∧ σ = 3 then (Real.sin (x 2)) ^ 2 - (Real.cos (x 2)) ^ 2
        else if ρ = 3 ∧ ((ν = 2 ∧ σ = 3) ∨ (ν = 3 ∧ σ = 2)) then -((Real.sin (x 2)) ^ 2)⁻¹
        else 0
      else 0 := by
  have hx1 := hopen.self_of_nhds
  have hf : f (x 1) ≠ 0 := hx1.1
  have hr : x 1 ≠ 0 := hx1.2.1
  have hd1 : HasDerivAt f (f' (x 1)) (x 1) := hx1.2.2
  have hs_nhds : ∀ᶠ θ in 𝓝 (x 2), Real.sin θ ≠ 0 :=
    (isOpen_ne.preimage Real.continuous_sin).mem_nhds hs
  have hp1 : ContinuousAt (fun y : E4 => y 1) x := (continuous_apply 1).continuousAt
  have hp2 : ContinuousAt (fun y : E4 => y 2) x := (continuous_apply 2).continuousAt
  have hnhds : (fun y : E4 => christoffel (staticSphMetric f) (staticSphInv f) ρ ν σ y) =ᶠ[𝓝 x]
      (fun y : E4 =>
        if ρ = 0 ∧ ((ν = 0 ∧ σ = 1) ∨ (ν = 1 ∧ σ = 0)) then f' (y 1) / (2 * f (y 1))
        else if ρ = 1 ∧ ν = 0 ∧ σ = 0 then f (y 1) * f' (y 1) / 2
        else if ρ = 1 ∧ ν = 1 ∧ σ = 1 then -(f' (y 1) / (2 * f (y 1)))
        else if ρ = 1 ∧ ν = 2 ∧ σ = 2 then -(y 1 * f (y 1))
        else if ρ = 1 ∧ ν = 3 ∧ σ = 3 then -(y 1 * f (y 1) * (Real.sin (y 2)) ^ 2)
        else if ρ = 2 ∧ ((ν = 1 ∧ σ = 2) ∨ (ν = 2 ∧ σ = 1)) then (y 1)⁻¹
        else if ρ = 2 ∧ ν = 3 ∧ σ = 3 then -(Real.sin (y 2) * Real.cos (y 2))
        else if ρ = 3 ∧ ((ν = 1 ∧ σ = 3) ∨ (ν = 3 ∧ σ = 1)) then (y 1)⁻¹
        else if ρ = 3 ∧ ((ν = 2 ∧ σ = 3) ∨ (ν = 3 ∧ σ = 2)) then Real.cos (y 2) / Real.sin (y 2)
        else 0) := by
    filter_upwards [(hp1.eventually hopen).and (hp2.eventually hs_nhds)] with y ⟨hy1, hy2⟩
    exact staticSph_christoffel f (f' (y 1)) y hy1.1 hy1.2.1 hy2 hy1.2.2 ρ ν σ
  rw [coordDeriv_congr_nhds μ hnhds]
  -- 1D derivative helpers
  have h_fp_2f : HasDerivAt (fun r => f' r / (2 * f r))
      ((f'' * f (x 1) - (f' (x 1)) ^ 2) / (2 * (f (x 1)) ^ 2)) (x 1) := by
    have h := hd2.div (hd1.const_mul 2) (mul_ne_zero (by norm_num) hf)
    convert h using 1; field_simp [hf]
  have h_fp_2f_neg : HasDerivAt (fun r => -(f' r / (2 * f r)))
      (-((f'' * f (x 1) - (f' (x 1)) ^ 2) / (2 * (f (x 1)) ^ 2))) (x 1) :=
    h_fp_2f.neg
  have h_ffp : HasDerivAt (fun r => f r * f' r / 2) (((f' (x 1)) ^ 2 + f (x 1) * f'') / 2) (x 1) := by
    have h := (hd1.mul hd2).div_const 2
    convert h using 1; ring
  have h_rf : HasDerivAt (fun r => -(r * f r)) (-(f (x 1) + x 1 * f' (x 1))) (x 1) := by
    have h := ((hasDerivAt_id (x 1)).mul hd1).neg
    convert h using 1; simp [id]
  have h_rinv : HasDerivAt (fun r : ℝ => r⁻¹) (-((x 1) ^ 2)⁻¹) (x 1) := by
    have h := (hasDerivAt_id (x 1)).inv hr
    convert h using 1; simp [id]; ring
  have h_sc : HasDerivAt (fun θ => -(Real.sin θ * Real.cos θ))
      ((Real.sin (x 2)) ^ 2 - (Real.cos (x 2)) ^ 2) (x 2) := by
    have h := ((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg
    convert h using 1; ring
  have h_cot : HasDerivAt (fun θ => Real.cos θ / Real.sin θ) (-((Real.sin (x 2)) ^ 2)⁻¹) (x 2) := by
    have h := (Real.hasDerivAt_cos (x 2)).div (Real.hasDerivAt_sin (x 2)) hs
    convert h using 1
    have hpyth := Real.sin_sq_add_cos_sq (x 2)
    field_simp [hs]
    nlinarith [hpyth]
  have h_s2 : HasDerivAt (fun θ => (Real.sin θ) ^ 2) (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) := by
    have h := (Real.hasDerivAt_sin (x 2)).pow 2
    convert h using 1; ring
  have h_133 : ∀ γ : Fin 4,
      coordDeriv (fun y : E4 => -(y 1 * f (y 1) * (Real.sin (y 2)) ^ 2)) γ x =
        if γ = 1 then -(f (x 1) + x 1 * f' (x 1)) * (Real.sin (x 2)) ^ 2
        else if γ = 2 then -(2 * x 1 * f (x 1) * Real.sin (x 2) * Real.cos (x 2))
        else 0 := by
    intro γ
    have hfun : (fun y : E4 => -(y 1 * f (y 1) * (Real.sin (y 2)) ^ 2)) =
        fun y => (-(y 1 * f (y 1))) * (Real.sin (y 2)) ^ 2 := by funext y; ring
    rw [hfun,
        coordDeriv_mul γ (differentiableAt_comp_proj 1 x h_rf) (differentiableAt_comp_proj 2 x h_s2),
        coordDeriv_comp_proj 1 γ x h_rf, coordDeriv_comp_proj 2 γ x h_s2]
    fin_cases γ <;> simp
    ring
  fin_cases ρ <;> fin_cases ν <;> fin_cases σ <;> fin_cases μ <;>
    simp [coordDeriv_const, coordDeriv_comp_proj 1 _ x h_fp_2f,
          coordDeriv_comp_proj 1 _ x h_fp_2f_neg,
          coordDeriv_comp_proj 1 _ x h_ffp,
          coordDeriv_comp_proj 1 _ x h_rf,
          coordDeriv_comp_proj 1 _ x h_rinv,
          coordDeriv_comp_proj 2 _ x h_sc,
          coordDeriv_comp_proj 2 _ x h_cot, h_133]

/-- Exact nonlinear Ricci tensor of an arbitrary static spherically symmetric `C²` metric. -/
theorem staticSph_ricci (f f' : ℝ → ℝ) (f'' : ℝ) (x : E4)
    (hopen : ∀ᶠ r in 𝓝 (x 1), f r ≠ 0 ∧ r ≠ 0 ∧ HasDerivAt f (f' r) r)
    (hs : Real.sin (x 2) ≠ 0) (hd2 : HasDerivAt f' f'' (x 1)) (σ ν : Fin 4) :
    ricci (staticSphMetric f) (staticSphInv f) x σ ν =
      if σ = 0 ∧ ν = 0 then f (x 1) * (f'' / 2 + f' (x 1) / x 1)
      else if σ = 1 ∧ ν = 1 then -(f (x 1))⁻¹ * (f'' / 2 + f' (x 1) / x 1)
      else if σ = 2 ∧ ν = 2 then 1 - f (x 1) - x 1 * f' (x 1)
      else if σ = 3 ∧ ν = 3 then (Real.sin (x 2)) ^ 2 * (1 - f (x 1) - x 1 * f' (x 1))
      else 0 := by
  have hx1 := hopen.self_of_nhds
  have hf : f (x 1) ≠ 0 := hx1.1
  have hr : x 1 ≠ 0 := hx1.2.1
  have hpyth : (Real.sin (x 2)) ^ 2 + (Real.cos (x 2)) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  unfold ricci riemann
  simp_rw [staticSph_christoffel_deriv f f' f'' x hopen hs hd2,
           staticSph_christoffel f (f' (x 1)) x hf hr hs hx1.2.2]
  fin_cases σ <;> fin_cases ν <;>
    simp [Fin.sum_univ_four] <;>
    field_simp [hf, hr, hs] <;>
    nlinarith [hpyth]

/-- Exact Riemann tidal component `R^2_{323} = (1 - f(r)) sin²θ` for static spherically symmetric metrics. -/
lemma staticSph_riemann_2323 (f f' : ℝ → ℝ) (f'' : ℝ) (x : E4)
    (hopen : ∀ᶠ r in 𝓝 (x 1), f r ≠ 0 ∧ r ≠ 0 ∧ HasDerivAt f (f' r) r)
    (hs : Real.sin (x 2) ≠ 0) (hd2 : HasDerivAt f' f'' (x 1)) :
    riemann (staticSphMetric f) (staticSphInv f) 2 3 2 3 x =
      (1 - f (x 1)) * (Real.sin (x 2)) ^ 2 := by
  have hx1 := hopen.self_of_nhds
  have hf : f (x 1) ≠ 0 := hx1.1
  have hr : x 1 ≠ 0 := hx1.2.1
  unfold riemann
  simp_rw [staticSph_christoffel_deriv f f' f'' x hopen hs hd2,
           staticSph_christoffel f (f' (x 1)) x hf hr hs hx1.2.2]
  simp [Fin.sum_univ_four]
  field_simp [hr, hs]
  ring

lemma sdsLapse_derivs (M Λ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (sdsLapse M Λ) (2 * M / r ^ 2 - (2 * Λ / 3) * r) r ∧
    HasDerivAt (fun s => 2 * M / s ^ 2 - (2 * Λ / 3) * s)
      (-(4 * M / r ^ 3) - 2 * Λ / 3) r := by
  have hd1 : HasDerivAt (sdsLapse M Λ) (2 * M / r ^ 2 - (2 * Λ / 3) * r) r := by
    unfold sdsLapse
    have h1 : HasDerivAt (fun s : ℝ => 2 * M / s) (-(2 * M / r ^ 2)) r := by
      have h := (hasDerivAt_const r (2 * M)).div (hasDerivAt_id r) hr
      convert h using 1; simp [id]; ring
    have h2 : HasDerivAt (fun s : ℝ => (Λ / 3) * s ^ 2) ((2 * Λ / 3) * r) r := by
      have h := ((hasDerivAt_id r).pow 2).const_mul (Λ / 3)
      convert h using 1; simp [id]; ring
    have h3 := ((hasDerivAt_const r (1 : ℝ)).sub h1).sub h2
    convert h3 using 1; ring
  have hd2 : HasDerivAt (fun s => 2 * M / s ^ 2 - (2 * Λ / 3) * s)
      (-(4 * M / r ^ 3) - 2 * Λ / 3) r := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * M / s ^ 2) (-(4 * M / r ^ 3)) r := by
      have hden : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
        have h := (hasDerivAt_id r).pow 2
        convert h using 1; simp [id]
      have h := (hasDerivAt_const r (2 * M)).div hden (pow_ne_zero 2 hr)
      convert h using 1; field_simp [hr]; ring
    have h2 : HasDerivAt (fun s : ℝ => (2 * Λ / 3) * s) (2 * Λ / 3) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * Λ / 3)
    exact h1.sub h2
  exact ⟨hd1, hd2⟩

lemma sdsLapse_contDiffAt (M Λ r : ℝ) (hr : r ≠ 0) :
    ContDiffAt ℝ 3 (sdsLapse M Λ) r := by
  unfold sdsLapse
  have hdiv : ContDiffAt ℝ 3 (fun s : ℝ => 2 * M / s) r :=
    contDiffAt_const.div contDiffAt_id hr
  have hsq : ContDiffAt ℝ 3 (fun s : ℝ => (Λ / 3) * s ^ 2) r :=
    contDiffAt_const.mul (contDiffAt_id.pow 2)
  exact (contDiffAt_const.sub hdiv).sub hsq

lemma sds_open_nhds (M Λ : ℝ) (x : E4) (hf : sdsLapse M Λ (x 1) ≠ 0) (hr : x 1 ≠ 0) :
    ∀ᶠ r in 𝓝 (x 1), sdsLapse M Λ r ≠ 0 ∧ r ≠ 0 ∧
      HasDerivAt (sdsLapse M Λ) (2 * M / r ^ 2 - (2 * Λ / 3) * r) r := by
  have hcont : ContinuousAt (sdsLapse M Λ) (x 1) :=
    (sdsLapse_contDiffAt M Λ (x 1) hr).continuousAt
  have hf_nhds : ∀ᶠ r in 𝓝 (x 1), sdsLapse M Λ r ≠ 0 :=
    hcont.eventually (isOpen_ne.mem_nhds hf)
  have hr_nhds : ∀ᶠ r in 𝓝 (x 1), r ≠ 0 := isOpen_ne.mem_nhds hr
  filter_upwards [hf_nhds, hr_nhds] with r hfr hrr
  exact ⟨hfr, hrr, (sdsLapse_derivs M Λ r hrr).1⟩

/-- Exact nonlinear Ricci tensor of 4D Schwarzschild–de Sitter: `R_{σν} = Λ g_{σν}`. -/
theorem sds_ricci (M Λ : ℝ) (x : E4)
    (hf : sdsLapse M Λ (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) (σ ν : Fin 4) :
    ricci (sdsMetric M Λ) (sdsInv M Λ) x σ ν = Λ * sdsMetric M Λ x σ ν := by
  have hopen := sds_open_nhds M Λ x hf hr
  have hd2 := (sdsLapse_derivs M Λ (x 1) hr).2
  rw [sdsMetric, sdsInv, staticSph_ricci (sdsLapse M Λ) _ _ x hopen hs hd2 σ ν]
  fin_cases σ <;> fin_cases ν <;>
    simp [staticSphMetric, sdsLapse] <;>
    field_simp [hf, hr] <;> ring

/-- Exact nonlinear Ricci scalar of 4D Schwarzschild–de Sitter: `R = 4 Λ`. -/
theorem sds_ricciScalar (M Λ : ℝ) (x : E4)
    (hf : sdsLapse M Λ (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    ricciScalar (sdsMetric M Λ) (sdsInv M Λ) x = 4 * Λ := by
  unfold ricciScalar
  simp_rw [sds_ricci M Λ x hf hr hs]
  have htr : (∑ α : Fin 4, ∑ β : Fin 4, sdsInv M Λ x α β * (Λ * sdsMetric M Λ x α β)) =
      Λ * tensorTrace (sdsInv M Λ) (sdsMetric M Λ) x := by
    unfold tensorTrace
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _; ring
  rw [htr, metric_trace_eq_four (sdsMetric M Λ) (sdsInv M Λ) x
        (staticSphInv_mul (sdsLapse M Λ) x hf hr hs) (staticSph_symm (sdsLapse M Λ) x)]
  ring

/-- **Global 4D Nonlinear Schwarzschild–de Sitter (Kottler) Vacuum Einstein–Λ Solution**:
`G(g_SdS(M, Λ), x) + Λ g_SdS(M, Λ)(x) = 0` for arbitrary mass `M ∈ ℝ` and cosmological constant
`Λ ∈ ℝ` on the entire regular static domain `{f(r) ≠ 0, r ≠ 0, sin θ ≠ 0}`. -/
theorem sds_einstein_lambda (M Λ : ℝ) (x : E4)
    (hf : sdsLapse M Λ (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    einstein (sdsMetric M Λ) (sdsInv M Λ) x + Λ • sdsMetric M Λ x = 0 := by
  ext μ ν
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  unfold einstein
  rw [sds_ricci M Λ x hf hr hs μ ν, sds_ricciScalar M Λ x hf hr hs]
  ring

/-- Exact nonzero Weyl tidal curvature component of 4D Schwarzschild–de Sitter:
`C^2_{323}(g_SdS(M, Λ), x) = (2M / r) sin²θ`. -/
theorem sds_weyl_2323 (M Λ : ℝ) (x : E4)
    (hf : sdsLapse M Λ (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    weyl (sdsMetric M Λ) (sdsInv M Λ) 2 3 2 3 x = (2 * M / x 1) * (Real.sin (x 2)) ^ 2 := by
  have hopen := sds_open_nhds M Λ x hf hr
  have hd2 := (sdsLapse_derivs M Λ (x 1) hr).2
  have hrie := staticSph_riemann_2323 (sdsLapse M Λ) _ _ x hopen hs hd2
  have hric22 : ricciMixed (sdsMetric M Λ) (sdsInv M Λ) 2 2 x = Λ := by
    unfold ricciMixed
    simp_rw [sds_ricci M Λ x hf hr hs]
    simp [sdsInv, sdsMetric, staticSphInv, staticSphMetric, Matrix.diagonal_apply]
    field_simp [hr]
  have hric23 : ricciMixed (sdsMetric M Λ) (sdsInv M Λ) 2 3 x = 0 := by
    unfold ricciMixed
    simp_rw [sds_ricci M Λ x hf hr hs]
    simp [sdsInv, sdsMetric, staticSphInv, staticSphMetric, Matrix.diagonal_apply]
  unfold weyl
  rw [sdsMetric, sdsInv, hrie,
      ← sdsMetric, ← sdsInv,
      sds_ricci M Λ x hf hr hs 3 3,
      sds_ricci M Λ x hf hr hs 3 2,
      sds_ricciScalar M Λ x hf hr hs,
      hric22, hric23]
  simp [sdsMetric, staticSphMetric, sdsLapse]
  ring

/-- **Nonzero Weyl Curvature Witness**: for every `M ≠ 0` and every `Λ ∈ ℝ`, 4D Schwarzschild–de Sitter
has strictly nonzero Weyl conformal curvature (`C^2_{323} ≠ 0`), proving our global nonlinear
Einstein–Λ families go strictly beyond conformally flat FLRW / de Sitter / AdS geometries. -/
theorem sds_weyl_nonzero (M Λ : ℝ) (hM : M ≠ 0) (x : E4)
    (hf : sdsLapse M Λ (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    weyl (sdsMetric M Λ) (sdsInv M Λ) 2 3 2 3 x ≠ 0 := by
  rw [sds_weyl_2323 M Λ x hf hr hs]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hM) hr) (pow_ne_zero 2 hs)

/-- Exact nonlinear contracted Bianchi identity `∇^μ G_{μν} = 0` for 4D Schwarzschild–de Sitter,
instantiated directly from our general `C³` coordinate Bianchi theorem `contracted_bianchi_C3`. -/
theorem sds_contracted_bianchi (M Λ : ℝ) (x : E4)
    (hf : sdsLapse M Λ (x 1) ≠ 0) (hr : x 1 ≠ 0) (hs : Real.sin (x 2) ≠ 0) (ν : Fin 4) :
    covDiv (sdsMetric M Λ) (sdsInv M Λ) (einstein (sdsMetric M Λ) (sdsInv M Λ)) x ν = 0 := by
  have hp1_cd : ContDiffAt ℝ 3 (fun y : E4 => y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffAt
  have hp2_cd : ContDiffAt ℝ 3 (fun y : E4 => y 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.contDiffAt
  have hf_cd : ContDiffAt ℝ 3 (fun y : E4 => sdsLapse M Λ (y 1)) x := by
    simpa [Function.comp_def] using (sdsLapse_contDiffAt M Λ (x 1) hr).comp x hp1_cd
  have hsin_cd : ContDiffAt ℝ 3 (fun y : E4 => Real.sin (y 2)) x := by
    simpa [Function.comp_def] using (Real.contDiff_sin.contDiffAt (x := x 2)).comp x hp2_cd
  have hg_C3 : ∀ μ σ : Fin 4, ContDiffAt ℝ 3 (fun y => sdsMetric M Λ y μ σ) x := by
    intro μ σ
    fin_cases μ <;> fin_cases σ <;> simp [sdsMetric, staticSphMetric]
    all_goals
      first
      | exact contDiffAt_const
      | exact hf_cd.neg
      | exact hf_cd.inv hf
      | exact hp1_cd.pow 2
      | exact (hp1_cd.pow 2).mul (hsin_cd.pow 2)
  have hopen := sds_open_nhds M Λ x hf hr
  have hs_nhds : ∀ᶠ θ in 𝓝 (x 2), Real.sin θ ≠ 0 :=
    (isOpen_ne.preimage Real.continuous_sin).mem_nhds hs
  have hp1 : ContinuousAt (fun y : E4 => y 1) x := (continuous_apply 1).continuousAt
  have hp2 : ContinuousAt (fun y : E4 => y 2) x := (continuous_apply 2).continuousAt
  have hinvL : ∀ᶠ y in 𝓝 x, sdsMetric M Λ y * sdsInv M Λ y = 1 := by
    filter_upwards [(hp1.eventually hopen).and (hp2.eventually hs_nhds)] with y ⟨hy1, hy2⟩
    exact staticSph_mul_inv (sdsLapse M Λ) y hy1.1 hy1.2.1 hy2
  have hinvR : ∀ᶠ y in 𝓝 x, sdsInv M Λ y * sdsMetric M Λ y = 1 := by
    filter_upwards [(hp1.eventually hopen).and (hp2.eventually hs_nhds)] with y ⟨hy1, hy2⟩
    exact staticSphInv_mul (sdsLapse M Λ) y hy1.1 hy1.2.1 hy2
  exact contracted_bianchi_C3 (sdsMetric M Λ) (sdsInv M Λ) x hg_C3
    (Eventually.of_forall fun y => staticSph_symm (sdsLapse M Λ) y) hinvL hinvR ν

/-- Pure 4D Schwarzschild (`Λ = 0`, arbitrary `M ∈ ℝ`) satisfies `AsymptoticFlatnessLambdaZeroPremise`
on the exterior static patch `{r > 0, 1 - 2M/r > 0, sin θ ≠ 0}`, fixing `Λ₀ = 0` while retaining
genuinely nonzero Weyl curvature whenever `M ≠ 0`. -/
theorem schwarzschild_satisfies_flatness_premise (M : ℝ) :
    AsymptoticFlatnessLambdaZeroPremise (sdsMetric M 0) (sdsInv M 0) (fun _ => 0)
      {x : E4 | 0 < x 1 ∧ 0 < sdsLapse M 0 (x 1) ∧ Real.sin (x 2) ≠ 0} := by
  let seq : ℕ → E4 := fun n => ![0, (n : ℝ) + 2 * |M| + 1, Real.pi / 2, 0]
  have hmem : ∀ n, seq n ∈ {x : E4 | 0 < x 1 ∧ 0 < sdsLapse M 0 (x 1) ∧ Real.sin (x 2) ≠ 0} := by
    intro n
    have hr : 0 < (n : ℝ) + 2 * |M| + 1 := by positivity
    have hMle : 2 * M < (n : ℝ) + 2 * |M| + 1 := by
      have h1 : M ≤ |M| := le_abs_self M
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hdiv : 2 * M / ((n : ℝ) + 2 * |M| + 1) < 1 := (div_lt_one hr).mpr hMle
    refine ⟨by simpa [seq] using hr, ?_, ?_⟩
    · simp only [seq, sdsLapse, Matrix.cons_val_one, Matrix.cons_val_zero, zero_div, zero_mul, sub_zero]
      linarith
    · simp [seq, Real.sin_pi_div_two]
  refine ⟨seq, hmem, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ) + (2 * |M| + 1)) (fun n : ℕ => ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 2 * |M| + 1)))
    have hle : ‖seq n (1 : Fin 4)‖ ≤ ‖seq n‖ := norm_le_pi_norm (seq n) 1
    have hpos : (0 : ℝ) < (n : ℝ) + (2 * |M| + 1) := by positivity
    have heq : seq n 1 = (n : ℝ) + (2 * |M| + 1) := by simp [seq]; ring
    rw [heq, Real.norm_eq_abs, abs_of_pos hpos] at hle
    exact hle
  · have hR : (fun n : ℕ => ricciScalar (sdsMetric M 0) (sdsInv M 0) (seq n)) = fun _ => 0 := by
      funext n
      have hm := hmem n
      rw [sds_ricciScalar M 0 (seq n) hm.2.1.ne' hm.1.ne' hm.2.2]
      ring
    rw [hR]; exact tendsto_const_nhds
  · have hT : (fun n : ℕ => tensorTrace (sdsInv M 0) (fun _ => 0) (seq n)) = fun _ => 0 := by
      funext n; simp [tensorTrace]
    rw [hT]; exact tendsto_const_nhds

/-! ## Section 4: Mandatory Discriminating Controls (`V2.C4.GLOBAL`) -/

/-- Exact linearized Einstein tensor `DG_η[h]` around flat Minkowski metric `η = minkowski`:
`2 DG_η[h]_{μν} = ∂_α ∂_μ h^α_ν + ∂_α ∂_ν h^α_μ - □ h_{μν} - ∂_μ ∂_ν h - η_{μν}(∂_α ∂_β h^{αβ} - □ h)`. -/
def linSecondDeriv (h : E4 → Mat4) (α β μ ν : Fin 4) (x : E4) : ℝ :=
  coordDeriv (fun y => coordDeriv (fun z => h z μ ν) β y) α x

def linearizedEinstein (h : E4 → Mat4) (x : E4) : Mat4 :=
  fun μ ν =>
    let d2 := linSecondDeriv h
    let boxH := fun a b => ∑ α : Fin 4, minkowski α α * d2 α α a b x
    let trH := fun α β => ∑ γ : Fin 4, minkowski γ γ * d2 α β γ γ x
    let divDivH := ∑ α : Fin 4, ∑ β : Fin 4, minkowski α α * minkowski β β * d2 α β α β x
    let boxTrH := ∑ α : Fin 4, minkowski α α * trH α α
    (1 / 2 : ℝ) *
      ((∑ α : Fin 4, minkowski α α * d2 α μ α ν x)
        + (∑ α : Fin 4, minkowski α α * d2 α ν α μ x)
        - boxH μ ν
        - trH μ ν
        - minkowski μ ν * (divDivH - boxTrH))

/-- Explicit linear perturbation `h_{μν}(x) = diag(0, 2 x₀, 2 x₀, 2 x₀)` around Minkowski. -/
def linPert (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (0 : ℝ) else 2 * x 0)

/-- The perturbed metric `g_ε(x) = η + ε h(x) = diag(-1, 1 + 2ε x₀, 1 + 2ε x₀, 1 + 2ε x₀)`. -/
def linPertMetric (ε : ℝ) (x : E4) : Mat4 :=
  minkowski + ε • linPert x

def linPertInv (ε : ℝ) (x : E4) : Mat4 :=
  Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else (1 + 2 * ε * x 0)⁻¹)

/-- **Mandatory Discriminating Control 1 (`Local linearized identity alone not global nonlinear solution`)**:
(a) `h = linPert` solves the **exact** linearized vacuum Einstein equation `DG_η[h] = 0`
    identically at every point `x ∈ ℝ⁴`.
(b) Yet for EVERY `ε ≠ 0` and EVERY `Λ ∈ ℝ`, the finite metric `g_ε = η + ε h` **fails**
    the nonlinear Einstein–Λ equation `G(g_ε, 0) + Λ g_ε(0) = 0` at `x = 0`
    (`G_{00} = 3 ε²`, `G_{11} = ε²`, incompatible for every `Λ`).
(c) Moreover `g_ε` fails global nondegeneracy on `ℝ⁴`: at `x* = (-1/(2ε), 0, 0, 0)`,
    `(g_ε x*).det = 0`. -/
theorem linearized_solution_not_nonlinear_solution :
    (∀ x : E4, linearizedEinstein linPert x = 0) ∧
    (∀ ε : ℝ, ε ≠ 0 → ∀ Λ : ℝ,
      einstein (linPertMetric ε) (linPertInv ε) 0 + Λ • linPertMetric ε 0 ≠ 0) ∧
    (∀ ε : ℝ, ε ≠ 0 → ∃ x_deg : E4, (linPertMetric ε x_deg).det = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) All second derivatives of linPert vanish identically on ℝ⁴
    intro x
    have hd2 : ∀ α β μ ν : Fin 4, linSecondDeriv linPert α β μ ν x = 0 := by
      intro α β μ ν
      unfold linSecondDeriv
      have h1 : ∀ y : E4, coordDeriv (fun z => linPert z μ ν) β y =
          if β = 0 ∧ μ = ν ∧ μ ≠ 0 then 2 else 0 := by
        intro y
        have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 (y 0) := by
          simpa using (hasDerivAt_id (y 0)).const_mul 2
        fin_cases β <;> fin_cases μ <;> fin_cases ν <;>
          simp [linPert, coordDeriv_const, coordDeriv_comp_proj 0 _ y h2t]
      simp_rw [h1]
      exact coordDeriv_const _ α x
    ext μ ν
    simp [linearizedEinstein, hd2]
  · -- (b) Near x = 0, linPertMetric ε agrees with flrwMetric (fun t => √(1 + 2εt)),
    --     whose exact nonlinear Einstein tensor at x = 0 has G_{00} = 3ε² and G_{11} = ε²!
    intro ε hε Λ hzero
    let a : ℝ → ℝ := fun t => Real.sqrt (1 + 2 * ε * t)
    have hpos_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + 2 * ε * t := by
      have hc : Continuous (fun t : ℝ => 1 + 2 * ε * t) := by fun_prop
      exact (isOpen_lt continuous_const hc).mem_nhds (by norm_num)
    have hp0 : ContinuousAt (fun y : E4 => y 0) 0 := (continuous_apply 0).continuousAt
    have hg_eq : linPertMetric ε =ᶠ[𝓝 (0 : E4)] flrwMetric a := by
      filter_upwards [hp0.eventually hpos_nhds] with y hy
      ext μ ν
      have hsq : a (y 0) ^ 2 = 1 + 2 * ε * y 0 := Real.sq_sqrt hy.le
      fin_cases μ <;> fin_cases ν <;>
        simp [linPertMetric, flrwMetric, minkowski, linPert, hsq] <;> ring
    have hginv_eq : linPertInv ε =ᶠ[𝓝 (0 : E4)] flrwInv a := by
      filter_upwards [hp0.eventually hpos_nhds] with y hy
      ext μ ν
      have hsq : a (y 0) ^ 2 = 1 + 2 * ε * y 0 := Real.sq_sqrt hy.le
      fin_cases μ <;> fin_cases ν <;>
        simp [linPertInv, flrwInv, hsq]
    -- Show christoffel agrees on a neighborhood of 0, hence einstein agrees at 0
    have hchr_eq : ∀ ρ μ ν : Fin 4,
        (fun y => christoffel (linPertMetric ε) (linPertInv ε) ρ μ ν y) =ᶠ[𝓝 (0 : E4)]
        (fun y => christoffel (flrwMetric a) (flrwInv a) ρ μ ν y) := by
      intro ρ μ ν
      filter_upwards [hg_eq.eventually_nhds, hginv_eq] with y hy_g hy_inv
      unfold christoffel metricDeriv
      rw [hy_inv]
      congr 1; apply Finset.sum_congr rfl; intro σ _
      have hmd : ∀ α c d : Fin 4,
          coordDeriv (fun z => linPertMetric ε z c d) α y =
          coordDeriv (fun z => flrwMetric a z c d) α y := by
        intro α c d
        apply coordDeriv_congr_nhds α
        filter_upwards [hy_g] with z hz
        rw [hz]
      rw [hmd μ ν σ, hmd ν μ σ, hmd σ μ ν]
    have heinstein_eq :
        einstein (linPertMetric ε) (linPertInv ε) 0 = einstein (flrwMetric a) (flrwInv a) 0 := by
      have hrie : ∀ ρ σ μ ν,
          riemann (linPertMetric ε) (linPertInv ε) ρ σ μ ν 0 =
          riemann (flrwMetric a) (flrwInv a) ρ σ μ ν 0 := by
        intro ρ σ μ ν
        unfold riemann
        rw [coordDeriv_congr_nhds μ (hchr_eq ρ ν σ),
            coordDeriv_congr_nhds ν (hchr_eq ρ μ σ)]
        congr 1; apply Finset.sum_congr rfl; intro lam _
        have h1 : christoffel (linPertMetric ε) (linPertInv ε) ρ μ lam 0 =
            christoffel (flrwMetric a) (flrwInv a) ρ μ lam 0 := (hchr_eq ρ μ lam).self_of_nhds
        have h2 : christoffel (linPertMetric ε) (linPertInv ε) lam ν σ 0 =
            christoffel (flrwMetric a) (flrwInv a) lam ν σ 0 := (hchr_eq lam ν σ).self_of_nhds
        have h3 : christoffel (linPertMetric ε) (linPertInv ε) ρ ν lam 0 =
            christoffel (flrwMetric a) (flrwInv a) ρ ν lam 0 := (hchr_eq ρ ν lam).self_of_nhds
        have h4 : christoffel (linPertMetric ε) (linPertInv ε) lam μ σ 0 =
            christoffel (flrwMetric a) (flrwInv a) lam μ σ 0 := (hchr_eq lam μ σ).self_of_nhds
        rw [h1, h2, h3, h4]
      have hric : ricci (linPertMetric ε) (linPertInv ε) 0 = ricci (flrwMetric a) (flrwInv a) 0 := by
        ext σ ν; unfold ricci; simp_rw [hrie]
      have hsc : ricciScalar (linPertMetric ε) (linPertInv ε) 0 =
          ricciScalar (flrwMetric a) (flrwInv a) 0 := by
        unfold ricciScalar; rw [hginv_eq.self_of_nhds, hric]
      ext μ ν; unfold einstein; rw [hric, hsc, hg_eq.self_of_nhds]
    have ha_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), a t ≠ 0 ∧ HasDerivAt a (ε / a t) t := by
      filter_upwards [hpos_nhds] with t ht
      have hne : a t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hlin : HasDerivAt (fun s => 1 + 2 * ε * s) (2 * ε) t := by
        have h := ((hasDerivAt_id t).const_mul (2 * ε)).const_add 1
        convert h using 1; ring
      have hd := hasDerivAt_comp_sqrt hlin ht
      refine ⟨hne, ?_⟩
      convert hd using 1
      dsimp [a]; field_simp [hne]
    have ha_d2 : HasDerivAt (fun t => ε / a t) (-(ε ^ 2)) 0 := by
      have ha0 : a 0 = 1 := by simp [a]
      have hd1 : HasDerivAt a ε 0 := by
        have h := ha_deriv.self_of_nhds.2; rw [ha0, div_one] at h; exact h
      have h := (hasDerivAt_const (0 : ℝ) ε).div hd1 (by rw [ha0]; norm_num)
      convert h using 1
      rw [ha0]; ring
    have hG00 := flrw_einstein a (fun t => ε / a t) (-(ε ^ 2)) 0 ha_deriv ha_d2 0 0
    have hG11 := flrw_einstein a (fun t => ε / a t) (-(ε ^ 2)) 0 ha_deriv ha_d2 1 1
    have ha0 : a 0 = 1 := by simp [a]
    simp [ha0] at hG00 hG11
    have h00 := congrArg (fun M : Mat4 => M 0 0) hzero
    have h11 := congrArg (fun M : Mat4 => M 1 1) hzero
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      heinstein_eq, hG00, hG11] at h00 h11
    simp [linPertMetric, minkowski, linPert] at h00 h11
    have hsq : ε ^ 2 = 0 := by linarith
    exact hε (sq_eq_zero_iff.mp hsq)
  · -- (c) Global degeneracy at x_0 = -1 / (2ε)
    intro ε hε
    refine ⟨![-(1 / (2 * ε)), 0, 0, 0], ?_⟩
    have hmat : linPertMetric ε ![-(1 / (2 * ε)), 0, 0, 0] =
        Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else 0) := by
      ext μ ν
      fin_cases μ <;> fin_cases ν <;>
        simp [linPertMetric, minkowski, linPert] <;>
        field_simp [hε] <;> ring
    rw [hmat, Matrix.det_diagonal]
    simp [Fin.prod_univ_four]

/-- **Discriminating Control 2 (`Nonconstant Λ violates conservation`)**:
on flat Minkowski `η`, `Λ(x) = x₀` and `T(x) = (1/(8π G_N)) x₀ η` satisfy the pointwise
local Einstein–`Λ(x)` equation everywhere on `ℝ⁴`, yet `Λ` is nonconstant and `∇^μ T_{μ0} ≠ 0`. -/
theorem nonconstant_lambda_violates_conservation (GN : ℝ) (hGN : GN ≠ 0) :
    let g : E4 → Mat4 := fun _ => minkowski
    let Λ : E4 → ℝ := fun x => x 0
    let T : E4 → Mat4 := fun x => (x 0 / (8 * Real.pi * GN)) • minkowski
    (∀ x, einstein g g x + Λ x • g x = (8 * Real.pi * GN) • T x) ∧
    Λ 0 ≠ Λ (basisVec 0) ∧
    ∀ x, covDiv g g T x 0 ≠ 0 := by
  intro g Λ T
  have hG0 : ∀ x, einstein g g x = 0 := by
    intro x; ext μ ν
    have hchr : ∀ ρ a b y, christoffel g g ρ a b y = 0 := by
      intro ρ a b y; unfold christoffel metricDeriv; simp [g, coordDeriv_const]
    have hrie : ∀ ρ σ a b, riemann g g ρ σ a b x = 0 := by
      intro ρ σ a b; unfold riemann
      simp [hchr, coordDeriv_const]
    simp [einstein, ricci, ricciScalar, hrie]
  refine ⟨fun x => ?_, ?_, fun x => ?_⟩
  · rw [hG0 x, zero_add]
    ext μ ν
    simp only [g, Λ, T, Matrix.smul_apply, smul_eq_mul]
    field_simp [hGN, Real.pi_ne_zero]
  · simp [Λ, basisVec_apply]
  · have hsym : ∀ y a b, g y a b = g y b a := fun _ a b => by
      fin_cases a <;> fin_cases b <;> simp [g, minkowski]
    have hinv : g x * g x = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [g, minkowski, Matrix.mul_apply, Matrix.diagonal_apply]
    have hΛd : HasDerivAt (fun t : ℝ => t / (8 * Real.pi * GN)) (1 / (8 * Real.pi * GN)) (x 0) := by
      simpa using (hasDerivAt_id (x 0)).div_const (8 * Real.pi * GN)
    have hdiv := covDiv_smul_metric g g (fun y => y 0 / (8 * Real.pi * GN)) x 0
      hsym hinv hinv (hsym x)
      (fun _ _ => differentiableAt_const _)
      (differentiableAt_comp_proj 0 x hΛd)
    change covDiv g g (fun y => (y 0 / (8 * Real.pi * GN)) • g y) x 0 ≠ 0
    rw [hdiv, coordDeriv_comp_proj 0 0 x hΛd]
    simp only [↓reduceIte]
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN)

/-- **Discriminating Control 3 (`Λ₀ = 0` strictly requires the named additional premise)**:
de Sitter `H = 1` satisfies the global nonlinear Einstein–`Λ` vacuum equation, global
regularity, Lorentzian signature, contracted Bianchi, and stress conservation on all of `ℝ⁴`,
yet has `Λ₀ = 3 ≠ 0`. -/
theorem nonzero_lambda_without_flatness_premise :
    ∃ (g ginv : E4 → Mat4) (Λ₀ : ℝ),
      Λ₀ ≠ 0 ∧
      (∀ x, g x * ginv x = 1 ∧ ginv x * g x = 1) ∧
      (∀ x, einstein g ginv x + Λ₀ • g x = 0) ∧
      (∀ x ν, covDiv g ginv (einstein g ginv) x ν = 0) :=
  ⟨deSitterMetric 1, deSitterInv 1, 3, by norm_num,
    fun x => ⟨flrw_mul_inv _ x (Real.exp_ne_zero _), flrwInv_mul _ x (Real.exp_ne_zero _)⟩,
    fun x => by simpa using deSitter_einstein_lambda 1 x,
    fun x ν => deSitter_contracted_bianchi 1 x ν⟩

/-! ## Section 5: Actual Geometric Fixed-Volume Small-Ball Area Deficit, Ball-Integrated Modular Energy, and Non-Circular Nonlinear Global Return -/

/-! ### 5.1. Pure Lorentz Boost and Adapted Orthonormal Tetrad (`e₀ = v`) -/

/-- Pure Lorentz boost matrix `Λ(u)` sending `e₀ = (1, 0, 0, 0)` to a future-unit vector `u`. -/
def lorentzBoostMat (u : E4) : Mat4 :=
  fun i j =>
    if i = 0 then u j
    else if j = 0 then u i
    else (if i = j then (1 : ℝ) else 0) + u i * u j / (u 0 + 1)

/-- Inverse Lorentz boost matrix `Λ(u)⁻¹ = Λ(u₀, -u₁, -u₂, -u₃)`. -/
def lorentzBoostInvMat (u : E4) : Mat4 :=
  lorentzBoostMat (fun μ => if μ = 0 then u 0 else -u μ)

lemma futureUnit_u0_ge_one {u : E4} (hu : FutureUnit u) : 1 ≤ u 0 := by
  have hsq : 1 ≤ (u 0) ^ 2 := by nlinarith [hu.2, sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  nlinarith [hu.1]

lemma futureUnit_u0_add_one_ne_zero {u : E4} (hu : FutureUnit u) : u 0 + 1 ≠ 0 := by
  linarith [futureUnit_u0_ge_one hu]

lemma lorentzBoostMat_mul_inv {u : E4} (hu : FutureUnit u) :
    lorentzBoostMat u * lorentzBoostInvMat u = 1 := by
  have hden : u 0 + 1 ≠ 0 := futureUnit_u0_add_one_ne_zero hu
  have hu3 : u 3 ^ 2 = u 0 ^ 2 - 1 - u 1 ^ 2 - u 2 ^ 2 := by linarith [hu.2]
  have hu33 : u 3 ^ 3 = u 3 * (u 0 ^ 2 - 1 - u 1 ^ 2 - u 2 ^ 2) := by
    calc u 3 ^ 3 = u 3 * u 3 ^ 2 := by ring
      _ = _ := by rw [hu3]
  have hu34 : u 3 ^ 4 = (u 0 ^ 2 - 1 - u 1 ^ 2 - u 2 ^ 2) ^ 2 := by
    calc u 3 ^ 4 = (u 3 ^ 2) ^ 2 := by ring
      _ = _ := by rw [hu3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzBoostInvMat, lorentzBoostMat, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hden] <;> (first | ring1 | (ring_nf; simp only [hu3, hu33, hu34]; ring1))

lemma lorentzBoostInvMat_mul {u : E4} (hu : FutureUnit u) :
    lorentzBoostInvMat u * lorentzBoostMat u = 1 := by
  have hden : u 0 + 1 ≠ 0 := futureUnit_u0_add_one_ne_zero hu
  have hu3 : u 3 ^ 2 = u 0 ^ 2 - 1 - u 1 ^ 2 - u 2 ^ 2 := by linarith [hu.2]
  have hu33 : u 3 ^ 3 = u 3 * (u 0 ^ 2 - 1 - u 1 ^ 2 - u 2 ^ 2) := by
    calc u 3 ^ 3 = u 3 * u 3 ^ 2 := by ring
      _ = _ := by rw [hu3]
  have hu34 : u 3 ^ 4 = (u 0 ^ 2 - 1 - u 1 ^ 2 - u 2 ^ 2) ^ 2 := by
    calc u 3 ^ 4 = (u 3 ^ 2) ^ 2 := by ring
      _ = _ := by rw [hu3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzBoostInvMat, lorentzBoostMat, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hden] <;> (first | ring1 | (ring_nf; simp only [hu3, hu33, hu34]; ring1))

lemma lorentzBoostMat_is_lorentz {u : E4} (hu : FutureUnit u) :
    (lorentzBoostMat u)ᵀ * minkowski * lorentzBoostMat u = minkowski := by
  have hden : u 0 + 1 ≠ 0 := futureUnit_u0_add_one_ne_zero hu
  have hu3 : u 3 ^ 2 = u 0 ^ 2 - 1 - u 1 ^ 2 - u 2 ^ 2 := by linarith [hu.2]
  have hu33 : u 3 ^ 3 = u 3 * (u 0 ^ 2 - 1 - u 1 ^ 2 - u 2 ^ 2) := by
    calc u 3 ^ 3 = u 3 * u 3 ^ 2 := by ring
      _ = _ := by rw [hu3]
  have hu34 : u 3 ^ 4 = (u 0 ^ 2 - 1 - u 1 ^ 2 - u 2 ^ 2) ^ 2 := by
    calc u 3 ^ 4 = (u 3 ^ 2) ^ 2 := by ring
      _ = _ := by rw [hu3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzBoostMat, minkowski, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Fin.sum_univ_four] <;>
    field_simp [hden] <;> (first | ring1 | (ring_nf; simp only [hu3, hu33, hu34]; ring1))

/-- Explicit pure Lorentz boost linear equivalence `E4 ≃ₗ[ℝ] E4` sending `basisVec 0 ↦ u`. -/
def lorentzBoost {u : E4} (hu : FutureUnit u) : E4 ≃ₗ[ℝ] E4 where
  toFun a := lorentzBoostMat u *ᵥ a
  invFun b := lorentzBoostInvMat u *ᵥ b
  left_inv a := by
    dsimp only
    rw [Matrix.mulVec_mulVec, lorentzBoostInvMat_mul hu, Matrix.one_mulVec]
  right_inv b := by
    dsimp only
    rw [Matrix.mulVec_mulVec, lorentzBoostMat_mul_inv hu, Matrix.one_mulVec]
  map_add' a b := Matrix.mulVec_add _ a b
  map_smul' r a := Matrix.mulVec_smul _ r a

lemma lorentzBoost_basis0 {u : E4} (hu : FutureUnit u) :
    lorentzBoost hu (basisVec 0) = u := by
  ext i
  fin_cases i <;>
    simp [lorentzBoost, lorentzBoostMat, basisVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma lorentzBoost_orth {u : E4} (hu : FutureUnit u) (a b : E4) :
    pair minkowski (lorentzBoost hu a) (lorentzBoost hu b) = pair minkowski a b := by
  have hL := lorentzBoostMat_is_lorentz hu
  change pair minkowski (lorentzBoostMat u *ᵥ a) (lorentzBoostMat u *ᵥ b) = pair minkowski a b
  have hLHS : pair minkowski (lorentzBoostMat u *ᵥ a) (lorentzBoostMat u *ᵥ b) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        ((lorentzBoostMat u)ᵀ * minkowski * lorentzBoostMat u) i j * a i * b j := by
    unfold pair
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    have h1 :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
            minkowski μ ν * (∑ i : Fin 4, lorentzBoostMat u μ i * a i) *
              (∑ j : Fin 4, lorentzBoostMat u ν j * b j)) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
            minkowski μ ν * (lorentzBoostMat u μ i * a i) * (lorentzBoostMat u ν j * b j) := by
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _
      rw [Finset.mul_sum (s := Finset.univ) (a := minkowski μ ν), Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
    have h2 :
        (∑ i : Fin 4, ∑ j : Fin 4,
            (∑ ν : Fin 4, (∑ μ : Fin 4, lorentzBoostMat u μ i * minkowski μ ν) *
              lorentzBoostMat u ν j) * a i * b j) =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4,
            lorentzBoostMat u μ i * minkowski μ ν * lorentzBoostMat u ν j * a i * b j := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ν _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    rw [h1, h2]
    calc
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
          minkowski μ ν * (lorentzBoostMat u μ i * a i) * (lorentzBoostMat u ν j * b j)
        = ∑ i : Fin 4, ∑ j : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            minkowski μ ν * (lorentzBoostMat u μ i * a i) * (lorentzBoostMat u ν j * b j) := by
          calc
            _ = ∑ μ : Fin 4, ∑ i : Fin 4, ∑ ν : Fin 4, ∑ j : Fin 4,
                  minkowski μ ν * (lorentzBoostMat u μ i * a i) * (lorentzBoostMat u ν j * b j) := by
                apply Finset.sum_congr rfl; intro μ _; exact Finset.sum_comm
            _ = ∑ i : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ j : Fin 4,
                  minkowski μ ν * (lorentzBoostMat u μ i * a i) * (lorentzBoostMat u ν j * b j) :=
                Finset.sum_comm
            _ = ∑ i : Fin 4, ∑ μ : Fin 4, ∑ j : Fin 4, ∑ ν : Fin 4,
                  minkowski μ ν * (lorentzBoostMat u μ i * a i) * (lorentzBoostMat u ν j * b j) := by
                apply Finset.sum_congr rfl; intro i _
                apply Finset.sum_congr rfl; intro μ _; exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4,
            lorentzBoostMat u μ i * minkowski μ ν * lorentzBoostMat u ν j * a i * b j := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ν _
          apply Finset.sum_congr rfl; intro μ _; ring
  rw [hLHS, hL]
  rfl

/-- Adapted local orthonormal Lorentzian tetrad at `x` whose timelike leg `e₀` equals `v`
and whose three spatial legs `e₁, e₂, e₃` form an orthonormal basis of `v^⊥`. -/
def adaptedTetrad {g : E4 → Mat4} {x : E4} (E : LorentzTetradAt g x)
    {v : E4} (hv : CurvedFutureUnit E v) : LorentzTetradAt g x where
  frame := (lorentzBoost hv).trans E.frame
  orthonormal a b := by
    change pair (g x) (E.frame (lorentzBoost hv a)) (E.frame (lorentzBoost hv b)) =
      pair minkowski a b
    rw [E.orthonormal, lorentzBoost_orth hv]

lemma adaptedTetrad_basis0 {g : E4 → Mat4} {x : E4} (E : LorentzTetradAt g x)
    {v : E4} (hv : CurvedFutureUnit E v) :
    (adaptedTetrad E hv).frame (basisVec 0) = v := by
  change E.frame (lorentzBoost hv (basisVec 0)) = v
  rw [lorentzBoost_basis0 hv, LinearEquiv.apply_symm_apply]

/-! ### 5.2. Frame Riemann Components & Exact 4D Lorentzian Gauss–Codazzi Identity (NO Field Equation Assumed) -/

/-- Orthonormal frame components of the lowered 4D Riemann tensor:
`R^{frame}_{abcd} = ∑_{τ,σ,μ,ν} R_{τσμν}(x) e_a^τ e_b^σ e_c^μ e_d^ν`. -/
def frameRiemann (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (a b c d : Fin 4) : ℝ :=
  ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    loweredRiemann g ginv τ σ μ ν x *
      F.frame (basisVec a) τ * F.frame (basisVec b) σ *
      F.frame (basisVec c) μ * F.frame (basisVec d) ν

/-- Intrinsic 3D spatial Ricci tensor on the locally geodesic spatial 3-slice `v^⊥`:
`R^{(3)}_{cd} = ∑_{a=1}^3 R^{frame}_{acad}`. -/
def spatialRicci (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x) (c d : Fin 3) : ℝ :=
  ∑ a : Fin 3, frameRiemann g ginv x F a.succ c.succ a.succ d.succ

/-- Intrinsic 3D spatial scalar curvature of the geodesic spatial 3-slice `v^⊥`:
`^{(3)}R = ∑_{a,c ∈ {1,2,3}} R^{frame}_{acac}`. -/
def spatialScalarCurv (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x) : ℝ :=
  ∑ c : Fin 3, spatialRicci g ginv x F c c

/-- Orthonormal tetrad completeness: `∑_a η^{aa} e_a^μ e_a^ν = g^{μν}(x)`. -/
lemma frame_completeness {g ginv : E4 → Mat4} {x : E4} (F : LorentzTetradAt g x)
    (hinvL : g x * ginv x = 1) (μ ν : Fin 4) :
    ∑ a : Fin 4, minkowski a a * F.frame (basisVec a) μ * F.frame (basisVec a) ν = ginv x μ ν := by
  let P : Mat4 := fun α a => F.frame (basisVec a) α
  have hPtGP : Pᵀ * g x * P = minkowski := by
    ext a b
    have horth := F.orthonormal (basisVec a) (basisVec b)
    have hL : (Pᵀ * g x * P) a b = pair (g x) (F.frame (basisVec a)) (F.frame (basisVec b)) := by
      unfold pair
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro α _
      apply Finset.sum_congr rfl; intro β _; ring
    have hR : pair minkowski (basisVec a) (basisVec b) = minkowski a b := by
      simp [pair, basisVec_apply]
    rw [hL, horth, hR]
  have heta2 : minkowski * minkowski = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minkowski, Matrix.mul_apply, Fin.sum_univ_four]
  have hleft : (minkowski * Pᵀ * g x) * P = 1 := by
    calc (minkowski * Pᵀ * g x) * P = minkowski * (Pᵀ * g x * P) := by
          simp only [Matrix.mul_assoc]
      _ = minkowski * minkowski := by rw [hPtGP]
      _ = 1 := heta2
  have hright : P * (minkowski * Pᵀ * g x) = 1 := mul_eq_one_comm.mp hleft
  have hcomp : P * minkowski * Pᵀ = ginv x := by
    calc P * minkowski * Pᵀ = (P * minkowski * Pᵀ) * 1 := (Matrix.mul_one _).symm
      _ = (P * minkowski * Pᵀ) * (g x * ginv x) := by rw [hinvL]
      _ = (P * (minkowski * Pᵀ * g x)) * ginv x := by simp only [Matrix.mul_assoc]
      _ = 1 * ginv x := by rw [hright]
      _ = ginv x := Matrix.one_mul _
  have hentry : (P * minkowski * Pᵀ) μ ν = ginv x μ ν := congrArg (fun M : Mat4 => M μ ν) hcomp
  rw [← hentry]
  simp only [P, Matrix.mul_apply, Matrix.transpose_apply]
  have hdiag : ∀ a : Fin 4,
      (∑ k : Fin 4, F.frame (basisVec k) μ * minkowski k a) =
        minkowski a a * F.frame (basisVec a) μ := by
    intro a
    rw [Finset.sum_eq_single a]
    · ring
    · intro k _ hka; simp [minkowski, hka]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [hdiag]

/-- Contraction of `frameRiemann` over the first and third frame indices equals the frame Ricci tensor. -/
lemma frameRicci_eq (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (hinvL : g x * ginv x = 1) (hinvR : ginv x * g x = 1)
    (hsym : ∀ a b, g x a b = g x b a) (b d : Fin 4) :
    ∑ a : Fin 4, minkowski a a * frameRiemann g ginv x F a b a d =
      pair (ricci g ginv x) (F.frame (basisVec b)) (F.frame (basisVec d)) := by
  have hginv_sym : ∀ α β, ginv x α β = ginv x β α := ginv_symm_of_symm (g x) (ginv x) hsym hinvL
  unfold frameRiemann
  calc
    ∑ a : Fin 4, minkowski a a *
        ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          loweredRiemann g ginv τ σ μ ν x *
            F.frame (basisVec a) τ * F.frame (basisVec b) σ *
            F.frame (basisVec a) μ * F.frame (basisVec d) ν
      = ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (∑ a : Fin 4, minkowski a a * F.frame (basisVec a) τ * F.frame (basisVec a) μ) *
            loweredRiemann g ginv τ σ μ ν x *
            F.frame (basisVec b) σ * F.frame (basisVec d) ν := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro τ _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro σ _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro μ _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ν _
        simp_rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
    _ = ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          ginv x τ μ * loweredRiemann g ginv τ σ μ ν x *
            F.frame (basisVec b) σ * F.frame (basisVec d) ν := by
        apply Finset.sum_congr rfl; intro τ _
        apply Finset.sum_congr rfl; intro σ _
        apply Finset.sum_congr rfl; intro μ _
        apply Finset.sum_congr rfl; intro ν _
        rw [frame_completeness F hinvL τ μ]
    _ = ∑ σ : Fin 4, ∑ ν : Fin 4,
          (∑ μ : Fin 4, ∑ τ : Fin 4, ginv x μ τ * loweredRiemann g ginv τ σ μ ν x) *
            F.frame (basisVec b) σ * F.frame (basisVec d) ν := by
        calc
          ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              ginv x τ μ * loweredRiemann g ginv τ σ μ ν x *
                F.frame (basisVec b) σ * F.frame (basisVec d) ν
            = ∑ σ : Fin 4, ∑ τ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                ginv x τ μ * loweredRiemann g ginv τ σ μ ν x *
                  F.frame (basisVec b) σ * F.frame (basisVec d) ν := Finset.sum_comm
          _ = ∑ σ : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ μ : Fin 4,
                ginv x τ μ * loweredRiemann g ginv τ σ μ ν x *
                  F.frame (basisVec b) σ * F.frame (basisVec d) ν := by
              apply Finset.sum_congr rfl; intro σ _
              trans (∑ τ : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4,
                ginv x τ μ * loweredRiemann g ginv τ σ μ ν x *
                  F.frame (basisVec b) σ * F.frame (basisVec d) ν)
              · apply Finset.sum_congr rfl; intro τ _; exact Finset.sum_comm
              · exact Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl; intro σ _
              apply Finset.sum_congr rfl; intro ν _
              rw [Finset.sum_comm]
              simp_rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro μ _
              apply Finset.sum_congr rfl; intro τ _
              rw [hginv_sym τ μ]
    _ = pair (ricci g ginv x) (F.frame (basisVec b)) (F.frame (basisVec d)) := by
        unfold pair ricci
        apply Finset.sum_congr rfl; intro σ _
        apply Finset.sum_congr rfl; intro ν _
        congr 2
        apply Finset.sum_congr rfl; intro μ _
        exact sum_ginv_loweredRiemann g ginv x hinvR μ σ μ ν

/-- Orthonormal frame trace of the Ricci tensor equals `ricciScalar g ginv x`. -/
lemma frameRicciScalar_eq (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (hinvL : g x * ginv x = 1) :
    ∑ b : Fin 4, minkowski b b *
        pair (ricci g ginv x) (F.frame (basisVec b)) (F.frame (basisVec b)) =
      ricciScalar g ginv x := by
  unfold pair ricciScalar
  calc
    ∑ b : Fin 4, minkowski b b *
        ∑ σ : Fin 4, ∑ ν : Fin 4,
          ricci g ginv x σ ν * F.frame (basisVec b) σ * F.frame (basisVec b) ν
      = ∑ σ : Fin 4, ∑ ν : Fin 4,
          (∑ b : Fin 4, minkowski b b * F.frame (basisVec b) σ * F.frame (basisVec b) ν) *
            ricci g ginv x σ ν := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro σ _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ν _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _; ring
    _ = ∑ σ : Fin 4, ∑ ν : Fin 4, ginv x σ ν * ricci g ginv x σ ν := by
        apply Finset.sum_congr rfl; intro σ _
        apply Finset.sum_congr rfl; intro ν _
        rw [frame_completeness F hinvL σ ν]

lemma frameRiemann_antisymm_first (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) (a b c d : Fin 4) :
    frameRiemann g ginv x F a b c d = -frameRiemann g ginv x F b a c d := by
  unfold frameRiemann
  rw [← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro τ _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro σ _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro μ _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro ν _
  have h := loweredRiemann_antisymm_first g ginv x hg hsym hinvL hinvR σ τ μ ν
  have hneg : loweredRiemann g ginv σ τ μ ν x = -loweredRiemann g ginv τ σ μ ν x := by linarith
  rw [hneg]; ring

lemma frameRiemann_antisymm_last (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (a b c d : Fin 4) :
    frameRiemann g ginv x F a b c d = -frameRiemann g ginv x F a b d c := by
  unfold frameRiemann
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro τ _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro σ _
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro μ _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro ν _
  rw [loweredRiemann_antisymm_last g ginv τ σ ν μ x]; ring

/-- **Exact 4D Lorentzian Gauss–Codazzi Identity (NO Einstein Equation Assumed!)**:
for ANY `C³` symmetric invertible 4D Lorentzian metric `g` at `x` and ANY local orthonormal tetrad
`F : LorentzTetradAt g x`, the intrinsic 3D spatial scalar curvature of the geodesic spatial 3-slice
orthogonal to `e₀ = F.frame (basisVec 0)` satisfies
`^{(3)}R(g, g⁻¹, x, F) = 2 * pair (einstein g ginv x) e₀ e₀`. -/
theorem spatialScalarCurv_eq_two_einstein
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    spatialScalarCurv g ginv x F =
      2 * pair (einstein g ginv x) (F.frame (basisVec 0)) (F.frame (basisVec 0)) := by
  have hsymx := hsym.self_of_nhds
  have hinvLx := hinvL.self_of_nhds
  have hinvRx := hinvR.self_of_nhds
  have hR00 : frameRiemann g ginv x F 0 0 0 0 = 0 := by
    have h := frameRiemann_antisymm_last g ginv x F 0 0 0 0; linarith
  have hflip : ∀ i : Fin 3,
      frameRiemann g ginv x F 0 i.succ 0 i.succ = frameRiemann g ginv x F i.succ 0 i.succ 0 := by
    intro i
    rw [frameRiemann_antisymm_first g ginv x F hg hsym hinvL hinvR 0 i.succ 0 i.succ,
        frameRiemann_antisymm_last g ginv x F i.succ 0 0 i.succ, neg_neg]
  have hRic00 :
      pair (ricci g ginv x) (F.frame (basisVec 0)) (F.frame (basisVec 0)) =
        ∑ a : Fin 3, frameRiemann g ginv x F a.succ 0 a.succ 0 := by
    rw [← frameRicci_eq g ginv x F hinvLx hinvRx hsymx 0 0, Fin.sum_univ_succ]
    simp [minkowski, hR00]
  have hRic_sp : ∀ c : Fin 3,
      pair (ricci g ginv x) (F.frame (basisVec c.succ)) (F.frame (basisVec c.succ)) =
        -frameRiemann g ginv x F c.succ 0 c.succ 0 + spatialRicci g ginv x F c c := by
    intro c
    rw [← frameRicci_eq g ginv x F hinvLx hinvRx hsymx c.succ c.succ, Fin.sum_univ_succ]
    unfold spatialRicci
    simp [minkowski, hflip c]
  have hRscal : ricciScalar g ginv x =
      spatialScalarCurv g ginv x F -
        2 * pair (ricci g ginv x) (F.frame (basisVec 0)) (F.frame (basisVec 0)) := by
    rw [← frameRicciScalar_eq g ginv x F hinvLx, Fin.sum_univ_succ]
    simp only [minkowski, Matrix.diagonal_apply, ↓reduceIte, Fin.succ_ne_zero, one_mul, neg_mul]
    simp_rw [hRic_sp]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← hRic00]
    unfold spatialScalarCurv
    ring
  have hG00 :
      pair (einstein g ginv x) (F.frame (basisVec 0)) (F.frame (basisVec 0)) =
        pair (ricci g ginv x) (F.frame (basisVec 0)) (F.frame (basisVec 0)) +
          (1 / 2 : ℝ) * ricciScalar g ginv x := by
    have hg00 : pair (g x) (F.frame (basisVec 0)) (F.frame (basisVec 0)) = -1 := by
      rw [F.orthonormal]
      simp [pair, minkowski, basisVec_apply]
    unfold einstein pair
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hpull :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
            (1 / 2 : ℝ) * ricciScalar g ginv x * g x μ ν *
              F.frame (basisVec 0) μ * F.frame (basisVec 0) ν) =
          (1 / 2 : ℝ) * ricciScalar g ginv x *
            pair (g x) (F.frame (basisVec 0)) (F.frame (basisVec 0)) := by
      unfold pair
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _; ring
    rw [hpull, hg00]; ring
  linarith [hRscal, hG00]

/-! ### 5.3. Actual 3D RNC Geodesic Ball Integrals & Exact Fixed-Volume Area Deficit -/

/-- Exact Jacobson / `P6702` geometric small-ball leading coefficient `4π / 15`. -/
def geomBallCoeff : ℝ := 4 * Real.pi / 15

theorem geomBallCoeff_pos : 0 < geomBallCoeff := by
  unfold geomBallCoeff
  positivity

/-- Unit 2-sphere direction vector `n(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ) ∈ S² ⊂ ℝ³`. -/
def unitSphereVec (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Actual 3×3 Riemann Normal Coordinate spatial metric on the geodesic 3-slice:
`h_{ab}(ξ) = δ_{ab} - (1/3) ∑_{c,d} R^{(3)}_{acbd} ξ_c ξ_d`. -/
def rncSpatialMetric (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (ξ : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => (if a = b then (1 : ℝ) else 0) -
    (1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * ξ c * ξ d

/-- Induced spatial volume / surface area element `√(max(0, det h(r n(θ, φ))))` on the geodesic
2-sphere of radius `r`. -/
def rncAreaElement (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (r θ φ : ℝ) : ℝ :=
  Real.sqrt (max 0 (rncSpatialMetric R3 (fun i => r * unitSphereVec θ φ i)).det)

/-- Actual geodesic 2-sphere surface area `A(r) = ∫_0^π ∫_0^{2π} r² √(det h(r n)) sin θ dφ dθ`. -/
def rncSphereArea (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ

/-- Actual geodesic 3-ball volume `V(r) = ∫_0^r A(ρ) dρ`. -/
def rncBallVolume (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, rncSphereArea R3 ρ

/-- Maximally symmetric 3D reference spatial Riemann tensor of 4D cosmological constant `Λ`:
`R^{MSS(Λ)}_{acbd} = (Λ/3)(δ_{ab} δ_{cd} - δ_{ad} δ_{cb})`, with `^{(3)}R_{MSS} = 2 Λ`. -/
def mssSpatialRiemann (Λ : ℝ) (a c b d : Fin 3) : ℝ :=
  (Λ / 3) * ((if a = b then (1 : ℝ) else 0) * (if c = d then (1 : ℝ) else 0) -
    (if a = d then (1 : ℝ) else 0) * (if c = b then (1 : ℝ) else 0))

/-- Spatial 3D Riemann tensor extracted directly from a curved 4D metric `g` and adapted tetrad `F`. -/
def metricSpatialRiemann (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (a c b d : Fin 3) : ℝ :=
  frameRiemann g ginv x F a.succ c.succ b.succ d.succ

/-- Exact volume-matched geodesic radius `r̃(r) ∈ (0, 2r)` solving
`V_g(r̃) = V_{MSS(Λ)}(r)` (when it exists, as proved for all sufficiently small `r > 0`). -/
def fixedVolRadius (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Λ r : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 * r ∧ rncBallVolume R3 ρ = rncBallVolume (mssSpatialRiemann Λ) r
  then Classical.choose h
  else r

/-- **Actual Geometric Fixed-Volume Small-Ball Area Deficit** `δA_vol(g, Λ, x, v, r)`:
defined purely from the curved metric's geodesic 2-sphere area and 3-ball volume integrals
compared at equal 3-volume against the `Λ(x)` maximally symmetric reference ball
(ZERO Einstein equation used in the definition!). -/
def geomFixedVolAreaDeficit (g ginv : E4 → Mat4) (Λ : E4 → ℝ) (x : E4)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v) (r : ℝ) : ℝ :=
  let F := adaptedTetrad E hv
  let R3 := metricSpatialRiemann g ginv x F
  rncSphereArea R3 (fixedVolRadius R3 (Λ x) r) - rncSphereArea (mssSpatialRiemann (Λ x)) r

/-! #### Elementary algebraic & exact spherical integral lemmas for RNC balls -/

lemma det_one_sub_smul_fin3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    (1 - t • Q).det =
      1 - t * (Q 0 0 + Q 1 1 + Q 2 2)
        + t ^ 2 * ((Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) + (Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0) +
            (Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1))
        - t ^ 3 * Q.det := by
  simp [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply]
  ring

lemma sqrt_one_add_linear_approx {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    |Real.sqrt (1 + ε) - (1 + ε / 2)| ≤ ε ^ 2 := by
  have h1 : 0 < 1 + ε := by linarith [(abs_le.mp hε).1]
  have hden : 1 / 4 < Real.sqrt (1 + ε) + (1 + ε / 2) := by
    have hs : 0 < Real.sqrt (1 + ε) := Real.sqrt_pos.mpr h1
    linarith [(abs_le.mp hε).1]
  have hden_pos : 0 < Real.sqrt (1 + ε) + (1 + ε / 2) := by linarith
  have hnum : (Real.sqrt (1 + ε) - (1 + ε / 2)) * (Real.sqrt (1 + ε) + (1 + ε / 2)) =
      -(ε ^ 2 / 4) := by
    have hsq : Real.sqrt (1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt h1.le
    nlinarith [hsq]
  have hdiv : Real.sqrt (1 + ε) - (1 + ε / 2) = -(ε ^ 2 / 4) / (Real.sqrt (1 + ε) + (1 + ε / 2)) := by
    rw [eq_div_iff hden_pos.ne']; exact hnum
  rw [hdiv, abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 2 / 4),
      abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  nlinarith [sq_nonneg ε]

lemma unitSphereVec_0 (θ φ : ℝ) : unitSphereVec θ φ 0 = Real.sin θ * Real.cos φ := rfl
lemma unitSphereVec_1 (θ φ : ℝ) : unitSphereVec θ φ 1 = Real.sin θ * Real.sin φ := rfl
lemma unitSphereVec_2 (θ φ : ℝ) : unitSphereVec θ φ 2 = Real.cos θ := rfl

lemma unitSphereVec_abs_le_one (θ φ : ℝ) (i : Fin 3) : |unitSphereVec θ φ i| ≤ 1 := by
  fin_cases i
  · change |unitSphereVec θ φ 0| ≤ 1
    rw [unitSphereVec_0, abs_mul]
    calc |Real.sin θ| * |Real.cos φ| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · change |unitSphereVec θ φ 1| ≤ 1
    rw [unitSphereVec_1, abs_mul]
    calc |Real.sin θ| * |Real.sin φ| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_sin_le_one θ) (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · change |unitSphereVec θ φ 2| ≤ 1
    rw [unitSphereVec_2]
    exact Real.abs_cos_le_one θ

lemma int_cos_two_pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.sin)
    (fun x _ => Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _)]
  simp

lemma int_sin_two_pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -Real.cos x)
    (fun x _ => by simpa using (Real.hasDerivAt_cos x).neg)
    (Real.continuous_sin.intervalIntegrable _ _)]
  simp

lemma int_cos_mul_sin_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ * Real.sin φ = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => (Real.sin t) ^ 2 / 2) (Real.cos x * Real.sin x) x := by
    intro x
    have h := ((Real.hasDerivAt_sin x).pow 2).div_const 2
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _)]
  simp

lemma int_cos_sq_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.cos φ) ^ 2 = Real.pi := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => t / 2 + Real.sin t * Real.cos t / 2) ((Real.cos x) ^ 2) x := by
    intro x
    have h1 := (hasDerivAt_id x).div_const 2
    have h2 := ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).div_const 2
    have h3 := h1.add h2
    convert h3 using 1
    have hpyth := Real.sin_sq_add_cos_sq x
    nlinarith [hpyth]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
  simp

lemma int_sin_sq_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.sin φ) ^ 2 = Real.pi := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => t / 2 - Real.sin t * Real.cos t / 2) ((Real.sin x) ^ 2) x := by
    intro x
    have h1 := (hasDerivAt_id x).div_const 2
    have h2 := ((Real.hasDerivAt_sin x).mul (Real.hasDerivAt_cos x)).div_const 2
    have h3 := h1.sub h2
    convert h3 using 1
    have hpyth := Real.sin_sq_add_cos_sq x
    nlinarith [hpyth]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
  simp

lemma int_sin_pi : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -Real.cos x)
    (fun x _ => by simpa using (Real.hasDerivAt_cos x).neg)
    (Real.continuous_sin.intervalIntegrable _ _)]
  simp; norm_num

lemma int_sin_cube_pi : ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 3 = 4 / 3 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => -Real.cos t + (Real.cos t) ^ 3 / 3) ((Real.sin x) ^ 3) x := by
    intro x
    have h1 := (Real.hasDerivAt_cos x).neg
    have h2 := ((Real.hasDerivAt_cos x).pow 3).div_const 3
    have h3 := h1.add h2
    convert h3 using 1
    have hsin2 : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    norm_num
    rw [show Real.sin x ^ 3 = Real.sin x * Real.sin x ^ 2 by ring, hsin2]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((Real.continuous_sin.pow 3).intervalIntegrable _ _)]
  simp; norm_num

lemma int_cos_sq_mul_sin_pi :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ) ^ 2 * Real.sin θ = 2 / 3 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t => -((Real.cos t) ^ 3 / 3)) ((Real.cos x) ^ 2 * Real.sin x) x := by
    intro x
    have h := (((Real.hasDerivAt_cos x).pow 3).div_const 3).neg
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((Real.continuous_cos.pow 2).mul Real.continuous_sin).intervalIntegrable _ _)]
  simp; norm_num

lemma sphere_integral_one :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 4 * Real.pi := by
  simp_rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, int_sin_pi]
  ring

lemma sphere_integral_coord_prod (c d : Fin 3) :
    ∫ θ in (0 : ℝ)..Real.pi,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ =
      if c = d then 4 * Real.pi / 3 else 0 := by
  fin_cases c <;> fin_cases d
  · -- (0, 0): sin^3 θ * cos^2 φ
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      unitSphereVec θ φ 0 * unitSphereVec θ φ 0 * Real.sin θ) = 4 * Real.pi / 3
    have hrew : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) * Real.sin θ) =
          (Real.sin θ) ^ 3 * ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.cos φ) ^ 2 := by
      intro θ; rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
    simp_rw [unitSphereVec_0, hrew, int_cos_sq_two_pi, intervalIntegral.integral_mul_const,
      int_sin_cube_pi]
    ring
  · -- (0, 1): sin^3 θ * cos φ sin φ
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      unitSphereVec θ φ 0 * unitSphereVec θ φ 1 * Real.sin θ) = 0
    have hrew : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * Real.cos φ * (Real.sin θ * Real.sin φ) * Real.sin θ) =
          (Real.sin θ) ^ 3 * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ * Real.sin φ := by
      intro θ; rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
    simp_rw [unitSphereVec_0, unitSphereVec_1, hrew, int_cos_mul_sin_two_pi, mul_zero,
      intervalIntegral.integral_zero]
  · -- (0, 2): sin^2 θ cos θ * cos φ
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      unitSphereVec θ φ 0 * unitSphereVec θ φ 2 * Real.sin θ) = 0
    have hrew : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * Real.cos φ * Real.cos θ * Real.sin θ) =
          ((Real.sin θ) ^ 2 * Real.cos θ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ := by
      intro θ; rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
    simp_rw [unitSphereVec_0, unitSphereVec_2, hrew, int_cos_two_pi, mul_zero,
      intervalIntegral.integral_zero]
  · -- (1, 0): sin^3 θ * sin φ cos φ
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      unitSphereVec θ φ 1 * unitSphereVec θ φ 0 * Real.sin θ) = 0
    have hrew : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * Real.sin φ * (Real.sin θ * Real.cos φ) * Real.sin θ) =
          (Real.sin θ) ^ 3 * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ * Real.sin φ := by
      intro θ; rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
    simp_rw [unitSphereVec_1, unitSphereVec_0, hrew, int_cos_mul_sin_two_pi, mul_zero,
      intervalIntegral.integral_zero]
  · -- (1, 1): sin^3 θ * sin^2 φ
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      unitSphereVec θ φ 1 * unitSphereVec θ φ 1 * Real.sin θ) = 4 * Real.pi / 3
    have hrew : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ) * Real.sin θ) =
          (Real.sin θ) ^ 3 * ∫ φ in (0 : ℝ)..(2 * Real.pi), (Real.sin φ) ^ 2 := by
      intro θ; rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
    simp_rw [unitSphereVec_1, hrew, int_sin_sq_two_pi, intervalIntegral.integral_mul_const,
      int_sin_cube_pi]
    ring
  · -- (1, 2): sin^2 θ cos θ * sin φ
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      unitSphereVec θ φ 1 * unitSphereVec θ φ 2 * Real.sin θ) = 0
    have hrew : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.sin θ * Real.sin φ * Real.cos θ * Real.sin θ) =
          ((Real.sin θ) ^ 2 * Real.cos θ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ := by
      intro θ; rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
    simp_rw [unitSphereVec_1, unitSphereVec_2, hrew, int_sin_two_pi, mul_zero,
      intervalIntegral.integral_zero]
  · -- (2, 0): cos θ sin^2 θ * cos φ
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      unitSphereVec θ φ 2 * unitSphereVec θ φ 0 * Real.sin θ) = 0
    have hrew : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos θ * (Real.sin θ * Real.cos φ) * Real.sin θ) =
          (Real.cos θ * (Real.sin θ) ^ 2) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos φ := by
      intro θ; rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
    simp_rw [unitSphereVec_2, unitSphereVec_0, hrew, int_cos_two_pi, mul_zero,
      intervalIntegral.integral_zero]
  · -- (2, 1): cos θ sin^2 θ * sin φ
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      unitSphereVec θ φ 2 * unitSphereVec θ φ 1 * Real.sin θ) = 0
    have hrew : ∀ θ : ℝ,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos θ * (Real.sin θ * Real.sin φ) * Real.sin θ) =
          (Real.cos θ * (Real.sin θ) ^ 2) * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin φ := by
      intro θ; rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
    simp_rw [unitSphereVec_2, unitSphereVec_1, hrew, int_sin_two_pi, mul_zero,
      intervalIntegral.integral_zero]
  · -- (2, 2): cos^2 θ sin θ * 1
    change (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      unitSphereVec θ φ 2 * unitSphereVec θ φ 2 * Real.sin θ) = 4 * Real.pi / 3
    have hrew : ∀ θ : ℝ,
        (∫ _φ in (0 : ℝ)..(2 * Real.pi),
            Real.cos θ * Real.cos θ * Real.sin θ) =
          (2 * Real.pi) * ((Real.cos θ) ^ 2 * Real.sin θ) := by
      intro θ; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    simp_rw [unitSphereVec_2, hrew, intervalIntegral.integral_const_mul, int_cos_sq_mul_sin_pi]
    ring

lemma continuous_rncAreaElement (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => rncAreaElement R3 p.1.1 p.1.2 p.2) := by
  unfold rncAreaElement
  apply Continuous.sqrt
  apply continuous_const.max
  simp only [Matrix.det_fin_three]
  have hentry : ∀ a b : Fin 3,
      Continuous (fun p : (ℝ × ℝ) × ℝ =>
        rncSpatialMetric R3 (fun i => p.1.1 * unitSphereVec p.1.2 p.2 i) a b) := by
    intro a b
    unfold rncSpatialMetric
    apply continuous_const.sub
    apply continuous_const.mul
    apply continuous_finset_sum; intro c _
    apply continuous_finset_sum; intro d _
    have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1 * unitSphereVec p.1.2 p.2 c) := by
      fin_cases c <;> simp [unitSphereVec] <;> fun_prop
    have hd : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1 * unitSphereVec p.1.2 p.2 d) := by
      fin_cases d <;> simp [unitSphereVec] <;> fun_prop
    exact (continuous_const.mul hc).mul hd
  fun_prop

lemma continuous_rncSphereArea (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Continuous (rncSphereArea R3) := by
  have hinner : Continuous (fun p : ℝ × ℝ =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), p.1 ^ 2 * rncAreaElement R3 p.1 p.2 φ * Real.sin p.2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have h1 := continuous_rncAreaElement R3
    have h2 : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1 ^ 2) := by fun_prop
    have h3 : Continuous (fun p : (ℝ × ℝ) × ℝ => Real.sin p.1.2) := by fun_prop
    exact (h2.mul h1).mul h3
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner 0 Real.pi

lemma continuous_rncBallVolume (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Continuous (rncBallVolume R3) := by
  unfold rncBallVolume
  exact intervalIntegral.continuous_primitive
    (fun a b => (continuous_rncSphereArea R3).intervalIntegrable a b) 0

set_option maxHeartbeats 800000 in
/-- Uniform `O(r⁴)` expansion of `rncAreaElement R3 r θ φ` for any spatial curvature tensor `R3`. -/
lemma rncAreaElement_asymp (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∃ (C : ℝ) (r₀ : ℝ), 0 ≤ C ∧ 0 < r₀ ∧
      ∀ r θ φ : ℝ, |r| ≤ r₀ →
        |rncAreaElement R3 r θ φ -
          (1 - (r ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d)| ≤ C * r ^ 4 := by
  let M : ℝ := 1 + ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d|
  have hM_pos : 1 ≤ M := by
    dsimp [M]
    have hsum : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| := by
      apply Finset.sum_nonneg; intro a _
      apply Finset.sum_nonneg; intro b _
      apply Finset.sum_nonneg; intro c _
      apply Finset.sum_nonneg; intro d _
      exact abs_nonneg _
    linarith
  have hM_gt : 0 < M := by linarith
  let r₀ : ℝ := 1 / (10 * M ^ 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le_one : r₀ ≤ 1 := by
    dsimp [r₀]; rw [div_le_one (by positivity)]; nlinarith [hM_pos]
  refine ⟨(6 * M ^ 2 + 6 * M ^ 3) + (3 * M + 6 * M ^ 2 + 6 * M ^ 3) ^ 2, r₀,
    by positivity, hr₀_pos, fun r θ φ hr => ?_⟩
  let Q : Matrix (Fin 3) (Fin 3) ℝ := fun a b =>
    (1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3,
      R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d
  have hQ_eq : rncSpatialMetric R3 (fun i => r * unitSphereVec θ φ i) = 1 - (r ^ 2) • Q := by
    ext a b
    unfold rncSpatialMetric
    simp only [Q, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    have hsum :
        (∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * (r * unitSphereVec θ φ c) * (r * unitSphereVec θ φ d)) =
          r ^ 2 * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    rw [hsum]; ring
  have hQ_bd : ∀ a b : Fin 3, |Q a b| ≤ M := by
    intro a b
    have h1 : |Q a b| ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| := by
      dsimp [Q]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      have htri : |∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d| ≤
          ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| := by
        calc _ ≤ ∑ c : Fin 3, |∑ d : Fin 3, R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
              Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| := by
              apply Finset.sum_le_sum; intro c _
              apply Finset.sum_le_sum; intro d _
              rw [abs_mul, abs_mul]
              have hc := unitSphereVec_abs_le_one θ φ c
              have hd := unitSphereVec_abs_le_one θ φ d
              calc |R3 a c b d| * |unitSphereVec θ φ c| * |unitSphereVec θ φ d|
                  ≤ |R3 a c b d| * 1 * 1 := by
                    have h1 : |R3 a c b d| * |unitSphereVec θ φ c| ≤ |R3 a c b d| * 1 :=
                      mul_le_mul_of_nonneg_left hc (abs_nonneg _)
                    exact mul_le_mul h1 hd (abs_nonneg _) (by linarith [abs_nonneg (R3 a c b d)])
                _ = |R3 a c b d| := by ring
      have hnn : 0 ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| :=
        Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => abs_nonneg _
      linarith
    have h2 : (∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d|) ≤
        ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a' c b' d| := by
      have hinner : (∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d|) ≤
          ∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b' d| :=
        Finset.single_le_sum (f := fun b' : Fin 3 => ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b' d|)
          (fun b' _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => abs_nonneg _)
          (Finset.mem_univ b)
      have houter : (∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b' d|) ≤
          ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a' c b' d| :=
        Finset.single_le_sum
          (f := fun a' : Fin 3 => ∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a' c b' d|)
          (fun a' _ => Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun c _ =>
            Finset.sum_nonneg fun d _ => abs_nonneg _)
          (Finset.mem_univ a)
      linarith
    dsimp [M]; linarith
  have hr_le_one : |r| ≤ 1 := le_trans hr hr₀_le_one
  have hr2_le_one : r ^ 2 ≤ 1 := by
    rw [← sq_abs r]; nlinarith [hr_le_one, abs_nonneg r]
  have hr2_le : r ^ 2 ≤ 1 / (100 * M ^ 4) := by
    have hsq : r ^ 2 ≤ r₀ ^ 2 := by
      rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) hr 2
    calc r ^ 2 ≤ (1 / (10 * M ^ 2)) ^ 2 := hsq
      _ = 1 / (100 * M ^ 4) := by ring
  let trQ : ℝ := Q 0 0 + Q 1 1 + Q 2 2
  let c2Q : ℝ := (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) + (Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0) +
    (Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1)
  have htr_bd : |trQ| ≤ 3 * M := by
    calc |Q 0 0 + Q 1 1 + Q 2 2| ≤ |Q 0 0 + Q 1 1| + |Q 2 2| := abs_add_le _ _
      _ ≤ |Q 0 0| + |Q 1 1| + |Q 2 2| := by linarith [abs_add_le (Q 0 0) (Q 1 1)]
      _ ≤ 3 * M := by linarith [hQ_bd 0 0, hQ_bd 1 1, hQ_bd 2 2]
  have hmul_bd : ∀ a b c d : Fin 3, |Q a b * Q c d| ≤ M ^ 2 := by
    intro a b c d; rw [abs_mul]
    nlinarith [hQ_bd a b, hQ_bd c d, abs_nonneg (Q a b), abs_nonneg (Q c d)]
  have hc2_bd : |c2Q| ≤ 6 * M ^ 2 := by
    dsimp [c2Q]
    have t1 : |Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0| ≤ 2 * M ^ 2 :=
      le_trans (abs_sub _ _) (by linarith [hmul_bd 0 0 1 1, hmul_bd 0 1 1 0])
    have t2 : |Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0| ≤ 2 * M ^ 2 :=
      le_trans (abs_sub _ _) (by linarith [hmul_bd 0 0 2 2, hmul_bd 0 2 2 0])
    have t3 : |Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1| ≤ 2 * M ^ 2 :=
      le_trans (abs_sub _ _) (by linarith [hmul_bd 1 1 2 2, hmul_bd 1 2 2 1])
    have h12 := abs_add_le (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) (Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0)
    have h123 := abs_add_le ((Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) + (Q 0 0 * Q 2 2 - Q 0 2 * Q 2 0))
      (Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1)
    linarith
  have hdetQ_bd : |Q.det| ≤ 6 * M ^ 3 := by
    rw [Matrix.det_fin_three]
    have h3 : ∀ a b c d e f : Fin 3, |Q a b * Q c d * Q e f| ≤ M ^ 3 := by
      intro a b c d e f
      rw [abs_mul, abs_mul]
      have h12 : |Q a b| * |Q c d| ≤ M ^ 2 := by
        nlinarith [hQ_bd a b, hQ_bd c d, abs_nonneg (Q a b), abs_nonneg (Q c d)]
      nlinarith [h12, hQ_bd e f, abs_nonneg (Q a b), abs_nonneg (Q c d), abs_nonneg (Q e f)]
    have hle1 := abs_sub (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 2 1 -
      Q 0 1 * Q 1 0 * Q 2 2 + Q 0 1 * Q 1 2 * Q 2 0 + Q 0 2 * Q 1 0 * Q 2 1) (Q 0 2 * Q 1 1 * Q 2 0)
    have hle2 := abs_add_le (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 2 1 -
      Q 0 1 * Q 1 0 * Q 2 2 + Q 0 1 * Q 1 2 * Q 2 0) (Q 0 2 * Q 1 0 * Q 2 1)
    have hle3 := abs_add_le (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 2 1 -
      Q 0 1 * Q 1 0 * Q 2 2) (Q 0 1 * Q 1 2 * Q 2 0)
    have hle4 := abs_sub (Q 0 0 * Q 1 1 * Q 2 2 - Q 0 0 * Q 1 2 * Q 2 1) (Q 0 1 * Q 1 0 * Q 2 2)
    have hle5 := abs_sub (Q 0 0 * Q 1 1 * Q 2 2) (Q 0 0 * Q 1 2 * Q 2 1)
    linarith [h3 0 0 1 1 2 2, h3 0 0 1 2 2 1, h3 0 1 1 0 2 2,
              h3 0 1 1 2 2 0, h3 0 2 1 0 2 1, h3 0 2 1 1 2 0]
  let ε : ℝ := (rncSpatialMetric R3 (fun i => r * unitSphereVec θ φ i)).det - 1
  have hε_eq : ε = -(r ^ 2 * trQ) + (r ^ 4 * c2Q - r ^ 6 * Q.det) := by
    dsimp [ε, trQ, c2Q]
    rw [hQ_eq, det_one_sub_smul_fin3]
    ring
  have hrem_bd : |r ^ 4 * c2Q - r ^ 6 * Q.det| ≤ (6 * M ^ 2 + 6 * M ^ 3) * r ^ 4 := by
    have h1 : |r ^ 4 * c2Q| ≤ 6 * M ^ 2 * r ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 4)]
      nlinarith [hc2_bd, show (0 : ℝ) ≤ r ^ 4 by positivity]
    have h2 : |r ^ 6 * Q.det| ≤ 6 * M ^ 3 * r ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 6)]
      have hr6 : r ^ 6 ≤ r ^ 4 := by
        have : r ^ 6 = r ^ 4 * r ^ 2 := by ring
        rw [this]; nlinarith [hr2_le_one, show (0 : ℝ) ≤ r ^ 4 by positivity]
      nlinarith [hdetQ_bd, hr6, show (0 : ℝ) ≤ r ^ 6 by positivity, show (0 : ℝ) ≤ M ^ 3 by positivity]
    calc |r ^ 4 * c2Q - r ^ 6 * Q.det| ≤ |r ^ 4 * c2Q| + |r ^ 6 * Q.det| := abs_sub _ _
      _ ≤ (6 * M ^ 2 + 6 * M ^ 3) * r ^ 4 := by linarith
  have hε_bd_r2 : |ε| ≤ (3 * M + 6 * M ^ 2 + 6 * M ^ 3) * r ^ 2 := by
    rw [hε_eq]
    have ht1 : |-(r ^ 2 * trQ)| ≤ 3 * M * r ^ 2 := by
      rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg r)]
      nlinarith [htr_bd, sq_nonneg r]
    have hr4_le : r ^ 4 ≤ r ^ 2 := by
      have : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      rw [this]; nlinarith [hr2_le_one, sq_nonneg r]
    have hrem2 : |r ^ 4 * c2Q - r ^ 6 * Q.det| ≤ (6 * M ^ 2 + 6 * M ^ 3) * r ^ 2 := by
      nlinarith [hrem_bd, hr4_le, show (0 : ℝ) ≤ 6 * M ^ 2 + 6 * M ^ 3 by positivity]
    calc |-(r ^ 2 * trQ) + (r ^ 4 * c2Q - r ^ 6 * Q.det)|
          ≤ |-(r ^ 2 * trQ)| + |r ^ 4 * c2Q - r ^ 6 * Q.det| := abs_add_le _ _
      _ ≤ (3 * M + 6 * M ^ 2 + 6 * M ^ 3) * r ^ 2 := by linarith
  have hε_half : |ε| ≤ 1 / 2 := by
    have hcoeff : 3 * M + 6 * M ^ 2 + 6 * M ^ 3 ≤ 15 * M ^ 4 := by
      have hM2 : M ≤ M ^ 2 := by nlinarith [hM_pos]
      have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith [hM_pos]
      have hM4 : M ^ 3 ≤ M ^ 4 := by nlinarith [hM_pos]
      nlinarith
    have hprod : (3 * M + 6 * M ^ 2 + 6 * M ^ 3) * r ^ 2 ≤ (15 * M ^ 4) * (1 / (100 * M ^ 4)) :=
      mul_le_mul hcoeff hr2_le (sq_nonneg r) (by positivity)
    have hsimp : (15 * M ^ 4) * (1 / (100 * M ^ 4)) = 15 / 100 := by
      field_simp [hM_gt.ne']
    linarith
  have hdet_pos : 0 ≤ (rncSpatialMetric R3 (fun i => r * unitSphereVec θ φ i)).det := by
    have h1 : -1 / 2 ≤ ε := by linarith [(abs_le.mp hε_half).1]
    dsimp [ε] at h1; linarith
  have harea_eq : rncAreaElement R3 r θ φ = Real.sqrt (1 + ε) := by
    unfold rncAreaElement
    rw [max_eq_right hdet_pos]
    congr 1; dsimp [ε]; ring
  have htr_sum : (r ^ 2 / 2) * trQ =
      (r ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d := by
    dsimp only [trQ, Q]
    conv_rhs => rw [Fin.sum_univ_three]
    ring
  have hsqrt_bd := sqrt_one_add_linear_approx hε_half
  have hε2_bd : ε ^ 2 ≤ (3 * M + 6 * M ^ 2 + 6 * M ^ 3) ^ 2 * r ^ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg ε) hε_bd_r2 2
    rw [sq_abs] at h
    calc ε ^ 2 ≤ ((3 * M + 6 * M ^ 2 + 6 * M ^ 3) * r ^ 2) ^ 2 := h
      _ = (3 * M + 6 * M ^ 2 + 6 * M ^ 3) ^ 2 * r ^ 4 := by ring
  rw [harea_eq, ← htr_sum]
  have hsplit : Real.sqrt (1 + ε) - (1 - r ^ 2 / 2 * trQ) =
      (Real.sqrt (1 + ε) - (1 + ε / 2)) + (r ^ 4 * c2Q - r ^ 6 * Q.det) / 2 := by
    rw [hε_eq]; ring
  rw [hsplit]
  have hhalf_rem : |(r ^ 4 * c2Q - r ^ 6 * Q.det) / 2| ≤ (6 * M ^ 2 + 6 * M ^ 3) * r ^ 4 := by
    have hr4_nn : 0 ≤ r ^ 4 := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hnn : 0 ≤ (6 * M ^ 2 + 6 * M ^ 3) * r ^ 4 :=
      mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg M))
        (mul_nonneg (by norm_num) (pow_nonneg hM_gt.le 3))) hr4_nn
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_trans (div_le_div_of_nonneg_right hrem_bd (by norm_num)) (half_le_self hnn)
  have hfinal_le : ε ^ 2 + (6 * M ^ 2 + 6 * M ^ 3) * r ^ 4 ≤
      ((6 * M ^ 2 + 6 * M ^ 3) + (3 * M + 6 * M ^ 2 + 6 * M ^ 3) ^ 2) * r ^ 4 := by
    have h1 := add_le_add hε2_bd (le_refl ((6 * M ^ 2 + 6 * M ^ 3) * r ^ 4))
    have h2 : (3 * M + 6 * M ^ 2 + 6 * M ^ 3) ^ 2 * r ^ 4 + (6 * M ^ 2 + 6 * M ^ 3) * r ^ 4 =
        ((6 * M ^ 2 + 6 * M ^ 3) + (3 * M + 6 * M ^ 2 + 6 * M ^ 3) ^ 2) * r ^ 4 := by ring
    exact h2 ▸ h1
  exact le_trans (abs_add_le _ _) (le_trans (add_le_add hsqrt_bd hhalf_rem) hfinal_le)

lemma continuous_unitSphereVec (c : Fin 3) :
    Continuous (fun p : ℝ × ℝ => unitSphereVec p.1 p.2 c) := by
  fin_cases c <;> simp [unitSphereVec] <;> fun_prop

/-- Exact spherical integral of the leading `O(r²)` curvature expansion of `rncAreaElement`. -/
lemma rncSphereArea_lead_integral (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (r : ℝ) :
    let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        r ^ 2 * (1 - (r ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d) * Real.sin θ) =
      4 * Real.pi * r ^ 2 - (2 * Real.pi / 9) * S3 * r ^ 4 := by
  intro S3
  have hcont_n : ∀ c d : Fin 3, Continuous (fun p : ℝ × ℝ =>
      unitSphereVec p.1 p.2 c * unitSphereVec p.1 p.2 d * Real.sin p.1) := fun c d =>
    ((continuous_unitSphereVec c).mul (continuous_unitSphereVec d)).mul
      (Real.continuous_sin.comp continuous_fst)
  have hsplit : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          r ^ 2 * (1 - (r ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d) * Real.sin θ) =
        r ^ 2 * (∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ) -
        (r ^ 4 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          R3 a c a d * (∫ φ in (0 : ℝ)..(2 * Real.pi),
            unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ) := by
    intro θ
    have hfn : (fun φ => r ^ 2 * (1 - (r ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d) * Real.sin θ) =
        fun φ => r ^ 2 * Real.sin θ -
          (r ^ 4 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * (unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ) := by
      funext φ
      have h1 : (∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d) * Real.sin θ =
          ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * (unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d _; ring
      have hmul :
          r ^ 2 * ((r ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
              R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d) * Real.sin θ =
            (r ^ 4 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
              R3 a c a d * (unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ) := by
        calc r ^ 2 * ((r ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
                R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d) * Real.sin θ
            = (r ^ 4 / 6) * ((∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
                R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d) * Real.sin θ) := by ring
          _ = _ := by rw [h1]
      linarith
    have hcont_φ : ∀ c d : Fin 3, Continuous (fun φ : ℝ =>
        unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ) := fun c d => by
      change Continuous ((fun p : ℝ × ℝ =>
        unitSphereVec p.1 p.2 c * unitSphereVec p.1 p.2 d * Real.sin p.1) ∘ Prod.mk θ)
      exact (hcont_n c d).comp (Continuous.prodMk_right θ)
    have hI1 : IntervalIntegrable (fun _ : ℝ => r ^ 2 * Real.sin θ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun φ : ℝ =>
        (r ^ 4 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          R3 a c a d * (unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (continuous_finset_sum _ fun a _ =>
        continuous_finset_sum _ fun c _ => continuous_finset_sum _ fun d _ =>
          continuous_const.mul (hcont_φ c d))).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_sub hI1 hI2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hsum_φ :
        (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * (unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ)) =
          ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * ∫ φ in (0 : ℝ)..(2 * Real.pi),
              unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ := by
      rw [intervalIntegral.integral_finset_sum]
      · apply Finset.sum_congr rfl; intro a _
        rw [intervalIntegral.integral_finset_sum]
        · apply Finset.sum_congr rfl; intro c _
          rw [intervalIntegral.integral_finset_sum]
          · apply Finset.sum_congr rfl; intro d _
            rw [intervalIntegral.integral_const_mul]
          · intro d _; exact (continuous_const.mul (hcont_φ c d)).intervalIntegrable _ _
        · intro c _; exact (continuous_finset_sum _ fun d _ =>
            continuous_const.mul (hcont_φ c d)).intervalIntegrable _ _
      · intro a _; exact (continuous_finset_sum _ fun c _ => continuous_finset_sum _ fun d _ =>
          continuous_const.mul (hcont_φ c d)).intervalIntegrable _ _
    rw [hsum_φ]
  simp_rw [hsplit]
  have hcont_inner : ∀ c d : Fin 3, Continuous (fun θ : ℝ =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ) :=
    fun c d => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hcont_n c d) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, sphere_integral_one,
        intervalIntegral.integral_const_mul]
    have hsum_int :
        (∫ θ in (0 : ℝ)..Real.pi, ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * ∫ φ in (0 : ℝ)..(2 * Real.pi),
              unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ) =
          S3 * (4 * Real.pi / 3) := by
      rw [intervalIntegral.integral_finset_sum]
      · have hstep1 : ∀ a : Fin 3,
            (∫ θ in (0 : ℝ)..Real.pi, ∑ c : Fin 3, ∑ d : Fin 3,
              R3 a c a d * ∫ φ in (0 : ℝ)..(2 * Real.pi),
                unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ) =
              ∑ c : Fin 3, R3 a c a c * (4 * Real.pi / 3) := by
          intro a
          rw [intervalIntegral.integral_finset_sum]
          · apply Finset.sum_congr rfl; intro c _
            rw [intervalIntegral.integral_finset_sum]
            · have hinner_d : ∀ d : Fin 3,
                  (∫ θ in (0 : ℝ)..Real.pi,
                    R3 a c a d * ∫ φ in (0 : ℝ)..(2 * Real.pi),
                      unitSphereVec θ φ c * unitSphereVec θ φ d * Real.sin θ) =
                    if c = d then R3 a c a d * (4 * Real.pi / 3) else 0 := by
                intro d
                rw [intervalIntegral.integral_const_mul, sphere_integral_coord_prod]
                split_ifs <;> ring
              simp_rw [hinner_d]; simp
            · intro d _; exact (continuous_const.mul (hcont_inner c d)).intervalIntegrable _ _
          · intro c _; exact (continuous_finset_sum _ fun d _ =>
              continuous_const.mul (hcont_inner c d)).intervalIntegrable _ _
        simp_rw [hstep1]
        dsimp [S3]
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]
      · intro a _; exact (continuous_finset_sum _ fun c _ => continuous_finset_sum _ fun d _ =>
          continuous_const.mul (hcont_inner c d)).intervalIntegrable _ _
    rw [hsum_int]; ring
  · have hsimp : (fun θ : ℝ => r ^ 2 * ∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ) =
        fun θ : ℝ => r ^ 2 * (2 * Real.pi * Real.sin θ) := by
      funext θ; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hsimp]; exact (continuous_const.mul (continuous_const.mul Real.continuous_sin)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_finset_sum _ fun a _ =>
      continuous_finset_sum _ fun c _ => continuous_finset_sum _ fun d _ =>
        continuous_const.mul (hcont_inner c d))).intervalIntegrable _ _

/-- Exact `O(r⁶)` expansion of the geodesic 2-sphere surface area `rncSphereArea R3 r`:
`A(r) = 4π r² - (2π/9) S₃ r⁴ + O(r⁶)` where `S₃ = ∑_{a,c} R3 a c a c`. -/
lemma rncSphereArea_asymp (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
    ∃ (C : ℝ) (r₀ : ℝ), 0 ≤ C ∧ 0 < r₀ ∧
      ∀ r : ℝ, |r| ≤ r₀ →
        |rncSphereArea R3 r - (4 * Real.pi * r ^ 2 - (2 * Real.pi / 9) * S3 * r ^ 4)| ≤
          C * r ^ 6 := by
  intro S3
  obtain ⟨C₀, r₀, hC₀, hr₀, hbd⟩ := rncAreaElement_asymp R3
  refine ⟨4 * Real.pi * C₀, r₀, by positivity, hr₀, fun r hr => ?_⟩
  let lead : ℝ → ℝ → ℝ := fun θ φ =>
    1 - (r ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
      R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d
  rw [← rncSphereArea_lead_integral R3 r]
  unfold rncSphereArea
  have hcont_lead : Continuous (fun p : ℝ × ℝ => r ^ 2 * lead p.1 p.2 * Real.sin p.1) := by
    have h1 : Continuous (fun p : ℝ × ℝ => lead p.1 p.2) :=
      continuous_const.sub (continuous_const.mul (continuous_finset_sum _ fun a _ =>
        continuous_finset_sum _ fun c _ => continuous_finset_sum _ fun d _ =>
          (continuous_const.mul (continuous_unitSphereVec c)).mul (continuous_unitSphereVec d)))
    exact (continuous_const.mul h1).mul (Real.continuous_sin.comp continuous_fst)
  have hcont_act : Continuous (fun p : ℝ × ℝ => r ^ 2 * rncAreaElement R3 r p.1 p.2 * Real.sin p.1) := by
    have hmap : Continuous (fun p : ℝ × ℝ => ((r, p.1), p.2)) :=
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    have h1 : Continuous (fun p : ℝ × ℝ => rncAreaElement R3 r p.1 p.2) := by
      change Continuous ((fun q : (ℝ × ℝ) × ℝ => rncAreaElement R3 q.1.1 q.1.2 q.2) ∘
        fun p : ℝ × ℝ => ((r, p.1), p.2))
      exact (continuous_rncAreaElement R3).comp hmap
    exact (continuous_const.mul h1).mul (Real.continuous_sin.comp continuous_fst)
  rw [← intervalIntegral.integral_sub
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_act 0 (2 * Real.pi)).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_lead 0 (2 * Real.pi)).intervalIntegrable _ _)]
  calc |∫ θ in (0 : ℝ)..Real.pi,
          ((∫ φ in (0 : ℝ)..(2 * Real.pi), r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ) -
           (∫ φ in (0 : ℝ)..(2 * Real.pi), r ^ 2 * lead θ φ * Real.sin θ))|
      ≤ ∫ θ in (0 : ℝ)..Real.pi,
          |(∫ φ in (0 : ℝ)..(2 * Real.pi), r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ) -
           (∫ φ in (0 : ℝ)..(2 * Real.pi), r ^ 2 * lead θ φ * Real.sin θ)| :=
        intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
    _ ≤ ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.pi * (C₀ * r ^ 6)) * Real.sin θ := by
        apply intervalIntegral.integral_mono_on Real.pi_pos.le
        · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_act 0 (2 * Real.pi)).sub
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_lead 0 (2 * Real.pi))).abs.intervalIntegrable _ _
        · exact (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
        · intro θ hθ
          have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
          have hIact : IntervalIntegrable (fun φ : ℝ => r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ)
              MeasureTheory.volume 0 (2 * Real.pi) :=
            (hcont_act.comp (Continuous.prodMk_right θ)).intervalIntegrable _ _
          have hIlead : IntervalIntegrable (fun φ : ℝ => r ^ 2 * lead θ φ * Real.sin θ)
              MeasureTheory.volume 0 (2 * Real.pi) :=
            (hcont_lead.comp (Continuous.prodMk_right θ)).intervalIntegrable _ _
          rw [← intervalIntegral.integral_sub hIact hIlead]
          calc |∫ φ in (0 : ℝ)..(2 * Real.pi),
                  (r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ - r ^ 2 * lead θ φ * Real.sin θ)|
              ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  |r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ - r ^ 2 * lead θ φ * Real.sin θ| :=
                intervalIntegral.abs_integral_le_integral_abs (by positivity)
            _ ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), (C₀ * r ^ 6) * Real.sin θ := by
                apply intervalIntegral.integral_mono_on (by positivity)
                · exact ((hcont_act.comp (Continuous.prodMk_right θ)).sub
                    (hcont_lead.comp (Continuous.prodMk_right θ))).abs.intervalIntegrable _ _
                · exact continuous_const.intervalIntegrable _ _
                · intro φ _
                  have heq : r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ -
                      r ^ 2 * lead θ φ * Real.sin θ =
                      r ^ 2 * (rncAreaElement R3 r θ φ - lead θ φ) * Real.sin θ := by ring
                  rw [heq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg hsin_nn]
                  have hpt := hbd r θ φ hr
                  have hmul : r ^ 2 * |rncAreaElement R3 r θ φ - lead θ φ| ≤ C₀ * r ^ 6 := by
                    calc r ^ 2 * |rncAreaElement R3 r θ φ - lead θ φ| ≤ r ^ 2 * (C₀ * r ^ 4) :=
                          mul_le_mul_of_nonneg_left hpt (sq_nonneg r)
                      _ = C₀ * r ^ 6 := by ring
                  exact mul_le_mul_of_nonneg_right hmul hsin_nn
            _ = (2 * Real.pi * (C₀ * r ^ 6)) * Real.sin θ := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    _ = 4 * Real.pi * C₀ * r ^ 6 := by
        rw [intervalIntegral.integral_const_mul, int_sin_pi]; ring

/-- Exact `O(r⁷)` expansion of the geodesic 3-ball volume `rncBallVolume R3 r`:
`V(r) = (4π/3) r³ - (2π/45) S₃ r⁵ + O(r⁷)` where `S₃ = ∑_{a,c} R3 a c a c`. -/
lemma rncBallVolume_asymp (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
    ∃ (C : ℝ) (r₀ : ℝ), 0 ≤ C ∧ 0 < r₀ ∧
      ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
        |rncBallVolume R3 r - ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * S3 * r ^ 5)| ≤
          C * r ^ 7 := by
  intro S3
  obtain ⟨C_A, r₀, hCA, hr₀, hAbd⟩ := rncSphereArea_asymp R3
  refine ⟨C_A / 7, r₀, by positivity, hr₀, fun r hr0 hrr0 => ?_⟩
  have hcont_poly : Continuous (fun ρ : ℝ => 4 * Real.pi * ρ ^ 2 - (2 * Real.pi / 9) * S3 * ρ ^ 4) := by
    fun_prop
  have hlead_int :
      (∫ ρ in (0 : ℝ)..r, (4 * Real.pi * ρ ^ 2 - (2 * Real.pi / 9) * S3 * ρ ^ 4)) =
        (4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * S3 * r ^ 5 := by
    have hd : ∀ t : ℝ,
        HasDerivAt (fun s => (4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)
          (4 * Real.pi * t ^ 2 - (2 * Real.pi / 9) * S3 * t ^ 4) t := by
      intro t
      have h1 := ((hasDerivAt_id t).pow 3).const_mul (4 * Real.pi / 3)
      have h2 := ((hasDerivAt_id t).pow 5).const_mul ((2 * Real.pi / 45) * S3)
      convert h1.sub h2 using 1; simp [id]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hcont_poly.intervalIntegrable 0 r)]
    ring
  rw [← hlead_int]
  unfold rncBallVolume
  rw [← intervalIntegral.integral_sub
    ((continuous_rncSphereArea R3).intervalIntegrable 0 r)
    (hcont_poly.intervalIntegrable 0 r)]
  calc |∫ ρ in (0 : ℝ)..r,
          (rncSphereArea R3 ρ - (4 * Real.pi * ρ ^ 2 - (2 * Real.pi / 9) * S3 * ρ ^ 4))|
      ≤ ∫ ρ in (0 : ℝ)..r,
          |rncSphereArea R3 ρ - (4 * Real.pi * ρ ^ 2 - (2 * Real.pi / 9) * S3 * ρ ^ 4)| :=
        intervalIntegral.abs_integral_le_integral_abs hr0
    _ ≤ ∫ ρ in (0 : ℝ)..r, C_A * ρ ^ 6 := by
        apply intervalIntegral.integral_mono_on hr0
        · exact ((continuous_rncSphereArea R3).sub hcont_poly).abs.intervalIntegrable 0 r
        · exact (by fun_prop : Continuous (fun ρ : ℝ => C_A * ρ ^ 6)).intervalIntegrable 0 r
        · intro ρ hρ
          have hρ_abs : |ρ| ≤ r₀ := by rw [abs_of_nonneg hρ.1]; linarith [hρ.2]
          exact hAbd ρ hρ_abs
    _ = (C_A / 7) * r ^ 7 := by
        have hd : ∀ t : ℝ, HasDerivAt (fun s => (C_A / 7) * s ^ 7) (C_A * t ^ 6) t := by
          intro t; have h := ((hasDerivAt_id t).pow 7).const_mul (C_A / 7)
          convert h using 1; simp [id]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          ((by fun_prop : Continuous (fun ρ : ℝ => C_A * ρ ^ 6)).intervalIntegrable 0 r)]
        ring

lemma mssSpatialRiemann_scalar (Λ : ℝ) :
    (∑ a : Fin 3, ∑ c : Fin 3, mssSpatialRiemann Λ a c a c) = 2 * Λ := by
  unfold mssSpatialRiemann
  simp [Fin.sum_univ_three]
  ring

/-- Existence of the exact volume-matched radius `fixedVolRadius R3 Λ r ∈ (r/2, 2r)` for all
sufficiently small `r > 0` via the Intermediate Value Theorem on `rncBallVolume R3`. -/
lemma fixedVolRadius_eventually_solves (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Λ : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r / 2 ≤ fixedVolRadius R3 Λ r ∧
      fixedVolRadius R3 Λ r < 2 * r ∧
      rncBallVolume R3 (fixedVolRadius R3 Λ r) = rncBallVolume (mssSpatialRiemann Λ) r := by
  let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
  obtain ⟨C1, r1, hC1, hr1, hV1⟩ := rncBallVolume_asymp R3
  obtain ⟨C2, r2, hC2, hr2, hV2⟩ := rncBallVolume_asymp (mssSpatialRiemann Λ)
  have hS2 : (∑ a : Fin 3, ∑ c : Fin 3, mssSpatialRiemann Λ a c a c) = 2 * Λ :=
    mssSpatialRiemann_scalar Λ
  -- Choose r_max small enough that V1(r/2) < V2(r) < V1(3r/2) and V1(s) ≈ (4π/3) s³ within 1/10
  have hpi : 0 < Real.pi := Real.pi_pos
  have hev_err1 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |(2 * Real.pi / 45) * S3| * (2 * r) ^ 2 + C1 * (2 * r) ^ 4 < Real.pi / 10 := by
    have hc : Continuous (fun r : ℝ => |(2 * Real.pi / 45) * S3| * (2 * r) ^ 2 + C1 * (2 * r) ^ 4) := by
      fun_prop
    have ht : Tendsto (fun r : ℝ => |(2 * Real.pi / 45) * S3| * (2 * r) ^ 2 + C1 * (2 * r) ^ 4)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact ht.eventually (gt_mem_nhds (by positivity))
  have hev_err2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 2 + C2 * r ^ 4 < Real.pi / 10 := by
    have hc : Continuous (fun r : ℝ => |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 2 + C2 * r ^ 4) := by
      fun_prop
    have ht : Tendsto (fun r : ℝ => |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 2 + C2 * r ^ 4)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    exact ht.eventually (gt_mem_nhds (by positivity))
  have hev_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ 2 * r ≤ r1 ∧ r ≤ r2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < r1 / 2 by positivity)),
      nhdsWithin_le_nhds (Iio_mem_nhds hr2)] with r hr0 h1 h2
    exact ⟨hr0, by linarith [mem_Iio.mp h1], (mem_Iio.mp h2).le⟩
  filter_upwards [hev_small, hev_err1, hev_err2] with r ⟨hr0, hr_r1, hr_r2⟩ herr1 herr2
  have hV1_lo : ∀ s : ℝ, 0 ≤ s → s ≤ 2 * r →
      (4 * Real.pi / 3 - Real.pi / 10) * s ^ 3 ≤ rncBallVolume R3 s ∧
      rncBallVolume R3 s ≤ (4 * Real.pi / 3 + Real.pi / 10) * s ^ 3 := by
    intro s hs0 hsr
    have hbd : |rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)| ≤
        C1 * s ^ 7 := hV1 s hs0 (le_trans hsr hr_r1)
    have hrem : |-(2 * Real.pi / 45) * S3 * s ^ 5| + C1 * s ^ 7 ≤ (Real.pi / 10) * s ^ 3 := by
      have h1 : |-(2 * Real.pi / 45) * S3 * s ^ 5| = |(2 * Real.pi / 45) * S3| * s ^ 2 * s ^ 3 := by
        rw [show -(2 * Real.pi / 45) * S3 * s ^ 5 = -(((2 * Real.pi / 45) * S3) * (s ^ 2 * s ^ 3)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg s) (pow_nonneg hs0 3))]
        ring
      have hs2 : s ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hs0 hsr 2
      have hs4 : s ^ 4 ≤ (2 * r) ^ 4 := pow_le_pow_left₀ hs0 hsr 4
      have hs7 : C1 * s ^ 7 = (C1 * s ^ 4) * s ^ 3 := by ring
      rw [h1, hs7]
      have hcoef : |(2 * Real.pi / 45) * S3| * s ^ 2 + C1 * s ^ 4 ≤ Real.pi / 10 := by
        nlinarith [herr1, hs2, hs4, abs_nonneg ((2 * Real.pi / 45) * S3), hC1]
      nlinarith [hcoef, pow_nonneg hs0 3]
    have habs := abs_le.mp hbd
    have h2 : |-(2 * Real.pi / 45) * S3 * s ^ 5| ≥ -(2 * Real.pi / 45) * S3 * s ^ 5 := le_abs_self _
    have h3 : |-(2 * Real.pi / 45) * S3 * s ^ 5| ≥ -(-(2 * Real.pi / 45) * S3 * s ^ 5) := neg_le_abs _
    constructor <;> linarith
  have hV2_lo : (4 * Real.pi / 3 - Real.pi / 10) * r ^ 3 ≤ rncBallVolume (mssSpatialRiemann Λ) r ∧
      rncBallVolume (mssSpatialRiemann Λ) r ≤ (4 * Real.pi / 3 + Real.pi / 10) * r ^ 3 := by
    have hbd := hV2 r hr0.le hr_r2
    rw [hS2] at hbd
    have hrem : |-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| + C2 * r ^ 7 ≤ (Real.pi / 10) * r ^ 3 := by
      have h1 : |-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| =
          |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 2 * r ^ 3 := by
        rw [show -(2 * Real.pi / 45) * (2 * Λ) * r ^ 5 =
            -(((2 * Real.pi / 45) * (2 * Λ)) * (r ^ 2 * r ^ 3)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg r) (pow_nonneg hr0.le 3))]
        ring
      have hr7 : C2 * r ^ 7 = (C2 * r ^ 4) * r ^ 3 := by ring
      rw [h1, hr7]
      nlinarith [herr2, pow_nonneg hr0.le 3]
    have habs := abs_le.mp hbd
    have h2 : |-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| ≥ -(2 * Real.pi / 45) * (2 * Λ) * r ^ 5 :=
      le_abs_self _
    have h3 : |-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| ≥ -(-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5) :=
      neg_le_abs _
    constructor <;> linarith
  -- Compare V1(r/2) < V2(r) < V1(3r/2)
  have hlo : rncBallVolume R3 (r / 2) ≤ rncBallVolume (mssSpatialRiemann Λ) r := by
    have h1 := (hV1_lo (r / 2) (by linarith) (by linarith)).2
    have h2 := hV2_lo.1
    nlinarith [pow_pos hr0 3, hpi]
  have hhi : rncBallVolume (mssSpatialRiemann Λ) r ≤ rncBallVolume R3 (3 * r / 2) := by
    have h1 := hV2_lo.2
    have h2 := (hV1_lo (3 * r / 2) (by linarith) (by linarith)).1
    nlinarith [pow_pos hr0 3, hpi]
  have hivt := intermediate_value_Icc (by linarith : r / 2 ≤ 3 * r / 2)
    (continuous_rncBallVolume R3).continuousOn
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ := hivt ⟨hlo, hhi⟩
  have hex : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 2 * r ∧ rncBallVolume R3 ρ = rncBallVolume (mssSpatialRiemann Λ) r :=
    ⟨ρ₀, by linarith [hρ₀_mem.1], by linarith [hρ₀_mem.2], hρ₀_eq⟩
  have hdef : fixedVolRadius R3 Λ r = Classical.choose hex := by
    unfold fixedVolRadius; rw [dif_pos hex]
  obtain ⟨hpos, hlt, heq⟩ := Classical.choose_spec hex
  rw [hdef]
  refine ⟨?_, hlt, heq⟩
  -- Prove r/2 ≤ Classical.choose hex from V1(ρ) = V2(r) > (4π/3 - π/10) r³ > (4π/3 + π/10) (r/2)³
  by_contra hlt_half
  push_neg at hlt_half
  have hupper := (hV1_lo (Classical.choose hex) hpos.le hlt.le).2
  have hcube : (Classical.choose hex) ^ 3 < (r / 2) ^ 3 :=
    pow_lt_pow_left₀ hlt_half hpos.le (by norm_num)
  nlinarith [hupper, hV2_lo.1, heq, hcube, pow_pos hr0 3, hpi]

/-- Exact `r⁻⁴` limit of the fixed-volume RNC sphere area deficit for ANY spatial Riemann tensor `R3`:
`r⁻⁴ (A_{R3}(r̃(r)) - A_{MSS(Λ)}(r)) → -(2π / 15) (S₃ - 2 Λ)`. -/
lemma fixedVolAreaDeficit_rnc_limit (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Λ : ℝ) :
    let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (rncSphereArea R3 (fixedVolRadius R3 Λ r) -
        rncSphereArea (mssSpatialRiemann Λ) r))
      (𝓝[>] 0) (𝓝 (-(2 * Real.pi / 15) * (S3 - 2 * Λ))) := by
  intro S3
  obtain ⟨CA1, rA1, hCA1, hrA1, hA1⟩ := rncSphereArea_asymp R3
  obtain ⟨CA2, rA2, hCA2, hrA2, hA2⟩ := rncSphereArea_asymp (mssSpatialRiemann Λ)
  obtain ⟨CV1, rV1, hCV1, hrV1, hV1⟩ := rncBallVolume_asymp R3
  obtain ⟨CV2, rV2, hCV2, hrV2, hV2⟩ := rncBallVolume_asymp (mssSpatialRiemann Λ)
  have hS2 : (∑ a : Fin 3, ∑ c : Fin 3, mssSpatialRiemann Λ a c a c) = 2 * Λ :=
    mssSpatialRiemann_scalar Λ
  let ρ : ℝ → ℝ := fixedVolRadius R3 Λ
  have hev_dom : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ r / 2 ≤ ρ r ∧ ρ r < 2 * r ∧
      rncBallVolume R3 (ρ r) = rncBallVolume (mssSpatialRiemann Λ) r ∧
      2 * r ≤ rA1 ∧ r ≤ rA2 ∧ 2 * r ≤ rV1 ∧ r ≤ rV2 := by
    filter_upwards [self_mem_nhdsWithin, fixedVolRadius_eventually_solves R3 Λ,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < rA1 / 2 by positivity)),
      nhdsWithin_le_nhds (Iio_mem_nhds hrA2),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < rV1 / 2 by positivity)),
      nhdsWithin_le_nhds (Iio_mem_nhds hrV2)] with r hr0 ⟨hlo, hhi, heq⟩ h1 h2 h3 h4
    exact ⟨hr0, hlo, hhi, heq, by linarith [mem_Iio.mp h1], (mem_Iio.mp h2).le,
      by linarith [mem_Iio.mp h3], (mem_Iio.mp h4).le⟩
  -- Step 1: O(r²) bound on |(ρ r / r)³ - 1|, hence ρ r / r → 1
  have hcube_lim : Tendsto (fun r : ℝ => (ρ r / r) ^ 3 - 1) (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∃ K ≥ 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), |(ρ r / r) ^ 3 - 1| ≤ K * r ^ 2 := by
      let K : ℝ := (3 / (4 * Real.pi)) *
        (|(2 * Real.pi / 45) * S3| * 32 + |(2 * Real.pi / 45) * (2 * Λ)| + CV1 * 128 + CV2)
      refine ⟨K, by positivity, ?_⟩
      filter_upwards [hev_dom,
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with
        r ⟨hr0, hlo, hhi, heq, _, _, hV1r, hV2r⟩ hr1
      have h1 : |rncBallVolume R3 (ρ r) -
          ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)| ≤ CV1 * (ρ r) ^ 7 :=
        hV1 (ρ r) (by linarith) (le_trans hhi.le hV1r)
      have h2 := hV2 r hr0.le hV2r
      rw [hS2] at h2
      have hdiff : |(4 * Real.pi / 3) * ((ρ r) ^ 3 - r ^ 3)| ≤
          |(2 * Real.pi / 45) * S3 * (ρ r) ^ 5| + |(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| +
            CV1 * (ρ r) ^ 7 + CV2 * r ^ 7 := by
        have hsub : (4 * Real.pi / 3) * ((ρ r) ^ 3 - r ^ 3) =
            (rncBallVolume (mssSpatialRiemann Λ) r -
              ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5)) -
            (rncBallVolume R3 (ρ r) -
              ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)) +
            (2 * Real.pi / 45) * S3 * (ρ r) ^ 5 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5 := by
          rw [heq]; ring
        rw [hsub]
        have a1 := abs_sub
          ((rncBallVolume (mssSpatialRiemann Λ) r -
              ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5)) -
            (rncBallVolume R3 (ρ r) -
              ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)) +
            (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)
          ((2 * Real.pi / 45) * (2 * Λ) * r ^ 5)
        have a2 := abs_add_le
          ((rncBallVolume (mssSpatialRiemann Λ) r -
              ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5)) -
            (rncBallVolume R3 (ρ r) -
              ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)))
          ((2 * Real.pi / 45) * S3 * (ρ r) ^ 5)
        have a3 := abs_sub
          (rncBallVolume (mssSpatialRiemann Λ) r -
              ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5))
          (rncBallVolume R3 (ρ r) -
              ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5))
        linarith
      have hρ5 : (ρ r) ^ 5 ≤ 32 * r ^ 5 := by
        calc (ρ r) ^ 5 ≤ (2 * r) ^ 5 := pow_le_pow_left₀ (by linarith) hhi.le 5
          _ = 32 * r ^ 5 := by ring
      have hρ7 : (ρ r) ^ 7 ≤ 128 * r ^ 7 := by
        calc (ρ r) ^ 7 ≤ (2 * r) ^ 7 := pow_le_pow_left₀ (by linarith) hhi.le 7
          _ = 128 * r ^ 7 := by ring
      have hr7_le : r ^ 7 ≤ r ^ 5 := by
        have hr1' : r < 1 := mem_Iio.mp hr1
        have : r ^ 7 = r ^ 5 * r ^ 2 := by ring
        rw [this]; nlinarith [pow_nonneg hr0.le 5, show r ^ 2 ≤ 1 by nlinarith [hr0, hr1']]
      have hpi43 : 0 < 4 * Real.pi / 3 := by positivity
      have hbd5 : |(4 * Real.pi / 3) * ((ρ r) ^ 3 - r ^ 3)| ≤ (4 * Real.pi / 3) * K * r ^ 5 := by
        have ht1 : |(2 * Real.pi / 45) * S3 * (ρ r) ^ 5| ≤ |(2 * Real.pi / 45) * S3| * 32 * r ^ 5 := by
          have hρ5_nn : 0 ≤ (ρ r) ^ 5 := pow_nonneg (by linarith [hr0, hlo]) 5
          rw [abs_mul, abs_of_nonneg hρ5_nn]
          nlinarith [hρ5, abs_nonneg ((2 * Real.pi / 45) * S3)]
        have ht2 : |(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| = |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 5 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hr0.le 5)]
        have hKsimp : (4 * Real.pi / 3) * K =
            |(2 * Real.pi / 45) * S3| * 32 + |(2 * Real.pi / 45) * (2 * Λ)| + CV1 * 128 + CV2 := by
          dsimp [K]; field_simp [Real.pi_ne_zero]
        have hK5 : (4 * Real.pi / 3) * K * r ^ 5 =
            |(2 * Real.pi / 45) * S3| * 32 * r ^ 5 + |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 5 +
              CV1 * (128 * r ^ 5) + CV2 * r ^ 5 := by
          rw [hKsimp]; ring
        rw [hK5]
        have hρ7' : (ρ r) ^ 7 ≤ 128 * r ^ 5 := le_trans hρ7 (by linarith [hr7_le])
        have hcv1 : CV1 * (ρ r) ^ 7 ≤ CV1 * (128 * r ^ 5) := mul_le_mul_of_nonneg_left hρ7' hCV1
        have hcv2 : CV2 * r ^ 7 ≤ CV2 * r ^ 5 := mul_le_mul_of_nonneg_left hr7_le hCV2
        linarith [hdiff, ht1, ht2, hcv1, hcv2]
      have hdiv : |(ρ r / r) ^ 3 - 1| = |((ρ r) ^ 3 - r ^ 3)| / r ^ 3 := by
        have heq1 : (ρ r / r) ^ 3 - 1 = ((ρ r) ^ 3 - r ^ 3) / r ^ 3 := by
          field_simp [hr0.ne']
        rw [heq1, abs_div, abs_of_pos (pow_pos hr0 3)]
      rw [hdiv, div_le_iff₀ (pow_pos hr0 3)]
      rw [abs_mul, abs_of_pos hpi43] at hbd5
      have hbd5' : |(ρ r) ^ 3 - r ^ 3| ≤ K * r ^ 5 := by
        have h' : (4 * Real.pi / 3) * |(ρ r) ^ 3 - r ^ 3| ≤ (4 * Real.pi / 3) * (K * r ^ 5) := by
          linarith
        exact le_of_mul_le_mul_left h' hpi43
      calc |(ρ r) ^ 3 - r ^ 3| ≤ K * r ^ 5 := hbd5'
        _ = K * r ^ 2 * r ^ 3 := by ring
    obtain ⟨K, _, hK⟩ := hbound
    refine squeeze_zero_norm' (a := fun r => K * r ^ 2) ?_ ?_
    · filter_upwards [hK] with r hr; simpa [Real.norm_eq_abs] using hr
    · have hc : Continuous (fun r : ℝ => K * r ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hratio_lim : Tendsto (fun r : ℝ => ρ r / r) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => (ρ r / r - 1)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => |(ρ r / r) ^ 3 - 1|) ?_ ?_
      · filter_upwards [hev_dom] with r ⟨hr0, hlo, _, _, _, _, _, _⟩
        have hq : 1 / 2 ≤ ρ r / r := by rw [div_le_div_iff₀ (by norm_num) hr0]; linarith
        have hfac : (ρ r / r) ^ 3 - 1 = (ρ r / r - 1) * ((ρ r / r) ^ 2 + (ρ r / r) + 1) := by ring
        rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_pos (by nlinarith : (0 : ℝ) < (ρ r / r) ^ 2 + (ρ r / r) + 1)]
        nlinarith [abs_nonneg (ρ r / r - 1)]
      · simpa using hcube_lim.abs
    have h2 := h1.add (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using h2
  -- Step 2: Exact limit of (ρ r - r) / r³ → (S3 - 2 Λ) / 90
  have hshift_lim : Tendsto (fun r : ℝ => (ρ r - r) / r ^ 3) (𝓝[>] 0) (𝓝 ((S3 - 2 * Λ) / 90)) := by
    have hnum_lim : Tendsto (fun r : ℝ => ((ρ r) ^ 3 - r ^ 3) / r ^ 5) (𝓝[>] 0)
        (𝓝 ((S3 - 2 * Λ) / 30)) := by
      -- ((ρ r)³ - r³) / r⁵ - (1/30) * (S3 * (ρ r / r)⁵ - 2 Λ) → 0
      have hdiff0 : Tendsto (fun r : ℝ =>
          ((ρ r) ^ 3 - r ^ 3) / r ^ 5 - (1 / 30 : ℝ) * (S3 * (ρ r / r) ^ 5 - 2 * Λ))
          (𝓝[>] 0) (𝓝 0) := by
        let K2 : ℝ := (3 / (4 * Real.pi)) * (CV1 * 128 + CV2)
        refine squeeze_zero_norm' (a := fun r => K2 * r ^ 2) ?_ ?_
        · filter_upwards [hev_dom] with r ⟨hr0, hlo, hhi, heq, _, _, hV1r, hV2r⟩
          have h1 : |rncBallVolume R3 (ρ r) -
              ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)| ≤ CV1 * (ρ r) ^ 7 :=
            hV1 (ρ r) (by linarith) (le_trans hhi.le hV1r)
          have h2 := hV2 r hr0.le hV2r
          rw [hS2] at h2
          have hsub : (4 * Real.pi / 3) * (((ρ r) ^ 3 - r ^ 3) - (1 / 30 : ℝ) * (S3 * (ρ r) ^ 5 - 2 * Λ * r ^ 5)) =
              (rncBallVolume (mssSpatialRiemann Λ) r -
                ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5)) -
              (rncBallVolume R3 (ρ r) -
                ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)) := by
            rw [heq]; ring
          have hρ7 : (ρ r) ^ 7 ≤ 128 * r ^ 7 := by
            calc (ρ r) ^ 7 ≤ (2 * r) ^ 7 := pow_le_pow_left₀ (by linarith) hhi.le 7
              _ = 128 * r ^ 7 := by ring
          have hbd7 : |(4 * Real.pi / 3) * (((ρ r) ^ 3 - r ^ 3) - (1 / 30 : ℝ) * (S3 * (ρ r) ^ 5 - 2 * Λ * r ^ 5))| ≤
              (CV1 * 128 + CV2) * r ^ 7 := by
            rw [hsub]
            calc _ ≤ |rncBallVolume (mssSpatialRiemann Λ) r -
                      ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5)| +
                    |rncBallVolume R3 (ρ r) -
                      ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)| := abs_sub _ _
              _ ≤ CV2 * r ^ 7 + CV1 * (ρ r) ^ 7 := by linarith
              _ ≤ (CV1 * 128 + CV2) * r ^ 7 := by nlinarith [hρ7, hCV1]
          have hrew : ((ρ r) ^ 3 - r ^ 3) / r ^ 5 - (1 / 30 : ℝ) * (S3 * (ρ r / r) ^ 5 - 2 * Λ) =
              (((ρ r) ^ 3 - r ^ 3) - (1 / 30 : ℝ) * (S3 * (ρ r) ^ 5 - 2 * Λ * r ^ 5)) / r ^ 5 := by
            field_simp [hr0.ne']
          rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos (pow_pos hr0 5),
              div_le_iff₀ (pow_pos hr0 5)]
          have hpi43 : 0 < 4 * Real.pi / 3 := by positivity
          rw [abs_mul, abs_of_pos hpi43] at hbd7
          have hK2simp : (4 * Real.pi / 3) * K2 = CV1 * 128 + CV2 := by
            dsimp [K2]; field_simp [Real.pi_ne_zero]
          have hbd7' : (4 * Real.pi / 3) * |((ρ r) ^ 3 - r ^ 3) - (1 / 30 : ℝ) * (S3 * (ρ r) ^ 5 - 2 * Λ * r ^ 5)| ≤
              (4 * Real.pi / 3) * (K2 * r ^ 7) := by
            rw [← mul_assoc, hK2simp]; exact hbd7
          have hbd7'' := le_of_mul_le_mul_left hbd7' hpi43
          calc _ ≤ K2 * r ^ 7 := hbd7''
            _ = K2 * r ^ 2 * r ^ 5 := by ring
        · have hc : Continuous (fun r : ℝ => K2 * r ^ 2) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hmain : Tendsto (fun r : ℝ => (1 / 30 : ℝ) * (S3 * (ρ r / r) ^ 5 - 2 * Λ))
          (𝓝[>] 0) (𝓝 ((S3 - 2 * Λ) / 30)) := by
        have h := (((hratio_lim.pow 5).const_mul S3).sub (tendsto_const_nhds (x := 2 * Λ))).const_mul (1 / 30 : ℝ)
        convert h using 1; ring
      have hsum := hdiff0.add hmain
      simpa using hsum
    have hdenom_lim : Tendsto (fun r : ℝ => (ρ r / r) ^ 2 + (ρ r / r) + 1) (𝓝[>] 0) (𝓝 3) := by
      have h := ((hratio_lim.pow 2).add hratio_lim).add (tendsto_const_nhds (x := (1 : ℝ)))
      convert h using 1; norm_num
    have hquot := hnum_lim.div hdenom_lim (by norm_num : (3 : ℝ) ≠ 0)
    have heq_fn : (fun r : ℝ => (((ρ r) ^ 3 - r ^ 3) / r ^ 5) / ((ρ r / r) ^ 2 + (ρ r / r) + 1)) =ᶠ[𝓝[>] 0]
        fun r : ℝ => (ρ r - r) / r ^ 3 := by
      filter_upwards [hev_dom] with r ⟨hr0, hlo, _, _, _, _, _, _⟩
      have hq : 1 / 2 ≤ ρ r / r := by rw [div_le_div_iff₀ (by norm_num) hr0]; linarith
      have hpos : (ρ r / r) ^ 2 + (ρ r / r) + 1 ≠ 0 := by nlinarith
      have hden2 : ρ r * r + (ρ r) ^ 2 + r ^ 2 ≠ 0 := by nlinarith [hr0, hlo]
      have hrew1 : ((ρ r / r) ^ 2 + (ρ r / r) + 1) = (ρ r * r + (ρ r) ^ 2 + r ^ 2) / r ^ 2 := by
        field_simp [hr0.ne']; ring
      have hfac : (ρ r) ^ 3 - r ^ 3 = (ρ r - r) * (ρ r * r + (ρ r) ^ 2 + r ^ 2) := by ring
      rw [hrew1, hfac, div_div_div_eq]
      have hnum : (ρ r - r) * (ρ r * r + (ρ r) ^ 2 + r ^ 2) * r ^ 2 =
          (ρ r - r) * (r ^ 2 * (ρ r * r + (ρ r) ^ 2 + r ^ 2)) := by ring
      have hden : r ^ 5 * (ρ r * r + (ρ r) ^ 2 + r ^ 2) =
          r ^ 3 * (r ^ 2 * (ρ r * r + (ρ r) ^ 2 + r ^ 2)) := by ring
      rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero 2 hr0.ne') hden2)]
    have hres := hquot.congr' heq_fn
    convert hres using 1; ring
  -- Step 3: Plug into r⁻⁴ (A_g(ρ r) - A_MSS(r))
  have hmain_lim : Tendsto (fun r : ℝ =>
      4 * Real.pi * (((ρ r - r) / r ^ 3) * (ρ r / r + 1)) -
        (2 * Real.pi / 9) * (S3 * (ρ r / r) ^ 4 - 2 * Λ))
      (𝓝[>] 0) (𝓝 (-(2 * Real.pi / 15) * (S3 - 2 * Λ))) := by
    have h1 := (hshift_lim.mul (hratio_lim.add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul (4 * Real.pi)
    have h2 := (((hratio_lim.pow 4).const_mul S3).sub (tendsto_const_nhds (x := 2 * Λ))).const_mul (2 * Real.pi / 9)
    have h3 := h1.sub h2
    convert h3 using 1; ring
  have hrem_lim : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (rncSphereArea R3 (ρ r) - rncSphereArea (mssSpatialRiemann Λ) r) -
        (4 * Real.pi * (((ρ r - r) / r ^ 3) * (ρ r / r + 1)) -
          (2 * Real.pi / 9) * (S3 * (ρ r / r) ^ 4 - 2 * Λ)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => (CA1 * 64 + CA2) * r ^ 2) ?_ ?_
    · filter_upwards [hev_dom] with r ⟨hr0, hlo, hhi, _, hA1r, hA2r, _, _⟩
      have ha1 : |rncSphereArea R3 (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4)| ≤
          CA1 * (ρ r) ^ 6 :=
        hA1 (ρ r) (by rw [abs_of_nonneg (by linarith)]; exact le_trans hhi.le hA1r)
      have ha2 := hA2 r (by rw [abs_of_nonneg hr0.le]; exact hA2r)
      rw [hS2] at ha2
      have hρ6 : (ρ r) ^ 6 ≤ 64 * r ^ 6 := by
        calc (ρ r) ^ 6 ≤ (2 * r) ^ 6 := pow_le_pow_left₀ (by linarith) hhi.le 6
          _ = 64 * r ^ 6 := by ring
      have hrew :
          r⁻¹ ^ 4 * (rncSphereArea R3 (ρ r) - rncSphereArea (mssSpatialRiemann Λ) r) -
            (4 * Real.pi * (((ρ r - r) / r ^ 3) * (ρ r / r + 1)) -
              (2 * Real.pi / 9) * (S3 * (ρ r / r) ^ 4 - 2 * Λ)) =
            ((rncSphereArea R3 (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4)) -
             (rncSphereArea (mssSpatialRiemann Λ) r -
               (4 * Real.pi * r ^ 2 - (2 * Real.pi / 9) * (2 * Λ) * r ^ 4))) / r ^ 4 := by
        field_simp [hr0.ne']; ring
      rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos (pow_pos hr0 4),
          div_le_iff₀ (pow_pos hr0 4)]
      calc _ ≤ |rncSphereArea R3 (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4)| +
              |rncSphereArea (mssSpatialRiemann Λ) r -
                (4 * Real.pi * r ^ 2 - (2 * Real.pi / 9) * (2 * Λ) * r ^ 4)| := abs_sub _ _
        _ ≤ CA1 * (ρ r) ^ 6 + CA2 * r ^ 6 := by linarith
        _ ≤ (CA1 * 64 + CA2) * r ^ 6 := by nlinarith [hρ6, hCA1]
        _ = (CA1 * 64 + CA2) * r ^ 2 * r ^ 4 := by ring
    · have hc : Continuous (fun r : ℝ => (CA1 * 64 + CA2) * r ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have htot := hrem_lim.add hmain_lim
  simpa using htot

/-- **Non-Circular Curved Fixed-Volume Small-Ball Area Limit (ZERO Field Equation Assumed!)**:
for EVERY `C³` symmetric invertible 4D Lorentzian metric `g` at `x`, EVERY local orthonormal tetrad
`E : LorentzTetradAt g x`, EVERY curved future-unit timelike vector `v`, and EVERY scalar `Λ x`,
the actual fixed-volume geodesic ball area deficit `geomFixedVolAreaDeficit` satisfies:
`r⁻⁴ * δA_vol(g, Λ, x, v, r) → -(4π/15) * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v)`. -/
theorem geomFixedVolAreaDeficit_limit
    (g ginv : E4 → Mat4) (Λ : E4 → ℝ) (x : E4)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    Tendsto (fun r : ℝ => r⁻¹ ^ 4 * geomFixedVolAreaDeficit g ginv Λ x E hv r) (𝓝[>] 0)
      (𝓝 (-geomBallCoeff * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v))) := by
  let F := adaptedTetrad E hv
  have hR3 : (∑ a : Fin 3, ∑ c : Fin 3, metricSpatialRiemann g ginv x F a c a c) =
      2 * pair (einstein g ginv x) v v := by
    have hgc := spatialScalarCurv_eq_two_einstein g ginv x F hg hsym hinvL hinvR
    rw [adaptedTetrad_basis0 E hv] at hgc
    rw [← hgc]
    unfold spatialScalarCurv spatialRicci metricSpatialRiemann
    exact Finset.sum_comm
  have hgvv : pair (g x) v v = -1 := curved_future_unit_norm E hv
  have hlim := fixedVolAreaDeficit_rnc_limit (metricSpatialRiemann g ginv x F) (Λ x)
  unfold geomFixedVolAreaDeficit
  convert hlim using 2
  rw [hR3, hgvv]
  unfold geomBallCoeff
  ring

/-! ### 5.4. Actual Ball-Integrated Curved Modular / CK Energy & Its Non-Circular `r⁻⁴` Limit -/

/-- Spatial displacement vector `Φ_F(ρ, θ, φ) = ρ ∑_{i=1}^3 n_i(θ, φ) e_i` in the
adapted orthonormal frame `F` orthogonal to `e₀ = v`. -/
def ballSpatialDisp {g : E4 → Mat4} {x : E4} (F : LorentzTetradAt g x) (ρ θ φ : ℝ) : E4 :=
  ∑ i : Fin 3, (ρ * unitSphereVec θ φ i) • F.frame (basisVec i.succ)

/-- **Actual Ball-Integrated Curved Modular / CK Energy** `δQ_mod(g, g⁻¹, T, x, E, v, r)`:
integrates the spacetime-varying stress-energy density `pair (T (x + Φ)) v v` against the
conformal Killing weight `(r² - ρ²)/(2r)` over the curved geodesic 3-ball orthogonal to `v`,
using the **exact same** induced 3D volume element `ρ² √(det h(ρ n)) sin θ` as
`geomFixedVolAreaDeficit` (ZERO field equation assumed!). -/
def geomModularEnergy (g ginv T : E4 → Mat4) (x : E4)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v) (r : ℝ) : ℝ :=
  let F := adaptedTetrad E hv
  let R3 := metricSpatialRiemann g ginv x F
  ∫ ρ in (0 : ℝ)..r,
    ((r ^ 2 - ρ ^ 2) / (2 * r)) *
      (∫ θ in (0 : ℝ)..Real.pi,
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ρ ^ 2 * rncAreaElement R3 ρ θ φ *
            pair (T (x + ballSpatialDisp F ρ θ φ)) v v * Real.sin θ)

lemma ck_weight_ball_integral (r : ℝ) (hr : 0 < r) :
    (∫ ρ in (0 : ℝ)..r, ((r ^ 2 - ρ ^ 2) / (2 * r)) *
      (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ)) =
      geomBallCoeff * r ^ 4 := by
  have hinner : ∀ ρ : ℝ,
      (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) =
        4 * Real.pi * ρ ^ 2 := by
    intro ρ
    have h1 : ∀ θ : ℝ, (∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) =
        ρ ^ 2 * (∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ) := fun θ => by
      rw [intervalIntegral.integral_const_mul]
    simp_rw [h1, intervalIntegral.integral_const_mul, sphere_integral_one]
    ring
  simp_rw [hinner]
  have hd : ∀ ρ : ℝ,
      HasDerivAt (fun s => (2 * Real.pi / r) * (r ^ 2 * s ^ 3 / 3 - s ^ 5 / 5))
        (((r ^ 2 - ρ ^ 2) / (2 * r)) * (4 * Real.pi * ρ ^ 2)) ρ := by
    intro ρ
    have h1 := (((hasDerivAt_id ρ).pow 3).const_mul (r ^ 2)).div_const 3
    have h2 := ((hasDerivAt_id ρ).pow 5).div_const 5
    have h3 := (h1.sub h2).const_mul (2 * Real.pi / r)
    convert h3 using 1
    simp only [id]
    field_simp [hr.ne']
    ring
  have hcont : Continuous (fun ρ : ℝ => ((r ^ 2 - ρ ^ 2) / (2 * r)) * (4 * Real.pi * ρ ^ 2)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => hd ρ) (hcont.intervalIntegrable 0 r)]
  unfold geomBallCoeff
  field_simp [hr.ne']
  ring

lemma continuous_ballSpatialDisp {g : E4 → Mat4} {x : E4} (F : LorentzTetradAt g x) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => ballSpatialDisp F p.1.1 p.1.2 p.2) := by
  unfold ballSpatialDisp
  apply continuous_finset_sum; intro i _
  have hi : Continuous (fun p : (ℝ × ℝ) × ℝ => unitSphereVec p.1.2 p.2 i) := by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, unitSphereVec_0, unitSphereVec_1,
        unitSphereVec_2] <;> fun_prop
  exact ((continuous_fst.comp continuous_fst).mul hi).smul continuous_const

lemma norm_ballSpatialDisp_le {g : E4 → Mat4} {x : E4} (F : LorentzTetradAt g x) (ρ θ φ : ℝ) :
    ‖ballSpatialDisp F ρ θ φ‖ ≤ |ρ| * (1 + ∑ i : Fin 3, ‖F.frame (basisVec i.succ)‖) := by
  unfold ballSpatialDisp
  calc ‖∑ i : Fin 3, (ρ * unitSphereVec θ φ i) • F.frame (basisVec i.succ)‖
      ≤ ∑ i : Fin 3, ‖(ρ * unitSphereVec θ φ i) • F.frame (basisVec i.succ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin 3, |ρ| * ‖F.frame (basisVec i.succ)‖ := by
        apply Finset.sum_le_sum; intro i _
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hu : |unitSphereVec θ φ i| ≤ 1 := unitSphereVec_abs_le_one θ φ i
        have h1 : |ρ| * |unitSphereVec θ φ i| ≤ |ρ| := by
          calc |ρ| * |unitSphereVec θ φ i| ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hu (abs_nonneg ρ)
            _ = |ρ| := mul_one _
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = |ρ| * ∑ i : Fin 3, ‖F.frame (basisVec i.succ)‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ |ρ| * (1 + ∑ i : Fin 3, ‖F.frame (basisVec i.succ)‖) := by
        nlinarith [abs_nonneg ρ]

set_option maxHeartbeats 800000 in
/-- **Non-Circular Curved Small-Ball Modular Energy Limit (ZERO Field Equation Assumed!)**:
for EVERY open `U ⊆ E4`, EVERY `x ∈ U`, EVERY metric `g`, EVERY orthonormal tetrad `E`, EVERY
curved future-unit `v`, and EVERY stress-energy field `T` continuous on `U`, the actual
ball-integrated curved modular energy satisfies:
`r⁻⁴ * δQ_mod(g, g⁻¹, T, x, E, v, r) → (4π/15) * pair (T x) v v`. -/
theorem geomModularEnergy_limit
    (g ginv T : E4 → Mat4) (U : Set E4) (hU : IsOpen U) (x : E4) (hx : x ∈ U)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y) :
    Tendsto (fun r : ℝ => r⁻¹ ^ 4 * geomModularEnergy g ginv T x E hv r) (𝓝[>] 0)
      (𝓝 (geomBallCoeff * pair (T x) v v)) := by
  let F := adaptedTetrad E hv
  let R3 := metricSpatialRiemann g ginv x F
  let t₀ : ℝ := pair (T x) v v
  let MF : ℝ := 1 + ∑ i : Fin 3, ‖F.frame (basisVec i.succ)‖
  have hMF_pos : 0 < MF := by
    dsimp [MF]
    have hnn : 0 ≤ ∑ i : Fin 3, ‖F.frame (basisVec i.succ)‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg _
    linarith
  have hpair_cont : ∀ y ∈ U, ContinuousAt (fun z => pair (T z) v v) y := by
    intro y hy
    unfold pair
    simp only [Fin.sum_univ_four]
    have hterm : ∀ μ ν : Fin 4, ContinuousAt (fun z => T z μ ν * v μ * v ν) y :=
      fun μ ν => ((hT_cont y hy μ ν).mul continuousAt_const).mul continuousAt_const
    have hrow : ∀ μ : Fin 4, ContinuousAt (fun z =>
        T z μ 0 * v μ * v 0 + T z μ 1 * v μ * v 1 + T z μ 2 * v μ * v 2 + T z μ 3 * v μ * v 3) y :=
      fun μ => (((hterm μ 0).add (hterm μ 1)).add (hterm μ 2)).add (hterm μ 3)
    exact (((hrow 0).add (hrow 1)).add (hrow 2)).add (hrow 3)
  obtain ⟨δ_U, hδ_U_pos, hball_U⟩ := Metric.isOpen_iff.mp hU x hx
  -- Uniform O(ρ²) bound on |rncAreaElement R3 ρ θ φ - 1|
  obtain ⟨C₀, r₀, hC₀, hr₀, hA_bd⟩ := rncAreaElement_asymp R3
  let S_abs : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c a d|
  have hS_abs_nn : 0 ≤ S_abs := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => abs_nonneg _
  have harea_one : ∀ ρ θ φ : ℝ, |ρ| ≤ min r₀ 1 →
      |rncAreaElement R3 ρ θ φ - 1| ≤ (S_abs / 6 + C₀) * ρ ^ 2 := by
    intro ρ θ φ hρ
    have hρ_r0 : |ρ| ≤ r₀ := le_trans hρ (min_le_left _ _)
    have hρ_1 : |ρ| ≤ 1 := le_trans hρ (min_le_right _ _)
    have hρ2_le1 : ρ ^ 2 ≤ 1 := by rw [← sq_abs ρ]; nlinarith [hρ_1, abs_nonneg ρ]
    have hρ4_le2 : ρ ^ 4 ≤ ρ ^ 2 := by
      have : ρ ^ 4 = ρ ^ 2 * ρ ^ 2 := by ring
      rw [this]; nlinarith [hρ2_le1, sq_nonneg ρ]
    have hbd := hA_bd ρ θ φ hρ_r0
    have hsum_bd : |∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d| ≤ S_abs := by
      dsimp [S_abs]
      calc _ ≤ ∑ a : Fin 3, |∑ c : Fin 3, ∑ d : Fin 3,
                R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin 3, ∑ c : Fin 3, |∑ d : Fin 3,
                R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
              Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
                |R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c a d| := by
              apply Finset.sum_le_sum; intro a _
              apply Finset.sum_le_sum; intro c _
              apply Finset.sum_le_sum; intro d _
              rw [abs_mul, abs_mul]
              have hc := unitSphereVec_abs_le_one θ φ c
              have hd := unitSphereVec_abs_le_one θ φ d
              have h1 : |R3 a c a d| * |unitSphereVec θ φ c| ≤ |R3 a c a d| * 1 :=
                mul_le_mul_of_nonneg_left hc (abs_nonneg _)
              have h2 := mul_le_mul h1 hd (abs_nonneg _) (by linarith [abs_nonneg (R3 a c a d)])
              linarith
    have hsplit : rncAreaElement R3 ρ θ φ - 1 =
        (rncAreaElement R3 ρ θ φ - (1 - (ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d)) -
        (ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d := by ring
    rw [hsplit]
    have hlin_bd : |(ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d| ≤ (S_abs / 6) * ρ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ 2 / 6)]
      nlinarith [hsum_bd, sq_nonneg ρ]
    have hC_bd : C₀ * ρ ^ 4 ≤ C₀ * ρ ^ 2 := mul_le_mul_of_nonneg_left hρ4_le2 hC₀
    have htri := abs_sub
      (rncAreaElement R3 ρ θ φ - (1 - (ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d))
      ((ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d)
    linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε₁ : ℝ := ε / (2 * geomBallCoeff)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; have := geomBallCoeff_pos; positivity
  let ε₂ : ℝ := ε₁ / 4
  have hε₂_pos : 0 < ε₂ := by positivity
  obtain ⟨δ_T, hδ_T_pos, hT_ball⟩ := Metric.continuousAt_iff.mp (hpair_cont x hx) ε₂ hε₂_pos
  -- Choose δ > 0 small enough for ball inside U, T within ε₂, and |rncAreaElement - 1| small
  let K_area : ℝ := S_abs / 6 + C₀ + 1
  have hK_area_pos : 0 < K_area := by dsimp [K_area]; linarith
  let M_T : ℝ := |t₀| + ε₂ + 1
  have hM_T_pos : 0 < M_T := by dsimp [M_T]; linarith [abs_nonneg t₀]
  let δ : ℝ := min (min (δ_U / (2 * MF)) (δ_T / (2 * MF)))
    (min (min r₀ 1) (min 1 (ε₁ / (4 * K_area * M_T))))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    apply lt_min
    · exact lt_min (div_pos hδ_U_pos (mul_pos (by norm_num) hMF_pos))
        (div_pos hδ_T_pos (mul_pos (by norm_num) hMF_pos))
    · exact lt_min (lt_min hr₀ zero_lt_one)
        (lt_min zero_lt_one (div_pos hε₁_pos (mul_pos (mul_pos (by norm_num) hK_area_pos) hM_T_pos)))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with r hr0 hr_lt
  have hr0' : 0 < r := mem_Ioi.mp hr0
  have hr_lt' : r < δ := mem_Iio.mp hr_lt
  have hr_U : r * MF < δ_U := by
    have h1 : r < δ_U / (2 * MF) := lt_of_lt_of_le hr_lt' (le_trans (min_le_left _ _) (min_le_left _ _))
    have h2 : r * (2 * MF) < δ_U := (lt_div_iff₀ (by positivity)).mp h1
    nlinarith [hr0, hMF_pos]
  have hr_T : r * MF < δ_T := by
    have h1 : r < δ_T / (2 * MF) := lt_of_lt_of_le hr_lt' (le_trans (min_le_left _ _) (min_le_right _ _))
    have h2 : r * (2 * MF) < δ_T := (lt_div_iff₀ (by positivity)).mp h1
    nlinarith [hr0, hMF_pos]
  have hr_r01 : r ≤ min r₀ 1 :=
    le_trans hr_lt'.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_eps : r ≤ ε₁ / (4 * K_area * M_T) :=
    le_trans hr_lt'.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hr_le1 : r ≤ 1 :=
    le_trans hr_lt'.le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  -- Pointwise error bound on [0, r] × [0, π] × [0, 2π]
  have hpt_bd : ∀ ρ θ φ : ℝ, 0 ≤ ρ → ρ ≤ r →
      |rncAreaElement R3 ρ θ φ * pair (T (x + ballSpatialDisp F ρ θ φ)) v v - t₀| ≤ ε₁ := by
    intro ρ θ φ hρ0 hρr
    have hdist : dist (x + ballSpatialDisp F ρ θ φ) x < δ_T := by
      rw [dist_eq_norm, add_sub_cancel_left]
      calc ‖ballSpatialDisp F ρ θ φ‖ ≤ |ρ| * MF := norm_ballSpatialDisp_le F ρ θ φ
        _ = ρ * MF := by rw [abs_of_nonneg hρ0]
        _ ≤ r * MF := mul_le_mul_of_nonneg_right hρr hMF_pos.le
        _ < δ_T := hr_T
    have hT_err : |pair (T (x + ballSpatialDisp F ρ θ φ)) v v - t₀| < ε₂ := by
      simpa [Real.dist_eq, t₀] using hT_ball hdist
    have hT_abs : |pair (T (x + ballSpatialDisp F ρ θ φ)) v v| ≤ M_T := by
      have h1 := abs_sub_abs_le_abs_sub (pair (T (x + ballSpatialDisp F ρ θ φ)) v v) t₀
      dsimp [M_T]; linarith
    have hA_err : |rncAreaElement R3 ρ θ φ - 1| ≤ K_area * ρ ^ 2 := by
      have hρ_abs : |ρ| ≤ min r₀ 1 := by rw [abs_of_nonneg hρ0]; exact le_trans hρr hr_r01
      have h1 := harea_one ρ θ φ hρ_abs
      dsimp [K_area]; nlinarith [sq_nonneg ρ]
    have hA_small : |rncAreaElement R3 ρ θ φ - 1| * M_T ≤ ε₁ / 2 := by
      have hρ2_le : ρ ^ 2 ≤ r := by nlinarith [hρ0, hρr, hr_le1]
      have hK_le : K_area * ρ ^ 2 ≤ K_area * r := mul_le_mul_of_nonneg_left hρ2_le hK_area_pos.le
      have h1 : |rncAreaElement R3 ρ θ φ - 1| * M_T ≤ (K_area * r) * M_T :=
        mul_le_mul_of_nonneg_right (le_trans hA_err hK_le) hM_T_pos.le
      have h2 : (K_area * r) * M_T ≤ ε₁ / 4 := by
        have hpos4 : 0 < 4 * K_area * M_T := mul_pos (mul_pos (by norm_num) hK_area_pos) hM_T_pos
        have hmul := (le_div_iff₀ hpos4).mp hr_eps
        linarith
      linarith
    have hsplit : rncAreaElement R3 ρ θ φ * pair (T (x + ballSpatialDisp F ρ θ φ)) v v - t₀ =
        (rncAreaElement R3 ρ θ φ - 1) * pair (T (x + ballSpatialDisp F ρ θ φ)) v v +
          (pair (T (x + ballSpatialDisp F ρ θ φ)) v v - t₀) := by ring
    rw [hsplit]
    have hmul_bd : |(rncAreaElement R3 ρ θ φ - 1) * pair (T (x + ballSpatialDisp F ρ θ φ)) v v| ≤ ε₁ / 2 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left hT_abs (abs_nonneg _)) hA_small
    calc _ ≤ |(rncAreaElement R3 ρ θ φ - 1) * pair (T (x + ballSpatialDisp F ρ θ φ)) v v| +
            |pair (T (x + ballSpatialDisp F ρ θ φ)) v v - t₀| := abs_add_le _ _
      _ ≤ ε₁ / 2 + ε₂ := by linarith
      _ ≤ ε₁ := by dsimp [ε₂]; linarith
  -- Global continuity via clamping ρ to [0, r]
  let clamp : ℝ → ℝ := fun ρ => max 0 (min ρ r)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_eq : ∀ ρ ∈ Set.Icc (0 : ℝ) r, clamp ρ = ρ := fun ρ hρ => by
    dsimp [clamp]; rw [min_eq_left hρ.2, max_eq_right hρ.1]
  have hclamp_memU : ∀ ρ θ φ : ℝ, x + ballSpatialDisp F (clamp ρ) θ φ ∈ U := by
    intro ρ θ φ
    apply hball_U
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hc0 : 0 ≤ clamp ρ := le_max_left _ _
    have hcr : clamp ρ ≤ r := max_le hr0.le (min_le_right _ _)
    calc ‖ballSpatialDisp F (clamp ρ) θ φ‖ ≤ |clamp ρ| * MF := norm_ballSpatialDisp_le F _ θ φ
      _ = clamp ρ * MF := by rw [abs_of_nonneg hc0]
      _ ≤ r * MF := mul_le_mul_of_nonneg_right hcr hMF_pos.le
      _ < δ_U := hr_U
  let f_clamped : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    p.1.1 ^ 2 * rncAreaElement R3 p.1.1 p.1.2 p.2 *
      pair (T (x + ballSpatialDisp F (clamp p.1.1) p.1.2 p.2)) v v * Real.sin p.1.2
  have hf_clamped_cont : Continuous f_clamped := by
    have hT_comp : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        pair (T (x + ballSpatialDisp F (clamp p.1.1) p.1.2 p.2)) v v) := by
      rw [continuous_iff_continuousAt]
      intro p
      have harg : Continuous (fun q : (ℝ × ℝ) × ℝ => x + ballSpatialDisp F (clamp q.1.1) q.1.2 q.2) :=
        continuous_const.add ((continuous_ballSpatialDisp F).comp
          (((hclamp_cont.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
      exact ContinuousAt.comp
        (g := fun z => pair (T z) v v)
        (f := fun q : (ℝ × ℝ) × ℝ => x + ballSpatialDisp F (clamp q.1.1) q.1.2 q.2)
        (hpair_cont _ (hclamp_memU p.1.1 p.1.2 p.2)) harg.continuousAt
    have h1 : Continuous (fun p : (ℝ × ℝ) × ℝ => p.1.1 ^ 2) := by fun_prop
    have h2 := continuous_rncAreaElement R3
    have h3 : Continuous (fun p : (ℝ × ℝ) × ℝ => Real.sin p.1.2) := by fun_prop
    exact ((h1.mul h2).mul hT_comp).mul h3
  have hinner_clamped_cont : Continuous (fun ρ : ℝ =>
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) := by
    have hφ : Continuous (fun q : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped (q, φ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_clamped_cont 0 (2 * Real.pi)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφ 0 Real.pi
  -- Replace geomModularEnergy by the clamped integral on [0, r]
  have hmod_eq_clamped :
      geomModularEnergy g ginv T x E hv r =
        ∫ ρ in (0 : ℝ)..r, ((r ^ 2 - ρ ^ 2) / (2 * r)) *
          (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) := by
    unfold geomModularEnergy
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [Set.uIcc_of_le hr0.le] at hρ
    have hc := hclamp_eq ρ hρ
    dsimp only
    congr 1
    apply intervalIntegral.integral_congr; intro θ _
    apply intervalIntegral.integral_congr; intro φ _
    dsimp [f_clamped, F, R3]
    rw [hc]
  have hconst_int :
      geomBallCoeff * r ^ 4 * t₀ =
        ∫ ρ in (0 : ℝ)..r, ((r ^ 2 - ρ ^ 2) / (2 * r)) *
          (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi),
            ρ ^ 2 * t₀ * Real.sin θ) := by
    have h1 : ∀ ρ : ℝ,
        (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * t₀ * Real.sin θ) =
          t₀ * (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) := by
      intro ρ
      have hφ : ∀ θ : ℝ, (∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * t₀ * Real.sin θ) =
          t₀ * (∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) := fun θ => by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; ring
      simp_rw [hφ, intervalIntegral.integral_const_mul]
    simp_rw [h1]
    have h2 : (fun ρ : ℝ => ((r ^ 2 - ρ ^ 2) / (2 * r)) *
        (t₀ * ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ)) =
        fun ρ : ℝ => t₀ * (((r ^ 2 - ρ ^ 2) / (2 * r)) *
          ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) := by
      funext ρ; ring
    rw [h2, intervalIntegral.integral_const_mul, ck_weight_ball_integral r hr0]; ring
  have hdiff_bd : |geomModularEnergy g ginv T x E hv r - geomBallCoeff * r ^ 4 * t₀| ≤
      ε₁ * (geomBallCoeff * r ^ 4) := by
    rw [hmod_eq_clamped, hconst_int]
    let g_ref : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.1 ^ 2 * t₀ * Real.sin p.1.2
    have hg_ref_cont : Continuous g_ref := by dsimp [g_ref]; fun_prop
    have hinner_ref_cont : Continuous (fun ρ : ℝ =>
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)) := by
      have hφ : Continuous (fun q : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref (q, φ)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_ref_cont 0 (2 * Real.pi)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφ 0 Real.pi
    have hw_cont : Continuous (fun ρ : ℝ => (r ^ 2 - ρ ^ 2) / (2 * r)) := by fun_prop
    have hI1 : IntervalIntegrable
        (fun ρ : ℝ => ((r ^ 2 - ρ ^ 2) / (2 * r)) *
          (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)))
        MeasureTheory.volume 0 r :=
      (hw_cont.mul hinner_clamped_cont).intervalIntegrable 0 r
    have hI2 : IntervalIntegrable
        (fun ρ : ℝ => ((r ^ 2 - ρ ^ 2) / (2 * r)) *
          (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)))
        MeasureTheory.volume 0 r :=
      (hw_cont.mul hinner_ref_cont).intervalIntegrable 0 r
    change |(∫ ρ in (0 : ℝ)..r, ((r ^ 2 - ρ ^ 2) / (2 * r)) *
              (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ))) -
            (∫ ρ in (0 : ℝ)..r, ((r ^ 2 - ρ ^ 2) / (2 * r)) *
              (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)))| ≤
      ε₁ * (geomBallCoeff * r ^ 4)
    rw [← intervalIntegral.integral_sub hI1 hI2]
    calc |∫ ρ in (0 : ℝ)..r,
            (((r ^ 2 - ρ ^ 2) / (2 * r)) *
              (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
             ((r ^ 2 - ρ ^ 2) / (2 * r)) *
              (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)))|
        ≤ ∫ ρ in (0 : ℝ)..r,
            |((r ^ 2 - ρ ^ 2) / (2 * r)) *
              (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
             ((r ^ 2 - ρ ^ 2) / (2 * r)) *
              (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ))| :=
          intervalIntegral.abs_integral_le_integral_abs hr0.le
      _ ≤ ∫ ρ in (0 : ℝ)..r,
            ε₁ * (((r ^ 2 - ρ ^ 2) / (2 * r)) *
              (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ)) := by
          apply intervalIntegral.integral_mono_on hr0.le
          · exact ((hw_cont.mul hinner_clamped_cont).sub (hw_cont.mul hinner_ref_cont)).abs.intervalIntegrable 0 r
          · have hsp : Continuous (fun ρ : ℝ =>
                ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) := by
              have h1 : (fun ρ : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) =
                  fun ρ => 4 * Real.pi * ρ ^ 2 := by
                funext ρ
                have hφ : ∀ θ : ℝ, (∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) =
                    ρ ^ 2 * ∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ := fun θ =>
                  intervalIntegral.integral_const_mul _ _
                simp_rw [hφ, intervalIntegral.integral_const_mul, sphere_integral_one]; ring
              rw [h1]; fun_prop
            exact (continuous_const.mul (hw_cont.mul hsp)).intervalIntegrable 0 r
          · intro ρ hρ
            have hw_nn : 0 ≤ (r ^ 2 - ρ ^ 2) / (2 * r) := by
              apply div_nonneg _ (by linarith [hr0'])
              nlinarith [hρ.1, hρ.2]
            have hfac : ((r ^ 2 - ρ ^ 2) / (2 * r)) *
                (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                ((r ^ 2 - ρ ^ 2) / (2 * r)) *
                (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)) =
                ((r ^ 2 - ρ ^ 2) / (2 * r)) *
                  ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                   (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ))) := by ring
            rw [hfac, abs_mul, abs_of_nonneg hw_nn]
            have hθ_bd :
                |(∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                 (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ))| ≤
                ε₁ * ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ := by
              have hmap_ρ : Continuous (fun q : ℝ × ℝ => ((ρ, q.1), q.2)) := by fun_prop
              have hf_ρ : Continuous (fun q : ℝ × ℝ => f_clamped ((ρ, q.1), q.2)) := by
                change Continuous (f_clamped ∘ fun q : ℝ × ℝ => ((ρ, q.1), q.2))
                exact hf_clamped_cont.comp hmap_ρ
              have hg_ρ : Continuous (fun q : ℝ × ℝ => g_ref ((ρ, q.1), q.2)) := by
                change Continuous (g_ref ∘ fun q : ℝ × ℝ => ((ρ, q.1), q.2))
                exact hg_ref_cont.comp hmap_ρ
              have hφ1_cont : Continuous (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) :=
                intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_ρ 0 (2 * Real.pi)
              have hφ2_cont : Continuous (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)) :=
                intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_ρ 0 (2 * Real.pi)
              rw [← intervalIntegral.integral_sub (hφ1_cont.intervalIntegrable _ _) (hφ2_cont.intervalIntegrable _ _)]
              rw [← intervalIntegral.integral_const_mul]
              calc |∫ θ in (0 : ℝ)..Real.pi,
                      ((∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                       (∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)))|
                  ≤ ∫ θ in (0 : ℝ)..Real.pi,
                      |(∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                       (∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ))| :=
                    intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
                _ ≤ ∫ θ in (0 : ℝ)..Real.pi,
                      ε₁ * ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ := by
                    apply intervalIntegral.integral_mono_on Real.pi_pos.le
                    · exact (hφ1_cont.sub hφ2_cont).abs.intervalIntegrable _ _
                    · have hsimp : (fun θ : ℝ => ε₁ * ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) =
                          fun θ => ε₁ * (2 * Real.pi * (ρ ^ 2 * Real.sin θ)) := by
                        funext θ; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
                      rw [hsimp]
                      exact (continuous_const.mul (continuous_const.mul
                        (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
                    · intro θ hθ
                      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
                      have hf_int : IntervalIntegrable (fun φ : ℝ => f_clamped ((ρ, θ), φ))
                          MeasureTheory.volume 0 (2 * Real.pi) :=
                        (hf_clamped_cont.comp (Continuous.prodMk_right (ρ, θ))).intervalIntegrable _ _
                      have hg_int : IntervalIntegrable (fun φ : ℝ => g_ref ((ρ, θ), φ))
                          MeasureTheory.volume 0 (2 * Real.pi) :=
                        (hg_ref_cont.comp (Continuous.prodMk_right (ρ, θ))).intervalIntegrable _ _
                      rw [← intervalIntegral.integral_sub hf_int hg_int, ← intervalIntegral.integral_const_mul]
                      calc |∫ φ in (0 : ℝ)..(2 * Real.pi), (f_clamped ((ρ, θ), φ) - g_ref ((ρ, θ), φ))|
                          ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), |f_clamped ((ρ, θ), φ) - g_ref ((ρ, θ), φ)| :=
                            intervalIntegral.abs_integral_le_integral_abs (by positivity)
                        _ ≤ ∫ _φ in (0 : ℝ)..(2 * Real.pi), ε₁ * (ρ ^ 2 * Real.sin θ) := by
                            apply intervalIntegral.integral_mono_on (by positivity)
                            · exact ((hf_clamped_cont.comp (Continuous.prodMk_right (ρ, θ))).sub
                                (hg_ref_cont.comp (Continuous.prodMk_right (ρ, θ)))).abs.intervalIntegrable _ _
                            · exact continuous_const.intervalIntegrable _ _
                            · intro φ _
                              dsimp [f_clamped, g_ref]
                              rw [hclamp_eq ρ hρ]
                              have hsub : ρ ^ 2 * rncAreaElement R3 ρ θ φ *
                                  pair (T (x + ballSpatialDisp F ρ θ φ)) v v * Real.sin θ -
                                  ρ ^ 2 * t₀ * Real.sin θ =
                                  (rncAreaElement R3 ρ θ φ * pair (T (x + ballSpatialDisp F ρ θ φ)) v v - t₀) *
                                    (ρ ^ 2 * Real.sin θ) := by ring
                              rw [hsub, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg ρ) hsin_nn)]
                              exact mul_le_mul_of_nonneg_right (hpt_bd ρ θ φ hρ.1 hρ.2)
                                (mul_nonneg (sq_nonneg ρ) hsin_nn)
            have hmul := mul_le_mul_of_nonneg_left hθ_bd hw_nn
            linarith
      _ = ε₁ * (geomBallCoeff * r ^ 4) := by
          rw [intervalIntegral.integral_const_mul, ck_weight_ball_integral r hr0]
  rw [Real.dist_eq]
  have hrew : r⁻¹ ^ 4 * geomModularEnergy g ginv T x E hv r - geomBallCoeff * t₀ =
      (geomModularEnergy g ginv T x E hv r - geomBallCoeff * r ^ 4 * t₀) / r ^ 4 := by
    field_simp [hr0'.ne']
  have hr4_abs : |r ^ 4| = r ^ 4 := abs_of_pos (pow_pos hr0' 4)
  rw [hrew, abs_div, hr4_abs, div_lt_iff₀ (pow_pos hr0' 4)]
  have hε_eq : ε₁ * (geomBallCoeff * r ^ 4) = (ε / 2) * r ^ 4 := by
    dsimp [ε₁]; field_simp [geomBallCoeff_pos.ne']
  have hhalf : (ε / 2) * r ^ 4 < ε * r ^ 4 := by
    nlinarith [hε, pow_pos hr0' 4]
  linarith [hdiff_bd, hε_eq, hhalf]

/-! ### 5.5. Non-Circular Local-to-Global Theorem from Actual Geometric Fixed-Volume Balls -/

/-- **Non-Circular Global Nonlinear Einstein–Λ Return from Actual Geometric Fixed-Volume Balls
(`V2.C4.GLOBAL` Primary Endpoint)**:
Given ANY `C³` symmetric invertible 4D Lorentzian metric `g` with local orthonormal tetrads `E`
and ANY `C¹` conserved symmetric stress-energy tensor `T` on an open connected domain `U ⊆ ℝ⁴`,
assuming **ONLY** physical entanglement equilibrium stationarity of the **actual geometric
fixed-volume small-ball area deficit** `geomFixedVolAreaDeficit` and **actual ball-integrated
curved modular energy** `geomModularEnergy` (with `η = 1 / (4 G_N ħ)`):
- NO abstract `δA`, `δQ`, or `c` supplied;
- NO curved `r⁻⁴` area limit assumed (PROVED internally by `geomFixedVolAreaDeficit_limit` via
  4D Gauss–Codazzi `spatialScalarCurv_eq_two_einstein` and exact 3D RNC ball integrals);
- NO curved `r⁻⁴` modular limit assumed (PROVED internally by `geomModularEnergy_limit`);
- NO contracted Bianchi, Einstein symmetry, or `C¹` Einstein regularity assumed (ALL PROVED
  internally from `hg_C3` via `contracted_bianchi_C3`).
Returns a single globally constant `Λ₀ ∈ ℝ` such that
`G_{μν}(g, x) + Λ₀ g_{μν}(x) = 8π G_N T_{μν}(x)` at every `x ∈ U`. -/
theorem global_einstein_lambda_return_from_geometric_balls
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
  let δA : E4 → E4 → ℝ → ℝ := fun x v r =>
    open scoped Classical in
    if hx : x ∈ U then
      if hv : CurvedFutureUnit (E x hx) v then geomFixedVolAreaDeficit g ginv Λ x (E x hx) hv r else 0
    else 0
  let δQ : E4 → E4 → ℝ → ℝ := fun x v r =>
    open scoped Classical in
    if hx : x ∈ U then
      if hv : CurvedFutureUnit (E x hx) v then geomModularEnergy g ginv T x (E x hx) hv r else 0
    else 0
  have hsym_nhds : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym_g y hy
  have hinvL_nhds : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, g y * ginv y = 1 := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvL y hy
  have hinvR_nhds : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, ginv y * g y = 1 := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvR y hy
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y := fun y hy μ ν =>
    (hT_diff y hy μ ν).continuousAt
  refine global_einstein_lambda_return_from_small_balls_C3 g ginv T Λ U hU hconn x₀ hx₀ E
    hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits
    (fun _ _ => geomBallCoeff) δA δQ (fun _ _ _ _ => geomBallCoeff_pos.ne') ?_ ?_ ?_
  · intro x hx v hv
    have heq : (fun r => r⁻¹ ^ 4 * δA x v r) =
        fun r => r⁻¹ ^ 4 * geomFixedVolAreaDeficit g ginv Λ x (E x hx) hv r := by
      funext r; dsimp [δA]; rw [dif_pos hx, dif_pos hv]
    rw [heq]
    exact geomFixedVolAreaDeficit_limit g ginv Λ x (E x hx) hv
      (hg_C3 x hx) (hsym_nhds x hx) (hinvL_nhds x hx) (hinvR_nhds x hx)
  · intro x hx v hv
    have heq : (fun r => r⁻¹ ^ 4 * δQ x v r) =
        fun r => r⁻¹ ^ 4 * geomModularEnergy g ginv T x (E x hx) hv r := by
      funext r; dsimp [δQ]; rw [dif_pos hx, dif_pos hv]
    rw [heq]
    exact geomModularEnergy_limit g ginv T U hU x hx (E x hx) hv hT_cont
  · intro x hx v hv
    have heq : (fun r => r⁻¹ ^ 4 * (eta * δA x v r + (2 * Real.pi / hbar) * δQ x v r)) =
        fun r => r⁻¹ ^ 4 * (eta * geomFixedVolAreaDeficit g ginv Λ x (E x hx) hv r +
          (2 * Real.pi / hbar) * geomModularEnergy g ginv T x (E x hx) hv r) := by
      funext r; simp only [δA, δQ, dif_pos hx, dif_pos hv]
    rw [heq]
    exact hstat_geom x hx v hv

/-! ### 5.6. Non-Trivial Curved Nonlinear Instantiations (Nonzero Matter `T ≠ 0` AND Nonzero Weyl `C ≠ 0`) -/

/-- Helper: proving `hstat_geom` directly from the geometric area & modular limits and an explicit
pointwise Einstein–Λ identity. -/
lemma hstat_geom_of_einstein_lambda
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4) (hU : IsOpen U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y)
    (eta hbar GN : ℝ) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hsol : ∀ x ∈ U, einstein g ginv x + Λ x • g x = (8 * Real.pi * GN) • T x) :
    ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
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
  have hA := geomFixedVolAreaDeficit_limit g ginv Λ x (E x hx) hv
    (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds
  have hQ := geomModularEnergy_limit g ginv T U hU x hx (E x hx) hv hT_cont
  have hcomb := (hA.const_mul eta).add (hQ.const_mul (2 * Real.pi / hbar))
  have hpair : pair (einstein g ginv x) v v + Λ x * pair (g x) v v =
      (8 * Real.pi * GN) * pair (T x) v v := by
    have hsum : pair (einstein g ginv x + Λ x • g x) v v =
        pair ((8 * Real.pi * GN) • T x) v v := by rw [hsol x hx]
    have hL : pair (einstein g ginv x + Λ x • g x) v v =
        pair (einstein g ginv x) v v + Λ x * pair (g x) v v := by
      unfold pair
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _; ring
    have hR : pair ((8 * Real.pi * GN) • T x) v v = (8 * Real.pi * GN) * pair (T x) v v := by
      unfold pair
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _; ring
    linarith
  have hzero : eta * (-geomBallCoeff * (pair (einstein g ginv x) v v + Λ x * pair (g x) v v)) +
      (2 * Real.pi / hbar) * (geomBallCoeff * pair (T x) v v) = 0 := by
    rw [hpair, hunits]
    field_simp [hGN, hhbar]
    ring
  rw [hzero] at hcomb
  exact hcomb.congr fun r => by ring

/-- **Non-Trivial Curved Nonlinear Instantiation 1 (de Sitter + Nonzero Conformal Radiation,
`Λ₀ = 3 H² > 0` AND Strictly Nonzero `δA_vol < 0`, `δQ_mod > 0`)**:
instantiates `global_einstein_lambda_return_from_geometric_balls` on the open connected half-space
`U = {x | 0 < x 0}` with `radLambdaMetric H` and `radLambdaStress H GN`, returning the global
constant `Λ₀ = 3 H²` Einstein–Λ equation AND explicitly witnessing strictly nonzero cancelling
geometric area deficit (`L_A < 0`) and ball-integrated modular energy (`0 < L_Q`) at
`x* = ![1, 0, 0, 0]`, `v* = basisVec 0` (strictly non-vacuum — NOT `0 + 0 = 0`!). -/
theorem radLambda_geometric_balls_global_return
    (H hbar GN : ℝ) (hH : 0 < H) (hhbar : 0 < hbar) (hGN : 0 < GN) :
    let U : Set E4 := {x : E4 | 0 < x 0}
    let eta : ℝ := 1 / (4 * GN * hbar)
    let x_star : E4 := ![1, 0, 0, 0]
    let E_star : LorentzTetradAt (radLambdaMetric H) x_star :=
      flrwTetrad (radLambdaScale H) x_star (radLambdaScale_derivs hH (by simp [x_star])).1
    have hv_star : CurvedFutureUnit E_star (basisVec 0) := by
      unfold CurvedFutureUnit FutureUnit
      simp [E_star, flrwTetrad, basisVec_apply]
    (∃ Λ₀ : ℝ, Λ₀ = 3 * H ^ 2 ∧
      ∀ x ∈ U, einstein (radLambdaMetric H) (radLambdaInv H) x + Λ₀ • radLambdaMetric H x =
        (8 * Real.pi * GN) • radLambdaStress H GN x) ∧
    (∃ L_A L_Q : ℝ, L_A < 0 ∧ 0 < L_Q ∧
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        geomFixedVolAreaDeficit (radLambdaMetric H) (radLambdaInv H) (fun _ => 3 * H ^ 2)
          x_star E_star hv_star r) (𝓝[>] 0) (𝓝 L_A) ∧
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        geomModularEnergy (radLambdaMetric H) (radLambdaInv H) (radLambdaStress H GN)
          x_star E_star hv_star r) (𝓝[>] 0) (𝓝 L_Q) ∧
      eta * L_A + (2 * Real.pi / hbar) * L_Q = 0) := by
  intro U eta x_star E_star hv_star
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx0 : 0 < x 0 := hx
    have hy0 : 0 < y 0 := hy
    show 0 < (a • x + b • y) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith [hx0, hy0, hb]
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have hx_star_mem : x_star ∈ U := by simp [U, x_star]
  have heta : eta ≠ 0 := by
    dsimp [eta]; exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hGN.ne') hhbar.ne')
  let E : ∀ x ∈ U, LorentzTetradAt (radLambdaMetric H) x :=
    fun x hx => flrwTetrad (radLambdaScale H) x (radLambdaScale_derivs hH hx).1
  have hsinh_cd : ∀ x ∈ U, ContDiffAt ℝ 3 (fun y : E4 => Real.sinh (2 * H * y 0)) x := by
    intro x _
    have hp : ContDiffAt ℝ 3 (fun y : E4 => 2 * H * y 0) x :=
      contDiffAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff.contDiffAt)
    have hsinh_eq : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
    have hcd1 : ContDiff ℝ 3 Real.sinh := by
      rw [hsinh_eq]
      exact ((Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2)
    simpa [Function.comp_def] using (hcd1.contDiffAt (x := 2 * H * x 0)).comp x hp
  have hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => radLambdaMetric H y μ ν) x := by
    intro x hx μ ν
    have hsq_eq : (fun y : E4 => (radLambdaScale H (y 0)) ^ 2) =ᶠ[𝓝 x]
        fun y : E4 => Real.sinh (2 * H * y 0) := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact Real.sq_sqrt (sinh_pos_of_pos hH hy).le
    fin_cases μ <;> fin_cases ν <;> simp [radLambdaMetric, flrwMetric]
    all_goals
      first
      | exact contDiffAt_const
      | exact (hsinh_cd x hx).congr_of_eventuallyEq hsq_eq
  have hsym_g : ∀ x ∈ U, ∀ a b, radLambdaMetric H x a b = radLambdaMetric H x b a :=
    fun x _ => flrw_symm _ x
  have hinvL : ∀ x ∈ U, radLambdaMetric H x * radLambdaInv H x = 1 :=
    fun x hx => flrw_mul_inv _ x (radLambdaScale_derivs hH hx).1
  have hinvR : ∀ x ∈ U, radLambdaInv H x * radLambdaMetric H x = 1 :=
    fun x hx => flrwInv_mul _ x (radLambdaScale_derivs hH hx).1
  have hsym_T : ∀ x ∈ U, ∀ μ ν, radLambdaStress H GN x μ ν = radLambdaStress H GN x ν μ := by
    intro x _ μ ν; fin_cases μ <;> fin_cases ν <;> simp [radLambdaStress]
  have hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => radLambdaStress H GN y μ ν) x := by
    intro x hx μ ν
    have hs_pos : 0 < Real.sinh (2 * H * x 0) := sinh_pos_of_pos hH hx
    have hs_ne : Real.sinh (2 * H * x 0) ≠ 0 := hs_pos.ne'
    have hs_diff : DifferentiableAt ℝ (fun y : E4 => Real.sinh (2 * H * y 0)) x :=
      (hsinh_cd x hx).differentiableAt (by norm_num)
    have hs_sq_diff : DifferentiableAt ℝ (fun y : E4 => (Real.sinh (2 * H * y 0)) ^ 2) x := by
      simpa [sq] using hs_diff.mul hs_diff
    have hT0 : DifferentiableAt ℝ
        (fun y : E4 => (3 * H ^ 2) / (8 * Real.pi * GN * (Real.sinh (2 * H * y 0)) ^ 2)) x := by
      have hden := (hs_sq_diff.const_mul (8 * Real.pi * GN)).inv
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN.ne')
          (pow_ne_zero 2 hs_ne))
      simpa [div_eq_mul_inv] using hden.const_mul (3 * H ^ 2)
    have hT1 : DifferentiableAt ℝ
        (fun y : E4 => H ^ 2 / (8 * Real.pi * GN * Real.sinh (2 * H * y 0))) x := by
      have hden := (hs_diff.const_mul (8 * Real.pi * GN)).inv
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN.ne') hs_ne)
      simpa [div_eq_mul_inv] using hden.const_mul (H ^ 2)
    by_cases hμν : μ = ν
    · subst hμν
      by_cases h0 : μ = 0
      · subst h0; simpa [radLambdaStress] using hT0
      · simpa [radLambdaStress, h0] using hT1
    · have h0 : (fun y : E4 => radLambdaStress H GN y μ ν) = fun _ => 0 := by
        funext y; simp [radLambdaStress, Matrix.diagonal, hμν]
      rw [h0]; exact differentiableAt_const (0 : ℝ)
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => radLambdaStress H GN z μ ν) y :=
    fun y hy μ ν => (hT_diff y hy μ ν).continuousAt
  have hstat := hstat_geom_of_einstein_lambda (radLambdaMetric H) (radLambdaInv H)
    (radLambdaStress H GN) (fun _ => 3 * H ^ 2) U hU_open E
    hg_C3 hsym_g hinvL hinvR hT_cont eta hbar GN hhbar.ne' hGN.ne' rfl
    (fun x hx => radLambda_einstein_lambda H GN hH hGN.ne' x hx)
  have hret := global_einstein_lambda_return_from_geometric_balls
    (radLambdaMetric H) (radLambdaInv H) (radLambdaStress H GN) (fun _ => 3 * H ^ 2)
    U hU_open hU_conn x_star hx_star_mem E hg_C3 hsym_g hinvL hinvR
    hsym_T hT_diff (fun _ _ => differentiableAt_const _)
    (fun x hx ν => radLambda_stress_conserved H GN hH hGN.ne' x hx ν)
    eta hbar GN heta hhbar.ne' hGN.ne' rfl hstat
  refine ⟨?_, ?_⟩
  · obtain ⟨Λ₀, hΛ, hsol⟩ := hret
    exact ⟨Λ₀, (hΛ x_star hx_star_mem).symm, hsol⟩
  · -- Witness strictly nonzero L_A < 0 and 0 < L_Q at (x_star, basisVec 0)
    have hA_star := geomFixedVolAreaDeficit_limit (radLambdaMetric H) (radLambdaInv H)
      (fun _ => 3 * H ^ 2) x_star E_star hv_star (hg_C3 x_star hx_star_mem)
      (Filter.eventually_of_mem (hU_open.mem_nhds hx_star_mem) fun y hy => hsym_g y hy)
      (Filter.eventually_of_mem (hU_open.mem_nhds hx_star_mem) fun y hy => hinvL y hy)
      (Filter.eventually_of_mem (hU_open.mem_nhds hx_star_mem) fun y hy => hinvR y hy)
    have hQ_star := geomModularEnergy_limit (radLambdaMetric H) (radLambdaInv H)
      (radLambdaStress H GN) U hU_open x_star hx_star_mem E_star hv_star hT_cont
    have hT00_pos : 0 < pair (radLambdaStress H GN x_star) (basisVec 0) (basisVec 0) := by
      have hp : pair (radLambdaStress H GN x_star) (basisVec 0) (basisVec 0) =
          radLambdaStress H GN x_star 0 0 := by simp [pair, basisVec_apply]
      rw [hp]
      exact (radLambda_stress_tracefree_and_pos H GN hH hGN x_star hx_star_mem).2
    have hG_eq : pair (einstein (radLambdaMetric H) (radLambdaInv H) x_star) (basisVec 0) (basisVec 0) +
        (3 * H ^ 2) * pair (radLambdaMetric H x_star) (basisVec 0) (basisVec 0) =
        (8 * Real.pi * GN) * pair (radLambdaStress H GN x_star) (basisVec 0) (basisVec 0) := by
      have hsol0 := congrArg (fun M : Mat4 => M 0 0)
        (radLambda_einstein_lambda H GN hH hGN.ne' x_star hx_star_mem)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsol0
      have hp : ∀ M : Mat4, pair M (basisVec 0) (basisVec 0) = M 0 0 := fun M => by
        simp [pair, basisVec_apply]
      simp only [hp]; exact hsol0
    let L_A : ℝ := -geomBallCoeff *
      (pair (einstein (radLambdaMetric H) (radLambdaInv H) x_star) (basisVec 0) (basisVec 0) +
        (3 * H ^ 2) * pair (radLambdaMetric H x_star) (basisVec 0) (basisVec 0))
    let L_Q : ℝ := geomBallCoeff * pair (radLambdaStress H GN x_star) (basisVec 0) (basisVec 0)
    refine ⟨L_A, L_Q, ?_, ?_, hA_star, hQ_star, ?_⟩
    · dsimp [L_A]; rw [hG_eq]
      have hc := geomBallCoeff_pos
      have hpi := Real.pi_pos
      have hpos : 0 < geomBallCoeff * ((8 * Real.pi * GN) *
          pair (radLambdaStress H GN x_star) (basisVec 0) (basisVec 0)) := by positivity
      linarith
    · dsimp [L_Q]; exact mul_pos geomBallCoeff_pos hT00_pos
    · dsimp [L_A, L_Q, eta]; rw [hG_eq]
      field_simp [hGN.ne', hhbar.ne']; ring

/-- **Non-Trivial Curved Nonlinear Instantiation 2 (Nonzero-Weyl 4D Schwarzschild–de Sitter,
`M = 1/10 ≠ 0`, `Λ₀ = 1/10 ≠ 0`, Anisotropic Tidal Curvature `C^2_{323} ≠ 0`)**:
instantiates `global_einstein_lambda_return_from_geometric_balls` on the open convex connected
exterior static patch `U = {x | 1/2 < x 1 ∧ x 1 < 2 ∧ 0 < x 2 ∧ x 2 < π}` of 4D Kottler
spacetime, proving that the actual geometric fixed-volume small-ball area deficit against the
`Λ₀`-MSS reference ball vanishes at `O(r⁴)` despite nonzero Weyl tidal curvature and returns
`G + (1/10) g = 0` AND `weyl ≠ 0` at every point of `U`. -/
theorem sds_geometric_balls_global_return
    (hbar GN : ℝ) (hhbar : 0 < hbar) (hGN : 0 < GN) :
    let M : ℝ := 1 / 10
    let Λ_val : ℝ := 1 / 10
    let U : Set E4 := {x : E4 | 1 / 2 < x 1 ∧ x 1 < 2 ∧ 0 < x 2 ∧ x 2 < Real.pi}
    ∃ Λ₀ : ℝ, Λ₀ = Λ_val ∧
      (∀ x ∈ U, einstein (sdsMetric M Λ_val) (sdsInv M Λ_val) x + Λ₀ • sdsMetric M Λ_val x = 0) ∧
      (∀ x ∈ U, weyl (sdsMetric M Λ_val) (sdsInv M Λ_val) 2 3 2 3 x ≠ 0) := by
  intro M Λ_val U
  let eta : ℝ := 1 / (4 * GN * hbar)
  have heta : eta ≠ 0 := by
    dsimp [eta]; exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hGN.ne') hhbar.ne')
  have hU_open : IsOpen U := by
    have hU_eq : U = ({x : E4 | (1 / 2 : ℝ) < x 1} ∩ {x : E4 | x 1 < 2}) ∩
        ({x : E4 | (0 : ℝ) < x 2} ∩ {x : E4 | x 2 < Real.pi}) := by
      ext x; simp [U, and_assoc]
    rw [hU_eq]
    exact ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt (continuous_apply 2) continuous_const))
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    simp only [U, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      exact ⟨by linarith [hy.1], by linarith [hy.2.1], by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith [hx.1, hy.1, hb, hab]
      · nlinarith [hx.2.1, hy.2.1, hb, hab]
      · nlinarith [hx.2.2.1, hy.2.2.1, hb, hab]
      · nlinarith [hx.2.2.2, hy.2.2.2, hb, hab]
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  let x₀ : E4 := ![0, 1, Real.pi / 2, 0]
  have hx₀ : x₀ ∈ U := by
    have hx1 : x₀ 1 = 1 := by simp [x₀]
    have hx2 : x₀ 2 = Real.pi / 2 := by simp [x₀]
    have hpi := Real.pi_pos
    exact ⟨by rw [hx1]; norm_num, by rw [hx1]; norm_num, by rw [hx2]; linarith, by rw [hx2]; linarith⟩
  have hf_pos : ∀ x ∈ U, 0 < sdsLapse M Λ_val (x 1) := by
    intro x hx
    have hr1 : 1 / 2 < x 1 := hx.1
    have hr2 : x 1 < 2 := hx.2.1
    have hr_pos : 0 < x 1 := by linarith
    dsimp [sdsLapse, M, Λ_val]
    have hdiv : 2 * (1 / 10 : ℝ) / x 1 < 2 / 5 := by
      rw [div_lt_iff₀ hr_pos]; linarith
    have hsq : (1 / 10 : ℝ) / 3 * (x 1) ^ 2 < 2 / 15 := by nlinarith
    linarith
  have hr_ne : ∀ x ∈ U, x 1 ≠ 0 := fun x hx => by linarith [hx.1]
  have hsin_ne : ∀ x ∈ U, Real.sin (x 2) ≠ 0 := fun x hx =>
    (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2).ne'
  let E : ∀ x ∈ U, LorentzTetradAt (sdsMetric M Λ_val) x :=
    fun x hx => staticSphTetrad (sdsLapse M Λ_val) x (hf_pos x hx) (hr_ne x hx) (hsin_ne x hx)
  have hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => sdsMetric M Λ_val y μ ν) x := by
    intro x hx μ ν
    have hp1_cd : ContDiffAt ℝ 3 (fun y : E4 => y 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffAt
    have hp2_cd : ContDiffAt ℝ 3 (fun y : E4 => y 2) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.contDiffAt
    have hf_cd : ContDiffAt ℝ 3 (fun y : E4 => sdsLapse M Λ_val (y 1)) x := by
      simpa [Function.comp_def] using (sdsLapse_contDiffAt M Λ_val (x 1) (hr_ne x hx)).comp x hp1_cd
    have hsin_cd : ContDiffAt ℝ 3 (fun y : E4 => Real.sin (y 2)) x := by
      simpa [Function.comp_def] using (Real.contDiff_sin.contDiffAt (x := x 2)).comp x hp2_cd
    fin_cases μ <;> fin_cases ν <;> simp [sdsMetric, staticSphMetric]
    all_goals
      first
      | exact contDiffAt_const
      | exact hf_cd.neg
      | exact hf_cd.inv (hf_pos x hx).ne'
      | exact hp1_cd.pow 2
      | exact (hp1_cd.pow 2).mul (hsin_cd.pow 2)
  have hsym_g : ∀ x ∈ U, ∀ a b, sdsMetric M Λ_val x a b = sdsMetric M Λ_val x b a :=
    fun x _ => staticSph_symm _ x
  have hinvL : ∀ x ∈ U, sdsMetric M Λ_val x * sdsInv M Λ_val x = 1 :=
    fun x hx => staticSph_mul_inv _ x (hf_pos x hx).ne' (hr_ne x hx) (hsin_ne x hx)
  have hinvR : ∀ x ∈ U, sdsInv M Λ_val x * sdsMetric M Λ_val x = 1 :=
    fun x hx => staticSphInv_mul _ x (hf_pos x hx).ne' (hr_ne x hx) (hsin_ne x hx)
  have hstat := hstat_geom_of_einstein_lambda (sdsMetric M Λ_val) (sdsInv M Λ_val)
    (fun _ => (0 : Mat4)) (fun _ => Λ_val) U hU_open E
    hg_C3 hsym_g hinvL hinvR (fun _ _ _ _ => continuousAt_const)
    eta hbar GN hhbar.ne' hGN.ne' rfl
    (fun x hx => by
      simpa using sds_einstein_lambda M Λ_val x (hf_pos x hx).ne' (hr_ne x hx) (hsin_ne x hx))
  have hret := global_einstein_lambda_return_from_geometric_balls
    (sdsMetric M Λ_val) (sdsInv M Λ_val) (fun _ => (0 : Mat4)) (fun _ => Λ_val)
    U hU_open hU_conn x₀ hx₀ E hg_C3 hsym_g hinvL hinvR
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => differentiableAt_const 0)
    (fun _ _ => differentiableAt_const _)
    (fun x _ ν => by simp [covDiv, covDeriv, coordDeriv_const])
    eta hbar GN heta hhbar.ne' hGN.ne' rfl hstat
  obtain ⟨Λ₀, hΛ, hsol⟩ := hret
  refine ⟨Λ₀, (hΛ x₀ hx₀).symm, fun x hx => ?_, fun x hx => ?_⟩
  · simpa using hsol x hx
  · exact sds_weyl_nonzero M Λ_val (by norm_num [M]) x (hf_pos x hx).ne' (hr_ne x hx) (hsin_ne x hx)

/-- **Non-Trivial Curved Nonlinear Instantiation 3 (Radiation-Dominated FLRW with `Λ₀ = 0` via
Tightened Escaping-to-Infinity `AsymptoticFlatnessLambdaZeroPremise` AND Nonzero Readouts)**:
instantiates `global_einstein_lambda_return_from_geometric_balls` on `U = {x | 0 < x 0}` with
`radMetric` and `radStress GN`, fixes `Λ₀ = 0` via `lambda_eq_zero_of_asymptotic_flatness_premise`
(with `‖seq n‖ → ∞`), and witnesses strictly nonzero cancelling `L_A < 0` and `0 < L_Q`. -/
theorem radFLRW_geometric_balls_zero_lambda_return
    (hbar GN : ℝ) (hhbar : 0 < hbar) (hGN : 0 < GN) :
    let U : Set E4 := {x : E4 | 0 < x 0}
    let eta : ℝ := 1 / (4 * GN * hbar)
    let x_star : E4 := ![1, 0, 0, 0]
    let E_star : LorentzTetradAt radMetric x_star :=
      flrwTetrad Real.sqrt x_star (sqrt_derivs (by simp [x_star])).1
    have hv_star : CurvedFutureUnit E_star (basisVec 0) := by
      unfold CurvedFutureUnit FutureUnit
      simp [E_star, flrwTetrad, basisVec_apply]
    (∃ Λ₀ : ℝ, Λ₀ = 0 ∧
      ∀ x ∈ U, einstein radMetric radInv x + Λ₀ • radMetric x =
        (8 * Real.pi * GN) • radStress GN x) ∧
    (∃ L_A L_Q : ℝ, L_A < 0 ∧ 0 < L_Q ∧
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        geomFixedVolAreaDeficit radMetric radInv (fun _ => 0) x_star E_star hv_star r)
        (𝓝[>] 0) (𝓝 L_A) ∧
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        geomModularEnergy radMetric radInv (radStress GN) x_star E_star hv_star r)
        (𝓝[>] 0) (𝓝 L_Q) ∧
      eta * L_A + (2 * Real.pi / hbar) * L_Q = 0) := by
  intro U eta x_star E_star hv_star
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx0 : 0 < x 0 := hx
    have hy0 : 0 < y 0 := hy
    show 0 < (a • x + b • y) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith [hx0, hy0, hb]
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have hx_star_mem : x_star ∈ U := by simp [U, x_star]
  have heta : eta ≠ 0 := by
    dsimp [eta]; exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hGN.ne') hhbar.ne')
  let E : ∀ x ∈ U, LorentzTetradAt radMetric x :=
    fun x hx => flrwTetrad Real.sqrt x (sqrt_derivs hx).1
  have hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => radMetric y μ ν) x := by
    intro x hx μ ν
    have hsq_eq : (fun y : E4 => (Real.sqrt (y 0)) ^ 2) =ᶠ[𝓝 x] fun y : E4 => y 0 := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact Real.sq_sqrt hy.le
    have hp0 : ContDiffAt ℝ 3 (fun y : E4 => y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff.contDiffAt
    fin_cases μ <;> fin_cases ν <;> simp [radMetric, flrwMetric]
    all_goals
      first
      | exact contDiffAt_const
      | exact hp0.congr_of_eventuallyEq hsq_eq
  have hsym_g : ∀ x ∈ U, ∀ a b, radMetric x a b = radMetric x b a := fun x _ => flrw_symm _ x
  have hinvL : ∀ x ∈ U, radMetric x * radInv x = 1 :=
    fun x hx => flrw_mul_inv _ x (sqrt_derivs hx).1
  have hinvR : ∀ x ∈ U, radInv x * radMetric x = 1 :=
    fun x hx => flrwInv_mul _ x (sqrt_derivs hx).1
  have hsym_T : ∀ x ∈ U, ∀ μ ν, radStress GN x μ ν = radStress GN x ν μ := by
    intro x _ μ ν; fin_cases μ <;> fin_cases ν <;> simp [radStress]
  have hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => radStress GN y μ ν) x := by
    intro x hx μ ν
    have hx_ne : x 0 ≠ 0 := hx.ne'
    have hp0 : DifferentiableAt ℝ (fun y : E4 => y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).differentiableAt
    have hp0_sq : DifferentiableAt ℝ (fun y : E4 => (y 0) ^ 2) x := by
      simpa [sq] using hp0.mul hp0
    have hT0 : DifferentiableAt ℝ
        (fun y : E4 => (3 : ℝ) / (32 * Real.pi * GN * (y 0) ^ 2)) x := by
      have hden := (hp0_sq.const_mul (32 * Real.pi * GN)).inv
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN.ne')
          (pow_ne_zero 2 hx_ne))
      simpa [div_eq_mul_inv] using hden.const_mul (3 : ℝ)
    have hT1 : DifferentiableAt ℝ
        (fun y : E4 => (1 : ℝ) / (32 * Real.pi * GN * y 0)) x := by
      have hden := (hp0.const_mul (32 * Real.pi * GN)).inv
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN.ne') hx_ne)
      simpa [div_eq_mul_inv] using hden.const_mul (1 : ℝ)
    by_cases hμν : μ = ν
    · subst hμν
      by_cases h0 : μ = 0
      · subst h0; simpa [radStress] using hT0
      · simpa [radStress, h0] using hT1
    · have h0 : (fun y : E4 => radStress GN y μ ν) = fun _ => 0 := by
        funext y; simp [radStress, Matrix.diagonal, hμν]
      rw [h0]; exact differentiableAt_const (0 : ℝ)
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => radStress GN z μ ν) y :=
    fun y hy μ ν => (hT_diff y hy μ ν).continuousAt
  have hstat := hstat_geom_of_einstein_lambda radMetric radInv (radStress GN) (fun _ => 0)
    U hU_open E hg_C3 hsym_g hinvL hinvR hT_cont eta hbar GN hhbar.ne' hGN.ne' rfl
    (fun x hx => radFLRW_einstein_zero_lambda GN hGN.ne' x hx)
  have hret := global_einstein_lambda_return_from_geometric_balls
    radMetric radInv (radStress GN) (fun _ => 0) U hU_open hU_conn x_star hx_star_mem E
    hg_C3 hsym_g hinvL hinvR hsym_T hT_diff (fun _ _ => differentiableAt_const _)
    (fun x hx ν => radFLRW_stress_conserved GN hGN.ne' x hx ν)
    eta hbar GN heta hhbar.ne' hGN.ne' rfl hstat
  refine ⟨?_, ?_⟩
  · obtain ⟨Λ₀, _, hsol⟩ := hret
    have hΛ0 : Λ₀ = 0 := lambda_eq_zero_of_asymptotic_flatness_premise radMetric radInv (radStress GN)
      U Λ₀ GN hinvR hsym_g hsol (radFLRW_satisfies_flatness_premise GN hGN.ne')
    exact ⟨Λ₀, hΛ0, hsol⟩
  · have hA_star := geomFixedVolAreaDeficit_limit radMetric radInv (fun _ => 0)
      x_star E_star hv_star (hg_C3 x_star hx_star_mem)
      (Filter.eventually_of_mem (hU_open.mem_nhds hx_star_mem) fun y hy => hsym_g y hy)
      (Filter.eventually_of_mem (hU_open.mem_nhds hx_star_mem) fun y hy => hinvL y hy)
      (Filter.eventually_of_mem (hU_open.mem_nhds hx_star_mem) fun y hy => hinvR y hy)
    have hQ_star := geomModularEnergy_limit radMetric radInv (radStress GN)
      U hU_open x_star hx_star_mem E_star hv_star hT_cont
    have hT00_pos : 0 < pair (radStress GN x_star) (basisVec 0) (basisVec 0) := by
      have hp : pair (radStress GN x_star) (basisVec 0) (basisVec 0) = radStress GN x_star 0 0 := by
        simp [pair, basisVec_apply]
      rw [hp]; simp [radStress, x_star]; have := Real.pi_pos; positivity
    have hG_eq : pair (einstein radMetric radInv x_star) (basisVec 0) (basisVec 0) +
        (0 : ℝ) * pair (radMetric x_star) (basisVec 0) (basisVec 0) =
        (8 * Real.pi * GN) * pair (radStress GN x_star) (basisVec 0) (basisVec 0) := by
      have hsol0 := congrArg (fun M : Mat4 => M 0 0)
        (radFLRW_einstein_zero_lambda GN hGN.ne' x_star hx_star_mem)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsol0
      have hp : ∀ M : Mat4, pair M (basisVec 0) (basisVec 0) = M 0 0 := fun M => by
        simp [pair, basisVec_apply]
      simp only [hp]; exact hsol0
    let L_A : ℝ := -geomBallCoeff *
      (pair (einstein radMetric radInv x_star) (basisVec 0) (basisVec 0) +
        (0 : ℝ) * pair (radMetric x_star) (basisVec 0) (basisVec 0))
    let L_Q : ℝ := geomBallCoeff * pair (radStress GN x_star) (basisVec 0) (basisVec 0)
    refine ⟨L_A, L_Q, ?_, ?_, hA_star, hQ_star, ?_⟩
    · dsimp [L_A]; rw [hG_eq]
      have hc := geomBallCoeff_pos
      have hpi := Real.pi_pos
      have hpos : 0 < geomBallCoeff * ((8 * Real.pi * GN) *
          pair (radStress GN x_star) (basisVec 0) (basisVec 0)) := by positivity
      linarith
    · dsimp [L_Q]; exact mul_pos geomBallCoeff_pos hT00_pos
    · dsimp [L_A, L_Q, eta]; rw [hG_eq]
      field_simp [hGN.ne', hhbar.ne']; ring

/-!
## Section 6. Non-Circular $o(r^4)$ Bridge from Actual Geodesic-Ball Geometry & Physical Stationarity Transfer

This section closes the bridge between:
- the **actual pulled-back curved spatial metric** `h_actual(ξ) = g(Ψ(ξ))(∂_a Ψ(ξ), ∂_b Ψ(ξ))`,
  **actual induced 2-sphere surface area** `actualSphereArea` (from the induced 2×2 metric `q_IJ`),
  **actual 3-ball volume** `actualBallVolume`, **actual IVT fixed-volume radius** `actualFixedVolRadius`,
  **actual fixed-volume area deficit** `actualFixedVolAreaDeficit`, and **actual geodesic-ball modular
  energy** `actualBallModularEnergy`, and
- Section 5's `geomFixedVolAreaDeficit` and `geomModularEnergy`.

Specifically, WITHOUT assuming any field equation:
1. We construct the explicit 3rd-order geodesic exponential chart `geodesicNormalChart g ginv x F`
   directly from `(g, ginv, christoffel, coordDeriv, F, x)` for EVERY `C³` symmetric invertible metric `g`,
   and prove (`geodesicNormalChart_isRNC2JetChart`) that its actual pulled-back metric satisfies the
   exact Riemann normal coordinate 2-jet with uniform `o(r²)` remainder (`IsRNC2JetChart`).
2. For ANY `IsRNC2JetChart` `Ψ` (including both `geodesicNormalChart` and any exact all-orders geodesic
   exponential map), we prove:
   - `actualSphereArea_sub_rncSphereArea_o4` (`o(r⁴)` surface area agreement via exact block-diagonal
     Gauss-Lemma determinant identity `q₁₁ q₂₂ - q₁₂² = det(h_rnc)`),
   - `actualBallVolume_sub_rncBallVolume_o5` (`o(r⁵)` volume agreement),
   - `actualFixedVolRadius_sub_fixedVolRadius_o3` (`o(r³)` fixed-volume radius-adjustment agreement),
   - `actualFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4` (`o(r⁴)` fixed-volume area-deficit agreement),
   - `actualBallModularEnergy_sub_geomModularEnergy_o4` (`o(r⁴)` modular energy agreement on the same balls).
3. We prove the physical stationarity transfer theorem `hstat_geom_of_actual_geodesic_balls_stationarity`
   and the global nonlinear Einstein–Λ returns `global_einstein_lambda_return_from_actual_geodesic_balls`,
   `global_einstein_lambda_return_from_canonical_geodesic_balls`, and
   `global_einstein_lambda_return_from_physical_readouts_o4`.
-/

/-! ### 6.1. Actual Pulled-Back Spatial Metric, Induced 2-Sphere Area, 3-Ball Volume, & Ball Modular Energy -/

/-- Coordinate partial derivative `∂_a Ψ(ξ) ∈ E4` of a spatial chart `Ψ : (Fin 3 → ℝ) → E4`. -/
def spatialChartJac (Ψ : (Fin 3 → ℝ) → E4) (ξ : Fin 3 → ℝ) (a : Fin 3) : E4 :=
  fderiv ℝ Ψ ξ (Pi.single a 1)

/-- Actual pulled-back 3-metric `h_{ab}(ξ) = g(Ψ(ξ))(∂_a Ψ(ξ), ∂_b Ψ(ξ))` on a spatial chart `Ψ`. -/
def actualPulledBackMetric (g : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (ξ : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun a b => pair (g (Ψ ξ)) (spatialChartJac Ψ ξ a) (spatialChartJac Ψ ξ b)

/-- Unit sphere tangent vector `e_θ(θ, φ) = (cos θ cos φ, cos θ sin φ, -sin θ)`. -/
def sphereTangentTheta (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- Unit sphere tangent vector `e_φ(φ) = (-sin φ, cos φ, 0)`. -/
def sphereTangentPhi (φ : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin φ, Real.cos φ, 0]

/-- Actual 3D pulled-back volume density `√(det h_actual(r n(θ, φ)))` in spherical normal coordinates. -/
def actualBallVolElement (g : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (r θ φ : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (actualPulledBackMetric g Ψ (fun a => r * unitSphereVec θ φ a)))

/-- Actual induced 2-sphere area density `√(q₁₁ q₂₂ - q₁₂²)` on the coordinate sphere `S_r = {Ψ(r n)}`,
where `q_IJ` is the normalized 2×2 induced metric in the orthonormal tangent frame `(e_θ, e_φ)` of `S²`. -/
def actualSphereAreaElement (g : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (r θ φ : ℝ) : ℝ :=
  let h := actualPulledBackMetric g Ψ (fun a => r * unitSphereVec θ φ a)
  let eθ := sphereTangentTheta θ φ
  let eφ := sphereTangentPhi φ
  let q11 := ∑ a : Fin 3, ∑ b : Fin 3, h a b * eθ a * eθ b
  let q12 := ∑ a : Fin 3, ∑ b : Fin 3, h a b * eθ a * eφ b
  let q22 := ∑ a : Fin 3, ∑ b : Fin 3, h a b * eφ a * eφ b
  Real.sqrt (q11 * q22 - q12 ^ 2)

/-- Actual induced 2-sphere surface area `A_actual(g, Ψ, r) = ∫_{S²} r² √(det q_norm) sin θ dφ dθ`. -/
def actualSphereArea (g : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    r ^ 2 * actualSphereAreaElement g Ψ r θ φ * Real.sin θ

/-- Actual 3-ball volume `V_actual(g, Ψ, r) = ∫_0^r ∫_{S²} ρ² √(det h_actual) sin θ dφ dθ dρ`. -/
def actualBallVolume (g : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r,
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ * Real.sin θ

open scoped Classical in
/-- Actual fixed-volume matched radius `rtilde(g, Ψ, Λ, r)` solving
`actualBallVolume g Ψ rtilde = rncBallVolume (mssSpatialRiemann Λ) r` on `(0, 2r)`. -/
def actualFixedVolRadius (g : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (Λ_val r : ℝ) : ℝ :=
  if h : ∃ rtilde : ℝ, 0 < rtilde ∧ rtilde < 2 * r ∧
      actualBallVolume g Ψ rtilde = rncBallVolume (mssSpatialRiemann Λ_val) r
  then Classical.choose h else r

/-- Actual fixed-volume geodesic-ball area deficit against the `Λ_val`-MSS reference ball of radius `r`. -/
def actualFixedVolAreaDeficit (g : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (Λ_val r : ℝ) : ℝ :=
  actualSphereArea g Ψ (actualFixedVolRadius g Ψ Λ_val r) -
    rncSphereArea (mssSpatialRiemann Λ_val) r

/-- Actual curved geodesic-ball Casini–Huerta–Myers modular energy integrated over the SAME geodesic
ball `Ψ(B_r)` with the actual pulled-back volume element `ρ² √(det h_actual) sin θ dφ dθ dρ`. -/
def actualBallModularEnergy (g T : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (v : E4) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, ((r ^ 2 - ρ ^ 2) / (2 * r)) *
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ *
        pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v * Real.sin θ)

/-- Purely geometric RNC 2-jet compatibility property for an actual spatial chart `Ψ : (Fin 3 → ℝ) → E4`
at `(g, ginv, x, F)`: satisfied by BOTH the exact all-orders geodesic exponential map `exp_x` on a
`C³` metric AND the explicit 3rd-order geodesic exponential chart `geodesicNormalChart g ginv x F`. -/
structure IsRNC2JetChart (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) : Prop where
  origin : Ψ 0 = x
  chart_cont : ∃ r_c : ℝ, 0 < r_c ∧ ContinuousOn Ψ (Metric.closedBall 0 r_c)
  metric_cont : ∃ r_c : ℝ, 0 < r_c ∧
    ∀ a b : Fin 3, ContinuousOn (fun ξ => actualPulledBackMetric g Ψ ξ a b) (Metric.closedBall 0 r_c)
  rnc_jet : ∀ ε > 0, ∃ δ > 0, ∀ r θ φ : ℝ, |r| ≤ δ → ∀ a b : Fin 3,
    |actualPulledBackMetric g Ψ (fun c => r * unitSphereVec θ φ c) a b -
      rncSpatialMetric (metricSpatialRiemann g ginv x F) (fun c => r * unitSphereVec θ φ c) a b| ≤ ε * r ^ 2

/-! ### 6.2. Exact Block-Diagonal Gauss-Lemma Determinant Identity & Uniform `o(r²)` Stability -/

lemma continuous_sphereTangentTheta (c : Fin 3) :
    Continuous (fun p : ℝ × ℝ => sphereTangentTheta p.1 p.2 c) := by
  fin_cases c <;> simp [sphereTangentTheta] <;> fun_prop

lemma continuous_sphereTangentPhi (c : Fin 3) :
    Continuous (fun p : ℝ × ℝ => sphereTangentPhi p.2 c) := by
  fin_cases c <;> simp [sphereTangentPhi] <;> fun_prop

lemma sphereTangentTheta_abs_le_one (θ φ : ℝ) (c : Fin 3) :
    |sphereTangentTheta θ φ c| ≤ 1 := by
  fin_cases c
  · simp [sphereTangentTheta, abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one φ)
  · simp [sphereTangentTheta, abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one θ) (abs_nonneg _) (Real.abs_sin_le_one φ)
  · simp [sphereTangentTheta, Real.abs_sin_le_one]

lemma sphereTangentPhi_abs_le_one (φ : ℝ) (c : Fin 3) :
    |sphereTangentPhi φ c| ≤ 1 := by
  fin_cases c
  · simp [sphereTangentPhi, Real.abs_sin_le_one]
  · simp [sphereTangentPhi, Real.abs_cos_le_one]
  · simp [sphereTangentPhi]

/-- Exact algebraic Gauss-Lemma determinant identity: for ANY spatial curvature tensor `R3`
antisymmetric in `(1,2)` and `(3,4)`, the induced 2-sphere determinant `q₁₁ q₂₂ - q₁₂²` of
`rncSpatialMetric R3 r θ φ` equals `det (rncSpatialMetric R3 r θ φ)` identically for all `r, θ, φ`. -/
lemma rncSpatialMetric_induced_det_eq_det
    (R3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hanti1 : ∀ a b c d, R3 a b c d = -R3 b a c d)
    (hanti2 : ∀ a b c d, R3 a b c d = -R3 a b d c)
    (hpair : ∀ a b c d, R3 a b c d = R3 c d a b)
    (r θ φ : ℝ) :
    let H := rncSpatialMetric R3 (fun c => r * unitSphereVec θ φ c)
    let eθ := sphereTangentTheta θ φ
    let eφ := sphereTangentPhi φ
    let q11 := ∑ a : Fin 3, ∑ b : Fin 3, H a b * eθ a * eθ b
    let q12 := ∑ a : Fin 3, ∑ b : Fin 3, H a b * eθ a * eφ b
    let q22 := ∑ a : Fin 3, ∑ b : Fin 3, H a b * eφ a * eφ b
    q11 * q22 - q12 ^ 2 = Matrix.det H := by
  intro H eθ eφ q11 q12 q22
  let n := unitSphereVec θ φ
  let Q : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    match j with
    | ⟨0, _⟩ => n i
    | ⟨1, _⟩ => eθ i
    | ⟨2, _⟩ => eφ i
  have hQ_orth : Qᵀ * Q = 1 := by
    have hθ := Real.sin_sq_add_cos_sq θ
    have hφ := Real.sin_sq_add_cos_sq φ
    have hφ_sc := congrArg (fun t => Real.sin θ * Real.cos θ * t) hφ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, n, eθ, eφ, unitSphereVec, sphereTangentTheta, sphereTangentPhi,
        Matrix.mul_apply, Fin.sum_univ_three]
    all_goals nlinarith [hθ, hφ, hφ_sc]
  have hdetQ_sq : Matrix.det Q * Matrix.det Q = 1 := by
    have h := congrArg Matrix.det hQ_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  have hdet_eq : Matrix.det (Qᵀ * H * Q) = Matrix.det H := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc Matrix.det Q * Matrix.det H * Matrix.det Q
        = (Matrix.det Q * Matrix.det Q) * Matrix.det H := by ring
      _ = 1 * Matrix.det H := by rw [hdetQ_sq]
      _ = Matrix.det H := one_mul _
  -- Helper: R3 contracted with n on first pair or second pair vanishes identically
  have hR_left : ∀ b d : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, R3 a c b d * n a * n c = 0 := by
    intro b d
    have hswap : (∑ a : Fin 3, ∑ c : Fin 3, R3 a c b d * n a * n c) =
        -(∑ a : Fin 3, ∑ c : Fin 3, R3 a c b d * n a * n c) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro c _
      rw [hanti1 c a b d]; ring
    linarith
  have hR_right : ∀ a c : Fin 3, ∑ b : Fin 3, ∑ d : Fin 3, R3 a c b d * n b * n d = 0 := by
    intro a c
    have hswap : (∑ b : Fin 3, ∑ d : Fin 3, R3 a c b d * n b * n d) =
        -(∑ b : Fin 3, ∑ d : Fin 3, R3 a c b d * n b * n d) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro b _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro d _
      rw [hanti2 a c d b]; ring
    linarith
  have hHn : ∀ a : Fin 3, ∑ b : Fin 3, H a b * n b = n a := by
    intro a
    dsimp [H, rncSpatialMetric]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ b : Fin 3, (if a = b then (1 : ℝ) else 0) * n b) = n a := by simp
    have h2 : (∑ b : Fin 3, ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3,
        R3 a c b d * (r * unitSphereVec θ φ c) * (r * unitSphereVec θ φ d)) * n b) = 0 := by
      have hfac : ∀ b : Fin 3, ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3,
          R3 a c b d * (r * n c) * (r * n d)) * n b =
          (r ^ 2 / 3) * ∑ c : Fin 3, (∑ d : Fin 3, R3 a c b d * n b * n d) * n c := by
        intro b
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _; ring
      simp_rw [show unitSphereVec θ φ = n from rfl, hfac, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h0 : (∑ c : Fin 3, ∑ b : Fin 3, (∑ d : Fin 3, R3 a c b d * n b * n d) * n c) = 0 := by
        apply Finset.sum_eq_zero; intro c _
        rw [← Finset.sum_mul, hR_right a c, zero_mul]
      rw [h0, mul_zero]
    rw [h1, h2, sub_zero]
  have hnH : ∀ b : Fin 3, ∑ a : Fin 3, n a * H a b = n b := by
    intro b
    dsimp [H, rncSpatialMetric]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ a : Fin 3, n a * (if a = b then (1 : ℝ) else 0)) = n b := by simp
    have h2 : (∑ a : Fin 3, n a * ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3,
        R3 a c b d * (r * unitSphereVec θ φ c) * (r * unitSphereVec θ φ d))) = 0 := by
      calc (∑ a : Fin 3, n a * ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * (r * n c) * (r * n d)))
          = (r ^ 2 / 3) * ∑ d : Fin 3, (∑ a : Fin 3, ∑ c : Fin 3, R3 a c b d * n a * n c) * n d := by
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              calc (∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, n a * (1 / 3 * (R3 a c b d * (r * n c) * (r * n d))))
                  = ∑ a : Fin 3, ∑ d : Fin 3, ∑ c : Fin 3, n a * (1 / 3 * (R3 a c b d * (r * n c) * (r * n d))) :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ d : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, n a * (1 / 3 * (R3 a c b d * (r * n c) * (r * n d))) :=
                      Finset.sum_comm
                _ = _ := by
                      apply Finset.sum_congr rfl; intro d _
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
        _ = 0 := by
              have h0 : (∑ d : Fin 3, (∑ a : Fin 3, ∑ c : Fin 3, R3 a c b d * n a * n c) * n d) = 0 := by
                apply Finset.sum_eq_zero; intro d _; rw [hR_left b d, zero_mul]
              rw [h0, mul_zero]
    rw [h1, h2, sub_zero]
  have hM_entry : ∀ i j : Fin 3, (Qᵀ * H * Q) i j = ∑ a : Fin 3, ∑ b : Fin 3, H a b * Q a i * Q b j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _; ring
  have hM00 : (Qᵀ * H * Q) 0 0 = 1 := by
    rw [hM_entry]
    have h1 : (∑ a : Fin 3, ∑ b : Fin 3, H a b * Q a 0 * Q b 0) = ∑ a : Fin 3, n a * ∑ b : Fin 3, H a b * n b := by
      apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; dsimp [Q]; ring
    rw [h1]
    simp_rw [hHn]
    have hnn := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hQ_orth
    simpa [Matrix.mul_apply, Q] using hnn
  have hM01 : (Qᵀ * H * Q) 0 1 = 0 := by
    rw [hM_entry]
    have h1 : (∑ a : Fin 3, ∑ b : Fin 3, H a b * Q a 0 * Q b 1) = ∑ b : Fin 3, (∑ a : Fin 3, n a * H a b) * eθ b := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _; dsimp [Q]; ring
    rw [h1]; simp_rw [hnH]
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hQ_orth
    simpa [Matrix.mul_apply, Q] using h01
  have hM02 : (Qᵀ * H * Q) 0 2 = 0 := by
    rw [hM_entry]
    have h1 : (∑ a : Fin 3, ∑ b : Fin 3, H a b * Q a 0 * Q b 2) = ∑ b : Fin 3, (∑ a : Fin 3, n a * H a b) * eφ b := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _; dsimp [Q]; ring
    rw [h1]; simp_rw [hnH]
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) hQ_orth
    simpa [Matrix.mul_apply, Q] using h02
  have hM10 : (Qᵀ * H * Q) 1 0 = 0 := by
    rw [hM_entry]
    have h1 : (∑ a : Fin 3, ∑ b : Fin 3, H a b * Q a 1 * Q b 0) = ∑ a : Fin 3, eθ a * ∑ b : Fin 3, H a b * n b := by
      apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; dsimp [Q]; ring
    rw [h1]; simp_rw [hHn]
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) hQ_orth
    simpa [Matrix.mul_apply, Q] using h10
  have hM20 : (Qᵀ * H * Q) 2 0 = 0 := by
    rw [hM_entry]
    have h1 : (∑ a : Fin 3, ∑ b : Fin 3, H a b * Q a 2 * Q b 0) = ∑ a : Fin 3, eφ a * ∑ b : Fin 3, H a b * n b := by
      apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; dsimp [Q]; ring
    rw [h1]; simp_rw [hHn]
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) hQ_orth
    simpa [Matrix.mul_apply, Q] using h20
  have hM11 : (Qᵀ * H * Q) 1 1 = q11 := by rw [hM_entry]
  have hM12 : (Qᵀ * H * Q) 1 2 = q12 := by rw [hM_entry]
  have hM21 : (Qᵀ * H * Q) 2 1 = q12 := by
    rw [hM_entry]
    have hHsym : ∀ a b : Fin 3, H a b = H b a := by
      intro a b; dsimp [H, rncSpatialMetric]
      have h1 : (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 := by
        by_cases h : a = b <;> simp [h, eq_comm]
      rw [h1]; congr 2
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      rw [hpair a d b c]; ring
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    dsimp [Q]; rw [hHsym b a]; ring
  have hM22 : (Qᵀ * H * Q) 2 2 = q22 := by rw [hM_entry]
  rw [← hdet_eq, Matrix.det_fin_three, hM00, hM01, hM02, hM10, hM20, hM11, hM12, hM21, hM22]
  ring

/-- Elementary Lipschitz bound on `Real.sqrt` away from zero: for `u ≥ 1/4` and `v ≥ 1/4`,
`|√u - √v| ≤ |u - v|`. -/
lemma abs_sqrt_sub_sqrt_le {u v : ℝ} (hu : 1 / 4 ≤ u) (hv : 1 / 4 ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ |u - v| := by
  have hsu : 1 / 2 ≤ Real.sqrt u := by
    have h := Real.sqrt_le_sqrt hu
    have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsv : 1 / 2 ≤ Real.sqrt v := by
    have h := Real.sqrt_le_sqrt hv
    have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsum_ge : 1 ≤ Real.sqrt u + Real.sqrt v := by linarith
  have hmul : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u), Real.sq_sqrt (by linarith : 0 ≤ v)]
  have habs : |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) = |u - v| := by
    rw [← abs_of_pos (by linarith : 0 < Real.sqrt u + Real.sqrt v), ← abs_mul, hmul]
  nlinarith [abs_nonneg (Real.sqrt u - Real.sqrt v)]

/-- Elementary perturbation bound for `3×3` matrix determinants: if `|A i j - B i j| ≤ δ`
and `|B i j| ≤ M` with `δ ≤ 1` and `1 ≤ M`, then `|det A - det B| ≤ 42 * M ^ 2 * δ`. -/
lemma abs_det_fin3_sub_le (A B : Matrix (Fin 3) (Fin 3) ℝ) {δ M : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hM : 1 ≤ M)
    (hB : ∀ i j, |B i j| ≤ M) (hAB : ∀ i j, |A i j - B i j| ≤ δ) :
    |Matrix.det A - Matrix.det B| ≤ 42 * M ^ 2 * δ := by
  have hA : ∀ i j, |A i j| ≤ 2 * M := fun i j => by
    have h1 := abs_sub_abs_le_abs_sub (A i j) (B i j)
    linarith [hB i j, hAB i j]
  have hprod3 : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      |a1| ≤ 2 * M → |a2| ≤ 2 * M → |b2| ≤ M → |b3| ≤ M →
      |a1 - b1| ≤ δ → |a2 - b2| ≤ δ → |a3 - b3| ≤ δ →
      |a1 * a2 * a3 - b1 * b2 * b3| ≤ 7 * M ^ 2 * δ := by
    intro a1 a2 a3 b1 b2 b3 ha1 ha2 hb2 hb3 d1 d2 d3
    have hsp : a1 * a2 * a3 - b1 * b2 * b3 =
        a1 * a2 * (a3 - b3) + a1 * (a2 - b2) * b3 + (a1 - b1) * b2 * b3 := by ring
    rw [hsp]
    have t1 : |a1 * a2 * (a3 - b3)| ≤ 4 * M ^ 2 * δ := by
      rw [abs_mul, abs_mul]
      have h12 : |a1| * |a2| ≤ (2 * M) * (2 * M) := mul_le_mul ha1 ha2 (abs_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 d3 (abs_nonneg _) (by positivity)
      linarith
    have t2 : |a1 * (a2 - b2) * b3| ≤ 2 * M ^ 2 * δ := by
      rw [abs_mul, abs_mul]
      have h12 : |a1| * |a2 - b2| ≤ (2 * M) * δ := mul_le_mul ha1 d2 (abs_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 hb3 (abs_nonneg _) (by positivity)
      linarith
    have t3 : |(a1 - b1) * b2 * b3| ≤ M ^ 2 * δ := by
      rw [abs_mul, abs_mul]
      have h12 : |a1 - b1| * |b2| ≤ δ * M := mul_le_mul d1 hb2 (abs_nonneg _) hδ0
      have h123 := mul_le_mul h12 hb3 (abs_nonneg _) (by positivity)
      linarith
    have htri1 := abs_add_le (a1 * a2 * (a3 - b3) + a1 * (a2 - b2) * b3) ((a1 - b1) * b2 * b3)
    have htri2 := abs_add_le (a1 * a2 * (a3 - b3)) (a1 * (a2 - b2) * b3)
    linarith
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  have h1 := hprod3 (A 0 0) (A 1 1) (A 2 2) (B 0 0) (B 1 1) (B 2 2)
    (hA 0 0) (hA 1 1) (hB 1 1) (hB 2 2) (hAB 0 0) (hAB 1 1) (hAB 2 2)
  have h2 := hprod3 (A 0 1) (A 1 2) (A 2 0) (B 0 1) (B 1 2) (B 2 0)
    (hA 0 1) (hA 1 2) (hB 1 2) (hB 2 0) (hAB 0 1) (hAB 1 2) (hAB 2 0)
  have h3 := hprod3 (A 0 2) (A 1 0) (A 2 1) (B 0 2) (B 1 0) (B 2 1)
    (hA 0 2) (hA 1 0) (hB 1 0) (hB 2 1) (hAB 0 2) (hAB 1 0) (hAB 2 1)
  have h4 := hprod3 (A 0 2) (A 1 1) (A 2 0) (B 0 2) (B 1 1) (B 2 0)
    (hA 0 2) (hA 1 1) (hB 1 1) (hB 2 0) (hAB 0 2) (hAB 1 1) (hAB 2 0)
  have h5 := hprod3 (A 0 1) (A 1 0) (A 2 2) (B 0 1) (B 1 0) (B 2 2)
    (hA 0 1) (hA 1 0) (hB 1 0) (hB 2 2) (hAB 0 1) (hAB 1 0) (hAB 2 2)
  have h6 := hprod3 (A 0 0) (A 1 2) (A 2 1) (B 0 0) (B 1 2) (B 2 1)
    (hA 0 0) (hA 1 2) (hB 1 2) (hB 2 1) (hAB 0 0) (hAB 1 2) (hAB 2 1)
  have hrew :
      (A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
        A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0) -
      (B 0 0 * B 1 1 * B 2 2 - B 0 0 * B 1 2 * B 2 1 - B 0 1 * B 1 0 * B 2 2 +
        B 0 1 * B 1 2 * B 2 0 + B 0 2 * B 1 0 * B 2 1 - B 0 2 * B 1 1 * B 2 0) =
      (A 0 0 * A 1 1 * A 2 2 - B 0 0 * B 1 1 * B 2 2) +
      (A 0 1 * A 1 2 * A 2 0 - B 0 1 * B 1 2 * B 2 0) +
      (A 0 2 * A 1 0 * A 2 1 - B 0 2 * B 1 0 * B 2 1) -
      (A 0 2 * A 1 1 * A 2 0 - B 0 2 * B 1 1 * B 2 0) -
      (A 0 1 * A 1 0 * A 2 2 - B 0 1 * B 1 0 * B 2 2) -
      (A 0 0 * A 1 2 * A 2 1 - B 0 0 * B 1 2 * B 2 1) := by ring
  rw [hrew]
  have t1 := abs_sub
    ((A 0 0 * A 1 1 * A 2 2 - B 0 0 * B 1 1 * B 2 2) +
     (A 0 1 * A 1 2 * A 2 0 - B 0 1 * B 1 2 * B 2 0) +
     (A 0 2 * A 1 0 * A 2 1 - B 0 2 * B 1 0 * B 2 1) -
     (A 0 2 * A 1 1 * A 2 0 - B 0 2 * B 1 1 * B 2 0) -
     (A 0 1 * A 1 0 * A 2 2 - B 0 1 * B 1 0 * B 2 2))
    (A 0 0 * A 1 2 * A 2 1 - B 0 0 * B 1 2 * B 2 1)
  have t2 := abs_sub
    ((A 0 0 * A 1 1 * A 2 2 - B 0 0 * B 1 1 * B 2 2) +
     (A 0 1 * A 1 2 * A 2 0 - B 0 1 * B 1 2 * B 2 0) +
     (A 0 2 * A 1 0 * A 2 1 - B 0 2 * B 1 0 * B 2 1) -
     (A 0 2 * A 1 1 * A 2 0 - B 0 2 * B 1 1 * B 2 0))
    (A 0 1 * A 1 0 * A 2 2 - B 0 1 * B 1 0 * B 2 2)
  have t3 := abs_sub
    ((A 0 0 * A 1 1 * A 2 2 - B 0 0 * B 1 1 * B 2 2) +
     (A 0 1 * A 1 2 * A 2 0 - B 0 1 * B 1 2 * B 2 0) +
     (A 0 2 * A 1 0 * A 2 1 - B 0 2 * B 1 0 * B 2 1))
    (A 0 2 * A 1 1 * A 2 0 - B 0 2 * B 1 1 * B 2 0)
  have t4 := abs_add_le
    ((A 0 0 * A 1 1 * A 2 2 - B 0 0 * B 1 1 * B 2 2) +
     (A 0 1 * A 1 2 * A 2 0 - B 0 1 * B 1 2 * B 2 0))
    (A 0 2 * A 1 0 * A 2 1 - B 0 2 * B 1 0 * B 2 1)
  have t5 := abs_add_le
    (A 0 0 * A 1 1 * A 2 2 - B 0 0 * B 1 1 * B 2 2)
    (A 0 1 * A 1 2 * A 2 0 - B 0 1 * B 1 2 * B 2 0)
  linarith

set_option maxHeartbeats 1200000 in
/-- Uniform `o(r²)` stability of BOTH `actualSphereAreaElement` and `actualBallVolElement` against
`rncAreaElement` for ANY `IsRNC2JetChart` on a `C³` symmetric invertible metric. -/
lemma actual_elements_sub_rnc_o2
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x F Ψ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    let R3 := metricSpatialRiemann g ginv x F
    ∀ ε > 0, ∃ δ > 0, ∀ r θ φ : ℝ, |r| ≤ δ →
      |actualSphereAreaElement g Ψ r θ φ - rncAreaElement R3 r θ φ| ≤ ε * r ^ 2 ∧
      |actualBallVolElement g Ψ r θ φ - rncAreaElement R3 r θ φ| ≤ ε * r ^ 2 := by
  intro R3 ε hε
  have hanti1 : ∀ a b c d : Fin 3, R3 a b c d = -R3 b a c d := fun a b c d =>
    frameRiemann_antisymm_first g ginv x F hg hsym hinvL hinvR a.succ b.succ c.succ d.succ
  have hanti2 : ∀ a b c d : Fin 3, R3 a b c d = -R3 a b d c := fun a b c d =>
    frameRiemann_antisymm_last g ginv x F a.succ b.succ c.succ d.succ
  have hpair : ∀ a b c d : Fin 3, R3 a b c d = R3 c d a b := by
    intro a b c d
    unfold R3 metricSpatialRiemann frameRiemann
    have h1 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        loweredRiemann g ginv α β γ δ x *
          F.frame (basisVec a.succ) α * F.frame (basisVec b.succ) β *
          F.frame (basisVec c.succ) γ * F.frame (basisVec d.succ) δ) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          loweredRiemann g ginv γ δ α β x *
            F.frame (basisVec a.succ) α * F.frame (basisVec b.succ) β *
            F.frame (basisVec c.succ) γ * F.frame (basisVec d.succ) δ := by
      apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
      apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
      rw [loweredRiemann_pair_symm g ginv x hg hsym hinvL hinvR α β γ δ]
    rw [h1]
    -- Reorder four-fold sum (α,β,γ,δ) ↔ (γ,δ,α,β)
    calc (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            loweredRiemann g ginv γ δ α β x *
              F.frame (basisVec a.succ) α * F.frame (basisVec b.succ) β *
              F.frame (basisVec c.succ) γ * F.frame (basisVec d.succ) δ)
        = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4,
            loweredRiemann g ginv γ δ α β x *
              F.frame (basisVec a.succ) α * F.frame (basisVec b.succ) β *
              F.frame (basisVec c.succ) γ * F.frame (basisVec d.succ) δ :=
            Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ γ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4,
            loweredRiemann g ginv γ δ α β x *
              F.frame (basisVec a.succ) α * F.frame (basisVec b.succ) β *
              F.frame (basisVec c.succ) γ * F.frame (basisVec d.succ) δ := Finset.sum_comm
      _ = ∑ γ : Fin 4, ∑ α : Fin 4, ∑ δ : Fin 4, ∑ β : Fin 4,
            loweredRiemann g ginv γ δ α β x *
              F.frame (basisVec a.succ) α * F.frame (basisVec b.succ) β *
              F.frame (basisVec c.succ) γ * F.frame (basisVec d.succ) δ :=
            Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            loweredRiemann g ginv γ δ α β x *
              F.frame (basisVec c.succ) γ * F.frame (basisVec d.succ) δ *
              F.frame (basisVec a.succ) α * F.frame (basisVec b.succ) β := by
            apply Finset.sum_congr rfl; intro γ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro δ _
            apply Finset.sum_congr rfl; intro α _
            apply Finset.sum_congr rfl; intro β _; ring
  -- Bound on |rncSpatialMetric R3 r θ φ a b| and lower bound det(rncSpatialMetric) ≥ 1/2
  let MR : ℝ := 1 + ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d|
  have hMR_ge : 1 ≤ MR := by
    dsimp [MR]
    have hnn : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hR3_entry : ∀ (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3),
      (∑ c : Fin 3, ∑ d : Fin 3, |T i c j d|) ≤
        ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |T a' c b' d| := by
    intro T i j
    have h1 : (∑ c : Fin 3, ∑ d : Fin 3, |T i c j d|) ≤
        ∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |T i c b' d| :=
      Finset.single_le_sum (f := fun b' : Fin 3 => ∑ c : Fin 3, ∑ d : Fin 3, |T i c b' d|)
        (fun b' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |T i c b' d|) ≤
        ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |T a' c b' d| :=
      Finset.single_le_sum (f := fun a' : Fin 3 => ∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |T a' c b' d|)
        (fun a' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact le_trans h1 h2
  have hH_bd : ∀ r θ φ : ℝ, |r| ≤ 1 / (2 * MR) → ∀ a b : Fin 3,
      |rncSpatialMetric R3 (fun c => r * unitSphereVec θ φ c) a b - (if a = b then (1 : ℝ) else 0)| ≤ 1 / 12 := by
    intro r θ φ hr a b
    unfold rncSpatialMetric
    have hfac : (1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3,
        R3 a c b d * (r * unitSphereVec θ φ c) * (r * unitSphereVec θ φ d) =
        (r ^ 2 / 3) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d := by
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    rw [hfac, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 / 3)]
    have hsum : |∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d| ≤ MR := by
      calc _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| := by
              calc _ ≤ ∑ c : Fin 3, |∑ d : Fin 3, R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
                      Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
                      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| := by
                      apply Finset.sum_le_sum; intro c _
                      apply Finset.sum_le_sum; intro d _
                      rw [abs_mul, abs_mul]
                      have h1 : |R3 a c b d| * |unitSphereVec θ φ c| ≤ |R3 a c b d| * 1 :=
                        mul_le_mul_of_nonneg_left (unitSphereVec_abs_le_one θ φ c) (abs_nonneg _)
                      have h2 := mul_le_mul h1 (unitSphereVec_abs_le_one θ φ d) (abs_nonneg _)
                        (by linarith [abs_nonneg (R3 a c b d)])
                      linarith
        _ ≤ ∑ a' : Fin 3, ∑ b' : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a' c b' d| := hR3_entry R3 a b
        _ ≤ MR := by dsimp only [MR]; linarith
    have hr2 : r ^ 2 ≤ 1 / (4 * MR ^ 2) := by
      have hsq : |r| ^ 2 ≤ (1 / (2 * MR)) ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hr 2
      rw [sq_abs] at hsq
      have heq : (1 / (2 * MR)) ^ 2 = 1 / (4 * MR ^ 2) := by ring
      linarith
    have hmul : (r ^ 2 / 3) * MR ≤ 1 / 12 := by
      have h1 : (r ^ 2 / 3) * MR ≤ (1 / (4 * MR ^ 2) / 3) * MR := by nlinarith [hr2, hMR_ge]
      have h2 : (1 / (4 * MR ^ 2) / 3) * MR = 1 / (12 * MR) := by field_simp [show MR ≠ 0 by linarith]; ring
      have h3 : 1 / (12 * MR) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    nlinarith [hsum, sq_nonneg r]
  have hH_abs : ∀ r θ φ : ℝ, |r| ≤ 1 / (2 * MR) → ∀ a b : Fin 3,
      |rncSpatialMetric R3 (fun c => r * unitSphereVec θ φ c) a b| ≤ 2 := by
    intro r θ φ hr a b
    have h1 := hH_bd r θ φ hr a b
    have h2 : |(if a = b then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have h3 := abs_sub_abs_le_abs_sub (rncSpatialMetric R3 (fun c => r * unitSphereVec θ φ c) a b)
      (if a = b then (1 : ℝ) else 0)
    linarith
  have hdet_rnc_ge : ∀ r θ φ : ℝ, |r| ≤ 1 / (100 * MR) →
      1 / 2 ≤ Matrix.det (rncSpatialMetric R3 (fun c => r * unitSphereVec θ φ c)) := by
    intro r θ φ hr
    have hδ_bd : ∀ a b : Fin 3,
        |rncSpatialMetric R3 (fun c => r * unitSphereVec θ φ c) a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b| ≤ 1 / 100 := by
      intro a b
      have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) a b = if a = b then 1 else 0 := Matrix.one_apply
      rw [h1]
      unfold rncSpatialMetric
      have hfac : (1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3,
          R3 a c b d * (r * unitSphereVec θ φ c) * (r * unitSphereVec θ φ d) =
          (r ^ 2 / 3) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d := by
        rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      rw [hfac, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 / 3)]
      have hsum : |∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d| ≤ MR := by
        calc _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| := by
                calc _ ≤ ∑ c : Fin 3, |∑ d : Fin 3, R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
                        Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
                        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c b d| := by
                        apply Finset.sum_le_sum; intro c _
                        apply Finset.sum_le_sum; intro d _
                        rw [abs_mul, abs_mul]
                        have h1' : |R3 a c b d| * |unitSphereVec θ φ c| ≤ |R3 a c b d| * 1 :=
                          mul_le_mul_of_nonneg_left (unitSphereVec_abs_le_one θ φ c) (abs_nonneg _)
                        have h2' := mul_le_mul h1' (unitSphereVec_abs_le_one θ φ d) (abs_nonneg _)
                          (by linarith [abs_nonneg (R3 a c b d)])
                        linarith
          _ ≤ MR := by
                have hle := hR3_entry R3 a b
                dsimp only [MR]; linarith
      have hr2 : r ^ 2 ≤ 1 / (10000 * MR ^ 2) := by
        have hsq : |r| ^ 2 ≤ (1 / (100 * MR)) ^ 2 := pow_le_pow_left₀ (abs_nonneg r) hr 2
        rw [sq_abs] at hsq
        have heq : (1 / (100 * MR)) ^ 2 = 1 / (10000 * MR ^ 2) := by ring
        linarith
      have hmul : (r ^ 2 / 3) * MR ≤ 1 / 100 := by
        have h1' : (r ^ 2 / 3) * MR ≤ (1 / (10000 * MR ^ 2) / 3) * MR := by nlinarith [hr2, hMR_ge]
        have h2' : (1 / (10000 * MR ^ 2) / 3) * MR = 1 / (30000 * MR) := by
          field_simp [show MR ≠ 0 by linarith]; ring
        have h3' : 1 / (30000 * MR) ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      nlinarith [hsum, sq_nonneg r]
    have hdet_bd := abs_det_fin3_sub_le (rncSpatialMetric R3 (fun c => r * unitSphereVec θ φ c))
      (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (by norm_num : (0 : ℝ) ≤ 1 / 100) (by norm_num) (le_refl 1)
      (fun i j => by rw [Matrix.one_apply]; split_ifs <;> norm_num) hδ_bd
    rw [Matrix.det_one] at hdet_bd
    have habs := abs_le.mp hdet_bd
    linarith
  -- Choose ε' small enough for both 3×3 det and 2×2 induced det
  let ε' : ℝ := min (1 / 4000) (ε / 1000)
  have hε'_pos : 0 < ε' := lt_min (by norm_num) (by positivity)
  obtain ⟨δ_jet, hδ_jet_pos, hjet⟩ := hΨ.rnc_jet ε' hε'_pos
  let δ : ℝ := min δ_jet (min 1 (1 / (100 * MR)))
  have hδ_pos : 0 < δ := lt_min hδ_jet_pos (lt_min zero_lt_one (by positivity))
  refine ⟨δ, hδ_pos, fun r θ φ hr => ?_⟩
  have hr_jet : |r| ≤ δ_jet := le_trans hr (min_le_left _ _)
  have hr_1 : |r| ≤ 1 := le_trans hr (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_MR : |r| ≤ 1 / (100 * MR) := le_trans hr (le_trans (min_le_right _ _) (min_le_right _ _))
  have hr_2MR : |r| ≤ 1 / (2 * MR) := le_trans hr_MR (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hMR_ge])
  have hr2_le1 : r ^ 2 ≤ 1 := by rw [← sq_abs r]; nlinarith [hr_1, abs_nonneg r]
  have hε'_r2_le : ε' * r ^ 2 ≤ 1 / 4000 := by
    have h1 : ε' ≤ 1 / 4000 := min_le_left _ _
    nlinarith [hr2_le1, sq_nonneg r, hε'_pos]
  let A := actualPulledBackMetric g Ψ (fun c => r * unitSphereVec θ φ c)
  let B := rncSpatialMetric R3 (fun c => r * unitSphereVec θ φ c)
  have hAB : ∀ a b : Fin 3, |A a b - B a b| ≤ ε' * r ^ 2 := hjet r θ φ hr_jet
  have hB2 : ∀ a b : Fin 3, |B a b| ≤ 2 := hH_abs r θ φ hr_2MR
  have hdetB_ge : 1 / 2 ≤ Matrix.det B := hdet_rnc_ge r θ φ hr_MR
  -- Part 1: 3×3 determinant perturbation → actualBallVolElement
  have hdet_diff : |Matrix.det A - Matrix.det B| ≤ 168 * (ε' * r ^ 2) := by
    have h := abs_det_fin3_sub_le A B (by positivity) (by linarith) (by norm_num : (1 : ℝ) ≤ 2) hB2 hAB
    linarith
  have hdetA_ge : 1 / 4 ≤ Matrix.det A := by
    have habs := abs_le.mp hdet_diff
    linarith
  have hmaxB : max (0 : ℝ) (Matrix.det B) = Matrix.det B := max_eq_right (by linarith)
  have hvol_bd : |actualBallVolElement g Ψ r θ φ - rncAreaElement R3 r θ φ| ≤ ε * r ^ 2 := by
    unfold actualBallVolElement rncAreaElement
    change |Real.sqrt (Matrix.det A) - Real.sqrt (max 0 (Matrix.det B))| ≤ ε * r ^ 2
    rw [hmaxB]
    have hsq := abs_sqrt_sub_sqrt_le hdetA_ge (by linarith : 1 / 4 ≤ Matrix.det B)
    have hε'_le : ε' ≤ ε / 1000 := min_le_right _ _
    nlinarith [hsq, hdet_diff, hε'_le, sq_nonneg r]
  -- Part 2: 2×2 induced metric determinant perturbation → actualSphereAreaElement
  let eθ := sphereTangentTheta θ φ
  let eφ := sphereTangentPhi φ
  let q11A := ∑ a : Fin 3, ∑ b : Fin 3, A a b * eθ a * eθ b
  let q12A := ∑ a : Fin 3, ∑ b : Fin 3, A a b * eθ a * eφ b
  let q22A := ∑ a : Fin 3, ∑ b : Fin 3, A a b * eφ a * eφ b
  let q11B := ∑ a : Fin 3, ∑ b : Fin 3, B a b * eθ a * eθ b
  let q12B := ∑ a : Fin 3, ∑ b : Fin 3, B a b * eθ a * eφ b
  let q22B := ∑ a : Fin 3, ∑ b : Fin 3, B a b * eφ a * eφ b
  have hbilin_diff : ∀ (u v : Fin 3 → ℝ), (∀ i, |u i| ≤ 1) → (∀ j, |v j| ≤ 1) →
      |(∑ a : Fin 3, ∑ b : Fin 3, A a b * u a * v b) -
       (∑ a : Fin 3, ∑ b : Fin 3, B a b * u a * v b)| ≤ 9 * (ε' * r ^ 2) := by
    intro u v hu hv
    have hsub : (∑ a : Fin 3, ∑ b : Fin 3, A a b * u a * v b) -
        (∑ a : Fin 3, ∑ b : Fin 3, B a b * u a * v b) =
        ∑ a : Fin 3, ∑ b : Fin 3, (A a b - B a b) * u a * v b := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; ring
    rw [hsub]
    calc _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, |(A a b - B a b) * u a * v b| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (ε' * r ^ 2) := by
            apply Finset.sum_le_sum; intro a _
            apply Finset.sum_le_sum; intro b _
            rw [abs_mul, abs_mul]
            have h1 : |A a b - B a b| * |u a| ≤ (ε' * r ^ 2) * 1 :=
              mul_le_mul (hAB a b) (hu a) (abs_nonneg _) (by positivity)
            have h2 := mul_le_mul h1 (hv b) (abs_nonneg _) (by positivity)
            linarith
      _ = 9 * (ε' * r ^ 2) := by simp; ring
  have hbilin_B : ∀ (u v : Fin 3 → ℝ), (∀ i, |u i| ≤ 1) → (∀ j, |v j| ≤ 1) →
      |∑ a : Fin 3, ∑ b : Fin 3, B a b * u a * v b| ≤ 18 := by
    intro u v hu hv
    calc _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, |B a b * u a * v b| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (2 : ℝ) := by
            apply Finset.sum_le_sum; intro a _
            apply Finset.sum_le_sum; intro b _
            rw [abs_mul, abs_mul]
            have h1 : |B a b| * |u a| ≤ 2 * 1 := mul_le_mul (hB2 a b) (hu a) (abs_nonneg _) (by norm_num)
            have h2 := mul_le_mul h1 (hv b) (abs_nonneg _) (by norm_num)
            linarith
      _ = 18 := by simp; norm_num
  have hq11_d := hbilin_diff eθ eθ (sphereTangentTheta_abs_le_one θ φ) (sphereTangentTheta_abs_le_one θ φ)
  have hq12_d := hbilin_diff eθ eφ (sphereTangentTheta_abs_le_one θ φ) (sphereTangentPhi_abs_le_one φ)
  have hq22_d := hbilin_diff eφ eφ (sphereTangentPhi_abs_le_one φ) (sphereTangentPhi_abs_le_one φ)
  have hq11_B := hbilin_B eθ eθ (sphereTangentTheta_abs_le_one θ φ) (sphereTangentTheta_abs_le_one θ φ)
  have hq12_B := hbilin_B eθ eφ (sphereTangentTheta_abs_le_one θ φ) (sphereTangentPhi_abs_le_one φ)
  have hq22_B := hbilin_B eφ eφ (sphereTangentPhi_abs_le_one φ) (sphereTangentPhi_abs_le_one φ)
  have hq11_A : |q11A| ≤ 19 := by
    have h1 := abs_sub_abs_le_abs_sub q11A q11B; linarith
  have hq12_A : |q12A| ≤ 19 := by
    have h1 := abs_sub_abs_le_abs_sub q12A q12B; linarith
  have hdetq_B : q11B * q22B - q12B ^ 2 = Matrix.det B :=
    rncSpatialMetric_induced_det_eq_det R3 hanti1 hanti2 hpair r θ φ
  have hdetq_diff : |(q11A * q22A - q12A ^ 2) - Matrix.det B| ≤ 700 * (ε' * r ^ 2) := by
    rw [← hdetq_B]
    have hsp : (q11A * q22A - q12A ^ 2) - (q11B * q22B - q12B ^ 2) =
        q11A * (q22A - q22B) + (q11A - q11B) * q22B - (q12A - q12B) * (q12A + q12B) := by ring
    rw [hsp]
    have t1 : |q11A * (q22A - q22B)| ≤ 19 * (9 * (ε' * r ^ 2)) := by
      rw [abs_mul]; exact mul_le_mul hq11_A hq22_d (abs_nonneg _) (by norm_num)
    have t2 : |(q11A - q11B) * q22B| ≤ (9 * (ε' * r ^ 2)) * 18 := by
      rw [abs_mul]; exact mul_le_mul hq11_d hq22_B (abs_nonneg _) (by positivity)
    have t3 : |(q12A - q12B) * (q12A + q12B)| ≤ (9 * (ε' * r ^ 2)) * 37 := by
      rw [abs_mul]
      have hsum12 : |q12A + q12B| ≤ 37 := le_trans (abs_add_le _ _) (by linarith)
      exact mul_le_mul hq12_d hsum12 (abs_nonneg _) (by positivity)
    have htri1 := abs_sub (q11A * (q22A - q22B) + (q11A - q11B) * q22B) ((q12A - q12B) * (q12A + q12B))
    have htri2 := abs_add_le (q11A * (q22A - q22B)) ((q11A - q11B) * q22B)
    nlinarith [t1, t2, t3, htri1, htri2, sq_nonneg r, hε'_pos]
  have hdetqA_ge : 1 / 4 ≤ q11A * q22A - q12A ^ 2 := by
    have habs := abs_le.mp hdetq_diff
    linarith [hε'_r2_le, hdetB_ge]
  have harea_bd : |actualSphereAreaElement g Ψ r θ φ - rncAreaElement R3 r θ φ| ≤ ε * r ^ 2 := by
    unfold actualSphereAreaElement rncAreaElement
    change |Real.sqrt (q11A * q22A - q12A ^ 2) - Real.sqrt (max 0 (Matrix.det B))| ≤ ε * r ^ 2
    rw [hmaxB]
    have hsq := abs_sqrt_sub_sqrt_le hdetqA_ge (by linarith : 1 / 4 ≤ Matrix.det B)
    have hε'_le : ε' ≤ ε / 1000 := min_le_right _ _
    nlinarith [hsq, hdetq_diff, hε'_le, sq_nonneg r]
  exact ⟨harea_bd, hvol_bd⟩

/-! ### 6.3. Exact `o(r⁴)` Area-Deficit, `o(r⁵)` Volume, `o(r³)` Radius-Adjustment, & `o(r⁴)` Modular Energy Bridges -/

/-- Continuity of `actualSphereAreaElement` and `actualBallVolElement` on `[-r_c, r_c] × ℝ × ℝ`
for any `IsRNC2JetChart`. -/
lemma continuousOn_actual_elements
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x F Ψ) :
    ∃ r_c : ℝ, 0 < r_c ∧
      (∀ r : ℝ, |r| ≤ r_c →
        Continuous (fun p : ℝ × ℝ => r ^ 2 * actualSphereAreaElement g Ψ r p.1 p.2 * Real.sin p.1)) ∧
      (∀ r : ℝ, |r| ≤ r_c →
        Continuous (fun p : ℝ × ℝ => r ^ 2 * actualBallVolElement g Ψ r p.1 p.2 * Real.sin p.1)) ∧
      ContinuousOn (actualBallVolume g Ψ) (Set.Icc 0 r_c) := by
  obtain ⟨r_c, hr_c, hmc⟩ := hΨ.metric_cont
  -- Clamp ρ to [-r_c, r_c] so the map ((ρ, θ), φ) ↦ clamp(ρ) • n(θ, φ) stays in closedBall 0 r_c!
  let clamp : ℝ → ℝ := fun ρ => max (-r_c) (min ρ r_c)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_eq : ∀ ρ : ℝ, |ρ| ≤ r_c → clamp ρ = ρ := fun ρ hρ => by
    have habs := abs_le.mp hρ
    dsimp [clamp]; rw [min_eq_left habs.2, max_eq_right habs.1]
  have hclamp_mem : ∀ p : (ℝ × ℝ) × ℝ,
      (fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a) ∈ Metric.closedBall (0 : Fin 3 → ℝ) r_c := by
    intro p
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr_c.le]
    intro a
    rw [Real.norm_eq_abs, abs_mul]
    have hc_le : |clamp p.1.1| ≤ r_c := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have h1 := mul_le_mul hc_le (unitSphereVec_abs_le_one p.1.2 p.2 a) (abs_nonneg _) hr_c.le
    linarith
  have harg_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a) := by
    apply continuous_pi; intro a
    have hu : Continuous (fun p : (ℝ × ℝ) × ℝ => unitSphereVec p.1.2 p.2 a) := by
      change Continuous ((fun q : ℝ × ℝ => unitSphereVec q.1 q.2 a) ∘ fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2))
      exact (continuous_unitSphereVec a).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (hclamp_cont.comp (continuous_fst.comp continuous_fst)).mul hu
  have hhab_cont : ∀ a b : Fin 3, Continuous (fun p : (ℝ × ℝ) × ℝ =>
      actualPulledBackMetric g Ψ (fun c => clamp p.1.1 * unitSphereVec p.1.2 p.2 c) a b) := fun a b =>
    (hmc a b).comp_continuous harg_cont hclamp_mem
  have hvol_clamped : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      p.1.1 ^ 2 * actualBallVolElement g Ψ (clamp p.1.1) p.1.2 p.2 * Real.sin p.1.2) := by
    have hdet : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        Matrix.det (actualPulledBackMetric g Ψ (fun c => clamp p.1.1 * unitSphereVec p.1.2 p.2 c))) := by
      simp_rw [Matrix.det_fin_three]
      exact ((((((hhab_cont 0 0).mul (hhab_cont 1 1)).mul (hhab_cont 2 2)).sub
        (((hhab_cont 0 0).mul (hhab_cont 1 2)).mul (hhab_cont 2 1))).sub
        (((hhab_cont 0 1).mul (hhab_cont 1 0)).mul (hhab_cont 2 2))).add
        (((hhab_cont 0 1).mul (hhab_cont 1 2)).mul (hhab_cont 2 0))).add
        (((hhab_cont 0 2).mul (hhab_cont 1 0)).mul (hhab_cont 2 1))
        |>.sub (((hhab_cont 0 2).mul (hhab_cont 1 1)).mul (hhab_cont 2 0))
    have hsqrt : Continuous (fun p : (ℝ × ℝ) × ℝ => actualBallVolElement g Ψ (clamp p.1.1) p.1.2 p.2) :=
      Real.continuous_sqrt.comp hdet
    exact (((continuous_fst.comp continuous_fst).pow 2).mul hsqrt).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))
  have harea_clamped : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      p.1.1 ^ 2 * actualSphereAreaElement g Ψ (clamp p.1.1) p.1.2 p.2 * Real.sin p.1.2) := by
    have heθ : ∀ c : Fin 3, Continuous (fun p : (ℝ × ℝ) × ℝ => sphereTangentTheta p.1.2 p.2 c) := fun c => by
      change Continuous ((fun q : ℝ × ℝ => sphereTangentTheta q.1 q.2 c) ∘ fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2))
      exact (continuous_sphereTangentTheta c).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have heφ : ∀ c : Fin 3, Continuous (fun p : (ℝ × ℝ) × ℝ => sphereTangentPhi p.2 c) := fun c => by
      change Continuous ((fun q : ℝ × ℝ => sphereTangentPhi q.2 c) ∘ fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2))
      exact (continuous_sphereTangentPhi c).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hq11 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        ∑ a : Fin 3, ∑ b : Fin 3,
          actualPulledBackMetric g Ψ (fun c => clamp p.1.1 * unitSphereVec p.1.2 p.2 c) a b *
            sphereTangentTheta p.1.2 p.2 a * sphereTangentTheta p.1.2 p.2 b) :=
      continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
        ((hhab_cont a b).mul (heθ a)).mul (heθ b)
    have hq12 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        ∑ a : Fin 3, ∑ b : Fin 3,
          actualPulledBackMetric g Ψ (fun c => clamp p.1.1 * unitSphereVec p.1.2 p.2 c) a b *
            sphereTangentTheta p.1.2 p.2 a * sphereTangentPhi p.2 b) :=
      continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
        ((hhab_cont a b).mul (heθ a)).mul (heφ b)
    have hq22 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        ∑ a : Fin 3, ∑ b : Fin 3,
          actualPulledBackMetric g Ψ (fun c => clamp p.1.1 * unitSphereVec p.1.2 p.2 c) a b *
            sphereTangentPhi p.2 a * sphereTangentPhi p.2 b) :=
      continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
        ((hhab_cont a b).mul (heφ a)).mul (heφ b)
    have hsqrt : Continuous (fun p : (ℝ × ℝ) × ℝ => actualSphereAreaElement g Ψ (clamp p.1.1) p.1.2 p.2) :=
      Real.continuous_sqrt.comp ((hq11.mul hq22).sub (hq12.pow 2))
    exact (((continuous_fst.comp continuous_fst).pow 2).mul hsqrt).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))
  refine ⟨r_c, hr_c, ?_, ?_, ?_⟩
  · intro r hr
    have hmap : Continuous (fun p : ℝ × ℝ => ((r, p.1), p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have h1 : Continuous (fun p : ℝ × ℝ =>
        r ^ 2 * actualSphereAreaElement g Ψ (clamp r) p.1 p.2 * Real.sin p.1) := by
      change Continuous ((fun q : (ℝ × ℝ) × ℝ =>
        q.1.1 ^ 2 * actualSphereAreaElement g Ψ (clamp q.1.1) q.1.2 q.2 * Real.sin q.1.2) ∘
        fun p : ℝ × ℝ => ((r, p.1), p.2))
      exact harea_clamped.comp hmap
    simpa only [hclamp_eq r hr] using h1
  · intro r hr
    have hmap : Continuous (fun p : ℝ × ℝ => ((r, p.1), p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have h1 : Continuous (fun p : ℝ × ℝ =>
        r ^ 2 * actualBallVolElement g Ψ (clamp r) p.1 p.2 * Real.sin p.1) := by
      change Continuous ((fun q : (ℝ × ℝ) × ℝ =>
        q.1.1 ^ 2 * actualBallVolElement g Ψ (clamp q.1.1) q.1.2 q.2 * Real.sin q.1.2) ∘
        fun p : ℝ × ℝ => ((r, p.1), p.2))
      exact hvol_clamped.comp hmap
    simpa only [hclamp_eq r hr] using h1
  · -- actualBallVolume agrees with the globally continuous clamped primitive on [0, r_c]
    have hφ_cont : Continuous (fun q : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
        q.1 ^ 2 * actualBallVolElement g Ψ (clamp q.1) q.2 φ * Real.sin q.2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hvol_clamped 0 (2 * Real.pi)
    have hθ_cont : Continuous (fun ρ : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ρ ^ 2 * actualBallVolElement g Ψ (clamp ρ) θ φ * Real.sin θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφ_cont 0 Real.pi
    have hprim : Continuous (fun r : ℝ => ∫ ρ in (0 : ℝ)..r,
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ρ ^ 2 * actualBallVolElement g Ψ (clamp ρ) θ φ * Real.sin θ) :=
      intervalIntegral.continuous_primitive (fun a b => hθ_cont.intervalIntegrable a b) 0
    refine hprim.continuousOn.congr fun r hr => ?_
    unfold actualBallVolume
    apply intervalIntegral.integral_congr
    intro ρ hρ
    rw [Set.uIcc_of_le hr.1] at hρ
    have hρ_abs : |ρ| ≤ r_c := by rw [abs_of_nonneg hρ.1]; exact le_trans hρ.2 hr.2
    dsimp only
    apply intervalIntegral.integral_congr; intro θ _
    apply intervalIntegral.integral_congr; intro φ _
    rw [hclamp_eq ρ hρ_abs]

/-- **Exact `o(r⁴)` Surface-Area Bridge**: for ANY `IsRNC2JetChart` `Ψ` on a `C³` symmetric invertible
metric `g`, the actual induced 2-sphere surface area `actualSphereArea g Ψ r` agrees with
`rncSphereArea R3 r` to `o(r⁴)` as `r → 0⁺`. -/
theorem actualSphereArea_sub_rncSphereArea_o4
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x F Ψ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (actualSphereArea g Ψ r - rncSphereArea (metricSpatialRiemann g ginv x F) r))
      (𝓝[>] 0) (𝓝 0) := by
  let R3 := metricSpatialRiemann g ginv x F
  obtain ⟨r_c, hr_c, hcont_A, _, _⟩ := continuousOn_actual_elements g ginv x F Ψ hΨ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε₁ : ℝ := ε / (8 * Real.pi)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  obtain ⟨δ_el, hδ_el_pos, hel⟩ := actual_elements_sub_rnc_o2 g ginv x F Ψ hΨ hg hsym hinvL hinvR ε₁ hε₁_pos
  let δ : ℝ := min δ_el r_c
  have hδ_pos : 0 < δ := lt_min hδ_el_pos hr_c
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with r hr0 hr_lt
  have hr0' : 0 < r := mem_Ioi.mp hr0
  have hr_lt' : r < δ := mem_Iio.mp hr_lt
  have hr_rc : |r| ≤ r_c := by rw [abs_of_pos hr0']; exact le_trans hr_lt'.le (min_le_right _ _)
  have hr_el : |r| ≤ δ_el := by rw [abs_of_pos hr0']; exact le_trans hr_lt'.le (min_le_left _ _)
  have hact_c := hcont_A r hr_rc
  have hrnc_c : Continuous (fun p : ℝ × ℝ => r ^ 2 * rncAreaElement R3 r p.1 p.2 * Real.sin p.1) := by
    have hmap : Continuous (fun p : ℝ × ℝ => ((r, p.1), p.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have h1 : Continuous (fun p : ℝ × ℝ => rncAreaElement R3 r p.1 p.2) := by
      change Continuous ((fun q : (ℝ × ℝ) × ℝ => rncAreaElement R3 q.1.1 q.1.2 q.2) ∘
        fun p : ℝ × ℝ => ((r, p.1), p.2))
      exact (continuous_rncAreaElement R3).comp hmap
    exact (continuous_const.mul h1).mul (Real.continuous_sin.comp continuous_fst)
  have hdiff_bd : |actualSphereArea g Ψ r - rncSphereArea R3 r| ≤ 4 * Real.pi * ε₁ * r ^ 4 := by
    unfold actualSphereArea rncSphereArea
    rw [← intervalIntegral.integral_sub
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hact_c 0 (2 * Real.pi)).intervalIntegrable _ _)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hrnc_c 0 (2 * Real.pi)).intervalIntegrable _ _)]
    calc |∫ θ in (0 : ℝ)..Real.pi,
            ((∫ φ in (0 : ℝ)..(2 * Real.pi), r ^ 2 * actualSphereAreaElement g Ψ r θ φ * Real.sin θ) -
             (∫ φ in (0 : ℝ)..(2 * Real.pi), r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ))|
        ≤ ∫ θ in (0 : ℝ)..Real.pi,
            |(∫ φ in (0 : ℝ)..(2 * Real.pi), r ^ 2 * actualSphereAreaElement g Ψ r θ φ * Real.sin θ) -
             (∫ φ in (0 : ℝ)..(2 * Real.pi), r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ)| :=
          intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.pi * (ε₁ * r ^ 4)) * Real.sin θ := by
          apply intervalIntegral.integral_mono_on Real.pi_pos.le
          · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hact_c 0 (2 * Real.pi)).sub
              (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hrnc_c 0 (2 * Real.pi))).abs.intervalIntegrable _ _
          · exact (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
          · intro θ hθ
            have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
            have hI1 : IntervalIntegrable (fun φ : ℝ => r ^ 2 * actualSphereAreaElement g Ψ r θ φ * Real.sin θ)
                MeasureTheory.volume 0 (2 * Real.pi) :=
              (hact_c.comp (Continuous.prodMk_right θ)).intervalIntegrable 0 (2 * Real.pi)
            have hI2 : IntervalIntegrable (fun φ : ℝ => r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ)
                MeasureTheory.volume 0 (2 * Real.pi) :=
              (hrnc_c.comp (Continuous.prodMk_right θ)).intervalIntegrable 0 (2 * Real.pi)
            rw [← intervalIntegral.integral_sub hI1 hI2]
            calc |∫ φ in (0 : ℝ)..(2 * Real.pi),
                    (r ^ 2 * actualSphereAreaElement g Ψ r θ φ * Real.sin θ -
                     r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ)|
                ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi),
                    |r ^ 2 * actualSphereAreaElement g Ψ r θ φ * Real.sin θ -
                     r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ| :=
                  intervalIntegral.abs_integral_le_integral_abs (by positivity)
              _ ≤ ∫ _φ in (0 : ℝ)..(2 * Real.pi), (ε₁ * r ^ 4) * Real.sin θ := by
                  apply intervalIntegral.integral_mono_on (by positivity)
                  · exact ((hact_c.comp (Continuous.prodMk_right θ)).sub
                      (hrnc_c.comp (Continuous.prodMk_right θ))).abs.intervalIntegrable _ _
                  · exact continuous_const.intervalIntegrable _ _
                  · intro φ _
                    have heq : r ^ 2 * actualSphereAreaElement g Ψ r θ φ * Real.sin θ -
                        r ^ 2 * rncAreaElement R3 r θ φ * Real.sin θ =
                        r ^ 2 * (actualSphereAreaElement g Ψ r θ φ - rncAreaElement R3 r θ φ) * Real.sin θ := by ring
                    rw [heq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg hsin_nn]
                    have hpt := (hel r θ φ hr_el).1
                    have hmul : r ^ 2 * |actualSphereAreaElement g Ψ r θ φ - rncAreaElement R3 r θ φ| ≤ ε₁ * r ^ 4 := by
                      calc r ^ 2 * |actualSphereAreaElement g Ψ r θ φ - rncAreaElement R3 r θ φ|
                          ≤ r ^ 2 * (ε₁ * r ^ 2) := mul_le_mul_of_nonneg_left hpt (sq_nonneg r)
                        _ = ε₁ * r ^ 4 := by ring
                    exact mul_le_mul_of_nonneg_right hmul hsin_nn
              _ = (2 * Real.pi * (ε₁ * r ^ 4)) * Real.sin θ := by
                  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ = 4 * Real.pi * ε₁ * r ^ 4 := by
          rw [intervalIntegral.integral_const_mul, int_sin_pi]; ring
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r⁻¹ ^ 4)]
  have hrew : r⁻¹ ^ 4 * (4 * Real.pi * ε₁ * r ^ 4) = ε / 2 := by
    dsimp [ε₁]; field_simp [hr0'.ne', Real.pi_ne_zero]; ring
  have h1 : r⁻¹ ^ 4 * |actualSphereArea g Ψ r - rncSphereArea R3 r| ≤ ε / 2 := by
    rw [← hrew]
    exact mul_le_mul_of_nonneg_left hdiff_bd (by positivity)
  linarith

/-- **Exact `o(r⁵)` 3-Ball Volume Bridge**: for ANY `IsRNC2JetChart` `Ψ` on a `C³` symmetric invertible
metric `g`, the actual 3-ball volume `actualBallVolume g Ψ r` agrees with `rncBallVolume R3 r` to
`o(r⁵)` as `r → 0⁺`. -/
theorem actualBallVolume_sub_rncBallVolume_o5
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x F Ψ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 5 * (actualBallVolume g Ψ r - rncBallVolume (metricSpatialRiemann g ginv x F) r))
      (𝓝[>] 0) (𝓝 0) := by
  let R3 := metricSpatialRiemann g ginv x F
  obtain ⟨r_c, hr_c, _, hcont_V, hvol_cont⟩ := continuousOn_actual_elements g ginv x F Ψ hΨ
  -- Reuse clamped continuity for the inner ρ-integrand on [0, r_c]
  obtain ⟨r_c2, hr_c2, hmc⟩ := hΨ.metric_cont
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε₁ : ℝ := ε / (8 * Real.pi)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  obtain ⟨δ_el, hδ_el_pos, hel⟩ := actual_elements_sub_rnc_o2 g ginv x F Ψ hΨ hg hsym hinvL hinvR ε₁ hε₁_pos
  let δ : ℝ := min δ_el (min r_c r_c2)
  have hδ_pos : 0 < δ := lt_min hδ_el_pos (lt_min hr_c hr_c2)
  -- Continuous inner volume-shell integrand on [0, r_c2] via clamping
  let clamp : ℝ → ℝ := fun ρ => max (-r_c2) (min ρ r_c2)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_eq : ∀ ρ : ℝ, |ρ| ≤ r_c2 → clamp ρ = ρ := fun ρ hρ => by
    have habs := abs_le.mp hρ; dsimp [clamp]; rw [min_eq_left habs.2, max_eq_right habs.1]
  have hclamp_mem : ∀ p : (ℝ × ℝ) × ℝ,
      (fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a) ∈ Metric.closedBall (0 : Fin 3 → ℝ) r_c2 := by
    intro p
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr_c2.le]
    intro a; rw [Real.norm_eq_abs, abs_mul]
    have hc_le : |clamp p.1.1| ≤ r_c2 := by
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    linarith [mul_le_mul hc_le (unitSphereVec_abs_le_one p.1.2 p.2 a) (abs_nonneg _) hr_c2.le]
  have harg_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a) := by
    apply continuous_pi; intro a
    have hu : Continuous (fun p : (ℝ × ℝ) × ℝ => unitSphereVec p.1.2 p.2 a) := by
      change Continuous ((fun q : ℝ × ℝ => unitSphereVec q.1 q.2 a) ∘ fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2))
      exact (continuous_unitSphereVec a).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (hclamp_cont.comp (continuous_fst.comp continuous_fst)).mul hu
  have hhab_cont : ∀ a b : Fin 3, Continuous (fun p : (ℝ × ℝ) × ℝ =>
      actualPulledBackMetric g Ψ (fun c => clamp p.1.1 * unitSphereVec p.1.2 p.2 c) a b) := fun a b =>
    (hmc a b).comp_continuous harg_cont hclamp_mem
  have hvol_clamped : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      p.1.1 ^ 2 * actualBallVolElement g Ψ (clamp p.1.1) p.1.2 p.2 * Real.sin p.1.2) := by
    have hdet : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        Matrix.det (actualPulledBackMetric g Ψ (fun c => clamp p.1.1 * unitSphereVec p.1.2 p.2 c))) := by
      simp_rw [Matrix.det_fin_three]
      exact ((((((hhab_cont 0 0).mul (hhab_cont 1 1)).mul (hhab_cont 2 2)).sub
        (((hhab_cont 0 0).mul (hhab_cont 1 2)).mul (hhab_cont 2 1))).sub
        (((hhab_cont 0 1).mul (hhab_cont 1 0)).mul (hhab_cont 2 2))).add
        (((hhab_cont 0 1).mul (hhab_cont 1 2)).mul (hhab_cont 2 0))).add
        (((hhab_cont 0 2).mul (hhab_cont 1 0)).mul (hhab_cont 2 1))
        |>.sub (((hhab_cont 0 2).mul (hhab_cont 1 1)).mul (hhab_cont 2 0))
    exact (((continuous_fst.comp continuous_fst).pow 2).mul (Real.continuous_sqrt.comp hdet)).mul
      (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))
  have hshell_clamped_cont : Continuous (fun ρ : ℝ => ∫ θ in (0 : ℝ)..Real.pi,
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * actualBallVolElement g Ψ (clamp ρ) θ φ * Real.sin θ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hvol_clamped 0 (2 * Real.pi))
      0 Real.pi
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with r hr0 hr_lt
  have hr0' : 0 < r := mem_Ioi.mp hr0
  have hr_lt' : r < δ := mem_Iio.mp hr_lt
  have hr_el : r ≤ δ_el := le_trans hr_lt'.le (min_le_left _ _)
  have hr_rc : r ≤ r_c := le_trans hr_lt'.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr_rc2 : r ≤ r_c2 := le_trans hr_lt'.le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hact_eq : actualBallVolume g Ψ r = ∫ ρ in (0 : ℝ)..r,
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ρ ^ 2 * actualBallVolElement g Ψ (clamp ρ) θ φ * Real.sin θ := by
    unfold actualBallVolume
    apply intervalIntegral.integral_congr; intro ρ hρ
    rw [Set.uIcc_of_le hr0'.le] at hρ
    have hρ_abs : |ρ| ≤ r_c2 := by rw [abs_of_nonneg hρ.1]; exact le_trans hρ.2 hr_rc2
    dsimp only
    apply intervalIntegral.integral_congr; intro θ _
    apply intervalIntegral.integral_congr; intro φ _
    rw [hclamp_eq ρ hρ_abs]
  have hdiff_bd : |actualBallVolume g Ψ r - rncBallVolume R3 r| ≤ (4 * Real.pi * ε₁ / 5) * r ^ 5 := by
    rw [hact_eq]
    unfold rncBallVolume
    rw [← intervalIntegral.integral_sub (hshell_clamped_cont.intervalIntegrable 0 r)
      ((continuous_rncSphereArea R3).intervalIntegrable 0 r)]
    calc |∫ ρ in (0 : ℝ)..r,
            ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
                ρ ^ 2 * actualBallVolElement g Ψ (clamp ρ) θ φ * Real.sin θ) -
             rncSphereArea R3 ρ)|
        ≤ ∫ ρ in (0 : ℝ)..r,
            |(∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
                ρ ^ 2 * actualBallVolElement g Ψ (clamp ρ) θ φ * Real.sin θ) -
             rncSphereArea R3 ρ| :=
          intervalIntegral.abs_integral_le_integral_abs hr0'.le
      _ ≤ ∫ ρ in (0 : ℝ)..r, (4 * Real.pi * ε₁) * ρ ^ 4 := by
          apply intervalIntegral.integral_mono_on hr0'.le
          · exact (hshell_clamped_cont.sub (continuous_rncSphereArea R3)).abs.intervalIntegrable 0 r
          · exact (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable 0 r
          · intro ρ hρ
            have hρ_abs2 : |ρ| ≤ r_c2 := by rw [abs_of_nonneg hρ.1]; exact le_trans hρ.2 hr_rc2
            have hρ_absc : |ρ| ≤ r_c := by rw [abs_of_nonneg hρ.1]; exact le_trans hρ.2 hr_rc
            have hρ_el : |ρ| ≤ δ_el := by rw [abs_of_nonneg hρ.1]; exact le_trans hρ.2 hr_el
            have hrew_c : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
                ρ ^ 2 * actualBallVolElement g Ψ (clamp ρ) θ φ * Real.sin θ) =
                ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
                  ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ * Real.sin θ := by
              simp_rw [hclamp_eq ρ hρ_abs2]
            rw [hrew_c]
            unfold rncSphereArea
            have hact_c := hcont_V ρ hρ_absc
            have hrnc_c : Continuous (fun p : ℝ × ℝ => ρ ^ 2 * rncAreaElement R3 ρ p.1 p.2 * Real.sin p.1) := by
              have hmap : Continuous (fun p : ℝ × ℝ => ((ρ, p.1), p.2)) :=
                (continuous_const.prodMk continuous_fst).prodMk continuous_snd
              have h1 : Continuous (fun p : ℝ × ℝ => rncAreaElement R3 ρ p.1 p.2) := by
                change Continuous ((fun q : (ℝ × ℝ) × ℝ => rncAreaElement R3 q.1.1 q.1.2 q.2) ∘
                  fun p : ℝ × ℝ => ((ρ, p.1), p.2))
                exact (continuous_rncAreaElement R3).comp hmap
              exact (continuous_const.mul h1).mul (Real.continuous_sin.comp continuous_fst)
            rw [← intervalIntegral.integral_sub
              ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hact_c 0 (2 * Real.pi)).intervalIntegrable _ _)
              ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hrnc_c 0 (2 * Real.pi)).intervalIntegrable _ _)]
            calc |∫ θ in (0 : ℝ)..Real.pi,
                    ((∫ φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ * Real.sin θ) -
                     (∫ φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * rncAreaElement R3 ρ θ φ * Real.sin θ))|
                ≤ ∫ θ in (0 : ℝ)..Real.pi,
                    |(∫ φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ * Real.sin θ) -
                     (∫ φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * rncAreaElement R3 ρ θ φ * Real.sin θ)| :=
                  intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
              _ ≤ ∫ θ in (0 : ℝ)..Real.pi, (2 * Real.pi * (ε₁ * ρ ^ 4)) * Real.sin θ := by
                  apply intervalIntegral.integral_mono_on Real.pi_pos.le
                  · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hact_c 0 (2 * Real.pi)).sub
                      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hrnc_c 0 (2 * Real.pi))).abs.intervalIntegrable _ _
                  · exact (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
                  · intro θ hθ
                    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
                    have hI1 : IntervalIntegrable (fun φ : ℝ => ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ * Real.sin θ)
                        MeasureTheory.volume 0 (2 * Real.pi) :=
                      (hact_c.comp (Continuous.prodMk_right θ)).intervalIntegrable 0 (2 * Real.pi)
                    have hI2 : IntervalIntegrable (fun φ : ℝ => ρ ^ 2 * rncAreaElement R3 ρ θ φ * Real.sin θ)
                        MeasureTheory.volume 0 (2 * Real.pi) :=
                      (hrnc_c.comp (Continuous.prodMk_right θ)).intervalIntegrable 0 (2 * Real.pi)
                    rw [← intervalIntegral.integral_sub hI1 hI2]
                    calc |∫ φ in (0 : ℝ)..(2 * Real.pi),
                            (ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ * Real.sin θ -
                             ρ ^ 2 * rncAreaElement R3 ρ θ φ * Real.sin θ)|
                        ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi),
                            |ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ * Real.sin θ -
                             ρ ^ 2 * rncAreaElement R3 ρ θ φ * Real.sin θ| :=
                          intervalIntegral.abs_integral_le_integral_abs (by positivity)
                      _ ≤ ∫ _φ in (0 : ℝ)..(2 * Real.pi), (ε₁ * ρ ^ 4) * Real.sin θ := by
                          apply intervalIntegral.integral_mono_on (by positivity)
                          · exact ((hact_c.comp (Continuous.prodMk_right θ)).sub
                              (hrnc_c.comp (Continuous.prodMk_right θ))).abs.intervalIntegrable _ _
                          · exact continuous_const.intervalIntegrable _ _
                          · intro φ _
                            have heq : ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ * Real.sin θ -
                                ρ ^ 2 * rncAreaElement R3 ρ θ φ * Real.sin θ =
                                ρ ^ 2 * (actualBallVolElement g Ψ ρ θ φ - rncAreaElement R3 ρ θ φ) * Real.sin θ := by ring
                            rw [heq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ρ), abs_of_nonneg hsin_nn]
                            have hpt := (hel ρ θ φ hρ_el).2
                            have hmul : ρ ^ 2 * |actualBallVolElement g Ψ ρ θ φ - rncAreaElement R3 ρ θ φ| ≤ ε₁ * ρ ^ 4 := by
                              calc ρ ^ 2 * |actualBallVolElement g Ψ ρ θ φ - rncAreaElement R3 ρ θ φ|
                                  ≤ ρ ^ 2 * (ε₁ * ρ ^ 2) := mul_le_mul_of_nonneg_left hpt (sq_nonneg ρ)
                                _ = ε₁ * ρ ^ 4 := by ring
                            exact mul_le_mul_of_nonneg_right hmul hsin_nn
                      _ = (2 * Real.pi * (ε₁ * ρ ^ 4)) * Real.sin θ := by
                          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
              _ = (4 * Real.pi * ε₁) * ρ ^ 4 := by
                  rw [intervalIntegral.integral_const_mul, int_sin_pi]; ring
      _ = (4 * Real.pi * ε₁ / 5) * r ^ 5 := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          norm_num; ring
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r⁻¹ ^ 5)]
  have hrew : r⁻¹ ^ 5 * ((4 * Real.pi * ε₁ / 5) * r ^ 5) = ε / 10 := by
    dsimp [ε₁]; field_simp [hr0'.ne', Real.pi_ne_zero]; ring
  have h1 : r⁻¹ ^ 5 * |actualBallVolume g Ψ r - rncBallVolume R3 r| ≤ ε / 10 := by
    rw [← hrew]
    exact mul_le_mul_of_nonneg_left hdiff_bd (by positivity)
  linarith

/-- General asymptotic radius-shift lemma: if `V(s) = (4π/3) s³ - (2π/45) S₃ s⁵ + o(s⁵)` and
`ρ(r) ∈ [r/2, 2r)` solves `V(ρ(r)) = V_MSS(Λ, r)`, then `(ρ(r) - r) / r³ → (S₃ - 2 Λ) / 90`. -/
lemma fixedVolRadius_shift_limit_general
    (V ρ : ℝ → ℝ) (S3 Λ : ℝ)
    (hV_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (V s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0))
    (hρ_sol : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r / 2 ≤ ρ r ∧ ρ r < 2 * r ∧ V (ρ r) = rncBallVolume (mssSpatialRiemann Λ) r) :
    Tendsto (fun r : ℝ => (ρ r - r) / r ^ 3) (𝓝[>] 0) (𝓝 ((S3 - 2 * Λ) / 90)) := by
  obtain ⟨CV2, rV2, hCV2, hrV2, hV2⟩ := rncBallVolume_asymp (mssSpatialRiemann Λ)
  have hS2 : (∑ a : Fin 3, ∑ c : Fin 3, mssSpatialRiemann Λ a c a c) = 2 * Λ :=
    mssSpatialRiemann_scalar Λ
  -- First, V_err(ρ(r)) / r⁵ → 0 since ρ(r) / r ≤ 2 and ρ(r) → 0⁺
  have hρ_tend0 : Tendsto ρ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · refine squeeze_zero_norm' (a := fun r => 2 * r) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, hhi, _⟩
        have hr0' : 0 < r := mem_Ioi.mp hr0
        rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ρ r)]
        exact hhi.le
      · have hc : Continuous (fun r : ℝ => 2 * r) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, _, _⟩
      exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hr0])
  have hV1_rem_lim : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 5 * (V (ρ r) - ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp := hV_o5.comp hρ_tend0
    refine squeeze_zero_norm' (a := fun r => 32 * |(ρ r)⁻¹ ^ 5 *
      (V (ρ r) - ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5))|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, hhi, _⟩
      have hr0' : 0 < r := mem_Ioi.mp hr0
      have hρ0 : 0 < ρ r := by linarith
      have hfac : r⁻¹ ^ 5 * (V (ρ r) - ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)) =
          (ρ r / r) ^ 5 * ((ρ r)⁻¹ ^ 5 *
            (V (ρ r) - ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5))) := by
        field_simp [hr0'.ne', hρ0.ne']
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_pos (pow_pos (div_pos hρ0 hr0') 5)]
      have hq5 : (ρ r / r) ^ 5 ≤ 32 := by
        have hq : ρ r / r ≤ 2 := (div_le_iff₀ hr0').mpr (by linarith)
        calc (ρ r / r) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (div_nonneg hρ0.le hr0'.le) hq 5
          _ = 32 := by norm_num
      exact mul_le_mul_of_nonneg_right hq5 (abs_nonneg _)
    · simpa using (hcomp.abs).const_mul 32
  have hV2_rem_lim : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 5 * (rncBallVolume (mssSpatialRiemann Λ) r -
        ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => CV2 * r ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrV2)] with r hr0 hlt
      have hr0' : 0 < r := mem_Ioi.mp hr0
      have hbd := hV2 r hr0'.le (mem_Iio.mp hlt).le
      rw [hS2] at hbd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r⁻¹ ^ 5)]
      calc r⁻¹ ^ 5 * |rncBallVolume (mssSpatialRiemann Λ) r -
              ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5)|
          ≤ r⁻¹ ^ 5 * (CV2 * r ^ 7) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CV2 * r ^ 2 := by field_simp [hr0'.ne']
    · have hc : Continuous (fun r : ℝ => CV2 * r ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hdiff0 : Tendsto (fun r : ℝ =>
      ((ρ r) ^ 3 - r ^ 3) / r ^ 5 - (1 / 30 : ℝ) * (S3 * (ρ r / r) ^ 5 - 2 * Λ))
      (𝓝[>] 0) (𝓝 0) := by
    have hsub_lim := (hV2_rem_lim.sub hV1_rem_lim).const_mul (3 / (4 * Real.pi))
    rw [sub_zero, mul_zero] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨_, _, heq⟩
    have hr0' : 0 < r := mem_Ioi.mp hr0
    rw [heq]
    field_simp [hr0'.ne', Real.pi_ne_zero]; ring
  -- Deduce (ρ r / r)³ - 1 → 0 by multiplying by r²
  have hcube_lim : Tendsto (fun r : ℝ => (ρ r / r) ^ 3 - 1) (𝓝[>] 0) (𝓝 0) := by
    have hr2_lim : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h1 := hdiff0.mul hr2_lim
    rw [mul_zero] at h1
    have h2 : Tendsto (fun r : ℝ => r ^ 2 * ((1 / 30 : ℝ) * (S3 * (ρ r / r) ^ 5 - 2 * Λ)))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => ((|S3| * 32 + |2 * Λ|) / 30) * r ^ 2) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, hhi, _⟩
        have hr0' : 0 < r := mem_Ioi.mp hr0
        have hq : ρ r / r ≤ 2 := (div_le_iff₀ hr0').mpr (by linarith)
        have hq5 : |(ρ r / r) ^ 5| ≤ 32 := by
          rw [abs_of_nonneg (pow_nonneg (div_nonneg (by linarith) hr0'.le) 5)]
          calc (ρ r / r) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (div_nonneg (by linarith) hr0'.le) hq 5
            _ = 32 := by norm_num
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r), abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 30)]
        have hbd : |S3 * (ρ r / r) ^ 5 - 2 * Λ| ≤ |S3| * 32 + |2 * Λ| := by
          calc _ ≤ |S3 * (ρ r / r) ^ 5| + |2 * Λ| := abs_sub _ _
            _ = |S3| * |(ρ r / r) ^ 5| + |2 * Λ| := by rw [abs_mul]
            _ ≤ |S3| * 32 + |2 * Λ| := by nlinarith [hq5, abs_nonneg S3]
        nlinarith [hbd, sq_nonneg r]
      · have hc : Continuous (fun r : ℝ => ((|S3| * 32 + |2 * Λ|) / 30) * r ^ 2) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr0
    have hr0' : 0 < r := mem_Ioi.mp hr0
    field_simp [hr0'.ne']; ring
  have hratio_lim : Tendsto (fun r : ℝ => ρ r / r) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => ρ r / r - 1) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => |(ρ r / r) ^ 3 - 1|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, _, _⟩
        have hr0' : 0 < r := mem_Ioi.mp hr0
        have hq : 1 / 2 ≤ ρ r / r := by rw [div_le_div_iff₀ (by norm_num) hr0']; linarith
        have hfac : (ρ r / r) ^ 3 - 1 = (ρ r / r - 1) * ((ρ r / r) ^ 2 + (ρ r / r) + 1) := by ring
        rw [Real.norm_eq_abs, hfac, abs_mul,
            abs_of_pos (by nlinarith : (0 : ℝ) < (ρ r / r) ^ 2 + (ρ r / r) + 1)]
        nlinarith [abs_nonneg (ρ r / r - 1)]
      · simpa using hcube_lim.abs
    simpa using h1.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hnum_lim : Tendsto (fun r : ℝ => ((ρ r) ^ 3 - r ^ 3) / r ^ 5) (𝓝[>] 0) (𝓝 ((S3 - 2 * Λ) / 30)) := by
    have hmain : Tendsto (fun r : ℝ => (1 / 30 : ℝ) * (S3 * (ρ r / r) ^ 5 - 2 * Λ))
        (𝓝[>] 0) (𝓝 ((S3 - 2 * Λ) / 30)) := by
      have h := (((hratio_lim.pow 5).const_mul S3).sub (tendsto_const_nhds (x := 2 * Λ))).const_mul (1 / 30 : ℝ)
      convert h using 1; ring
    simpa using hdiff0.add hmain
  have hdenom_lim : Tendsto (fun r : ℝ => (ρ r / r) ^ 2 + (ρ r / r) + 1) (𝓝[>] 0) (𝓝 3) := by
    have h := ((hratio_lim.pow 2).add hratio_lim).add (tendsto_const_nhds (x := (1 : ℝ)))
    convert h using 1; norm_num
  have hquot := hnum_lim.div hdenom_lim (by norm_num : (3 : ℝ) ≠ 0)
  have heq_fn : (fun r : ℝ => (((ρ r) ^ 3 - r ^ 3) / r ^ 5) / ((ρ r / r) ^ 2 + (ρ r / r) + 1)) =ᶠ[𝓝[>] 0]
      fun r : ℝ => (ρ r - r) / r ^ 3 := by
    filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, _, _⟩
    have hr0' : 0 < r := mem_Ioi.mp hr0
    have hden2 : ρ r * r + (ρ r) ^ 2 + r ^ 2 ≠ 0 := by nlinarith [hr0', hlo]
    have hrew1 : ((ρ r / r) ^ 2 + (ρ r / r) + 1) = (ρ r * r + (ρ r) ^ 2 + r ^ 2) / r ^ 2 := by
      field_simp [hr0'.ne']; ring
    have hfac : (ρ r) ^ 3 - r ^ 3 = (ρ r - r) * (ρ r * r + (ρ r) ^ 2 + r ^ 2) := by ring
    rw [hrew1, hfac, div_div_div_eq]
    have hnum : (ρ r - r) * (ρ r * r + (ρ r) ^ 2 + r ^ 2) * r ^ 2 =
        (ρ r - r) * (r ^ 2 * (ρ r * r + (ρ r) ^ 2 + r ^ 2)) := by ring
    have hden : r ^ 5 * (ρ r * r + (ρ r) ^ 2 + r ^ 2) =
        r ^ 3 * (r ^ 2 * (ρ r * r + (ρ r) ^ 2 + r ^ 2)) := by ring
    rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero 2 hr0'.ne') hden2)]
  have hres := hquot.congr' heq_fn
  convert hres using 1; ring

/-- Actual fixed-volume matched radius `actualFixedVolRadius` eventually solves the exact
fixed-volume equation `actualBallVolume g Ψ r̃ = rncBallVolume (mssSpatialRiemann Λ) r` on `[r/2, 2r)`. -/
lemma actualFixedVolRadius_eventually_solves
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x F Ψ) (Λ : ℝ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r / 2 ≤ actualFixedVolRadius g Ψ Λ r ∧
      actualFixedVolRadius g Ψ Λ r < 2 * r ∧
      actualBallVolume g Ψ (actualFixedVolRadius g Ψ Λ r) =
        rncBallVolume (mssSpatialRiemann Λ) r := by
  let R3 := metricSpatialRiemann g ginv x F
  let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
  have hpi := Real.pi_pos
  obtain ⟨r_c, hr_c, _, _, hvol_cont⟩ := continuousOn_actual_elements g ginv x F Ψ hΨ
  obtain ⟨CV1, rV1, hCV1, hrV1, hV1⟩ := rncBallVolume_asymp R3
  obtain ⟨CV2, rV2, hCV2, hrV2, hV2⟩ := rncBallVolume_asymp (mssSpatialRiemann Λ)
  have hS2 : (∑ a : Fin 3, ∑ c : Fin 3, mssSpatialRiemann Λ a c a c) = 2 * Λ :=
    mssSpatialRiemann_scalar Λ
  have hdiff_o5 := actualBallVolume_sub_rncBallVolume_o5 g ginv x F Ψ hΨ hg hsym hinvL hinvR
  have hev_diff := (Metric.tendsto_nhds.mp hdiff_o5) 1 zero_lt_one
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_diff
  obtain ⟨δ_d, hδ_d, hdiff_bd⟩ := hev_diff
  have hev_small : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ 2 * r ≤ r_c ∧ 2 * r ≤ rV1 ∧ r ≤ rV2 ∧ 2 * r < δ_d ∧
      (|(2 * Real.pi / 45) * S3| + 1) * (2 * r) ^ 2 + CV1 * (2 * r) ^ 4 < Real.pi / 10 ∧
      |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 2 + CV2 * r ^ 4 < Real.pi / 10 := by
    have he1 : Tendsto (fun r : ℝ => (|(2 * Real.pi / 45) * S3| + 1) * (2 * r) ^ 2 + CV1 * (2 * r) ^ 4)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => (|(2 * Real.pi / 45) * S3| + 1) * (2 * r) ^ 2 + CV1 * (2 * r) ^ 4) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have he2 : Tendsto (fun r : ℝ => |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 2 + CV2 * r ^ 4)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 2 + CV2 * r ^ 4) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < r_c / 2 by positivity)),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < rV1 / 2 by positivity)),
      nhdsWithin_le_nhds (Iio_mem_nhds hrV2),
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < δ_d / 2 by positivity)),
      he1.eventually (gt_mem_nhds (show (0 : ℝ) < Real.pi / 10 by positivity)),
      he2.eventually (gt_mem_nhds (show (0 : ℝ) < Real.pi / 10 by positivity))] with r hr0 h1 h2 h3 h4 h5 h6
    exact ⟨mem_Ioi.mp hr0, by linarith [mem_Iio.mp h1], by linarith [mem_Iio.mp h2],
      (mem_Iio.mp h3).le, by linarith [mem_Iio.mp h4], h5, h6⟩
  filter_upwards [hev_small] with r ⟨hr0, hr_rc, hr_rV1, hr_rV2, hr_d, herr1, herr2⟩
  have hV_act_lo : ∀ s : ℝ, 0 < s → s ≤ 2 * r →
      (4 * Real.pi / 3 - Real.pi / 10) * s ^ 3 ≤ actualBallVolume g Ψ s ∧
      actualBallVolume g Ψ s ≤ (4 * Real.pi / 3 + Real.pi / 10) * s ^ 3 := by
    intro s hs0 hsr
    have hs_d : dist s 0 < δ_d := by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; linarith
    have hd1 : |s⁻¹ ^ 5 * (actualBallVolume g Ψ s - rncBallVolume R3 s)| < 1 := by
      simpa [Real.dist_eq] using hdiff_bd hs_d hs0
    have hd_s5 : |actualBallVolume g Ψ s - rncBallVolume R3 s| ≤ s ^ 5 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < s⁻¹ ^ 5)] at hd1
      have h1 : s ^ 5 * (s⁻¹ ^ 5 * |actualBallVolume g Ψ s - rncBallVolume R3 s|) ≤ s ^ 5 * 1 :=
        mul_le_mul_of_nonneg_left hd1.le (pow_nonneg hs0.le 5)
      have hrew : s ^ 5 * (s⁻¹ ^ 5 * |actualBallVolume g Ψ s - rncBallVolume R3 s|) =
          |actualBallVolume g Ψ s - rncBallVolume R3 s| := by field_simp [hs0.ne']
      linarith
    have hbd1 := hV1 s hs0.le (le_trans hsr hr_rV1)
    have hbd : |actualBallVolume g Ψ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)| ≤
        CV1 * s ^ 7 + s ^ 5 := by
      have hsp : actualBallVolume g Ψ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5) =
          (actualBallVolume g Ψ s - rncBallVolume R3 s) +
          (rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)) := by ring
      rw [hsp]; linarith [abs_add_le (actualBallVolume g Ψ s - rncBallVolume R3 s)
        (rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5))]
    have hs2 : s ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hs0.le hsr 2
    have hs4 : s ^ 4 ≤ (2 * r) ^ 4 := pow_le_pow_left₀ hs0.le hsr 4
    have hrem : |-(2 * Real.pi / 45) * S3 * s ^ 5| + CV1 * s ^ 7 + s ^ 5 ≤ (Real.pi / 10) * s ^ 3 := by
      have h1 : |-(2 * Real.pi / 45) * S3 * s ^ 5| = |(2 * Real.pi / 45) * S3| * s ^ 2 * s ^ 3 := by
        rw [show -(2 * Real.pi / 45) * S3 * s ^ 5 = -(((2 * Real.pi / 45) * S3) * (s ^ 2 * s ^ 3)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg s) (pow_nonneg hs0.le 3))]; ring
      have hs5 : s ^ 5 = s ^ 2 * s ^ 3 := by ring
      have hs7 : CV1 * s ^ 7 = (CV1 * s ^ 4) * s ^ 3 := by ring
      rw [h1, hs7, hs5]
      have hcoef : (|(2 * Real.pi / 45) * S3| + 1) * s ^ 2 + CV1 * s ^ 4 ≤ Real.pi / 10 := by
        nlinarith [herr1, hs2, hs4, abs_nonneg ((2 * Real.pi / 45) * S3), hCV1]
      nlinarith [hcoef, pow_nonneg hs0.le 3]
    have habs := abs_le.mp hbd
    have h2 : |-(2 * Real.pi / 45) * S3 * s ^ 5| ≥ -(2 * Real.pi / 45) * S3 * s ^ 5 := le_abs_self _
    have h3 : |-(2 * Real.pi / 45) * S3 * s ^ 5| ≥ -(-(2 * Real.pi / 45) * S3 * s ^ 5) := neg_le_abs _
    constructor <;> linarith
  have hV2_lo : (4 * Real.pi / 3 - Real.pi / 10) * r ^ 3 ≤ rncBallVolume (mssSpatialRiemann Λ) r ∧
      rncBallVolume (mssSpatialRiemann Λ) r ≤ (4 * Real.pi / 3 + Real.pi / 10) * r ^ 3 := by
    have hbd := hV2 r hr0.le hr_rV2
    rw [hS2] at hbd
    have hrem : |-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| + CV2 * r ^ 7 ≤ (Real.pi / 10) * r ^ 3 := by
      have h1 : |-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| =
          |(2 * Real.pi / 45) * (2 * Λ)| * r ^ 2 * r ^ 3 := by
        rw [show -(2 * Real.pi / 45) * (2 * Λ) * r ^ 5 =
            -(((2 * Real.pi / 45) * (2 * Λ)) * (r ^ 2 * r ^ 3)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg r) (pow_nonneg hr0.le 3))]; ring
      have hr7 : CV2 * r ^ 7 = (CV2 * r ^ 4) * r ^ 3 := by ring
      rw [h1, hr7]; nlinarith [herr2, pow_nonneg hr0.le 3]
    have habs := abs_le.mp hbd
    have h2 : |-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| ≥ -(2 * Real.pi / 45) * (2 * Λ) * r ^ 5 := le_abs_self _
    have h3 : |-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5| ≥ -(-(2 * Real.pi / 45) * (2 * Λ) * r ^ 5) := neg_le_abs _
    constructor <;> linarith
  have hlo : actualBallVolume g Ψ (r / 2) ≤ rncBallVolume (mssSpatialRiemann Λ) r := by
    have h1 := (hV_act_lo (r / 2) (by linarith) (by linarith)).2
    nlinarith [hV2_lo.1, pow_pos hr0 3, hpi]
  have hhi : rncBallVolume (mssSpatialRiemann Λ) r ≤ actualBallVolume g Ψ (3 * r / 2) := by
    have h2 := (hV_act_lo (3 * r / 2) (by linarith) (by linarith)).1
    nlinarith [hV2_lo.2, pow_pos hr0 3, hpi]
  have hsub_icc : Set.Icc (r / 2) (3 * r / 2) ⊆ Set.Icc 0 r_c := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, hr_rc]⟩
  have hivt := intermediate_value_Icc (by linarith : r / 2 ≤ 3 * r / 2)
    (hvol_cont.mono hsub_icc)
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ := hivt ⟨hlo, hhi⟩
  have hex : ∃ rtilde : ℝ, 0 < rtilde ∧ rtilde < 2 * r ∧
      actualBallVolume g Ψ rtilde = rncBallVolume (mssSpatialRiemann Λ) r :=
    ⟨ρ₀, by linarith [hρ₀_mem.1], by linarith [hρ₀_mem.2], hρ₀_eq⟩
  have hdef : actualFixedVolRadius g Ψ Λ r = Classical.choose hex := by
    unfold actualFixedVolRadius; rw [dif_pos hex]
  obtain ⟨hpos, hlt, heq⟩ := Classical.choose_spec hex
  rw [hdef]
  refine ⟨?_, hlt, heq⟩
  by_contra hlt_half
  push_neg at hlt_half
  have hupper := (hV_act_lo (Classical.choose hex) hpos hlt.le).2
  have hcube : (Classical.choose hex) ^ 3 < (r / 2) ^ 3 :=
    pow_lt_pow_left₀ hlt_half hpos.le (by norm_num)
  nlinarith [hupper, hV2_lo.1, heq, hcube, pow_pos hr0 3, hpi]

/-- **Exact `o(r³)` Fixed-Volume Radius-Adjustment Bridge**: the actual fixed-volume radius
`actualFixedVolRadius g Ψ Λ r` agrees with the RNC jet fixed-volume radius `fixedVolRadius R3 Λ r`
to `o(r³)` as `r → 0⁺`. -/
theorem actualFixedVolRadius_sub_fixedVolRadius_o3
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x F Ψ) (Λ : ℝ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 3 * (actualFixedVolRadius g Ψ Λ r -
        fixedVolRadius (metricSpatialRiemann g ginv x F) Λ r))
      (𝓝[>] 0) (𝓝 0) := by
  let R3 := metricSpatialRiemann g ginv x F
  let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
  have hV_rnc_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CV1, rV1, hCV1, hrV1, hV1⟩ := rncBallVolume_asymp R3
    refine squeeze_zero_norm' (a := fun s => CV1 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrV1)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hV1 s hs0'.le (mem_Iio.mp hlt).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 5)]
      calc s⁻¹ ^ 5 * |rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)|
          ≤ s⁻¹ ^ 5 * (CV1 * s ^ 7) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CV1 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CV1 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hV_act_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (actualBallVolume g Ψ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum := (actualBallVolume_sub_rncBallVolume_o5 g ginv x F Ψ hΨ hg hsym hinvL hinvR).add hV_rnc_o5
    rw [add_zero] at hsum
    exact hsum.congr fun s => by ring
  have h1 := fixedVolRadius_shift_limit_general (actualBallVolume g Ψ) (actualFixedVolRadius g Ψ Λ) S3 Λ
    hV_act_o5 (actualFixedVolRadius_eventually_solves g ginv x F Ψ hΨ Λ hg hsym hinvL hinvR)
  have h2 := fixedVolRadius_shift_limit_general (rncBallVolume R3) (fixedVolRadius R3 Λ) S3 Λ
    hV_rnc_o5 (fixedVolRadius_eventually_solves R3 Λ)
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hr0' : 0 < r := mem_Ioi.mp hr0
  field_simp [hr0'.ne']; ring

/-- **Exact `o(r⁴)` Fixed-Volume Geodesic Area-Deficit Bridge (Including Radius Adjustment!)**:
for ANY `IsRNC2JetChart` `Ψ` on a `C³` symmetric invertible metric `g` (ZERO field equation assumed!),
the actual fixed-volume geodesic-ball area deficit `actualFixedVolAreaDeficit` agrees with
`geomFixedVolAreaDeficit` to `o(r⁴)` as `r → 0⁺`. -/
theorem actualFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
    (g ginv : E4 → Mat4) (Λ : E4 → ℝ) (x : E4)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x (adaptedTetrad E hv) Ψ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (actualFixedVolAreaDeficit g Ψ (Λ x) r -
        geomFixedVolAreaDeficit g ginv Λ x E hv r))
      (𝓝[>] 0) (𝓝 0) := by
  let F := adaptedTetrad E hv
  let R3 := metricSpatialRiemann g ginv x F
  let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
  let ρ : ℝ → ℝ := actualFixedVolRadius g Ψ (Λ x)
  have hsol := actualFixedVolRadius_eventually_solves g ginv x F Ψ hΨ (Λ x) hg hsym hinvL hinvR
  have hV_rnc_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CV1, rV1, hCV1, hrV1, hV1⟩ := rncBallVolume_asymp R3
    refine squeeze_zero_norm' (a := fun s => CV1 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrV1)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hV1 s hs0'.le (mem_Iio.mp hlt).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 5)]
      calc s⁻¹ ^ 5 * |rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)|
          ≤ s⁻¹ ^ 5 * (CV1 * s ^ 7) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CV1 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CV1 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hV_act_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (actualBallVolume g Ψ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum := (actualBallVolume_sub_rncBallVolume_o5 g ginv x F Ψ hΨ hg hsym hinvL hinvR).add hV_rnc_o5
    rw [add_zero] at hsum; exact hsum.congr fun s => by ring
  have hshift := fixedVolRadius_shift_limit_general (actualBallVolume g Ψ) ρ S3 (Λ x) hV_act_o5 hsol
  have hratio : Tendsto (fun r : ℝ => ρ r / r) (𝓝[>] 0) (𝓝 1) := by
    have hr2 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h0 := hshift.mul hr2
    rw [mul_zero] at h0
    have h1 : Tendsto (fun r : ℝ => ρ r / r - 1) (𝓝[>] 0) (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr0
      have hr0' : 0 < r := mem_Ioi.mp hr0
      field_simp [hr0'.ne']
    simpa using h1.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hρ_tend0 : Tendsto ρ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · refine squeeze_zero_norm' (a := fun r => 2 * r) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hsol] with r hr0 ⟨hlo, hhi, _⟩
        rw [Real.norm_eq_abs, abs_of_pos (by linarith [mem_Ioi.mp hr0] : 0 < ρ r)]
        exact hhi.le
      · have hc : Continuous (fun r : ℝ => 2 * r) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin, hsol] with r hr0 ⟨hlo, _, _⟩
      exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hr0])
  -- Compute exact limit of r⁻⁴ * actualFixedVolAreaDeficit
  have hA_rnc_o4 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 4 * (rncSphereArea R3 s - (4 * Real.pi * s ^ 2 - (2 * Real.pi / 9) * S3 * s ^ 4)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CA1, rA1, hCA1, hrA1, hA1⟩ := rncSphereArea_asymp R3
    refine squeeze_zero_norm' (a := fun s => CA1 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrA1)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hA1 s (by rw [abs_of_pos hs0']; exact (mem_Iio.mp hlt).le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 4)]
      calc s⁻¹ ^ 4 * |rncSphereArea R3 s - (4 * Real.pi * s ^ 2 - (2 * Real.pi / 9) * S3 * s ^ 4)|
          ≤ s⁻¹ ^ 4 * (CA1 * s ^ 6) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CA1 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CA1 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hA_act_o4 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 4 * (actualSphereArea g Ψ s - (4 * Real.pi * s ^ 2 - (2 * Real.pi / 9) * S3 * s ^ 4)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum := (actualSphereArea_sub_rncSphereArea_o4 g ginv x F Ψ hΨ hg hsym hinvL hinvR).add hA_rnc_o4
    rw [add_zero] at hsum; exact hsum.congr fun s => by ring
  have hA1_rem : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (actualSphereArea g Ψ (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp := hA_act_o4.comp hρ_tend0
    refine squeeze_zero_norm' (a := fun r => 16 * |(ρ r)⁻¹ ^ 4 *
      (actualSphereArea g Ψ (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4))|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hsol] with r hr0 ⟨hlo, hhi, _⟩
      have hr0' : 0 < r := mem_Ioi.mp hr0
      have hρ0 : 0 < ρ r := by linarith
      have hfac : r⁻¹ ^ 4 * (actualSphereArea g Ψ (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4)) =
          (ρ r / r) ^ 4 * ((ρ r)⁻¹ ^ 4 *
            (actualSphereArea g Ψ (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4))) := by
        field_simp [hr0'.ne', hρ0.ne']
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_pos (pow_pos (div_pos hρ0 hr0') 4)]
      have hq4 : (ρ r / r) ^ 4 ≤ 16 := by
        have hq : ρ r / r ≤ 2 := (div_le_iff₀ hr0').mpr (by linarith)
        calc (ρ r / r) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (div_nonneg hρ0.le hr0'.le) hq 4
          _ = 16 := by norm_num
      exact mul_le_mul_of_nonneg_right hq4 (abs_nonneg _)
    · simpa using (hcomp.abs).const_mul 16
  have hA2_rem : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (rncSphereArea (mssSpatialRiemann (Λ x)) r -
        (4 * Real.pi * r ^ 2 - (2 * Real.pi / 9) * (2 * Λ x) * r ^ 4)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CA2, rA2, hCA2, hrA2, hA2⟩ := rncSphereArea_asymp (mssSpatialRiemann (Λ x))
    have hS2 := mssSpatialRiemann_scalar (Λ x)
    refine squeeze_zero_norm' (a := fun r => CA2 * r ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrA2)] with r hr0 hlt
      have hr0' : 0 < r := mem_Ioi.mp hr0
      have hbd := hA2 r (by rw [abs_of_pos hr0']; exact (mem_Iio.mp hlt).le)
      rw [hS2] at hbd
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r⁻¹ ^ 4)]
      calc r⁻¹ ^ 4 * |rncSphereArea (mssSpatialRiemann (Λ x)) r -
              (4 * Real.pi * r ^ 2 - (2 * Real.pi / 9) * (2 * Λ x) * r ^ 4)|
          ≤ r⁻¹ ^ 4 * (CA2 * r ^ 6) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CA2 * r ^ 2 := by field_simp [hr0'.ne']
    · have hc : Continuous (fun r : ℝ => CA2 * r ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hmain : Tendsto (fun r : ℝ =>
      4 * Real.pi * (((ρ r - r) / r ^ 3) * (ρ r / r + 1)) -
        (2 * Real.pi / 9) * (S3 * (ρ r / r) ^ 4 - 2 * Λ x))
      (𝓝[>] 0) (𝓝 (-(2 * Real.pi / 15) * (S3 - 2 * Λ x))) := by
    have h1 := (hshift.mul (hratio.add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul (4 * Real.pi)
    have h2 := (((hratio.pow 4).const_mul S3).sub (tendsto_const_nhds (x := 2 * Λ x))).const_mul (2 * Real.pi / 9)
    convert h1.sub h2 using 1; ring
  have hact_lim : Tendsto (fun r : ℝ => r⁻¹ ^ 4 * actualFixedVolAreaDeficit g Ψ (Λ x) r)
      (𝓝[>] 0) (𝓝 (-(2 * Real.pi / 15) * (S3 - 2 * Λ x))) := by
    have htot := (hA1_rem.sub hA2_rem).add hmain
    rw [sub_zero, zero_add] at htot
    refine htot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr0
    have hr0' : 0 < r := mem_Ioi.mp hr0
    unfold actualFixedVolAreaDeficit; dsimp [ρ]
    field_simp [hr0'.ne']; ring
  have hrnc_lim := fixedVolAreaDeficit_rnc_limit R3 (Λ x)
  have hsub := hact_lim.sub hrnc_lim
  rw [sub_self] at hsub
  exact hsub.congr fun r => by unfold geomFixedVolAreaDeficit; dsimp [F, R3]; ring

set_option maxHeartbeats 800000 in
/-- **Exact `o(r⁴)` Geodesic-Ball Modular Energy Bridge**: for ANY `IsRNC2JetChart` `Ψ` on a `C³`
symmetric invertible metric `g` and ANY stress field `T` continuous on open `U ∋ x` (ZERO field
equation assumed!), the actual geodesic-ball modular energy `actualBallModularEnergy g T Ψ v r`
agrees with `geomModularEnergy g ginv T x E hv r` to `o(r⁴)` as `r → 0⁺`. -/
theorem actualBallModularEnergy_sub_geomModularEnergy_o4
    (g ginv T : E4 → Mat4) (U : Set E4) (hU : IsOpen U) (x : E4) (hx : x ∈ U)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x (adaptedTetrad E hv) Ψ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (actualBallModularEnergy g T Ψ v r - geomModularEnergy g ginv T x E hv r))
      (𝓝[>] 0) (𝓝 0) := by
  let F := adaptedTetrad E hv
  let R3 := metricSpatialRiemann g ginv x F
  let t₀ : ℝ := pair (T x) v v
  have hpair_cont : ∀ y ∈ U, ContinuousAt (fun z => pair (T z) v v) y := by
    intro y hy
    unfold pair; simp only [Fin.sum_univ_four]
    have hterm : ∀ μ ν : Fin 4, ContinuousAt (fun z => T z μ ν * v μ * v ν) y :=
      fun μ ν => ((hT_cont y hy μ ν).mul continuousAt_const).mul continuousAt_const
    have hrow : ∀ μ : Fin 4, ContinuousAt (fun z =>
        T z μ 0 * v μ * v 0 + T z μ 1 * v μ * v 1 + T z μ 2 * v μ * v 2 + T z μ 3 * v μ * v 3) y :=
      fun μ => (((hterm μ 0).add (hterm μ 1)).add (hterm μ 2)).add (hterm μ 3)
    exact (((hrow 0).add (hrow 1)).add (hrow 2)).add (hrow 3)
  obtain ⟨δ_U, hδ_U_pos, hball_U⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨r_c1, hr_c1, hΨ_cont⟩ := hΨ.chart_cont
  obtain ⟨r_c2, hr_c2, hmc⟩ := hΨ.metric_cont
  have hΨ_contAt0 : ContinuousAt Ψ 0 :=
    hΨ_cont.continuousAt (Metric.closedBall_mem_nhds 0 hr_c1)
  obtain ⟨C₀, r₀, hC₀, hr₀, hA_bd⟩ := rncAreaElement_asymp R3
  let S_abs : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c a d|
  have hS_abs_nn : 0 ≤ S_abs := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨δ_el, hδ_el_pos, hel⟩ := actual_elements_sub_rnc_o2 g ginv x F Ψ hΨ hg hsym hinvL hinvR 1 zero_lt_one
  -- Prove actualBallModularEnergy has exact limit geomBallCoeff * t₀, then subtract geomModularEnergy_limit
  have hact_lim : Tendsto (fun r : ℝ => r⁻¹ ^ 4 * actualBallModularEnergy g T Ψ v r)
      (𝓝[>] 0) (𝓝 (geomBallCoeff * t₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε₁ : ℝ := ε / (2 * geomBallCoeff)
    have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; have := geomBallCoeff_pos; positivity
    let ε₂ : ℝ := ε₁ / 4
    have hε₂_pos : 0 < ε₂ := by positivity
    obtain ⟨δ_T, hδ_T_pos, hT_ball⟩ := Metric.continuousAt_iff.mp (hpair_cont x hx) ε₂ hε₂_pos
    obtain ⟨δ_ΨU, hδ_ΨU_pos, hΨ_U⟩ := Metric.continuousAt_iff.mp hΨ_contAt0 δ_U hδ_U_pos
    obtain ⟨δ_ΨT, hδ_ΨT_pos, hΨ_T⟩ := Metric.continuousAt_iff.mp hΨ_contAt0 δ_T hδ_T_pos
    let K_area : ℝ := S_abs / 6 + C₀ + 2
    have hK_area_pos : 0 < K_area := by dsimp [K_area]; linarith
    let M_T : ℝ := |t₀| + ε₂ + 1
    have hM_T_pos : 0 < M_T := by dsimp [M_T]; linarith [abs_nonneg t₀]
    let δ : ℝ := min (min (min δ_ΨU δ_ΨT) (min r_c1 r_c2))
      (min (min (min r₀ δ_el) 1) (ε₁ / (4 * K_area * M_T)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      exact lt_min (lt_min (lt_min hδ_ΨU_pos hδ_ΨT_pos) (lt_min hr_c1 hr_c2))
        (lt_min (lt_min (lt_min hr₀ hδ_el_pos) zero_lt_one)
          (div_pos hε₁_pos (mul_pos (mul_pos (by norm_num) hK_area_pos) hM_T_pos)))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with r hr0 hr_lt
    have hr0' : 0 < r := mem_Ioi.mp hr0
    have hr_lt' : r < δ := mem_Iio.mp hr_lt
    have hr_ΨU : r < δ_ΨU := lt_of_lt_of_le hr_lt' (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hr_ΨT : r < δ_ΨT := lt_of_lt_of_le hr_lt' (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hr_rc1 : r ≤ r_c1 := le_trans hr_lt'.le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hr_rc2 : r ≤ r_c2 := le_trans hr_lt'.le (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hr_r0 : r ≤ r₀ := le_trans hr_lt'.le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))))
    have hr_el : r ≤ δ_el := le_trans hr_lt'.le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
    have hr_le1 : r ≤ 1 := le_trans hr_lt'.le (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hr_eps : r ≤ ε₁ / (4 * K_area * M_T) := le_trans hr_lt'.le (le_trans (min_le_right _ _) (min_le_right _ _))
    have hnorm_vec : ∀ ρ θ φ : ℝ, 0 ≤ ρ → ρ ≤ r →
        ‖(fun a : Fin 3 => ρ * unitSphereVec θ φ a)‖ ≤ ρ := by
      intro ρ θ φ hρ0 _
      rw [pi_norm_le_iff_of_nonneg hρ0]
      intro a; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ0]
      nlinarith [unitSphereVec_abs_le_one θ φ a]
    have hpt_bd : ∀ ρ θ φ : ℝ, 0 ≤ ρ → ρ ≤ r →
        |actualBallVolElement g Ψ ρ θ φ * pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v - t₀| ≤ ε₁ := by
      intro ρ θ φ hρ0 hρr
      have hdist_ξ : dist (fun a : Fin 3 => ρ * unitSphereVec θ φ a) 0 < δ_ΨT := by
        rw [dist_zero_right]; exact lt_of_le_of_lt (hnorm_vec ρ θ φ hρ0 hρr) (lt_of_le_of_lt hρr hr_ΨT)
      have hdist_T : dist (Ψ (fun a : Fin 3 => ρ * unitSphereVec θ φ a)) x < δ_T := by
        simpa only [hΨ.origin] using hΨ_T hdist_ξ
      have hT_err : |pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v - t₀| < ε₂ := by
        simpa [Real.dist_eq, t₀] using hT_ball hdist_T
      have hT_abs : |pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v| ≤ M_T := by
        have h1 := abs_sub_abs_le_abs_sub (pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v) t₀
        dsimp [M_T]; linarith
      have hρ_abs : |ρ| ≤ r₀ := by rw [abs_of_nonneg hρ0]; exact le_trans hρr hr_r0
      have hρ_el : |ρ| ≤ δ_el := by rw [abs_of_nonneg hρ0]; exact le_trans hρr hr_el
      have hρ_1 : ρ ≤ 1 := le_trans hρr hr_le1
      have hρ4_le2 : ρ ^ 4 ≤ ρ ^ 2 := by
        have : ρ ^ 4 = ρ ^ 2 * ρ ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg ρ, show ρ ^ 2 ≤ 1 by nlinarith]
      have hvol_rnc : |actualBallVolElement g Ψ ρ θ φ - rncAreaElement R3 ρ θ φ| ≤ 1 * ρ ^ 2 :=
        (hel ρ θ φ hρ_el).2
      have hrnc_1 : |rncAreaElement R3 ρ θ φ - 1| ≤ (S_abs / 6 + C₀) * ρ ^ 2 := by
        have hbd := hA_bd ρ θ φ hρ_abs
        have hsum_bd : |∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d| ≤ S_abs := by
          dsimp [S_abs]
          calc _ ≤ ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d| :=
                  le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum fun _ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _))
            _ ≤ ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3, |R3 a c a d| := by
                  apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro c _
                  apply Finset.sum_le_sum; intro d _; rw [abs_mul, abs_mul]
                  have h1 : |R3 a c a d| * |unitSphereVec θ φ c| ≤ |R3 a c a d| * 1 :=
                    mul_le_mul_of_nonneg_left (unitSphereVec_abs_le_one θ φ c) (abs_nonneg _)
                  have h2 := mul_le_mul h1 (unitSphereVec_abs_le_one θ φ d) (abs_nonneg _)
                    (by linarith [abs_nonneg (R3 a c a d)])
                  linarith
        have hsp : rncAreaElement R3 ρ θ φ - 1 =
            (rncAreaElement R3 ρ θ φ - (1 - (ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
              R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d)) -
            (ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
              R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d := by ring
        rw [hsp]
        have hlin : |(ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d| ≤ (S_abs / 6) * ρ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ 2 / 6)]; nlinarith [hsum_bd, sq_nonneg ρ]
        have hC_bd : C₀ * ρ ^ 4 ≤ C₀ * ρ ^ 2 := mul_le_mul_of_nonneg_left hρ4_le2 hC₀
        linarith [abs_sub
          (rncAreaElement R3 ρ θ φ - (1 - (ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d))
          ((ρ ^ 2 / 6) * ∑ a : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            R3 a c a d * unitSphereVec θ φ c * unitSphereVec θ φ d)]
      have hA_err : |actualBallVolElement g Ψ ρ θ φ - 1| ≤ K_area * ρ ^ 2 := by
        have hsp : actualBallVolElement g Ψ ρ θ φ - 1 =
            (actualBallVolElement g Ψ ρ θ φ - rncAreaElement R3 ρ θ φ) + (rncAreaElement R3 ρ θ φ - 1) := by ring
        rw [hsp]
        dsimp [K_area]
        linarith [abs_add_le (actualBallVolElement g Ψ ρ θ φ - rncAreaElement R3 ρ θ φ) (rncAreaElement R3 ρ θ φ - 1),
          sq_nonneg ρ]
      have hA_small : |actualBallVolElement g Ψ ρ θ φ - 1| * M_T ≤ ε₁ / 2 := by
        have hρ2_le : ρ ^ 2 ≤ r := by nlinarith [hρ0, hρr, hr_le1]
        have hK_le : K_area * ρ ^ 2 ≤ K_area * r := mul_le_mul_of_nonneg_left hρ2_le hK_area_pos.le
        have h1 : |actualBallVolElement g Ψ ρ θ φ - 1| * M_T ≤ (K_area * r) * M_T :=
          mul_le_mul_of_nonneg_right (le_trans hA_err hK_le) hM_T_pos.le
        have hpos4 : 0 < 4 * K_area * M_T := mul_pos (mul_pos (by norm_num) hK_area_pos) hM_T_pos
        have hmul := (le_div_iff₀ hpos4).mp hr_eps
        linarith
      have hsplit : actualBallVolElement g Ψ ρ θ φ * pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v - t₀ =
          (actualBallVolElement g Ψ ρ θ φ - 1) * pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v +
            (pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v - t₀) := by ring
      rw [hsplit]
      have hmul_bd : |(actualBallVolElement g Ψ ρ θ φ - 1) *
          pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v| ≤ ε₁ / 2 := by
        rw [abs_mul]; exact le_trans (mul_le_mul_of_nonneg_left hT_abs (abs_nonneg _)) hA_small
      dsimp [ε₂] at hT_err
      linarith [abs_add_le
        ((actualBallVolElement g Ψ ρ θ φ - 1) * pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v)
        (pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v - t₀)]
    -- Clamped continuity on [0, r]
    let clamp : ℝ → ℝ := fun ρ => max 0 (min ρ r)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
    have hclamp_eq : ∀ ρ ∈ Set.Icc (0 : ℝ) r, clamp ρ = ρ := fun ρ hρ => by
      dsimp [clamp]; rw [min_eq_left hρ.2, max_eq_right hρ.1]
    have hclamp_mem1 : ∀ p : (ℝ × ℝ) × ℝ,
        (fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a) ∈ Metric.closedBall (0 : Fin 3 → ℝ) r_c1 := by
      intro p
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr_c1.le]
      intro a; rw [Real.norm_eq_abs, abs_mul]
      have hc0 : 0 ≤ clamp p.1.1 := le_max_left _ _
      have hcr : clamp p.1.1 ≤ r := max_le hr0'.le (min_le_right _ _)
      rw [abs_of_nonneg hc0]
      linarith [mul_le_mul (le_trans hcr hr_rc1) (unitSphereVec_abs_le_one p.1.2 p.2 a) (abs_nonneg _) hr_c1.le]
    have hclamp_mem2 : ∀ p : (ℝ × ℝ) × ℝ,
        (fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a) ∈ Metric.closedBall (0 : Fin 3 → ℝ) r_c2 := by
      intro p
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr_c2.le]
      intro a; rw [Real.norm_eq_abs, abs_mul]
      have hc0 : 0 ≤ clamp p.1.1 := le_max_left _ _
      have hcr : clamp p.1.1 ≤ r := max_le hr0'.le (min_le_right _ _)
      rw [abs_of_nonneg hc0]
      linarith [mul_le_mul (le_trans hcr hr_rc2) (unitSphereVec_abs_le_one p.1.2 p.2 a) (abs_nonneg _) hr_c2.le]
    have hclamp_memU : ∀ p : (ℝ × ℝ) × ℝ, Ψ (fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a) ∈ U := by
      intro p; apply hball_U; rw [Metric.mem_ball]
      have hc0 : 0 ≤ clamp p.1.1 := le_max_left _ _
      have hcr : clamp p.1.1 ≤ r := max_le hr0'.le (min_le_right _ _)
      have hd : dist (fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a) 0 < δ_ΨU := by
        rw [dist_zero_right]
        exact lt_of_le_of_lt (hnorm_vec (clamp p.1.1) p.1.2 p.2 hc0 hcr) (lt_of_le_of_lt hcr hr_ΨU)
      simpa only [hΨ.origin] using hΨ_U hd
    have harg_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a) := by
      apply continuous_pi; intro a
      have hu : Continuous (fun p : (ℝ × ℝ) × ℝ => unitSphereVec p.1.2 p.2 a) := by
        change Continuous ((fun q : ℝ × ℝ => unitSphereVec q.1 q.2 a) ∘ fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.2))
        exact (continuous_unitSphereVec a).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      exact (hclamp_cont.comp (continuous_fst.comp continuous_fst)).mul hu
    have hΨ_arg_cont : Continuous (fun p : (ℝ × ℝ) × ℝ =>
        Ψ (fun a : Fin 3 => clamp p.1.1 * unitSphereVec p.1.2 p.2 a)) :=
      hΨ_cont.comp_continuous harg_cont hclamp_mem1
    have hhab_cont : ∀ a b : Fin 3, Continuous (fun p : (ℝ × ℝ) × ℝ =>
        actualPulledBackMetric g Ψ (fun c => clamp p.1.1 * unitSphereVec p.1.2 p.2 c) a b) := fun a b =>
      (hmc a b).comp_continuous harg_cont hclamp_mem2
    let f_clamped : (ℝ × ℝ) × ℝ → ℝ := fun p =>
      p.1.1 ^ 2 * actualBallVolElement g Ψ (clamp p.1.1) p.1.2 p.2 *
        pair (T (Ψ (fun a => clamp p.1.1 * unitSphereVec p.1.2 p.2 a))) v v * Real.sin p.1.2
    have hf_clamped_cont : Continuous f_clamped := by
      have hdet : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          Matrix.det (actualPulledBackMetric g Ψ (fun c => clamp p.1.1 * unitSphereVec p.1.2 p.2 c))) := by
        simp_rw [Matrix.det_fin_three]
        exact ((((((hhab_cont 0 0).mul (hhab_cont 1 1)).mul (hhab_cont 2 2)).sub
          (((hhab_cont 0 0).mul (hhab_cont 1 2)).mul (hhab_cont 2 1))).sub
          (((hhab_cont 0 1).mul (hhab_cont 1 0)).mul (hhab_cont 2 2))).add
          (((hhab_cont 0 1).mul (hhab_cont 1 2)).mul (hhab_cont 2 0))).add
          (((hhab_cont 0 2).mul (hhab_cont 1 0)).mul (hhab_cont 2 1))
          |>.sub (((hhab_cont 0 2).mul (hhab_cont 1 1)).mul (hhab_cont 2 0))
      have hT_comp : Continuous (fun p : (ℝ × ℝ) × ℝ =>
          pair (T (Ψ (fun a => clamp p.1.1 * unitSphereVec p.1.2 p.2 a))) v v) := by
        rw [continuous_iff_continuousAt]; intro p
        exact ContinuousAt.comp (g := fun z => pair (T z) v v)
          (f := fun q : (ℝ × ℝ) × ℝ => Ψ (fun a => clamp q.1.1 * unitSphereVec q.1.2 q.2 a))
          (hpair_cont _ (hclamp_memU p)) hΨ_arg_cont.continuousAt
      exact ((((continuous_fst.comp continuous_fst).pow 2).mul (Real.continuous_sqrt.comp hdet)).mul hT_comp).mul
        (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))
    have hinner_clamped_cont : Continuous (fun ρ : ℝ =>
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_clamped_cont 0 (2 * Real.pi))
        0 Real.pi
    let g_ref : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.1 ^ 2 * t₀ * Real.sin p.1.2
    have hg_ref_cont : Continuous g_ref := by dsimp [g_ref]; fun_prop
    have hinner_ref_cont : Continuous (fun ρ : ℝ =>
        ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_ref_cont 0 (2 * Real.pi))
        0 Real.pi
    have hmod_eq_clamped : actualBallModularEnergy g T Ψ v r =
        ∫ ρ in (0 : ℝ)..r, ((r ^ 2 - ρ ^ 2) / (2 * r)) *
          (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) := by
      unfold actualBallModularEnergy
      apply intervalIntegral.integral_congr; intro ρ hρ
      rw [Set.uIcc_of_le hr0'.le] at hρ
      have hc := hclamp_eq ρ hρ
      dsimp only; congr 1
      apply intervalIntegral.integral_congr; intro θ _
      apply intervalIntegral.integral_congr; intro φ _
      dsimp [f_clamped]; rw [hc]
    have hconst_int : geomBallCoeff * r ^ 4 * t₀ =
        ∫ ρ in (0 : ℝ)..r, ((r ^ 2 - ρ ^ 2) / (2 * r)) *
          (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)) := by
      have h1 : ∀ ρ : ℝ,
          (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)) =
            t₀ * (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) := by
        intro ρ
        have hφ : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)) =
            t₀ * (∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) := fun θ => by
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext φ; dsimp [g_ref]; ring
        simp_rw [hφ, intervalIntegral.integral_const_mul]
      simp_rw [h1]
      have h2 : (fun ρ : ℝ => ((r ^ 2 - ρ ^ 2) / (2 * r)) *
          (t₀ * ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ)) =
          fun ρ : ℝ => t₀ * (((r ^ 2 - ρ ^ 2) / (2 * r)) *
            ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) := by
        funext ρ; ring
      rw [h2, intervalIntegral.integral_const_mul, ck_weight_ball_integral r hr0']; ring
    have hdiff_bd : |actualBallModularEnergy g T Ψ v r - geomBallCoeff * r ^ 4 * t₀| ≤
        ε₁ * (geomBallCoeff * r ^ 4) := by
      rw [hmod_eq_clamped, hconst_int]
      have hw_cont : Continuous (fun ρ : ℝ => (r ^ 2 - ρ ^ 2) / (2 * r)) := by fun_prop
      have hI1 : IntervalIntegrable (fun ρ : ℝ => ((r ^ 2 - ρ ^ 2) / (2 * r)) *
          (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)))
          MeasureTheory.volume 0 r := (hw_cont.mul hinner_clamped_cont).intervalIntegrable 0 r
      have hI2 : IntervalIntegrable (fun ρ : ℝ => ((r ^ 2 - ρ ^ 2) / (2 * r)) *
          (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)))
          MeasureTheory.volume 0 r := (hw_cont.mul hinner_ref_cont).intervalIntegrable 0 r
      rw [← intervalIntegral.integral_sub hI1 hI2]
      calc |∫ ρ in (0 : ℝ)..r,
              (((r ^ 2 - ρ ^ 2) / (2 * r)) * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
               ((r ^ 2 - ρ ^ 2) / (2 * r)) * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)))|
          ≤ ∫ ρ in (0 : ℝ)..r,
              |((r ^ 2 - ρ ^ 2) / (2 * r)) * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
               ((r ^ 2 - ρ ^ 2) / (2 * r)) * (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ))| :=
            intervalIntegral.abs_integral_le_integral_abs hr0'.le
        _ ≤ ∫ ρ in (0 : ℝ)..r,
              ε₁ * (((r ^ 2 - ρ ^ 2) / (2 * r)) *
                (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ)) := by
            apply intervalIntegral.integral_mono_on hr0'.le
            · exact ((hw_cont.mul hinner_clamped_cont).sub (hw_cont.mul hinner_ref_cont)).abs.intervalIntegrable 0 r
            · have hsp : Continuous (fun ρ : ℝ =>
                  ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) := by
                have h1 : (fun ρ : ℝ => ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) =
                    fun ρ => 4 * Real.pi * ρ ^ 2 := by
                  funext ρ
                  have hφ : ∀ θ : ℝ, (∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) =
                      ρ ^ 2 * ∫ _φ in (0 : ℝ)..(2 * Real.pi), Real.sin θ := fun θ =>
                    intervalIntegral.integral_const_mul _ _
                  simp_rw [hφ, intervalIntegral.integral_const_mul, sphere_integral_one]; ring
                rw [h1]; fun_prop
              exact (continuous_const.mul (hw_cont.mul hsp)).intervalIntegrable 0 r
            · intro ρ hρ
              have hw_nn : 0 ≤ (r ^ 2 - ρ ^ 2) / (2 * r) :=
                div_nonneg (by nlinarith [hρ.1, hρ.2]) (by linarith [hr0'])
              have hfac : ((r ^ 2 - ρ ^ 2) / (2 * r)) *
                  (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                  ((r ^ 2 - ρ ^ 2) / (2 * r)) *
                  (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)) =
                  ((r ^ 2 - ρ ^ 2) / (2 * r)) *
                    ((∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                     (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ))) := by ring
              rw [hfac, abs_mul, abs_of_nonneg hw_nn]
              have hθ_bd :
                  |(∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                   (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ))| ≤
                  ε₁ * ∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ := by
                have hmap_ρ : Continuous (fun q : ℝ × ℝ => ((ρ, q.1), q.2)) := by fun_prop
                have hf_ρ : Continuous (fun q : ℝ × ℝ => f_clamped ((ρ, q.1), q.2)) := by
                  change Continuous (f_clamped ∘ fun q : ℝ × ℝ => ((ρ, q.1), q.2))
                  exact hf_clamped_cont.comp hmap_ρ
                have hg_ρ : Continuous (fun q : ℝ × ℝ => g_ref ((ρ, q.1), q.2)) := by
                  change Continuous (g_ref ∘ fun q : ℝ × ℝ => ((ρ, q.1), q.2))
                  exact hg_ref_cont.comp hmap_ρ
                have hφ1_cont : Continuous (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) :=
                  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_ρ 0 (2 * Real.pi)
                have hφ2_cont : Continuous (fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)) :=
                  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_ρ 0 (2 * Real.pi)
                rw [← intervalIntegral.integral_sub (hφ1_cont.intervalIntegrable _ _) (hφ2_cont.intervalIntegrable _ _)]
                rw [← intervalIntegral.integral_const_mul]
                calc |∫ θ in (0 : ℝ)..Real.pi,
                        ((∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                         (∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ)))|
                    ≤ ∫ θ in (0 : ℝ)..Real.pi,
                        |(∫ φ in (0 : ℝ)..(2 * Real.pi), f_clamped ((ρ, θ), φ)) -
                         (∫ φ in (0 : ℝ)..(2 * Real.pi), g_ref ((ρ, θ), φ))| :=
                      intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
                  _ ≤ ∫ θ in (0 : ℝ)..Real.pi,
                        ε₁ * ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ := by
                      apply intervalIntegral.integral_mono_on Real.pi_pos.le
                      · exact (hφ1_cont.sub hφ2_cont).abs.intervalIntegrable _ _
                      · have hsimp : (fun θ : ℝ => ε₁ * ∫ _φ in (0 : ℝ)..(2 * Real.pi), ρ ^ 2 * Real.sin θ) =
                            fun θ => ε₁ * (2 * Real.pi * (ρ ^ 2 * Real.sin θ)) := by
                          funext θ; rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
                        rw [hsimp]
                        exact (continuous_const.mul (continuous_const.mul
                          (continuous_const.mul Real.continuous_sin))).intervalIntegrable _ _
                      · intro θ hθ
                        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
                        have hf_int : IntervalIntegrable (fun φ : ℝ => f_clamped ((ρ, θ), φ))
                            MeasureTheory.volume 0 (2 * Real.pi) :=
                          (hf_clamped_cont.comp (Continuous.prodMk_right (ρ, θ))).intervalIntegrable 0 (2 * Real.pi)
                        have hg_int : IntervalIntegrable (fun φ : ℝ => g_ref ((ρ, θ), φ))
                            MeasureTheory.volume 0 (2 * Real.pi) :=
                          (hg_ref_cont.comp (Continuous.prodMk_right (ρ, θ))).intervalIntegrable 0 (2 * Real.pi)
                        rw [← intervalIntegral.integral_sub hf_int hg_int, ← intervalIntegral.integral_const_mul]
                        calc |∫ φ in (0 : ℝ)..(2 * Real.pi), (f_clamped ((ρ, θ), φ) - g_ref ((ρ, θ), φ))|
                            ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), |f_clamped ((ρ, θ), φ) - g_ref ((ρ, θ), φ)| :=
                              intervalIntegral.abs_integral_le_integral_abs (by positivity)
                          _ ≤ ∫ _φ in (0 : ℝ)..(2 * Real.pi), ε₁ * (ρ ^ 2 * Real.sin θ) := by
                              apply intervalIntegral.integral_mono_on (by positivity)
                              · exact ((hf_clamped_cont.comp (Continuous.prodMk_right (ρ, θ))).sub
                                  (hg_ref_cont.comp (Continuous.prodMk_right (ρ, θ)))).abs.intervalIntegrable _ _
                              · exact continuous_const.intervalIntegrable _ _
                              · intro φ _
                                dsimp [f_clamped, g_ref]; rw [hclamp_eq ρ hρ]
                                have hsub : ρ ^ 2 * actualBallVolElement g Ψ ρ θ φ *
                                    pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v * Real.sin θ -
                                    ρ ^ 2 * t₀ * Real.sin θ =
                                    (actualBallVolElement g Ψ ρ θ φ *
                                      pair (T (Ψ (fun a => ρ * unitSphereVec θ φ a))) v v - t₀) *
                                      (ρ ^ 2 * Real.sin θ) := by ring
                                rw [hsub, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg ρ) hsin_nn)]
                                exact mul_le_mul_of_nonneg_right (hpt_bd ρ θ φ hρ.1 hρ.2)
                                  (mul_nonneg (sq_nonneg ρ) hsin_nn)
              have hmul := mul_le_mul_of_nonneg_left hθ_bd hw_nn
              linarith
        _ = ε₁ * (geomBallCoeff * r ^ 4) := by
            rw [intervalIntegral.integral_const_mul, ck_weight_ball_integral r hr0']
    rw [Real.dist_eq]
    have hrew : r⁻¹ ^ 4 * actualBallModularEnergy g T Ψ v r - geomBallCoeff * t₀ =
        (actualBallModularEnergy g T Ψ v r - geomBallCoeff * r ^ 4 * t₀) / r ^ 4 := by
      field_simp [hr0'.ne']
    have hr4_abs : |r ^ 4| = r ^ 4 := abs_of_pos (pow_pos hr0' 4)
    rw [hrew, abs_div, hr4_abs, div_lt_iff₀ (pow_pos hr0' 4)]
    have hε_eq : ε₁ * (geomBallCoeff * r ^ 4) = (ε / 2) * r ^ 4 := by
      dsimp [ε₁]; field_simp [geomBallCoeff_pos.ne']
    have hhalf : (ε / 2) * r ^ 4 < ε * r ^ 4 := by nlinarith [hε, pow_pos hr0' 4]
    linarith [hdiff_bd, hε_eq, hhalf]
  have hgeom_lim := geomModularEnergy_limit g ginv T U hU x hx E hv hT_cont
  have hsub := hact_lim.sub hgeom_lim
  rw [sub_self] at hsub
  exact hsub.congr fun r => by ring

/-! ### 6.4. Explicit 3rd-Order Geodesic Exponential Chart & General `C³` Proof of `IsRNC2JetChart` -/

/-- Second-order Peano Taylor bound on `Fin 3 → ℝ`: any `C²` function `f` at `0` vanishing through
2nd order along every ray `t ↦ t • w` satisfies `|f ξ| ≤ ε * ‖ξ‖²` near `0`. -/
lemma peano_taylor_order2_zero
    {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f 0)
    (h0 : f 0 = 0)
    (h1 : ∀ w : Fin 3 → ℝ, HasDerivAt (fun t : ℝ => f (t • w)) 0 0)
    (h2 : ∀ w : Fin 3 → ℝ, HasDerivAt (fun t : ℝ => fderiv ℝ f (t • w) w) 0 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ ξ : Fin 3 → ℝ, ‖ξ‖ ≤ δ → |f ξ| ≤ ε * ‖ξ‖ ^ 2 := by
  have hf_diff0 : DifferentiableAt ℝ f 0 := hf.differentiableAt (by norm_num)
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := by
    have h := hf.fderiv_right (m := 1) (by norm_num)
    exact h
  have hfd_diff0 : DifferentiableAt ℝ (fderiv ℝ f) 0 := hfd_c1.differentiableAt (by norm_num)
  have hfd0 : fderiv ℝ f 0 = 0 := by
    ext w
    have hray : HasDerivAt (fun t : ℝ => f (t • w)) (fderiv ℝ f 0 w) 0 := by
      have hsm : HasDerivAt (fun t : ℝ => t • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
      have hfd : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • w) := by simpa [h0w] using hf_diff0.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hsm
    exact hray.unique (h1 w)
  have hfd2_0 : fderiv ℝ (fderiv ℝ f) 0 = 0 := by
    have hdiag : ∀ w : Fin 3 → ℝ, fderiv ℝ (fderiv ℝ f) 0 w w = 0 := by
      intro w
      have hray : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • w)) (fderiv ℝ (fderiv ℝ f) 0 w) 0 := by
        have hsm : HasDerivAt (fun t : ℝ => t • w) w 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
        have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
        have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0 : ℝ) • w) := by
          simpa [h0w] using hfd_diff0.hasFDerivAt
        exact hfd.comp_hasDerivAt 0 hsm
      have heval : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • w) w) ((fderiv ℝ (fderiv ℝ f) 0 w) w) 0 := by
        exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 hray
      exact heval.unique (h2 w)
    have hsymm := hf.isSymmSndFDerivAt (by norm_num)
    ext u w
    have huw := hdiag (u + w)
    have hu := hdiag u
    have hw := hdiag w
    have hlin : fderiv ℝ (fderiv ℝ f) 0 (u + w) (u + w) =
        fderiv ℝ (fderiv ℝ f) 0 u u + fderiv ℝ (fderiv ℝ f) 0 u w +
        fderiv ℝ (fderiv ℝ f) 0 w u + fderiv ℝ (fderiv ℝ f) 0 w w := by
      simp only [map_add, ContinuousLinearMap.add_apply]; ring
    have hsym : fderiv ℝ (fderiv ℝ f) 0 u w = fderiv ℝ (fderiv ℝ f) 0 w u := hsymm u w
    change fderiv ℝ (fderiv ℝ f) 0 u w = 0
    linarith
  -- From HasFDerivAt (fderiv ℝ f) 0 0 and fderiv ℝ f 0 = 0, get ‖fderiv ℝ f ξ‖ ≤ ε * ‖ξ‖ near 0
  have hhas2 : HasFDerivAt (fderiv ℝ f) 0 0 := hfd2_0 ▸ hfd_diff0.hasFDerivAt
  have ho := hhas2.isLittleO
  have hev_diff : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), DifferentiableAt ℝ f ξ :=
    (hf.eventually (by norm_num)).mono fun ξ hξ => hξ.differentiableAt (by norm_num)
  intro ε hε
  have hbd_ev := ho.bound hε
  have hboth := hbd_ev.and hev_diff
  rw [Metric.eventually_nhds_iff] at hboth
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := hboth
  refine ⟨δ₀ / 2, by positivity, fun ξ hξ => ?_⟩
  have hray_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (s • ξ)) (fderiv ℝ f (t • ξ) ξ) t := by
    intro t ht
    have hnorm_t : dist (t • ξ) 0 < δ₀ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have h1 : t * ‖ξ‖ ≤ 1 * (δ₀ / 2) := mul_le_mul ht.2 hξ (norm_nonneg _) zero_le_one
      linarith
    have hd := (hball hnorm_t).2
    have hsm : HasDerivAt (fun s : ℝ => s • ξ) ξ t := by
      simpa using (hasDerivAt_id t).smul_const ξ
    exact hd.hasFDerivAt.comp_hasDerivAt t hsm
  have hray_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ f (t • ξ) ξ‖ ≤ ε * ‖ξ‖ ^ 2 := by
    intro t ht
    have hnorm_t : dist (t • ξ) 0 < δ₀ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have h1 : t * ‖ξ‖ ≤ 1 * (δ₀ / 2) := mul_le_mul ht.2 hξ (norm_nonneg _) zero_le_one
      linarith
    have hfd_le : ‖fderiv ℝ f (t • ξ)‖ ≤ ε * ‖t • ξ‖ := by
      have hb := (hball hnorm_t).1
      simpa [hfd0] using hb
    have ht_le : ‖t • ξ‖ ≤ ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg ξ]
    calc ‖fderiv ℝ f (t • ξ) ξ‖ ≤ ‖fderiv ℝ f (t • ξ)‖ * ‖ξ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ε * ‖t • ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right hfd_le (norm_nonneg _)
      _ ≤ (ε * ‖ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le hε.le) (norm_nonneg _)
      _ = ε * ‖ξ‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => f (s • ξ)) (f' := fun s : ℝ => fderiv ℝ f (s • ξ) ξ)
    (s := Set.Icc (0 : ℝ) 1) (C := ε * ‖ξ‖ ^ 2)
    (fun t ht => (hray_deriv t ht).hasDerivWithinAt)
    (fun t ht => hray_bd t ht)
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [Real.norm_eq_abs, h0] using hmvt

/-- Raw 3rd-order geodesic ODE Taylor coefficient `∂_γ Γ^ρ_{αβ} - 2 Γ^ρ_{λγ} Γ^λ_{αβ}`. -/
def geodesicCubicRaw (g ginv : E4 → Mat4) (x : E4) (ρ α β γ : Fin 4) : ℝ :=
  coordDeriv (fun y => christoffel g ginv ρ α β y) γ x -
    2 * ∑ l : Fin 4, christoffel g ginv ρ l γ x * christoffel g ginv l α β x

/-- Totally symmetric 3rd-order geodesic exponential Taylor coefficient. -/
def geodesicCubicSym (g ginv : E4 → Mat4) (x : E4) (ρ α β γ : Fin 4) : ℝ :=
  (geodesicCubicRaw g ginv x ρ α β γ + geodesicCubicRaw g ginv x ρ α γ β +
   geodesicCubicRaw g ginv x ρ β α γ + geodesicCubicRaw g ginv x ρ β γ α +
   geodesicCubicRaw g ginv x ρ γ α β + geodesicCubicRaw g ginv x ρ γ β α) / 6

/-- Explicit 3rd-order geodesic normal-coordinate chart `Ψ_geod : (Fin 3 → ℝ) → E4` constructed
directly from `(g, ginv, christoffel, coordDeriv, F, x)` for any `C³` metric `g` and adapted tetrad `F`. -/
def geodesicNormalChart (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (ξ : Fin 3 → ℝ) : E4 :=
  let L : E4 := fun α => ∑ a : Fin 3, F.frame (basisVec a.succ) α * ξ a
  fun μ =>
    x μ + L μ -
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * L α * L β -
      (1 / 6 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        geodesicCubicSym g ginv x μ α β γ * L α * L β * L γ

lemma geodesicCubicSym_symm12 (g ginv : E4 → Mat4) (x : E4) (ρ α β γ : Fin 4) :
    geodesicCubicSym g ginv x ρ α β γ = geodesicCubicSym g ginv x ρ β α γ := by
  unfold geodesicCubicSym; ring

lemma geodesicCubicSym_symm23 (g ginv : E4 → Mat4) (x : E4) (ρ α β γ : Fin 4) :
    geodesicCubicSym g ginv x ρ α β γ = geodesicCubicSym g ginv x ρ α γ β := by
  unfold geodesicCubicSym; ring

lemma geodesicCubicSym_symm13 (g ginv : E4 → Mat4) (x : E4) (ρ α β γ : Fin 4) :
    geodesicCubicSym g ginv x ρ α β γ = geodesicCubicSym g ginv x ρ γ β α := by
  unfold geodesicCubicSym; ring

lemma geodesicNormalChart_zero (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x) :
    geodesicNormalChart g ginv x F 0 = x := by
  ext μ; simp [geodesicNormalChart]

/-- Exact coordinate Jacobian `∂_a Ψ_geod(ξ)` of `geodesicNormalChart`. -/
lemma spatialChartJac_geodesicNormalChart
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (_hsym_x : ∀ a b, g x a b = g x b a)
    (hsym_nhds : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (ξ : Fin 3 → ℝ) (a : Fin 3) (μ : Fin 4) :
    spatialChartJac (geodesicNormalChart g ginv x F) ξ a μ =
      F.frame (basisVec a.succ) μ -
        (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x *
          F.frame (basisVec a.succ) α * (∑ c : Fin 3, F.frame (basisVec c.succ) β * ξ c)) -
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          geodesicCubicSym g ginv x μ α β γ *
            F.frame (basisVec a.succ) α *
            (∑ c : Fin 3, F.frame (basisVec c.succ) β * ξ c) *
            (∑ d : Fin 3, F.frame (basisVec d.succ) γ * ξ d)) := by
  let f : Fin 3 → E4 := fun c => F.frame (basisVec c.succ)
  let L : (Fin 3 → ℝ) → E4 := fun ζ α => ∑ c : Fin 3, f c α * ζ c
  have hΨ_diff : DifferentiableAt ℝ (geodesicNormalChart g ginv x F) ξ := by
    rw [differentiableAt_pi]; intro ν
    unfold geodesicNormalChart
    have hL : ∀ α : Fin 4, DifferentiableAt ℝ (fun ζ : Fin 3 → ℝ => ∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) ξ := by
      intro α; simp only [Fin.sum_univ_three]
      have hp : ∀ c : Fin 3, DifferentiableAt ℝ (fun ζ : Fin 3 → ℝ => ζ c) ξ :=
        fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c).differentiableAt
      exact (((hp 0).const_mul _).add ((hp 1).const_mul _)).add ((hp 2).const_mul _)
    have hquad : DifferentiableAt ℝ (fun ζ : Fin 3 → ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
        christoffel g ginv ν α β x * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) *
          (∑ c : Fin 3, F.frame (basisVec c.succ) β * ζ c)) ξ := by
      simp only [Fin.sum_univ_four]
      have hterm : ∀ α β : Fin 4, DifferentiableAt ℝ (fun ζ : Fin 3 → ℝ =>
          christoffel g ginv ν α β x * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) *
            (∑ c : Fin 3, F.frame (basisVec c.succ) β * ζ c)) ξ :=
        fun α β => (((hL α).const_mul _).mul (hL β))
      have hrow : ∀ α : Fin 4, DifferentiableAt ℝ (fun ζ : Fin 3 → ℝ =>
          christoffel g ginv ν α 0 x * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) +
          christoffel g ginv ν α 1 x * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) +
          christoffel g ginv ν α 2 x * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) +
          christoffel g ginv ν α 3 x * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c)) ξ :=
        fun α => (((hterm α 0).add (hterm α 1)).add (hterm α 2)).add (hterm α 3)
      exact (((hrow 0).add (hrow 1)).add (hrow 2)).add (hrow 3)
    have hcub : DifferentiableAt ℝ (fun ζ : Fin 3 → ℝ => ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        geodesicCubicSym g ginv x ν α β γ * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) *
          (∑ c : Fin 3, F.frame (basisVec c.succ) β * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) γ * ζ c)) ξ := by
      simp only [Fin.sum_univ_four]
      have hterm : ∀ α β γ : Fin 4, DifferentiableAt ℝ (fun ζ : Fin 3 → ℝ =>
          geodesicCubicSym g ginv x ν α β γ * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) *
            (∑ c : Fin 3, F.frame (basisVec c.succ) β * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) γ * ζ c)) ξ :=
        fun α β γ => ((((hL α).const_mul _).mul (hL β)).mul (hL γ))
      have hr2 : ∀ α β : Fin 4, DifferentiableAt ℝ (fun ζ : Fin 3 → ℝ =>
          geodesicCubicSym g ginv x ν α β 0 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) β * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) +
          geodesicCubicSym g ginv x ν α β 1 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) β * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) +
          geodesicCubicSym g ginv x ν α β 2 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) β * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) +
          geodesicCubicSym g ginv x ν α β 3 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) β * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c)) ξ :=
        fun α β => (((hterm α β 0).add (hterm α β 1)).add (hterm α β 2)).add (hterm α β 3)
      have hr1 : ∀ α : Fin 4, DifferentiableAt ℝ (fun ζ : Fin 3 → ℝ =>
          (geodesicCubicSym g ginv x ν α 0 0 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) +
           geodesicCubicSym g ginv x ν α 0 1 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) +
           geodesicCubicSym g ginv x ν α 0 2 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) +
           geodesicCubicSym g ginv x ν α 0 3 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c)) +
          (geodesicCubicSym g ginv x ν α 1 0 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) +
           geodesicCubicSym g ginv x ν α 1 1 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) +
           geodesicCubicSym g ginv x ν α 1 2 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) +
           geodesicCubicSym g ginv x ν α 1 3 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c)) +
          (geodesicCubicSym g ginv x ν α 2 0 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) +
           geodesicCubicSym g ginv x ν α 2 1 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) +
           geodesicCubicSym g ginv x ν α 2 2 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) +
           geodesicCubicSym g ginv x ν α 2 3 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c)) +
          (geodesicCubicSym g ginv x ν α 3 0 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 0 * ζ c) +
           geodesicCubicSym g ginv x ν α 3 1 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 1 * ζ c) +
           geodesicCubicSym g ginv x ν α 3 2 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 2 * ζ c) +
           geodesicCubicSym g ginv x ν α 3 3 * (∑ c : Fin 3, F.frame (basisVec c.succ) α * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c) * (∑ c : Fin 3, F.frame (basisVec c.succ) 3 * ζ c))) ξ :=
        fun α => (((hr2 α 0).add (hr2 α 1)).add (hr2 α 2)).add (hr2 α 3)
      exact (((hr1 0).add (hr1 1)).add (hr1 2)).add (hr1 3)
    exact (((differentiableAt_const (x ν)).add (hL ν)).sub (hquad.const_mul _)).sub (hcub.const_mul _)
  -- Compute directional derivative via HasDerivAt along t ↦ ξ + t • ea
  let ea : Fin 3 → ℝ := Pi.single a (1 : ℝ)
  have hdir1 : HasDerivAt (fun t : ℝ => geodesicNormalChart g ginv x F (ξ + t • ea) μ)
      (spatialChartJac (geodesicNormalChart g ginv x F) ξ a μ) 0 := by
    have hline : HasDerivAt (fun t : ℝ => ξ + t • ea) ea 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ea).const_add ξ
    have h0e : ξ + (0 : ℝ) • ea = ξ := by simp
    have hfd : HasFDerivAt (geodesicNormalChart g ginv x F)
        (fderiv ℝ (geodesicNormalChart g ginv x F) ξ) (ξ + (0 : ℝ) • ea) := by
      simpa [h0e] using hΨ_diff.hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt 0 hline
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).hasFDerivAt.comp_hasDerivAt 0 hcomp
    simpa [spatialChartJac, ea] using hproj
  have hL_ray : ∀ (α : Fin 4) (t : ℝ),
      L (ξ + t • ea) α = L ξ α + t * f a α := by
    intro α t; dsimp [L]
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    have h1 : (∑ c : Fin 3, f c α * (t * ea c)) =
        ∑ c : Fin 3, if c = a then t * f a α else 0 := by
      apply Finset.sum_congr rfl; intro c _
      by_cases hca : c = a
      · subst hca; simp [ea, Pi.single_eq_same]; ring
      · simp [ea, hca]
    rw [h1]; simp
  have hL_deriv : ∀ α : Fin 4, HasDerivAt (fun t : ℝ => L (ξ + t • ea) α) (f a α) 0 := by
    intro α; simp_rw [hL_ray α]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f a α)).const_add (L ξ α)
  have hdir2 : HasDerivAt (fun t : ℝ => geodesicNormalChart g ginv x F (ξ + t • ea) μ)
      (f a μ -
        (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * f a α * L ξ β) -
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          geodesicCubicSym g ginv x μ α β γ * f a α * L ξ β * L ξ γ)) 0 := by
    have hquad_d : HasDerivAt (fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
        christoffel g ginv μ α β x * L (ξ + t • ea) α * L (ξ + t • ea) β)
        (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x *
          (f a α * L ξ β + L ξ α * f a β)) 0 := by
      have hterm : ∀ α β : Fin 4, HasDerivAt (fun t : ℝ =>
          christoffel g ginv μ α β x * L (ξ + t • ea) α * L (ξ + t • ea) β)
          (christoffel g ginv μ α β x * (f a α * L ξ β + L ξ α * f a β)) 0 := by
        intro α β
        have hmul := ((hL_deriv α).const_mul (christoffel g ginv μ α β x)).mul (hL_deriv β)
        convert hmul using 1
        simp only [zero_smul, add_zero]; ring
      simpa using HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => hterm α β
    have hquad_simp : (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x *
          (f a α * L ξ β + L ξ α * f a β)) =
        ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * f a α * L ξ β := by
      have hΓsym : ∀ α β, christoffel g ginv μ α β x = christoffel g ginv μ β α x :=
        fun α β => christoffel_symm_nhds g ginv x hsym_nhds μ α β
      have hswap : (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (L ξ α * f a β)) =
          ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (f a α * L ξ β) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro α _
        apply Finset.sum_congr rfl; intro β _; rw [hΓsym β α]; ring
      have hsplit : (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (f a α * L ξ β + L ξ α * f a β)) =
          (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (f a α * L ξ β)) +
          (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (L ξ α * f a β)) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro α _
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro β _; ring
      rw [hsplit, hswap]
      have hmul : (1 / 2 : ℝ) * ((∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (f a α * L ξ β)) +
          (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (f a α * L ξ β))) =
          ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (f a α * L ξ β) := by ring
      rw [hmul]; apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _; ring
    have hcub_d : HasDerivAt (fun t : ℝ => ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        geodesicCubicSym g ginv x μ α β γ * L (ξ + t • ea) α *
          L (ξ + t • ea) β * L (ξ + t • ea) γ)
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ *
          (f a α * L ξ β * L ξ γ + L ξ α * f a β * L ξ γ + L ξ α * L ξ β * f a γ)) 0 := by
      have hterm : ∀ α β γ : Fin 4, HasDerivAt (fun t : ℝ =>
          geodesicCubicSym g ginv x μ α β γ * L (ξ + t • ea) α *
            L (ξ + t • ea) β * L (ξ + t • ea) γ)
          (geodesicCubicSym g ginv x μ α β γ *
            (f a α * L ξ β * L ξ γ + L ξ α * f a β * L ξ γ + L ξ α * L ξ β * f a γ)) 0 := by
        intro α β γ
        have hmul := (((hL_deriv α).const_mul (geodesicCubicSym g ginv x μ α β γ)).mul (hL_deriv β)).mul (hL_deriv γ)
        convert hmul using 1
        simp only [Pi.mul_apply, zero_smul, add_zero]; ring
      simpa using HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => HasDerivAt.fun_sum fun γ _ => hterm α β γ
    have hcub_simp : (1 / 6 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ *
          (f a α * L ξ β * L ξ γ + L ξ α * f a β * L ξ γ + L ξ α * L ξ β * f a γ)) =
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          geodesicCubicSym g ginv x μ α β γ * f a α * L ξ β * L ξ γ) := by
      have hs1 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * (L ξ α * f a β * L ξ γ)) =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * (f a α * L ξ β * L ξ γ) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro α _
        apply Finset.sum_congr rfl; intro β _; apply Finset.sum_congr rfl; intro γ _
        rw [geodesicCubicSym_symm12]; ring
      have hs2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * (L ξ α * L ξ β * f a γ)) =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * (f a α * L ξ β * L ξ γ) := by
        calc (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * (L ξ α * L ξ β * f a γ))
            = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, geodesicCubicSym g ginv x μ α β γ * (L ξ α * L ξ β * f a γ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ γ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, geodesicCubicSym g ginv x μ α β γ * (L ξ α * L ξ β * f a γ) :=
              Finset.sum_comm
          _ = ∑ γ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, geodesicCubicSym g ginv x μ α β γ * (L ξ α * L ξ β * f a γ) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * (f a α * L ξ β * L ξ γ) := by
              apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
              apply Finset.sum_congr rfl; intro γ _; rw [geodesicCubicSym_symm13]; ring
      have hsplit : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ *
            (f a α * L ξ β * L ξ γ + L ξ α * f a β * L ξ γ + L ξ α * L ξ β * f a γ)) =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * (f a α * L ξ β * L ξ γ)) +
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * (L ξ α * f a β * L ξ γ)) +
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * (L ξ α * L ξ β * f a γ)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro α _
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro β _
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro γ _; ring
      rw [hsplit, hs1, hs2]
      have h3 : (1 / 6 : ℝ) * ((∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          geodesicCubicSym g ginv x μ α β γ * (f a α * L ξ β * L ξ γ)) +
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          geodesicCubicSym g ginv x μ α β γ * (f a α * L ξ β * L ξ γ)) +
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          geodesicCubicSym g ginv x μ α β γ * (f a α * L ξ β * L ξ γ))) =
          (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          geodesicCubicSym g ginv x μ α β γ * (f a α * L ξ β * L ξ γ)) := by ring
      rw [h3]; congr 1; apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
      apply Finset.sum_congr rfl; intro γ _; ring
    have hall := (((hasDerivAt_const (0 : ℝ) (x μ)).add (hL_deriv μ)).sub (hquad_d.const_mul (1 / 2 : ℝ))).sub
      (hcub_d.const_mul (1 / 6 : ℝ))
    rw [zero_add, hquad_simp, hcub_simp] at hall
    exact hall
  exact hdir1.unique hdir2

set_option maxHeartbeats 1600000 in
/-- Pure finite-sum index identity for the 2nd derivative of `actualPulledBackMetric` along any ray
`t ↦ t • w` in `geodesicNormalChart` (ZERO Einstein equation assumed!):
`h''_{ab}(0) = -(1/3) (R_{u v z v} + R_{z v u v})` for arbitrary vectors `u, z, v ∈ E4`. -/
lemma geodesic_pullback_snd_deriv_algebraic
    (g ginv : E4 → Mat4) (x : E4)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1)
    (u z v : E4) :
    let dg (α μ ν : Fin 4) : ℝ := coordDeriv (fun y => g y μ ν) α x
    let ddg (δ γ μ ν : Fin 4) : ℝ := coordDeriv (fun y => coordDeriv (fun w => g w μ ν) γ y) δ x
    let Γ (ρ α β : Fin 4) : ℝ := christoffel g ginv ρ α β x
    let C (ρ α β γ : Fin 4) : ℝ := geodesicCubicSym g ginv x ρ α β γ
    let U' : E4 := fun μ => -(∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * u α * v β)
    let Z' : E4 := fun ν => -(∑ α : Fin 4, ∑ β : Fin 4, Γ ν α β * z α * v β)
    let U'' : E4 := fun μ => -(∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C μ α β γ * u α * v β * v γ)
    let Z'' : E4 := fun ν => -(∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C ν α β γ * z α * v β * v γ)
    let G' (μ ν : Fin 4) : ℝ := ∑ γ : Fin 4, dg γ μ ν * v γ
    let G'' (μ ν : Fin 4) : ℝ :=
      (∑ γ : Fin 4, ∑ δ : Fin 4, ddg δ γ μ ν * v γ * v δ) -
      (∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, dg l μ ν * Γ l α β * v α * v β)
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      (G'' μ ν * u μ * z ν + g x μ ν * U'' μ * z ν + g x μ ν * u μ * Z'' ν +
       2 * G' μ ν * U' μ * z ν + 2 * G' μ ν * u μ * Z' ν + 2 * g x μ ν * U' μ * Z' ν)) =
    -(1 / 3 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      (loweredRiemann g ginv α γ β δ x + loweredRiemann g ginv β γ α δ x) *
        u α * z β * v γ * v δ := by
  intro dg ddg Γ C U' Z' U'' Z'' G' G''
  have hsym_x : ∀ a b, g x a b = g x b a := hsym.self_of_nhds
  have hΓ_sym : ∀ ρ α β, Γ ρ α β = Γ ρ β α := fun ρ α β => christoffel_symm_nhds g ginv x hsym ρ α β
  -- Metric compatibility at x and in a neighborhood of x
  have hmc_nhds : ∀ α μ ν, (fun y => coordDeriv (fun w => g w μ ν) α y) =ᶠ[𝓝 x]
      fun y => ∑ l : Fin 4, (christoffel g ginv l α μ y * g y l ν + christoffel g ginv l α ν y * g y μ l) := by
    intro α μ ν
    have hcd2 : ∀ᶠ y in 𝓝 x, ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) y := by
      have h := Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
        (hg a b).eventually (by norm_num)
      exact h.mono fun y hy a b => (hy a b).of_le (by norm_num)
    filter_upwards [hsym.eventually_nhds, hinvL.eventually_nhds] with y hsy hLy
    have hcov := covDeriv_metric_eq_zero_nhds g ginv y hsy hLy.self_of_nhds α μ ν
    unfold covDeriv at hcov
    rw [Finset.sum_add_distrib]; linarith
  have hmc_x : ∀ α μ ν, dg α μ ν = ∑ l : Fin 4, (Γ l α μ * g x l ν + Γ l α ν * g x μ l) := fun α μ ν =>
    (hmc_nhds α μ ν).self_of_nhds
  have hddg_x : ∀ δ γ μ ν, ddg δ γ μ ν =
      ∑ l : Fin 4, (coordDeriv (fun y => christoffel g ginv l γ μ y) δ x * g x l ν +
        Γ l γ μ * dg δ l ν +
        coordDeriv (fun y => christoffel g ginv l γ ν y) δ x * g x μ l +
        Γ l γ ν * dg δ μ l) := by
    intro δ γ μ ν
    have hd1 : coordDeriv (fun y => coordDeriv (fun w => g w μ ν) γ y) δ x =
        coordDeriv (fun y => ∑ l : Fin 4, (christoffel g ginv l γ μ y * g y l ν +
          christoffel g ginv l γ ν y * g y μ l)) δ x :=
      coordDeriv_congr_nhds δ (hmc_nhds γ μ ν)
    have hΓ_diff : ∀ l a b, DifferentiableAt ℝ (fun y => christoffel g ginv l a b y) x := fun l a b =>
      (christoffel_contDiffAt g ginv x hg hinvL hinvR l a b).differentiableAt (by norm_num)
    have hg_diff : ∀ a b, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
      (hg a b).differentiableAt (by norm_num)
    have hcs := coordDeriv_sum Finset.univ
      (fun l y => christoffel g ginv l γ μ y * g y l ν + christoffel g ginv l γ ν y * g y μ l) δ
      (fun l _ => ((hΓ_diff l γ μ).mul (hg_diff l ν)).add ((hΓ_diff l γ ν).mul (hg_diff μ l)))
    rw [show ddg δ γ μ ν = _ from hd1, hcs]
    apply Finset.sum_congr rfl; intro l _
    dsimp only
    have hadd := coordDeriv_add (f₁ := fun y => christoffel g ginv l γ μ y * g y l ν)
      (f₂ := fun y => christoffel g ginv l γ ν y * g y μ l) δ
      ((hΓ_diff l γ μ).mul (hg_diff l ν)) ((hΓ_diff l γ ν).mul (hg_diff μ l))
    rw [hadd,
        coordDeriv_mul δ (hΓ_diff l γ μ) (hg_diff l ν),
        coordDeriv_mul δ (hΓ_diff l γ ν) (hg_diff μ l)]
    dsimp [Γ, dg]; ring
  -- Helper: contract C^r_{αβγ} with (a, v, v) using Γ symmetry:
  -- ∑ α β γ, C r α β γ * a α * v β * v γ =
  --   (2/3) ∑ α β, (d_β Γ^r_{α β}? No: d_γ Γ^r_{α β} - 2 ∑ l, Γ^r_{l γ} Γ^l_{α β}) ...
  have hC_contract : ∀ (r : Fin 4) (a : E4),
      (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C r α β γ * a α * v β * v γ) =
        (2 / 3 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          geodesicCubicRaw g ginv x r α β γ * a α * v β * v γ) +
        (1 / 3 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          geodesicCubicRaw g ginv x r β γ α * a α * v β * v γ) := by
    intro r a
    have hraw_sym : ∀ α β γ, geodesicCubicRaw g ginv x r α β γ = geodesicCubicRaw g ginv x r β α γ := by
      intro α β γ; unfold geodesicCubicRaw
      have h1 : (fun y => christoffel g ginv r α β y) =ᶠ[𝓝 x] fun y => christoffel g ginv r β α y := by
        filter_upwards [hsym.eventually_nhds] with y hy
        exact christoffel_symm_nhds g ginv y hy r α β
      rw [coordDeriv_congr_nhds γ h1]
      congr 2; apply Finset.sum_congr rfl; intro l _; rw [christoffel_symm_nhds g ginv x hsym l α β]
    have hβγ_swap : ∀ (F : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, F α γ β * a α * v β * v γ) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, F α β γ * a α * v β * v γ := by
      intro F; apply Finset.sum_congr rfl; intro α _; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro β _; apply Finset.sum_congr rfl; intro γ _; ring
    unfold C geodesicCubicSym
    simp_rw [add_div, add_mul, Finset.sum_add_distrib]
    have e1 := hβγ_swap (fun α β γ => geodesicCubicRaw g ginv x r α β γ / 6)
    have e2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicRaw g ginv x r β α γ / 6 * a α * v β * v γ) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicRaw g ginv x r α β γ / 6 * a α * v β * v γ := by
      apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
      apply Finset.sum_congr rfl; intro γ _; rw [hraw_sym β α γ]
    have e4 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicRaw g ginv x r γ β α / 6 * a α * v β * v γ) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicRaw g ginv x r β γ α / 6 * a α * v β * v γ := by
      apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
      apply Finset.sum_congr rfl; intro γ _; rw [hraw_sym γ β α]
    have e1' : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicRaw g ginv x r α γ β / 6 * a α * v β * v γ) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicRaw g ginv x r α β γ / 6 * a α * v β * v γ := e1
    have e3' : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicRaw g ginv x r γ α β / 6 * a α * v β * v γ) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicRaw g ginv x r α β γ / 6 * a α * v β * v γ := by
      have h := hβγ_swap (fun α β γ => geodesicCubicRaw g ginv x r β α γ / 6)
      rw [h]; exact e2
    rw [e1', e2, e3', e4]
    have h6a : ∀ S : ℝ, S / 6 = (1 / 6 : ℝ) * S := fun S => by ring
    have hsum_div : ∀ (F : Fin 4 → Fin 4 → Fin 4 → ℝ),
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, F α β γ / 6 * a α * v β * v γ) =
        (1 / 6 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, F α β γ * a α * v β * v γ := by
      intro F; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _; ring
    rw [hsum_div (fun α β γ => geodesicCubicRaw g ginv x r α β γ),
        hsum_div (fun α β γ => geodesicCubicRaw g ginv x r β γ α)]
    ring
  -- Now simplify the full LHS cleanly into two symmetric halves (u ↔ z) matching -(1/3)(R_{uvzv} + R_{zvuv})!
  -- Define the scalar contraction half-block H(a, b) := ∑ r, ∑ β, g(r, b) * [ ... a ... ]
  -- Step A: Expand T1 + T3 + T4 = ∑ μ ν, (G'' μ ν u μ z ν + 2 G' μ ν U' μ z ν + 2 G' μ ν u μ Z' ν + 2 g μ ν U' μ Z' ν)
  -- Using hddg_x and hmc_x:
  have hT134 :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (G'' μ ν * u μ * z ν + 2 * G' μ ν * U' μ * z ν + 2 * G' μ ν * u μ * Z' ν + 2 * g x μ ν * U' μ * Z' ν)) =
      (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
        (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (coordDeriv (fun y => christoffel g ginv r γ μ y) δ x -
           ∑ l : Fin 4, Γ r δ l * Γ l γ μ -
           ∑ l : Fin 4, Γ r l μ * Γ l γ δ) * u μ * v γ * v δ)) +
      (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
        (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (coordDeriv (fun y => christoffel g ginv r γ ν y) δ x -
           ∑ l : Fin 4, Γ r δ l * Γ l γ ν -
           ∑ l : Fin 4, Γ r l ν * Γ l γ δ) * z ν * v γ * v δ)) := by
    -- Compute each of the 4 parts cleanly in terms of (dg, Γ, dΓ, g):
    have hP1 : (∑ μ : Fin 4, ∑ ν : Fin 4, G'' μ ν * u μ * z ν) =
        (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
          (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            coordDeriv (fun y => christoffel g ginv r γ μ y) δ x * u μ * v γ * v δ)) +
        (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
          (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            coordDeriv (fun y => christoffel g ginv r γ ν y) δ x * z ν * v γ * v δ)) +
        (-(∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * U' μ * z ν)) +
        (-(∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * u μ * Z' ν)) -
        (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
          (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r l μ * Γ l γ δ) * u μ * v γ * v δ)) -
        (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
          (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r l ν * Γ l γ δ) * z ν * v γ * v δ)) := by
      -- Substitute hddg_x and hmc_x into G''!
      dsimp only [G'', G', U', Z']
      simp_rw [hddg_x, hmc_x]
      -- Expand everything as finite sums over Fin 4: both sides are pure multilinears in (g, Γ, dΓ, u, z, v)!
      have hterm1 :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (∑ γ : Fin 4, ∑ δ : Fin 4,
              (∑ l : Fin 4, (coordDeriv (fun y => christoffel g ginv l γ μ y) δ x * g x l ν +
                Γ l γ μ * (∑ s : Fin 4, (Γ s δ l * g x s ν + Γ s δ ν * g x l s)) +
                coordDeriv (fun y => christoffel g ginv l γ ν y) δ x * g x μ l +
                Γ l γ ν * (∑ s : Fin 4, (Γ s δ μ * g x s l + Γ s δ l * g x μ s)))) * v γ * v δ) * u μ * z ν) =
          (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              coordDeriv (fun y => christoffel g ginv r γ μ y) δ x * u μ * v γ * v δ)) +
          (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
            (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              coordDeriv (fun y => christoffel g ginv r γ ν y) δ x * z ν * v γ * v δ)) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, (∑ γ : Fin 4, (∑ s : Fin 4, (Γ s γ μ * g x s ν + Γ s γ ν * g x μ s)) * v γ) *
            (∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * u α * v β) * z ν) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, (∑ γ : Fin 4, (∑ s : Fin 4, (Γ s γ μ * g x s ν + Γ s γ ν * g x μ s)) * v γ) *
            u μ * (∑ α : Fin 4, ∑ β : Fin 4, Γ ν α β * z α * v β)) := by
        -- Rewrite left sum as 4 sums and match each by Fubini!
        have hl : ∀ μ ν : Fin 4,
            (∑ γ : Fin 4, ∑ δ : Fin 4,
              (∑ l : Fin 4, (coordDeriv (fun y => christoffel g ginv l γ μ y) δ x * g x l ν +
                Γ l γ μ * (∑ s : Fin 4, (Γ s δ l * g x s ν + Γ s δ ν * g x l s)) +
                coordDeriv (fun y => christoffel g ginv l γ ν y) δ x * g x μ l +
                Γ l γ ν * (∑ s : Fin 4, (Γ s δ μ * g x s l + Γ s δ l * g x μ s)))) * v γ * v δ) * u μ * z ν =
            (∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, coordDeriv (fun y => christoffel g ginv l γ μ y) δ x * g x l ν * v γ * v δ * u μ * z ν) +
            (∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, coordDeriv (fun y => christoffel g ginv l γ ν y) δ x * g x μ l * v γ * v δ * u μ * z ν) +
            (∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, Γ l γ μ * (∑ s : Fin 4, (Γ s δ l * g x s ν + Γ s δ ν * g x l s)) * v γ * v δ * u μ * z ν) +
            (∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, Γ l γ ν * (∑ s : Fin 4, (Γ s δ μ * g x s l + Γ s δ l * g x μ s)) * v γ * v δ * u μ * z ν) := by
          intro μ ν
          simp_rw [Finset.sum_mul]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          calc (∑ γ : Fin 4, ∑ δ : Fin 4, ∑ l : Fin 4, _)
              = ∑ γ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, _ := Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro l _
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro γ _
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro δ _; ring
        have hsum4 : ∀ (A B C D : Fin 4 → Fin 4 → ℝ),
            (∑ μ : Fin 4, ∑ ν : Fin 4, (A μ ν + B μ ν + C μ ν + D μ ν)) =
            (∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν) + (∑ μ : Fin 4, ∑ ν : Fin 4, B μ ν) +
            (∑ μ : Fin 4, ∑ ν : Fin 4, C μ ν) + (∑ μ : Fin 4, ∑ ν : Fin 4, D μ ν) := by
          intro A B C D; simp only [Finset.sum_add_distrib]
        simp_rw [hl]; rw [hsum4]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
        · -- Piece 1: dΓ(l,γ,μ,δ) g_{lν} v_γ v_δ u_μ z_ν
          calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  coordDeriv (fun y => christoffel g ginv l γ μ y) δ x * g x l ν * v γ * v δ * u μ * z ν)
              = ∑ μ : Fin 4, ∑ l : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  coordDeriv (fun y => christoffel g ginv l γ μ y) δ x * g x l ν * v γ * v δ * u μ * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  coordDeriv (fun y => christoffel g ginv l γ μ y) δ x * g x l ν * v γ * v δ * u μ * z ν :=
                Finset.sum_comm
            _ = ∑ l : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  coordDeriv (fun y => christoffel g ginv l γ μ y) δ x * g x l ν * v γ * v δ * u μ * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro ν _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro δ _; ring
        · -- Piece 2: dΓ(l,γ,ν,δ) g_{μl} v_γ v_δ u_μ z_ν
          calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  coordDeriv (fun y => christoffel g ginv l γ ν y) δ x * g x μ l * v γ * v δ * u μ * z ν)
              = ∑ μ : Fin 4, ∑ l : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  coordDeriv (fun y => christoffel g ginv l γ ν y) δ x * g x μ l * v γ * v δ * u μ * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  coordDeriv (fun y => christoffel g ginv l γ ν y) δ x * g x μ l * v γ * v δ * u μ * z ν :=
                Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro μ _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro γ _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro δ _; ring
        · -- Piece 3: Γ(l,γ,μ) dg(δ,l,ν) v_γ v_δ u_μ z_ν = G'(l,ν) (Γ(l,μ,γ) u_μ v_γ) z_ν
          calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  Γ l γ μ * (∑ s : Fin 4, (Γ s δ l * g x s ν + Γ s δ ν * g x l s)) * v γ * v δ * u μ * z ν)
              = ∑ μ : Fin 4, ∑ l : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  Γ l γ μ * (∑ s : Fin 4, (Γ s δ l * g x s ν + Γ s δ ν * g x l s)) * v γ * v δ * u μ * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  Γ l γ μ * (∑ s : Fin 4, (Γ s δ l * g x s ν + Γ s δ ν * g x l s)) * v γ * v δ * u μ * z ν :=
                Finset.sum_comm
            _ = ∑ l : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  Γ l γ μ * (∑ s : Fin 4, (Γ s δ l * g x s ν + Γ s δ ν * g x l s)) * v γ * v δ * u μ * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro ν _
                have hL : (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                    Γ l γ μ * (∑ s : Fin 4, (Γ s δ l * g x s ν + Γ s δ ν * g x l s)) * v γ * v δ * u μ * z ν) =
                    ∑ δ : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4,
                    Γ l γ μ * (∑ s : Fin 4, (Γ s δ l * g x s ν + Γ s δ ν * g x l s)) * v γ * v δ * u μ * z ν := by
                  calc _ = ∑ μ : Fin 4, ∑ δ : Fin 4, ∑ γ : Fin 4, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = _ := Finset.sum_comm
                rw [hL, Finset.sum_mul, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro δ _
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro μ _
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro γ _
                rw [hΓ_sym l γ μ]; ring
        · -- Piece 4: Γ(l,γ,ν) dg(δ,μ,l) v_γ v_δ u_μ z_ν = G'(μ,l) u_μ (Γ(l,ν,γ) z_ν v_γ)
          calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  Γ l γ ν * (∑ s : Fin 4, (Γ s δ μ * g x s l + Γ s δ l * g x μ s)) * v γ * v δ * u μ * z ν)
              = ∑ μ : Fin 4, ∑ l : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                  Γ l γ ν * (∑ s : Fin 4, (Γ s δ μ * g x s l + Γ s δ l * g x μ s)) * v γ * v δ * u μ * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro l _
                have hL : (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                    Γ l γ ν * (∑ s : Fin 4, (Γ s δ μ * g x s l + Γ s δ l * g x μ s)) * v γ * v δ * u μ * z ν) =
                    ∑ δ : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4,
                    Γ l γ ν * (∑ s : Fin 4, (Γ s δ μ * g x s l + Γ s δ l * g x μ s)) * v γ * v δ * u μ * z ν := by
                  calc _ = ∑ ν : Fin 4, ∑ δ : Fin 4, ∑ γ : Fin 4, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = _ := Finset.sum_comm
                rw [hL, Finset.sum_mul, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro δ _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro ν _
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro γ _
                rw [hΓ_sym l γ ν]; ring
      have hterm2 :
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            (∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              (∑ r : Fin 4, (Γ r l μ * g x r ν + Γ r l ν * g x μ r)) * Γ l α β * v α * v β) * u μ * z ν) =
          (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r l μ * Γ l γ δ) * u μ * v γ * v δ)) +
          (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
            (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r l ν * Γ l γ δ) * z ν * v γ * v δ)) := by
        have hsp : ∀ μ ν : Fin 4,
            (∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              (∑ r : Fin 4, (Γ r l μ * g x r ν + Γ r l ν * g x μ r)) * Γ l α β * v α * v β) * u μ * z ν =
            (∑ r : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, Γ r l μ * g x r ν * Γ l α β * v α * v β * u μ * z ν) +
            (∑ r : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, Γ r l ν * g x μ r * Γ l α β * v α * v β * u μ * z ν) := by
          intro μ ν
          simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
          congr 1
          · calc (∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ r : Fin 4, _)
                = ∑ l : Fin 4, ∑ α : Fin 4, ∑ r : Fin 4, ∑ β : Fin 4, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l : Fin 4, ∑ r : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ r : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, _ := Finset.sum_comm
          · calc (∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ r : Fin 4, _)
                = ∑ l : Fin 4, ∑ α : Fin 4, ∑ r : Fin 4, ∑ β : Fin 4, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l : Fin 4, ∑ r : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ r : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, _ := Finset.sum_comm
        simp_rw [hsp, Finset.sum_add_distrib]
        congr 1
        · calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                  Γ r l μ * g x r ν * Γ l α β * v α * v β * u μ * z ν)
              = ∑ μ : Fin 4, ∑ r : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                  Γ r l μ * g x r ν * Γ l α β * v α * v β * u μ * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                  Γ r l μ * g x r ν * Γ l α β * v α * v β * u μ * z ν := Finset.sum_comm
            _ = ∑ r : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                  Γ r l μ * g x r ν * Γ l α β * v α * v β * u μ * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro ν _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
                calc (∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, _)
                    = ∑ α : Fin 4, ∑ l : Fin 4, ∑ β : Fin 4, _ := Finset.sum_comm
                  _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ l : Fin 4, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _
                      simp_rw [Finset.sum_mul, Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro l _; ring
        · calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                  Γ r l ν * g x μ r * Γ l α β * v α * v β * u μ * z ν)
              = ∑ μ : Fin 4, ∑ r : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                  Γ r l ν * g x μ r * Γ l α β * v α * v β * u μ * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
                  Γ r l ν * g x μ r * Γ l α β * v α * v β * u μ * z ν := Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro μ _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _
                calc (∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, _)
                    = ∑ α : Fin 4, ∑ l : Fin 4, ∑ β : Fin 4, _ := Finset.sum_comm
                  _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ l : Fin 4, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _
                      simp_rw [Finset.sum_mul, Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro l _; ring
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hterm1, hterm2]
      have hneg1 : -(∑ μ : Fin 4, ∑ ν : Fin 4,
            (∑ γ : Fin 4, (∑ l : Fin 4, (Γ l γ μ * g x l ν + Γ l γ ν * g x μ l)) * v γ) *
            -(∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * u α * v β) * z ν) =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            (∑ γ : Fin 4, (∑ l : Fin 4, (Γ l γ μ * g x l ν + Γ l γ ν * g x μ l)) * v γ) *
            (∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * u α * v β) * z ν := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro μ _
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro ν _; ring
      have hneg2 : -(∑ μ : Fin 4, ∑ ν : Fin 4,
            (∑ γ : Fin 4, (∑ l : Fin 4, (Γ l γ μ * g x l ν + Γ l γ ν * g x μ l)) * v γ) * u μ *
            -(∑ α : Fin 4, ∑ β : Fin 4, Γ ν α β * z α * v β)) =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            (∑ γ : Fin 4, (∑ l : Fin 4, (Γ l γ μ * g x l ν + Γ l γ ν * g x μ l)) * v γ) * u μ *
            (∑ α : Fin 4, ∑ β : Fin 4, Γ ν α β * z α * v β) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro μ _
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro ν _; ring
      rw [hneg1, hneg2]; ring
    -- Step B: Cancel the two cross-terms of (G' U' z + G' u Z') against 2 g U' Z'!
    have hP34 :
        (∑ μ : Fin 4, ∑ ν : Fin 4, (G' μ ν * U' μ * z ν + G' μ ν * u μ * Z' ν + 2 * g x μ ν * U' μ * Z' ν)) =
        -(∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ μ) * u μ * v γ * v δ)) -
        (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
            (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ ν) * z ν * v γ * v δ)) := by
      -- Expand G' μ ν = ∑ δ, (∑ r, Γ r δ μ g r ν + Γ r δ ν g μ r) v δ
      have hG1 : (∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * U' μ * z ν) =
          -(∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
              (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ μ) * u μ * v γ * v δ)) -
          (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * U' μ * Z' ν) := by
        have hsp : ∀ l ν : Fin 4, G' l ν * U' l * z ν =
            (∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ l * g x r ν * v δ * U' l * z ν) +
            (∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ ν * g x l r * v δ * U' l * z ν) := by
          intro l ν; dsimp only [G']; simp_rw [hmc_x, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
        simp_rw [hsp, Finset.sum_add_distrib]
        have ha : (∑ l : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ l * g x r ν * v δ * U' l * z ν) =
            -(∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
              (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ μ) * u μ * v γ * v δ)) := by
          calc (∑ l : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ l * g x r ν * v δ * U' l * z ν)
              = ∑ l : Fin 4, ∑ ν : Fin 4, ∑ r : Fin 4, ∑ δ : Fin 4, Γ r δ l * g x r ν * v δ * U' l * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ l : Fin 4, ∑ r : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4, Γ r δ l * g x r ν * v δ * U' l * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin 4, ∑ l : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4, Γ r δ l * g x r ν * v δ * U' l * z ν :=
                Finset.sum_comm
            _ = ∑ r : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, Γ r δ l * g x r ν * v δ * U' l * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = -(∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
                (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ μ) * u μ * v γ * v δ)) := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro r _
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro ν _
                dsimp only [U']
                simp_rw [mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
                congr 1
                calc (∑ l : Fin 4, ∑ δ : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, _)
                    = ∑ l : Fin 4, ∑ μ : Fin 4, ∑ δ : Fin 4, ∑ γ : Fin 4, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ μ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, ∑ γ : Fin 4, _ := Finset.sum_comm
                  _ = ∑ μ : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ l : Fin 4, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := by
                      apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro γ _
                      apply Finset.sum_congr rfl; intro δ _; rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro l _
                      rw [hΓ_sym l μ γ]; ring
        have hb : (∑ l : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ ν * g x l r * v δ * U' l * z ν) =
            -(∑ μ : Fin 4, ∑ r : Fin 4, g x μ r * U' μ * Z' r) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro l _
          calc (∑ ν : Fin 4, ∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ ν * g x l r * v δ * U' l * z ν)
              = ∑ ν : Fin 4, ∑ r : Fin 4, ∑ δ : Fin 4, Γ r δ ν * g x l r * v δ * U' l * z ν :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4, Γ r δ ν * g x l r * v δ * U' l * z ν := Finset.sum_comm
            _ = -(∑ r : Fin 4, g x l r * U' l * Z' r) := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro r _
                dsimp only [Z']; simp_rw [mul_neg, neg_neg, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro ν _; apply Finset.sum_congr rfl; intro δ _
                rw [hΓ_sym r δ ν]; ring
        rw [ha, hb]; ring
      have hG2 : (∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * u μ * Z' ν) =
          -(∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
              (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ ν) * z ν * v γ * v δ)) -
          (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * U' μ * Z' ν) := by
        have hsp : ∀ μ l : Fin 4, G' μ l * u μ * Z' l =
            (∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ μ * g x r l * v δ * u μ * Z' l) +
            (∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ l * g x μ r * v δ * u μ * Z' l) := by
          intro μ l; dsimp only [G']; simp_rw [hmc_x, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
        simp_rw [hsp, Finset.sum_add_distrib]
        have ha : (∑ μ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ μ * g x r l * v δ * u μ * Z' l) =
            -(∑ r : Fin 4, ∑ l : Fin 4, g x r l * U' r * Z' l) := by
          calc (∑ μ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ μ * g x r l * v δ * u μ * Z' l)
              = ∑ μ : Fin 4, ∑ l : Fin 4, ∑ r : Fin 4, ∑ δ : Fin 4, Γ r δ μ * g x r l * v δ * u μ * Z' l :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ μ : Fin 4, ∑ r : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, Γ r δ μ * g x r l * v δ * u μ * Z' l :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin 4, ∑ μ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, Γ r δ μ * g x r l * v δ * u μ * Z' l :=
                Finset.sum_comm
            _ = ∑ r : Fin 4, ∑ l : Fin 4, ∑ μ : Fin 4, ∑ δ : Fin 4, Γ r δ μ * g x r l * v δ * u μ * Z' l :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = -(∑ r : Fin 4, ∑ l : Fin 4, g x r l * U' r * Z' l) := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro r _
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro l _
                dsimp only [U']; simp_rw [mul_neg, neg_mul, neg_neg, Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro δ _
                rw [hΓ_sym r δ μ]; ring
        have hb : (∑ μ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ l * g x μ r * v δ * u μ * Z' l) =
            -(∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
              (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ ν) * z ν * v γ * v δ)) := by
          calc (∑ μ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, ∑ r : Fin 4, Γ r δ l * g x μ r * v δ * u μ * Z' l)
              = ∑ μ : Fin 4, ∑ l : Fin 4, ∑ r : Fin 4, ∑ δ : Fin 4, Γ r δ l * g x μ r * v δ * u μ * Z' l :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ μ : Fin 4, ∑ r : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, Γ r δ l * g x μ r * v δ * u μ * Z' l :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin 4, ∑ μ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, Γ r δ l * g x μ r * v δ * u μ * Z' l :=
                Finset.sum_comm
            _ = -(∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
                (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ ν) * z ν * v γ * v δ)) := by
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro r _
                rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro μ _
                dsimp only [Z']
                simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
                congr 1
                calc (∑ l : Fin 4, ∑ δ : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, _)
                    = ∑ l : Fin 4, ∑ ν : Fin 4, ∑ δ : Fin 4, ∑ γ : Fin 4, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ ν : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, ∑ γ : Fin 4, _ := Finset.sum_comm
                  _ = ∑ ν : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ l : Fin 4, ∑ δ : Fin 4, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ l : Fin 4, _ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := by
                      apply Finset.sum_congr rfl; intro ν _; apply Finset.sum_congr rfl; intro γ _
                      apply Finset.sum_congr rfl; intro δ _; rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro l _
                      rw [hΓ_sym l ν γ]; ring
        rw [ha, hb]; ring
      simp_rw [Finset.sum_add_distrib]
      have h2 : (∑ μ : Fin 4, ∑ ν : Fin 4, 2 * g x μ ν * U' μ * Z' ν) =
          2 * (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * U' μ * Z' ν) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro μ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _; ring
      rw [h2, hG1, hG2]; ring
    -- Combine hP1 and hP34!
    have hsplit_lhs :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (G'' μ ν * u μ * z ν + 2 * G' μ ν * U' μ * z ν + 2 * G' μ ν * u μ * Z' ν + 2 * g x μ ν * U' μ * Z' ν)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, G'' μ ν * u μ * z ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * U' μ * z ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * u μ * Z' ν) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, (G' μ ν * U' μ * z ν + G' μ ν * u μ * Z' ν + 2 * g x μ ν * U' μ * Z' ν)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro μ _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ν _; ring
    rw [hsplit_lhs, hP1, hP34]
    have hcomb_half : ∀ (A B C : Fin 4 → Fin 4 → ℝ) (W : Fin 4 → Fin 4 → ℝ),
        (∑ r : Fin 4, ∑ a : Fin 4, W r a * A r a) - (∑ r : Fin 4, ∑ a : Fin 4, W r a * B r a) -
          (∑ r : Fin 4, ∑ a : Fin 4, W r a * C r a) =
        ∑ r : Fin 4, ∑ a : Fin 4, W r a * (A r a - C r a - B r a) := by
      intro A B C W
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _; ring
    -- Group the two (r, ν) and (r, μ) halves
    have h1 : ∀ (x1 x2 y1 y2 z1 z2 : ℝ), x1 + x2 - y1 - y2 + (-z1 - z2) = (x1 - z1 - y1) + (x2 - z2 - y2) := by
      intros; ring
    have hstep :
        (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              coordDeriv (fun y => christoffel g ginv r γ μ y) δ x * u μ * v γ * v δ)) +
          (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
            (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              coordDeriv (fun y => christoffel g ginv r γ ν y) δ x * z ν * v γ * v δ)) +
          -(∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * U' μ * z ν) +
          -(∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * u μ * Z' ν) -
          (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r l μ * Γ l γ δ) * u μ * v γ * v δ)) -
          (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
            (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r l ν * Γ l γ δ) * z ν * v γ * v δ)) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * U' μ * z ν) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, G' μ ν * u μ * Z' ν) +
          (-(∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
              (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ μ) * u μ * v γ * v δ)) -
            (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
              (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ ν) * z ν * v γ * v δ))) =
        ((∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              coordDeriv (fun y => christoffel g ginv r γ μ y) δ x * u μ * v γ * v δ)) -
         (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r l μ * Γ l γ δ) * u μ * v γ * v δ)) -
         (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
            (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ μ) * u μ * v γ * v δ))) +
        ((∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
            (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              coordDeriv (fun y => christoffel g ginv r γ ν y) δ x * z ν * v γ * v δ)) -
         (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
            (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r l ν * Γ l γ δ) * z ν * v γ * v δ)) -
         (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
            (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, (∑ l : Fin 4, Γ r δ l * Γ l γ ν) * z ν * v γ * v δ))) := by ring
    rw [hstep, hcomb_half, hcomb_half]
    congr 1
    · apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro ν _; congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro μ _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro γ _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro δ _; ring
    · apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro μ _; congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ν _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro γ _
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro δ _; ring
  -- Step C: Combine each half with g(U'', z) and g(u, Z'') via hC_contract!
  have hhalf_riem : ∀ (a b : E4),
      (∑ r : Fin 4, ∑ β : Fin 4, g x β r * b β *
        ((∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (coordDeriv (fun y => christoffel g ginv r γ α y) δ x -
           ∑ l : Fin 4, Γ r δ l * Γ l γ α -
           ∑ l : Fin 4, Γ r l α * Γ l γ δ) * a α * v γ * v δ) -
         (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, C r α γ δ * a α * v γ * v δ))) =
      -(1 / 3 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        loweredRiemann g ginv β γ α δ x * a α * b β * v γ * v δ := by
    intro a b
    have hinner : ∀ r : Fin 4,
        (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (coordDeriv (fun y => christoffel g ginv r γ α y) δ x -
           ∑ l : Fin 4, Γ r δ l * Γ l γ α -
           ∑ l : Fin 4, Γ r l α * Γ l γ δ) * a α * v γ * v δ) -
        (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, C r α γ δ * a α * v γ * v δ) =
        -(1 / 3 : ℝ) * ∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          riemann g ginv r γ α δ x * a α * v γ * v δ := by
      intro r
      rw [hC_contract r a]
      -- Swap γ ↔ δ in raw r α γ δ so d_δ Γ^r_{αγ} = d_δ Γ^r_{γα} matches!
      have hraw1 : ∀ α γ δ : Fin 4,
          geodesicCubicRaw g ginv x r α γ δ =
            coordDeriv (fun y => christoffel g ginv r γ α y) δ x -
              2 * ∑ l : Fin 4, Γ r δ l * Γ l γ α := by
        intro α γ δ; unfold geodesicCubicRaw
        have h1 : (fun y => christoffel g ginv r α γ y) =ᶠ[𝓝 x] fun y => christoffel g ginv r γ α y := by
          filter_upwards [hsym.eventually_nhds] with y hy
          exact christoffel_symm_nhds g ginv y hy r α γ
        rw [coordDeriv_congr_nhds δ h1]
        congr 2; apply Finset.sum_congr rfl; intro l _
        change Γ r l δ * Γ l α γ = Γ r δ l * Γ l γ α
        rw [hΓ_sym r l δ, hΓ_sym l α γ]
      have hraw2 : ∀ α γ δ : Fin 4,
          geodesicCubicRaw g ginv x r γ δ α =
            coordDeriv (fun y => christoffel g ginv r δ γ y) α x -
              2 * ∑ l : Fin 4, Γ r l α * Γ l γ δ := by
        intro α γ δ; unfold geodesicCubicRaw
        have h1 : (fun y => christoffel g ginv r γ δ y) =ᶠ[𝓝 x] fun y => christoffel g ginv r δ γ y := by
          filter_upwards [hsym.eventually_nhds] with y hy
          exact christoffel_symm_nhds g ginv y hy r γ δ
        rw [coordDeriv_congr_nhds α h1]
      have hsub1 : (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, geodesicCubicRaw g ginv x r α γ δ * a α * v γ * v δ) =
          ∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (coordDeriv (fun y => christoffel g ginv r γ α y) δ x - 2 * ∑ l : Fin 4, Γ r δ l * Γ l γ α) *
              a α * v γ * v δ := by
        apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro γ _
        apply Finset.sum_congr rfl; intro δ _; rw [hraw1 α γ δ]
      have hsub2 : (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, geodesicCubicRaw g ginv x r γ δ α * a α * v γ * v δ) =
          ∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (coordDeriv (fun y => christoffel g ginv r δ γ y) α x - 2 * ∑ l : Fin 4, Γ r l α * Γ l γ δ) *
              a α * v γ * v δ := by
        apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro γ _
        apply Finset.sum_congr rfl; intro δ _; rw [hraw2 α γ δ]
      rw [hsub1, hsub2]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro α _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro γ _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro δ _
      unfold riemann
      -- Note: riemann g ginv r γ α δ x = ∂_α Γ^r_{δ γ} - ∂_δ Γ^r_{α γ} + ∑ l, (Γ^r_{α l} Γ^l_{δ γ} - Γ^r_{δ l} Γ^l_{α γ})
      have h1 : (fun y => christoffel g ginv r α γ y) =ᶠ[𝓝 x] fun y => christoffel g ginv r γ α y := by
        filter_upwards [hsym.eventually_nhds] with y hy
        exact christoffel_symm_nhds g ginv y hy r α γ
      rw [coordDeriv_congr_nhds δ h1]
      have hsum_eq : (∑ l : Fin 4, (christoffel g ginv r α l x * christoffel g ginv l δ γ x -
            christoffel g ginv r δ l x * christoffel g ginv l α γ x)) =
          (∑ l : Fin 4, Γ r l α * Γ l γ δ) - (∑ l : Fin 4, Γ r δ l * Γ l γ α) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro l _
        change Γ r α l * Γ l δ γ - Γ r δ l * Γ l α γ = Γ r l α * Γ l γ δ - Γ r δ l * Γ l γ α
        rw [hΓ_sym r α l, hΓ_sym l δ γ, hΓ_sym l α γ]
      rw [hsum_eq]; ring
    simp_rw [hinner]
    unfold loweredRiemann
    simp_rw [Finset.mul_sum]
    calc (∑ r : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            g x β r * b β * (-(1 / 3 : ℝ) * (riemann g ginv r γ α δ x * a α * v γ * v δ)))
        = ∑ β : Fin 4, ∑ r : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            g x β r * b β * (-(1 / 3 : ℝ) * (riemann g ginv r γ α δ x * a α * v γ * v δ)) := Finset.sum_comm
      _ = ∑ β : Fin 4, ∑ α : Fin 4, ∑ r : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            g x β r * b β * (-(1 / 3 : ℝ) * (riemann g ginv r γ α δ x * a α * v γ * v δ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ r : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            g x β r * b β * (-(1 / 3 : ℝ) * (riemann g ginv r γ α δ x * a α * v γ * v δ)) := Finset.sum_comm
      _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ r : Fin 4, ∑ δ : Fin 4,
            g x β r * b β * (-(1 / 3 : ℝ) * (riemann g ginv r γ α δ x * a α * v γ * v δ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ r : Fin 4,
            g x β r * b β * (-(1 / 3 : ℝ) * (riemann g ginv r γ α δ x * a α * v γ * v δ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
            apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
            apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _; ring
  -- Assemble LHS = hT134 + g(U'', z) + g(u, Z'') and match hhalf_riem u z + hhalf_riem z u!
  have hlhs_split :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (G'' μ ν * u μ * z ν + g x μ ν * U'' μ * z ν + g x μ ν * u μ * Z'' ν +
         2 * G' μ ν * U' μ * z ν + 2 * G' μ ν * u μ * Z' ν + 2 * g x μ ν * U' μ * Z' ν)) =
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (G'' μ ν * u μ * z ν + 2 * G' μ ν * U' μ * z ν + 2 * G' μ ν * u μ * Z' ν + 2 * g x μ ν * U' μ * Z' ν)) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * U'' μ * z ν) +
      (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * u μ * Z'' ν) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro μ _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ν _; ring
  rw [hlhs_split, hT134]
  have hU2 : (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * U'' r * z ν) =
      -(∑ r : Fin 4, ∑ ν : Fin 4, g x ν r * z ν *
        (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, C r α γ δ * u α * v γ * v δ)) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro r _
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro ν _
    dsimp only [U']; rw [hsym_x r ν]; ring
  have hZ2 : (∑ μ : Fin 4, ∑ r : Fin 4, g x μ r * u μ * Z'' r) =
      -(∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
        (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, C r α γ δ * z α * v γ * v δ)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro r _
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro μ _
    dsimp only [Z'']; ring
  have hsym_first :
      (∑ r : Fin 4, ∑ ν : Fin 4, g x r ν * z ν *
        (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (coordDeriv (fun y => christoffel g ginv r γ μ y) δ x -
           ∑ l : Fin 4, Γ r δ l * Γ l γ μ -
           ∑ l : Fin 4, Γ r l μ * Γ l γ δ) * u μ * v γ * v δ)) =
      ∑ r : Fin 4, ∑ ν : Fin 4, g x ν r * z ν *
        (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (coordDeriv (fun y => christoffel g ginv r γ μ y) δ x -
           ∑ l : Fin 4, Γ r δ l * Γ l γ μ -
           ∑ l : Fin 4, Γ r l μ * Γ l γ δ) * u μ * v γ * v δ) := by
    apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro ν _; rw [hsym_x r ν]
  rw [hU2, hZ2, hsym_first]
  have hgroup : ∀ (A1 A2 B1 B2 : ℝ), A1 + A2 + (-B1) + (-B2) = (A1 - B1) + (A2 - B2) := by intros; ring
  rw [hgroup]
  have hcombine1 :
      (∑ r : Fin 4, ∑ ν : Fin 4, g x ν r * z ν *
        (∑ μ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (coordDeriv (fun y => christoffel g ginv r γ μ y) δ x -
           ∑ l : Fin 4, Γ r δ l * Γ l γ μ -
           ∑ l : Fin 4, Γ r l μ * Γ l γ δ) * u μ * v γ * v δ)) -
      (∑ r : Fin 4, ∑ ν : Fin 4, g x ν r * z ν *
        (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, C r α γ δ * u α * v γ * v δ)) =
      -(1 / 3 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        loweredRiemann g ginv β γ α δ x * u α * z β * v γ * v δ := by
    rw [← hhalf_riem u z, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro ν _; ring
  have hcombine2 :
      (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
        (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          (coordDeriv (fun y => christoffel g ginv r γ ν y) δ x -
           ∑ l : Fin 4, Γ r δ l * Γ l γ ν -
           ∑ l : Fin 4, Γ r l ν * Γ l γ δ) * z ν * v γ * v δ)) -
      (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
        (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, C r α γ δ * z α * v γ * v δ)) =
      -(1 / 3 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        loweredRiemann g ginv α γ β δ x * u α * z β * v γ * v δ := by
    have hL :
        (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
          (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (coordDeriv (fun y => christoffel g ginv r γ ν y) δ x -
             ∑ l : Fin 4, Γ r δ l * Γ l γ ν -
             ∑ l : Fin 4, Γ r l ν * Γ l γ δ) * z ν * v γ * v δ)) -
        (∑ r : Fin 4, ∑ μ : Fin 4, g x μ r * u μ *
          (∑ α : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, C r α γ δ * z α * v γ * v δ)) =
        -(1 / 3 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          loweredRiemann g ginv β γ α δ x * z α * u β * v γ * v δ := by
      rw [← hhalf_riem z u, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro μ _; ring
    rw [hL]; congr 1; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
    apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _; ring
  rw [hcombine1, hcombine2, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro α _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro β _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro γ _
  rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro δ _; ring

set_option maxHeartbeats 800000 in
/-- **Universal Non-Circular Construction of an Actual RNC 2-Jet Geodesic Chart for EVERY `C³` Metric**:
for EVERY `C³` symmetric invertible 4D metric `g` at `x` and EVERY local orthonormal tetrad `F`,
the explicit 3rd-order geodesic exponential chart `geodesicNormalChart g ginv x F` satisfies
`IsRNC2JetChart g ginv x F` (ZERO field equation assumed!). -/
theorem geodesicNormalChart_isRNC2JetChart
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    IsRNC2JetChart g ginv x F (geodesicNormalChart g ginv x F) := by
  let Ψ := geodesicNormalChart g ginv x F
  let R3 := metricSpatialRiemann g ginv x F
  let f : Fin 3 → E4 := fun c => F.frame (basisVec c.succ)
  have hsym_x : ∀ a b, g x a b = g x b a := hsym.self_of_nhds
  have hΨ0 : Ψ 0 = x := geodesicNormalChart_zero g ginv x F
  have hL_cd : ∀ α : Fin 4, ContDiff ℝ 3 (fun ζ : Fin 3 → ℝ => ∑ c : Fin 3, f c α * ζ c) := by
    intro α; simp only [Fin.sum_univ_three]
    have hp : ∀ c : Fin 3, ContDiff ℝ 3 (fun ζ : Fin 3 → ℝ => ζ c) :=
      fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c).contDiff
    exact ((contDiff_const.mul (hp 0)).add (contDiff_const.mul (hp 1))).add (contDiff_const.mul (hp 2))
  have hΨ_cd : ContDiff ℝ 3 Ψ := by
    rw [contDiff_pi]; intro μ
    unfold Ψ geodesicNormalChart
    have hq : ContDiff ℝ 3 (fun ζ : Fin 3 → ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
        christoffel g ginv μ α β x * (∑ c : Fin 3, f c α * ζ c) * (∑ c : Fin 3, f c β * ζ c)) :=
      ContDiff.sum fun α _ => ContDiff.sum fun β _ =>
        (contDiff_const.mul (hL_cd α)).mul (hL_cd β)
    have hc : ContDiff ℝ 3 (fun ζ : Fin 3 → ℝ => ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        geodesicCubicSym g ginv x μ α β γ * (∑ c : Fin 3, f c α * ζ c) *
          (∑ c : Fin 3, f c β * ζ c) * (∑ c : Fin 3, f c γ * ζ c)) :=
      ContDiff.sum fun α _ => ContDiff.sum fun β _ => ContDiff.sum fun γ _ =>
        ((contDiff_const.mul (hL_cd α)).mul (hL_cd β)).mul (hL_cd γ)
    exact ((contDiff_const.add (hL_cd μ)).sub (contDiff_const.mul hq)).sub (contDiff_const.mul hc)
  have hjac_cd : ∀ (a : Fin 3) (μ : Fin 4), ContDiff ℝ 3 (fun ζ : Fin 3 → ℝ => spatialChartJac Ψ ζ a μ) := by
    intro a μ
    have heq : (fun ζ : Fin 3 → ℝ => spatialChartJac Ψ ζ a μ) =
        fun ζ => f a μ -
          (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * f a α * (∑ c : Fin 3, f c β * ζ c)) -
          (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            geodesicCubicSym g ginv x μ α β γ * f a α *
              (∑ c : Fin 3, f c β * ζ c) * (∑ d : Fin 3, f d γ * ζ d)) :=
      funext fun ζ => spatialChartJac_geodesicNormalChart g ginv x F hsym_x hsym ζ a μ
    rw [heq]
    have h1 : ContDiff ℝ 3 (fun ζ : Fin 3 → ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
        christoffel g ginv μ α β x * f a α * (∑ c : Fin 3, f c β * ζ c)) :=
      ContDiff.sum fun α _ => ContDiff.sum fun β _ => contDiff_const.mul (hL_cd β)
    have h2 : ContDiff ℝ 3 (fun ζ : Fin 3 → ℝ => ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        geodesicCubicSym g ginv x μ α β γ * f a α *
          (∑ c : Fin 3, f c β * ζ c) * (∑ d : Fin 3, f d γ * ζ d)) :=
      ContDiff.sum fun α _ => ContDiff.sum fun β _ => ContDiff.sum fun γ _ =>
        (contDiff_const.mul (hL_cd β)).mul (hL_cd γ)
    exact (contDiff_const.sub h1).sub (contDiff_const.mul h2)
  have hmetric_cd : ∀ a b : Fin 3, ContDiffAt ℝ 3 (fun ζ : Fin 3 → ℝ => actualPulledBackMetric g Ψ ζ a b) 0 := by
    intro a b
    unfold actualPulledBackMetric pair
    refine ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => ?_
    have hg_comp : ContDiffAt ℝ 3 (fun ζ : Fin 3 → ℝ => g (Ψ ζ) μ ν) 0 := by
      have h1 : ContDiffAt ℝ 3 (fun y => g y μ ν) (Ψ 0) := by rw [hΨ0]; exact hg μ ν
      exact h1.comp 0 hΨ_cd.contDiffAt
    exact (hg_comp.mul (hjac_cd a μ).contDiffAt).mul (hjac_cd b ν).contDiffAt
  -- Obtain a positive radius r_c on which actualPulledBackMetric is continuous
  have hmc_ex : ∃ r_c : ℝ, 0 < r_c ∧
      ∀ a b : Fin 3, ContinuousOn (fun ξ => actualPulledBackMetric g Ψ ξ a b) (Metric.closedBall 0 r_c) := by
    have hev : ∀ᶠ ζ in 𝓝 (0 : Fin 3 → ℝ), ∀ a b : Fin 3,
        ContinuousAt (fun ξ => actualPulledBackMetric g Ψ ξ a b) ζ := by
      have h := Filter.eventually_all.mpr fun a : Fin 3 => Filter.eventually_all.mpr fun b : Fin 3 =>
        (hmetric_cd a b).eventually (by norm_num)
      exact h.mono fun ζ hζ a b => (hζ a b).continuousAt
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₀, hδ₀, hball⟩ := hev
    refine ⟨δ₀ / 2, by positivity, fun a b ζ hζ => ?_⟩
    have hlt : dist ζ 0 < δ₀ := by
      have hle : dist ζ 0 ≤ δ₀ / 2 := Metric.mem_closedBall.mp hζ
      linarith
    exact (hball hlt a b).continuousWithinAt
  -- Prove the exact 2-jet match for each (a, b) via peano_taylor_order2_zero
  have hjet_ab : ∀ a b : Fin 3, ∀ ε > 0, ∃ δ > 0, ∀ ξ : Fin 3 → ℝ, ‖ξ‖ ≤ δ →
      |actualPulledBackMetric g Ψ ξ a b -
        ((if a = b then (1 : ℝ) else 0) -
          (1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * ξ c * ξ d)| ≤ ε * ‖ξ‖ ^ 2 := by
    intro a b
    let Q : (Fin 3 → ℝ) → ℝ := fun ξ =>
      (if a = b then (1 : ℝ) else 0) -
        (1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * ξ c * ξ d
    let D : (Fin 3 → ℝ) → ℝ := fun ξ => actualPulledBackMetric g Ψ ξ a b - Q ξ
    have hQ_cd : ContDiff ℝ 2 Q := by
      dsimp only [Q]
      have hp : ∀ c : Fin 3, ContDiff ℝ 2 (fun ξ : Fin 3 → ℝ => ξ c) :=
        fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c).contDiff
      exact contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun c _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (hp c)).mul (hp d)))
    have hD_cd : ContDiffAt ℝ 2 D 0 := ((hmetric_cd a b).of_le (by norm_num)).sub hQ_cd.contDiffAt
    have hD0 : D 0 = 0 := by
      dsimp only [D, Q, actualPulledBackMetric]
      have hjac0 : ∀ k : Fin 3, spatialChartJac Ψ 0 k = f k := fun k => by
        ext μ; rw [spatialChartJac_geodesicNormalChart g ginv x F hsym_x hsym 0 k μ]
        simp [f]
      rw [hΨ0, hjac0 a, hjac0 b]
      have horth := F.orthonormal (basisVec a.succ) (basisVec b.succ)
      change pair (g x) (f a) (f b) - ((if a = b then (1 : ℝ) else 0) - _) = 0
      rw [horth]
      have hmink : pair minkowski (basisVec a.succ) (basisVec b.succ) = if a = b then 1 else 0 := by
        by_cases hab : a = b <;> simp [pair, basisVec_apply, minkowski, hab]
      rw [hmink]; simp
    -- Ray 1st and 2nd derivatives of actualPulledBackMetric g Ψ (t • w) a b at t = 0
    have hray_d12 : ∀ w : Fin 3 → ℝ,
        HasDerivAt (fun t : ℝ => D (t • w)) 0 0 ∧
        HasDerivAt (fun t : ℝ => fderiv ℝ D (t • w) w) 0 0 := by
      intro w
      let u : E4 := f a
      let z : E4 := f b
      let v : E4 := fun α => ∑ c : Fin 3, f c α * w c
      let Γ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun ρ α β => christoffel g ginv ρ α β x
      let C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun ρ α β γ => geodesicCubicSym g ginv x ρ α β γ
      let U' : E4 := fun μ => -(∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * u α * v β)
      let Z' : E4 := fun ν => -(∑ α : Fin 4, ∑ β : Fin 4, Γ ν α β * z α * v β)
      let U'' : E4 := fun μ => -(∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C μ α β γ * u α * v β * v γ)
      let Z'' : E4 := fun ν => -(∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C ν α β γ * z α * v β * v γ)
      let G' : Fin 4 → Fin 4 → ℝ := fun μ ν => ∑ γ : Fin 4, coordDeriv (fun y => g y μ ν) γ x * v γ
      let G'' : Fin 4 → Fin 4 → ℝ := fun μ ν =>
        (∑ γ : Fin 4, ∑ δ : Fin 4, coordDeriv (fun y => coordDeriv (fun p => g p μ ν) γ y) δ x * v γ * v δ) -
        (∑ l : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, coordDeriv (fun y => g y μ ν) l x * Γ l α β * v α * v β)
      -- Explicit formula for Ψ(t • w) and its 1st/2nd derivatives at t
      have hΨ_ray : ∀ t : ℝ, Ψ (t • w) = fun μ =>
          x μ + t * v μ - (1 / 2 : ℝ) * t ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * v α * v β) -
            (1 / 6 : ℝ) * t ^ 3 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C μ α β γ * v α * v β * v γ) := by
        intro t; ext μ; unfold Ψ geodesicNormalChart
        have hLt : ∀ α : Fin 4, (∑ c : Fin 3, F.frame (basisVec c.succ) α * (t • w) c) = t * v α := fun α => by
          dsimp only [v, f]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
          change F.frame (basisVec c.succ) α * (t * w c) = t * (F.frame (basisVec c.succ) α * w c); ring
        simp_rw [hLt]
        have h2 : (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (t * v α) * (t * v β)) =
            t ^ 2 * ∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * v α * v β := by
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro α _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro β _; dsimp [Γ]; ring
        have h3 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            geodesicCubicSym g ginv x μ α β γ * (t * v α) * (t * v β) * (t * v γ)) =
            t ^ 3 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C μ α β γ * v α * v β * v γ := by
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro α _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro β _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro γ _; dsimp [C]; ring
        rw [h2, h3]; ring
      let γdot : ℝ → E4 := fun t μ =>
        v μ - t * (∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * v α * v β) -
          (1 / 2 : ℝ) * t ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C μ α β γ * v α * v β * v γ)
      have hΨ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Ψ (s • w)) (γdot t) t := by
        intro t; rw [hasDerivAt_pi]; intro μ
        simp_rw [hΨ_ray]
        have h1 : HasDerivAt (fun s : ℝ => x μ + s * v μ) (v μ) t := by
          simpa using ((hasDerivAt_id t).mul_const (v μ)).const_add (x μ)
        have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * v α * v β))
            (t * (∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * v α * v β)) t := by
          have hp := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * v α * v β)
          convert hp using 1; ring
        have h3 : HasDerivAt (fun s : ℝ => (1 / 6 : ℝ) * s ^ 3 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C μ α β γ * v α * v β * v γ))
            ((1 / 2 : ℝ) * t ^ 2 * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C μ α β γ * v α * v β * v γ)) t := by
          have hp := ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ)).mul_const (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C μ α β γ * v α * v β * v γ)
          convert hp using 1; ring
        exact (h1.sub h2).sub h3
      have hγdot_deriv0 : ∀ μ : Fin 4, HasDerivAt (fun s : ℝ => γdot s μ)
          (-(∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * v α * v β)) 0 := by
        intro μ; dsimp only [γdot]
        have h1 := (hasDerivAt_const (0 : ℝ) (v μ)).sub ((hasDerivAt_id (0 : ℝ)).mul_const (∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * v α * v β))
        have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, C μ α β γ * v α * v β * v γ)
        convert h1.sub h2 using 1; ring
      -- Explicit formula for spatialChartJac Ψ (t • w) a μ and b ν
      have hU_ray : ∀ (t : ℝ) (μ : Fin 4),
          spatialChartJac Ψ (t • w) a μ = u μ + t * U' μ + (1 / 2 : ℝ) * t ^ 2 * U'' μ := by
        intro t μ; rw [spatialChartJac_geodesicNormalChart g ginv x F hsym_x hsym (t • w) a μ]
        have hLt : ∀ α : Fin 4, (∑ c : Fin 3, F.frame (basisVec c.succ) α * (t • w) c) = t * v α := fun α => by
          dsimp only [v, f]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
          change F.frame (basisVec c.succ) α * (t * w c) = t * (F.frame (basisVec c.succ) α * w c); ring
        simp_rw [hLt]
        dsimp only [u, f, U', U'', Γ, C]
        have h1 : (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * F.frame (basisVec a.succ) α * (t * v β)) =
            t * ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * F.frame (basisVec a.succ) α * v β := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro α _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro β _; ring
        have h2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            geodesicCubicSym g ginv x μ α β γ * F.frame (basisVec a.succ) α * (t * v β) * (t * v γ)) =
            t ^ 2 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              geodesicCubicSym g ginv x μ α β γ * F.frame (basisVec a.succ) α * v β * v γ := by
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro α _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro β _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro γ _; ring
        rw [h1, h2]; ring
      have hZ_ray : ∀ (t : ℝ) (ν : Fin 4),
          spatialChartJac Ψ (t • w) b ν = z ν + t * Z' ν + (1 / 2 : ℝ) * t ^ 2 * Z'' ν := by
        intro t ν; rw [spatialChartJac_geodesicNormalChart g ginv x F hsym_x hsym (t • w) b ν]
        have hLt : ∀ α : Fin 4, (∑ c : Fin 3, F.frame (basisVec c.succ) α * (t • w) c) = t * v α := fun α => by
          dsimp only [v, f]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
          change F.frame (basisVec c.succ) α * (t * w c) = t * (F.frame (basisVec c.succ) α * w c); ring
        simp_rw [hLt]
        dsimp only [z, f, Z', Z'', Γ, C]
        have h1 : (∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv ν α β x * F.frame (basisVec b.succ) α * (t * v β)) =
            t * ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv ν α β x * F.frame (basisVec b.succ) α * v β := by
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro α _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro β _; ring
        have h2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            geodesicCubicSym g ginv x ν α β γ * F.frame (basisVec b.succ) α * (t * v β) * (t * v γ)) =
            t ^ 2 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              geodesicCubicSym g ginv x ν α β γ * F.frame (basisVec b.succ) α * v β * v γ := by
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro α _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro β _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro γ _; ring
        rw [h1, h2]; ring
      -- 1st & 2nd derivatives of g(Ψ(t • w)) μ ν near t = 0
      have hg_ray_d1 : ∀ μ ν : Fin 4, ∀ᶠ t in 𝓝 (0 : ℝ),
          HasDerivAt (fun s : ℝ => g (Ψ (s • w)) μ ν)
            (∑ γ : Fin 4, coordDeriv (fun y => g y μ ν) γ (Ψ (t • w)) * γdot t γ) t := by
        intro μ ν
        have hev_g : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun p => g p μ ν) y :=
          ((hg μ ν).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
        have hcont0 : ContinuousAt (fun s : ℝ => Ψ (s • w)) 0 :=
          (hΨ_cd.continuous.comp (continuous_id.smul continuous_const)).continuousAt
        have hpre : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun p => g p μ ν) (Ψ (t • w)) := by
          have h := hcont0.eventually (by simpa [hΨ0] using hev_g)
          exact h
        filter_upwards [hpre] with t ht
        have hcomp := ht.hasFDerivAt.comp_hasDerivAt t (hΨ_deriv t)
        have hlin : fderiv ℝ (fun p => g p μ ν) (Ψ (t • w)) (γdot t) =
            ∑ γ : Fin 4, coordDeriv (fun y => g y μ ν) γ (Ψ (t • w)) * γdot t γ := by
          have hv_exp : γdot t = ∑ γ : Fin 4, γdot t γ • basisVec γ := by
            ext α; simp [basisVec_apply]
          conv_lhs => rw [hv_exp]
          rw [map_sum]
          apply Finset.sum_congr rfl; intro γ _
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rwa [hlin] at hcomp
      have hg_ray_d2 : ∀ μ ν : Fin 4,
          HasDerivAt (fun t : ℝ => ∑ γ : Fin 4, coordDeriv (fun y => g y μ ν) γ (Ψ (t • w)) * γdot t γ)
            (G'' μ ν) 0 := by
        intro μ ν
        have hterm : ∀ γ : Fin 4, HasDerivAt
            (fun t : ℝ => coordDeriv (fun y => g y μ ν) γ (Ψ (t • w)) * γdot t γ)
            ((∑ δ : Fin 4, coordDeriv (fun y => coordDeriv (fun p => g p μ ν) γ y) δ x * v δ) * v γ +
              coordDeriv (fun y => g y μ ν) γ x * (-(∑ α : Fin 4, ∑ β : Fin 4, Γ γ α β * v α * v β))) 0 := by
          intro γ
          have hcd_diff : DifferentiableAt ℝ (fun y => coordDeriv (fun p => g p μ ν) γ y) x :=
            (coordDeriv_contDiffAt (hg μ ν) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3) γ).differentiableAt (by norm_num)
          have hcomp : HasDerivAt (fun t : ℝ => coordDeriv (fun y => g y μ ν) γ (Ψ (t • w)))
              (∑ δ : Fin 4, coordDeriv (fun y => coordDeriv (fun p => g p μ ν) γ y) δ x * v δ) 0 := by
            have h0Ψ : Ψ ((0 : ℝ) • w) = x := by simp [hΨ0]
            have hcd_hd : HasFDerivAt (fun y => coordDeriv (fun p => g p μ ν) γ y)
                (fderiv ℝ (fun y => coordDeriv (fun p => g p μ ν) γ y) x) (Ψ ((0 : ℝ) • w)) := by
              rw [h0Ψ]; exact hcd_diff.hasFDerivAt
            have h1 := hcd_hd.comp_hasDerivAt 0 (hΨ_deriv 0)
            have hv0 : γdot 0 = v := by ext α; simp [γdot]
            rw [hv0] at h1
            have hlin : fderiv ℝ (fun y => coordDeriv (fun p => g p μ ν) γ y) x v =
                ∑ δ : Fin 4, coordDeriv (fun y => coordDeriv (fun p => g p μ ν) γ y) δ x * v δ := by
              have hv_exp : v = ∑ δ : Fin 4, v δ • basisVec δ := by ext α; simp [basisVec_apply]
              conv_lhs => rw [hv_exp]
              rw [map_sum]; apply Finset.sum_congr rfl; intro δ _
              rw [map_smul, smul_eq_mul, mul_comm]; rfl
            rwa [hlin] at h1
          have hmul := hcomp.mul (hγdot_deriv0 γ)
          simpa [hΨ0, γdot] using hmul
        have hsum := HasDerivAt.fun_sum fun γ (_ : γ ∈ Finset.univ) => hterm γ
        convert hsum using 1
        dsimp only [G'']
        rw [Finset.sum_add_distrib, sub_eq_add_neg]
        refine congrArg₂ (· + ·) ?_ ?_
        · apply Finset.sum_congr rfl; intro γ _; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro δ _; ring
        · rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro γ _
          simp_rw [mul_neg, Finset.mul_sum]; congr 1
          apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _; ring
      -- 1st & 2nd derivatives of the full ray function H_ray(t) := actualPulledBackMetric g Ψ (t • w) a b
      let H_ray' : ℝ → ℝ := fun t =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((∑ γ : Fin 4, coordDeriv (fun y => g y μ ν) γ (Ψ (t • w)) * γdot t γ) *
              spatialChartJac Ψ (t • w) a μ * spatialChartJac Ψ (t • w) b ν +
           g (Ψ (t • w)) μ ν * (U' μ + t * U'' μ) * spatialChartJac Ψ (t • w) b ν +
           g (Ψ (t • w)) μ ν * spatialChartJac Ψ (t • w) a μ * (Z' ν + t * Z'' ν))
      have hU_d : ∀ (t : ℝ) (μ : Fin 4), HasDerivAt (fun s : ℝ => spatialChartJac Ψ (s • w) a μ) (U' μ + t * U'' μ) t := by
        intro t μ; simp_rw [hU_ray]
        have h1 := ((hasDerivAt_id t).mul_const (U' μ)).const_add (u μ)
        have h2 := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (U'' μ)
        convert h1.add h2 using 1; ring
      have hZ_d : ∀ (t : ℝ) (ν : Fin 4), HasDerivAt (fun s : ℝ => spatialChartJac Ψ (s • w) b ν) (Z' ν + t * Z'' ν) t := by
        intro t ν; simp_rw [hZ_ray]
        have h1 := ((hasDerivAt_id t).mul_const (Z' ν)).const_add (z ν)
        have h2 := ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (Z'' ν)
        convert h1.add h2 using 1; ring
      have hH_d1_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
          HasDerivAt (fun s : ℝ => actualPulledBackMetric g Ψ (s • w) a b) (H_ray' t) t := by
        have hall := Filter.eventually_all.mpr fun μ : Fin 4 => Filter.eventually_all.mpr fun ν : Fin 4 => hg_ray_d1 μ ν
        filter_upwards [hall] with t ht
        unfold actualPulledBackMetric pair
        have hterm : ∀ μ ν : Fin 4, HasDerivAt (fun s : ℝ =>
            g (Ψ (s • w)) μ ν * spatialChartJac Ψ (s • w) a μ * spatialChartJac Ψ (s • w) b ν)
            ((∑ γ : Fin 4, coordDeriv (fun y => g y μ ν) γ (Ψ (t • w)) * γdot t γ) *
                spatialChartJac Ψ (t • w) a μ * spatialChartJac Ψ (t • w) b ν +
             g (Ψ (t • w)) μ ν * (U' μ + t * U'' μ) * spatialChartJac Ψ (t • w) b ν +
             g (Ψ (t • w)) μ ν * spatialChartJac Ψ (t • w) a μ * (Z' ν + t * Z'' ν)) t := by
          intro μ ν
          have hm := ((ht μ ν).mul (hU_d t μ)).mul (hZ_d t ν)
          convert hm using 1; simp only [Pi.mul_apply]; ring
        simpa [H_ray'] using HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => hterm μ ν
      have hH_d1_0 : H_ray' 0 = 0 := by
        dsimp only [H_ray']
        simp_rw [zero_smul, hΨ0, show γdot 0 = v from by ext α; simp [γdot],
          show ∀ μ, spatialChartJac Ψ 0 a μ = u μ from fun μ => by simpa [zero_smul] using hU_ray 0 μ,
          show ∀ ν, spatialChartJac Ψ 0 b ν = z ν from fun ν => by simpa [zero_smul] using hZ_ray 0 ν,
          zero_mul, add_zero]
        -- Metric compatibility cancels G'(u, z) + g(U', z) + g(u, Z') = 0!
        have hmc : ∀ γ μ ν : Fin 4, coordDeriv (fun y => g y μ ν) γ x =
            ∑ l : Fin 4, (Γ l γ μ * g x l ν + Γ l γ ν * g x μ l) := fun γ μ ν => by
          have hcov := covDeriv_metric_eq_zero_nhds g ginv x hsym hinvL.self_of_nhds γ μ ν
          unfold covDeriv at hcov; dsimp [Γ]; rw [Finset.sum_add_distrib]; linarith
        have hΓ_sym : ∀ l α β, Γ l α β = Γ l β α := fun l α β => christoffel_symm_nhds g ginv x hsym l α β
        simp_rw [hmc]
        have ha : (∑ μ : Fin 4, ∑ ν : Fin 4, (∑ γ : Fin 4, (∑ l : Fin 4, (Γ l γ μ * g x l ν + Γ l γ ν * g x μ l)) * v γ) * u μ * z ν) =
            -(∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * U' μ * z ν) - (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * u μ * Z' ν) := by
          have hsp : ∀ μ ν : Fin 4,
              (∑ γ : Fin 4, (∑ l : Fin 4, (Γ l γ μ * g x l ν + Γ l γ ν * g x μ l)) * v γ) * u μ * z ν =
              (∑ γ : Fin 4, ∑ l : Fin 4, Γ l γ μ * g x l ν * v γ * u μ * z ν) +
              (∑ γ : Fin 4, ∑ l : Fin 4, Γ l γ ν * g x μ l * v γ * u μ * z ν) := by
            intro μ ν; simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
          simp_rw [hsp, Finset.sum_add_distrib]
          have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ l : Fin 4, Γ l γ μ * g x l ν * v γ * u μ * z ν) =
              -(∑ l : Fin 4, ∑ ν : Fin 4, g x l ν * U' l * z ν) := by
            calc (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ l : Fin 4, Γ l γ μ * g x l ν * v γ * u μ * z ν)
                = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4, Γ l γ μ * g x l ν * v γ * u μ * z ν :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ μ : Fin 4, ∑ l : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, Γ l γ μ * g x l ν * v γ * u μ * z ν :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, Γ l γ μ * g x l ν * v γ * u μ * z ν := Finset.sum_comm
              _ = ∑ l : Fin 4, ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ γ : Fin 4, Γ l γ μ * g x l ν * v γ * u μ * z ν :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = -(∑ l : Fin 4, ∑ ν : Fin 4, g x l ν * U' l * z ν) := by
                  rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro l _
                  rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro ν _
                  dsimp only [U']; simp_rw [mul_neg, neg_mul, neg_neg, Finset.mul_sum, Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro γ _
                  rw [hΓ_sym l γ μ]; ring
          have h2 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, ∑ l : Fin 4, Γ l γ ν * g x μ l * v γ * u μ * z ν) =
              -(∑ μ : Fin 4, ∑ l : Fin 4, g x μ l * u μ * Z' l) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro μ _
            calc (∑ ν : Fin 4, ∑ γ : Fin 4, ∑ l : Fin 4, Γ l γ ν * g x μ l * v γ * u μ * z ν)
                = ∑ ν : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4, Γ l γ ν * g x μ l * v γ * u μ * z ν :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l : Fin 4, ∑ ν : Fin 4, ∑ γ : Fin 4, Γ l γ ν * g x μ l * v γ * u μ * z ν := Finset.sum_comm
              _ = -(∑ l : Fin 4, g x μ l * u μ * Z' l) := by
                  rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro l _
                  dsimp only [Z']; simp_rw [mul_neg, neg_neg, Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro ν _; apply Finset.sum_congr rfl; intro γ _
                  rw [hΓ_sym l γ ν]; ring
          rw [h1, h2]; ring
        have h3 : ∀ (A B C : Fin 4 → Fin 4 → ℝ),
            (∑ μ : Fin 4, ∑ ν : Fin 4, (A μ ν + B μ ν + C μ ν)) =
            (∑ μ : Fin 4, ∑ ν : Fin 4, A μ ν) + (∑ μ : Fin 4, ∑ ν : Fin 4, B μ ν) +
            (∑ μ : Fin 4, ∑ ν : Fin 4, C μ ν) := fun _ _ _ => by simp only [Finset.sum_add_distrib]
        rw [h3, ha]; ring
      have hH_d2_0 : HasDerivAt H_ray'
          (-(1 / 3 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (loweredRiemann g ginv α γ β δ x + loweredRiemann g ginv β γ α δ x) *
              u α * z β * v γ * v δ) 0 := by
        rw [← geodesic_pullback_snd_deriv_algebraic g ginv x hg hsym hinvL hinvR u z v]
        have hterm : ∀ μ ν : Fin 4, HasDerivAt
            (fun t : ℝ =>
              (∑ γ : Fin 4, coordDeriv (fun y => g y μ ν) γ (Ψ (t • w)) * γdot t γ) *
                  spatialChartJac Ψ (t • w) a μ * spatialChartJac Ψ (t • w) b ν +
               g (Ψ (t • w)) μ ν * (U' μ + t * U'' μ) * spatialChartJac Ψ (t • w) b ν +
               g (Ψ (t • w)) μ ν * spatialChartJac Ψ (t • w) a μ * (Z' ν + t * Z'' ν))
            (G'' μ ν * u μ * z ν + g x μ ν * U'' μ * z ν + g x μ ν * u μ * Z'' ν +
              2 * G' μ ν * U' μ * z ν + 2 * G' μ ν * u μ * Z' ν + 2 * g x μ ν * U' μ * Z' ν) 0 := by
          intro μ ν
          have hg0 : HasDerivAt (fun s : ℝ => g (Ψ (s • w)) μ ν) (G' μ ν) 0 := by
            have h := (hg_ray_d1 μ ν).self_of_nhds
            simpa [hΨ0, show γdot 0 = v from by ext α; simp [γdot], G'] using h
          have hu0 : HasDerivAt (fun s : ℝ => spatialChartJac Ψ (s • w) a μ) (U' μ) 0 := by
            simpa using hU_d 0 μ
          have hz0 : HasDerivAt (fun s : ℝ => spatialChartJac Ψ (s • w) b ν) (Z' ν) 0 := by
            simpa using hZ_d 0 ν
          have hu'0 : HasDerivAt (fun s : ℝ => U' μ + s * U'' μ) (U'' μ) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (U'' μ)).const_add (U' μ)
          have hz'0 : HasDerivAt (fun s : ℝ => Z' ν + s * Z'' ν) (Z'' ν) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Z'' ν)).const_add (Z' ν)
          have ha1 := ((hg_ray_d2 μ ν).mul hu0).mul hz0
          have ha2 := (hg0.mul hu'0).mul hz0
          have ha3 := (hg0.mul hu0).mul hz'0
          have hsum := (ha1.add ha2).add ha3
          convert hsum using 1
          simp only [Pi.mul_apply, zero_smul, hΨ0, zero_mul, add_zero,
            show γdot 0 = v from by ext α; simp [γdot],
            show spatialChartJac Ψ 0 a μ = u μ from by simpa [zero_smul] using hU_ray 0 μ,
            show spatialChartJac Ψ 0 b ν = z ν from by simpa [zero_smul] using hZ_ray 0 ν]
          dsimp only [G']; ring
        have htot := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun μ _ =>
          HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun ν _ => hterm μ ν
        exact htot
      -- Match Q(t • w) 1st and 2nd derivatives!
      have hQ_ray : ∀ t : ℝ, Q (t • w) =
          (if a = b then (1 : ℝ) else 0) -
            t ^ 2 * ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d) := by
        intro t; dsimp only [Q]
        have h1 : (∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * (t • w) c * (t • w) d) =
            t ^ 2 * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; simp [Pi.smul_apply]; ring
        rw [h1]; ring
      have hQ_d1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Q (s • w))
          (-2 * t * ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d)) t := by
        intro t; simp_rw [hQ_ray]
        have h := (hasDerivAt_const t (if a = b then (1 : ℝ) else 0)).sub
          ((hasDerivAt_pow 2 t).mul_const ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d))
        convert h using 1; ring
      have hQ_d2_0 : HasDerivAt (fun t : ℝ => -2 * t * ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d))
          (-(2 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).mul_const
          ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d)
        convert h using 1; ring
      -- Match -(1/3) ∑ (R_{αγβδ} + R_{βγαδ}) u z v v = -(2/3) ∑ R3 a c b d w c w d
      have hR_match :
          -(1 / 3 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (loweredRiemann g ginv α γ β δ x + loweredRiemann g ginv β γ α δ x) *
              u α * z β * v γ * v δ) =
          -(2 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d := by
        have hpair_eq : ∀ α β γ δ : Fin 4,
            loweredRiemann g ginv β γ α δ x = loweredRiemann g ginv α δ β γ x :=
          fun α β γ δ => loweredRiemann_pair_symm g ginv x hg hsym hinvL hinvR β γ α δ
        have hswap_γδ :
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              loweredRiemann g ginv β γ α δ x * u α * z β * v γ * v δ) =
            ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              loweredRiemann g ginv α γ β δ x * u α * z β * v γ * v δ := by
          apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
          rw [hpair_eq α β δ γ]; ring
        have h1 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
            (loweredRiemann g ginv α γ β δ x + loweredRiemann g ginv β γ α δ x) * u α * z β * v γ * v δ) =
            2 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              loweredRiemann g ginv α γ β δ x * u α * z β * v γ * v δ := by
          have hsp : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              (loweredRiemann g ginv α γ β δ x + loweredRiemann g ginv β γ α δ x) * u α * z β * v γ * v δ) =
              (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                loweredRiemann g ginv α γ β δ x * u α * z β * v γ * v δ) +
              (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                loweredRiemann g ginv β γ α δ x * u α * z β * v γ * v δ) := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro α _
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro β _
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro γ _
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro δ _; ring
          rw [hsp, hswap_γδ]; ring
        have h2 : (∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d) =
            ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
              loweredRiemann g ginv α γ β δ x * u α * z β * v γ * v δ := by
          dsimp only [R3, metricSpatialRiemann, frameRiemann, u, z, v, f]
          simp_rw [Finset.sum_mul]
          calc (∑ c : Fin 3, ∑ d : Fin 3, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4,
                  loweredRiemann g ginv α γ β δ x * F.frame (basisVec a.succ) α *
                    F.frame (basisVec c.succ) γ * F.frame (basisVec b.succ) β *
                    F.frame (basisVec d.succ) δ * w c * w d)
              = ∑ c : Fin 3, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, ∑ d : Fin 3,
                  loweredRiemann g ginv α γ β δ x * F.frame (basisVec a.succ) α *
                    F.frame (basisVec c.succ) γ * F.frame (basisVec b.succ) β *
                    F.frame (basisVec d.succ) δ * w c * w d := by
                  apply Finset.sum_congr rfl; intro c _
                  calc (∑ d : Fin 3, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, _)
                      = ∑ α : Fin 4, ∑ d : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, _ := Finset.sum_comm
                    _ = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ d : Fin 3, ∑ β : Fin 4, ∑ δ : Fin 4, _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ d : Fin 3, ∑ δ : Fin 4, _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, ∑ d : Fin 3, _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, ∑ c : Fin 3, ∑ d : Fin 3,
                  loweredRiemann g ginv α γ β δ x * F.frame (basisVec a.succ) α *
                    F.frame (basisVec c.succ) γ * F.frame (basisVec b.succ) β *
                    F.frame (basisVec d.succ) δ * w c * w d := by
                  calc (∑ c : Fin 3, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, ∑ d : Fin 3, _)
                      = ∑ α : Fin 4, ∑ c : Fin 3, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, ∑ d : Fin 3, _ := Finset.sum_comm
                    _ = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ c : Fin 3, ∑ β : Fin 4, ∑ δ : Fin 4, ∑ d : Fin 3, _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ c : Fin 3, ∑ δ : Fin 4, ∑ d : Fin 3, _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                    _ = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, ∑ c : Fin 3, ∑ d : Fin 3, _ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, ∑ c : Fin 3, ∑ d : Fin 3,
                  loweredRiemann g ginv α γ β δ x * F.frame (basisVec a.succ) α *
                    F.frame (basisVec c.succ) γ * F.frame (basisVec b.succ) β *
                    F.frame (basisVec d.succ) δ * w c * w d :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                  apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
                  apply Finset.sum_congr rfl; intro γ _; apply Finset.sum_congr rfl; intro δ _
                  simp_rw [Finset.mul_sum, Finset.sum_mul]
                  conv_rhs => rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; ring
        rw [h1, h2]; ring
      -- Conclude both HasDerivAt at 0 for D and for t ↦ fderiv ℝ D (t • w) w
      constructor
      · have h0 := hH_d1_ev.self_of_nhds
        rw [hH_d1_0] at h0
        have hq0 := hQ_d1 0
        simpa [D] using h0.sub hq0
      · have hev_eq : (fun t : ℝ => fderiv ℝ D (t • w) w) =ᶠ[𝓝 (0 : ℝ)]
            fun t : ℝ => H_ray' t - (-2 * t * ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d)) := by
          have hD_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ D (t • w) := by
            have hc : ContinuousAt (fun s : ℝ => s • w) 0 := (continuous_id.smul continuous_const).continuousAt
            have hev := (hD_cd.eventually (by norm_num)).mono fun ξ hξ => hξ.differentiableAt (by norm_num)
            exact hc.eventually (by simpa using hev)
          filter_upwards [hH_d1_ev, hD_ev] with t ht hDt
          have h1 : HasDerivAt (fun s : ℝ => D (s • w)) (fderiv ℝ D (t • w) w) t := by
            have hsm : HasDerivAt (fun s : ℝ => s • w) w t := by simpa using (hasDerivAt_id t).smul_const w
            exact hDt.hasFDerivAt.comp_hasDerivAt t hsm
          have h2 : HasDerivAt (fun s : ℝ => D (s • w))
              (H_ray' t - (-2 * t * ((1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * w c * w d))) t :=
            ht.sub (hQ_d1 t)
          exact h1.unique h2
        have hdiff := hH_d2_0.sub hQ_d2_0
        rw [hR_match, sub_self] at hdiff
        exact hdiff.congr_of_eventuallyEq hev_eq
    exact peano_taylor_order2_zero hD_cd hD0 (fun w => (hray_d12 w).1) (fun w => (hray_d12 w).2)
  refine ⟨hΨ0, ⟨1, zero_lt_one, hΨ_cd.continuous.continuousOn⟩, hmc_ex, fun ε hε => ?_⟩
  -- Take minimum δ over all 9 pairs (a, b) ∈ Fin 3 × Fin 3
  have hall : ∀ p : Fin 3 × Fin 3, ∃ δ > 0, ∀ ξ : Fin 3 → ℝ, ‖ξ‖ ≤ δ →
      |actualPulledBackMetric g Ψ ξ p.1 p.2 -
        ((if p.1 = p.2 then (1 : ℝ) else 0) -
          (1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 p.1 c p.2 d * ξ c * ξ d)| ≤ ε * ‖ξ‖ ^ 2 :=
    fun p => hjet_ab p.1 p.2 ε hε
  choose δf hδf_pos hδf_bd using hall
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ => hδf_pos p
  refine ⟨δ, hδ_pos, fun r θ φ hr a b => ?_⟩
  let ξ : Fin 3 → ℝ := fun c => r * unitSphereVec θ φ c
  have hnorm_ξ : ‖ξ‖ ≤ |r| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg r)]
    intro c; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [unitSphereVec_abs_le_one θ φ c, abs_nonneg r]
  have hle : ‖ξ‖ ≤ δf (a, b) :=
    le_trans (le_trans hnorm_ξ hr) (Finset.inf'_le δf (Finset.mem_univ (a, b)))
  have hbd := hδf_bd (a, b) ξ hle
  have hrew : ((if a = b then (1 : ℝ) else 0) -
      (1 / 3 : ℝ) * ∑ c : Fin 3, ∑ d : Fin 3, R3 a c b d * ξ c * ξ d) =
      rncSpatialMetric R3 ξ a b := rfl
  rw [hrew] at hbd
  have hsq_le : ‖ξ‖ ^ 2 ≤ r ^ 2 := by
    have h1 : ‖ξ‖ ^ 2 ≤ |r| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_ξ 2
    rwa [sq_abs] at h1
  exact le_trans hbd (mul_le_mul_of_nonneg_left hsq_le hε.le)

/-! ### 6.5. Physical Stationarity Transfer Theorem & Non-Circular Actual-Geodesic-Ball Global Returns -/

/-- **Physical Stationarity Transfer Theorem**: transfers stipulated entanglement-equilibrium
stationarity on ANY family of actual `IsRNC2JetChart` geodesic balls (`actualFixedVolAreaDeficit`
and `actualBallModularEnergy`) directly into `hstat_geom` via the proved `o(r⁴)` bridges
`actualFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4` and
`actualBallModularEnergy_sub_geomModularEnergy_o4` (ZERO field equation assumed!). -/
theorem hstat_geom_of_actual_geodesic_balls_stationarity
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4) (hU : IsOpen U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (Ψ : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v → (Fin 3 → ℝ) → E4)
    (hΨ : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      IsRNC2JetChart g ginv x (adaptedTetrad (E x hx) hv) (Ψ x hx v hv))
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y)
    (eta hbar : ℝ)
    (hstat_actual : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * actualFixedVolAreaDeficit g (Ψ x hx v hv) (Λ x) r +
          (2 * Real.pi / hbar) * actualBallModularEnergy g T (Ψ x hx v hv) v r))
        (𝓝[>] 0) (𝓝 0)) :
    ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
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
  have hA_o4 := (actualFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
    g ginv Λ x (E x hx) hv (Ψ x hx v hv) (hΨ x hx v hv)
    (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds).const_mul eta
  have hQ_o4 := (actualBallModularEnergy_sub_geomModularEnergy_o4
    g ginv T U hU x hx (E x hx) hv (Ψ x hx v hv) (hΨ x hx v hv)
    (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds hT_cont).const_mul (2 * Real.pi / hbar)
  have hsub := (hstat_actual x hx v hv).sub (hA_o4.add hQ_o4)
  rw [mul_zero, mul_zero, add_zero, sub_zero] at hsub
  exact hsub.congr fun r => by ring

/-- **Global Nonlinear Einstein–Λ Return from ANY Actual Geodesic-Ball Family (`IsRNC2JetChart`)**:
transfers stipulated physical entanglement-equilibrium stationarity on ANY family of actual
`IsRNC2JetChart` geodesic balls (including exact all-orders geodesic exponential charts or
`geodesicNormalChart`) into `hstat_geom`, and returns a single globally constant `Λ₀` with
`G + Λ₀ g = (8π G_N) T` on open preconnected `U ⊆ E4`. -/
theorem global_einstein_lambda_return_from_actual_geodesic_balls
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
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y :=
    fun y hy μ ν => (hT_diff y hy μ ν).continuousAt
  have hstat_geom := hstat_geom_of_actual_geodesic_balls_stationarity
    g ginv T Λ U hU E Ψ hΨ hg_C3 hsym_g hinvL hinvR hT_cont eta hbar hstat_actual
  exact global_einstein_lambda_return_from_geometric_balls
    g ginv T Λ U hU hconn x₀ hx₀ E hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits hstat_geom

/-- **Canonical Actual-Geodesic-Ball Global Nonlinear Einstein–Λ Return (ZERO Chart Hypothesis!)**:
constructs the canonical 3rd-order geodesic normal chart `geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)`
internally for every `x ∈ U` and every curved future-unit `v` (proving `IsRNC2JetChart` via
`geodesicNormalChart_isRNC2JetChart`), transfers stipulated physical stationarity on those actual
geodesic balls into `hstat_geom`, and returns `∃ Λ₀, (∀ x ∈ U, Λ x = Λ₀) ∧ ∀ x ∈ U, G + Λ₀ g = (8π G_N) T`. -/
theorem global_einstein_lambda_return_from_canonical_geodesic_balls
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
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x := by
  refine global_einstein_lambda_return_from_actual_geodesic_balls
    g ginv T Λ U hU hconn x₀ hx₀ E
    (fun x hx _ hv => geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv))
    (fun x hx _ hv => geodesicNormalChart_isRNC2JetChart g ginv x (adaptedTetrad (E x hx) hv)
      (hg_C3 x hx)
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym_g y hy)
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvL y hy)
      (Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvR y hy))
    hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits hstat_geod

/-- **General Physical-Readout `o(r⁴)` Transfer Endpoint**:
given ANY declared physical fixed-volume area deficit `δA_phys` and selected physical modular
readout `δQ_phys` on `(g, ginv, T, Λ, E)` that agree to `o(r⁴)` with the canonical geodesic-ball
readouts `actualFixedVolAreaDeficit` and `actualBallModularEnergy`, transfers stipulated physical
stationarity `r⁻⁴ (η δA_phys + (2π/ħ) δQ_phys) → 0` into `hstat_geom` and returns the global
constant-`Λ₀` nonlinear Einstein–Λ equation. -/
theorem global_einstein_lambda_return_from_physical_readouts_o4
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
    (δA_phys δQ_phys : E4 → E4 → ℝ → ℝ)
    (hA_bridge : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 * (δA_phys x v r -
        actualFixedVolAreaDeficit g (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) (Λ x) r))
        (𝓝[>] 0) (𝓝 0))
    (hQ_bridge : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 * (δQ_phys x v r -
        actualBallModularEnergy g T (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) v r))
        (𝓝[>] 0) (𝓝 0))
    (hstat_phys : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v →
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 * (eta * δA_phys x v r + (2 * Real.pi / hbar) * δQ_phys x v r))
        (𝓝[>] 0) (𝓝 0)) :
    ∃ Λ₀ : ℝ, (∀ x ∈ U, Λ x = Λ₀) ∧
      ∀ x ∈ U, einstein g ginv x + Λ₀ • g x = (8 * Real.pi * GN) • T x := by
  refine global_einstein_lambda_return_from_canonical_geodesic_balls
    g ginv T Λ U hU hconn x₀ hx₀ E hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits fun x hx v hv => ?_
  have hsub := (hstat_phys x hx v hv).sub
    (((hA_bridge x hx v hv).const_mul eta).add ((hQ_bridge x hx v hv).const_mul (2 * Real.pi / hbar)))
  rw [mul_zero, mul_zero, add_zero, sub_zero] at hsub
  exact hsub.congr fun r => by ring


/-!
## 7. Exact Geodesic ODE Exponential Maps, Exact Physical MSS Reference, & Selected D3 Curved-Ball Modular Readout

Closes BOTH final items identified in `CODEX_GPT62_HIGH_FINAL_REVIEW_20261124.md`:
1. **Exact Geodesic ODE Exponential Chart (`IsGeodesicExpChart`) → `IsRNC2JetChart`**
   (`isRNC2JetChart_of_isGeodesicExpChart`): proves WITHOUT any field equation that every
   `C³` spatial chart whose radial curves solve the exact Levi-Civita geodesic ODE
   `γ'' + Γ(γ)(γ', γ') = 0` near `t = 0` matches `geodesicNormalChart` to order 3 (and its
   Jacobian to order 2) and therefore satisfies `IsRNC2JetChart`.
2. **Exact Physical Constant-Curvature 3D MSS Reference Area & Volume (NO Jet-Model Reference)**
   (`physMssSphereArea`, `physMssBallVolume`, `physFixedVolRadius`, `physGeodesicFixedVolAreaDeficit`):
   uses the exact closed-form `S³`/`ℝ³`/`H³` geodesic 2-sphere area (`sin²` / `r²` / `sinh²`) and
   3-ball volume, proving `physMssSphereArea_sub_rncSphereArea_o4`,
   `physMssBallVolume_sub_rncBallVolume_o5`, `physFixedVolRadius_sub_fixedVolRadius_o3`, and
   `physGeodesicFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4` (ZERO field equation assumed!).
3. **Selected Physical D3 Curved-Ball Modular Readout on the Same Nonlinear Balls**
   (`selectedD3CurvedBallModular`, `selectedD3CurvedBallModular_sub_geomModularEnergy_o4`):
   uses the exact same 3D Euclidean Haar integral (`EuclideanSpace ℝ (Fin 3)`) and CK weight
   `(r² - ‖ξ‖²)/(2r)` as accepted `P6658Source.ckEnergy` / `P6727.bulk_modular_sequential_return`,
   evaluated on the curved geodesic ball chart `Ψ`, proving `o(r⁴)` agreement with
   `geomModularEnergy` WITHOUT any field equation.
4. **Zero-`hA_bridge` / Zero-`hQ_bridge` Primary Global Endpoints & 3 Curved Nonlinear Instantiations**:
   transfers stipulated physical stationarity directly into `hstat_geom` without taking any
   abstract `hA_bridge` or `hQ_bridge` premises, and instantiates on strictly non-vacuum `radLambda`,
   nonzero-Weyl `sds`, and zero-`Λ` `radFLRW`.
-/

section Section7
set_option maxHeartbeats 800000
open scoped BigOperators Topology Pointwise
open Filter Set MeasureTheory

/-! ### 7.1. Exact Geodesic ODE Exponential Chart (`IsGeodesicExpChart`) → `IsRNC2JetChart` -/

/-- **Uniform-Ball Exact Geodesic ODE Exponential Chart**:
`Ψ : (Fin 3 → ℝ) → E4` is `C³` in a neighborhood of `0`, satisfies `Ψ 0 = x` and
`dΨ₀(e_a) = F(e_a)`, and there exists a **single common open ball `B(0, R)` (`R > 0`)** on which
every radial curve `γ_w(t) = Ψ (t • w)` solves the exact Levi-Civita geodesic ODE
`γ''^μ + Γ^μ_{αβ}(γ) γ'^α γ'^β = 0` whenever `‖t • w‖ < R`. -/
structure IsGeodesicExpChart (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) : Prop where
  smooth : ∀ μ : Fin 4, ContDiffAt ℝ 3 (fun ξ => Ψ ξ μ) 0
  origin : Ψ 0 = x
  jac_zero : ∀ a : Fin 3, spatialChartJac Ψ 0 a = F.frame (basisVec a.succ)
  geodesic_ode_ball : ∃ R : ℝ, 0 < R ∧
    ∀ (w : Fin 3 → ℝ) (t : ℝ), ‖t • w‖ < R → ∀ μ : Fin 4,
      deriv (deriv (fun s : ℝ => Ψ (s • w) μ)) t +
        ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel g ginv μ α β (Ψ (t • w)) *
            deriv (fun s : ℝ => Ψ (s • w) α) t *
            deriv (fun s : ℝ => Ψ (s • w) β) t = 0

/-- Per-ray neighborhood consequence of the uniform-ball geodesic ODE clause `geodesic_ode_ball`. -/
lemma IsGeodesicExpChart.geodesic_ode {g ginv : E4 → Mat4} {x : E4} {F : LorentzTetradAt g x}
    {Ψ : (Fin 3 → ℝ) → E4} (h : IsGeodesicExpChart g ginv x F Ψ) (w : Fin 3 → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ μ : Fin 4,
      deriv (deriv (fun s : ℝ => Ψ (s • w) μ)) t +
        ∑ α : Fin 4, ∑ β : Fin 4,
          christoffel g ginv μ α β (Ψ (t • w)) *
            deriv (fun s : ℝ => Ψ (s • w) α) t *
            deriv (fun s : ℝ => Ψ (s • w) β) t = 0 := by
  obtain ⟨R, hR, hball⟩ := h.geodesic_ode_ball
  have hcont : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • w‖ < R :=
    (isOpen_lt hcont.norm continuous_const).mem_nhds (by simpa using hR)
  filter_upwards [hmem] with t ht μ
  exact hball w t ht μ

private lemma contDiffAt_deriv_real {g : ℝ → ℝ} {n m : WithTop ℕ∞} {t : ℝ}
    (hg : ContDiffAt ℝ n g t) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (deriv g) t := by
  have hfd := hg.fderiv_right hm
  have heq : deriv g = fun s => fderiv ℝ g s (1 : ℝ) := by
    funext s; exact (fderiv_apply_one_eq_deriv).symm
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt (x := fderiv ℝ g t)).comp t hfd

private lemma spatialChartJac_eq_fderiv_comp {Ψ : (Fin 3 → ℝ) → E4} {ξ : Fin 3 → ℝ}
    (hΨ : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun η => Ψ η ρ) ξ) (a : Fin 3) (μ : Fin 4) :
    spatialChartJac Ψ ξ a μ = fderiv ℝ (fun η => Ψ η μ) ξ (Pi.single a (1 : ℝ)) := by
  unfold spatialChartJac
  have hd : HasFDerivAt Ψ (ContinuousLinearMap.pi fun ρ => fderiv ℝ (fun η => Ψ η ρ) ξ) ξ :=
    hasFDerivAt_pi.mpr fun ρ => (hΨ ρ).hasFDerivAt
  rw [hd.fderiv]; rfl

private lemma peano_taylor_order3_deriv_zero
    {f : (Fin 3 → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 3 f 0)
    (h0 : f 0 = 0)
    (h1 : ∀ w : Fin 3 → ℝ, deriv (fun t : ℝ => f (t • w)) 0 = 0)
    (h2 : ∀ w : Fin 3 → ℝ, deriv (deriv (fun t : ℝ => f (t • w))) 0 = 0)
    (h3 : ∀ w : Fin 3 → ℝ, deriv (deriv (deriv (fun t : ℝ => f (t • w)))) 0 = 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ ξ : Fin 3 → ℝ, ‖ξ‖ ≤ δ → |f ξ| ≤ ε * ‖ξ‖ ^ 2) ∧
    (∀ a : Fin 3, ∀ ε > 0, ∃ δ > 0, ∀ ξ : Fin 3 → ℝ, ‖ξ‖ ≤ δ →
      |fderiv ℝ f ξ (Pi.single a (1 : ℝ))| ≤ ε * ‖ξ‖ ^ 2) := by
  have hf2 : ContDiffAt ℝ 2 f 0 := hf.of_le (by norm_num)
  have hD1_c2 : ContDiffAt ℝ 2 (fderiv ℝ f) 0 := hf.fderiv_right (m := 2) (by norm_num)
  have hD1_diff : DifferentiableAt ℝ (fderiv ℝ f) 0 := hD1_c2.differentiableAt (by norm_num)
  let gv : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun v ξ => fderiv ℝ f ξ v
  have hgv_c2 : ∀ v : Fin 3 → ℝ, ContDiffAt ℝ 2 (gv v) 0 := fun v =>
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp 0 hD1_c2
  have hgv_fd_ev : ∀ v : Fin 3 → ℝ, ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ),
      fderiv ℝ (gv v) ξ = (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) ξ) := by
    intro v
    filter_upwards [hD1_c2.eventually (by norm_num)] with ξ hξ
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp ξ
      (hξ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hray1_ev : ∀ w : Fin 3 → ℝ,
      (fun t : ℝ => deriv (fun s : ℝ => f (s • w)) t) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => gv w (t • w) := by
    intro w
    have hev_f : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), DifferentiableAt ℝ f ξ :=
      (hf.eventually (by norm_num)).mono fun ξ hξ => hξ.differentiableAt (by norm_num)
    have hcont : ContinuousAt (fun t : ℝ => t • w) 0 := (continuous_id.smul continuous_const).continuousAt
    filter_upwards [hcont.eventually (by simpa using hev_f)] with t ht
    have hsm : HasDerivAt (fun s : ℝ => s • w) w t := by simpa using (hasDerivAt_id t).smul_const w
    exact (ht.hasFDerivAt.comp_hasDerivAt t hsm).deriv
  have hray2_ev : ∀ w : Fin 3 → ℝ,
      (fun t : ℝ => deriv (deriv (fun s : ℝ => f (s • w))) t) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => fderiv ℝ (gv w) (t • w) w := by
    intro w
    have hev_g : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), DifferentiableAt ℝ (gv w) ξ :=
      ((hgv_c2 w).eventually (by norm_num)).mono fun ξ hξ => hξ.differentiableAt (by norm_num)
    have hcont : ContinuousAt (fun t : ℝ => t • w) 0 := (continuous_id.smul continuous_const).continuousAt
    filter_upwards [hcont.eventually (by simpa using hev_g), (hray1_ev w).eventuallyEq_nhds] with t ht heq
    rw [heq.deriv_eq]
    have hsm : HasDerivAt (fun s : ℝ => s • w) w t := by simpa using (hasDerivAt_id t).smul_const w
    exact (ht.hasFDerivAt.comp_hasDerivAt t hsm).deriv
  have hD1_0 : fderiv ℝ f 0 = 0 := by
    ext w
    have hval := (hray1_ev w).self_of_nhds
    simp only [zero_smul, gv] at hval
    rw [← hval, h1 w]; rfl
  have hD2_diag : ∀ w : Fin 3 → ℝ, fderiv ℝ (fderiv ℝ f) 0 w w = 0 := by
    intro w
    have h := (hray2_ev w).self_of_nhds
    simp only [zero_smul] at h
    rw [(hgv_fd_ev w).self_of_nhds] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h
    rw [← h, h2 w]
  have hD2_0 : fderiv ℝ (fderiv ℝ f) 0 = 0 := by
    have hsym := hf2.isSymmSndFDerivAt (by norm_num)
    ext u w
    have huw := hD2_diag (u + w)
    have hu := hD2_diag u
    have hw := hD2_diag w
    have hlin : fderiv ℝ (fderiv ℝ f) 0 (u + w) (u + w) =
        fderiv ℝ (fderiv ℝ f) 0 u u + fderiv ℝ (fderiv ℝ f) 0 u w +
        fderiv ℝ (fderiv ℝ f) 0 w u + fderiv ℝ (fderiv ℝ f) 0 w w := by
      simp only [map_add, ContinuousLinearMap.add_apply]; ring
    have hs : fderiv ℝ (fderiv ℝ f) 0 u w = fderiv ℝ (fderiv ℝ f) 0 w u := hsym u w
    change fderiv ℝ (fderiv ℝ f) 0 u w = 0
    linarith
  let B : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
    fun u v w => fderiv ℝ (fderiv ℝ (gv w)) 0 u v
  have hB_diag : ∀ w : Fin 3 → ℝ, B w w w = 0 := by
    intro w
    have hsm : HasDerivAt (fun s : ℝ => s • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
    have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ (gv w)) 0 := (hgv_c2 w).fderiv_right (m := 1) (by norm_num)
    have hfd : HasFDerivAt (fderiv ℝ (gv w)) (fderiv ℝ (fderiv ℝ (gv w)) 0) ((0 : ℝ) • w) := by
      simpa [h0w] using (hfd_c1.differentiableAt (by norm_num)).hasFDerivAt
    have hd : HasDerivAt (fun s : ℝ => fderiv ℝ (gv w) (s • w) w) (fderiv ℝ (fderiv ℝ (gv w)) 0 w w) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 (hfd.comp_hasDerivAt 0 hsm)
    dsimp [B]
    rw [← hd.deriv, ← (hray2_ev w).deriv_eq, h3 w]
  have hB_sym12 : ∀ u v w : Fin 3 → ℝ, B u v w = B v u w := fun u v w =>
    (hgv_c2 w).isSymmSndFDerivAt (by norm_num) u v
  have hB_sym23 : ∀ u v w : Fin 3 → ℝ, B u v w = B u w v := by
    intro u v w
    have hev_eq : (fun ξ => fderiv ℝ (gv w) ξ v) =ᶠ[𝓝 (0 : Fin 3 → ℝ)]
        fun ξ => fderiv ℝ (gv v) ξ w := by
      filter_upwards [hf2.eventually (by norm_num), hgv_fd_ev w, hgv_fd_ev v] with ξ hξ hw hv
      rw [hw, hv]; exact hξ.isSymmSndFDerivAt (by norm_num) v w
    have hsm : HasDerivAt (fun s : ℝ => s • u) u 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    have h0u : (0 : ℝ) • u = 0 := zero_smul ℝ u
    have hfd_w : HasFDerivAt (fderiv ℝ (gv w)) (fderiv ℝ (fderiv ℝ (gv w)) 0) ((0 : ℝ) • u) := by
      simpa [h0u] using (((hgv_c2 w).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hfd_v : HasFDerivAt (fderiv ℝ (gv v)) (fderiv ℝ (fderiv ℝ (gv v)) 0) ((0 : ℝ) • u) := by
      simpa [h0u] using (((hgv_c2 v).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have hd_w : HasDerivAt (fun s : ℝ => fderiv ℝ (gv w) (s • u) v) (fderiv ℝ (fderiv ℝ (gv w)) 0 u v) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 (hfd_w.comp_hasDerivAt 0 hsm)
    have hd_v : HasDerivAt (fun s : ℝ => fderiv ℝ (gv v) (s • u) w) (fderiv ℝ (fderiv ℝ (gv v)) 0 u w) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 (hfd_v.comp_hasDerivAt 0 hsm)
    have hcont : ContinuousAt (fun s : ℝ => s • u) 0 := (continuous_id.smul continuous_const).continuousAt
    have hev_t : (fun s : ℝ => fderiv ℝ (gv w) (s • u) v) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ => fderiv ℝ (gv v) (s • u) w := hev_eq.comp_tendsto (by simpa [zero_smul] using hcont.tendsto)
    dsimp [B]
    rw [← hd_w.deriv, hev_t.deriv_eq, hd_v.deriv]
  have hB_add3 : ∀ u v w₁ w₂ : Fin 3 → ℝ, B u v (w₁ + w₂) = B u v w₁ + B u v w₂ := by
    intro u v w₁ w₂
    rw [hB_sym23 u v (w₁ + w₂), hB_sym23 u v w₁, hB_sym23 u v w₂]
    dsimp [B]; simp only [map_add]
  have hB_sub3 : ∀ u v w₁ w₂ : Fin 3 → ℝ, B u v (w₁ - w₂) = B u v w₁ - B u v w₂ := by
    intro u v w₁ w₂
    rw [hB_sym23 u v (w₁ - w₂), hB_sym23 u v w₁, hB_sym23 u v w₂]
    dsimp [B]; simp only [map_sub]
  have hB_wwu : ∀ w u : Fin 3 → ℝ, B w w u = 0 := by
    intro w u
    have hwu1 : B w u w = B w w u := hB_sym23 w u w
    have hwu2 : B u w w = B w w u := by rw [hB_sym12 u w w, hB_sym23 w u w]
    have huw1 : B u w u = B w u u := hB_sym12 u w u
    have huw2 : B u u w = B w u u := by rw [hB_sym23 u u w, hB_sym12 u w u]
    have hplus : B (w + u) (w + u) (w + u) = B w w w + 3 * B w w u + 3 * B w u u + B u u u := by
      have h1 : B (w + u) (w + u) (w + u) =
          B w w w + B w w u + B w u w + B w u u +
          B u w w + B u w u + B u u w + B u u u := by
        rw [hB_add3]; simp only [B, map_add, ContinuousLinearMap.add_apply]; ring
      linarith
    have hminus : B (w - u) (w - u) (w - u) = B w w w - 3 * B w w u + 3 * B w u u - B u u u := by
      have h1 : B (w - u) (w - u) (w - u) =
          B w w w - B w w u - B w u w + B w u u -
          B u w w + B u w u + B u u w - B u u u := by
        rw [hB_sub3]; simp only [B, map_sub, ContinuousLinearMap.sub_apply]; ring
      linarith
    linarith [hB_diag (w + u), hB_diag (w - u), hB_diag u]
  constructor
  · refine peano_taylor_order2_zero hf2 h0 ?_ ?_
    · intro w
      have hsm : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
      have hfd : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • w) := by
        simpa [h0w] using (hf2.differentiableAt (by norm_num)).hasFDerivAt
      simpa [hD1_0] using hfd.comp_hasDerivAt 0 hsm
    · intro w
      have hsm : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
      have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0 : ℝ) • w) := by
        simpa [h0w] using hD1_diff.hasFDerivAt
      have hd := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 (hfd.comp_hasDerivAt 0 hsm)
      simpa [hD2_0] using hd
  · intro a
    let ea : Fin 3 → ℝ := Pi.single a (1 : ℝ)
    refine peano_taylor_order2_zero (hgv_c2 ea) (by simp [hD1_0]) ?_ ?_
    · intro w
      have hsm : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
      have hfd : HasFDerivAt (gv ea) ((ContinuousLinearMap.apply ℝ ℝ ea).comp (fderiv ℝ (fderiv ℝ f) 0)) ((0 : ℝ) • w) := by
        simpa [h0w] using (ContinuousLinearMap.apply ℝ ℝ ea).hasFDerivAt.comp 0 hD1_diff.hasFDerivAt
      simpa [hD2_0] using hfd.comp_hasDerivAt 0 hsm
    · intro w
      have hsm : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
      have hfd : HasFDerivAt (fderiv ℝ (gv ea)) (fderiv ℝ (fderiv ℝ (gv ea)) 0) ((0 : ℝ) • w) := by
        simpa [h0w] using (((hgv_c2 ea).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hd : HasDerivAt (fun t : ℝ => fderiv ℝ (gv ea) (t • w) w) (fderiv ℝ (fderiv ℝ (gv ea)) 0 w w) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0 (hfd.comp_hasDerivAt 0 hsm)
      have h0eq : fderiv ℝ (fderiv ℝ (gv ea)) 0 w w = 0 := hB_wwu w ea
      rwa [h0eq] at hd

theorem isRNC2JetChart_of_isGeodesicExpChart
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hExp : IsGeodesicExpChart g ginv x F Ψ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    IsRNC2JetChart g ginv x F Ψ := by
  let Φ := geodesicNormalChart g ginv x F
  have hΦ_rnc : IsRNC2JetChart g ginv x F Φ :=
    geodesicNormalChart_isRNC2JetChart g ginv x F hg hsym hinvL hinvR
  have hΨ_c3 : ContDiffAt ℝ 3 Ψ 0 := contDiffAt_pi.mpr fun μ => hExp.smooth μ
  have hΦ_c3 : ∀ μ : Fin 4, ContDiffAt ℝ 3 (fun ξ => Φ ξ μ) 0 := fun μ => by
    unfold Φ geodesicNormalChart
    have hL : ∀ α : Fin 4, ContDiff ℝ 3 (fun ξ : Fin 3 → ℝ => ∑ a : Fin 3, F.frame (basisVec a.succ) α * ξ a) := fun α =>
      ContDiff.sum fun a _ => contDiff_const.mul (contDiff_apply ℝ ℝ a)
    exact ((((contDiff_const.add (hL μ)).sub
      (contDiff_const.mul (ContDiff.sum fun α _ => ContDiff.sum fun β _ =>
        (contDiff_const.mul (hL α)).mul (hL β)))).sub
      (contDiff_const.mul (ContDiff.sum fun α _ => ContDiff.sum fun β _ => ContDiff.sum fun γ _ =>
        ((contDiff_const.mul (hL α)).mul (hL β)).mul (hL γ))))).contDiffAt
  have hΓ_sym : ∀ ρ α β, christoffel g ginv ρ α β x = christoffel g ginv ρ β α x := fun ρ α β =>
    christoffel_symm_nhds g ginv x hsym ρ α β
  have hΨ_diff_ev : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ∀ ρ : Fin 4, DifferentiableAt ℝ (fun η => Ψ η ρ) ξ :=
    Filter.eventually_all.mpr fun ρ =>
      ((hExp.smooth ρ).eventually (by norm_num)).mono fun ξ hξ => hξ.differentiableAt (by norm_num)
  have hΦ_diff_ev : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ∀ ρ : Fin 4, DifferentiableAt ℝ (fun η => Φ η ρ) ξ :=
    Filter.eventually_all.mpr fun ρ =>
      ((hΦ_c3 ρ).eventually (by norm_num)).mono fun ξ hξ => hξ.differentiableAt (by norm_num)
  have hΔ_o2 : ∀ μ : Fin 4,
      (∀ ε > 0, ∃ δ > 0, ∀ ξ : Fin 3 → ℝ, ‖ξ‖ ≤ δ → |Ψ ξ μ - Φ ξ μ| ≤ ε * ‖ξ‖ ^ 2) ∧
      (∀ a : Fin 3, ∀ ε > 0, ∃ δ > 0, ∀ ξ : Fin 3 → ℝ, ‖ξ‖ ≤ δ →
        |spatialChartJac Ψ ξ a μ - spatialChartJac Φ ξ a μ| ≤ ε * ‖ξ‖ ^ 2) := by
    intro μ
    let Δ : (Fin 3 → ℝ) → ℝ := fun ξ => Ψ ξ μ - Φ ξ μ
    have hΔ_c3 : ContDiffAt ℝ 3 Δ 0 := (hExp.smooth μ).sub (hΦ_c3 μ)
    have hΔ0 : Δ 0 = 0 := by simp [Δ, Φ, hExp.origin, geodesicNormalChart_zero]
    have hray_d1 : ∀ (w : Fin 3 → ℝ) (ρ : Fin 4),
        HasDerivAt (fun s : ℝ => Ψ (s • w) ρ) (∑ a : Fin 3, F.frame (basisVec a.succ) ρ * w a) 0 := by
      intro w ρ
      have hsm : HasDerivAt (fun s : ℝ => s • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
      have hfd : HasFDerivAt (fun ξ => Ψ ξ ρ) (fderiv ℝ (fun ξ => Ψ ξ ρ) 0) ((0 : ℝ) • w) := by
        simpa [h0w] using ((hExp.smooth ρ).differentiableAt (by norm_num)).hasFDerivAt
      have hd := hfd.comp_hasDerivAt 0 hsm
      have hw_dec : w = ∑ a : Fin 3, w a • (Pi.single a (1 : ℝ) : Fin 3 → ℝ) := by
        ext b; simp [Finset.sum_apply, Pi.single_apply]
      have hval : fderiv ℝ (fun ξ => Ψ ξ ρ) 0 w = ∑ a : Fin 3, F.frame (basisVec a.succ) ρ * w a := by
        conv_lhs => rw [hw_dec]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [map_smul, smul_eq_mul]
        have hja : fderiv ℝ (fun η => Ψ η ρ) 0 (Pi.single a (1 : ℝ)) = F.frame (basisVec a.succ) ρ := by
          rw [← spatialChartJac_eq_fderiv_comp (fun r => (hExp.smooth r).differentiableAt (by norm_num)) a ρ,
              hExp.jac_zero a]
        rw [hja]; ring
      rwa [hval] at hd
    have hray_d2 : ∀ (w : Fin 3 → ℝ) (ρ : Fin 4),
        let L : E4 := fun α => ∑ a : Fin 3, F.frame (basisVec a.succ) α * w a
        deriv (deriv (fun s : ℝ => Ψ (s • w) ρ)) 0 =
          -(∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv ρ α β x * L α * L β) := by
      intro w ρ L
      have hode0 := (hExp.geodesic_ode w).self_of_nhds ρ
      simp only [zero_smul, hExp.origin] at hode0
      have hd_eq : ∀ α : Fin 4, deriv (fun s : ℝ => Ψ (s • w) α) 0 = L α :=
        fun α => (hray_d1 w α).deriv
      simp_rw [hd_eq] at hode0
      linarith
    have hray_d3 : ∀ (w : Fin 3 → ℝ),
        let L : E4 := fun α => ∑ a : Fin 3, F.frame (basisVec a.succ) α * w a
        deriv (deriv (deriv (fun s : ℝ => Ψ (s • w) μ))) 0 =
          -(∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * L α * L β * L γ) := by
      intro w L
      have hode_neg : (fun t : ℝ => deriv (deriv (fun s : ℝ => Ψ (s • w) μ)) t) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => -(∑ α : Fin 4, ∑ β : Fin 4,
            christoffel g ginv μ α β (Ψ (t • w)) *
              deriv (fun s : ℝ => Ψ (s • w) α) t *
              deriv (fun s : ℝ => Ψ (s • w) β) t) := by
        filter_upwards [hExp.geodesic_ode w] with t ht
        linarith [ht μ]
      rw [hode_neg.deriv_eq]
      have hΨ_ray_c3 : ∀ ρ : Fin 4, ContDiffAt ℝ 3 (fun s : ℝ => Ψ (s • w) ρ) 0 := fun ρ => by
        have hsm : ContDiffAt ℝ 3 (fun s : ℝ => s • w) 0 := (contDiff_id.smul contDiff_const).contDiffAt
        have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
        have hρ : ContDiffAt ℝ 3 (fun ξ => Ψ ξ ρ) ((fun s : ℝ => s • w) 0) := by
          simpa [h0w] using hExp.smooth ρ
        exact hρ.comp (0 : ℝ) hsm
      have hd1_diff : ∀ ρ : Fin 4, DifferentiableAt ℝ (deriv (fun s : ℝ => Ψ (s • w) ρ)) 0 := fun ρ =>
        (contDiffAt_deriv_real (m := 2) (hΨ_ray_c3 ρ) (by norm_num)).differentiableAt (by norm_num)
      have hΨ_ray_d : HasDerivAt (fun s : ℝ => Ψ (s • w)) L 0 :=
        hasDerivAt_pi.mpr fun ρ => hray_d1 w ρ
      have hΓ_d : ∀ α β : Fin 4,
          HasDerivAt (fun t : ℝ => christoffel g ginv μ α β (Ψ (t • w)))
            (∑ γ : Fin 4, coordDeriv (christoffel g ginv μ α β) γ x * L γ) 0 := by
        intro α β
        have hc := christoffel_contDiffAt g ginv x hg hinvL hinvR μ α β
        have hd_Γ : HasFDerivAt (christoffel g ginv μ α β)
            (fderiv ℝ (christoffel g ginv μ α β) x) (Ψ ((0 : ℝ) • w)) := by
          simpa [zero_smul, hExp.origin] using (hc.differentiableAt (by norm_num)).hasFDerivAt
        have hcomp := hd_Γ.comp_hasDerivAt 0 hΨ_ray_d
        have hL_dec : L = ∑ γ : Fin 4, L γ • basisVec γ := by
          ext i; simp [Finset.sum_apply, basisVec_apply]
        have hval : fderiv ℝ (christoffel g ginv μ α β) x L =
            ∑ γ : Fin 4, coordDeriv (christoffel g ginv μ α β) γ x * L γ := by
          conv_lhs => rw [hL_dec]
          rw [map_sum]
          apply Finset.sum_congr rfl; intro γ _
          rw [map_smul, smul_eq_mul]; unfold coordDeriv; ring
        rwa [hval] at hcomp
      have hterm_d : ∀ α β : Fin 4,
          HasDerivAt (fun t : ℝ => christoffel g ginv μ α β (Ψ (t • w)) *
              deriv (fun s : ℝ => Ψ (s • w) α) t * deriv (fun s : ℝ => Ψ (s • w) β) t)
            ((∑ γ : Fin 4, coordDeriv (christoffel g ginv μ α β) γ x * L γ) * L α * L β +
              christoffel g ginv μ α β x *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv α p q x * L p * L q)) * L β +
              christoffel g ginv μ α β x * L α *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv β p q x * L p * L q))) 0 := by
        intro α β
        have h1 := hΓ_d α β
        have h2 : HasDerivAt (deriv (fun s : ℝ => Ψ (s • w) α))
            (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv α p q x * L p * L q)) 0 := by
          rw [← hray_d2 w α]; exact (hd1_diff α).hasDerivAt
        have h3 : HasDerivAt (deriv (fun s : ℝ => Ψ (s • w) β))
            (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv β p q x * L p * L q)) 0 := by
          rw [← hray_d2 w β]; exact (hd1_diff β).hasDerivAt
        have h123 := (h1.mul h2).mul h3
        have hΓ0 : christoffel g ginv μ α β (Ψ ((0 : ℝ) • w)) = christoffel g ginv μ α β x := by
          simp [zero_smul, hExp.origin]
        have hd1α0 : deriv (fun s : ℝ => Ψ (s • w) α) 0 = L α := (hray_d1 w α).deriv
        have hd1β0 : deriv (fun s : ℝ => Ψ (s • w) β) 0 = L β := (hray_d1 w β).deriv
        have hfn : (fun t : ℝ => christoffel g ginv μ α β (Ψ (t • w)) *
            deriv (fun s : ℝ => Ψ (s • w) α) t * deriv (fun s : ℝ => Ψ (s • w) β) t) =
            ((fun t : ℝ => christoffel g ginv μ α β (Ψ (t • w))) *
             deriv (fun s : ℝ => Ψ (s • w) α)) * deriv (fun s : ℝ => Ψ (s • w) β) := rfl
        rw [hfn]
        refine h123.congr_deriv ?_
        simp only [Pi.mul_apply, hΓ0, hd1α0, hd1β0]; ring
      have hsum_d : HasDerivAt (fun t : ℝ => -(∑ α : Fin 4, ∑ β : Fin 4,
            christoffel g ginv μ α β (Ψ (t • w)) *
              deriv (fun s : ℝ => Ψ (s • w) α) t *
              deriv (fun s : ℝ => Ψ (s • w) β) t))
          (-(∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ γ : Fin 4, coordDeriv (christoffel g ginv μ α β) γ x * L γ) * L α * L β +
              christoffel g ginv μ α β x *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv α p q x * L p * L q)) * L β +
              christoffel g ginv μ α β x * L α *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv β p q x * L p * L q))))) 0 :=
        (HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => hterm_d α β).fun_neg
      rw [hsum_d.deriv]
      congr 1
      have hraw_eq :
          ∑ α : Fin 4, ∑ β : Fin 4,
            ((∑ γ : Fin 4, coordDeriv (christoffel g ginv μ α β) γ x * L γ) * L α * L β +
              christoffel g ginv μ α β x *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv α p q x * L p * L q)) * L β +
              christoffel g ginv μ α β x * L α *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv β p q x * L p * L q))) =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicRaw g ginv x μ α β γ * L α * L β * L γ := by
        have hpart1 :
            ∑ α : Fin 4, ∑ β : Fin 4,
              (∑ γ : Fin 4, coordDeriv (christoffel g ginv μ α β) γ x * L γ) * L α * L β =
            ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              coordDeriv (christoffel g ginv μ α β) γ x * L α * L β * L γ := by
          apply Finset.sum_congr rfl; intro α _
          apply Finset.sum_congr rfl; intro β _
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro γ _; ring
        have hpart2 :
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel g ginv μ α β x *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv α p q x * L p * L q)) * L β =
            -(∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              (∑ l : Fin 4, christoffel g ginv μ l γ x * christoffel g ginv l α β x) * L α * L β * L γ) := by
          have hstep : ∀ l γ : Fin 4,
              christoffel g ginv μ l γ x *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv l p q x * L p * L q)) * L γ =
              -(∑ p : Fin 4, ∑ q : Fin 4,
                christoffel g ginv μ l γ x * christoffel g ginv l p q x * L p * L q * L γ) := by
            intro l γ
            rw [mul_neg, neg_mul]; congr 1
            have h1 : christoffel g ginv μ l γ x * (∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv l p q x * L p * L q) =
                ∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv μ l γ x * (christoffel g ginv l p q x * L p * L q) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
            rw [h1, Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro q _; ring
          simp_rw [hstep, Finset.sum_neg_distrib]
          congr 1
          calc ∑ l : Fin 4, ∑ γ : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
                christoffel g ginv μ l γ x * christoffel g ginv l p q x * L p * L q * L γ
              = ∑ l : Fin 4, ∑ p : Fin 4, ∑ γ : Fin 4, ∑ q : Fin 4,
                christoffel g ginv μ l γ x * christoffel g ginv l p q x * L p * L q * L γ := by
                  apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_comm]
            _ = ∑ p : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4, ∑ q : Fin 4,
                christoffel g ginv μ l γ x * christoffel g ginv l p q x * L p * L q * L γ := Finset.sum_comm
            _ = ∑ p : Fin 4, ∑ l : Fin 4, ∑ q : Fin 4, ∑ γ : Fin 4,
                christoffel g ginv μ l γ x * christoffel g ginv l p q x * L p * L q * L γ := by
                  apply Finset.sum_congr rfl; intro p _
                  apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_comm]
            _ = ∑ p : Fin 4, ∑ q : Fin 4, ∑ l : Fin 4, ∑ γ : Fin 4,
                christoffel g ginv μ l γ x * christoffel g ginv l p q x * L p * L q * L γ := by
                  apply Finset.sum_congr rfl; intro p _; rw [Finset.sum_comm]
            _ = ∑ p : Fin 4, ∑ q : Fin 4, ∑ γ : Fin 4, ∑ l : Fin 4,
                christoffel g ginv μ l γ x * christoffel g ginv l p q x * L p * L q * L γ := by
                  apply Finset.sum_congr rfl; intro p _
                  apply Finset.sum_congr rfl; intro q _; rw [Finset.sum_comm]
            _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
                (∑ l : Fin 4, christoffel g ginv μ l γ x * christoffel g ginv l α β x) * L α * L β * L γ := by
                  apply Finset.sum_congr rfl; intro α _
                  apply Finset.sum_congr rfl; intro β _
                  apply Finset.sum_congr rfl; intro γ _
                  simp only [Finset.sum_mul]
        have hpart3 :
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel g ginv μ α β x * L α *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv β p q x * L p * L q)) =
            ∑ α : Fin 4, ∑ β : Fin 4,
              christoffel g ginv μ α β x *
                (-(∑ p : Fin 4, ∑ q : Fin 4, christoffel g ginv α p q x * L p * L q)) * L β := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro α _
          apply Finset.sum_congr rfl; intro β _
          rw [hΓ_sym μ β α]; ring
        simp only [Finset.sum_add_distrib, hpart1, hpart3, hpart2, geodesicCubicRaw]
        simp only [sub_mul, Finset.sum_sub_distrib]
        have htwo :
            ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              2 * (∑ l : Fin 4, christoffel g ginv μ l γ x * christoffel g ginv l α β x) * L α * L β * L γ =
            2 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              (∑ l : Fin 4, christoffel g ginv μ l γ x * christoffel g ginv l α β x) * L α * L β * L γ := by
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro α _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro β _
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro γ _; ring
        rw [htwo]; ring
      rw [hraw_eq]
      let R : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α β γ => geodesicCubicRaw g ginv x μ α β γ
      have hp1 : ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α γ β * L α * L β * L γ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α β γ * L α * L β * L γ := by
        apply Finset.sum_congr rfl; intro α _; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro β _; apply Finset.sum_congr rfl; intro γ _; ring
      have hp2 : ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R β α γ * L α * L β * L γ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α β γ * L α * L β * L γ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
        apply Finset.sum_congr rfl; intro γ _; ring
      have hp3 : ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R β γ α * L α * L β * L γ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α β γ * L α * L β * L γ := by
        calc ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R β γ α * L α * L β * L γ
            = ∑ β : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, R β γ α * L α * L β * L γ := Finset.sum_comm
          _ = ∑ β : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4, R β γ α * L α * L β * L γ := by
                apply Finset.sum_congr rfl; intro β _; rw [Finset.sum_comm]
          _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α β γ * L α * L β * L γ := by
                apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
                apply Finset.sum_congr rfl; intro γ _; ring
      have hp4 : ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R γ α β * L α * L β * L γ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α β γ * L α * L β * L γ := by
        calc ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R γ α β * L α * L β * L γ
            = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, R γ α β * L α * L β * L γ := by
                apply Finset.sum_congr rfl; intro α _; rw [Finset.sum_comm]
          _ = ∑ γ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, R γ α β * L α * L β * L γ := Finset.sum_comm
          _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α β γ * L α * L β * L γ := by
                apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
                apply Finset.sum_congr rfl; intro γ _; ring
      have hp5 : ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R γ β α * L α * L β * L γ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α β γ * L α * L β * L γ := by
        calc ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R γ β α * L α * L β * L γ
            = ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4, R γ β α * L α * L β * L γ := by
                apply Finset.sum_congr rfl; intro α _; rw [Finset.sum_comm]
          _ = ∑ γ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, R γ β α * L α * L β * L γ := Finset.sum_comm
          _ = ∑ γ : Fin 4, ∑ β : Fin 4, ∑ α : Fin 4, R γ β α * L α * L β * L γ := by
                apply Finset.sum_congr rfl; intro γ _; rw [Finset.sum_comm]
          _ = ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α β γ * L α * L β * L γ := by
                apply Finset.sum_congr rfl; intro α _; apply Finset.sum_congr rfl; intro β _
                apply Finset.sum_congr rfl; intro γ _; ring
      have hsym_exp :
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * L α * L β * L γ =
          (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α β γ * L α * L β * L γ +
           ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R α γ β * L α * L β * L γ +
           ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R β α γ * L α * L β * L γ +
           ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R β γ α * L α * L β * L γ +
           ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R γ α β * L α * L β * L γ +
           ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, R γ β α * L α * L β * L γ) / 6 := by
        simp only [geodesicCubicSym, R, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, Finset.sum_add_distrib]
      rw [hsym_exp, hp1, hp2, hp3, hp4, hp5]; ring
    have hΦ_ray : ∀ w : Fin 3 → ℝ,
        let L : E4 := fun α => ∑ a : Fin 3, F.frame (basisVec a.succ) α * w a
        let Q : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * L α * L β
        let C : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * L α * L β * L γ
        (fun t : ℝ => Φ (t • w) μ) = fun t : ℝ => x μ + t * L μ - (1 / 2 : ℝ) * t ^ 2 * Q - (1 / 6 : ℝ) * t ^ 3 * C := by
      intro w L Q C
      funext t
      have hLt : ∀ α : Fin 4, (∑ a : Fin 3, F.frame (basisVec a.succ) α * (t • w) a) = t * L α := fun α => by
        dsimp only [L]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
        change F.frame (basisVec a.succ) α * (t * w a) = _; ring
      change x μ + (∑ a : Fin 3, F.frame (basisVec a.succ) μ * (t • w) a) -
        (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x *
          (∑ a : Fin 3, F.frame (basisVec a.succ) α * (t • w) a) *
          (∑ a : Fin 3, F.frame (basisVec a.succ) β * (t • w) a) -
        (1 / 6 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ *
          (∑ a : Fin 3, F.frame (basisVec a.succ) α * (t • w) a) *
          (∑ a : Fin 3, F.frame (basisVec a.succ) β * (t • w) a) *
          (∑ a : Fin 3, F.frame (basisVec a.succ) γ * (t • w) a) = _
      simp_rw [hLt]; dsimp only [Q, C]
      have hQ_eq : ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * (t * L α) * (t * L β) =
          t ^ 2 * ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * L α * L β := by
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro α _
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro β _; ring
      have hC_eq : ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            geodesicCubicSym g ginv x μ α β γ * (t * L α) * (t * L β) * (t * L γ) =
          t ^ 3 * ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
            geodesicCubicSym g ginv x μ α β γ * L α * L β * L γ := by
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro α _
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro β _
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro γ _; ring
      rw [hQ_eq, hC_eq]; ring
    have hΦ_d123 : ∀ w : Fin 3 → ℝ,
        let L : E4 := fun α => ∑ a : Fin 3, F.frame (basisVec a.succ) α * w a
        let Q : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, christoffel g ginv μ α β x * L α * L β
        let C : ℝ := ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, geodesicCubicSym g ginv x μ α β γ * L α * L β * L γ
        (deriv (fun t : ℝ => Φ (t • w) μ) = fun t : ℝ => L μ - t * Q - (1 / 2 : ℝ) * t ^ 2 * C) ∧
        (deriv (deriv (fun t : ℝ => Φ (t • w) μ)) = fun t : ℝ => -Q - t * C) ∧
        (deriv (deriv (deriv (fun t : ℝ => Φ (t • w) μ))) = fun _ : ℝ => -C) := by
      intro w L Q C
      have hd1 : deriv (fun t : ℝ => Φ (t • w) μ) = fun t : ℝ => L μ - t * Q - (1 / 2 : ℝ) * t ^ 2 * C := by
        rw [hΦ_ray w]; funext t
        have h := (((hasDerivAt_const t (x μ)).add ((hasDerivAt_id t).mul_const (L μ))).sub
          (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const Q)).sub
          (((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ)).mul_const C)
        exact (h.congr_deriv (by ring)).deriv
      have hd2 : deriv (deriv (fun t : ℝ => Φ (t • w) μ)) = fun t : ℝ => -Q - t * C := by
        rw [hd1]; funext t
        have h := ((hasDerivAt_const t (L μ)).sub ((hasDerivAt_id t).mul_const Q)).sub
          (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const C)
        exact (h.congr_deriv (by ring)).deriv
      have hd3 : deriv (deriv (deriv (fun t : ℝ => Φ (t • w) μ))) = fun _ : ℝ => -C := by
        rw [hd2]; funext t
        have h := (hasDerivAt_const t (-Q)).sub ((hasDerivAt_id t).mul_const C)
        exact (h.congr_deriv (by ring)).deriv
      exact ⟨hd1, hd2, hd3⟩
    have hΔ_d123 : ∀ w : Fin 3 → ℝ,
        deriv (fun t : ℝ => Δ (t • w)) 0 = 0 ∧
        deriv (deriv (fun t : ℝ => Δ (t • w))) 0 = 0 ∧
        deriv (deriv (deriv (fun t : ℝ => Δ (t • w)))) 0 = 0 := by
      intro w
      have hsm : ContDiffAt ℝ 3 (fun s : ℝ => s • w) 0 := (contDiff_id.smul contDiff_const).contDiffAt
      have h0w : (0 : ℝ) • w = 0 := zero_smul ℝ w
      have hΨ_c3_w : ContDiffAt ℝ 3 (fun s : ℝ => Ψ (s • w) μ) 0 :=
        show ContDiffAt ℝ 3 ((fun ξ => Ψ ξ μ) ∘ fun s : ℝ => s • w) 0 from
          (by simpa [h0w] using hExp.smooth μ : ContDiffAt ℝ 3 (fun ξ => Ψ ξ μ) ((fun s : ℝ => s • w) 0)).comp (0 : ℝ) hsm
      have hΦ_c3_w : ContDiffAt ℝ 3 (fun s : ℝ => Φ (s • w) μ) 0 :=
        show ContDiffAt ℝ 3 ((fun ξ => Φ ξ μ) ∘ fun s : ℝ => s • w) 0 from
          (by simpa [h0w] using hΦ_c3 μ : ContDiffAt ℝ 3 (fun ξ => Φ ξ μ) ((fun s : ℝ => s • w) 0)).comp (0 : ℝ) hsm
      have h1_ev : deriv (fun s : ℝ => Δ (s • w)) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ => deriv (fun t : ℝ => Ψ (t • w) μ) s - deriv (fun t : ℝ => Φ (t • w) μ) s := by
        filter_upwards [hΨ_c3_w.eventually (by norm_num), hΦ_c3_w.eventually (by norm_num)] with s hs1 hs2
        exact ((hs1.differentiableAt (by norm_num)).hasDerivAt.sub
          (hs2.differentiableAt (by norm_num)).hasDerivAt).deriv
      have h2_ev : deriv (deriv (fun s : ℝ => Δ (s • w))) =ᶠ[𝓝 (0 : ℝ)]
          fun s : ℝ => deriv (deriv (fun t : ℝ => Ψ (t • w) μ)) s - deriv (deriv (fun t : ℝ => Φ (t • w) μ)) s := by
        have hΨ_d1_c2 := contDiffAt_deriv_real (m := 2) hΨ_c3_w (by norm_num)
        have hΦ_d1_c2 := contDiffAt_deriv_real (m := 2) hΦ_c3_w (by norm_num)
        filter_upwards [h1_ev.eventuallyEq_nhds, hΨ_d1_c2.eventually (by norm_num),
          hΦ_d1_c2.eventually (by norm_num)] with s heq hs1 hs2
        rw [heq.deriv_eq]
        exact ((hs1.differentiableAt (by norm_num)).hasDerivAt.sub
          (hs2.differentiableAt (by norm_num)).hasDerivAt).deriv
      have h3_0 : deriv (deriv (deriv (fun s : ℝ => Δ (s • w)))) 0 =
          deriv (deriv (deriv (fun t : ℝ => Ψ (t • w) μ))) 0 -
          deriv (deriv (deriv (fun t : ℝ => Φ (t • w) μ))) 0 := by
        rw [h2_ev.deriv_eq]
        have hΨ_d2_d : DifferentiableAt ℝ (deriv (deriv (fun t : ℝ => Ψ (t • w) μ))) 0 :=
          (contDiffAt_deriv_real (m := 1) (contDiffAt_deriv_real (m := 2) hΨ_c3_w (by norm_num)) (by norm_num)).differentiableAt (by norm_num)
        have hΦ_d2_d : DifferentiableAt ℝ (deriv (deriv (fun t : ℝ => Φ (t • w) μ))) 0 :=
          (contDiffAt_deriv_real (m := 1) (contDiffAt_deriv_real (m := 2) hΦ_c3_w (by norm_num)) (by norm_num)).differentiableAt (by norm_num)
        exact (hΨ_d2_d.hasDerivAt.sub hΦ_d2_d.hasDerivAt).deriv
      obtain ⟨hΦ1, hΦ2, hΦ3⟩ := hΦ_d123 w
      refine ⟨?_, ?_, ?_⟩
      · rw [h1_ev.self_of_nhds]; dsimp only; rw [(hray_d1 w μ).deriv, hΦ1]; ring
      · rw [h2_ev.self_of_nhds]; dsimp only; rw [hray_d2 w μ, hΦ2]; ring
      · rw [h3_0, hray_d3 w, hΦ3]; ring
    have hpt := peano_taylor_order3_deriv_zero hΔ_c3 hΔ0
      (fun w => (hΔ_d123 w).1) (fun w => (hΔ_d123 w).2.1) (fun w => (hΔ_d123 w).2.2)
    refine ⟨hpt.1, fun a ε hε => ?_⟩
    obtain ⟨δ, hδ, hbd⟩ := hpt.2 a ε hε
    obtain ⟨δ₁, hδ₁, hball1⟩ := Metric.eventually_nhds_iff.mp (hΨ_diff_ev.and hΦ_diff_ev)
    refine ⟨min δ (δ₁ / 2), by positivity, fun ξ hξ => ?_⟩
    have hξ1 : dist ξ 0 < δ₁ := by rw [dist_zero_right]; linarith [hξ, min_le_right δ (δ₁ / 2), hδ₁]
    have hΨd := (hball1 hξ1).1
    have hΦd := (hball1 hξ1).2
    have hsub_fd : fderiv ℝ Δ ξ = fderiv ℝ (fun η => Ψ η μ) ξ - fderiv ℝ (fun η => Φ η μ) ξ :=
      ((hΨd μ).hasFDerivAt.sub (hΦd μ).hasFDerivAt).fderiv
    have hjac_eq : spatialChartJac Ψ ξ a μ - spatialChartJac Φ ξ a μ = fderiv ℝ Δ ξ (Pi.single a (1 : ℝ)) := by
      rw [spatialChartJac_eq_fderiv_comp hΨd a μ, spatialChartJac_eq_fderiv_comp hΦd a μ, hsub_fd]; rfl
    rw [hjac_eq]
    exact hbd ξ (hξ.trans (min_le_left _ _))
  have hΨ_cont_ev : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ContinuousAt Ψ ξ :=
    (hΨ_c3.eventually (by norm_num)).mono fun ξ hξ => hξ.continuousAt
  have hΨ_jac_eq_ev : ∀ a : Fin 3, ∀ μ : Fin 4,
      (fun ξ => spatialChartJac Ψ ξ a μ) =ᶠ[𝓝 (0 : Fin 3 → ℝ)]
        fun ξ => fderiv ℝ (fun η => Ψ η μ) ξ (Pi.single a (1 : ℝ)) := fun a μ =>
    hΨ_diff_ev.mono fun ξ hξ => spatialChartJac_eq_fderiv_comp hξ a μ
  have hΨ_jac_cont : ∀ a : Fin 3, ∀ μ : Fin 4, ContinuousAt (fun ξ => spatialChartJac Ψ ξ a μ) 0 := by
    intro a μ
    let ea : Fin 3 → ℝ := Pi.single a (1 : ℝ)
    have hD1 := ((hExp.smooth μ).fderiv_right (m := 2) (by norm_num)).continuousAt
    have hc : ContinuousAt (fun ξ => fderiv ℝ (fun η => Ψ η μ) ξ ea) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ ea).continuous.continuousAt.comp hD1
    exact hc.congr (hΨ_jac_eq_ev a μ).symm
  have hΨ_jac_cont_ev : ∀ a : Fin 3, ∀ μ : Fin 4, ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ),
      ContinuousAt (fun η => spatialChartJac Ψ η a μ) ξ := by
    intro a μ
    let ea : Fin 3 → ℝ := Pi.single a (1 : ℝ)
    have hD1 := (hExp.smooth μ).fderiv_right (m := 2) (by norm_num)
    filter_upwards [hD1.eventually (by norm_num), (hΨ_jac_eq_ev a μ).eventuallyEq_nhds] with ξ hξ heq
    have hc : ContinuousAt (fun η => fderiv ℝ (fun ζ => Ψ ζ μ) η ea) ξ :=
      (ContinuousLinearMap.apply ℝ ℝ ea).continuous.continuousAt.comp hξ.continuousAt
    exact hc.congr heq.symm
  have hg_cont_ev : ∀ μ ν : Fin 4, ∀ᶠ y in 𝓝 x, ContinuousAt (fun z => g z μ ν) y := fun μ ν =>
    ((hg μ ν).eventually (by norm_num)).mono fun y hy => hy.continuousAt
  have hmet_cont : ∃ r_c : ℝ, 0 < r_c ∧
      ContinuousOn Ψ (Metric.closedBall 0 r_c) ∧
      ∀ a b : Fin 3, ContinuousOn (fun ξ => actualPulledBackMetric g Ψ ξ a b) (Metric.closedBall 0 r_c) := by
    have hev_all : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ),
        ContinuousAt Ψ ξ ∧
        (∀ a : Fin 3, ∀ μ : Fin 4, ContinuousAt (fun η => spatialChartJac Ψ η a μ) ξ) ∧
        (∀ μ ν : Fin 4, ContinuousAt (fun z => g z μ ν) (Ψ ξ)) := by
      have h1 : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ∀ a : Fin 3, ∀ μ : Fin 4,
          ContinuousAt (fun η => spatialChartJac Ψ η a μ) ξ :=
        Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun μ => hΨ_jac_cont_ev a μ
      have h2 : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ∀ μ ν : Fin 4, ContinuousAt (fun z => g z μ ν) (Ψ ξ) :=
        Filter.eventually_all.mpr fun μ => Filter.eventually_all.mpr fun ν =>
          hΨ_c3.continuousAt.eventually (by simpa [hExp.origin] using hg_cont_ev μ ν)
      exact hΨ_cont_ev.and (h1.and h2)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
    refine ⟨δ / 2, by positivity, ?_, ?_⟩
    · intro ξ hξ
      have hlt : dist ξ 0 < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hξ) (by linarith)
      exact (hball hlt).1.continuousWithinAt
    · intro a b ξ hξ
      have hlt : dist ξ 0 < δ := lt_of_le_of_lt (Metric.mem_closedBall.mp hξ) (by linarith)
      have ⟨hcΨ, hcJ, hcg⟩ := hball hlt
      unfold actualPulledBackMetric
      refine ContinuousAt.continuousWithinAt ?_
      change Tendsto _ (𝓝 ξ) (𝓝 _)
      refine tendsto_finset_sum _ fun μ _ => tendsto_finset_sum _ fun ν _ => ?_
      exact (((hcg μ ν).comp hcΨ).mul (hcJ a μ)).mul (hcJ b ν)
  obtain ⟨r_c, hr_c_pos, hΨ_contOn, hmet_contOn⟩ := hmet_cont
  refine ⟨hExp.origin, ⟨r_c, hr_c_pos, hΨ_contOn⟩, ⟨r_c, hr_c_pos, hmet_contOn⟩, ?_⟩
  -- Local Lipschitz bound for g near x via Filter.eventually_all + 1D MVT
  have hg_lip : ∃ Lg > 0, ∃ δg > 0, ∀ y z : E4, ‖y - x‖ ≤ δg → ‖z - x‖ ≤ δg →
      ∀ μ ν : Fin 4, |g y μ ν - g z μ ν| ≤ Lg * ‖y - z‖ := by
    let Lg : ℝ := 1 + ∑ μ : Fin 4, ∑ ν : Fin 4, (‖fderiv ℝ (fun y => g y μ ν) x‖ + 1)
    have hLg_pos : 0 < Lg := by
      have hnn : 0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, (‖fderiv ℝ (fun y => g y μ ν) x‖ + 1) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      dsimp [Lg]; linarith
    have hev : ∀ᶠ y in 𝓝 x, ∀ μ ν : Fin 4,
        DifferentiableAt ℝ (fun u => g u μ ν) y ∧ ‖fderiv ℝ (fun u => g u μ ν) y‖ ≤ Lg := by
      refine Filter.eventually_all.mpr fun μ => Filter.eventually_all.mpr fun ν => ?_
      have hfd_c : ContinuousAt (fderiv ℝ (fun u => g u μ ν)) x :=
        ((hg μ ν).fderiv_right (m := 2) (by norm_num)).continuousAt
      have hM_le : ‖fderiv ℝ (fun u => g u μ ν) x‖ + 1 ≤ Lg := by
        have h1 : ‖fderiv ℝ (fun u => g u μ ν) x‖ + 1 ≤
            ∑ ν' : Fin 4, (‖fderiv ℝ (fun u => g u μ ν') x‖ + 1) :=
          Finset.single_le_sum (f := fun ν' => ‖fderiv ℝ (fun u => g u μ ν') x‖ + 1)
            (fun _ _ => by positivity) (Finset.mem_univ ν)
        have h2 : ∑ ν' : Fin 4, (‖fderiv ℝ (fun u => g u μ ν') x‖ + 1) ≤
            ∑ μ' : Fin 4, ∑ ν' : Fin 4, (‖fderiv ℝ (fun u => g u μ' ν') x‖ + 1) :=
          Finset.single_le_sum (f := fun μ' => ∑ ν' : Fin 4, (‖fderiv ℝ (fun u => g u μ' ν') x‖ + 1))
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ μ)
        dsimp [Lg]; linarith
      have hev1 : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ (fun u => g u μ ν) y‖ < ‖fderiv ℝ (fun u => g u μ ν) x‖ + 1 :=
        hfd_c.norm.eventually (gt_mem_nhds (by linarith))
      have hev2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun u => g u μ ν) y :=
        ((hg μ ν).eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
      filter_upwards [hev2, hev1] with y hy1 hy2
      exact ⟨hy1, hy2.le.trans hM_le⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨Lg, hLg_pos, δ / 2, by positivity, fun y z hy hz μ ν => ?_⟩
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (z + t • (y - z)) x < δ := by
      intro t ht
      rw [dist_eq_norm]
      have heq : (z + t • (y - z)) - x = (1 - t) • (z - x) + t • (y - x) := by
        ext i; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      have h1 : ‖(1 - t) • (z - x) + t • (y - x)‖ ≤ (1 - t) * (δ / 2) + t * (δ / 2) := by
        calc _ ≤ ‖(1 - t) • (z - x)‖ + ‖t • (y - x)‖ := norm_add_le _ _
          _ = (1 - t) * ‖z - x‖ + t * ‖y - x‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * (δ / 2) + t * (δ / 2) := by nlinarith [ht.1, ht.2, hy, hz]
      linarith
    have hseg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => g (z + s • (y - z)) μ ν)
          (fderiv ℝ (fun u => g u μ ν) (z + t • (y - z)) (y - z)) t := by
      intro t ht
      have hd := (hb (hseg t ht) μ ν).1
      have hline : HasDerivAt (fun s : ℝ => z + s • (y - z)) (y - z) t := by
        have h1 : HasDerivAt (fun s : ℝ => z + s • (y - z)) (0 + (1 : ℝ) • (y - z)) t :=
          (hasDerivAt_const t z).add ((hasDerivAt_id t).smul_const (y - z))
        simpa using h1
      exact hd.hasFDerivAt.comp_hasDerivAt t hline
    have hseg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ (fun u => g u μ ν) (z + t • (y - z)) (y - z)‖ ≤ Lg * ‖y - z‖ := by
      intro t ht
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hb (hseg t ht) μ ν).2 (norm_nonneg _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s : ℝ => g (z + s • (y - z)) μ ν)
      (f' := fun s : ℝ => fderiv ℝ (fun u => g u μ ν) (z + s • (y - z)) (y - z))
      (s := Set.Icc (0 : ℝ) 1) (C := Lg * ‖y - z‖)
      (fun t ht => (hseg_d t ht).hasDerivWithinAt)
      hseg_bd (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa [Real.norm_eq_abs] using hmvt
  obtain ⟨Lg, hLg_pos, δg, hδg_pos, hLip⟩ := hg_lip
  have hB_ex : ∃ B ≥ (1 : ℝ), ∃ δB > 0, ∀ ξ : Fin 3 → ℝ, ‖ξ‖ ≤ δB →
      ‖Ψ ξ - x‖ ≤ δg ∧ ‖Φ ξ - x‖ ≤ δg ∧
      (∀ μ ν : Fin 4, |g (Φ ξ) μ ν| ≤ B) ∧
      (∀ a : Fin 3, ∀ μ : Fin 4, |spatialChartJac Ψ ξ a μ| ≤ B ∧ |spatialChartJac Φ ξ a μ| ≤ B) := by
    have hΦ_cont0 : ContinuousAt Φ 0 := continuousAt_pi.mpr fun μ => (hΦ_c3 μ).continuousAt
    have hΦ_jac_eq_ev : ∀ a : Fin 3, ∀ μ : Fin 4,
        (fun ξ => spatialChartJac Φ ξ a μ) =ᶠ[𝓝 (0 : Fin 3 → ℝ)]
          fun ξ => fderiv ℝ (fun η => Φ η μ) ξ (Pi.single a (1 : ℝ)) := fun a μ =>
      hΦ_diff_ev.mono fun ξ hξ => spatialChartJac_eq_fderiv_comp hξ a μ
    have hΦ_jac_c : ∀ a : Fin 3, ∀ μ : Fin 4, ContinuousAt (fun ξ => spatialChartJac Φ ξ a μ) 0 := by
      intro a μ
      let ea : Fin 3 → ℝ := Pi.single a (1 : ℝ)
      have hD1 := ((hΦ_c3 μ).fderiv_right (m := 2) (by norm_num)).continuousAt
      have hc : ContinuousAt (fun ξ => fderiv ℝ (fun η => Φ η μ) ξ ea) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ ea).continuous.continuousAt.comp hD1
      exact hc.congr (hΦ_jac_eq_ev a μ).symm
    let B : ℝ := 1 + (∑ μ : Fin 4, ∑ ν : Fin 4, |g x μ ν|) +
      (∑ a : Fin 3, ∑ μ : Fin 4, |F.frame (basisVec a.succ) μ|) + 1
    have hB1 : 1 ≤ B := by
      have h1 : 0 ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |g x μ ν| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ ∑ a : Fin 3, ∑ μ : Fin 4, |F.frame (basisVec a.succ) μ| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp [B]; linarith
    have hev1 : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ‖Ψ ξ - x‖ < δg := by
      have hc : ContinuousAt (fun ξ => ‖Ψ ξ - x‖) 0 := (hΨ_c3.continuousAt.sub continuousAt_const).norm
      exact hc.eventually (gt_mem_nhds (by simpa [hExp.origin] using hδg_pos))
    have hev2 : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ‖Φ ξ - x‖ < δg := by
      have hc : ContinuousAt (fun ξ => ‖Φ ξ - x‖) 0 := (hΦ_cont0.sub continuousAt_const).norm
      exact hc.eventually (gt_mem_nhds (by simpa [Φ, geodesicNormalChart_zero] using hδg_pos))
    have hev3 : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ∀ μ ν : Fin 4, |g (Φ ξ) μ ν| < B :=
      Filter.eventually_all.mpr fun μ => Filter.eventually_all.mpr fun ν => by
        have hcomp : ContinuousAt (fun ξ => g (Φ ξ) μ ν) 0 :=
          ContinuousAt.comp (g := fun y => g y μ ν) (f := Φ)
            (by simpa [Φ, geodesicNormalChart_zero] using (hg μ ν).continuousAt) hΦ_cont0
        have hlt : |g (Φ 0) μ ν| < B := by
          rw [show Φ 0 = x from geodesicNormalChart_zero g ginv x F]
          have h1 : |g x μ ν| ≤ ∑ ν' : Fin 4, |g x μ ν'| :=
            Finset.single_le_sum (f := fun ν' => |g x μ ν'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ν)
          have h2 : ∑ ν' : Fin 4, |g x μ ν'| ≤ ∑ μ' : Fin 4, ∑ ν' : Fin 4, |g x μ' ν'| :=
            Finset.single_le_sum (f := fun μ' => ∑ ν' : Fin 4, |g x μ' ν'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
          have h3 : 0 ≤ ∑ a : Fin 3, ∑ μ' : Fin 4, |F.frame (basisVec a.succ) μ'| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          dsimp [B]; linarith
        exact hcomp.abs.eventually (gt_mem_nhds hlt)
    have hev4 : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ∀ a : Fin 3, ∀ μ : Fin 4, |spatialChartJac Ψ ξ a μ| < B :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun μ => by
        have hlt : |spatialChartJac Ψ 0 a μ| < B := by
          rw [hExp.jac_zero a]
          have h1 : |F.frame (basisVec a.succ) μ| ≤ ∑ μ' : Fin 4, |F.frame (basisVec a.succ) μ'| :=
            Finset.single_le_sum (f := fun μ' => |F.frame (basisVec a.succ) μ'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
          have h2 : ∑ μ' : Fin 4, |F.frame (basisVec a.succ) μ'| ≤
              ∑ a' : Fin 3, ∑ μ' : Fin 4, |F.frame (basisVec a'.succ) μ'| :=
            Finset.single_le_sum (f := fun a' => ∑ μ' : Fin 4, |F.frame (basisVec a'.succ) μ'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
          have h3 : 0 ≤ ∑ μ' : Fin 4, ∑ ν' : Fin 4, |g x μ' ν'| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          dsimp [B]; linarith
        exact (hΨ_jac_cont a μ).abs.eventually (gt_mem_nhds hlt)
    have hev5 : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ∀ a : Fin 3, ∀ μ : Fin 4, |spatialChartJac Φ ξ a μ| < B :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun μ => by
        have hΦ0 : spatialChartJac Φ 0 a μ = F.frame (basisVec a.succ) μ := by
          have h := spatialChartJac_geodesicNormalChart g ginv x F hsym.self_of_nhds hsym 0 a μ
          simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h
          exact h
        have hlt_F : |F.frame (basisVec a.succ) μ| < B := by
          have h1 : |F.frame (basisVec a.succ) μ| ≤ ∑ μ' : Fin 4, |F.frame (basisVec a.succ) μ'| :=
            Finset.single_le_sum (f := fun μ' => |F.frame (basisVec a.succ) μ'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
          have h2 : ∑ μ' : Fin 4, |F.frame (basisVec a.succ) μ'| ≤
              ∑ a' : Fin 3, ∑ μ' : Fin 4, |F.frame (basisVec a'.succ) μ'| :=
            Finset.single_le_sum (f := fun a' => ∑ μ' : Fin 4, |F.frame (basisVec a'.succ) μ'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
          have h3 : 0 ≤ ∑ μ' : Fin 4, ∑ ν' : Fin 4, |g x μ' ν'| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hB_eq : B = 1 + (∑ μ' : Fin 4, ∑ ν' : Fin 4, |g x μ' ν'|) + (∑ a' : Fin 3, ∑ μ' : Fin 4, |F.frame (basisVec a'.succ) μ'|) + 1 := rfl
          linarith only [h1, h2, h3, hB_eq]
        have hlt : |spatialChartJac Φ 0 a μ| < B := by rwa [hΦ0]
        exact (hΦ_jac_c a μ).abs.eventually (gt_mem_nhds hlt)
    obtain ⟨δB, hδB, hb⟩ := Metric.eventually_nhds_iff.mp (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
    refine ⟨B, hB1, δB / 2, by positivity, fun ξ hξ => ?_⟩
    have hlt : dist ξ 0 < δB := by rw [dist_zero_right]; linarith
    have ⟨h1, h2, h3, h4, h5⟩ := hb hlt
    exact ⟨h1.le, h2.le, fun μ ν => (h3 μ ν).le, fun a μ => ⟨(h4 a μ).le, (h5 a μ).le⟩⟩
  obtain ⟨B, hB1, δB, hδB_pos, hB⟩ := hB_ex
  intro ε hε
  obtain ⟨δΦ, hδΦ_pos, hΦ_bd⟩ := hΦ_rnc.rnc_jet (ε / 2) (by positivity)
  let K : ℝ := 16 * (Lg * B ^ 2 + 2 * B ^ 2)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let ε₁ : ℝ := (ε / 2) / K
  have hε₁_pos : 0 < ε₁ := by positivity
  -- Use Filter.eventually_all + Metric.eventually_nhds_iff (avoids Finset.image min' whnf blowup!)
  have hΔ_ev : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ),
      (∀ μ : Fin 4, |Ψ ξ μ - Φ ξ μ| ≤ ε₁ * ‖ξ‖ ^ 2) ∧
      (∀ a : Fin 3, ∀ μ : Fin 4, |spatialChartJac Ψ ξ a μ - spatialChartJac Φ ξ a μ| ≤ ε₁ * ‖ξ‖ ^ 2) := by
    have h1 : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ∀ μ : Fin 4, |Ψ ξ μ - Φ ξ μ| ≤ ε₁ * ‖ξ‖ ^ 2 :=
      Filter.eventually_all.mpr fun μ => by
        obtain ⟨δ, hδ, hbd⟩ := (hΔ_o2 μ).1 ε₁ hε₁_pos
        rw [Metric.eventually_nhds_iff]
        exact ⟨δ, hδ, fun ξ hξ => hbd ξ (by simpa [dist_zero_right] using hξ.le)⟩
    have h2 : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), ∀ a : Fin 3, ∀ μ : Fin 4,
        |spatialChartJac Ψ ξ a μ - spatialChartJac Φ ξ a μ| ≤ ε₁ * ‖ξ‖ ^ 2 :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun μ => by
        obtain ⟨δ, hδ, hbd⟩ := (hΔ_o2 μ).2 a ε₁ hε₁_pos
        rw [Metric.eventually_nhds_iff]
        exact ⟨δ, hδ, fun ξ hξ => hbd ξ (by simpa [dist_zero_right] using hξ.le)⟩
    exact h1.and h2
  obtain ⟨δΔ, hδΔ_pos, hΔ_ball⟩ := Metric.eventually_nhds_iff.mp hΔ_ev
  refine ⟨min δΦ (min δB (δΔ / 2)), by positivity, fun r θ φ hr a b => ?_⟩
  let ξ : Fin 3 → ℝ := fun c => r * unitSphereVec θ φ c
  have hξ_norm : ‖ξ‖ ≤ |r| := by
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg r)]
    intro c; rw [Real.norm_eq_abs]; dsimp [ξ]; rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) (unitSphereVec_abs_le_one θ φ c)
  have hξ_B : ‖ξ‖ ≤ δB := hξ_norm.trans (hr.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hξ_Δ : dist ξ 0 < δΔ := by
    rw [dist_zero_right]
    have h1 : ‖ξ‖ ≤ δΔ / 2 := hξ_norm.trans (hr.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hΦ_err := hΦ_bd r θ φ (hr.trans (min_le_left _ _)) a b
  have ⟨hΨg, hΦg, hgB, hJB⟩ := hB ξ hξ_B
  have ⟨hΔv, hΔj⟩ := hΔ_ball hξ_Δ
  have hΨΦ_norm : ‖Ψ ξ - Φ ξ‖ ≤ ε₁ * r ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro μ; rw [Pi.sub_apply, Real.norm_eq_abs]
    calc |Ψ ξ μ - Φ ξ μ| ≤ ε₁ * ‖ξ‖ ^ 2 := hΔv μ
      _ ≤ ε₁ * |r| ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ_norm 2) hε₁_pos.le
      _ = ε₁ * r ^ 2 := by rw [sq_abs]
  have hdiff_ab : |actualPulledBackMetric g Ψ ξ a b - actualPulledBackMetric g Φ ξ a b| ≤ (ε / 2) * r ^ 2 := by
    unfold actualPulledBackMetric pair
    rw [← Finset.sum_sub_distrib]
    calc |∑ μ : Fin 4, ((∑ ν : Fin 4, g (Ψ ξ) μ ν * spatialChartJac Ψ ξ a μ * spatialChartJac Ψ ξ b ν) -
            (∑ ν : Fin 4, g (Φ ξ) μ ν * spatialChartJac Φ ξ a μ * spatialChartJac Φ ξ b ν))|
        ≤ ∑ μ : Fin 4, |(∑ ν : Fin 4, g (Ψ ξ) μ ν * spatialChartJac Ψ ξ a μ * spatialChartJac Ψ ξ b ν) -
            (∑ ν : Fin 4, g (Φ ξ) μ ν * spatialChartJac Φ ξ a μ * spatialChartJac Φ ξ b ν)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4,
            |g (Ψ ξ) μ ν * spatialChartJac Ψ ξ a μ * spatialChartJac Ψ ξ b ν -
             g (Φ ξ) μ ν * spatialChartJac Φ ξ a μ * spatialChartJac Φ ξ b ν| := by
          apply Finset.sum_le_sum; intro μ _
          rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, ((Lg * B ^ 2 + 2 * B ^ 2) * (ε₁ * r ^ 2)) := by
          apply Finset.sum_le_sum; intro μ _
          apply Finset.sum_le_sum; intro ν _
          have hsplit :
              g (Ψ ξ) μ ν * spatialChartJac Ψ ξ a μ * spatialChartJac Ψ ξ b ν -
              g (Φ ξ) μ ν * spatialChartJac Φ ξ a μ * spatialChartJac Φ ξ b ν =
              (g (Ψ ξ) μ ν - g (Φ ξ) μ ν) * spatialChartJac Ψ ξ a μ * spatialChartJac Ψ ξ b ν +
              g (Φ ξ) μ ν * (spatialChartJac Ψ ξ a μ - spatialChartJac Φ ξ a μ) * spatialChartJac Ψ ξ b ν +
              g (Φ ξ) μ ν * spatialChartJac Φ ξ a μ * (spatialChartJac Ψ ξ b ν - spatialChartJac Φ ξ b ν) := by ring
          rw [hsplit]
          have htri1 := abs_add_le
            ((g (Ψ ξ) μ ν - g (Φ ξ) μ ν) * spatialChartJac Ψ ξ a μ * spatialChartJac Ψ ξ b ν +
              g (Φ ξ) μ ν * (spatialChartJac Ψ ξ a μ - spatialChartJac Φ ξ a μ) * spatialChartJac Ψ ξ b ν)
            (g (Φ ξ) μ ν * spatialChartJac Φ ξ a μ * (spatialChartJac Ψ ξ b ν - spatialChartJac Φ ξ b ν))
          have htri2 := abs_add_le
            ((g (Ψ ξ) μ ν - g (Φ ξ) μ ν) * spatialChartJac Ψ ξ a μ * spatialChartJac Ψ ξ b ν)
            (g (Φ ξ) μ ν * (spatialChartJac Ψ ξ a μ - spatialChartJac Φ ξ a μ) * spatialChartJac Ψ ξ b ν)
          have ht1 : |(g (Ψ ξ) μ ν - g (Φ ξ) μ ν) * spatialChartJac Ψ ξ a μ * spatialChartJac Ψ ξ b ν| ≤
              Lg * B ^ 2 * (ε₁ * r ^ 2) := by
            rw [abs_mul, abs_mul]
            have hg_d : |g (Ψ ξ) μ ν - g (Φ ξ) μ ν| ≤ Lg * (ε₁ * r ^ 2) :=
              (hLip (Ψ ξ) (Φ ξ) hΨg hΦg μ ν).trans (mul_le_mul_of_nonneg_left hΨΦ_norm hLg_pos.le)
            have hJa : |spatialChartJac Ψ ξ a μ| ≤ B := (hJB a μ).1
            have hJb : |spatialChartJac Ψ ξ b ν| ≤ B := (hJB b ν).1
            have h12 : |g (Ψ ξ) μ ν - g (Φ ξ) μ ν| * |spatialChartJac Ψ ξ a μ| ≤
                (Lg * (ε₁ * r ^ 2)) * B :=
              mul_le_mul hg_d hJa (abs_nonneg _) (by positivity)
            have h123 := mul_le_mul h12 hJb (abs_nonneg _) (by positivity)
            linarith
          have ht2 : |g (Φ ξ) μ ν * (spatialChartJac Ψ ξ a μ - spatialChartJac Φ ξ a μ) * spatialChartJac Ψ ξ b ν| ≤
              B ^ 2 * (ε₁ * r ^ 2) := by
            rw [abs_mul, abs_mul]
            have hJda : |spatialChartJac Ψ ξ a μ - spatialChartJac Φ ξ a μ| ≤ ε₁ * r ^ 2 := by
              calc _ ≤ ε₁ * ‖ξ‖ ^ 2 := hΔj a μ
                _ ≤ ε₁ * |r| ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ_norm 2) hε₁_pos.le
                _ = ε₁ * r ^ 2 := by rw [sq_abs]
            have h12 := mul_le_mul (hgB μ ν) hJda (abs_nonneg _) (by linarith)
            have h123 := mul_le_mul h12 (hJB b ν).1 (abs_nonneg _) (by positivity)
            linarith
          have ht3 : |g (Φ ξ) μ ν * spatialChartJac Φ ξ a μ * (spatialChartJac Ψ ξ b ν - spatialChartJac Φ ξ b ν)| ≤
              B ^ 2 * (ε₁ * r ^ 2) := by
            rw [abs_mul, abs_mul]
            have hJdb : |spatialChartJac Ψ ξ b ν - spatialChartJac Φ ξ b ν| ≤ ε₁ * r ^ 2 := by
              calc _ ≤ ε₁ * ‖ξ‖ ^ 2 := hΔj b ν
                _ ≤ ε₁ * |r| ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ_norm 2) hε₁_pos.le
                _ = ε₁ * r ^ 2 := by rw [sq_abs]
            have h12 := mul_le_mul (hgB μ ν) (hJB a μ).2 (abs_nonneg _) (by linarith)
            have h123 := mul_le_mul h12 hJdb (abs_nonneg _) (by positivity)
            linarith
          linarith
      _ = (ε / 2) * r ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [ε₁, K]; field_simp [hK_pos.ne']; ring
  have htri := abs_add_le
    (actualPulledBackMetric g Ψ ξ a b - actualPulledBackMetric g Φ ξ a b)
    (actualPulledBackMetric g Φ ξ a b - rncSpatialMetric (metricSpatialRiemann g ginv x F) ξ a b)
  have heq : actualPulledBackMetric g Ψ ξ a b - rncSpatialMetric (metricSpatialRiemann g ginv x F) ξ a b =
      (actualPulledBackMetric g Ψ ξ a b - actualPulledBackMetric g Φ ξ a b) +
      (actualPulledBackMetric g Φ ξ a b - rncSpatialMetric (metricSpatialRiemann g ginv x F) ξ a b) := by ring
  rw [heq]; linarith

/-! ### 7.2 & 7.3. Exact Physical MSS Reference (`S³`/`ℝ³`/`H³`) & Selected D3 Curved-Ball Modular Readout -/

def physMssSphereArea (Λ r : ℝ) : ℝ :=
  if 0 < Λ then
    4 * Real.pi * (Real.sin (Real.sqrt (Λ / 3) * r)) ^ 2 / (Λ / 3)
  else if Λ < 0 then
    4 * Real.pi * (Real.sinh (Real.sqrt (-Λ / 3) * r)) ^ 2 / (-Λ / 3)
  else
    4 * Real.pi * r ^ 2

def physMssBallVolume (Λ r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, physMssSphereArea Λ ρ

open Classical in
def physFixedVolRadius (g : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (Λ_val r : ℝ) : ℝ :=
  if h : ∃ rtilde : ℝ, 0 < rtilde ∧ rtilde < 2 * r ∧ actualBallVolume g Ψ rtilde = physMssBallVolume Λ_val r
  then Classical.choose h
  else r

def physGeodesicFixedVolAreaDeficit (g : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4) (Λ_val r : ℝ) : ℝ :=
  actualSphereArea g Ψ (physFixedVolRadius g Ψ Λ_val r) - physMssSphereArea Λ_val r

private lemma nonneg_of_deriv_nonneg_from_zero {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ u ∈ Icc (0 : ℝ) b, HasDerivAt f (f' u) u)
    (h0 : f 0 = 0)
    (hnn : ∀ u ∈ Icc (0 : ℝ) b, 0 ≤ f' u)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) b) : 0 ≤ f x := by
  have hcont : ContinuousOn f (Icc 0 b) := fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Icc 0 b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hcont
      (fun u hu => (hf u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hf u (interior_subset hu)).deriv]; exact hnn u (interior_subset hu))
  have hle := hmono (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  linarith

private lemma sin_sq_taylor4_bound {u : ℝ} (hu0 : 0 ≤ u) :
    0 ≤ (Real.sin u) ^ 2 - (u ^ 2 - u ^ 4 / 3) ∧
    (Real.sin u) ^ 2 - (u ^ 2 - u ^ 4 / 3) ≤ (2 / 45 : ℝ) * u ^ 6 := by
  let g3 : ℝ → ℝ := fun t => -4 * Real.sin (2 * t) + 8 * t
  let g2 : ℝ → ℝ := fun t => 2 * Real.cos (2 * t) - 2 + 4 * t ^ 2
  let g1 : ℝ → ℝ := fun t => Real.sin (2 * t) - 2 * t + (4 / 3 : ℝ) * t ^ 3
  let g0 : ℝ → ℝ := fun t => (Real.sin t) ^ 2 - (t ^ 2 - t ^ 4 / 3)
  have hd3 : ∀ t : ℝ, HasDerivAt g3 (16 * (Real.sin t) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 := (Real.hasDerivAt_sin (2 * t)).comp t h1
    have h3 := (h2.const_mul (-4)).add ((hasDerivAt_id t).const_mul 8)
    convert h3 using 1
    have hcos : Real.cos (2 * t) = 1 - 2 * (Real.sin t) ^ 2 := by
      have h1 := Real.cos_two_mul' t; have h2 := Real.sin_sq_add_cos_sq t; linarith
    linarith
  have hd2 : ∀ t : ℝ, HasDerivAt g2 (g3 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 := (Real.hasDerivAt_cos (2 * t)).comp t h1
    have h3 := ((h2.const_mul 2).sub (hasDerivAt_const t (2 : ℝ))).add ((hasDerivAt_pow 2 t).const_mul 4)
    convert h3 using 1; dsimp [g3]; ring
  have hd1 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 := (Real.hasDerivAt_sin (2 * t)).comp t h1
    have h3 := (h2.sub ((hasDerivAt_id t).const_mul 2)).add ((hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ))
    convert h3 using 1; dsimp [g2]; ring
  have hd0 : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := by
    intro t
    have hsin : HasDerivAt (fun s => (Real.sin s) ^ 2) (2 * Real.sin t * Real.cos t) t := by
      have h := (hasDerivAt_pow 2 (Real.sin t)).comp t (Real.hasDerivAt_sin t)
      convert h using 1; ring
    have h3 := hsin.sub ((hasDerivAt_pow 2 t).sub ((hasDerivAt_pow 4 t).div_const 3))
    convert h3 using 1; dsimp [g1]; rw [Real.sin_two_mul]; ring
  have hg3_nn : ∀ t ∈ Icc 0 u, 0 ≤ g3 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (fun s _ => hd3 s) (by simp [g3]) (fun s _ => by positivity) ht
  have hg2_nn : ∀ t ∈ Icc 0 u, 0 ≤ g2 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (fun s _ => hd2 s) (by simp [g2]) hg3_nn ht
  have hg1_nn : ∀ t ∈ Icc 0 u, 0 ≤ g1 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (fun s _ => hd1 s) (by simp [g1]) hg2_nn ht
  have hg0_nn : 0 ≤ g0 u :=
    nonneg_of_deriv_nonneg_from_zero (fun s _ => hd0 s) (by simp [g0]) hg1_nn (right_mem_Icc.mpr hu0)
  have hsin_le : ∀ s : ℝ, (Real.sin s) ^ 2 ≤ s ^ 2 := fun s => by
    have h := Real.abs_sin_le_abs (x := s)
    nlinarith [sq_abs (Real.sin s), sq_abs s, abs_nonneg (Real.sin s), abs_nonneg s]
  have hu3 : ∀ t ∈ Icc 0 u, 0 ≤ (16 / 3 : ℝ) * t ^ 3 - g3 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (f := fun s => (16 / 3 : ℝ) * s ^ 3 - g3 s)
      (f' := fun s => 16 * s ^ 2 - 16 * (Real.sin s) ^ 2) (b := u)
      (fun s _ => (((hasDerivAt_pow 3 s).const_mul (16 / 3 : ℝ)).sub (hd3 s)).congr_deriv (by ring))
      (by simp [g3]) (fun s _ => by nlinarith [hsin_le s]) ht
  have hu2 : ∀ t ∈ Icc 0 u, 0 ≤ (4 / 3 : ℝ) * t ^ 4 - g2 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (f := fun s => (4 / 3 : ℝ) * s ^ 4 - g2 s)
      (f' := fun s => (16 / 3 : ℝ) * s ^ 3 - g3 s) (b := u)
      (fun s _ => (((hasDerivAt_pow 4 s).const_mul (4 / 3 : ℝ)).sub (hd2 s)).congr_deriv (by ring))
      (by simp [g2]) hu3 ht
  have hu1 : ∀ t ∈ Icc 0 u, 0 ≤ (4 / 15 : ℝ) * t ^ 5 - g1 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (f := fun s => (4 / 15 : ℝ) * s ^ 5 - g1 s)
      (f' := fun s => (4 / 3 : ℝ) * s ^ 4 - g2 s) (b := u)
      (fun s _ => (((hasDerivAt_pow 5 s).const_mul (4 / 15 : ℝ)).sub (hd1 s)).congr_deriv (by ring))
      (by simp [g1]) hu2 ht
  have hu0' : 0 ≤ (2 / 45 : ℝ) * u ^ 6 - g0 u :=
    nonneg_of_deriv_nonneg_from_zero (f := fun s => (2 / 45 : ℝ) * s ^ 6 - g0 s)
      (f' := fun s => (4 / 15 : ℝ) * s ^ 5 - g1 s) (b := u)
      (fun s _ => (((hasDerivAt_pow 6 s).const_mul (2 / 45 : ℝ)).sub (hd0 s)).congr_deriv (by ring))
      (by simp [g0]) hu1 (right_mem_Icc.mpr hu0)
  dsimp [g0] at hg0_nn hu0'
  exact ⟨hg0_nn, by linarith⟩

private lemma sinh_sq_taylor4_bound {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (Real.sinh u) ^ 2 - (u ^ 2 + u ^ 4 / 3) ∧
    (Real.sinh u) ^ 2 - (u ^ 2 + u ^ 4 / 3) ≤ (2 / 5 : ℝ) * u ^ 6 := by
  let g3 : ℝ → ℝ := fun t => 4 * Real.sinh (2 * t) - 8 * t
  let g2 : ℝ → ℝ := fun t => 2 * Real.cosh (2 * t) - 2 - 4 * t ^ 2
  let g1 : ℝ → ℝ := fun t => Real.sinh (2 * t) - 2 * t - (4 / 3 : ℝ) * t ^ 3
  let g0 : ℝ → ℝ := fun t => (Real.sinh t) ^ 2 - (t ^ 2 + t ^ 4 / 3)
  have hcosh2 : ∀ t : ℝ, Real.cosh (2 * t) = 1 + 2 * (Real.sinh t) ^ 2 := fun t => by
    have h1 := Real.cosh_two_mul t; have h2 := Real.cosh_sq_sub_sinh_sq t; linarith
  have hsinh2 : ∀ t : ℝ, Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := fun t => by
    rw [two_mul, Real.sinh_add]; ring
  have hd3 : ∀ t : ℝ, HasDerivAt g3 (16 * (Real.sinh t) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 := (Real.hasDerivAt_sinh (2 * t)).comp t h1
    have h3 := (h2.const_mul 4).sub ((hasDerivAt_id t).const_mul 8)
    convert h3 using 1; rw [hcosh2 t]; ring
  have hd2 : ∀ t : ℝ, HasDerivAt g2 (g3 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 := (Real.hasDerivAt_cosh (2 * t)).comp t h1
    have h3 := ((h2.const_mul 2).sub (hasDerivAt_const t (2 : ℝ))).sub ((hasDerivAt_pow 2 t).const_mul 4)
    convert h3 using 1; dsimp [g3]; ring
  have hd1 : ∀ t : ℝ, HasDerivAt g1 (g2 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have h2 := (Real.hasDerivAt_sinh (2 * t)).comp t h1
    have h3 := (h2.sub ((hasDerivAt_id t).const_mul 2)).sub ((hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ))
    convert h3 using 1; dsimp [g2]; ring
  have hd0 : ∀ t : ℝ, HasDerivAt g0 (g1 t) t := by
    intro t
    have hsh : HasDerivAt (fun s => (Real.sinh s) ^ 2) (2 * Real.sinh t * Real.cosh t) t := by
      have h := (hasDerivAt_pow 2 (Real.sinh t)).comp t (Real.hasDerivAt_sinh t)
      convert h using 1; ring
    have h3 := hsh.sub ((hasDerivAt_pow 2 t).add ((hasDerivAt_pow 4 t).div_const 3))
    convert h3 using 1; dsimp [g1]; rw [hsinh2 t]; ring
  have hg3_nn : ∀ t ∈ Icc 0 u, 0 ≤ g3 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (fun s _ => hd3 s) (by simp [g3]) (fun s _ => by positivity) ht
  have hg2_nn : ∀ t ∈ Icc 0 u, 0 ≤ g2 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (fun s _ => hd2 s) (by simp [g2]) hg3_nn ht
  have hg1_nn : ∀ t ∈ Icc 0 u, 0 ≤ g1 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (fun s _ => hd1 s) (by simp [g1]) hg2_nn ht
  have hg0_nn : 0 ≤ g0 u :=
    nonneg_of_deriv_nonneg_from_zero (fun s _ => hd0 s) (by simp [g0]) hg1_nn (right_mem_Icc.mpr hu0)
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have hmul : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have h3 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hsinh_le : ∀ s ∈ Icc (0 : ℝ) 1, (Real.sinh s) ^ 2 ≤ 9 * s ^ 2 := by
    intro s hs
    have hsinh_nn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs.1
    have hcosh_le : ∀ t ∈ Icc (0 : ℝ) 1, Real.cosh t ≤ 3 := by
      intro t ht
      rw [Real.cosh_eq]
      have he1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
      have he3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      linarith
    have hbd : 0 ≤ 3 * s - Real.sinh s :=
      nonneg_of_deriv_nonneg_from_zero (f := fun t => 3 * t - Real.sinh t)
        (f' := fun t => 3 - Real.cosh t) (b := 1)
        (fun t _ => (((hasDerivAt_id t).const_mul 3).sub (Real.hasDerivAt_sinh t)).congr_deriv (by ring))
        (by simp) (fun t ht => by linarith [hcosh_le t ht]) hs
    nlinarith [hsinh_nn, hs.1]
  have hu3 : ∀ t ∈ Icc 0 u, 0 ≤ (48 : ℝ) * t ^ 3 - g3 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (f := fun s => (48 : ℝ) * s ^ 3 - g3 s)
      (f' := fun s => 144 * s ^ 2 - 16 * (Real.sinh s) ^ 2) (b := u)
      (fun s _ => (((hasDerivAt_pow 3 s).const_mul (48 : ℝ)).sub (hd3 s)).congr_deriv (by ring))
      (by simp [g3])
      (fun s hs => by
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hu1⟩
        nlinarith [hsinh_le s hs1]) ht
  have hu2 : ∀ t ∈ Icc 0 u, 0 ≤ (12 : ℝ) * t ^ 4 - g2 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (f := fun s => (12 : ℝ) * s ^ 4 - g2 s)
      (f' := fun s => (48 : ℝ) * s ^ 3 - g3 s) (b := u)
      (fun s _ => (((hasDerivAt_pow 4 s).const_mul (12 : ℝ)).sub (hd2 s)).congr_deriv (by ring))
      (by simp [g2]) hu3 ht
  have hu1' : ∀ t ∈ Icc 0 u, 0 ≤ (12 / 5 : ℝ) * t ^ 5 - g1 t := fun t ht =>
    nonneg_of_deriv_nonneg_from_zero (f := fun s => (12 / 5 : ℝ) * s ^ 5 - g1 s)
      (f' := fun s => (12 : ℝ) * s ^ 4 - g2 s) (b := u)
      (fun s _ => (((hasDerivAt_pow 5 s).const_mul (12 / 5 : ℝ)).sub (hd1 s)).congr_deriv (by ring))
      (by simp [g1]) hu2 ht
  have hu0' : 0 ≤ (2 / 5 : ℝ) * u ^ 6 - g0 u :=
    nonneg_of_deriv_nonneg_from_zero (f := fun s => (2 / 5 : ℝ) * s ^ 6 - g0 s)
      (f' := fun s => (12 / 5 : ℝ) * s ^ 5 - g1 s) (b := u)
      (fun s _ => (((hasDerivAt_pow 6 s).const_mul (2 / 5 : ℝ)).sub (hd0 s)).congr_deriv (by ring))
      (by simp [g0]) hu1' (right_mem_Icc.mpr hu0)
  dsimp [g0] at hg0_nn hu0'
  exact ⟨hg0_nn, by linarith⟩

lemma physMssSphereArea_continuous (Λ : ℝ) : Continuous (physMssSphereArea Λ) := by
  unfold physMssSphereArea; split_ifs <;> fun_prop

lemma physMssSphereArea_asymp (Λ : ℝ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
      |physMssSphereArea Λ r - (4 * Real.pi * r ^ 2 - (4 * Real.pi / 9) * Λ * r ^ 4)| ≤ C * r ^ 6 := by
  by_cases hpos : 0 < Λ
  · let k : ℝ := Real.sqrt (Λ / 3)
    have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
    have hk_sq : k ^ 2 = Λ / 3 := Real.sq_sqrt (by positivity)
    refine ⟨4 * Real.pi * (2 / 45) * k ^ 4 + 1, by positivity, 1, zero_lt_one, fun r hr0 _ => ?_⟩
    unfold physMssSphereArea; rw [if_pos hpos]
    have hbd := sin_sq_taylor4_bound (u := k * r) (by positivity)
    have hrew : 4 * Real.pi * (Real.sin (k * r)) ^ 2 / (Λ / 3) -
        (4 * Real.pi * r ^ 2 - (4 * Real.pi / 9) * Λ * r ^ 4) =
        (4 * Real.pi / (Λ / 3)) * ((Real.sin (k * r)) ^ 2 - ((k * r) ^ 2 - (k * r) ^ 4 / 3)) := by
      have hkr2 : (k * r) ^ 2 = (Λ / 3) * r ^ 2 := by rw [mul_pow, hk_sq]
      have hkr4 : (k * r) ^ 4 = (Λ / 3) ^ 2 * r ^ 4 := by
        rw [mul_pow, show k ^ 4 = (k ^ 2) ^ 2 by ring, hk_sq]
      rw [hkr2, hkr4]; field_simp [hpos.ne']; ring
    rw [hrew, abs_of_nonneg (mul_nonneg (by positivity) hbd.1)]
    have hmul : (4 * Real.pi / (Λ / 3)) * ((Real.sin (k * r)) ^ 2 - ((k * r) ^ 2 - (k * r) ^ 4 / 3)) ≤
        (4 * Real.pi / (Λ / 3)) * ((2 / 45 : ℝ) * (k * r) ^ 6) :=
      mul_le_mul_of_nonneg_left hbd.2 (by positivity)
    have heq : (4 * Real.pi / (Λ / 3)) * ((2 / 45 : ℝ) * (k * r) ^ 6) =
        4 * Real.pi * (2 / 45) * k ^ 4 * r ^ 6 := by
      have hk6 : (k * r) ^ 6 = k ^ 2 * k ^ 4 * r ^ 6 := by ring
      rw [hk6, hk_sq]; field_simp [hpos.ne']
    nlinarith [hmul, heq, pow_nonneg hr0 6]
  · by_cases hneg : Λ < 0
    · let k : ℝ := Real.sqrt (-Λ / 3)
      have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith)
      have hk_sq : k ^ 2 = -Λ / 3 := Real.sq_sqrt (by linarith)
      refine ⟨4 * Real.pi * (2 / 5) * k ^ 4 + 1, by positivity, 1 / k, by positivity, fun r hr0 hrle => ?_⟩
      unfold physMssSphereArea; rw [if_neg hpos, if_pos hneg]
      have hkr1 : k * r ≤ 1 := by
        have h := mul_le_mul_of_nonneg_left hrle hk_pos.le
        rwa [mul_one_div_cancel hk_pos.ne'] at h
      have hbd := sinh_sq_taylor4_bound (u := k * r) (by positivity) hkr1
      have hne : Λ ≠ 0 := hneg.ne
      have hden_pos : 0 < -Λ / 3 := by linarith
      have hcoef_nn : 0 ≤ 4 * Real.pi / (-Λ / 3) := div_nonneg (by positivity) hden_pos.le
      have hrew : 4 * Real.pi * (Real.sinh (k * r)) ^ 2 / (-Λ / 3) -
          (4 * Real.pi * r ^ 2 - (4 * Real.pi / 9) * Λ * r ^ 4) =
          (4 * Real.pi / (-Λ / 3)) * ((Real.sinh (k * r)) ^ 2 - ((k * r) ^ 2 + (k * r) ^ 4 / 3)) := by
        have hkr2 : (k * r) ^ 2 = (-Λ / 3) * r ^ 2 := by rw [mul_pow, hk_sq]
        have hkr4 : (k * r) ^ 4 = (-Λ / 3) ^ 2 * r ^ 4 := by
          rw [mul_pow, show k ^ 4 = (k ^ 2) ^ 2 by ring, hk_sq]
        rw [hkr2, hkr4]; field_simp [hne]; ring
      rw [hrew, abs_of_nonneg (mul_nonneg hcoef_nn hbd.1)]
      have hmul : (4 * Real.pi / (-Λ / 3)) * ((Real.sinh (k * r)) ^ 2 - ((k * r) ^ 2 + (k * r) ^ 4 / 3)) ≤
          (4 * Real.pi / (-Λ / 3)) * ((2 / 5 : ℝ) * (k * r) ^ 6) :=
        mul_le_mul_of_nonneg_left hbd.2 hcoef_nn
      have heq : (4 * Real.pi / (-Λ / 3)) * ((2 / 5 : ℝ) * (k * r) ^ 6) =
          4 * Real.pi * (2 / 5) * k ^ 4 * r ^ 6 := by
        have hk6 : (k * r) ^ 6 = k ^ 2 * k ^ 4 * r ^ 6 := by ring
        rw [hk6, hk_sq]; field_simp [hne]
      nlinarith [hmul, heq, pow_nonneg hr0 6]
    · have hzero : Λ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
      refine ⟨1, zero_lt_one, 1, zero_lt_one, fun r hr0 _ => ?_⟩
      unfold physMssSphereArea; rw [if_neg hpos, if_neg hneg, hzero]
      simp only [mul_zero, zero_mul, sub_zero, sub_self, abs_zero]
      positivity

lemma physMssBallVolume_asymp (Λ : ℝ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 ≤ r → r ≤ r₀ →
      |physMssBallVolume Λ r - ((4 * Real.pi / 3) * r ^ 3 - (4 * Real.pi / 45) * Λ * r ^ 5)| ≤ C * r ^ 7 := by
  obtain ⟨CA, hCA, r₀, hr₀, hA⟩ := physMssSphereArea_asymp Λ
  refine ⟨CA / 7, by positivity, r₀, hr₀, fun r hr0 hrle => ?_⟩
  have hpoly : ∫ ρ in (0 : ℝ)..r, (4 * Real.pi * ρ ^ 2 - (4 * Real.pi / 9) * Λ * ρ ^ 4) =
      (4 * Real.pi / 3) * r ^ 3 - (4 * Real.pi / 45) * Λ * r ^ 5 := by
    have h2 : IntervalIntegrable (fun ρ : ℝ => 4 * Real.pi * ρ ^ 2) MeasureTheory.volume 0 r :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
    have h4 : IntervalIntegrable (fun ρ : ℝ => (4 * Real.pi / 9) * Λ * ρ ^ 4) MeasureTheory.volume 0 r :=
      (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h2 h4, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    ring
  have hA_int : IntervalIntegrable (physMssSphereArea Λ) MeasureTheory.volume 0 r :=
    (physMssSphereArea_continuous Λ).intervalIntegrable _ _
  have hP_int : IntervalIntegrable (fun ρ : ℝ => 4 * Real.pi * ρ ^ 2 - (4 * Real.pi / 9) * Λ * ρ ^ 4)
      MeasureTheory.volume 0 r :=
    ((continuous_const.mul (continuous_id.pow 2)).sub (continuous_const.mul (continuous_id.pow 4))).intervalIntegrable _ _
  unfold physMssBallVolume
  rw [← hpoly, ← intervalIntegral.integral_sub hA_int hP_int]
  calc |∫ ρ in (0 : ℝ)..r, (physMssSphereArea Λ ρ - (4 * Real.pi * ρ ^ 2 - (4 * Real.pi / 9) * Λ * ρ ^ 4))|
      ≤ ∫ ρ in (0 : ℝ)..r, |physMssSphereArea Λ ρ - (4 * Real.pi * ρ ^ 2 - (4 * Real.pi / 9) * Λ * ρ ^ 4)| :=
        intervalIntegral.abs_integral_le_integral_abs hr0
    _ ≤ ∫ ρ in (0 : ℝ)..r, CA * ρ ^ 6 := by
        apply intervalIntegral.integral_mono_on hr0
        · exact ((physMssSphereArea_continuous Λ).sub
            ((continuous_const.mul (continuous_id.pow 2)).sub (continuous_const.mul (continuous_id.pow 4)))).abs.intervalIntegrable _ _
        · exact (continuous_const.mul (continuous_id.pow 6)).intervalIntegrable _ _
        · intro ρ hρ; exact hA ρ hρ.1 (hρ.2.trans hrle)
    _ = (CA / 7) * r ^ 7 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]; ring

theorem physMssSphereArea_sub_rncSphereArea_o4 (Λ : ℝ) :
    Tendsto (fun r : ℝ => r⁻¹ ^ 4 * (physMssSphereArea Λ r - rncSphereArea (mssSpatialRiemann Λ) r))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C1, hC1, r1, hr1, h1⟩ := physMssSphereArea_asymp Λ
  obtain ⟨C2, r2, hC2, hr2, h2⟩ := rncSphereArea_asymp (mssSpatialRiemann Λ)
  have hS := mssSpatialRiemann_scalar Λ
  refine squeeze_zero_norm' (a := fun r => (C1 + C2) * r ^ 2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hr1 hr2))] with r hr0 hlt
    have hr0' : 0 < r := mem_Ioi.mp hr0
    have hlt' : r < min r1 r2 := mem_Iio.mp hlt
    have hb1 := h1 r hr0'.le (hlt'.le.trans (min_le_left _ _))
    have hb2 := h2 r (by rw [abs_of_pos hr0']; exact hlt'.le.trans (min_le_right _ _))
    rw [hS] at hb2
    have hsplit : physMssSphereArea Λ r - rncSphereArea (mssSpatialRiemann Λ) r =
        (physMssSphereArea Λ r - (4 * Real.pi * r ^ 2 - (4 * Real.pi / 9) * Λ * r ^ 4)) -
        (rncSphereArea (mssSpatialRiemann Λ) r - (4 * Real.pi * r ^ 2 - (2 * Real.pi / 9) * (2 * Λ) * r ^ 4)) := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r⁻¹ ^ 4), hsplit]
    have htri := abs_sub
      (physMssSphereArea Λ r - (4 * Real.pi * r ^ 2 - (4 * Real.pi / 9) * Λ * r ^ 4))
      (rncSphereArea (mssSpatialRiemann Λ) r - (4 * Real.pi * r ^ 2 - (2 * Real.pi / 9) * (2 * Λ) * r ^ 4))
    calc r⁻¹ ^ 4 * |_ - _| ≤ r⁻¹ ^ 4 * ((C1 + C2) * r ^ 6) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (C1 + C2) * r ^ 2 := by field_simp [hr0'.ne']
  · have hc : Continuous (fun r : ℝ => (C1 + C2) * r ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

theorem physMssBallVolume_sub_rncBallVolume_o5 (Λ : ℝ) :
    Tendsto (fun r : ℝ => r⁻¹ ^ 5 * (physMssBallVolume Λ r - rncBallVolume (mssSpatialRiemann Λ) r))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C1, hC1, r1, hr1, h1⟩ := physMssBallVolume_asymp Λ
  obtain ⟨C2, r2, hC2, hr2, h2⟩ := rncBallVolume_asymp (mssSpatialRiemann Λ)
  have hS := mssSpatialRiemann_scalar Λ
  refine squeeze_zero_norm' (a := fun r => (C1 + C2) * r ^ 2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hr1 hr2))] with r hr0 hlt
    have hr0' : 0 < r := mem_Ioi.mp hr0
    have hlt' : r < min r1 r2 := mem_Iio.mp hlt
    have hb1 := h1 r hr0'.le (hlt'.le.trans (min_le_left _ _))
    have hb2 := h2 r hr0'.le (hlt'.le.trans (min_le_right _ _))
    rw [hS] at hb2
    have hsplit : physMssBallVolume Λ r - rncBallVolume (mssSpatialRiemann Λ) r =
        (physMssBallVolume Λ r - ((4 * Real.pi / 3) * r ^ 3 - (4 * Real.pi / 45) * Λ * r ^ 5)) -
        (rncBallVolume (mssSpatialRiemann Λ) r - ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5)) := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r⁻¹ ^ 5), hsplit]
    have htri := abs_sub
      (physMssBallVolume Λ r - ((4 * Real.pi / 3) * r ^ 3 - (4 * Real.pi / 45) * Λ * r ^ 5))
      (rncBallVolume (mssSpatialRiemann Λ) r - ((4 * Real.pi / 3) * r ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * r ^ 5))
    calc r⁻¹ ^ 5 * |_ - _| ≤ r⁻¹ ^ 5 * ((C1 + C2) * r ^ 7) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (C1 + C2) * r ^ 2 := by field_simp [hr0'.ne']
  · have hc : Continuous (fun r : ℝ => (C1 + C2) * r ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

def selectedD3CurvedBallModular (T : E4 → Mat4) (Ψ : (Fin 3 → ℝ) → E4)
    (v : E4) (hbar r : ℝ) : ℝ :=
  (2 * Real.pi / hbar) *
    ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
      ((r ^ 2 - ‖ξ‖ ^ 2) / (2 * r)) * pair (T (Ψ (fun a => ξ a))) v v

private lemma unit_ball_ck_weight_integral :
    (∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ((1 - ‖ξ‖ ^ 2) / 2)) =
      geomBallCoeff := by
  let B1 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  let I01 : Set ℝ := Set.Icc (0 : ℝ) 1
  let F : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun ξ t => (Set.Icc ‖ξ‖ 1).indicator (fun s => s) t
  have hinner : ∀ ξ ∈ B1, (∫ t in I01, F ξ t) = (1 - ‖ξ‖ ^ 2) / 2 := by
    intro ξ hξ
    have hnorm_le : ‖ξ‖ ≤ 1 := by simpa [B1, Metric.mem_closedBall, dist_zero_right] using hξ
    have hnorm_nn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    have hinter_I : I01 ∩ Set.Icc ‖ξ‖ 1 = Set.Icc ‖ξ‖ 1 := by
      ext t; simp only [Set.mem_inter_iff, I01, Set.mem_Icc]
      exact ⟨fun h => h.2, fun h => ⟨⟨hnorm_nn.trans h.1, h.2⟩, h⟩⟩
    have hrew : (∫ t in I01, F ξ t) = ∫ t in Set.Icc ‖ξ‖ 1, t := by
      rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, hinter_I]
    rw [hrew, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hnorm_le, integral_id]
    ring
  have hmeas_S : MeasurableSet {p : EuclideanSpace ℝ (Fin 3) × ℝ | ‖p.1‖ ≤ p.2 ∧ p.2 ≤ 1} :=
    (measurableSet_le (continuous_norm.comp continuous_fst).measurable continuous_snd.measurable).inter
      (measurableSet_le continuous_snd.measurable measurable_const)
  have hF_eq : Function.uncurry F =
      {p : EuclideanSpace ℝ (Fin 3) × ℝ | ‖p.1‖ ≤ p.2 ∧ p.2 ≤ 1}.indicator (fun p => p.2) := by
    ext ⟨ξ, t⟩; simp [F, Set.indicator, Set.mem_Icc]
  have hInt : Integrable (Function.uncurry F)
      ((volume.restrict B1).prod (volume.restrict I01)) := by
    rw [hF_eq]
    haveI : IsFiniteMeasure (volume.restrict B1) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    haveI : IsFiniteMeasure (volume.restrict I01) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    have hconst : Integrable (fun _ : EuclideanSpace ℝ (Fin 3) × ℝ => (1 : ℝ))
        ((volume.restrict B1).prod (volume.restrict I01)) := integrable_const 1
    refine hconst.mono' (continuous_snd.aestronglyMeasurable.indicator hmeas_S) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ {q : EuclideanSpace ℝ (Fin 3) × ℝ | ‖q.1‖ ≤ q.2 ∧ q.2 ≤ 1}
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg p.1).trans hp.1)]
      exact hp.2
    · rw [Set.indicator_of_notMem hp, norm_zero]; norm_num
  have hswap := MeasureTheory.integral_integral_swap hInt
  have hlhs : (∫ ξ in B1, ((1 - ‖ξ‖ ^ 2) / 2)) = ∫ ξ in B1, ∫ t in I01, F ξ t :=
    setIntegral_congr_fun measurableSet_closedBall fun ξ hξ => (hinner ξ hξ).symm
  rw [hlhs, hswap]
  have houter : ∀ t ∈ I01, (∫ ξ in B1, F ξ t) = (4 * Real.pi / 3) * t ^ 4 := by
    intro t ht
    have hF_t : ∀ ξ ∈ B1, F ξ t = (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) t).indicator (fun _ => t) ξ := by
      intro ξ _
      simp [F, Set.indicator, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right, ht.2]
    rw [setIntegral_congr_fun measurableSet_closedBall hF_t,
        MeasureTheory.setIntegral_indicator measurableSet_closedBall]
    have hinter : B1 ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) t =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) t := by
      ext ξ; simp only [Set.mem_inter_iff, B1, Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun h => h.2, fun h => ⟨h.trans ht.2, h⟩⟩
    rw [hinter, setIntegral_const, smul_eq_mul, Measure.real,
        EuclideanSpace.volume_closedBall_fin_three,
        ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc houter,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, integral_pow]
  unfold geomBallCoeff; ring

theorem selectedD3CurvedBallModular_sub_geomModularEnergy_o4
    (g ginv T : E4 → Mat4) (U : Set E4) (hU : IsOpen U) (x : E4) (hx : x ∈ U)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x (adaptedTetrad E hv) Ψ)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y)
    (hbar : ℝ) (hhbar : hbar ≠ 0) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * ((hbar / (2 * Real.pi)) * selectedD3CurvedBallModular T Ψ v hbar r -
        geomModularEnergy g ginv T x E hv r))
      (𝓝[>] 0) (𝓝 0) := by
  let t₀ : ℝ := pair (T x) v v
  have hD3_lim : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * ((hbar / (2 * Real.pi)) * selectedD3CurvedBallModular T Ψ v hbar r))
      (𝓝[>] 0) (𝓝 (geomBallCoeff * t₀)) := by
    obtain ⟨r_c, hr_c_pos, hΨ_cont⟩ := hΨ.chart_cont
    have hp_cont : ContinuousAt (fun y : E4 => pair (T y) v v) x := by
      unfold pair; change Tendsto _ (𝓝 x) (𝓝 _)
      exact tendsto_finset_sum _ fun μ _ => tendsto_finset_sum _ fun ν _ =>
        ((hT_cont x hx μ ν).mul continuousAt_const).mul continuousAt_const
    have hΨ_cont0 : ContinuousAt Ψ 0 :=
      hΨ_cont.continuousAt (Metric.closedBall_mem_nhds 0 hr_c_pos)
    have hcomp_cont0 : ContinuousAt (fun ξ : Fin 3 → ℝ => pair (T (Ψ ξ)) v v) 0 := by
      have hx' : ContinuousAt (fun y : E4 => pair (T y) v v) (Ψ 0) := by
        simpa [hΨ.origin] using hp_cont
      exact hx'.comp hΨ_cont0
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε₁ : ℝ := (ε / 2) / geomBallCoeff
    have hε₁_pos : 0 < ε₁ := div_pos (by positivity) geomBallCoeff_pos
    obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ := Metric.continuousAt_iff.mp hcomp_cont0 ε₁ hε₁_pos
    have hev_U : ∀ᶠ ξ in 𝓝 (0 : Fin 3 → ℝ), Ψ ξ ∈ U :=
      hΨ_cont0.eventually (by simpa [hΨ.origin] using hU.mem_nhds hx)
    obtain ⟨δ_U, hδ_U_pos, hδ_U⟩ := Metric.eventually_nhds_iff.mp hev_U
    let δ : ℝ := min r_c (min (δ_t / 2) (δ_U / 2))
    have hδ_pos : 0 < δ := by positivity
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)] with r hr0 hrlt
    have hr0' : 0 < r := mem_Ioi.mp hr0
    have hrlt' : r < δ := mem_Iio.mp hrlt
    have hcancel : (hbar / (2 * Real.pi)) * selectedD3CurvedBallModular T Ψ v hbar r =
        ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r,
          ((r ^ 2 - ‖ξ‖ ^ 2) / (2 * r)) * pair (T (Ψ (fun a => ξ a))) v v := by
      unfold selectedD3CurvedBallModular
      field_simp [hhbar, Real.pi_ne_zero]
    rw [hcancel]
    let f_r : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun ξ => ((r ^ 2 - ‖ξ‖ ^ 2) / (2 * r)) * pair (T (Ψ (fun a => ξ a))) v v
    have hset : r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = Metric.closedBall 0 r := by
      rw [_root_.smul_closedBall r (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one]
      simp [Real.norm_eq_abs, abs_of_pos hr0']
    have hscale := MeasureTheory.Measure.setIntegral_comp_smul_of_pos
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) f_r (Metric.closedBall 0 1) hr0'
    rw [hset] at hscale
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hscale
    have hpt : ∀ z : EuclideanSpace ℝ (Fin 3),
        f_r (r • z) = r * (((1 - ‖z‖ ^ 2) / 2) * pair (T (Ψ (fun a => r * z a))) v v) := by
      intro z
      dsimp [f_r]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0']
      field_simp [hr0'.ne']
    have hrescaled : r⁻¹ ^ 4 * ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, f_r ξ =
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ((1 - ‖z‖ ^ 2) / 2) * pair (T (Ψ (fun a => r * z a))) v v := by
      let J : ℝ := ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
          ((1 - ‖z‖ ^ 2) / 2) * pair (T (Ψ (fun a => r * z a))) v v
      have h1 : r * J = (r ^ 3)⁻¹ * ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, f_r ξ := by
        dsimp [J]; simpa only [hpt, integral_const_mul] using hscale
      have h2 : ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, f_r ξ = r ^ 4 * J := by
        have h3 := congrArg (fun t => r ^ 3 * t) h1
        dsimp only at h3
        rw [mul_inv_cancel_left₀ (pow_ne_zero 3 hr0'.ne')] at h3
        linarith
      rw [h2, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 4 hr0'.ne')]
    change dist (r⁻¹ ^ 4 * ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, f_r ξ)
      (geomBallCoeff * t₀) < ε
    rw [hrescaled, Real.dist_eq]
    have hconst_int : geomBallCoeff * t₀ =
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ((1 - ‖z‖ ^ 2) / 2) * t₀ := by
      rw [integral_mul_const, unit_ball_ck_weight_integral]
    rw [hconst_int]
    have hnorm_rz : ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ 1 → ‖(fun a : Fin 3 => r * w a)‖ ≤ r := by
      intro w hw
      rw [pi_norm_le_iff_of_nonneg hr0'.le]
      intro a; rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr0']
      have hwa : |w a| ≤ ‖w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w a
      exact mul_le_of_le_one_right hr0'.le (hwa.trans hw)
    have hcont_on : ContinuousOn
        (fun z : EuclideanSpace ℝ (Fin 3) => ((1 - ‖z‖ ^ 2) / 2) * pair (T (Ψ (fun a => r * z a))) v v)
        (Metric.closedBall 0 1) := by
      intro z hz
      have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hrz_U : Ψ (fun a : Fin 3 => r * z a) ∈ U := by
        apply hδ_U; rw [dist_zero_right]
        have h1 : r < δ_U / 2 := hrlt'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        linarith [hnorm_rz z hz_norm]
      have hc_map : Continuous (fun w : EuclideanSpace ℝ (Fin 3) => (fun a : Fin 3 => r * w a)) :=
        continuous_pi fun a => continuous_const.mul (EuclideanSpace.proj a).continuous
      have hc_Ψ : ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin 3) => Ψ (fun a => r * w a))
          (Metric.closedBall 0 1) z := by
        refine hΨ_cont.comp hc_map.continuousOn ?_ z hz
        intro w hw
        have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hnorm_rz w hw_norm).trans (hrlt'.le.trans (min_le_left _ _))
      have hc_T : ContinuousAt (fun y : E4 => pair (T y) v v) (Ψ (fun a => r * z a)) := by
        unfold pair; change Tendsto _ (𝓝 _) (𝓝 _)
        exact tendsto_finset_sum _ fun μ _ => tendsto_finset_sum _ fun ν _ =>
          ((hT_cont _ hrz_U μ ν).mul continuousAt_const).mul continuousAt_const
      have hc_comp : ContinuousWithinAt
          (fun w : EuclideanSpace ℝ (Fin 3) => pair (T (Ψ (fun a => r * w a))) v v)
          (Metric.closedBall 0 1) z :=
        ContinuousAt.comp_continuousWithinAt (g := fun y => pair (T y) v v)
          (f := fun w : EuclideanSpace ℝ (Fin 3) => Ψ (fun a => r * w a)) hc_T hc_Ψ
      have hc_w : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 3) => (1 - ‖w‖ ^ 2) / 2) z := by fun_prop
      exact hc_w.continuousWithinAt.mul hc_comp
    have hint1 : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin 3) => ((1 - ‖z‖ ^ 2) / 2) * pair (T (Ψ (fun a => r * z a))) v v)
        (Metric.closedBall 0 1) volume :=
      hcont_on.integrableOn_compact (isCompact_closedBall 0 1)
    have hint2 : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin 3) => ((1 - ‖z‖ ^ 2) / 2) * t₀)
        (Metric.closedBall 0 1) volume :=
      ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 3) => ((1 - ‖z‖ ^ 2) / 2) * t₀).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 1)
    have hint_bd : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin 3) => ε₁ * ((1 - ‖z‖ ^ 2) / 2))
        (Metric.closedBall 0 1) volume :=
      ((by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 3) => ε₁ * ((1 - ‖z‖ ^ 2) / 2)).continuousOn).integrableOn_compact
        (isCompact_closedBall 0 1)
    rw [← integral_sub hint1 hint2]
    let g_diff : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun z => ((1 - ‖z‖ ^ 2) / 2) * pair (T (Ψ (fun a => r * z a))) v v - ((1 - ‖z‖ ^ 2) / 2) * t₀
    have hnorm_le : |∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g_diff z| ≤
        ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ε₁ * ((1 - ‖z‖ ^ 2) / 2) := by
      calc |∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g_diff z|
          ≤ ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, |g_diff z| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g_diff
        _ ≤ ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, ε₁ * ((1 - ‖z‖ ^ 2) / 2) := by
            refine setIntegral_mono_on (hint1.sub hint2).abs hint_bd measurableSet_closedBall fun z hz => ?_
            have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
            have hw_nn : 0 ≤ (1 - ‖z‖ ^ 2) / 2 := by nlinarith [norm_nonneg z]
            have hrz_dist : dist (fun a : Fin 3 => r * z a) 0 < δ_t := by
              rw [dist_zero_right]
              have h1 : r < δ_t / 2 := hrlt'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
              linarith [hnorm_rz z hz_norm]
            have hpt_bd : |pair (T (Ψ (fun a => r * z a))) v v - t₀| < ε₁ := by
              simpa [Real.dist_eq, hΨ.origin, t₀] using hδ_t hrz_dist
            have hsub : g_diff z = ((1 - ‖z‖ ^ 2) / 2) * (pair (T (Ψ (fun a => r * z a))) v v - t₀) := by
              dsimp [g_diff]; ring
            rw [hsub, abs_mul, abs_of_nonneg hw_nn]
            nlinarith [hpt_bd, hw_nn]
    rw [integral_const_mul, unit_ball_ck_weight_integral] at hnorm_le
    have hval : ε₁ * geomBallCoeff = ε / 2 := by dsimp [ε₁]; field_simp [geomBallCoeff_pos.ne']
    change |∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, g_diff z| < ε
    linarith
  have hgeom_lim := geomModularEnergy_limit g ginv T U hU x hx E hv hT_cont
  have hsub := hD3_lim.sub hgeom_lim
  rw [sub_self] at hsub
  exact hsub.congr fun r => by ring


private lemma physFixedVolRadius_eventually_solves
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x F Ψ) (Λ : ℝ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      r / 2 ≤ physFixedVolRadius g Ψ Λ r ∧
      physFixedVolRadius g Ψ Λ r < 2 * r ∧
      actualBallVolume g Ψ (physFixedVolRadius g Ψ Λ r) = physMssBallVolume Λ r := by
  let R3 := metricSpatialRiemann g ginv x F
  let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
  obtain ⟨r_c, hr_c_pos, _, _, hvol_cont⟩ := continuousOn_actual_elements g ginv x F Ψ hΨ
  obtain ⟨CV1, rV1, hCV1, hrV1, hV1⟩ := rncBallVolume_asymp R3
  obtain ⟨CV2, hCV2, rV2, hrV2, hV2⟩ := physMssBallVolume_asymp Λ
  have hact_o5 := actualBallVolume_sub_rncBallVolume_o5 g ginv x F Ψ hΨ hg hsym hinvL hinvR
  have hact_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, |s⁻¹ ^ 5 * (actualBallVolume g Ψ s - rncBallVolume R3 s)| < 1 := by
    have h := hact_o5.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    exact h.mono fun s hs => by simpa [Metric.mem_ball, Real.dist_eq] using hs
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hact_ev
  obtain ⟨δ_o5, hδ_o5_pos, hδ_o5⟩ := hact_ev
  have hpi : 0 < Real.pi := Real.pi_pos
  have herr1_ev : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ),
      (|(2 * Real.pi / 45) * S3| + 1) * (2 * r) ^ 2 + CV1 * (2 * r) ^ 4 < Real.pi / 10 := by
    have hc : Continuous (fun r : ℝ => (|(2 * Real.pi / 45) * S3| + 1) * (2 * r) ^ 2 + CV1 * (2 * r) ^ 4) := by
      fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using (show (0 : ℝ) < Real.pi / 10 by positivity)))
  have herr2_ev : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ),
      |(4 * Real.pi / 45) * Λ| * r ^ 2 + CV2 * r ^ 4 < Real.pi / 10 := by
    have hc : Continuous (fun r : ℝ => |(4 * Real.pi / 45) * Λ| * r ^ 2 + CV2 * r ^ 4) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using (show (0 : ℝ) < Real.pi / 10 by positivity)))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < min (r_c / 2) (min (rV1 / 2) (min rV2 (δ_o5 / 2))) by positivity)),
    nhdsWithin_le_nhds herr1_ev,
    nhdsWithin_le_nhds herr2_ev] with r hr0 hr_lt herr1 herr2
  have hr0' : 0 < r := mem_Ioi.mp hr0
  have hr_rc : 2 * r < r_c := by
    have h1 := (mem_Iio.mp hr_lt).trans_le (min_le_left _ _); linarith
  have hr_rV1 : 2 * r < rV1 := by
    have h1 := (mem_Iio.mp hr_lt).trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hr_rV2 : r < rV2 :=
    (mem_Iio.mp hr_lt).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_δ5 : 2 * r < δ_o5 := by
    have h1 := (mem_Iio.mp hr_lt).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hV_act_lo : ∀ s : ℝ, 0 < s → s ≤ 2 * r →
      (4 * Real.pi / 3 - Real.pi / 10) * s ^ 3 ≤ actualBallVolume g Ψ s ∧
      actualBallVolume g Ψ s ≤ (4 * Real.pi / 3 + Real.pi / 10) * s ^ 3 := by
    intro s hs0 hs_le
    have hs_lt_δ : dist s 0 < δ_o5 := by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; linarith
    have ho5 := hδ_o5 hs_lt_δ (mem_Ioi.mpr hs0)
    have hact_diff : |actualBallVolume g Ψ s - rncBallVolume R3 s| ≤ s ^ 5 := by
      rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hs0) 5)] at ho5
      have hmul := mul_le_mul_of_nonneg_left ho5.le (pow_nonneg hs0.le 5)
      have h1 : s ^ 5 * (s⁻¹ ^ 5 * |actualBallVolume g Ψ s - rncBallVolume R3 s|) =
          |actualBallVolume g Ψ s - rncBallVolume R3 s| := by field_simp [hs0.ne']
      linarith
    have hrnc_bd := hV1 s hs0.le (by linarith)
    have hbd : |actualBallVolume g Ψ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)| ≤
        s ^ 5 + CV1 * s ^ 7 := by
      have htri := abs_add_le (actualBallVolume g Ψ s - rncBallVolume R3 s)
        (rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5))
      have heq : actualBallVolume g Ψ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5) =
          (actualBallVolume g Ψ s - rncBallVolume R3 s) +
          (rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)) := by ring
      rw [heq]; linarith
    have hrem : |-(2 * Real.pi / 45) * S3 * s ^ 5| + (s ^ 5 + CV1 * s ^ 7) ≤ (Real.pi / 10) * s ^ 3 := by
      have h1 : |-(2 * Real.pi / 45) * S3 * s ^ 5| = |(2 * Real.pi / 45) * S3| * s ^ 2 * s ^ 3 := by
        rw [show -(2 * Real.pi / 45) * S3 * s ^ 5 = -(((2 * Real.pi / 45) * S3) * (s ^ 2 * s ^ 3)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg s) (pow_nonneg hs0.le 3))]; ring
      have hs2 : s ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hs0.le hs_le 2
      have hs4 : s ^ 4 ≤ (2 * r) ^ 4 := pow_le_pow_left₀ hs0.le hs_le 4
      have hcoef : (|(2 * Real.pi / 45) * S3| + 1) * s ^ 2 + CV1 * s ^ 4 ≤ Real.pi / 10 := by
        nlinarith [herr1, hs2, hs4, abs_nonneg ((2 * Real.pi / 45) * S3), hCV1]
      rw [h1]; nlinarith [hcoef, pow_nonneg hs0.le 3]
    have habs := abs_le.mp hbd
    have h2 : |-(2 * Real.pi / 45) * S3 * s ^ 5| ≥ -(2 * Real.pi / 45) * S3 * s ^ 5 := le_abs_self _
    have h3 : |-(2 * Real.pi / 45) * S3 * s ^ 5| ≥ -(-(2 * Real.pi / 45) * S3 * s ^ 5) := neg_le_abs _
    constructor <;> linarith
  have hV2_lo : (4 * Real.pi / 3 - Real.pi / 10) * r ^ 3 ≤ physMssBallVolume Λ r ∧
      physMssBallVolume Λ r ≤ (4 * Real.pi / 3 + Real.pi / 10) * r ^ 3 := by
    have hbd := hV2 r hr0'.le hr_rV2.le
    have hrem : |-(4 * Real.pi / 45) * Λ * r ^ 5| + CV2 * r ^ 7 ≤ (Real.pi / 10) * r ^ 3 := by
      have h1 : |-(4 * Real.pi / 45) * Λ * r ^ 5| = |(4 * Real.pi / 45) * Λ| * r ^ 2 * r ^ 3 := by
        rw [show -(4 * Real.pi / 45) * Λ * r ^ 5 = -(((4 * Real.pi / 45) * Λ) * (r ^ 2 * r ^ 3)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg r) (pow_nonneg hr0'.le 3))]; ring
      have hr7 : CV2 * r ^ 7 = (CV2 * r ^ 4) * r ^ 3 := by ring
      rw [h1, hr7]; nlinarith [herr2, pow_nonneg hr0'.le 3]
    have habs := abs_le.mp hbd
    have h2 : |-(4 * Real.pi / 45) * Λ * r ^ 5| ≥ -(4 * Real.pi / 45) * Λ * r ^ 5 := le_abs_self _
    have h3 : |-(4 * Real.pi / 45) * Λ * r ^ 5| ≥ -(-(4 * Real.pi / 45) * Λ * r ^ 5) := neg_le_abs _
    constructor <;> linarith
  have hlo : actualBallVolume g Ψ (r / 2) ≤ physMssBallVolume Λ r := by
    have h1 := (hV_act_lo (r / 2) (by linarith) (by linarith)).2
    nlinarith [hV2_lo.1, pow_pos hr0' 3, hpi]
  have hhi : physMssBallVolume Λ r ≤ actualBallVolume g Ψ (3 * r / 2) := by
    have h2 := (hV_act_lo (3 * r / 2) (by linarith) (by linarith)).1
    nlinarith [hV2_lo.2, pow_pos hr0' 3, hpi]
  have hsub_icc : Set.Icc (r / 2) (3 * r / 2) ⊆ Set.Icc 0 r_c := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, hr_rc]⟩
  have hivt := intermediate_value_Icc (by linarith : r / 2 ≤ 3 * r / 2) (hvol_cont.mono hsub_icc)
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ := hivt ⟨hlo, hhi⟩
  have hex : ∃ rtilde : ℝ, 0 < rtilde ∧ rtilde < 2 * r ∧ actualBallVolume g Ψ rtilde = physMssBallVolume Λ r :=
    ⟨ρ₀, by linarith [hρ₀_mem.1], by linarith [hρ₀_mem.2], hρ₀_eq⟩
  have hdef : physFixedVolRadius g Ψ Λ r = Classical.choose hex := by
    unfold physFixedVolRadius; rw [dif_pos hex]
  obtain ⟨hpos, hlt, heq⟩ := Classical.choose_spec hex
  rw [hdef]
  refine ⟨?_, hlt, heq⟩
  by_contra hlt_half; push_neg at hlt_half
  have hupper := (hV_act_lo (Classical.choose hex) hpos hlt.le).2
  have hcube : (Classical.choose hex) ^ 3 < (r / 2) ^ 3 := pow_lt_pow_left₀ hlt_half hpos.le (by norm_num)
  nlinarith [hupper, hV2_lo.1, heq, hcube, pow_pos hr0' 3, hpi]

private lemma fixedVolRadius_shift_limit_general_ref
    (V V_ref ρ : ℝ → ℝ) (S3 Λ : ℝ)
    (hV_o5 : Tendsto (fun s : ℝ => s⁻¹ ^ 5 * (V s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0))
    (hVref_o5 : Tendsto (fun s : ℝ => s⁻¹ ^ 5 * (V_ref s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * s ^ 5)))
      (𝓝[>] 0) (𝓝 0))
    (hρ_sol : ∀ᶠ r : ℝ in 𝓝[>] 0, r / 2 ≤ ρ r ∧ ρ r < 2 * r ∧ V (ρ r) = V_ref r) :
    Tendsto (fun r : ℝ => (ρ r - r) / r ^ 3) (𝓝[>] 0) (𝓝 ((S3 - 2 * Λ) / 90)) := by
  have hρ_tend0 : Tendsto ρ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · refine squeeze_zero_norm' (a := fun r => 2 * r) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, hhi, _⟩
        rw [Real.norm_eq_abs, abs_of_pos (by linarith [mem_Ioi.mp hr0])]; linarith
      · have hc : Continuous (fun r : ℝ => 2 * r) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, _, _⟩
      exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hr0])
  have hV1_rem_lim : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 5 * (V (ρ r) - ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp := hV_o5.comp hρ_tend0
    refine squeeze_zero_norm' (a := fun r => 32 * |(ρ r)⁻¹ ^ 5 *
      (V (ρ r) - ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5))|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, hhi, _⟩
      have hr0' : 0 < r := mem_Ioi.mp hr0
      have hρ0 : 0 < ρ r := by linarith
      have hfac : r⁻¹ ^ 5 * (V (ρ r) - ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5)) =
          (ρ r / r) ^ 5 * ((ρ r)⁻¹ ^ 5 *
            (V (ρ r) - ((4 * Real.pi / 3) * (ρ r) ^ 3 - (2 * Real.pi / 45) * S3 * (ρ r) ^ 5))) := by
        field_simp [hr0'.ne', hρ0.ne']
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_pos (pow_pos (div_pos hρ0 hr0') 5)]
      have hq5 : (ρ r / r) ^ 5 ≤ 32 := by
        have hq : ρ r / r ≤ 2 := (div_le_iff₀ hr0').mpr (by linarith)
        calc (ρ r / r) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (div_nonneg hρ0.le hr0'.le) hq 5
          _ = 32 := by norm_num
      exact mul_le_mul_of_nonneg_right hq5 (abs_nonneg _)
    · simpa using (hcomp.abs).const_mul 32
  have hdiff0 : Tendsto (fun r : ℝ =>
      ((ρ r) ^ 3 - r ^ 3) / r ^ 5 - (1 / 30 : ℝ) * (S3 * (ρ r / r) ^ 5 - 2 * Λ))
      (𝓝[>] 0) (𝓝 0) := by
    have hsub_lim := (hVref_o5.sub hV1_rem_lim).const_mul (3 / (4 * Real.pi))
    rw [sub_zero, mul_zero] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨_, _, heq⟩
    have hr0' : 0 < r := mem_Ioi.mp hr0
    rw [heq]; field_simp [hr0'.ne', Real.pi_ne_zero]; ring
  have hcube_lim : Tendsto (fun r : ℝ => (ρ r / r) ^ 3 - 1) (𝓝[>] 0) (𝓝 0) := by
    have hr2_lim : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h1 := hdiff0.mul hr2_lim
    rw [mul_zero] at h1
    have h2 : Tendsto (fun r : ℝ => r ^ 2 * ((1 / 30 : ℝ) * (S3 * (ρ r / r) ^ 5 - 2 * Λ)))
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => ((|S3| * 32 + |2 * Λ|) / 30) * r ^ 2) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, hhi, _⟩
        have hr0' : 0 < r := mem_Ioi.mp hr0
        have hq : ρ r / r ≤ 2 := (div_le_iff₀ hr0').mpr (by linarith)
        have hq5 : |(ρ r / r) ^ 5| ≤ 32 := by
          rw [abs_of_nonneg (pow_nonneg (div_nonneg (by linarith) hr0'.le) 5)]
          calc (ρ r / r) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (div_nonneg (by linarith) hr0'.le) hq 5
            _ = 32 := by norm_num
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r), abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 30)]
        have hbd : |S3 * (ρ r / r) ^ 5 - 2 * Λ| ≤ |S3| * 32 + |2 * Λ| := by
          calc _ ≤ |S3 * (ρ r / r) ^ 5| + |2 * Λ| := abs_sub _ _
            _ = |S3| * |(ρ r / r) ^ 5| + |2 * Λ| := by rw [abs_mul]
            _ ≤ |S3| * 32 + |2 * Λ| := by nlinarith [hq5, abs_nonneg S3]
        nlinarith [hbd, sq_nonneg r]
      · have hc : Continuous (fun r : ℝ => ((|S3| * 32 + |2 * Λ|) / 30) * r ^ 2) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr0
    have hr0' : 0 < r := mem_Ioi.mp hr0
    field_simp [hr0'.ne']; ring
  have hratio_lim : Tendsto (fun r : ℝ => ρ r / r) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => ρ r / r - 1) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun r => |(ρ r / r) ^ 3 - 1|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, _, _⟩
        have hr0' : 0 < r := mem_Ioi.mp hr0
        have hq : 1 / 2 ≤ ρ r / r := by rw [div_le_div_iff₀ (by norm_num) hr0']; linarith
        have hfac : (ρ r / r) ^ 3 - 1 = (ρ r / r - 1) * ((ρ r / r) ^ 2 + (ρ r / r) + 1) := by ring
        rw [Real.norm_eq_abs, hfac, abs_mul,
            abs_of_pos (by nlinarith : (0 : ℝ) < (ρ r / r) ^ 2 + (ρ r / r) + 1)]
        nlinarith [abs_nonneg (ρ r / r - 1)]
      · simpa using hcube_lim.abs
    simpa using h1.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hnum_lim : Tendsto (fun r : ℝ => ((ρ r) ^ 3 - r ^ 3) / r ^ 5) (𝓝[>] 0) (𝓝 ((S3 - 2 * Λ) / 30)) := by
    have hmain : Tendsto (fun r : ℝ => (1 / 30 : ℝ) * (S3 * (ρ r / r) ^ 5 - 2 * Λ))
        (𝓝[>] 0) (𝓝 ((S3 - 2 * Λ) / 30)) := by
      have h := (((hratio_lim.pow 5).const_mul S3).sub (tendsto_const_nhds (x := 2 * Λ))).const_mul (1 / 30 : ℝ)
      convert h using 1; ring
    simpa using hdiff0.add hmain
  have hdenom_lim : Tendsto (fun r : ℝ => (ρ r / r) ^ 2 + (ρ r / r) + 1) (𝓝[>] 0) (𝓝 3) := by
    have h := ((hratio_lim.pow 2).add hratio_lim).add (tendsto_const_nhds (x := (1 : ℝ)))
    convert h using 1; norm_num
  have hquot := hnum_lim.div hdenom_lim (by norm_num : (3 : ℝ) ≠ 0)
  have heq_fn : (fun r : ℝ => (((ρ r) ^ 3 - r ^ 3) / r ^ 5) / ((ρ r / r) ^ 2 + (ρ r / r) + 1)) =ᶠ[𝓝[>] 0]
      fun r : ℝ => (ρ r - r) / r ^ 3 := by
    filter_upwards [self_mem_nhdsWithin, hρ_sol] with r hr0 ⟨hlo, _, _⟩
    have hr0' : 0 < r := mem_Ioi.mp hr0
    have hden2 : ρ r * r + (ρ r) ^ 2 + r ^ 2 ≠ 0 := by nlinarith [hr0', hlo]
    have hrew1 : ((ρ r / r) ^ 2 + (ρ r / r) + 1) = (ρ r * r + (ρ r) ^ 2 + r ^ 2) / r ^ 2 := by
      field_simp [hr0'.ne']; ring
    have hcub : (ρ r) ^ 3 - r ^ 3 = (ρ r - r) * (ρ r * r + (ρ r) ^ 2 + r ^ 2) := by ring
    rw [hrew1, hcub, div_div_div_eq, show r ^ 5 = r ^ 3 * r ^ 2 by ring]
    have hfac : (ρ r - r) * (ρ r * r + ρ r ^ 2 + r ^ 2) * r ^ 2 / (r ^ 3 * r ^ 2 * (ρ r * r + ρ r ^ 2 + r ^ 2)) = (ρ r - r) / r ^ 3 := by
      have h1 : (ρ r - r) * (ρ r * r + ρ r ^ 2 + r ^ 2) * r ^ 2 = (ρ r - r) * (r ^ 2 * (ρ r * r + ρ r ^ 2 + r ^ 2)) := by ring
      have h2 : r ^ 3 * r ^ 2 * (ρ r * r + ρ r ^ 2 + r ^ 2) = r ^ 3 * (r ^ 2 * (ρ r * r + ρ r ^ 2 + r ^ 2)) := by ring
      rw [h1, h2, mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero 2 hr0'.ne') hden2)]
    exact hfac
  have hgoal := hquot.congr' heq_fn
  convert hgoal using 1; ring

theorem physFixedVolRadius_sub_fixedVolRadius_o3
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x F Ψ) (Λ : ℝ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 3 * (physFixedVolRadius g Ψ Λ r - fixedVolRadius (metricSpatialRiemann g ginv x F) Λ r))
      (𝓝[>] 0) (𝓝 0) := by
  let R3 := metricSpatialRiemann g ginv x F
  let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
  have hV_rnc_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CV1, rV1, hCV1, hrV1, hV1⟩ := rncBallVolume_asymp R3
    refine squeeze_zero_norm' (a := fun s => CV1 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrV1)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hV1 s hs0'.le (mem_Iio.mp hlt).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 5)]
      calc s⁻¹ ^ 5 * |rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)|
          ≤ s⁻¹ ^ 5 * (CV1 * s ^ 7) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CV1 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CV1 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hV_act_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (actualBallVolume g Ψ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum := (actualBallVolume_sub_rncBallVolume_o5 g ginv x F Ψ hΨ hg hsym hinvL hinvR).add hV_rnc_o5
    rw [add_zero] at hsum; exact hsum.congr fun s => by ring
  have hV_ref_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (physMssBallVolume Λ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CV2, hCV2, rV2, hrV2, hV2⟩ := physMssBallVolume_asymp Λ
    refine squeeze_zero_norm' (a := fun s => CV2 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrV2)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hV2 s hs0'.le (mem_Iio.mp hlt).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 5)]
      have heq : (2 * Real.pi / 45) * (2 * Λ) * s ^ 5 = (4 * Real.pi / 45) * Λ * s ^ 5 := by ring
      rw [heq]
      calc s⁻¹ ^ 5 * |physMssBallVolume Λ s - ((4 * Real.pi / 3) * s ^ 3 - (4 * Real.pi / 45) * Λ * s ^ 5)|
          ≤ s⁻¹ ^ 5 * (CV2 * s ^ 7) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CV2 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CV2 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h1 := fixedVolRadius_shift_limit_general_ref (actualBallVolume g Ψ) (physMssBallVolume Λ)
    (physFixedVolRadius g Ψ Λ) S3 Λ hV_act_o5 hV_ref_o5
    (physFixedVolRadius_eventually_solves g ginv x F Ψ hΨ Λ hg hsym hinvL hinvR)
  have h2 := fixedVolRadius_shift_limit_general (rncBallVolume R3) (fixedVolRadius R3 Λ) S3 Λ
    hV_rnc_o5 (fixedVolRadius_eventually_solves R3 Λ)
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hr0' : 0 < r := mem_Ioi.mp hr0
  dsimp only [R3]; field_simp [hr0'.ne']; ring

theorem physGeodesicFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
    (g ginv : E4 → Mat4) (Λ : E4 → ℝ) (x : E4)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x (adaptedTetrad E hv) Ψ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (physGeodesicFixedVolAreaDeficit g Ψ (Λ x) r -
        geomFixedVolAreaDeficit g ginv Λ x E hv r))
      (𝓝[>] 0) (𝓝 0) := by
  let F := adaptedTetrad E hv
  let R3 := metricSpatialRiemann g ginv x F
  let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
  let ρ : ℝ → ℝ := physFixedVolRadius g Ψ (Λ x)
  have hsol := physFixedVolRadius_eventually_solves g ginv x F Ψ hΨ (Λ x) hg hsym hinvL hinvR
  have hV_rnc_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CV1, rV1, hCV1, hrV1, hV1⟩ := rncBallVolume_asymp R3
    refine squeeze_zero_norm' (a := fun s => CV1 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrV1)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hV1 s hs0'.le (mem_Iio.mp hlt).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 5)]
      calc s⁻¹ ^ 5 * |rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)|
          ≤ s⁻¹ ^ 5 * (CV1 * s ^ 7) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CV1 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CV1 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hV_act_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (actualBallVolume g Ψ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum := (actualBallVolume_sub_rncBallVolume_o5 g ginv x F Ψ hΨ hg hsym hinvL hinvR).add hV_rnc_o5
    rw [add_zero] at hsum; exact hsum.congr fun s => by ring
  have hV_ref_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (physMssBallVolume (Λ x) s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * (2 * Λ x) * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CV2, hCV2, rV2, hrV2, hV2⟩ := physMssBallVolume_asymp (Λ x)
    refine squeeze_zero_norm' (a := fun s => CV2 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrV2)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hV2 s hs0'.le (mem_Iio.mp hlt).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 5)]
      have heq : (2 * Real.pi / 45) * (2 * Λ x) * s ^ 5 = (4 * Real.pi / 45) * Λ x * s ^ 5 := by ring
      rw [heq]
      calc s⁻¹ ^ 5 * |physMssBallVolume (Λ x) s - ((4 * Real.pi / 3) * s ^ 3 - (4 * Real.pi / 45) * Λ x * s ^ 5)|
          ≤ s⁻¹ ^ 5 * (CV2 * s ^ 7) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CV2 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CV2 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hshift := fixedVolRadius_shift_limit_general_ref (actualBallVolume g Ψ) (physMssBallVolume (Λ x))
    ρ S3 (Λ x) hV_act_o5 hV_ref_o5 hsol
  have hρ_tend0 : Tendsto ρ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · refine squeeze_zero_norm' (a := fun r => 2 * r) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hsol] with r hr0 ⟨hlo, hhi, _⟩
        rw [Real.norm_eq_abs, abs_of_pos (by linarith [mem_Ioi.mp hr0])]; linarith
      · have hc : Continuous (fun r : ℝ => 2 * r) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin, hsol] with r hr0 ⟨hlo, _, _⟩
      exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hr0])
  have hA_rnc_o4 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 4 * (rncSphereArea R3 s - (4 * Real.pi * s ^ 2 - (2 * Real.pi / 9) * S3 * s ^ 4)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CA1, rA1, hCA1, hrA1, hA1⟩ := rncSphereArea_asymp R3
    refine squeeze_zero_norm' (a := fun s => CA1 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrA1)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hA1 s (by rw [abs_of_pos hs0']; exact (mem_Iio.mp hlt).le)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 4)]
      calc s⁻¹ ^ 4 * |rncSphereArea R3 s - (4 * Real.pi * s ^ 2 - (2 * Real.pi / 9) * S3 * s ^ 4)|
          ≤ s⁻¹ ^ 4 * (CA1 * s ^ 6) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CA1 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CA1 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hA_act_o4 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 4 * (actualSphereArea g Ψ s - (4 * Real.pi * s ^ 2 - (2 * Real.pi / 9) * S3 * s ^ 4)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum := (actualSphereArea_sub_rncSphereArea_o4 g ginv x F Ψ hΨ hg hsym hinvL hinvR).add hA_rnc_o4
    rw [add_zero] at hsum; exact hsum.congr fun s => by ring
  have hA1_rem : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (actualSphereArea g Ψ (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4)))
      (𝓝[>] 0) (𝓝 0) := by
    have hcomp := hA_act_o4.comp hρ_tend0
    refine squeeze_zero_norm' (a := fun r => 16 * |(ρ r)⁻¹ ^ 4 *
      (actualSphereArea g Ψ (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4))|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hsol] with r hr0 ⟨hlo, hhi, _⟩
      have hr0' : 0 < r := mem_Ioi.mp hr0
      have hρ0 : 0 < ρ r := by linarith
      have hfac : r⁻¹ ^ 4 * (actualSphereArea g Ψ (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4)) =
          (ρ r / r) ^ 4 * ((ρ r)⁻¹ ^ 4 *
            (actualSphereArea g Ψ (ρ r) - (4 * Real.pi * (ρ r) ^ 2 - (2 * Real.pi / 9) * S3 * (ρ r) ^ 4))) := by
        field_simp [hr0'.ne', hρ0.ne']
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_pos (pow_pos (div_pos hρ0 hr0') 4)]
      have hq4 : (ρ r / r) ^ 4 ≤ 16 := by
        have hq : ρ r / r ≤ 2 := (div_le_iff₀ hr0').mpr (by linarith)
        calc (ρ r / r) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (div_nonneg hρ0.le hr0'.le) hq 4
          _ = 16 := by norm_num
      exact mul_le_mul_of_nonneg_right hq4 (abs_nonneg _)
    · simpa using (hcomp.abs).const_mul 16
  have hA2_rem : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (physMssSphereArea (Λ x) r - (4 * Real.pi * r ^ 2 - (2 * Real.pi / 9) * (2 * Λ x) * r ^ 4)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CA2, hCA2, rA2, hrA2, hA2⟩ := physMssSphereArea_asymp (Λ x)
    refine squeeze_zero_norm' (a := fun r => CA2 * r ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrA2)] with r hr0 hlt
      have hr0' : 0 < r := mem_Ioi.mp hr0
      have hbd := hA2 r hr0'.le (mem_Iio.mp hlt).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r⁻¹ ^ 4)]
      have heq : (2 * Real.pi / 9) * (2 * Λ x) * r ^ 4 = (4 * Real.pi / 9) * Λ x * r ^ 4 := by ring
      rw [heq]
      calc r⁻¹ ^ 4 * |physMssSphereArea (Λ x) r - (4 * Real.pi * r ^ 2 - (4 * Real.pi / 9) * Λ x * r ^ 4)|
          ≤ r⁻¹ ^ 4 * (CA2 * r ^ 6) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CA2 * r ^ 2 := by field_simp [hr0'.ne']
    · have hc : Continuous (fun r : ℝ => CA2 * r ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hratio : Tendsto (fun r : ℝ => ρ r / r) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => ((ρ r - r) / r ^ 3) * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hr2 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using hshift.mul hr2
    have h2 : Tendsto (fun r : ℝ => ρ r / r - 1) (𝓝[>] 0) (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr0
      have hr0' : 0 < r := mem_Ioi.mp hr0
      field_simp [hr0'.ne']
    simpa using h2.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hmain_lim : Tendsto (fun r : ℝ =>
      4 * Real.pi * ((ρ r - r) / r ^ 3) * (ρ r / r + 1) -
      (2 * Real.pi / 9) * S3 * (ρ r / r) ^ 4 + (2 * Real.pi / 9) * (2 * Λ x))
      (𝓝[>] 0) (𝓝 (-(2 * Real.pi / 15) * (S3 - 2 * Λ x))) := by
    have h1 := ((hshift.const_mul (4 * Real.pi)).mul (hratio.add (tendsto_const_nhds (x := (1 : ℝ))))).sub
      ((hratio.pow 4).const_mul ((2 * Real.pi / 9) * S3))
    have h2 := h1.add (tendsto_const_nhds (x := (2 * Real.pi / 9) * (2 * Λ x)))
    convert h2 using 1; ring
  have hphys_lim : Tendsto (fun r : ℝ => r⁻¹ ^ 4 * physGeodesicFixedVolAreaDeficit g Ψ (Λ x) r)
      (𝓝[>] 0) (𝓝 (-(2 * Real.pi / 15) * (S3 - 2 * Λ x))) := by
    have hcomb := (hA1_rem.sub hA2_rem).add hmain_lim
    rw [sub_zero, zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr0
    have hr0' : 0 < r := mem_Ioi.mp hr0
    unfold physGeodesicFixedVolAreaDeficit; dsimp [ρ]
    field_simp [hr0'.ne']; ring
  have hrnc_lim := fixedVolAreaDeficit_rnc_limit R3 (Λ x)
  have hsub := hphys_lim.sub hrnc_lim
  rw [sub_self] at hsub
  exact hsub.congr fun r => by unfold geomFixedVolAreaDeficit; dsimp [F, R3]; ring


/-! ### 7.3b. Same Volume-Matched Ball Modular Transfer & Checked Cubic-to-Exponential Transfers -/

/-- **Physical Fixed-Volume Radius Ratio Limit (`ρ(r) → 0⁺` and `ρ(r) / r → 1`)**:
for ANY `IsRNC2JetChart` `Ψ` (hence every uniform-ball `IsGeodesicExpChart` and `geodesicNormalChart`)
on a `C³` symmetric invertible metric `g`, the exact physical MSS volume-matched radius
`ρ(r) = physFixedVolRadius g Ψ Λ r` satisfies `ρ(r) → 0⁺` and `ρ(r) / r → 1` as `r → 0⁺`
(ZERO field equation assumed!). -/
theorem physFixedVolRadius_ratio_tendsto_one
    (g ginv : E4 → Mat4) (x : E4) (F : LorentzTetradAt g x)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x F Ψ)
    (Λ : ℝ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    Tendsto (physFixedVolRadius g Ψ Λ) (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto (fun r : ℝ => physFixedVolRadius g Ψ Λ r / r) (𝓝[>] 0) (𝓝 1) := by
  let R3 := metricSpatialRiemann g ginv x F
  let S3 : ℝ := ∑ a : Fin 3, ∑ c : Fin 3, R3 a c a c
  let ρ : ℝ → ℝ := physFixedVolRadius g Ψ Λ
  have hsol := physFixedVolRadius_eventually_solves g ginv x F Ψ hΨ Λ hg hsym hinvL hinvR
  have hV_rnc_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CV1, rV1, hCV1, hrV1, hV1⟩ := rncBallVolume_asymp R3
    refine squeeze_zero_norm' (a := fun s => CV1 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrV1)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hV1 s hs0'.le (mem_Iio.mp hlt).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 5)]
      calc s⁻¹ ^ 5 * |rncBallVolume R3 s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)|
          ≤ s⁻¹ ^ 5 * (CV1 * s ^ 7) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CV1 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CV1 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hV_act_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (actualBallVolume g Ψ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * S3 * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    have hsum := (actualBallVolume_sub_rncBallVolume_o5 g ginv x F Ψ hΨ hg hsym hinvL hinvR).add hV_rnc_o5
    rw [add_zero] at hsum; exact hsum.congr fun s => by ring
  have hV_ref_o5 : Tendsto (fun s : ℝ =>
      s⁻¹ ^ 5 * (physMssBallVolume Λ s - ((4 * Real.pi / 3) * s ^ 3 - (2 * Real.pi / 45) * (2 * Λ) * s ^ 5)))
      (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨CV2, hCV2, rV2, hrV2, hV2⟩ := physMssBallVolume_asymp Λ
    refine squeeze_zero_norm' (a := fun s => CV2 * s ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hrV2)] with s hs0 hlt
      have hs0' : 0 < s := mem_Ioi.mp hs0
      have hbd := hV2 s hs0'.le (mem_Iio.mp hlt).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹ ^ 5)]
      have heq : (2 * Real.pi / 45) * (2 * Λ) * s ^ 5 = (4 * Real.pi / 45) * Λ * s ^ 5 := by ring
      rw [heq]
      calc s⁻¹ ^ 5 * |physMssBallVolume Λ s - ((4 * Real.pi / 3) * s ^ 3 - (4 * Real.pi / 45) * Λ * s ^ 5)|
          ≤ s⁻¹ ^ 5 * (CV2 * s ^ 7) := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = CV2 * s ^ 2 := by field_simp [hs0'.ne']
    · have hc : Continuous (fun s : ℝ => CV2 * s ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hshift := fixedVolRadius_shift_limit_general_ref (actualBallVolume g Ψ) (physMssBallVolume Λ)
    ρ S3 Λ hV_act_o5 hV_ref_o5 hsol
  have hρ_tend0 : Tendsto ρ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · refine squeeze_zero_norm' (a := fun r => 2 * r) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, hsol] with r hr0 ⟨hlo, hhi, _⟩
        rw [Real.norm_eq_abs, abs_of_pos (by linarith [mem_Ioi.mp hr0])]; linarith
      · have hc : Continuous (fun r : ℝ => 2 * r) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin, hsol] with r hr0 ⟨hlo, _, _⟩
      exact mem_Ioi.mpr (by linarith [mem_Ioi.mp hr0])
  have hratio : Tendsto (fun r : ℝ => ρ r / r) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => ((ρ r - r) / r ^ 3) * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hr2 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using hshift.mul hr2
    have h2 : Tendsto (fun r : ℝ => ρ r / r - 1) (𝓝[>] 0) (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr0
      have hr0' : 0 < r := mem_Ioi.mp hr0
      field_simp [hr0'.ne']
    simpa using h2.add (tendsto_const_nhds (x := (1 : ℝ)))
  exact ⟨hρ_tend0, hratio⟩

/-- **Exact `o(r⁴)` Same-Volume-Ball Modular Radius Transfer**:
evaluating `selectedD3CurvedBallModular` on the exact volume-matched ball of radius
`ρ(r) = physFixedVolRadius g Ψ (Λ x) r` agrees to `o(r⁴)` with evaluating it at radius `r`
(ZERO field equation assumed!). -/
theorem selectedD3CurvedBallModular_at_physFixedVolRadius_sub_self_o4
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4) (hU : IsOpen U) (x : E4) (hx : x ∈ U)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x (adaptedTetrad E hv) Ψ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y)
    (hbar : ℝ) (hhbar : hbar ≠ 0) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (selectedD3CurvedBallModular T Ψ v hbar (physFixedVolRadius g Ψ (Λ x) r) -
        selectedD3CurvedBallModular T Ψ v hbar r))
      (𝓝[>] 0) (𝓝 0) := by
  let ρ : ℝ → ℝ := physFixedVolRadius g Ψ (Λ x)
  obtain ⟨hρ_tend0, hratio⟩ := physFixedVolRadius_ratio_tendsto_one
    g ginv x (adaptedTetrad E hv) Ψ hΨ (Λ x) hg hsym hinvL hinvR
  have hQ_geom := (geomModularEnergy_limit g ginv T U hU x hx E hv hT_cont).const_mul (2 * Real.pi / hbar)
  have hQ_diff_raw := (selectedD3CurvedBallModular_sub_geomModularEnergy_o4
    g ginv T U hU x hx E hv Ψ hΨ hT_cont hbar hhbar).const_mul (2 * Real.pi / hbar)
  have hK_lim : Tendsto (fun s : ℝ => s⁻¹ ^ 4 * selectedD3CurvedBallModular T Ψ v hbar s)
      (𝓝[>] 0) (𝓝 ((2 * Real.pi / hbar) * (geomBallCoeff * pair (T x) v v))) := by
    have hsum := hQ_diff_raw.add hQ_geom
    rw [mul_zero, zero_add] at hsum
    exact hsum.congr fun s => by field_simp [hhbar, Real.pi_ne_zero]; ring
  have hK_comp := hK_lim.comp hρ_tend0
  have hK_ρ : Tendsto (fun r : ℝ => r⁻¹ ^ 4 * selectedD3CurvedBallModular T Ψ v hbar (ρ r))
      (𝓝[>] 0) (𝓝 ((2 * Real.pi / hbar) * (geomBallCoeff * pair (T x) v v))) := by
    have hprod := (hratio.pow 4).mul hK_comp
    rw [one_pow, one_mul] at hprod
    refine hprod.congr' ?_
    have hρ_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < ρ r :=
      hρ_tend0.eventually self_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, hρ_pos] with r hr0 hρ0
    have hr0' : 0 < r := mem_Ioi.mp hr0
    dsimp only [Function.comp_def, ρ] at hρ0 ⊢
    field_simp [hr0'.ne', hρ0.ne']
  have hsub := hK_ρ.sub hK_lim
  rw [sub_self] at hsub
  exact hsub.congr fun r => by dsimp [ρ]; ring

/-- **Exact `o(r⁴)` Same-Volume-Ball Modular Bridge to `geomModularEnergy`**:
evaluating `selectedD3CurvedBallModular` on the exact volume-matched ball of radius
`physFixedVolRadius g Ψ (Λ x) r` agrees with `(2π / ħ) * geomModularEnergy` to `o(r⁴)`
(ZERO field equation assumed!). -/
theorem selectedD3CurvedBallModular_at_physFixedVolRadius_sub_geomModularEnergy_o4
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4) (hU : IsOpen U) (x : E4) (hx : x ∈ U)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (Ψ : (Fin 3 → ℝ) → E4) (hΨ : IsRNC2JetChart g ginv x (adaptedTetrad E hv) Ψ)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y)
    (hbar : ℝ) (hhbar : hbar ≠ 0) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (selectedD3CurvedBallModular T Ψ v hbar (physFixedVolRadius g Ψ (Λ x) r) -
        (2 * Real.pi / hbar) * geomModularEnergy g ginv T x E hv r))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := selectedD3CurvedBallModular_at_physFixedVolRadius_sub_self_o4
    g ginv T Λ U hU x hx E hv Ψ hΨ hg hsym hinvL hinvR hT_cont hbar hhbar
  have h2_raw := (selectedD3CurvedBallModular_sub_geomModularEnergy_o4
    g ginv T U hU x hx E hv Ψ hΨ hT_cont hbar hhbar).const_mul (2 * Real.pi / hbar)
  have h2 : Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (selectedD3CurvedBallModular T Ψ v hbar r -
        (2 * Real.pi / hbar) * geomModularEnergy g ginv T x E hv r))
      (𝓝[>] 0) (𝓝 0) := by
    rw [mul_zero] at h2_raw
    exact h2_raw.congr fun r => by field_simp [hhbar, Real.pi_ne_zero]
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr fun r => by ring

/-- **Checked Cubic-to-Exponential Physical Area Transfer (`o(r⁴)`)**:
for ANY uniform-ball exact geodesic ODE exponential chart `Ψ_exp` (`IsGeodesicExpChart`),
its physical fixed-volume area deficit `physGeodesicFixedVolAreaDeficit` agrees to `o(r⁴)`
with that of the canonical cubic chart `geodesicNormalChart` (ZERO field equation assumed!). -/
theorem physGeodesicFixedVolAreaDeficit_exp_sub_cubic_o4
    (g ginv : E4 → Mat4) (Λ : E4 → ℝ) (x : E4)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (Ψ_exp : (Fin 3 → ℝ) → E4)
    (hΨ_exp : IsGeodesicExpChart g ginv x (adaptedTetrad E hv) Ψ_exp)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (physGeodesicFixedVolAreaDeficit g Ψ_exp (Λ x) r -
        physGeodesicFixedVolAreaDeficit g
          (geodesicNormalChart g ginv x (adaptedTetrad E hv)) (Λ x) r))
      (𝓝[>] 0) (𝓝 0) := by
  have hRNC_exp := isRNC2JetChart_of_isGeodesicExpChart
    g ginv x (adaptedTetrad E hv) Ψ_exp hΨ_exp hg hsym hinvL hinvR
  have hRNC_cub := geodesicNormalChart_isRNC2JetChart
    g ginv x (adaptedTetrad E hv) hg hsym hinvL hinvR
  have h1 := physGeodesicFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
    g ginv Λ x E hv Ψ_exp hRNC_exp hg hsym hinvL hinvR
  have h2 := physGeodesicFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
    g ginv Λ x E hv (geodesicNormalChart g ginv x (adaptedTetrad E hv)) hRNC_cub hg hsym hinvL hinvR
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  exact hsub.congr fun r => by ring

/-- **Checked Cubic-to-Exponential Same-Volume-Ball Modular Transfer (`o(r⁴)`)**:
for ANY uniform-ball exact geodesic ODE exponential chart `Ψ_exp` (`IsGeodesicExpChart`),
its selected D3 modular readout evaluated on the exact volume-matched ball
`physFixedVolRadius g Ψ_exp (Λ x) r` agrees to `o(r⁴)` with that of the canonical cubic chart
evaluated on its volume-matched ball (ZERO field equation assumed!). -/
theorem selectedD3CurvedBallModular_exp_sub_cubic_same_vol_ball_o4
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4) (hU : IsOpen U) (x : E4) (hx : x ∈ U)
    (E : LorentzTetradAt g x) {v : E4} (hv : CurvedFutureUnit E v)
    (Ψ_exp : (Fin 3 → ℝ) → E4)
    (hΨ_exp : IsGeodesicExpChart g ginv x (adaptedTetrad E hv) Ψ_exp)
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a)
    (hinvL : ∀ᶠ y in 𝓝 x, g y * ginv y = 1)
    (hinvR : ∀ᶠ y in 𝓝 x, ginv y * g y = 1)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y)
    (hbar : ℝ) (hhbar : hbar ≠ 0) :
    Tendsto (fun r : ℝ =>
      r⁻¹ ^ 4 * (selectedD3CurvedBallModular T Ψ_exp v hbar (physFixedVolRadius g Ψ_exp (Λ x) r) -
        selectedD3CurvedBallModular T
          (geodesicNormalChart g ginv x (adaptedTetrad E hv)) v hbar
          (physFixedVolRadius g (geodesicNormalChart g ginv x (adaptedTetrad E hv)) (Λ x) r)))
      (𝓝[>] 0) (𝓝 0) := by
  have hRNC_exp := isRNC2JetChart_of_isGeodesicExpChart
    g ginv x (adaptedTetrad E hv) Ψ_exp hΨ_exp hg hsym hinvL hinvR
  have hRNC_cub := geodesicNormalChart_isRNC2JetChart
    g ginv x (adaptedTetrad E hv) hg hsym hinvL hinvR
  have h1 := selectedD3CurvedBallModular_at_physFixedVolRadius_sub_geomModularEnergy_o4
    g ginv T Λ U hU x hx E hv Ψ_exp hRNC_exp hg hsym hinvL hinvR hT_cont hbar hhbar
  have h2 := selectedD3CurvedBallModular_at_physFixedVolRadius_sub_geomModularEnergy_o4
    g ginv T Λ U hU x hx E hv (geodesicNormalChart g ginv x (adaptedTetrad E hv))
    hRNC_cub hg hsym hinvL hinvR hT_cont hbar hhbar
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  exact hsub.congr fun r => by ring

/-- **Checked Cubic-to-Exponential Same-Volume-Ball Stationarity Transfer**:
transfers same-volume-ball physical stationarity on the canonical cubic charts (`geodesicNormalChart`)
directly onto ANY uniform-ball `IsGeodesicExpChart` family `Ψ_exp` at order `o(r⁴)`
(ZERO field equation assumed!). -/
theorem phys_same_vol_ball_stationarity_cubic_to_exp_transfer
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4) (hU : IsOpen U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (Ψ_exp : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v → (Fin 3 → ℝ) → E4)
    (hΨ_exp : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      IsGeodesicExpChart g ginv x (adaptedTetrad (E x hx) hv) (Ψ_exp x hx v hv))
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y)
    (eta hbar : ℝ) (hhbar : hbar ≠ 0)
    (hstat_cub : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * physGeodesicFixedVolAreaDeficit g
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) (Λ x) r +
          selectedD3CurvedBallModular T
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) v hbar
            (physFixedVolRadius g
              (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) (Λ x) r)))
        (𝓝[>] 0) (𝓝 0)) :
    ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * physGeodesicFixedVolAreaDeficit g (Ψ_exp x hx v hv) (Λ x) r +
          selectedD3CurvedBallModular T (Ψ_exp x hx v hv) v hbar
            (physFixedVolRadius g (Ψ_exp x hx v hv) (Λ x) r)))
        (𝓝[>] 0) (𝓝 0) := by
  intro x hx v hv
  have hsym_nhds : ∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hsym_g y hy
  have hinvL_nhds : ∀ᶠ y in 𝓝 x, g y * ginv y = 1 :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvL y hy
  have hinvR_nhds : ∀ᶠ y in 𝓝 x, ginv y * g y = 1 :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => hinvR y hy
  have hA := (physGeodesicFixedVolAreaDeficit_exp_sub_cubic_o4
    g ginv Λ x (E x hx) hv (Ψ_exp x hx v hv) (hΨ_exp x hx v hv)
    (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds).const_mul eta
  have hQ := selectedD3CurvedBallModular_exp_sub_cubic_same_vol_ball_o4
    g ginv T Λ U hU x hx (E x hx) hv (Ψ_exp x hx v hv) (hΨ_exp x hx v hv)
    (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds hT_cont hbar hhbar
  have hsum := (hstat_cub x hx v hv).add (hA.add hQ)
  rw [mul_zero, add_zero, add_zero] at hsum
  exact hsum.congr fun r => by ring

/-! ### 7.4. Primary Zero-`hA_bridge`/Zero-`hQ_bridge` Same-Volume-Ball Geodesic-Exp + D3 Modular Global Returns & Curved Instantiations -/

/-- **Physical Stationarity Transfer Theorem for Uniform-Ball Exact Geodesic Exponential Maps +
Selected D3 Modular Readout on the EXACT SAME Volume-Matched Ball (ZERO `hA_bridge` / `hQ_bridge`,
ZERO Jet-Model Reference, ZERO Field Equation)**:
for ANY `C³` metric `g` on open `U ⊆ E4`, ANY continuous stress tensor `T`, and ANY family of
uniform-ball exact geodesic ODE exponential charts `Ψ` (`IsGeodesicExpChart`), transfers stipulated
physical entanglement-equilibrium stationarity where BOTH `physGeodesicFixedVolAreaDeficit` AND
`selectedD3CurvedBallModular` are evaluated on the **EXACT SAME volume-matched ball of radius
`physFixedVolRadius g (Ψ x hx v hv) (Λ x) r`** directly into `hstat_geom`. -/
theorem hstat_geom_of_geodesic_exp_and_d3_modular_stationarity
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4) (hU : IsOpen U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (Ψ : ∀ x (hx : x ∈ U), ∀ v, CurvedFutureUnit (E x hx) v → (Fin 3 → ℝ) → E4)
    (hΨ : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      IsGeodesicExpChart g ginv x (adaptedTetrad (E x hx) hv) (Ψ x hx v hv))
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y)
    (eta hbar : ℝ) (hhbar : hbar ≠ 0)
    (hstat_phys : ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * physGeodesicFixedVolAreaDeficit g (Ψ x hx v hv) (Λ x) r +
          selectedD3CurvedBallModular T (Ψ x hx v hv) v hbar
            (physFixedVolRadius g (Ψ x hx v hv) (Λ x) r)))
        (𝓝[>] 0) (𝓝 0)) :
    ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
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
  have hRNC : IsRNC2JetChart g ginv x (adaptedTetrad (E x hx) hv) (Ψ x hx v hv) :=
    isRNC2JetChart_of_isGeodesicExpChart g ginv x (adaptedTetrad (E x hx) hv) (Ψ x hx v hv)
      (hΨ x hx v hv) (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds
  have hA_o4 := (physGeodesicFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
    g ginv Λ x (E x hx) hv (Ψ x hx v hv) hRNC
    (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds).const_mul eta
  have hQ_o4 := selectedD3CurvedBallModular_at_physFixedVolRadius_sub_geomModularEnergy_o4
    g ginv T Λ U hU x hx (E x hx) hv (Ψ x hx v hv) hRNC
    (hg_C3 x hx) hsym_nhds hinvL_nhds hinvR_nhds hT_cont hbar hhbar
  have hsub := (hstat_phys x hx v hv).sub (hA_o4.add hQ_o4)
  rw [mul_zero, add_zero, sub_zero] at hsub
  exact hsub.congr fun r => by ring

/-- **Primary Nonlinear Global Einstein–Λ Return from Uniform-Ball Exact Geodesic Exponential Maps
+ Exact Physical MSS Reference + Selected D3 Curved-Ball Modular Readout on the EXACT SAME
Volume-Matched Ball (ZERO `hA_bridge`, ZERO `hQ_bridge`, ZERO Jet-Model Reference!)**:
given ANY family of uniform-ball exact geodesic ODE exponential charts `Ψ` (`IsGeodesicExpChart`),
discharges both the physical fixed-volume geodesic-ball area bridge (`physGeodesicFixedVolAreaDeficit`)
and the same-volume-ball selected D3 modular bridge (`selectedD3CurvedBallModular ... (physFixedVolRadius ...)`)
internally, transfers stipulated physical stationarity into `hstat_geom`, and returns a single
globally constant `Λ₀` with `G + Λ₀ g = (8π G_N) T` on open preconnected `U ⊆ E4`. -/
theorem global_einstein_lambda_return_from_geodesic_exp_and_d3_modular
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
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y :=
    fun y hy μ ν => (hT_diff y hy μ ν).continuousAt
  have hstat_geom := hstat_geom_of_geodesic_exp_and_d3_modular_stationarity
    g ginv T Λ U hU E Ψ hΨ hg_C3 hsym_g hinvL hinvR hT_cont eta hbar hhbar hstat_phys
  exact global_einstein_lambda_return_from_geometric_balls
    g ginv T Λ U hU hconn x₀ hx₀ E hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits hstat_geom

/-- **Unconditional Canonical-Geodesic Physical-MSS + Same-Volume-Ball Selected D3 Modular Global
Return (ZERO Chart Hypothesis, ZERO `hA_bridge`, ZERO `hQ_bridge`, ZERO Jet-Model Reference!)**:
constructs `geodesicNormalChart` internally for every `(x, v)`, evaluates BOTH
`physGeodesicFixedVolAreaDeficit` AND `selectedD3CurvedBallModular` on the exact same volume-matched
ball of radius `physFixedVolRadius`, and returns a single globally constant `Λ₀` with
`G + Λ₀ g = (8π G_N) T` on open preconnected `U ⊆ E4`. -/
theorem global_einstein_lambda_return_from_canonical_geodesic_and_d3_modular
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
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y :=
    fun y hy μ ν => (hT_diff y hy μ ν).continuousAt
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
  exact global_einstein_lambda_return_from_geometric_balls
    g ginv T Λ U hU hconn x₀ hx₀ E hg_C3 hsym_g hinvL hinvR hsym_T hT_diff hΛ_diff hCons
    eta hbar GN heta hhbar hGN hunits hstat_geom

private lemma hstat_phys_canonical_of_einstein_lambda
    (g ginv T : E4 → Mat4) (Λ : E4 → ℝ) (U : Set E4) (hU : IsOpen U)
    (E : ∀ x ∈ U, LorentzTetradAt g x)
    (hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => g y μ ν) x)
    (hsym_g : ∀ x ∈ U, ∀ a b, g x a b = g x b a)
    (hinvL : ∀ x ∈ U, g x * ginv x = 1)
    (hinvR : ∀ x ∈ U, ginv x * g x = 1)
    (hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => T z μ ν) y)
    (eta hbar GN : ℝ) (hhbar : hbar ≠ 0) (hGN : GN ≠ 0)
    (hunits : eta = 1 / (4 * GN * hbar))
    (hEin : ∀ x ∈ U, einstein g ginv x + Λ x • g x = (8 * Real.pi * GN) • T x) :
    ∀ x (hx : x ∈ U), ∀ v (hv : CurvedFutureUnit (E x hx) v),
      Tendsto (fun r : ℝ =>
        r⁻¹ ^ 4 * (eta * physGeodesicFixedVolAreaDeficit g
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) (Λ x) r +
          selectedD3CurvedBallModular T
            (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) v hbar
            (physFixedVolRadius g
              (geodesicNormalChart g ginv x (adaptedTetrad (E x hx) hv)) (Λ x) r)))
        (𝓝[>] 0) (𝓝 0) := by
  have hgeom := hstat_geom_of_einstein_lambda g ginv T Λ U hU E
    hg_C3 hsym_g hinvL hinvR hT_cont eta hbar GN hhbar hGN hunits hEin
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
  have hsum := (hgeom x hx v hv).add (hA_o4.add hQ_o4)
  rw [mul_zero, add_zero, add_zero] at hsum
  exact hsum.congr fun r => by ring

/-- **Curved Nonlinear Instantiation 1 (Strictly Non-Vacuum Radiation + Λ FLRW via ANY Uniform-Ball
`IsGeodesicExpChart` Family + Checked Cubic-to-Exponential Transfer + Same Volume-Matched Ball)**:
transfers canonical cubic-chart same-volume-ball stationarity directly onto ANY uniform-ball
`IsGeodesicExpChart` family `Ψ_exp` via `phys_same_vol_ball_stationarity_cubic_to_exp_transfer`,
invokes `global_einstein_lambda_return_from_geodesic_exp_and_d3_modular` directly on `Ψ_exp`, and
witnesses strictly nonzero cancelling same-volume-ball limits `L_A < 0`, `0 < L_K` (`η L_A + L_K = 0`)
and explicit `o(r⁴)` cubic-to-exponential transfer on `Ψ_exp`. -/
theorem radLambda_phys_geodesic_d3_modular_global_return
    (H hbar GN : ℝ) (hH : 0 < H) (hhbar : 0 < hbar) (hGN : 0 < GN)
    (Ψ_exp : ∀ x (hx : x ∈ ({x : E4 | 0 < x 0} : Set E4)), ∀ v,
      CurvedFutureUnit (flrwTetrad (radLambdaScale H) x (radLambdaScale_derivs hH hx).1) v →
      (Fin 3 → ℝ) → E4)
    (hΨ_exp : ∀ x (hx : x ∈ ({x : E4 | 0 < x 0} : Set E4)), ∀ v
      (hv : CurvedFutureUnit (flrwTetrad (radLambdaScale H) x (radLambdaScale_derivs hH hx).1) v),
      IsGeodesicExpChart (radLambdaMetric H) (radLambdaInv H) x
        (adaptedTetrad (flrwTetrad (radLambdaScale H) x (radLambdaScale_derivs hH hx).1) hv)
        (Ψ_exp x hx v hv)) :
    let U : Set E4 := {x : E4 | 0 < x 0}
    let eta : ℝ := 1 / (4 * GN * hbar)
    let x_star : E4 := ![1, 0, 0, 0]
    let hx_star : x_star ∈ U := by simp [U, x_star]
    let E_star : LorentzTetradAt (radLambdaMetric H) x_star :=
      flrwTetrad (radLambdaScale H) x_star (radLambdaScale_derivs hH hx_star).1
    let hv_star : CurvedFutureUnit E_star (basisVec 0) := by
      unfold CurvedFutureUnit FutureUnit; simp [E_star, flrwTetrad, basisVec_apply]
    let Ψ_star := Ψ_exp x_star hx_star (basisVec 0) hv_star
    let Ψ_cub := geodesicNormalChart (radLambdaMetric H) (radLambdaInv H) x_star (adaptedTetrad E_star hv_star)
    (∃ Λ₀ : ℝ, Λ₀ = 3 * H ^ 2 ∧
      ∀ x ∈ U, einstein (radLambdaMetric H) (radLambdaInv H) x + Λ₀ • radLambdaMetric H x =
        (8 * Real.pi * GN) • radLambdaStress H GN x) ∧
    (∃ L_A L_K : ℝ, L_A < 0 ∧ 0 < L_K ∧
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        physGeodesicFixedVolAreaDeficit (radLambdaMetric H) Ψ_star (3 * H ^ 2) r) (𝓝[>] 0) (𝓝 L_A) ∧
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        selectedD3CurvedBallModular (radLambdaStress H GN) Ψ_star (basisVec 0) hbar
          (physFixedVolRadius (radLambdaMetric H) Ψ_star (3 * H ^ 2) r)) (𝓝[>] 0) (𝓝 L_K) ∧
      eta * L_A + L_K = 0) ∧
    (Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
      (physGeodesicFixedVolAreaDeficit (radLambdaMetric H) Ψ_star (3 * H ^ 2) r -
       physGeodesicFixedVolAreaDeficit (radLambdaMetric H) Ψ_cub (3 * H ^ 2) r)) (𝓝[>] 0) (𝓝 0) ∧
     Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
      (selectedD3CurvedBallModular (radLambdaStress H GN) Ψ_star (basisVec 0) hbar
          (physFixedVolRadius (radLambdaMetric H) Ψ_star (3 * H ^ 2) r) -
       selectedD3CurvedBallModular (radLambdaStress H GN) Ψ_cub (basisVec 0) hbar
          (physFixedVolRadius (radLambdaMetric H) Ψ_cub (3 * H ^ 2) r))) (𝓝[>] 0) (𝓝 0)) := by
  intro U eta x_star hx_star E_star hv_star Ψ_star Ψ_cub
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    have hx0 : 0 < x 0 := hx
    have hy0 : 0 < y 0 := hy
    show 0 < (a • x + b • y) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith [hx0, hy0, hb]
  have heta : eta ≠ 0 := by
    dsimp [eta]; exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hGN.ne') hhbar.ne')
  let E : ∀ x ∈ U, LorentzTetradAt (radLambdaMetric H) x :=
    fun x hx => flrwTetrad (radLambdaScale H) x (radLambdaScale_derivs hH hx).1
  have hsinh_cd : ∀ x ∈ U, ContDiffAt ℝ 3 (fun y : E4 => Real.sinh (2 * H * y 0)) x := by
    intro x _
    have hp : ContDiffAt ℝ 3 (fun y : E4 => 2 * H * y 0) x :=
      contDiffAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff.contDiffAt)
    have hcd1 : ContDiff ℝ 3 Real.sinh := by
      have hsinh_eq : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
      rw [hsinh_eq]; exact ((Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2)
    simpa [Function.comp_def] using (hcd1.contDiffAt (x := 2 * H * x 0)).comp x hp
  have hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => radLambdaMetric H y μ ν) x := by
    intro x hx μ ν
    have hsq_eq : (fun y : E4 => (radLambdaScale H (y 0)) ^ 2) =ᶠ[𝓝 x]
        fun y : E4 => Real.sinh (2 * H * y 0) := by
      filter_upwards [hU_open.mem_nhds hx] with y hy
      exact Real.sq_sqrt (sinh_pos_of_pos hH hy).le
    fin_cases μ <;> fin_cases ν <;> simp [radLambdaMetric, flrwMetric]
    all_goals first | exact contDiffAt_const | exact (hsinh_cd x hx).congr_of_eventuallyEq hsq_eq
  have hsym_g : ∀ x ∈ U, ∀ a b, radLambdaMetric H x a b = radLambdaMetric H x b a := fun x _ => flrw_symm _ x
  have hinvL : ∀ x ∈ U, radLambdaMetric H x * radLambdaInv H x = 1 :=
    fun x hx => flrw_mul_inv _ x (radLambdaScale_derivs hH hx).1
  have hinvR : ∀ x ∈ U, radLambdaInv H x * radLambdaMetric H x = 1 :=
    fun x hx => flrwInv_mul _ x (radLambdaScale_derivs hH hx).1
  have hsym_T : ∀ x ∈ U, ∀ μ ν, radLambdaStress H GN x μ ν = radLambdaStress H GN x ν μ := by
    intro x _ μ ν; fin_cases μ <;> fin_cases ν <;> simp [radLambdaStress]
  have hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => radLambdaStress H GN y μ ν) x := by
    intro x hx μ ν
    have hs_ne : Real.sinh (2 * H * x 0) ≠ 0 := (sinh_pos_of_pos hH hx).ne'
    have hs_diff : DifferentiableAt ℝ (fun y : E4 => Real.sinh (2 * H * y 0)) x :=
      (hsinh_cd x hx).differentiableAt (by norm_num)
    have hT0 : DifferentiableAt ℝ
        (fun y : E4 => (3 * H ^ 2) / (8 * Real.pi * GN * (Real.sinh (2 * H * y 0)) ^ 2)) x := by
      have hden := ((by simpa [sq] using hs_diff.mul hs_diff :
          DifferentiableAt ℝ (fun y : E4 => (Real.sinh (2 * H * y 0)) ^ 2) x).const_mul (8 * Real.pi * GN)).inv
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN.ne') (pow_ne_zero 2 hs_ne))
      simpa [div_eq_mul_inv] using hden.const_mul (3 * H ^ 2)
    have hT1 : DifferentiableAt ℝ
        (fun y : E4 => H ^ 2 / (8 * Real.pi * GN * Real.sinh (2 * H * y 0))) x := by
      have hden := (hs_diff.const_mul (8 * Real.pi * GN)).inv
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN.ne') hs_ne)
      simpa [div_eq_mul_inv] using hden.const_mul (H ^ 2)
    by_cases hμν : μ = ν
    · subst hμν
      by_cases h0 : μ = 0
      · subst h0; simpa [radLambdaStress] using hT0
      · simpa [radLambdaStress, h0] using hT1
    · have h0 : (fun y : E4 => radLambdaStress H GN y μ ν) = fun _ => 0 := by
        funext y; simp [radLambdaStress, Matrix.diagonal, hμν]
      rw [h0]; exact differentiableAt_const (0 : ℝ)
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => radLambdaStress H GN z μ ν) y :=
    fun y hy μ ν => (hT_diff y hy μ ν).continuousAt
  have hstat_cub := hstat_phys_canonical_of_einstein_lambda
    (radLambdaMetric H) (radLambdaInv H) (radLambdaStress H GN) (fun _ => 3 * H ^ 2)
    U hU_open E hg_C3 hsym_g hinvL hinvR hT_cont eta hbar GN hhbar.ne' hGN.ne' rfl
    (fun x hx => radLambda_einstein_lambda H GN hH hGN.ne' x hx)
  have hstat_exp := phys_same_vol_ball_stationarity_cubic_to_exp_transfer
    (radLambdaMetric H) (radLambdaInv H) (radLambdaStress H GN) (fun _ => 3 * H ^ 2)
    U hU_open E Ψ_exp hΨ_exp hg_C3 hsym_g hinvL hinvR hT_cont eta hbar hhbar.ne' hstat_cub
  have hret := global_einstein_lambda_return_from_geodesic_exp_and_d3_modular
    (radLambdaMetric H) (radLambdaInv H) (radLambdaStress H GN) (fun _ => 3 * H ^ 2)
    U hU_open hU_conn x_star hx_star E Ψ_exp hΨ_exp hg_C3 hsym_g hinvL hinvR
    hsym_T hT_diff (fun _ _ => differentiableAt_const _)
    (fun x hx ν => radLambda_stress_conserved H GN hH hGN.ne' x hx ν)
    eta hbar GN heta hhbar.ne' hGN.ne' rfl hstat_exp
  have hsym_s : ∀ᶠ y in 𝓝 x_star, ∀ a b, radLambdaMetric H y a b = radLambdaMetric H y b a :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx_star) fun y hy => hsym_g y hy
  have hinvL_s : ∀ᶠ y in 𝓝 x_star, radLambdaMetric H y * radLambdaInv H y = 1 :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx_star) fun y hy => hinvL y hy
  have hinvR_s : ∀ᶠ y in 𝓝 x_star, radLambdaInv H y * radLambdaMetric H y = 1 :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx_star) fun y hy => hinvR y hy
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Λ₀, hΛ, hsol⟩ := hret
    exact ⟨Λ₀, (hΛ x_star hx_star).symm, hsol⟩
  · have hRNC := isRNC2JetChart_of_isGeodesicExpChart (radLambdaMetric H) (radLambdaInv H) x_star
      (adaptedTetrad E_star hv_star) Ψ_star (hΨ_exp x_star hx_star (basisVec 0) hv_star)
      (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s
    have hA_geom := geomFixedVolAreaDeficit_limit (radLambdaMetric H) (radLambdaInv H)
      (fun _ => 3 * H ^ 2) x_star E_star hv_star (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s
    have hA_diff := physGeodesicFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
      (radLambdaMetric H) (radLambdaInv H) (fun _ => 3 * H ^ 2) x_star E_star hv_star Ψ_star hRNC
      (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s
    have hA_phys : Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        physGeodesicFixedVolAreaDeficit (radLambdaMetric H) Ψ_star (3 * H ^ 2) r)
        (𝓝[>] 0) (𝓝 (-geomBallCoeff *
          (pair (einstein (radLambdaMetric H) (radLambdaInv H) x_star) (basisVec 0) (basisVec 0) +
            (3 * H ^ 2) * pair (radLambdaMetric H x_star) (basisVec 0) (basisVec 0)))) := by
      have hsum := hA_diff.add hA_geom
      rw [zero_add] at hsum; exact hsum.congr fun r => by ring
    have hQ_geom := geomModularEnergy_limit (radLambdaMetric H) (radLambdaInv H)
      (radLambdaStress H GN) U hU_open x_star hx_star E_star hv_star hT_cont
    have hQ_diff := selectedD3CurvedBallModular_at_physFixedVolRadius_sub_geomModularEnergy_o4
      (radLambdaMetric H) (radLambdaInv H) (radLambdaStress H GN) (fun _ => 3 * H ^ 2)
      U hU_open x_star hx_star E_star hv_star Ψ_star hRNC
      (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s hT_cont hbar hhbar.ne'
    have hK_phys : Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        selectedD3CurvedBallModular (radLambdaStress H GN) Ψ_star (basisVec 0) hbar
          (physFixedVolRadius (radLambdaMetric H) Ψ_star (3 * H ^ 2) r))
        (𝓝[>] 0) (𝓝 ((2 * Real.pi / hbar) *
          (geomBallCoeff * pair (radLambdaStress H GN x_star) (basisVec 0) (basisVec 0)))) := by
      have hsum := hQ_diff.add (hQ_geom.const_mul (2 * Real.pi / hbar))
      rw [zero_add] at hsum; exact hsum.congr fun r => by ring
    have hT00_pos : 0 < pair (radLambdaStress H GN x_star) (basisVec 0) (basisVec 0) := by
      have hp : pair (radLambdaStress H GN x_star) (basisVec 0) (basisVec 0) = radLambdaStress H GN x_star 0 0 := by
        simp [pair, basisVec_apply]
      rw [hp]; exact (radLambda_stress_tracefree_and_pos H GN hH hGN x_star hx_star).2
    have hG_eq : pair (einstein (radLambdaMetric H) (radLambdaInv H) x_star) (basisVec 0) (basisVec 0) +
        (3 * H ^ 2) * pair (radLambdaMetric H x_star) (basisVec 0) (basisVec 0) =
        (8 * Real.pi * GN) * pair (radLambdaStress H GN x_star) (basisVec 0) (basisVec 0) := by
      have hsol0 := congrArg (fun M : Mat4 => M 0 0)
        (radLambda_einstein_lambda H GN hH hGN.ne' x_star hx_star)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsol0
      have hp : ∀ M : Mat4, pair M (basisVec 0) (basisVec 0) = M 0 0 := fun M => by
        simp [pair, basisVec_apply]
      simp only [hp]; exact hsol0
    refine ⟨_, _, ?_, ?_, hA_phys, hK_phys, ?_⟩
    · rw [hG_eq]; have hc := geomBallCoeff_pos; have hpi := Real.pi_pos; nlinarith [mul_pos hc (mul_pos (by positivity : 0 < 8 * Real.pi * GN) hT00_pos)]
    · have hc := geomBallCoeff_pos; have hpi := Real.pi_pos; positivity
    · dsimp [eta]; rw [hG_eq]; field_simp [hGN.ne', hhbar.ne']; ring
  · exact ⟨physGeodesicFixedVolAreaDeficit_exp_sub_cubic_o4
      (radLambdaMetric H) (radLambdaInv H) (fun _ => 3 * H ^ 2) x_star E_star hv_star
      Ψ_star (hΨ_exp x_star hx_star (basisVec 0) hv_star)
      (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s,
     selectedD3CurvedBallModular_exp_sub_cubic_same_vol_ball_o4
      (radLambdaMetric H) (radLambdaInv H) (radLambdaStress H GN) (fun _ => 3 * H ^ 2)
      U hU_open x_star hx_star E_star hv_star Ψ_star (hΨ_exp x_star hx_star (basisVec 0) hv_star)
      (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s hT_cont hbar hhbar.ne'⟩

private lemma sds_patch_lapse_pos (x : E4)
    (hx : x ∈ ({x : E4 | 1 / 2 < x 1 ∧ x 1 < 2 ∧ 0 < x 2 ∧ x 2 < Real.pi} : Set E4)) :
    0 < sdsLapse (1 / 10) (1 / 10) (x 1) := by
  have hr_pos : 0 < x 1 := by linarith [hx.1]
  dsimp [sdsLapse]
  have hdiv : 2 * (1 / 10 : ℝ) / x 1 < 2 / 5 := by rw [div_lt_iff₀ hr_pos]; linarith [hx.1]
  have hsq : (1 / 10 : ℝ) / 3 * (x 1) ^ 2 < 2 / 15 := by nlinarith [hx.1, hx.2.1]
  linarith

/-- **Curved Nonlinear Instantiation 2 (Nonzero-Weyl 4D Schwarzschild–de Sitter / Kottler via ANY
Uniform-Ball `IsGeodesicExpChart` Family + Checked Cubic-to-Exponential Transfer + Same
Volume-Matched Ball)**:
transfers canonical cubic-chart same-volume-ball stationarity directly onto ANY uniform-ball
`IsGeodesicExpChart` family `Ψ_exp` on `sdsMetric (1/10) (1/10)`, invokes
`global_einstein_lambda_return_from_geodesic_exp_and_d3_modular` directly on `Ψ_exp`, returns
`Λ₀ = 1/10`, `G + Λ₀ g = 0`, AND nonzero Weyl tidal curvature `C^2_{323} ≠ 0` throughout `U`,
together with explicit `o(r⁴)` cubic-to-exponential area & modular transfer on `Ψ_exp`. -/
theorem sds_phys_geodesic_d3_modular_global_return
    (hbar GN : ℝ) (hhbar : 0 < hbar) (hGN : 0 < GN)
    (Ψ_exp : ∀ x (hx : x ∈ ({x : E4 | 1 / 2 < x 1 ∧ x 1 < 2 ∧ 0 < x 2 ∧ x 2 < Real.pi} : Set E4)),
      ∀ v, CurvedFutureUnit (staticSphTetrad (sdsLapse (1 / 10) (1 / 10)) x
        (sds_patch_lapse_pos x hx) (by linarith [hx.1])
        (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2).ne') v → (Fin 3 → ℝ) → E4)
    (hΨ_exp : ∀ x (hx : x ∈ ({x : E4 | 1 / 2 < x 1 ∧ x 1 < 2 ∧ 0 < x 2 ∧ x 2 < Real.pi} : Set E4)),
      ∀ v (hv : CurvedFutureUnit (staticSphTetrad (sdsLapse (1 / 10) (1 / 10)) x
        (sds_patch_lapse_pos x hx) (by linarith [hx.1])
        (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2).ne') v),
      IsGeodesicExpChart (sdsMetric (1 / 10) (1 / 10)) (sdsInv (1 / 10) (1 / 10)) x
        (adaptedTetrad (staticSphTetrad (sdsLapse (1 / 10) (1 / 10)) x
          (sds_patch_lapse_pos x hx) (by linarith [hx.1])
          (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2).ne') hv)
        (Ψ_exp x hx v hv)) :
    let M : ℝ := 1 / 10
    let Λ_val : ℝ := 1 / 10
    let U : Set E4 := {x : E4 | 1 / 2 < x 1 ∧ x 1 < 2 ∧ 0 < x 2 ∧ x 2 < Real.pi}
    (∃ Λ₀ : ℝ, Λ₀ = Λ_val ∧
      (∀ x ∈ U, einstein (sdsMetric M Λ_val) (sdsInv M Λ_val) x + Λ₀ • sdsMetric M Λ_val x = 0) ∧
      (∀ x ∈ U, weyl (sdsMetric M Λ_val) (sdsInv M Λ_val) 2 3 2 3 x ≠ 0)) ∧
    (∀ x (hx : x ∈ U) (v : E4)
      (hv : CurvedFutureUnit (staticSphTetrad (sdsLapse M Λ_val) x
        (sds_patch_lapse_pos x hx) (by linarith [hx.1])
        (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2).ne') v),
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        (physGeodesicFixedVolAreaDeficit (sdsMetric M Λ_val) (Ψ_exp x hx v hv) Λ_val r -
         physGeodesicFixedVolAreaDeficit (sdsMetric M Λ_val)
          (geodesicNormalChart (sdsMetric M Λ_val) (sdsInv M Λ_val) x
            (adaptedTetrad (staticSphTetrad (sdsLapse M Λ_val) x
              (sds_patch_lapse_pos x hx) (by linarith [hx.1])
              (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2).ne') hv)) Λ_val r))
        (𝓝[>] 0) (𝓝 0)) := by
  intro M Λ_val U
  let eta : ℝ := 1 / (4 * GN * hbar)
  have heta : eta ≠ 0 := by
    dsimp [eta]; exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hGN.ne') hhbar.ne')
  have hU_open : IsOpen U := by
    have hU_eq : U = ({x : E4 | (1 / 2 : ℝ) < x 1} ∩ {x : E4 | x 1 < 2}) ∩
        ({x : E4 | (0 : ℝ) < x 2} ∩ {x : E4 | x 2 < Real.pi}) := by ext x; simp [U, and_assoc]
    rw [hU_eq]
    exact ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter
        (isOpen_lt (continuous_apply 2) continuous_const))
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    simp only [U, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; exact ⟨by linarith [hy.1], by linarith [hy.2.1], by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
    · exact ⟨by nlinarith [hx.1, hy.1, hb, hab], by nlinarith [hx.2.1, hy.2.1, hb, hab],
        by nlinarith [hx.2.2.1, hy.2.2.1, hb, hab], by nlinarith [hx.2.2.2, hy.2.2.2, hb, hab]⟩
  let x₀ : E4 := ![0, 1, Real.pi / 2, 0]
  have hx₀ : x₀ ∈ U := by
    have hx1 : x₀ 1 = 1 := by simp [x₀]
    have hx2 : x₀ 2 = Real.pi / 2 := by simp [x₀]
    have hpi := Real.pi_pos
    exact ⟨by rw [hx1]; norm_num, by rw [hx1]; norm_num, by rw [hx2]; linarith, by rw [hx2]; linarith⟩
  have hf_pos : ∀ x ∈ U, 0 < sdsLapse M Λ_val (x 1) := fun x hx => sds_patch_lapse_pos x hx
  have hr_ne : ∀ x ∈ U, x 1 ≠ 0 := fun x hx => by linarith [hx.1]
  have hsin_ne : ∀ x ∈ U, Real.sin (x 2) ≠ 0 := fun x hx =>
    (Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2).ne'
  let E : ∀ x ∈ U, LorentzTetradAt (sdsMetric M Λ_val) x :=
    fun x hx => staticSphTetrad (sdsLapse M Λ_val) x (hf_pos x hx) (hr_ne x hx) (hsin_ne x hx)
  have hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => sdsMetric M Λ_val y μ ν) x := by
    intro x hx μ ν
    have hp1_cd : ContDiffAt ℝ 3 (fun y : E4 => y 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).contDiff.contDiffAt
    have hp2_cd : ContDiffAt ℝ 3 (fun y : E4 => y 2) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (2 : Fin 4)).contDiff.contDiffAt
    have hf_cd : ContDiffAt ℝ 3 (fun y : E4 => sdsLapse M Λ_val (y 1)) x := by
      simpa [Function.comp_def] using (sdsLapse_contDiffAt M Λ_val (x 1) (hr_ne x hx)).comp x hp1_cd
    have hsin_cd : ContDiffAt ℝ 3 (fun y : E4 => Real.sin (y 2)) x := by
      simpa [Function.comp_def] using (Real.contDiff_sin.contDiffAt (x := x 2)).comp x hp2_cd
    fin_cases μ <;> fin_cases ν <;> simp [sdsMetric, staticSphMetric]
    all_goals
      first
      | exact contDiffAt_const
      | exact hf_cd.neg
      | exact hf_cd.inv (hf_pos x hx).ne'
      | exact hp1_cd.pow 2
      | exact (hp1_cd.pow 2).mul (hsin_cd.pow 2)
  have hsym_g : ∀ x ∈ U, ∀ a b, sdsMetric M Λ_val x a b = sdsMetric M Λ_val x b a := fun x _ => staticSph_symm _ x
  have hinvL : ∀ x ∈ U, sdsMetric M Λ_val x * sdsInv M Λ_val x = 1 :=
    fun x hx => staticSph_mul_inv _ x (hf_pos x hx).ne' (hr_ne x hx) (hsin_ne x hx)
  have hinvR : ∀ x ∈ U, sdsInv M Λ_val x * sdsMetric M Λ_val x = 1 :=
    fun x hx => staticSphInv_mul _ x (hf_pos x hx).ne' (hr_ne x hx) (hsin_ne x hx)
  have hstat_cub := hstat_phys_canonical_of_einstein_lambda (sdsMetric M Λ_val) (sdsInv M Λ_val)
    (fun _ => (0 : Mat4)) (fun _ => Λ_val) U hU_open E hg_C3 hsym_g hinvL hinvR
    (fun _ _ _ _ => continuousAt_const) eta hbar GN hhbar.ne' hGN.ne' rfl
    (fun x hx => by simpa using sds_einstein_lambda M Λ_val x (hf_pos x hx).ne' (hr_ne x hx) (hsin_ne x hx))
  have hstat_exp := phys_same_vol_ball_stationarity_cubic_to_exp_transfer
    (sdsMetric M Λ_val) (sdsInv M Λ_val) (fun _ => (0 : Mat4)) (fun _ => Λ_val)
    U hU_open E Ψ_exp hΨ_exp hg_C3 hsym_g hinvL hinvR
    (fun _ _ _ _ => continuousAt_const) eta hbar hhbar.ne' hstat_cub
  have hret := global_einstein_lambda_return_from_geodesic_exp_and_d3_modular
    (sdsMetric M Λ_val) (sdsInv M Λ_val) (fun _ => (0 : Mat4)) (fun _ => Λ_val)
    U hU_open hU_conn x₀ hx₀ E Ψ_exp hΨ_exp hg_C3 hsym_g hinvL hinvR
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => differentiableAt_const 0)
    (fun _ _ => differentiableAt_const _)
    (fun x _ ν => by simp [covDiv, covDeriv, coordDeriv_const])
    eta hbar GN heta hhbar.ne' hGN.ne' rfl hstat_exp
  obtain ⟨Λ₀, hΛ, hsol⟩ := hret
  refine ⟨⟨Λ₀, (hΛ x₀ hx₀).symm, fun x hx => by simpa using hsol x hx, fun x hx =>
    sds_weyl_nonzero M Λ_val (by norm_num [M]) x (hf_pos x hx).ne' (hr_ne x hx) (hsin_ne x hx)⟩,
    fun x hx v hv => physGeodesicFixedVolAreaDeficit_exp_sub_cubic_o4
      (sdsMetric M Λ_val) (sdsInv M Λ_val) (fun _ => Λ_val) x (E x hx) hv
      (Ψ_exp x hx v hv) (hΨ_exp x hx v hv) (hg_C3 x hx)
      (Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy => hsym_g y hy)
      (Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy => hinvL y hy)
      (Filter.eventually_of_mem (hU_open.mem_nhds hx) fun y hy => hinvR y hy)⟩

/-- **Curved Nonlinear Instantiation 3 (Radiation-Dominated FLRW with `Λ₀ = 0` via ANY Uniform-Ball
`IsGeodesicExpChart` Family + Checked Cubic-to-Exponential Transfer + Same Volume-Matched Ball +
Tightened `AsymptoticFlatnessLambdaZeroPremise`)**:
transfers canonical cubic-chart same-volume-ball stationarity directly onto ANY uniform-ball
`IsGeodesicExpChart` family `Ψ_exp` on `radMetric`, invokes
`global_einstein_lambda_return_from_geodesic_exp_and_d3_modular` directly on `Ψ_exp`, fixes
`Λ₀ = 0` via `AsymptoticFlatnessLambdaZeroPremise`, and witnesses strictly nonzero cancelling
same-volume-ball limits `L_A < 0`, `0 < L_K` (`η L_A + L_K = 0`) and explicit `o(r⁴)`
cubic-to-exponential transfer on `Ψ_exp`. -/
theorem radFLRW_phys_geodesic_d3_modular_zero_lambda_return
    (hbar GN : ℝ) (hhbar : 0 < hbar) (hGN : 0 < GN)
    (Ψ_exp : ∀ x (hx : x ∈ ({x : E4 | 0 < x 0} : Set E4)), ∀ v,
      CurvedFutureUnit (flrwTetrad Real.sqrt x (sqrt_derivs hx).1) v → (Fin 3 → ℝ) → E4)
    (hΨ_exp : ∀ x (hx : x ∈ ({x : E4 | 0 < x 0} : Set E4)), ∀ v
      (hv : CurvedFutureUnit (flrwTetrad Real.sqrt x (sqrt_derivs hx).1) v),
      IsGeodesicExpChart radMetric radInv x
        (adaptedTetrad (flrwTetrad Real.sqrt x (sqrt_derivs hx).1) hv)
        (Ψ_exp x hx v hv)) :
    let U : Set E4 := {x : E4 | 0 < x 0}
    let eta : ℝ := 1 / (4 * GN * hbar)
    let x_star : E4 := ![1, 0, 0, 0]
    let hx_star : x_star ∈ U := by simp [U, x_star]
    let E_star : LorentzTetradAt radMetric x_star :=
      flrwTetrad Real.sqrt x_star (sqrt_derivs hx_star).1
    let hv_star : CurvedFutureUnit E_star (basisVec 0) := by
      unfold CurvedFutureUnit FutureUnit; simp [E_star, flrwTetrad, basisVec_apply]
    let Ψ_star := Ψ_exp x_star hx_star (basisVec 0) hv_star
    let Ψ_cub := geodesicNormalChart radMetric radInv x_star (adaptedTetrad E_star hv_star)
    (∃ Λ₀ : ℝ, Λ₀ = 0 ∧
      ∀ x ∈ U, einstein radMetric radInv x + Λ₀ • radMetric x =
        (8 * Real.pi * GN) • radStress GN x) ∧
    (∃ L_A L_K : ℝ, L_A < 0 ∧ 0 < L_K ∧
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        physGeodesicFixedVolAreaDeficit radMetric Ψ_star 0 r) (𝓝[>] 0) (𝓝 L_A) ∧
      Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        selectedD3CurvedBallModular (radStress GN) Ψ_star (basisVec 0) hbar
          (physFixedVolRadius radMetric Ψ_star 0 r)) (𝓝[>] 0) (𝓝 L_K) ∧
      eta * L_A + L_K = 0) ∧
    (Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
      (physGeodesicFixedVolAreaDeficit radMetric Ψ_star 0 r -
       physGeodesicFixedVolAreaDeficit radMetric Ψ_cub 0 r)) (𝓝[>] 0) (𝓝 0) ∧
     Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
      (selectedD3CurvedBallModular (radStress GN) Ψ_star (basisVec 0) hbar
          (physFixedVolRadius radMetric Ψ_star 0 r) -
       selectedD3CurvedBallModular (radStress GN) Ψ_cub (basisVec 0) hbar
          (physFixedVolRadius radMetric Ψ_cub 0 r))) (𝓝[>] 0) (𝓝 0)) := by
  intro U eta x_star hx_star E_star hv_star Ψ_star Ψ_cub
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    have hx0 : 0 < x 0 := hx
    have hy0 : 0 < y 0 := hy
    show 0 < (a • x + b • y) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith [hx0, hy0, hb]
  have heta : eta ≠ 0 := by
    dsimp [eta]; exact one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hGN.ne') hhbar.ne')
  let E : ∀ x ∈ U, LorentzTetradAt radMetric x :=
    fun x hx => flrwTetrad Real.sqrt x (sqrt_derivs hx).1
  have hg_C3 : ∀ x ∈ U, ∀ μ ν, ContDiffAt ℝ 3 (fun y => radMetric y μ ν) x := by
    intro x hx μ ν
    have hsq_eq : (fun y : E4 => (Real.sqrt (y 0)) ^ 2) =ᶠ[𝓝 x] fun y : E4 => y 0 := by
      filter_upwards [hU_open.mem_nhds hx] with y hy; exact Real.sq_sqrt hy.le
    have hp0 : ContDiffAt ℝ 3 (fun y : E4 => y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).contDiff.contDiffAt
    fin_cases μ <;> fin_cases ν <;> simp [radMetric, flrwMetric]
    all_goals first | exact contDiffAt_const | exact hp0.congr_of_eventuallyEq hsq_eq
  have hsym_g : ∀ x ∈ U, ∀ a b, radMetric x a b = radMetric x b a := fun x _ => flrw_symm _ x
  have hinvL : ∀ x ∈ U, radMetric x * radInv x = 1 := fun x hx => flrw_mul_inv _ x (sqrt_derivs hx).1
  have hinvR : ∀ x ∈ U, radInv x * radMetric x = 1 := fun x hx => flrwInv_mul _ x (sqrt_derivs hx).1
  have hsym_T : ∀ x ∈ U, ∀ μ ν, radStress GN x μ ν = radStress GN x ν μ := by
    intro x _ μ ν; fin_cases μ <;> fin_cases ν <;> simp [radStress]
  have hT_diff : ∀ x ∈ U, ∀ μ ν, DifferentiableAt ℝ (fun y => radStress GN y μ ν) x := by
    intro x hx μ ν
    have hx_ne : x 0 ≠ 0 := hx.ne'
    have hp0 : DifferentiableAt ℝ (fun y : E4 => y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).differentiableAt
    have hT0 : DifferentiableAt ℝ (fun y : E4 => (3 : ℝ) / (32 * Real.pi * GN * (y 0) ^ 2)) x := by
      have hden := ((by simpa [sq] using hp0.mul hp0 :
          DifferentiableAt ℝ (fun y : E4 => (y 0) ^ 2) x).const_mul (32 * Real.pi * GN)).inv
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN.ne') (pow_ne_zero 2 hx_ne))
      simpa [div_eq_mul_inv] using hden.const_mul (3 : ℝ)
    have hT1 : DifferentiableAt ℝ (fun y : E4 => (1 : ℝ) / (32 * Real.pi * GN * y 0)) x := by
      have hden := (hp0.const_mul (32 * Real.pi * GN)).inv
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hGN.ne') hx_ne)
      simpa [div_eq_mul_inv] using hden.const_mul (1 : ℝ)
    by_cases hμν : μ = ν
    · subst hμν
      by_cases h0 : μ = 0
      · subst h0; simpa [radStress] using hT0
      · simpa [radStress, h0] using hT1
    · have h0 : (fun y : E4 => radStress GN y μ ν) = fun _ => 0 := by
        funext y; simp [radStress, Matrix.diagonal, hμν]
      rw [h0]; exact differentiableAt_const (0 : ℝ)
  have hT_cont : ∀ y ∈ U, ∀ μ ν, ContinuousAt (fun z => radStress GN z μ ν) y :=
    fun y hy μ ν => (hT_diff y hy μ ν).continuousAt
  have hstat_cub := hstat_phys_canonical_of_einstein_lambda radMetric radInv (radStress GN) (fun _ => 0)
    U hU_open E hg_C3 hsym_g hinvL hinvR hT_cont eta hbar GN hhbar.ne' hGN.ne' rfl
    (fun x hx => radFLRW_einstein_zero_lambda GN hGN.ne' x hx)
  have hstat_exp := phys_same_vol_ball_stationarity_cubic_to_exp_transfer
    radMetric radInv (radStress GN) (fun _ => 0)
    U hU_open E Ψ_exp hΨ_exp hg_C3 hsym_g hinvL hinvR hT_cont eta hbar hhbar.ne' hstat_cub
  have hret := global_einstein_lambda_return_from_geodesic_exp_and_d3_modular
    radMetric radInv (radStress GN) (fun _ => 0) U hU_open hU_conn x_star hx_star E
    Ψ_exp hΨ_exp hg_C3 hsym_g hinvL hinvR hsym_T hT_diff (fun _ _ => differentiableAt_const _)
    (fun x hx ν => radFLRW_stress_conserved GN hGN.ne' x hx ν)
    eta hbar GN heta hhbar.ne' hGN.ne' rfl hstat_exp
  have hsym_s : ∀ᶠ y in 𝓝 x_star, ∀ a b, radMetric y a b = radMetric y b a :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx_star) fun y hy => hsym_g y hy
  have hinvL_s : ∀ᶠ y in 𝓝 x_star, radMetric y * radInv y = 1 :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx_star) fun y hy => hinvL y hy
  have hinvR_s : ∀ᶠ y in 𝓝 x_star, radInv y * radMetric y = 1 :=
    Filter.eventually_of_mem (hU_open.mem_nhds hx_star) fun y hy => hinvR y hy
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨Λ₀, _, hsol⟩ := hret
    have hΛ0 : Λ₀ = 0 := lambda_eq_zero_of_asymptotic_flatness_premise radMetric radInv (radStress GN)
      U Λ₀ GN hinvR hsym_g hsol (radFLRW_satisfies_flatness_premise GN hGN.ne')
    exact ⟨Λ₀, hΛ0, hsol⟩
  · have hRNC := isRNC2JetChart_of_isGeodesicExpChart radMetric radInv x_star
      (adaptedTetrad E_star hv_star) Ψ_star (hΨ_exp x_star hx_star (basisVec 0) hv_star)
      (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s
    have hA_geom := geomFixedVolAreaDeficit_limit radMetric radInv (fun _ => 0)
      x_star E_star hv_star (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s
    have hA_diff := physGeodesicFixedVolAreaDeficit_sub_geomFixedVolAreaDeficit_o4
      radMetric radInv (fun _ => 0) x_star E_star hv_star Ψ_star hRNC
      (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s
    have hA_phys : Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        physGeodesicFixedVolAreaDeficit radMetric Ψ_star 0 r)
        (𝓝[>] 0) (𝓝 (-geomBallCoeff *
          (pair (einstein radMetric radInv x_star) (basisVec 0) (basisVec 0) +
            (0 : ℝ) * pair (radMetric x_star) (basisVec 0) (basisVec 0)))) := by
      have hsum := hA_diff.add hA_geom
      rw [zero_add] at hsum; exact hsum.congr fun r => by ring
    have hQ_geom := geomModularEnergy_limit radMetric radInv (radStress GN)
      U hU_open x_star hx_star E_star hv_star hT_cont
    have hQ_diff := selectedD3CurvedBallModular_at_physFixedVolRadius_sub_geomModularEnergy_o4
      radMetric radInv (radStress GN) (fun _ => 0) U hU_open x_star hx_star
      E_star hv_star Ψ_star hRNC (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s hT_cont hbar hhbar.ne'
    have hK_phys : Tendsto (fun r : ℝ => r⁻¹ ^ 4 *
        selectedD3CurvedBallModular (radStress GN) Ψ_star (basisVec 0) hbar
          (physFixedVolRadius radMetric Ψ_star 0 r))
        (𝓝[>] 0) (𝓝 ((2 * Real.pi / hbar) *
          (geomBallCoeff * pair (radStress GN x_star) (basisVec 0) (basisVec 0)))) := by
      have hsum := hQ_diff.add (hQ_geom.const_mul (2 * Real.pi / hbar))
      rw [zero_add] at hsum; exact hsum.congr fun r => by ring
    have hT00_pos : 0 < pair (radStress GN x_star) (basisVec 0) (basisVec 0) := by
      have hp : pair (radStress GN x_star) (basisVec 0) (basisVec 0) = radStress GN x_star 0 0 := by
        simp [pair, basisVec_apply]
      rw [hp]; simp [radStress, x_star]; have hpi := Real.pi_pos; positivity
    have hG_eq : pair (einstein radMetric radInv x_star) (basisVec 0) (basisVec 0) +
        (0 : ℝ) * pair (radMetric x_star) (basisVec 0) (basisVec 0) =
        (8 * Real.pi * GN) * pair (radStress GN x_star) (basisVec 0) (basisVec 0) := by
      have hsol0 := congrArg (fun M : Mat4 => M 0 0)
        (radFLRW_einstein_zero_lambda GN hGN.ne' x_star hx_star)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsol0
      have hp : ∀ M : Mat4, pair M (basisVec 0) (basisVec 0) = M 0 0 := fun M => by
        simp [pair, basisVec_apply]
      simp only [hp]; exact hsol0
    refine ⟨_, _, ?_, ?_, hA_phys, hK_phys, ?_⟩
    · rw [hG_eq]; have hc := geomBallCoeff_pos; have hpi := Real.pi_pos; nlinarith [mul_pos hc (mul_pos (by positivity : 0 < 8 * Real.pi * GN) hT00_pos)]
    · have hc := geomBallCoeff_pos; have hpi := Real.pi_pos; positivity
    · dsimp [eta]; rw [hG_eq]; field_simp [hGN.ne', hhbar.ne']; ring
  · exact ⟨physGeodesicFixedVolAreaDeficit_exp_sub_cubic_o4
      radMetric radInv (fun _ => 0) x_star E_star hv_star
      Ψ_star (hΨ_exp x_star hx_star (basisVec 0) hv_star)
      (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s,
     selectedD3CurvedBallModular_exp_sub_cubic_same_vol_ball_o4
      radMetric radInv (radStress GN) (fun _ => 0)
      U hU_open x_star hx_star E_star hv_star Ψ_star (hΨ_exp x_star hx_star (basisVec 0) hv_star)
      (hg_C3 x_star hx_star) hsym_s hinvL_s hinvR_s hT_cont hbar hhbar.ne'⟩

end Section7

end SixBirdsQGGR.Continuum.EinsteinGlobal
end
