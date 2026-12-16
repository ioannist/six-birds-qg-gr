import SixBirdsQGGR.Literature.ActualOccupationEvolutionLimit

/-! P6411 SOURCE CANDIDATE, UNCOMPILED. A concrete actual three-word
estimate, not a Taylor-remainder hypothesis. ROOT alone compiles.
The polynomial/expectation/simplex return is in DERIVATION.md. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology

namespace SixBirdsQGGR.Literature.ActualFiniteOrderSourceReturn
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators
open BoundedVolterraEvolution ActualCutoffEvolutionMoments
open ActualOccupationEvolutionLimit

local instance wordFockNormed : NormedAddCommGroup Fock := limitFockNormed
local instance wordFockSeminormed : SeminormedAddCommGroup Fock := limitFockSeminormed
local instance wordFockAddGroup : AddCommGroup Fock := limitFockAddGroup
local instance wordFockAddMonoid : AddCommMonoid Fock := limitFockAddMonoid
local instance wordFockInner : InnerProductSpace ℂ Fock := limitFockInner
local instance wordFockComplex : NormedSpace ℂ Fock := limitFockComplex
local instance wordFockModule : Module ℂ Fock := limitFockModule
local instance wordFockReal : NormedSpace ℝ Fock := limitFockReal
local instance wordFockRealModule : Module ℝ Fock := limitFockRealModule
local instance wordPairComplex : NormedSpace ℂ PairTensor := limitPairComplex
local instance wordPairModule : Module ℂ PairTensor := limitPairModule

variable {T : ℝ}

/-- Actual generator step D_(q+1) -> D_q, with its physical phase. -/
def graphStep (hbar : ℝ) (q L : ℕ) (P : Coefficients T)
    (t : Window T) : Graph (q+1) →L[ℂ] Graph q :=
  phaseRate hbar • cutoffHGraph q L (P.nu t) (P.A t) (P.B t) (P.C t)

private theorem sourceSize_ge_hSize (P : Coefficients T) (t : Window T) :
    hSize (P.nu t) (P.A t) (P.B t) (P.C t) ≤ sourceSize P := by
  unfold hSize sourceSize
  have hn := P.nu.norm_coe_le_norm t
  rw [Real.norm_eq_abs] at hn
  linarith [P.A.norm_coe_le_norm t, P.B.norm_coe_le_norm t,
    P.C.norm_coe_le_norm t]

private theorem sourceSize_nonnegative (P : Coefficients T) :
    0 ≤ sourceSize P := by unfold sourceSize; positivity

private theorem graphStep_bound (hbar : ℝ) (hhbar : 0 < hbar)
    (q L : ℕ) (P : Coefficients T) (t : Window T) (v : Graph (q+1)) :
    ‖graphStep hbar q L P t v‖ ≤
      ((3 : ℝ)^q * (sourceSize P / hbar)) * ‖v‖ := by
  have hn : ‖phaseRate hbar‖ = 1 / hbar := by
    simp [phaseRate, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hhbar]
  have hh := (cutoffHGraph q L (P.nu t) (P.A t) (P.B t) (P.C t)).le_of_opNorm_le
    (cutoffHGraph_norm_le q L (P.nu t) (P.A t) (P.B t) (P.C t)) v
  change ‖phaseRate hbar •
    (cutoffHGraph q L (P.nu t) (P.A t) (P.B t) (P.C t) v)‖ ≤ _
  rw [norm_smul, hn]
  calc
    _ ≤ (1 / hbar) * (((3 : ℝ)^q *
        hSize (P.nu t) (P.A t) (P.B t) (P.C t)) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (1 / hbar) * (((3 : ℝ)^q * sourceSize P) * ‖v‖) := by
      gcongr
      exact sourceSize_ge_hSize P t
    _ = _ := by ring

/-- This step is the actual physical bounded generator, not a new
comparison Hamiltonian. -/
theorem graphStep_physical (hbar : ℝ) (q L : ℕ) (P : Coefficients T)
    (t : Window T) (v : Graph (q+1)) :
    embedGraph q (graphStep hbar q L P t v) =
      physicalGenerator hbar L P.nu P.A P.B P.C t (embedGraph (q+1) v) := by
  change embedGraph q (phaseRate hbar •
    cutoffHGraph q L (P.nu t) (P.A t) (P.B t) (P.C t) v) =
    phaseRate hbar • cutoffHamiltonian L (P.nu t) (P.A t) (P.B t) (P.C t)
      (embedGraph (q+1) v)
  rw [map_smul, cutoffHGraph_physical]

/-- The concrete forward-Volterra remainder integrand on the SAME Fock.
All three times and the earlier solution time are independent window points;
the estimate below therefore applies on the entire ordered simplex. -/
def physicalThreeWord (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ) (P : Coefficients T)
    (t1 t2 t3 s : Window T) (w : Graph 3) : Fock :=
  physicalGenerator hbar L P.nu P.A P.B P.C t1
    (physicalGenerator hbar L P.nu P.A P.B P.C t2
      (physicalGenerator hbar L P.nu P.A P.B P.C t3
        (physicalEvolution hT hbar L P.nu P.A P.B P.C s (embedGraph 3 w))))

set_option maxHeartbeats 800000 in
/-- A cap-independent bound on the ACTUAL three-word remainder integrand.
27 is the full graph loss 3^0*3^1*3^2. There is no finite-mode dimension,
Taylor estimate, Gaussian identity or desired determinant coefficient input. -/
theorem physicalThreeWord_bound (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (L : ℕ) (P : Coefficients T) (t1 t2 t3 s : Window T) (w : Graph 3) :
    ‖physicalThreeWord hT hbar L P t1 t2 t3 s w‖ ≤
      27 * (sourceSize P / hbar)^3 *
        Real.exp (momentRate hbar 3 P.C * T) * ‖w‖ := by
  let z := graphEvolution hT hbar 3 L P.nu P.A P.B P.C s w
  have hz : embedGraph 3 z =
      physicalEvolution hT hbar L P.nu P.A P.B P.C s (embedGraph 3 w) :=
    graphEvolution_physical hT hbar 3 L P.nu P.A P.B P.C w s
  have he : physicalThreeWord hT hbar L P t1 t2 t3 s w =
      embedGraph 0 (graphStep hbar 0 L P t1
        (graphStep hbar 1 L P t2 (graphStep hbar 2 L P t3 z))) := by
    symm
    rw [graphStep_physical, graphStep_physical, graphStep_physical]
    exact congrArg (fun x : Fock =>
      physicalGenerator hbar L P.nu P.A P.B P.C t1
        (physicalGenerator hbar L P.nu P.A P.B P.C t2
          (physicalGenerator hbar L P.nu P.A P.B P.C t3 x))) hz
  rw [he, embedGraph_zero, ContinuousLinearMap.id_apply]
  have hb : 0 ≤ sourceSize P / hbar :=
    div_nonneg (sourceSize_nonnegative P) hhbar.le
  calc
    _ ≤ ((3 : ℝ)^0 * (sourceSize P / hbar)) *
        ‖graphStep hbar 1 L P t2 (graphStep hbar 2 L P t3 z)‖ :=
      graphStep_bound hbar hhbar 0 L P t1 _
    _ ≤ ((3 : ℝ)^0 * (sourceSize P / hbar)) *
        (((3 : ℝ)^1 * (sourceSize P / hbar)) *
          ‖graphStep hbar 2 L P t3 z‖) :=
      mul_le_mul_of_nonneg_left (graphStep_bound hbar hhbar 1 L P t2 _)
        (mul_nonneg (by positivity) hb)
    _ ≤ ((3 : ℝ)^0 * (sourceSize P / hbar)) *
        (((3 : ℝ)^1 * (sourceSize P / hbar)) *
          (((3 : ℝ)^2 * (sourceSize P / hbar)) * ‖z‖)) := by
      gcongr
      exact graphStep_bound hbar hhbar 2 L P t3 z
    _ ≤ ((3 : ℝ)^0 * (sourceSize P / hbar)) *
        (((3 : ℝ)^1 * (sourceSize P / hbar)) *
          (((3 : ℝ)^2 * (sourceSize P / hbar)) *
            (Real.exp (momentRate hbar 3 P.C * T) * ‖w‖))) := by
      gcongr
      exact graphEvolution_norm_le_exp_T hT hbar hhbar 3 L
        P.nu P.A P.B P.C P.selfAdjointA P.selfAdjointB w s
    _ = _ := by norm_num; ring

end SixBirdsQGGR.Literature.ActualFiniteOrderSourceReturn
end


/-! P6414 SOURCE CANDIDATE / UNCOMPILED. Actual finite-occupation-cutoff
order-two partial and cap-independent cubic remainder. ROOT alone compiles.
The cubic estimate is derived from the actual three-word theorem, never
supplied as a Taylor, integrand-norm or Gaussian field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology
open MeasureTheory Set

namespace SixBirdsQGGR.Literature.ActualFiniteOrderSourceReturn
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators
open BoundedVolterraEvolution ActualCutoffEvolutionMoments
open ActualOccupationEvolutionLimit

local instance partialFockNormed : NormedAddCommGroup Fock := limitFockNormed
local instance partialFockSeminormed : SeminormedAddCommGroup Fock := limitFockSeminormed
local instance partialFockAddGroup : AddCommGroup Fock := limitFockAddGroup
local instance partialFockAddMonoid : AddCommMonoid Fock := limitFockAddMonoid
local instance partialFockInner : InnerProductSpace ℂ Fock := limitFockInner
local instance partialFockComplex : NormedSpace ℂ Fock := limitFockComplex
local instance partialFockModule : Module ℂ Fock := limitFockModule
local instance partialFockReal : NormedSpace ℝ Fock := limitFockReal
local instance partialFockRealModule : Module ℝ Fock := limitFockRealModule
local instance partialPairComplex : NormedSpace ℂ PairTensor := limitPairComplex
local instance partialPairModule : Module ℂ PairTensor := limitPairModule

section IntegralEstimate
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
  {T : ℝ}

/-- A fixed bounded prefix commutes with the actual Volterra integral.
This is only the elementary integral-norm law used three times below. -/
private theorem prefix_volterra_bound (hT : 0 ≤ T)
    (B : Curves T (H →L[ℂ] H)) (R : H →L[ℂ] H) (f : Curves T H)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ s : Window T, ‖R (B s (f s))‖ ≤ M) (t : Window T) :
    ‖R (volterra hT B f t)‖ ≤ T * M := by
  have hi : IntervalIntegrable (fun s : ℝ => integrand hT B f s)
      volume 0 (t : ℝ) :=
    (integrand hT B f).continuous.intervalIntegrable _ _
  have hb : ∀ s : ℝ, s ∈ Ioc (0 : ℝ) (t : ℝ) →
      ‖R (integrand hT B f s)‖ ≤ M := by
    intro s hs
    have hsT : s ∈ Window T := ⟨hs.1.le, hs.2.trans t.property.2⟩
    let q : Window T := ⟨s, hsT⟩
    have he : integrand hT B f s = B q (f q) := by
      change extend hT B (q : ℝ) (extend hT f (q : ℝ)) = _
      rw [extend_on_window, extend_on_window]
    rw [he]
    exact hbound q
  rw [volterra_apply, ← R.intervalIntegral_comp_comm hi]
  calc
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), M :=
      intervalIntegral.norm_integral_le_of_norm_le t.property.1
        (Filter.Eventually.of_forall hb) intervalIntegrable_const
    _ = (t : ℝ) * M := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
    _ ≤ T * M := mul_le_mul_of_nonneg_right t.property.2 hM

/-- The fixed three-fold box estimate. Its hypothesis is instantiated with
the concrete physicalThreeWord_bound, not exported as a physical premise. -/
private theorem threefold_volterra_bound (hT : 0 ≤ T)
    (B : Curves T (H →L[ℂ] H)) (f : Curves T H)
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ t1 t2 t3 : Window T,
      ‖B t1 (B t2 (B t3 (f t3)))‖ ≤ M) (t : Window T) :
    ‖volterra hT B (volterra hT B (volterra hT B f)) t‖ ≤ T^3 * M := by
  have htwo (t1 t2 u : Window T) :
      ‖B t1 (B t2 (volterra hT B f u))‖ ≤ T * M := by
    exact prefix_volterra_bound hT B ((B t1).comp (B t2)) f M hM
      (fun s => by simpa only [ContinuousLinearMap.comp_apply] using hbound t1 t2 s) u
  have hone (t1 u : Window T) :
      ‖B t1 (volterra hT B (volterra hT B f) u)‖ ≤ T * (T * M) := by
    exact prefix_volterra_bound hT B (B t1) (volterra hT B f)
      (T * M) (mul_nonneg hT hM) (fun s => htwo t1 s s) u
  have hz := prefix_volterra_bound hT B (ContinuousLinearMap.id ℂ H)
    (volterra hT B (volterra hT B f)) (T * (T * M))
    (mul_nonneg hT (mul_nonneg hT hM))
    (fun s => by simpa only [ContinuousLinearMap.id_apply] using hone s s) t
  calc
    _ ≤ T * (T * (T * M)) := by
      simpa only [ContinuousLinearMap.id_apply] using hz
    _ = T^3 * M := by ring

end IntegralEstimate

variable {T : ℝ}

/-- Actual first ordered physical generator integral on the SAME Fock. -/
def firstOrdered (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ) (P : Coefficients T)
    (x : Fock) : Curves T Fock :=
  volterra hT (physicalGenerator hbar L P.nu P.A P.B P.C)
    (ContinuousMap.const (Window T) x)

/-- Actual second ordered integral, with the original generator on the
left and the earlier-time first integral on the right. -/
def secondOrdered (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ) (P : Coefficients T)
    (x : Fock) : Curves T Fock :=
  volterra hT (physicalGenerator hbar L P.nu P.A P.B P.C)
    (firstOrdered hT hbar L P x)

/-- Includes exactly orders zero, one and two; no comparison polynomial
or guessed coefficient is supplied. -/
def secondPartial (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ) (P : Coefficients T)
    (x : Fock) : Curves T Fock :=
  ContinuousMap.const (Window T) x + firstOrdered hT hbar L P x +
    secondOrdered hT hbar L P x

theorem firstOrdered_apply (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ)
    (P : Coefficients T) (x : Fock) (t : Window T) :
    firstOrdered hT hbar L P x t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        extend hT (physicalGenerator hbar L P.nu P.A P.B P.C) s x := rfl

theorem secondOrdered_apply (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ)
    (P : Coefficients T) (x : Fock) (t : Window T) :
    secondOrdered hT hbar L P x t =
      ∫ s in (0 : ℝ)..(t : ℝ),
        integrand hT (physicalGenerator hbar L P.nu P.A P.B P.C)
          (firstOrdered hT hbar L P x) s := rfl

/-- Literal three-fold forward residual of the actual accepted solution.
The solution stays on the RIGHT of three generators. -/
theorem secondPartial_residual (hT : 0 ≤ T) (hbar : ℝ) (L : ℕ)
    (P : Coefficients T) (x : Fock) (t : Window T) :
    physicalEvolution hT hbar L P.nu P.A P.B P.C t x -
        secondPartial hT hbar L P x t =
      volterra hT (physicalGenerator hbar L P.nu P.A P.B P.C)
        (volterra hT (physicalGenerator hbar L P.nu P.A P.B P.C)
          (volterra hT (physicalGenerator hbar L P.nu P.A P.B P.C)
            (solutionMap hT (physicalGenerator hbar L P.nu P.A P.B P.C) x))) t := by
  let B := physicalGenerator hbar L P.nu P.A P.B P.C
  let V := volterra hT B
  let f := solutionMap hT B x
  let z : Curves T Fock := ContinuousMap.const (Window T) x
  have h0 : f = z + V f := solution_integral_equation hT B x
  have h1 : V f = V z + V (V f) := by
    exact (congrArg (fun y : Curves T Fock => V y) h0).trans (map_add V z (V f))
  have h2 : V (V f) = V (V z) + V (V (V f)) := by
    exact (congrArg (fun y : Curves T Fock => V y) h1).trans
      (map_add V (V z) (V (V f)))
  have hf : f = (z + V z + V (V z)) + V (V (V f)) := by
    calc
      f = z + V f := h0
      _ = z + (V z + V (V f)) := congrArg (fun y => z + y) h1
      _ = z + (V z + (V (V z) + V (V (V f)))) :=
        congrArg (fun y => z + (V z + y)) h2
      _ = _ := by abel
  have hr : f - (z + V z + V (V z)) = V (V (V f)) := by
    apply sub_eq_iff_eq_add.mpr
    exact hf.trans (add_comm _ _)
  have ht := congrArg (fun y : Curves T Fock => y t) hr
  change f t - (z + V z + V (V z)) t = V (V (V f)) t at ht
  exact ht

/-- Actual uniform-in-cap cubic remainder. The sole hypotheses are the
actual independent coefficient paths/self-adjointness, hbar>0, T>=0 and
an actual Graph3 input. No remainder, integrand norm, Gaussian identity,
mode dimension or desired detector coefficient is assumed. -/
theorem secondPartial_remainder (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (L : ℕ) (P : Coefficients T) (w : Graph 3) (t : Window T) :
    ‖physicalEvolution hT hbar L P.nu P.A P.B P.C t (embedGraph 3 w) -
        secondPartial hT hbar L P (embedGraph 3 w) t‖ ≤
      27 * (T * sourceSize P / hbar)^3 *
        Real.exp (momentRate hbar 3 P.C * T) * ‖w‖ := by
  let B := physicalGenerator hbar L P.nu P.A P.B P.C
  let f := solutionMap hT B (embedGraph 3 w)
  let M : ℝ := 27 * (sourceSize P / hbar)^3 *
    Real.exp (momentRate hbar 3 P.C * T) * ‖w‖
  have hs : 0 ≤ sourceSize P := by unfold sourceSize; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hthree (t1 t2 t3 : Window T) :
      ‖B t1 (B t2 (B t3 (f t3)))‖ ≤ M := by
    change ‖physicalThreeWord hT hbar L P t1 t2 t3 t3 w‖ ≤ M
    exact physicalThreeWord_bound hT hbar hhbar L P t1 t2 t3 t3 w
  rw [secondPartial_residual]
  calc
    _ ≤ T^3 * M := threefold_volterra_bound hT B f M hM hthree t
    _ = _ := by dsimp [M]; ring

end SixBirdsQGGR.Literature.ActualFiniteOrderSourceReturn
end
