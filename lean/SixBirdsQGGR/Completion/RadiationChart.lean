import SixBirdsQGGR.Completion.RadiationExponential

/-! The actual spatial exponential on an open ball for each observer. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal Paths

abbrev Spatial := Fin 3 → ℝ

variable {q : Data} {x : E4}

def direction (F : LorentzTetradAt (metric q) x) : Spatial →L[ℝ] E4 :=
  ∑ a : Fin 3, (ContinuousLinearMap.proj a : Spatial →L[ℝ] ℝ).smulRight (F.frame (basisVec a.succ))

theorem direction_single (F : LorentzTetradAt (metric q) x) (a : Fin 3) :
    direction F (Pi.single a 1) = F.frame (basisVec a.succ) := by
  simp [direction, ContinuousLinearMap.sum_apply, Pi.single_apply, ite_smul]

def exponential (F : LorentzTetradAt (metric q) x) (w : Spatial) : E4 :=
  endpoint q x (direction F w)

theorem exponential_smooth (F : LorentzTetradAt (metric q) x) :
    ContDiffAt ℝ 3 (exponential F) 0 := by
  apply contDiffAt_pi.mpr
  intro μ
  have he : ContDiffAt ℝ 3 (fun u => endpoint q x u μ) (direction F 0) := by
    rw [map_zero]
    exact endpoint_smooth q x μ
  exact he.comp 0 (direction F).contDiff.contDiffAt

theorem short_ball (hx : x ∈ domain) (F : LorentzTetradAt (metric q) x) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, ‖z‖ < R → Short q x (direction F z) := by
  have hm : ∀ᶠ u in 𝓝 (direction F 0), Short q x u := by
    rw [map_zero]
    exact short_near q x hx
  have h := (direction F).continuous.continuousAt.eventually hm
  obtain ⟨R, hp, hb⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨R, hp, fun z hz => hb (by rw [Metric.mem_ball, dist_zero_right]; exact hz)⟩

theorem chart_deriv (hx : x ∈ domain) (F : LorentzTetradAt (metric q) x) (w : Spatial) :
    fderiv ℝ (exponential F) 0 w = direction F w := by
  obtain ⟨R, hp, hb⟩ := short_ball hx F
  obtain ⟨c, hc, hcw⟩ := enlarge (t := 0) (w := w) (R := R) (by simpa using hp)
  rw [abs_zero] at hc
  have hu := hb _ hcw
  rw [map_smul] at hu
  have hrad : HasDerivAt (fun t : ℝ => exponential F (t • w)) (direction F w) 0 := by
    apply hasDerivAt_pi.mpr
    intro μ
    simp only [exponential, map_smul]
    exact hu.radial_initial hc μ
  have hs : HasDerivAt (fun s : ℝ => s • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hd : HasFDerivAt (exponential F) (fderiv ℝ (exponential F) 0) ((0 : ℝ) • w) := by
    rw [zero_smul]
    exact ((exponential_smooth F).differentiableAt (by norm_num)).hasFDerivAt
  have hd' : HasDerivAt (fun t : ℝ => exponential F (t • w)) (fderiv ℝ (exponential F) 0 w) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := exponential F) (l' := fderiv ℝ (exponential F) 0)
      (f := fun t : ℝ => t • w) (f' := w) 0 hd hs
  exact hd'.unique hrad

theorem exponential_chart (hx : x ∈ domain) (F : LorentzTetradAt (metric q) x) :
    IsGeodesicExpChart (metric q) (inverse q) x F (exponential F) where
  smooth := contDiffAt_pi.mp (exponential_smooth F)
  origin := by simp [exponential, endpoint_zero]
  jac_zero := by
    intro a
    rw [spatialChartJac, chart_deriv hx, direction_single]
  geodesic_ode_ball := by
    obtain ⟨R, hp, hb⟩ := short_ball hx F
    refine ⟨R, hp, fun w t h μ => ?_⟩
    obtain ⟨c, hc, hcw⟩ := enlarge h
    have hu := hb _ hcw
    rw [map_smul] at hu
    simp only [exponential, map_smul]
    exact hu.radial_ode hc μ

abbrev Charts (q : Data) :=
  ∀ (x : E4) (hx : x ∈ domain) (v : E4), CurvedFutureUnit (tet q x hx) v → Spatial → E4

def charts (q : Data) : Charts q :=
  fun x hx _ hv => exponential (adaptedTetrad (tet q x hx) hv)

def Geodesic (q : Data) (Ψ : Charts q) : Prop :=
  ∀ (x : E4) (hx : x ∈ domain) (v : E4) (hv : CurvedFutureUnit (tet q x hx) v),
    IsGeodesicExpChart (metric q) (inverse q) x
      (adaptedTetrad (tet q x hx) hv) (Ψ x hx v hv)

theorem geodesic (q : Data) : Geodesic q (charts q) :=
  fun _ hx _ _ => exponential_chart hx _


end SixBirdsQGGR.Continuum.Radiation
end
