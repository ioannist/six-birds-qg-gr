import SixBirdsQGGR.Completion.RadiationChart

/-! A common observer, chart and physical radius for the area and the matter variation. -/

noncomputable section
open Filter Set Topology
namespace SixBirdsQGGR.Continuum.Radiation

open EinsteinGlobal

theorem flat_area (r : ℝ) :
    rncSphereArea (mssSpatialRiemann 0) r = physMssSphereArea 0 r := by
  have h : ∀ ξ, rncSpatialMetric (mssSpatialRiemann 0) ξ = 1 := by
    intro ξ
    ext i j
    simp [rncSpatialMetric, mssSpatialRiemann, Matrix.one_apply]
  have ha : ∀ θ φ, rncAreaElement (mssSpatialRiemann 0) r θ φ = 1 := by
    intro θ φ
    simp [rncAreaElement, h]
  simp only [rncSphereArea, ha, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin]
  simp [physMssSphereArea]
  ring

theorem flat_volume (r : ℝ) :
    rncBallVolume (mssSpatialRiemann 0) r = physMssBallVolume 0 r := by
  simp only [rncBallVolume, physMssBallVolume, flat_area]

/-- Every entry uses the same normal frame, exponential and radius throughout. -/
structure Ball (q : Data) where
  x : E4
  hx : x ∈ domain
  v : E4
  hv : CurvedFutureUnit (tet q x hx) v
  chart : Spatial → E4
  he : IsGeodesicExpChart (metric q) (inverse q) x (adaptedTetrad (tet q x hx) hv) chart

variable {q : Data}

def Geodesic.ball {Ψ : Charts q} (h : Geodesic q Ψ) (x : E4) (hx : x ∈ domain) (v : E4)
    (hv : CurvedFutureUnit (tet q x hx) v) : Ball q :=
  ⟨x, hx, v, hv, Ψ x hx v hv, h x hx v hv⟩

namespace Ball

variable (B : Ball q)

theorem symm : ∀ᶠ y in 𝓝 B.x, ∀ a b, metric q y a b = metric q y b a :=
  Eventually.of_forall (metric_symm q)

theorem left : ∀ᶠ y in 𝓝 B.x, metric q y * inverse q y = 1 :=
  (domain_open.eventually_mem B.hx).mono fun y hy => metric_left q y hy

theorem right : ∀ᶠ y in 𝓝 B.x, inverse q y * metric q y = 1 :=
  (domain_open.eventually_mem B.hx).mono fun y hy => metric_right q y hy

theorem jet : IsRNC2JetChart (metric q) (inverse q) B.x
    (adaptedTetrad (tet q B.x B.hx) B.hv) B.chart :=
  isRNC2JetChart_of_isGeodesicExpChart _ _ _ _ _ B.he
    (metric_smooth q _ B.hx) B.symm B.left B.right

def radius (r : ℝ) := physFixedVolRadius (metric q) B.chart 0 r

def exactVolume (r : ℝ) : Prop :=
  0 < B.radius r ∧ B.radius r < 2 * r ∧
  actualBallVolume (metric q) B.chart (B.radius r) = physMssBallVolume 0 r

theorem volume :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), B.exactVolume r := by
  have h := actualFixedVolRadius_eventually_solves _ _ _ _ _ B.jet 0
    (metric_smooth q _ B.hx) B.symm B.left B.right
  filter_upwards [h, self_mem_nhdsWithin] with r hr hp
  have hp' : 0 < r := hp
  have hex : ∃ s : ℝ, 0 < s ∧ s < 2 * r ∧
      actualBallVolume (metric q) B.chart s = physMssBallVolume 0 r :=
    ⟨_, (half_pos hp').trans_le hr.1, hr.2.1, hr.2.2.trans (flat_volume r)⟩
  unfold exactVolume radius physFixedVolRadius
  rw [dif_pos hex]
  exact Classical.choose_spec hex

end Ball


end SixBirdsQGGR.Continuum.Radiation
end
