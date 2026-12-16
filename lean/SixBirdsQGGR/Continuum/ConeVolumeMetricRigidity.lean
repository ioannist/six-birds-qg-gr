import SixBirdsQGGR.Continuum.KerrNativeDensityTransport
import SixBirdsQGGR.Continuum.KerrAttachedLorentzianSignature
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Topology.Order.DenselyOrdered

/-!
P5757, V2.C2.JOINT/FAMILY. SOURCE ONLY, UNCOMPILED.
Independent pointwise conditional identification: exact closed Lorentz
quadratic-cone equality earns a positive scalar, and actual determinant-volume
density equality fixes that scalar. Null-probe values are EARNED from cone
equality and finite-dimensional continuity; never assumed. Native transport
uses the accepted TRUE pointwise frame and actual chart determinant density.
No sampler-limit applicability, stage decoder or full C2 completion is claimed.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Filter Function
open scoped Classical Topology BigOperators Manifold

namespace SixBirdsQGGR.Continuum.C2ConeVolumeMetricRigidity

abbrev Coord := Fin 4 → ℝ
abbrev Form := LinearMap.BilinForm ℝ Coord

def lorentzMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then -1 else 1)

def lorentzForm : Form := Matrix.toBilin' lorentzMatrix

def formDensity (B : Form) : ℝ := Real.sqrt |(LinearMap.BilinForm.toMatrix' B).det|

theorem lorentzForm_apply (x y : Coord) :
    lorentzForm x y = -x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3 := by
  simp (config := {congrConsts := false}) [lorentzForm,lorentzMatrix,Matrix.toBilin'_apply,Matrix.diagonal_apply,
    Fin.sum_univ_succ] <;> ring

theorem lorentzMatrix_det : lorentzMatrix.det = -1 := by
  simp (config := {congrConsts := false}) [lorentzMatrix,Matrix.det_diagonal,Fin.prod_univ_succ]

/-- Continuity is independently earned from the actual finite coefficient
expansion. It is not an input field of the cone identification law. -/
theorem form_apply_sum (B : Form) (x y : Coord) :
    B x y = ∑ i : Fin 4, ∑ j : Fin 4,
      x i * LinearMap.BilinForm.toMatrix' B i j * y j := by
  simpa (config := {congrConsts := false}) only [Matrix.toBilin'_toMatrix'] using
    Matrix.toBilin'_apply (LinearMap.BilinForm.toMatrix' B) x y

theorem form_continuous (B : Form) : Continuous (fun z : Coord × Coord => B z.1 z.2) := by
  simp_rw (config := {congrConsts := false}) [form_apply_sum]
  fun_prop

/-- EARN a null value from exact CLOSED cone equality. Spatial dilation of
the null probe is spacelike for every t>0; its B-value is therefore positive.
The right-hand limit earns B(x,x)≥0, while cone membership gives ≤0. -/
theorem null_value_of_closed_cone (B : Form)
    (hcone : ∀ x : Coord, B x x ≤ 0 ↔ lorentzForm x x ≤ 0)
    (x : Coord) (hnull : lorentzForm x x = 0) (hx0 : x 0 ≠ 0) : B x x = 0 := by
  have hle : B x x ≤ 0 := (hcone x).mpr hnull.le
  have hsum : (x 1)^2+(x 2)^2+(x 3)^2 = (x 0)^2 := by
    rw [lorentzForm_apply] at hnull
    nlinarith
  let z : ℝ → Coord := fun t => ![x 0,(1+t)*x 1,(1+t)*x 2,(1+t)*x 3]
  have hz0 : z 0 = x := by ext i; fin_cases i <;> simp (config := {congrConsts := false}) [z]
  have hz (t : ℝ) : lorentzForm (z t) (z t) = (2*t+t^2)*(x 0)^2 := by
    calc
      lorentzForm (z t) (z t) = -(x 0)^2+
          (1+t)^2*((x 1)^2+(x 2)^2+(x 3)^2) := by
        rw [lorentzForm_apply]
        dsimp [z]
        ring
      _ = -(x 0)^2+(1+t)^2*(x 0)^2 := by rw [hsum]
      _ = (2*t+t^2)*(x 0)^2 := by ring
  have hpos (t : ℝ) (ht : 0 < t) : 0 < B (z t) (z t) := by
    have hL : 0 < lorentzForm (z t) (z t) := by
      rw [hz]
      exact mul_pos (by nlinarith [sq_nonneg t]) (sq_pos_of_ne_zero hx0)
    apply lt_of_not_ge
    intro hB
    exact (not_le_of_gt hL) ((hcone (z t)).mp hB)
  have hzc : Continuous z := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [z] <;> fun_prop
  have hc : Continuous (fun t : ℝ => B (z t) (z t)) :=
    (form_continuous B).comp (hzc.prodMk hzc)
  have hlim : Tendsto (fun t : ℝ => B (z t) (z t)) (𝓝[>] (0 : ℝ)) (𝓝 (B x x)) := by
    have hc0 : ContinuousAt (fun t : ℝ => B (z t) (z t)) 0 := hc.continuousAt
    simpa (config := {congrConsts := false}) only [hz0] using hc0.tendsto.mono_left nhdsWithin_le_nhds
  have hge : 0 ≤ B x x := by
    apply ge_of_tendsto hlim
    filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with t ht
    exact (hpos t ht).le
  exact le_antisymm hle hge

/-- Nonzero is forced by exact cone equality, independently of symmetry. -/
theorem form_ne_zero_of_closed_cone (B : Form)
    (hcone : ∀ x : Coord, B x x ≤ 0 ↔ lorentzForm x x ≤ 0) : B ≠ 0 := by
  intro hz
  have hh := (hcone ![0,1,0,0]).mp (by simp (config := {congrConsts := false}) [hz])
  rw [lorentzForm_apply] at hh
  change (-(0 : ℝ)*0+1*1+0*0+0*0 ≤ 0) at hh
  norm_num at hh

/-- The finite coefficient law. Nine null values are earned by the previous
continuity theorem. Six axial probes kill time-space cross terms and match
diagonals; three 3-4-5 null probes kill spatial cross terms. -/
theorem matrix_closed_cone_positive_scalar (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA0 : A ≠ 0) (hsym : ∀ i j, A i j = A j i)
    (hcone : ∀ x : Coord, Matrix.toBilin' A x x ≤ 0 ↔ lorentzForm x x ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ A = c • lorentzMatrix := by
  have hp01 := null_value_of_closed_cone (Matrix.toBilin' A) hcone ![1,1,0,0]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(1)*(1)+(0)*(0)+(0)*(0) = 0; norm_num) (by norm_num)
  have hm01 := null_value_of_closed_cone (Matrix.toBilin' A) hcone ![1,-1,0,0]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(-1)*(-1)+(0)*(0)+(0)*(0) = 0; norm_num) (by norm_num)
  have hp02 := null_value_of_closed_cone (Matrix.toBilin' A) hcone ![1,0,1,0]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(0)*(0)+(1)*(1)+(0)*(0) = 0; norm_num) (by norm_num)
  have hm02 := null_value_of_closed_cone (Matrix.toBilin' A) hcone ![1,0,-1,0]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(0)*(0)+(-1)*(-1)+(0)*(0) = 0; norm_num) (by norm_num)
  have hp03 := null_value_of_closed_cone (Matrix.toBilin' A) hcone ![1,0,0,1]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(0)*(0)+(0)*(0)+(1)*(1) = 0; norm_num) (by norm_num)
  have hm03 := null_value_of_closed_cone (Matrix.toBilin' A) hcone ![1,0,0,-1]
    (by rw [lorentzForm_apply]; change -(1 : ℝ)*1+(0)*(0)+(0)*(0)+(-1)*(-1) = 0; norm_num) (by norm_num)
  have h12 := null_value_of_closed_cone (Matrix.toBilin' A) hcone ![5,3,4,0]
    (by rw [lorentzForm_apply]; change -(5 : ℝ)*5+(3)*(3)+(4)*(4)+(0)*(0) = 0; norm_num) (by norm_num)
  have h13 := null_value_of_closed_cone (Matrix.toBilin' A) hcone ![5,3,0,4]
    (by rw [lorentzForm_apply]; change -(5 : ℝ)*5+(3)*(3)+(0)*(0)+(4)*(4) = 0; norm_num) (by norm_num)
  have h23 := null_value_of_closed_cone (Matrix.toBilin' A) hcone ![5,0,3,4]
    (by rw [lorentzForm_apply]; change -(5 : ℝ)*5+(0)*(0)+(3)*(3)+(4)*(4) = 0; norm_num) (by norm_num)
  have hs10 := hsym 1 0
  have hs20 := hsym 2 0
  have hs30 := hsym 3 0
  have hs21 := hsym 2 1
  have hs31 := hsym 3 1
  have hs32 := hsym 3 2
  have hlast : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  norm_num [Matrix.toBilin'_apply,Fin.sum_univ_succ,hlast,hs10,hs20,hs30,hs21,hs31,hs32]
    at hp01 hm01 hp02 hm02 hp03 hm03 h12 h13 h23
  have ha01 : A 0 1 = 0 := by linarith only [hp01,hm01]
  have ha02 : A 0 2 = 0 := by linarith only [hp02,hm02]
  have ha03 : A 0 3 = 0 := by linarith only [hp03,hm03]
  have hd00 : A 0 0 = -A 1 1 := by linarith only [hp01,hm01]
  have hd22 : A 2 2 = A 1 1 := by linarith only [hp01,hm01,hp02,hm02]
  have hd33 : A 3 3 = A 1 1 := by linarith only [hp01,hm01,hp03,hm03]
  have ha12 : A 1 2 = 0 := by linarith only [h12,ha01,ha02,hd00,hd22]
  have ha13 : A 1 3 = 0 := by linarith only [h13,ha01,ha03,hd00,hd33]
  have ha23 : A 2 3 = 0 := by linarith only [h23,ha02,ha03,hd00,hd22,hd33]
  have hc : 0 < A 1 1 := by
    have hh : 0 < Matrix.toBilin' A ![0,1,0,0] ![0,1,0,0] := by
      apply lt_of_not_ge
      intro hle
      have hh := (hcone ![0,1,0,0]).mp hle
      rw [lorentzForm_apply] at hh
      change (-(0 : ℝ)*0+1*1+0*0+0*0 ≤ 0) at hh
      norm_num at hh
    simpa (config := {congrConsts := false}) [Matrix.toBilin'_apply,Fin.sum_univ_succ] using hh
  refine ⟨A 1 1,hc,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := {congrConsts := false}) [lorentzMatrix,Matrix.diagonal_apply,Pi.smul_apply,smul_eq_mul,
      hs10,hs20,hs30,hs21,hs31,hs32,ha01,ha02,ha03,ha12,ha13,ha23,hd00,hd22,hd33]

/-- Full BILINEAR form identification, not only its determinant or diagonal.
The explicit nonzero hypothesis is retained; exact cone equality also earns it. -/
theorem closed_cone_positive_scalar (B : Form) (hB0 : B ≠ 0)
    (hsym : ∀ x y, B x y = B y x)
    (hcone : ∀ x : Coord, B x x ≤ 0 ↔ lorentzForm x x ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ B = c • lorentzForm := by
  have hA0 : LinearMap.BilinForm.toMatrix' B ≠ 0 := by
    intro hzero
    apply hB0
    apply LinearMap.BilinForm.toMatrix'.injective
    simpa (config := {congrConsts := false}) only [map_zero] using hzero
  have hAsym : ∀ i j, LinearMap.BilinForm.toMatrix' B i j =
      LinearMap.BilinForm.toMatrix' B j i := by
    intro i j
    simpa (config := {congrConsts := false}) only [LinearMap.BilinForm.toMatrix'_apply] using
      hsym (Pi.single i 1) (Pi.single j 1)
  have hAcone : ∀ x : Coord, Matrix.toBilin' (LinearMap.BilinForm.toMatrix' B) x x ≤ 0 ↔
      lorentzForm x x ≤ 0 := by simpa (config := {congrConsts := false}) only [Matrix.toBilin'_toMatrix'] using hcone
  obtain ⟨c,hc,hA⟩ := matrix_closed_cone_positive_scalar
    (LinearMap.BilinForm.toMatrix' B) hA0 hAsym hAcone
  refine ⟨c,hc,?_⟩
  apply LinearMap.BilinForm.toMatrix'.injective
  simpa (config := {congrConsts := false}) only [map_smul,lorentzForm,LinearMap.BilinForm.toMatrix'_toBilin'] using hA

/-- Independent determinant-density scale cancellation in dimension FOUR.
The reference matrix's nonzero determinant is essential and explicit. -/
theorem positive_scalar_eq_one_of_density
    (G : Matrix (Fin 4) (Fin 4) ℝ) (hG : G.det ≠ 0) (c : ℝ) (hc : 0 < c)
    (hvol : Real.sqrt |(c • G).det| = Real.sqrt |G.det|) : c = 1 := by
  have habs := (Real.sqrt_inj (abs_nonneg ((c • G).det)) (abs_nonneg G.det)).mp hvol
  have heq : c^4 * |G.det| = |G.det| := by
    simpa (config := {congrConsts := false}) only [Matrix.det_smul,Fintype.card_fin,abs_mul,
      abs_of_nonneg (pow_nonneg hc.le 4)] using habs
  have hD : |G.det| ≠ 0 := abs_ne_zero.mpr hG
  have hp : (c^4-1)*|G.det| = 0 := by nlinarith only [heq]
  have hc4 : c^4 = 1 := by
    have hh := (mul_eq_zero.mp hp).resolve_right hD
    linarith
  have hp2 : (c^2-1)*(c^2+1) = 0 := by nlinarith only [hc4]
  have hc2 : c^2-1 = 0 :=
    (mul_eq_zero.mp hp2).resolve_right (by nlinarith [sq_nonneg c])
  have hp1 : (c-1)*(c+1) = 0 := by nlinarith only [hc2]
  have hm : c-1 = 0 := (mul_eq_zero.mp hp1).resolve_right (by linarith)
  linarith

/-- Exact cone plus determinant-volume density fixes the FULL form. This is
a finite-dimensional conditional identification law, not a sampler decoder. -/
theorem closed_cone_and_density_identify (B : Form) (hB0 : B ≠ 0)
    (hsym : ∀ x y, B x y = B y x)
    (hcone : ∀ x : Coord, B x x ≤ 0 ↔ lorentzForm x x ≤ 0)
    (hvol : formDensity B = formDensity lorentzForm) : B = lorentzForm := by
  obtain ⟨c,hc,hB⟩ := closed_cone_positive_scalar B hB0 hsym hcone
  have hvol' : Real.sqrt |(c • lorentzMatrix).det| = Real.sqrt |lorentzMatrix.det| := by
    simpa (config := {congrConsts := false}) only [formDensity,hB,map_smul,lorentzForm,
      LinearMap.BilinForm.toMatrix'_toBilin'] using hvol
  have hc1 := positive_scalar_eq_one_of_density lorentzMatrix
    (by rw [lorentzMatrix_det]; norm_num) c hc hvol'
  simpa (config := {congrConsts := false}) only [hc1,one_smul] using hB

open C2GlobalSphere C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedMetric C2KerrAllChartLocalConnection
open C2KerrAttachedLorentzianSignature (globalFrame globalFrame_pairing)
open C2KerrNativeEulerCoordinates (coordinateVector)

variable (P : C2KerrCornerAttachment.Parameters)

/-- Genuine ACTUAL native-fiber transport. No frame continuity is needed:
only the accepted pointwise full metric pairing and its true linear inverse. -/
theorem native_closed_cone_positive_scalar (q : Attached P)
    (H : LinearMap.BilinForm ℝ (GlobalNative P q))
    (hsym : ∀ X Y, H X Y = H Y X)
    (hcone : ∀ X : GlobalNative P q, H X X ≤ 0 ↔ metric P q X X ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X Y, H X Y = c * metric P q X Y := by
  let e := globalFrame P q
  let B : Form := H.comp e.toLinearMap e.toLinearMap
  have hBc : ∀ x : Coord, B x x ≤ 0 ↔ lorentzForm x x ≤ 0 := by
    intro x
    change H (e x) (e x) ≤ 0 ↔ lorentzForm x x ≤ 0
    have hh := hcone (e x)
    simpa (config := {congrConsts := false}) only [e,globalFrame_pairing,lorentzForm_apply] using hh
  have hBs : ∀ x y, B x y = B y x := fun x y => hsym (e x) (e y)
  obtain ⟨c,hc,hB⟩ := closed_cone_positive_scalar B
    (form_ne_zero_of_closed_cone B hBc) hBs hBc
  refine ⟨c,hc,?_⟩
  intro X Y
  have heX : e (e.symm X) = X := e.apply_symm_apply X
  have heY : e (e.symm Y) = Y := e.apply_symm_apply Y
  have hh := congrArg (fun F : Form => F (e.symm X) (e.symm Y)) hB
  change H (e (e.symm X)) (e (e.symm Y)) = c * lorentzForm (e.symm X) (e.symm Y) at hh
  have hg := globalFrame_pairing P q (e.symm X) (e.symm Y)
  rw [heX,heY] at hh hg
  rw [lorentzForm_apply] at hh
  exact hh.trans (congrArg (fun t : ℝ => c*t) hg.symm)

/-- Candidate coefficients in the TRUE actual chart derivative basis.
This is an ordinary matrix definition, not a field assuming tensor return. -/
def nativeCoefficientMatrix (a : Piece) (p : Sphere) (u : Coord)
    (hu : u ∈ (allChart P a p).target)
    (H : LinearMap.BilinForm ℝ (GlobalNative P (allParameter P a p u))) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  H (allDerivativeEquiv P a p u hu (coordinateVector i))
    (allDerivativeEquiv P a p u hu (coordinateVector j))

/-- Actual native full metric identification at EVERY genuine chart point.
The volume hypothesis is precisely the accepted actual determinant density
in the TRUE chart basis, not a frame-normalized surrogate. Exact cone/density
applicability from a finite-family limit remains a separate original C2 debt. -/
theorem native_closed_cone_and_actual_density_identify
    (a : Piece) (p : Sphere) (u : Coord) (hu : u ∈ (allChart P a p).target)
    (H : LinearMap.BilinForm ℝ (GlobalNative P (allParameter P a p u)))
    (hsym : ∀ X Y, H X Y = H Y X)
    (hcone : ∀ X, H X X ≤ 0 ↔ metric P (allParameter P a p u) X X ≤ 0)
    (hvol : Real.sqrt |(nativeCoefficientMatrix P a p u hu H).det| =
      C2KerrNativeDensityTransport.density P a p u) :
    H = metricBilin P (allParameter P a p u) := by
  obtain ⟨c,hc,hpair⟩ := native_closed_cone_positive_scalar P (allParameter P a p u) H hsym hcone
  have hcoeff : nativeCoefficientMatrix P a p u hu H =
      c • C2KerrNativeDensityTransport.coefficientMatrix P a p u := by
    ext i j
    change H (allDerivativeEquiv P a p u hu (coordinateVector i))
      (allDerivativeEquiv P a p u hu (coordinateVector j)) =
        c * C2KerrNativeDensityTransport.coefficientMatrix P a p u i j
    rw [hpair,actual_entry_return P a p u hu i j]
    rfl
  have hvol' : Real.sqrt |(c • C2KerrNativeDensityTransport.coefficientMatrix P a p u).det| =
      Real.sqrt |(C2KerrNativeDensityTransport.coefficientMatrix P a p u).det| := by
    change Real.sqrt |(nativeCoefficientMatrix P a p u hu H).det| =
      Real.sqrt |(C2KerrNativeDensityTransport.coefficientMatrix P a p u).det| at hvol
    rw [hcoeff] at hvol
    exact hvol
  have hc1 := positive_scalar_eq_one_of_density
    (C2KerrNativeDensityTransport.coefficientMatrix P a p u)
    (C2KerrNativeDensityTransport.coefficientMatrix_det_ne_zero P a p u hu) c hc hvol'
  apply LinearMap.BilinForm.ext
  intro X Y
  simpa (config := {congrConsts := false}) only [hc1,one_mul] using hpair X Y

end SixBirdsQGGR.Continuum.C2ConeVolumeMetricRigidity
end
