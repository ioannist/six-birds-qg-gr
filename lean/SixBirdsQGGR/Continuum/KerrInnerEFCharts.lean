import SixBirdsQGGR.Continuum.KerrInnerBifurcation
import SixBirdsQGGR.Continuum.KerrRegularEF

/-! P5089 SOURCE ONLY, original V2.C2.FAMILY.
Actual sign-restricted INNER-collar EF chart homeomorphisms, two-sided
radial inverse, native analytic maps, and coordinate commuting returns.
Root owns all compiler/import/axiom qualification. No endpoint is a field.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter Module Topology
open scoped ContDiff Classical BigOperators Topology Manifold RealInnerProductSpace
namespace SixBirdsQGGR.Continuum.C2KerrInnerEFCharts
open C2GlobalSphere C2KerrVaidya C2KerrHorizonTransition C2KerrInnerBifurcation
open C2KerrHorizonTransition.Actual

abbrev Parameters := C2KerrInnerBifurcation.Parameters
variable (P : Parameters)

/-- The missing reverse inverse is earned from the SAME actual IFT. -/
theorem radius_left_eventually :
    ∀ᶠ r in 𝓝 (center P),radius P (radialF P r)=r := by
  simpa (config := {congrConsts := false}) only [radius] using HasStrictDerivAt.eventually_left_inverse
    (radialF_analytic_center P).hasStrictDerivAt (radialF_deriv_ne P)

theorem exists_radial_interval : ∃ δ : ℝ,0 < δ ∧ ∀ r : ℝ,|r-center P| < δ →
    radius P (radialF P r)=r ∧ 0 < r ∧ r < opposite P := by
  have hp : ∀ᶠ r in 𝓝 (center P),0 < r := Ioi_mem_nhds (radii_positive P).2
  have hi : ∀ᶠ r in 𝓝 (center P),r < opposite P := Iio_mem_nhds (radii_order P)
  rcases Metric.eventually_nhds_iff.mp ((radius_left_eventually P).and (hp.and hi)) with
    ⟨δ,hδ,hall⟩
  exact ⟨δ,hδ,fun r hr => hall (by simpa (config := {congrConsts := false}) only [Real.dist_eq] using hr)⟩

def radialSize : ℝ := Classical.choose (exists_radial_interval P)
theorem radialSize_positive : 0 < radialSize P :=
  (Classical.choose_spec (exists_radial_interval P)).1
def radialInterval : Set ℝ := {r | |r-center P| < radialSize P}
theorem radialInterval_open : IsOpen (radialInterval P) :=
  isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
theorem radialInterval_center : center P∈radialInterval P := by
  simpa (config := {congrConsts := false}) only [radialInterval,Set.mem_setOf_eq,sub_self,abs_zero] using radialSize_positive P
theorem radialInterval_return (r : ℝ) (hr : r∈radialInterval P) :
    radius P (radialF P r)=r ∧ 0 < r ∧ r < opposite P :=
  (Classical.choose_spec (exists_radial_interval P)).2 r hr

/-- Derived smaller inverse collar; its size is not an assumed field. -/
theorem exists_subcollar : ∃ η : ℝ,0 < η ∧ ∀ s : ℝ,|s| < η →
    |s| < collarSize P ∧ radius P s∈radialInterval P := by
  have h0 : radius P 0∈radialInterval P := by rw [radius_zero]; exact radialInterval_center P
  have hJ : ∀ᶠ s in 𝓝 (0:ℝ),radius P s∈radialInterval P :=
    (radius_analytic_zero P).continuousAt.preimage_mem_nhds
      ((radialInterval_open P).mem_nhds h0)
  have hc : ∀ᶠ s in 𝓝 (0:ℝ),|s| < collarSize P :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds
      (by simpa (config := {congrConsts := false}) only [Set.mem_setOf_eq,abs_zero] using collarSize_positive P)
  rcases Metric.eventually_nhds_iff.mp (hc.and hJ) with ⟨η,hη,hall⟩
  exact ⟨η,hη,fun s hs => hall (by simpa (config := {congrConsts := false}) only [Real.dist_eq,sub_zero] using hs)⟩

def subcollarSize : ℝ := Classical.choose (exists_subcollar P)
theorem subcollarSize_positive : 0 < subcollarSize P :=
  (Classical.choose_spec (exists_subcollar P)).1
theorem subcollar_spec (s : ℝ) (hs : |s| < subcollarSize P) :
    |s| < collarSize P ∧ radius P s∈radialInterval P :=
  (Classical.choose_spec (exists_subcollar P)).2 s hs

def subcollar : Set Space := {x | |productS x| < subcollarSize P}
theorem subcollar_open : IsOpen (subcollar P) := by
  have h0 : Continuous (fun x : Space => x.1 0) := (angleProj 0).continuous.comp continuous_fst
  have h1 : Continuous (fun x : Space => x.1 1) := (angleProj 1).continuous.comp continuous_fst
  exact isOpen_lt (h0.mul h1).neg.abs continuous_const
theorem subcollar_subset : subcollar P⊆collar P := fun x hx => (subcollar_spec P _ hx).1
theorem subcollar_radius (x : Space) (hx : x∈subcollar P) : rr P x∈radialInterval P :=
  (subcollar_spec P _ hx).2
theorem corner_in_subcollar (p : Sphere) : corner p∈subcollar P := by
  simpa (config := {congrConsts := false}) [subcollar,corner,productS,angles] using subcollarSize_positive P
theorem axisU_in_subcollar (V : ℝ) (p : Sphere) : (angles 0 V,p)∈subcollar P := by
  simpa (config := {congrConsts := false}) [subcollar,productS,angles] using subcollarSize_positive P
theorem axisV_in_subcollar (U : ℝ) (p : Sphere) : (angles U 0,p)∈subcollar P := by
  simpa (config := {congrConsts := false}) [subcollar,productS,angles] using subcollarSize_positive P

/-- The actual inner metric retains its negative c0 coefficient. -/
theorem c0_negative_subcollar (x : Space) (hx : x∈subcollar P) : c0 P (rr P x) x.2 < 0 :=
  c0_negative P _ (rr_positive P x (subcollar_subset P hx))
    (radius_collar P _ (subcollar_subset P hx)).2.1 x.2

def branchSign (positive : Bool) : ℝ := if positive then 1 else -1
theorem branchSign_square (positive : Bool) : (branchSign positive)^2=1 := by
  cases positive <;> norm_num [branchSign]
theorem branchSign_ne (positive : Bool) : branchSign positive≠0 := by
  cases positive <;> norm_num [branchSign]
theorem esign_square (incoming : Bool) : (esign incoming)^2=1 := by
  cases incoming <;> norm_num [esign]

def selectedExp (incoming positive : Bool) (t : ℝ) : ℝ :=
  branchSign positive*Real.exp (esign incoming*kappa P*t)
theorem selectedExp_ne (incoming positive : Bool) (t : ℝ) : selectedExp P incoming positive t≠0 :=
  mul_ne_zero (branchSign_ne positive) (ne_of_gt (Real.exp_pos _))
theorem selectedExp_sign (incoming positive : Bool) (t : ℝ) :
    0 < branchSign positive*selectedExp P incoming positive t := by
  cases positive <;> simpa (config := {congrConsts := false}) [branchSign,selectedExp] using Real.exp_pos (esign incoming*kappa P*t)
theorem log_selectedExp (incoming positive : Bool) (t : ℝ) :
    Real.log (selectedExp P incoming positive t)=esign incoming*kappa P*t := by
  cases positive <;> simp (config := {congrConsts := false}) [selectedExp,branchSign,Real.log_neg_eq_log,Real.log_exp]

/-- Selected coordinate is V for incoming and U for outgoing. -/
def nullPair (incoming : Bool) (selected other : ℝ) : E2 :=
  if incoming then angles other selected else angles selected other
@[simp] theorem ecoord_nullPair (incoming : Bool) (w z : ℝ) :
    ecoord incoming (nullPair incoming w z)=w := by cases incoming <;> rfl
theorem nullPair_product (incoming : Bool) (w z : ℝ) :
    sCoord (nullPair incoming w z)= -(w*z) := by
  cases incoming <;> simp (config := {congrConsts := false}) [nullPair,sCoord,angles] <;> ring

def inversePhase (incoming : Bool) (z : E2) : ℝ :=
  omega P*z 0+esign incoming*regularRotation P (z 1)
def inverseNull (incoming positive : Bool) (z : E2) : E2 :=
  let w := selectedExp P incoming positive (z 0)
  nullPair incoming w (-radialF P (z 1)/w)
def inverseEF (incoming positive : Bool) (y : Space) : Space :=
  (inverseNull P incoming positive y.1,sphereRotate (-inversePhase P incoming y.1) y.2)

def source (incoming positive : Bool) : Set Space :=
  {x | x∈subcollar P ∧ 0 < branchSign positive*ecoord incoming x.1}
def radialBand : Set ℝ :=
  {r | r∈radialInterval P ∧ |radialF P r| < subcollarSize P}
def target : Set Space := {y | y.1 1∈radialBand P}

theorem source_open (incoming positive : Bool) : IsOpen (source P incoming positive) := by
  have hc : Continuous (fun x : Space => ecoord incoming x.1) := by
    cases incoming <;> exact (angleProj _).continuous.comp continuous_fst
  exact (subcollar_open P).inter (isOpen_lt continuous_const (continuous_const.mul hc))
theorem source_overlap (incoming positive : Bool) (x : Space) (hx : x∈source P incoming positive) :
    x∈efOverlap P incoming := by
  refine ⟨subcollar_subset P hx.1,?_⟩
  intro he
  simpa (config := {congrConsts := false}) only [he,mul_zero,lt_self_iff_false] using hx.2

theorem radialF_analytic (r : ℝ) (hr : r < opposite P) : AnalyticAt ℝ (radialF P) r :=
  (analyticAt_id.sub analyticAt_const).mul (E_analytic P r hr)
theorem radialBand_open : IsOpen (radialBand P) := by
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  have hJ := (radialInterval_open P).mem_nhds hr.1
  have hF := (radialF_analytic P r (radialInterval_return P r hr.1).2.2).continuousAt
  have hb : {t : ℝ | |t| < subcollarSize P}∈𝓝 (radialF P r) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hr.2
  exact Filter.inter_mem hJ (hF.preimage_mem_nhds hb)
theorem target_open : IsOpen (target P) :=
  (radialBand_open P).preimage ((angleProj 1).continuous.comp continuous_fst)
theorem horizon_in_target (t : ℝ) (p : Sphere) : (angles t (center P),p)∈target P := by
  refine ⟨radialInterval_center P,?_⟩
  change |radialF P (center P)| < subcollarSize P
  simpa (config := {congrConsts := false}) only [radialF_center,abs_zero] using subcollarSize_positive P
theorem target_radius_positive (y : Space) (hy : y∈target P) : 0 < y.1 1 :=
  (radialInterval_return P _ hy.1).2.1
theorem target_radius_upper (y : Space) (hy : y∈target P) : y.1 1 < opposite P :=
  (radialInterval_return P _ hy.1).2.2
theorem target_regular (y : Space) (hy : y∈target P) : 0 < rhoSq P.a y := by
  change 0 < (y.1 1)^2+P.a^2*((y.2:E3) 2)^2
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (target_radius_positive P y hy))
    (mul_nonneg (sq_nonneg P.a) (sq_nonneg ((y.2:E3) 2)))

theorem inverse_sCoord (incoming positive : Bool) (z : E2) :
    sCoord (inverseNull P incoming positive z)=radialF P (z 1) := by
  rw [inverseNull,nullPair_product]
  field_simp [selectedExp_ne P incoming positive (z 0)]
  <;> ring
theorem inverse_time (incoming positive : Bool) (z : E2) :
    efTime P incoming (inverseNull P incoming positive z)=z 0 := by
  simp (config := {congrConsts := false}) only [efTime,inverseNull,ecoord_nullPair,log_selectedExp]
  have hk := kappa_ne_zero P
  cases incoming <;> simp (config := {congrConsts := false}) [esign,hk] <;> field_simp [hk] <;> ring
theorem inverse_radius (incoming positive : Bool) (y : Space) (hy : y∈target P) :
    rr P (inverseEF P incoming positive y)=y.1 1 := by
  change radius P (sCoord (inverseNull P incoming positive y.1))=y.1 1
  rw [inverse_sCoord]
  exact (radialInterval_return P _ hy.1).1
theorem inverse_phase (incoming positive : Bool) (y : Space) (hy : y∈target P) :
    efPhase P incoming (inverseNull P incoming positive y.1)=inversePhase P incoming y.1 := by
  unfold efPhase inversePhase
  rw [inverse_time]
  have hr : efRadius P (inverseNull P incoming positive y.1)=y.1 1 :=
    inverse_radius P incoming positive y hy
  rw [hr]

theorem inverse_mem_source (incoming positive : Bool) (y : Space) (hy : y∈target P) :
    inverseEF P incoming positive y∈source P incoming positive := by
  refine ⟨?_,?_⟩
  · change |sCoord (inverseNull P incoming positive y.1)| < subcollarSize P
    rw [inverse_sCoord]
    exact hy.2
  · change 0 < branchSign positive*ecoord incoming (inverseNull P incoming positive y.1)
    simp (config := {congrConsts := false}) only [inverseNull,ecoord_nullPair]
    exact selectedExp_sign P incoming positive _

theorem ef_mem_target (incoming positive : Bool) (x : Space) (hx : x∈source P incoming positive) :
    efPoint P incoming x∈target P := by
  change rr P x∈radialInterval P ∧ |radialF P (rr P x)| < subcollarSize P
  refine ⟨subcollar_radius P x hx.1,?_⟩
  change |radialF P (radius P (productS x))| < subcollarSize P
  rw [(radius_collar P _ (subcollar_subset P hx.1)).1]
  exact hx.1

theorem ef_inverseEF (incoming positive : Bool) (y : Space) (hy : y∈target P) :
    efPoint P incoming (inverseEF P incoming positive y)=y := by
  apply Prod.ext
  · ext i
    fin_cases i
    · exact inverse_time P incoming positive y.1
    · exact inverse_radius P incoming positive y hy
  · change sphereRotate (efPhase P incoming (inverseNull P incoming positive y.1))
      (sphereRotate (-inversePhase P incoming y.1) y.2)=y.2
    rw [inverse_phase P incoming positive y hy,sphereRotate_comp,add_neg_cancel,sphereRotate_zero]

theorem selectedExp_efTime (incoming positive : Bool) (z : E2)
    (hz : 0 < branchSign positive*ecoord incoming z) :
    selectedExp P incoming positive (efTime P incoming z)=ecoord incoming z := by
  have hn : ecoord incoming z≠0 := by intro h; simpa (config := {congrConsts := false}) [h] using hz
  have hk := kappa_ne_zero P
  have he : esign incoming*kappa P*efTime P incoming z=Real.log (ecoord incoming z) := by
    unfold efTime
    cases incoming <;> simp (config := {congrConsts := false}) [esign] <;> field_simp [hk] <;> ring
  rw [selectedExp,he,Real.exp_log_eq_abs hn]
  cases positive
  · have hneg : ecoord incoming z < 0 := by simpa (config := {congrConsts := false}) [branchSign] using hz
    simp (config := {congrConsts := false}) [branchSign,abs_of_neg hneg]
  · have hpos : 0 < ecoord incoming z := by simpa (config := {congrConsts := false}) [branchSign] using hz
    simp (config := {congrConsts := false}) [branchSign,abs_of_pos hpos]

theorem inverseEF_ef (incoming positive : Bool) (x : Space) (hx : x∈source P incoming positive) :
    inverseEF P incoming positive (efPoint P incoming x)=x := by
  have hw := (source_overlap P incoming positive x hx).2
  have hF : radialF P (rr P x)= -(x.1 0*x.1 1) :=
    radial_relation P x (subcollar_subset P hx.1)
  have he := selectedExp_efTime P incoming positive x.1 hx.2
  have hphase : inversePhase P incoming (efPoint P incoming x).1=efPhase P incoming x.1 := rfl
  apply Prod.ext
  · change inverseNull P incoming positive (angles (efTime P incoming x.1) (rr P x))=x.1
    unfold inverseNull
    simp (config := {congrConsts := false}) only [angles,Matrix.cons_val_zero,Matrix.cons_val_one,he,hF]
    cases incoming
    all_goals
      ext j; fin_cases j <;>
        simp (config := {congrConsts := false}) [nullPair,ecoord,angles] at * <;> field_simp [hw] <;> ring
  · change sphereRotate (-inversePhase P incoming (efPoint P incoming x).1)
      (sphereRotate (efPhase P incoming x.1) x.2)=x.2
    rw [hphase,sphereRotate_comp,neg_add_cancel,sphereRotate_zero]

/-! Analytic native regularity is earned using the actual sphere action.
This is the same ambient-restriction proof as the accepted smooth action,
at order omega; the sphere inclusion/restriction APIs allow that order. -/

theorem rotationAmbient_analytic : ContDiff ℝ ω rotationAmbient := by
  have hθ : ContDiff ℝ ω (fun z : ℝ × E3 => z.1) := contDiff_fst
  have hp (i : Fin 3) : ContDiff ℝ ω (fun z : ℝ × E3 => z.2 i) :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 3 => ℝ) i).contDiff.comp contDiff_snd
  unfold rotationAmbient rotate vec3
  apply C2GlobalSphere.toE3.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (hθ.cos.mul (hp 0)).sub (hθ.sin.mul (hp 1))
  · exact (hθ.sin.mul (hp 0)).add (hθ.cos.mul (hp 1))
  · exact hp 2

theorem sphereAction_analytic : ContMDiff ActionModel (𝓡 2) ω sphereAction := by
  have hcoe : ContMDiff (𝓡 2) 𝓘(ℝ,E3) ω (fun p : Sphere => (p:E3)) := contMDiff_coe_sphere
  have hp : ContMDiff ActionModel 𝓘(ℝ,E3) ω
      (fun z : ℝ × Sphere => (z.2:E3)) :=
    hcoe.comp (f := fun z : ℝ × Sphere => z.2) contMDiff_snd
  have hpair : ContMDiff ActionModel 𝓘(ℝ,ℝ × E3) ω
      (fun z : ℝ × Sphere => (z.1,(z.2:E3))) := contMDiff_fst.prodMk_space hp
  have hrot : ContMDiff 𝓘(ℝ,ℝ × E3) 𝓘(ℝ,E3) ω rotationAmbient :=
    rotationAmbient_analytic.contMDiff
  have ha : ContMDiff ActionModel 𝓘(ℝ,E3) ω
      (fun z : ℝ × Sphere => rotate z.1 (z.2:E3)) :=
    hrot.comp (f := fun z : ℝ × Sphere => (z.1,(z.2:E3))) hpair
  exact ha.codRestrict_sphere (n:=2) (fun z => (sphereRotate z.1 z.2).property)

theorem inverseNull_contDiffAt (n : WithTop ℕ∞) (incoming positive : Bool)
    (z : E2) (hr : z 1 < opposite P) : ContDiffAt ℝ n (inverseNull P incoming positive) z := by
  have ht : ContDiffAt ℝ n (fun y : E2 => y 0) z := (angleProj 0).contDiff.contDiffAt
  have hr' : ContDiffAt ℝ n (fun y : E2 => y 1) z := (angleProj 1).contDiff.contDiffAt
  have hw : ContDiffAt ℝ n (fun y : E2 => selectedExp P incoming positive (y 0)) z := by
    exact contDiffAt_const.mul ((contDiffAt_const.mul ht).exp)
  have hfbase : ContDiffAt ℝ n (radialF P) (z 1) :=
    (radialF_analytic P (z 1) hr).contDiffAt
  have hf : ContDiffAt ℝ n (fun y : E2 => radialF P (y 1)) z :=
    ContDiffAt.fun_comp (f := fun y : E2 => y 1) (g := radialF P) z hfbase hr'
  have hq : ContDiffAt ℝ n (fun y : E2 =>
      -radialF P (y 1)/selectedExp P incoming positive (y 0)) z :=
    hf.neg.div hw (selectedExp_ne P incoming positive (z 0))
  cases incoming
  all_goals
    unfold inverseNull nullPair
    simp (config := {congrConsts := false}) only [Bool.false_eq_true,ite_false,ite_true]
    apply toE2.contDiff.contDiffAt.comp z
    apply contDiffAt_pi.mpr
    intro i; fin_cases i <;> assumption

theorem inversePhase_contDiffAt (n : WithTop ℕ∞) (incoming : Bool) (z : E2)
    (hr : z 1 < opposite P) : ContDiffAt ℝ n (inversePhase P incoming) z := by
  have ht : ContDiffAt ℝ n (fun y : E2 => y 0) z := (angleProj 0).contDiff.contDiffAt
  have hr' : ContDiffAt ℝ n (fun y : E2 => y 1) z := (angleProj 1).contDiff.contDiffAt
  have hrot : ContDiffAt ℝ n (regularRotation P) (z 1) :=
    (regularRotation_analytic P (z 1) hr).contDiffAt
  exact (contDiffAt_const.mul ht).add (contDiffAt_const.mul (ContDiffAt.fun_comp (f := fun y : E2 => y 1) (g := regularRotation P) z hrot hr'))

theorem inverseEF_contMDiffAt (n : WithTop ℕ∞) (incoming positive : Bool)
    (y : Space) (hy : y∈target P) :
    ContMDiffAt ProductModel ProductModel n (inverseEF P incoming positive) y := by
  have hr := (radialInterval_return P _ hy.1).2.2
  have hn : ContMDiffAt ProductModel 𝓘(ℝ,E2) n
      (fun z : Space => inverseNull P incoming positive z.1) y :=
    (inverseNull_contDiffAt P n incoming positive y.1 hr).contMDiffAt.comp
      (f := fun z : Space => z.1) y contMDiff_fst.contMDiffAt
  have hp : ContMDiffAt ProductModel 𝓘(ℝ,ℝ) n
      (fun z : Space => -inversePhase P incoming z.1) y :=
    ((inversePhase_contDiffAt P n incoming y.1 hr).neg).contMDiffAt.comp
      (f := fun z : Space => z.1) y contMDiff_fst.contMDiffAt
  have ha : ContMDiffAt ProductModel (𝓡 2) n
      (fun z : Space => sphereAction (-inversePhase P incoming z.1,z.2)) y :=
    (sphereAction_analytic.of_le le_top).contMDiffAt.comp
      (f := fun z : Space => (-inversePhase P incoming z.1,z.2)) y
      (hp.prodMk contMDiff_snd.contMDiffAt)
  exact hn.prodMk ha

theorem efTime_sign_analytic (incoming positive : Bool) (z : E2)
    (hz : 0 < branchSign positive*ecoord incoming z) :
    AnalyticAt ℝ (efTime P incoming) z := by
  have hc : AnalyticAt ℝ (ecoord incoming) z := by
    cases incoming <;> exact (angleProj _).analyticAt z
  have he : efTime P incoming=(fun y : E2 =>
      esign incoming/kappa P*Real.log (branchSign positive*ecoord incoming y)) := by
    funext y
    cases positive <;> simp (config := {congrConsts := false}) [branchSign,efTime,Real.log_neg_eq_log]
  rw [he]
  have hb : AnalyticAt ℝ (fun y : E2 => branchSign positive*ecoord incoming y) z :=
    analyticAt_const.mul hc
  have hk : AnalyticAt ℝ (fun _ : E2 => esign incoming/kappa P) z := analyticAt_const
  have hl : AnalyticAt ℝ (fun y : E2 => Real.log (branchSign positive*ecoord incoming y)) z :=
    AnalyticAt.comp' (g := Real.log) (f := fun y : E2 => branchSign positive*ecoord incoming y)
      (x := z) (analyticAt_log hz) hb
  exact hk.mul hl

theorem efPoint_contMDiffAt (n : WithTop ℕ∞) (incoming positive : Bool)
    (x : Space) (hx : x∈source P incoming positive) :
    ContMDiffAt ProductModel ProductModel n (efPoint P incoming) x := by
  have hs : |sCoord x.1| < collarSize P := (source_overlap P incoming positive x hx).1
  have ht : ContDiffAt ℝ n (efTime P incoming) x.1 :=
    (efTime_sign_analytic P incoming positive x.1 hx.2).contDiffAt
  have hr : ContDiffAt ℝ n (efRadius P) x.1 := (efRadius_analytic P x.1 hs).contDiffAt
  have hrot : ContDiffAt ℝ n (regularRotation P) (efRadius P x.1) :=
    (regularRotation_analytic P (efRadius P x.1) (radius_collar P _ hs).2.1).contDiffAt
  have hphase : ContDiffAt ℝ n (efPhase P incoming) x.1 :=
    (contDiffAt_const.mul ht).add (contDiffAt_const.mul (ContDiffAt.fun_comp (f := efRadius P) (g := regularRotation P) x.1 hrot hr))
  have hv : ContDiffAt ℝ n (fun z : E2 => angles (efTime P incoming z) (efRadius P z)) x.1 := by
    apply toE2.contDiff.contDiffAt.comp x.1
    apply contDiffAt_pi.mpr
    intro i; fin_cases i <;> assumption
  have hvm : ContMDiffAt ProductModel 𝓘(ℝ,E2) n
      (fun y : Space => angles (efTime P incoming y.1) (efRadius P y.1)) x :=
    hv.contMDiffAt.comp (f := fun y : Space => y.1) x contMDiff_fst.contMDiffAt
  have hpm : ContMDiffAt ProductModel 𝓘(ℝ,ℝ) n
      (fun y : Space => efPhase P incoming y.1) x :=
    hphase.contMDiffAt.comp (f := fun y : Space => y.1) x contMDiff_fst.contMDiffAt
  have ha : ContMDiffAt ProductModel (𝓡 2) n
      (fun y : Space => sphereAction (efPhase P incoming y.1,y.2)) x :=
    (sphereAction_analytic.of_le le_top).contMDiffAt.comp
      (f := fun y : Space => (efPhase P incoming y.1,y.2)) x
      (hpm.prodMk contMDiff_snd.contMDiffAt)
  exact hvm.prodMk ha

theorem efPoint_contMDiffOn (n : WithTop ℕ∞) (incoming positive : Bool) :
    ContMDiffOn ProductModel ProductModel n (efPoint P incoming) (source P incoming positive) :=
  fun x hx => (efPoint_contMDiffAt P n incoming positive x hx).contMDiffWithinAt

theorem inverseEF_contMDiffOn (n : WithTop ℕ∞) (incoming positive : Bool) :
    ContMDiffOn ProductModel ProductModel n (inverseEF P incoming positive) (target P) :=
  fun y hy => (inverseEF_contMDiffAt P n incoming positive y hy).contMDiffWithinAt

/-- Actual open partial homeomorphism. Every structural property refers
to the explicit maps and is supplied by a proof above. -/
def efChart (incoming positive : Bool) : OpenPartialHomeomorph Space Space where
  toFun := efPoint P incoming
  invFun := inverseEF P incoming positive
  source := source P incoming positive
  target := target P
  map_source' := fun x hx => ef_mem_target P incoming positive x hx
  map_target' := fun y hy => inverse_mem_source P incoming positive y hy
  left_inv' := fun x hx => inverseEF_ef P incoming positive x hx
  right_inv' := fun y hy => ef_inverseEF P incoming positive y hy
  open_source := source_open P incoming positive
  open_target := target_open P
  continuousOn_toFun := fun x hx =>
    (efPoint_contMDiffAt P ∞ incoming positive x hx).continuousAt.continuousWithinAt
  continuousOn_invFun := fun y hy =>
    (inverseEF_contMDiffAt P ∞ incoming positive y hy).continuousAt.continuousWithinAt

theorem source_cover (x : Space) :
    (∃ incoming positive : Bool,x∈source P incoming positive) ↔
      x∈subcollar P ∧ ¬(x.1 0=0 ∧ x.1 1=0) := by
  constructor
  · rintro ⟨i,s,hx⟩
    refine ⟨hx.1,?_⟩
    rintro ⟨hU,hV⟩
    have he : ecoord i x.1=0 := by cases i <;> simp (config := {congrConsts := false}) [ecoord,hU,hV]
    simpa (config := {congrConsts := false}) only [he,mul_zero,lt_self_iff_false] using hx.2
  · rintro ⟨hx,hn⟩
    by_cases hV : x.1 1=0
    · have hU : x.1 0≠0 := fun h => hn ⟨h,hV⟩
      rcases lt_or_gt_of_ne hU with h | h
      · exact ⟨false,false,hx,by simpa (config := {congrConsts := false}) [branchSign,ecoord] using h⟩
      · exact ⟨false,true,hx,by simpa (config := {congrConsts := false}) [branchSign,ecoord] using h⟩
    · rcases lt_or_gt_of_ne hV with h | h
      · exact ⟨true,false,hx,by simpa (config := {congrConsts := false}) [branchSign,ecoord] using h⟩
      · exact ⟨true,true,hx,by simpa (config := {congrConsts := false}) [branchSign,ecoord] using h⟩

/-- Native C-infinity pullback reused unchanged on each sign patch. -/
theorem efChart_native_metric_return (incoming positive : Bool) (x : Space)
    (hx : x∈source P incoming positive) (X Y : TangentSpace ProductModel x) :
    signedKerr (esign incoming) P.M P.a (efPoint P incoming x)
      (actualProductTangentEquiv (efPoint P incoming x)
        (mfderiv ProductModel ProductModel (efPoint P incoming) x X))
      (actualProductTangentEquiv (efPoint P incoming x)
        (mfderiv ProductModel ProductModel (efPoint P incoming) x Y))=
      metric P x (actualProductTangentEquiv x X) (actualProductTangentEquiv x Y) :=
  efPoint_native_metric_return P incoming x (source_overlap P incoming positive x hx) X Y

theorem ef_inverse_native_derivative (incoming positive : Bool) (y : Space)
    (hy : y∈target P) (X : TangentSpace ProductModel y) :
    mfderiv ProductModel ProductModel (efPoint P incoming) (inverseEF P incoming positive y)
      (mfderiv ProductModel ProductModel (inverseEF P incoming positive) y X)=X := by
  have hs := inverse_mem_source P incoming positive y hy
  have hf := (efPoint_contMDiffAt P ∞ incoming positive _ hs).mdifferentiableAt (by simp)
  have hg := (inverseEF_contMDiffAt P ∞ incoming positive y hy).mdifferentiableAt (by simp)
  have he : (efPoint P incoming ∘ inverseEF P incoming positive)=ᶠ[𝓝 y] id := by
    filter_upwards [(target_open P).mem_nhds hy] with z hz
    exact ef_inverseEF P incoming positive z hz
  rw [←mfderiv_comp_apply y hf hg,he.mfderiv_eq,mfderiv_id]
  rfl

theorem inverseEF_native_metric_return (incoming positive : Bool) (y : Space)
    (hy : y∈target P) (X Y : TangentSpace ProductModel y) :
    metric P (inverseEF P incoming positive y)
      (actualProductTangentEquiv (inverseEF P incoming positive y)
        (mfderiv ProductModel ProductModel (inverseEF P incoming positive) y X))
      (actualProductTangentEquiv (inverseEF P incoming positive y)
        (mfderiv ProductModel ProductModel (inverseEF P incoming positive) y Y))=
      signedKerr (esign incoming) P.M P.a y
        (actualProductTangentEquiv y X) (actualProductTangentEquiv y Y) := by
  have h := efChart_native_metric_return P incoming positive _
    (inverse_mem_source P incoming positive y hy)
    (mfderiv ProductModel ProductModel (inverseEF P incoming positive) y X)
    (mfderiv ProductModel ProductModel (inverseEF P incoming positive) y Y)
  rw [ef_inverse_native_derivative P incoming positive y hy X,
    ef_inverse_native_derivative P incoming positive y hy Y,
    ef_inverseEF P incoming positive y hy] at h
  exact h.symm

/-! Exact unscaled radial/rotation primitives. There are no undetermined
additive integration constants in these coordinate return identities. -/

theorem center_log_coefficient :
    2*kappa P*(2*P.M*center P/gap P.M P.a)= -1 := by
  have hd : opposite P-center P≠0 := ne_of_gt (sub_pos.mpr (radii_order P))
  have hM := ne_of_gt P.hM
  have hh := ne_of_gt (radii_positive P).2
  unfold kappa
  rw [center_R]
  change 2*((center P-opposite P)/(2*(2*P.M*center P)))*
    (2*P.M*center P/(opposite P-center P))= -1
  field_simp [hd,hM,hh]
  <;> ring

theorem opposite_log_coefficient :
    2*kappa P*(2*P.M*opposite P/gap P.M P.a)= -(opposite P/center P) := by
  have hd : opposite P-center P≠0 := ne_of_gt (sub_pos.mpr (radii_order P))
  have hM := ne_of_gt P.hM
  have hh := ne_of_gt (radii_positive P).2
  unfold kappa
  rw [center_R]
  change 2*((center P-opposite P)/(2*(2*P.M*center P)))*
    (2*P.M*opposite P/(opposite P-center P))= -(opposite P/center P)
  field_simp [hd,hM,hh]
  <;> ring

theorem opposite_log_flip (r : ℝ) : Real.log (opposite P-r)=Real.log (r-opposite P) := by
  rw [show opposite P-r= -(r-opposite P) by ring,Real.log_neg_eq_log]

theorem log_radialF_tortoise (r : ℝ) (hr : r≠center P) :
    Real.log (radialF P r)=2*kappa P*tortoise P.M P.a r := by
  rw [radialF,Real.log_mul (sub_ne_zero.mpr hr) (ne_of_gt (E_positive P r)),E,Real.log_exp,
    opposite_log_flip]
  change Real.log (r-center P)+(2*kappa P*r-opposite P/center P*Real.log (r-opposite P))=
    2*kappa P*(r+(2*P.M*opposite P/gap P.M P.a)*Real.log (r-opposite P)-
      (2*P.M*center P/gap P.M P.a)*Real.log (r-center P))
  linear_combination -(Real.log (r-opposite P))*(opposite_log_coefficient P)+
    (Real.log (r-center P))*(center_log_coefficient P)

theorem regularRotation_split (r : ℝ) :
    regularRotation P r=azimuth P.M P.a r-omega P*tortoise P.M P.a r := by
  have hd : opposite P-center P≠0 := ne_of_gt (sub_pos.mpr (radii_order P))
  have hh := ne_of_gt (radii_positive P).2
  have hs : 2*P.M=opposite P+center P := (root_sum P.M P.a).symm
  have hs0 : opposite P+center P≠0 :=
    ne_of_gt (add_pos (radii_positive P).1 (radii_positive P).2)
  unfold regularRotation omega
  simp_rw (config := {congrConsts := false}) [center_R]
  change -(P.a/(2*P.M*center P))*r-
      2*P.M*(P.a/(2*P.M*center P))*Real.log (opposite P-r)=
    (P.a/(opposite P-center P))*(Real.log (r-opposite P)-Real.log (r-center P))-
      (P.a/(2*P.M*center P))*(r+
        (2*P.M*opposite P/(opposite P-center P))*Real.log (r-opposite P)-
        (2*P.M*center P/(opposite P-center P))*Real.log (r-center P))
  rw [opposite_log_flip]
  simp_rw (config := {congrConsts := false}) [hs]
  field_simp [hd,hh,hs0]
  <;> ring

theorem rr_ne_center_of_nonzero (x : Space) (hx : x∈subcollar P)
    (hU : x.1 0≠0) (hV : x.1 1≠0) : rr P x≠center P := by
  have hF : radialF P (rr P x)= -(x.1 0*x.1 1) :=
    radial_relation P x (subcollar_subset P hx)
  have hn : radialF P (rr P x)≠0 := by rw [hF]; exact neg_ne_zero.mpr (mul_ne_zero hU hV)
  intro he
  rw [he,radialF_center] at hn
  exact hn rfl

/-- Nonzero U,V land on the actual punctured EF transition domain,
not only on a total extension of its formula. -/
theorem rr_delta_ne (x : Space) (hx : x∈subcollar P)
    (hU : x.1 0≠0) (hV : x.1 1≠0) : Delta P.M P.a (rr P x)≠0 := by
  have hu : rr P x < opposite P := (radius_collar P _ (subcollar_subset P hx)).2.1
  rw [Delta_factor P.M P.a _ P.hsub]
  change (rr P x-opposite P)*(rr P x-center P)≠0
  exact mul_ne_zero
    (sub_ne_zero.mpr (ne_of_lt hu))
    (sub_ne_zero.mpr (rr_ne_center_of_nonzero P x hx hU hV))

theorem efPoint_mem_transition_overlap (incoming : Bool) (x : Space) (hx : x∈subcollar P)
    (hU : x.1 0≠0) (hV : x.1 1≠0) :
    efPoint P incoming x∈C2KerrHorizonTransition.overlap P.M P.a :=
  ⟨rr_positive P x (subcollar_subset P hx),rr_delta_ne P x hx hU hV⟩

theorem efTime_difference (x : Space) (hx : x∈subcollar P)
    (hU : x.1 0≠0) (hV : x.1 1≠0) :
    efTime P true x.1-efTime P false x.1=2*tortoise P.M P.a (rr P x) := by
  have hF : radialF P (rr P x)= -(x.1 0*x.1 1) :=
    radial_relation P x (subcollar_subset P hx)
  have hlog : Real.log (radialF P (rr P x))=Real.log (x.1 0)+Real.log (x.1 1) := by
    rw [hF,Real.log_neg_eq_log,Real.log_mul hU hV]
  have ht := log_radialF_tortoise P (rr P x) (rr_ne_center_of_nonzero P x hx hU hV)
  rw [hlog] at ht
  have hk := kappa_ne_zero P
  change 1/kappa P*Real.log (x.1 1)-(-1)/kappa P*Real.log (x.1 0)=
    2*tortoise P.M P.a (rr P x)
  field_simp [hk]
  nlinarith [ht]

theorem efPhase_difference (x : Space) (hx : x∈subcollar P)
    (hU : x.1 0≠0) (hV : x.1 1≠0) :
    efPhase P true x.1-efPhase P false x.1=2*azimuth P.M P.a (rr P x) := by
  change (omega P*efTime P true x.1+1*regularRotation P (rr P x))-
    (omega P*efTime P false x.1+(-1)*regularRotation P (rr P x))=
      2*azimuth P.M P.a (rr P x)
  simp (config := {congrConsts := false}) only [one_mul,neg_one_mul]
  linear_combination (omega P)*(efTime_difference P x hx hU hV)+
    2*(regularRotation_split P (rr P x))

/-- Actual coordinate commutation, stronger than equal metric pullbacks. -/
theorem ef_coordinate_commuting (x : Space) (hx : x∈subcollar P)
    (hU : x.1 0≠0) (hV : x.1 1≠0) :
    C2KerrHorizonTransition.transition 1 P.M P.a (efPoint P false x)=efPoint P true x := by
  apply Prod.ext
  · ext i
    fin_cases i
    · change efTime P false x.1+1*2*tortoise P.M P.a (rr P x)=efTime P true x.1
      nlinarith [efTime_difference P x hx hU hV]
    · rfl
  · change sphereRotate (1*2*azimuth P.M P.a (rr P x))
      (sphereRotate (efPhase P false x.1) x.2)=sphereRotate (efPhase P true x.1) x.2
    rw [sphereRotate_comp]
    congr 1
    nlinarith [efPhase_difference P x hx hU hV]

theorem ef_coordinate_commuting_inverse (x : Space) (hx : x∈subcollar P)
    (hU : x.1 0≠0) (hV : x.1 1≠0) :
    C2KerrHorizonTransition.transition (-1) P.M P.a (efPoint P true x)=efPoint P false x := by
  rw [←ef_coordinate_commuting P x hx hU hV]
  exact transition_inverse 1 P.M P.a (efPoint P false x)

/-- The overlap coordinate map between the independently defined EF
charts is exactly the accepted Kerr transition, with no added constant. -/
theorem outgoing_to_incoming_overlap (positiveU : Bool) (y : Space)
    (hy : y∈target P) (hF : radialF P (y.1 1)≠0) :
    efPoint P true (inverseEF P false positiveU y)=C2KerrHorizonTransition.transition 1 P.M P.a y := by
  let x := inverseEF P false positiveU y
  have hs := inverse_mem_source P false positiveU y hy
  have hp : x.1 0*x.1 1≠0 := by
    have he : -(x.1 0*x.1 1)=radialF P (y.1 1) := inverse_sCoord P false positiveU y.1
    intro hh
    apply hF
    rw [hh,neg_zero] at he
    exact he.symm
  have hc := ef_coordinate_commuting P x hs.1 (mul_ne_zero_iff.mp hp).1 (mul_ne_zero_iff.mp hp).2
  rw [ef_inverseEF P false positiveU y hy] at hc
  exact hc.symm

theorem incoming_to_outgoing_overlap (positiveV : Bool) (y : Space)
    (hy : y∈target P) (hF : radialF P (y.1 1)≠0) :
    efPoint P false (inverseEF P true positiveV y)=C2KerrHorizonTransition.transition (-1) P.M P.a y := by
  let x := inverseEF P true positiveV y
  have hs := inverse_mem_source P true positiveV y hy
  have hp : x.1 0*x.1 1≠0 := by
    have he : -(x.1 0*x.1 1)=radialF P (y.1 1) := inverse_sCoord P true positiveV y.1
    intro hh
    apply hF
    rw [hh,neg_zero] at he
    exact he.symm
  have hc := ef_coordinate_commuting_inverse P x hs.1
    (mul_ne_zero_iff.mp hp).1 (mul_ne_zero_iff.mp hp).2
  rw [ef_inverseEF P true positiveV y hy] at hc
  exact hc.symm

theorem source_opposite_signs_disjoint (incoming : Bool) :
    Disjoint (source P incoming true) (source P incoming false) := by
  apply Set.disjoint_left.mpr
  intro x hp hm
  have hp' : 0 < ecoord incoming x.1 := by simpa (config := {congrConsts := false}) [branchSign] using hp.2
  have hm' : ecoord incoming x.1 < 0 := by simpa (config := {congrConsts := false}) [branchSign] using hm.2
  linarith

/-! Actual INNER radial sectors and the accepted four-edge label dictionary.
Same null signs now give region III, and opposite signs give region II. -/

theorem radial_sector_dictionary (x : Space) (hx : x∈subcollar P) :
    (0 < x.1 0*x.1 1 ↔ 0 < rr P x ∧ rr P x < center P) ∧
      (x.1 0*x.1 1 < 0 ↔ center P < rr P x ∧ rr P x < opposite P) := by
  have hr : 0 < rr P x := rr_positive P x (subcollar_subset P hx)
  have hu : rr P x < opposite P := (radius_collar P _ (subcollar_subset P hx)).2.1
  have he := E_positive P (rr P x)
  have hf := radial_relation P x (subcollar_subset P hx)
  constructor
  · constructor
    · intro hp
      refine ⟨hr,?_⟩
      have hm : (rr P x-center P)*E P (rr P x) < 0*E P (rr P x) := by nlinarith [hf]
      have := (mul_lt_mul_iff_left₀ he).mp hm
      linarith
    · rintro ⟨_,hlt⟩
      have hm := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) he
      nlinarith [hf]
  · constructor
    · intro hp
      refine ⟨?_,hu⟩
      have hm : 0*E P (rr P x) < (rr P x-center P)*E P (rr P x) := by nlinarith [hf]
      have := (mul_lt_mul_iff_left₀ he).mp hm
      linarith
    · rintro ⟨hlt,_⟩
      have hm := mul_pos (sub_pos.mpr hlt) he
      nlinarith [hf]

abbrev Chart := C2CarterRegularEF.Patches.Chart
def inLabel (k : ℤ) (positiveV : Bool) : Chart :=
  if positiveV then (true,(k,false)) else (true,(k-1,true))
def outLabel (k : ℤ) (positiveU : Bool) : Chart :=
  if positiveU then (false,(k-1,true)) else (false,(k,false))

theorem sign_sector_dictionary (k : ℤ) (positiveU positiveV : Bool) (x : Space)
    (hU : x∈source P false positiveU) (hV : x∈source P true positiveV) :
    if positiveU=positiveV then
      (0 < rr P x ∧ rr P x < center P) ∧
        C2CarterRegularEF.Patches.other .inner (inLabel k positiveV)=outLabel k positiveU
    else
      (center P < rr P x ∧ rr P x < opposite P) ∧
        C2CarterRegularEF.Patches.other .middle (inLabel k positiveV)=outLabel k positiveU := by
  have hp := mul_pos hU.2 hV.2
  have hd := radial_sector_dictionary P x hU.1
  have he := C2CarterRegularEF.Patches.inner_four_edges k
  cases positiveU <;> cases positiveV
  · exact ⟨hd.1.mp (by simpa (config := {congrConsts := false}) [branchSign,ecoord] using hp),he.2.2.2⟩
  · refine ⟨hd.2.mp ?_,he.1⟩
    have hn : 0 < -(x.1 0*x.1 1) := by simpa (config := {congrConsts := false}) [branchSign,ecoord] using hp
    linarith
  · refine ⟨hd.2.mp ?_,he.2.1⟩
    have hn : 0 < -(x.1 0*x.1 1) := by simpa (config := {congrConsts := false}) [branchSign,ecoord] using hp
    linarith
  · exact ⟨hd.1.mp (by simpa (config := {congrConsts := false}) [branchSign,ecoord] using hp),he.2.2.1⟩

end SixBirdsQGGR.Continuum.C2KerrInnerEFCharts
end


