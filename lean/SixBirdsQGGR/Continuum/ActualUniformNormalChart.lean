import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualGeodesicVariationalReturn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! P6656. Full source proposal; ROOT alone compiles and qualifies.
One frame construction and one compact-family radius, on the SAME physical
Fourier metric and unit-affine-time exponential. No normal-chart data record
assumes a radius, injectivity, orthonormality, or spacelikeness conclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators NNReal Matrix

namespace SixBirdsQGGR.Continuum.P6656
open C2AmbientLorentzChartConnection
open P6651

private abbrev covectorNormedGroup : NormedAddCommGroup Covector :=
  inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] ℝ))
attribute [local instance] covectorNormedGroup
private abbrev covectorNormedSpace : NormedSpace ℝ Covector :=
  inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] ℝ))
attribute [local instance] covectorNormedSpace
private abbrev metricNormedGroup : NormedAddCommGroup Metric :=
  inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] Covector))
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric :=
  inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] Covector))
attribute [local instance] metricNormedSpace

private abbrev frameNormedGroup : NormedAddCommGroup (E4 →L[ℝ] E4) := inferInstance
attribute [local instance] frameNormedGroup
private abbrev frameNormedSpace : NormedSpace ℝ (E4 →L[ℝ] E4) := inferInstance
attribute [local instance] frameNormedSpace

def basis (i : Fin 4) : E4 := Pi.single i 1
def sign (i : Fin 4) : ℝ := if i=0 then -1 else 1
def eta (u v : E4) : ℝ := ∑ i, sign i*u i*v i

@[simp] theorem eta_basis (u : E4) (i : Fin 4) : eta u (basis i)=sign i*u i := by
  simp [eta,basis,Pi.single_apply,Finset.mul_sum]

theorem eta_separating (u : E4) (hu : ∀ v, eta u v=0) : u=0 := by
  ext i
  have h := hu (basis i)
  rw [eta_basis] at h
  by_cases hi : i=0
  · subst i; simpa [sign] using h
  · simpa [sign,hi] using h

/-- Primitive finite bilinear facts, not a frame or chart admission. -/
structure SeedGood (g : Metric) : Prop where
  symmetric : ∀ u v, g u v=g v u
  time_negative : g (basis 0) (basis 0)<0
  spatial_positive : ∀ v : E4, v 0=0 → v≠0 → 0<g v v

def normalize (g : Metric) (v : E4) : E4 := (Real.sqrt (g v v))⁻¹ • v
def a (g : Metric) : E4 := normalize g (basis 1)
def braw (g : Metric) : E4 := basis 2-g (basis 2) (a g) • a g
def b (g : Metric) : E4 := normalize g (braw g)
def craw (g : Metric) : E4 := basis 3-g (basis 3) (a g) • a g-g (basis 3) (b g) • b g
def c (g : Metric) : E4 := normalize g (craw g)
def traw (g : Metric) : E4 := basis 0-g (basis 0) (a g) • a g-
  g (basis 0) (b g) • b g-g (basis 0) (c g) • c g
def time (g : Metric) : E4 := (Real.sqrt (-g (traw g) (traw g)))⁻¹ • traw g

theorem normalize_unit (g : Metric) (v : E4) (hv : 0<g v v) :
    g (normalize g v) (normalize g v)=1 := by
  have hs : Real.sqrt (g v v)≠0 := (Real.sqrt_pos.2 hv).ne'
  have hsq := Real.mul_self_sqrt hv.le
  simp only [normalize,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp [hs]
  nlinarith

@[simp] theorem a_zero (g : Metric) : a g 0=0 := by simp [a,normalize,basis]
@[simp] theorem a_two (g : Metric) : a g 2=0 := by simp [a,normalize,basis]
@[simp] theorem a_three (g : Metric) : a g 3=0 := by simp [a,normalize,basis]
@[simp] theorem braw_zero (g : Metric) : braw g 0=0 := by simp [braw,basis]
@[simp] theorem braw_two (g : Metric) : braw g 2=1 := by simp [braw,basis]
@[simp] theorem braw_three (g : Metric) : braw g 3=0 := by simp [braw,basis]
@[simp] theorem b_zero (g : Metric) : b g 0=0 := by simp [b,normalize]
@[simp] theorem b_three (g : Metric) : b g 3=0 := by simp [b,normalize]
@[simp] theorem craw_zero (g : Metric) : craw g 0=0 := by simp [craw,basis]
@[simp] theorem craw_three (g : Metric) : craw g 3=1 := by simp [craw,basis]
@[simp] theorem c_zero (g : Metric) : c g 0=0 := by simp [c,normalize]
@[simp] theorem traw_zero (g : Metric) : traw g 0=1 := by simp [traw,basis]

theorem a_positive (g : Metric) (hg : SeedGood g) : 0<g (basis 1) (basis 1) := by
  apply hg.spatial_positive _ (by simp [basis])
  intro h
  have := congrFun h 1
  simpa [basis] using this

theorem b_positive (g : Metric) (hg : SeedGood g) : 0<g (braw g) (braw g) := by
  apply hg.spatial_positive _ (braw_zero g)
  intro h
  have := congrFun h 2
  simpa using this

theorem c_positive (g : Metric) (hg : SeedGood g) : 0<g (craw g) (craw g) := by
  apply hg.spatial_positive _ (craw_zero g)
  intro h
  have := congrFun h 3
  simpa using this

theorem spatial_gram (g : Metric) (hg : SeedGood g) :
    g (a g) (a g)=1 ∧ g (b g) (b g)=1 ∧ g (c g) (c g)=1 ∧
      g (a g) (b g)=0 ∧ g (a g) (c g)=0 ∧ g (b g) (c g)=0 := by
  have haa := normalize_unit g (basis 1) (a_positive g hg)
  have hbb := normalize_unit g (braw g) (b_positive g hg)
  have hcc := normalize_unit g (craw g) (c_positive g hg)
  change g (a g) (a g)=1 at haa
  change g (b g) (b g)=1 at hbb
  change g (c g) (c g)=1 at hcc
  have hba : g (braw g) (a g)=0 := by simp [braw,map_sub,map_smul,haa]
  have hba' : g (b g) (a g)=0 := by simp [b,normalize,map_smul,hba]
  have hab : g (a g) (b g)=0 := (hg.symmetric _ _).trans hba'
  have hca : g (craw g) (a g)=0 := by simp [craw,map_sub,map_smul,haa,hba']
  have hcb : g (craw g) (b g)=0 := by simp [craw,map_sub,map_smul,hbb,hab]
  have hca' : g (c g) (a g)=0 := by simp [c,normalize,map_smul,hca]
  have hcb' : g (c g) (b g)=0 := by simp [c,normalize,map_smul,hcb]
  exact ⟨haa,hbb,hcc,hab,(hg.symmetric _ _).trans hca',(hg.symmetric _ _).trans hcb'⟩

theorem traw_gram (g : Metric) (hg : SeedGood g) :
    g (traw g) (a g)=0 ∧ g (traw g) (b g)=0 ∧ g (traw g) (c g)=0 ∧
      g (traw g) (traw g)=g (basis 0) (basis 0)-g (basis 0) (a g)^2-
        g (basis 0) (b g)^2-g (basis 0) (c g)^2 := by
  obtain ⟨haa,hbb,hcc,hab,hac,hbc⟩ := spatial_gram g hg
  have hba : g (b g) (a g)=0 := by rw [hg.symmetric,hab]
  have hca : g (c g) (a g)=0 := by rw [hg.symmetric,hac]
  have hcb : g (c g) (b g)=0 := by rw [hg.symmetric,hbc]
  have hta : g (traw g) (a g)=0 := by simp [traw,map_sub,map_smul,haa,hba,hca]
  have htb : g (traw g) (b g)=0 := by simp [traw,map_sub,map_smul,hbb,hab,hcb]
  have htc : g (traw g) (c g)=0 := by simp [traw,map_sub,map_smul,hcc,hac,hbc]
  refine ⟨hta,htb,htc,?_⟩
  have he : g (traw g) (traw g)=g (traw g) (basis 0) := by
    change g (traw g) (basis 0-g (basis 0) (a g) • a g-
      g (basis 0) (b g) • b g-g (basis 0) (c g) • c g)=g (traw g) (basis 0)
    simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,hta,htb,htc,mul_zero,sub_zero]
  rw [he,hg.symmetric]
  simp [traw,map_sub,map_smul,hg.symmetric,pow_two]

theorem traw_negative (g : Metric) (hg : SeedGood g) : g (traw g) (traw g)<0 := by
  rw [(traw_gram g hg).2.2.2]
  nlinarith [hg.time_negative,sq_nonneg (g (basis 0) (a g)),
    sq_nonneg (g (basis 0) (b g)),sq_nonneg (g (basis 0) (c g))]

def column (g : Metric) (i : Fin 4) : E4 := ![time g,a g,b g,c g] i

theorem column_gram (g : Metric) (hg : SeedGood g) (i j : Fin 4) :
    g (column g i) (column g j)=if i=j then sign i else 0 := by
  obtain ⟨haa,hbb,hcc,hab,hac,hbc⟩ := spatial_gram g hg
  obtain ⟨hta,htb,htc,htt⟩ := traw_gram g hg
  have hn := traw_negative g hg
  have hs : Real.sqrt (-g (traw g) (traw g))≠0 := (Real.sqrt_pos.2 (neg_pos.2 hn)).ne'
  have hsq := Real.mul_self_sqrt (neg_nonneg.2 hn.le)
  have htime : g (time g) (time g)=-1 := by
    simp only [time,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp [hs]
    nlinarith
  have hta' : g (time g) (a g)=0 := by simp [time,map_smul,hta]
  have htb' : g (time g) (b g)=0 := by simp [time,map_smul,htb]
  have htc' : g (time g) (c g)=0 := by simp [time,map_smul,htc]
  have hat : g (a g) (time g)=0 := (hg.symmetric _ _).trans hta'
  have hbt : g (b g) (time g)=0 := (hg.symmetric _ _).trans htb'
  have hct : g (c g) (time g)=0 := (hg.symmetric _ _).trans htc'
  have hba : g (b g) (a g)=0 := (hg.symmetric _ _).trans hab
  have hca : g (c g) (a g)=0 := (hg.symmetric _ _).trans hac
  have hcb : g (c g) (b g)=0 := (hg.symmetric _ _).trans hbc
  fin_cases i <;> fin_cases j <;>
    simp [column,sign,haa,hbb,hcc,hab,hac,hbc,hba,hca,hcb,htime,hta',htb',htc',hat,hbt,hct]

def assemble : (Fin 4 → E4) →L[ℝ] (E4 →L[ℝ] E4) :=
  ({ toFun := fun v => ∑ i, (ContinuousLinearMap.proj i : E4 →L[ℝ] ℝ).smulRight (v i)
     map_add' := by intro u v; ext w j; simp [Finset.sum_add_distrib,add_mul]
     map_smul' := by intro t v; ext w j; simp [Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm] } :
    (Fin 4 → E4) →ₗ[ℝ] (E4 →L[ℝ] E4)).toContinuousLinearMap

def frame (g : Metric) : E4 →L[ℝ] E4 := assemble (column g)

@[simp] theorem frame_apply (g : Metric) (u : E4) : frame g u=∑ i, u i • column g i := rfl

theorem frame_pairing (g : Metric) (hg : SeedGood g) (u v : E4) :
    g (frame g u) (frame g v)=eta u v := by
  simp only [frame_apply,map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,column_gram g hg]
  simp [eta,Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem frame_time (g : Metric) (hg : SeedGood g) (u : E4) :
    frame g u 0=(Real.sqrt (-g (traw g) (traw g)))⁻¹*u 0 := by
  simp [frame_apply,column,Fin.sum_univ_succ,time,smul_eq_mul]
  <;> ring

theorem frame_time_positive (g : Metric) (hg : SeedGood g) :
    0<frame g (basis 0) 0 := by
  rw [frame_time g hg]
  simp only [basis,Pi.single_eq_same,mul_one]
  exact inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 (traw_negative g hg)))

theorem frame_injective (g : Metric) (hg : SeedGood g) : Injective (frame g) := by
  intro u v huv
  apply sub_eq_zero.1
  apply eta_separating
  intro w
  rw [← frame_pairing g hg,map_sub,huv,sub_self,map_zero]
  rfl

def frameEquiv (g : Metric) (hg : SeedGood g) : E4 ≃L[ℝ] E4 :=
  (LinearEquiv.ofBijective (frame g).toLinearMap
    ⟨frame_injective g hg,LinearMap.injective_iff_surjective.1 (frame_injective g hg)⟩).toContinuousLinearEquiv

@[simp] theorem frameEquiv_apply (g : Metric) (hg : SeedGood g) (u : E4) :
    frameEquiv g hg u=frame g u := rfl

section SmoothFrame
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem normalize_smoothAt (G : A → Metric) (v : A → E4) (p : A)
    (hG : ContDiffAt ℝ ∞ G p) (hv : ContDiffAt ℝ ∞ v p)
    (hpos : 0<G p (v p) (v p)) :
    ContDiffAt ℝ ∞ (fun q => normalize (G q) (v q)) p := by
  have hq := (hG.clm_apply hv).clm_apply hv
  exact ((hq.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').smul hv

theorem frame_smoothAt (G : A → Metric) (p : A)
    (hG : ContDiffAt ℝ ∞ G p) (hg : SeedGood (G p)) :
    ContDiffAt ℝ ∞ (fun q => frame (G q)) p := by
  have ha : ContDiffAt ℝ ∞ (fun q => a (G q)) p :=
    normalize_smoothAt G (fun _ => basis 1) p hG contDiffAt_const (a_positive _ hg)
  have hbr : ContDiffAt ℝ ∞ (fun q => braw (G q)) p :=
    contDiffAt_const.sub (((hG.clm_apply contDiffAt_const).clm_apply ha).smul ha)
  have hb : ContDiffAt ℝ ∞ (fun q => b (G q)) p :=
    normalize_smoothAt G (fun q => braw (G q)) p hG hbr (b_positive _ hg)
  have hcr : ContDiffAt ℝ ∞ (fun q => craw (G q)) p :=
    (contDiffAt_const.sub (((hG.clm_apply contDiffAt_const).clm_apply ha).smul ha)).sub
      (((hG.clm_apply contDiffAt_const).clm_apply hb).smul hb)
  have hc : ContDiffAt ℝ ∞ (fun q => c (G q)) p :=
    normalize_smoothAt G (fun q => craw (G q)) p hG hcr (c_positive _ hg)
  have htr : ContDiffAt ℝ ∞ (fun q => traw (G q)) p :=
    ((contDiffAt_const.sub (((hG.clm_apply contDiffAt_const).clm_apply ha).smul ha)).sub
      (((hG.clm_apply contDiffAt_const).clm_apply hb).smul hb)).sub
        (((hG.clm_apply contDiffAt_const).clm_apply hc).smul hc)
  have hq : ContDiffAt ℝ ∞ (fun q => -G q (traw (G q)) (traw (G q))) p :=
    ((hG.clm_apply htr).clm_apply htr).neg
  have hn := neg_pos.2 (traw_negative _ hg)
  have ht : ContDiffAt ℝ ∞ (fun q => time (G q)) p :=
    ((hq.sqrt hn.ne').inv (Real.sqrt_pos.2 hn).ne').smul htr
  apply assemble.contDiff.contDiffAt.comp p
  apply contDiffAt_pi.2
  intro i
  fin_cases i
  · exact ht
  · exact ha
  · exact hb
  · exact hc
end SmoothFrame

/-- Finite quadratic-error estimate, used both for native metric applicability
and for positive induced spatial Gram matrices in the final normal chart. -/
theorem quadratic_error {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    |∑ i, ∑ j, v i*A i j*v j| ≤ (∑ i,∑ j,|A i j|)*(∑ i,v i^2) := by
  have hv (i j : Fin n) : |v i| * |v j| ≤ ∑ k,v k^2 := by
    have hi : v i^2 ≤ ∑ k,v k^2 := Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)
    have hj : v j^2 ≤ ∑ k,v k^2 := Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
    nlinarith [sq_nonneg (|v i|-|v j|),sq_abs (v i),sq_abs (v j)]
  calc
    _ ≤ ∑ i, |∑ j,v i*A i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,∑ j,|v i*A i j*v j| := Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i,∑ j,|A i j| * (∑ k,v k^2) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simpa [abs_mul,mul_assoc,mul_comm,mul_left_comm] using
        mul_le_mul_of_nonneg_left (hv i j) (abs_nonneg (A i j))
    _ = _ := by simp only [Finset.sum_mul]

theorem square_sum_pos {n : ℕ} (v : Fin n → ℝ) (hv : v≠0) : 0<∑ i,v i^2 := by
  have hs : 0 ≤ ∑ i,v i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_contra hn
  have hz : ∑ i,v i^2=0 := le_antisymm (le_of_not_gt hn) hs
  apply hv
  ext i
  have hi := Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ i)
  rw [hz] at hi
  exact sq_eq_zero_iff.1 (le_antisymm hi (sq_nonneg _))

theorem raw_flat (u v : E4) : P6639.B P6639.flat u v=eta u v := by
  simp [P6639.B,P6639.flat,eta,sign,Fin.sum_univ_succ]
  <;> ring

theorem actual_pair (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : ℝ × E4) (u v : E4) :
    actualLowering s hbar GN p u v=P6639.B (P6639.actualField s hbar GN p.1 p.2) u v := by
  simpa [Matrix.toBilin'_apply,P6639.B] using actualLowering_raw s hbar GN p.1 p.2 u v

theorem actual_quad_near (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : ℝ × E4)
    (he : |p.1| ≤ P6639.sourceInterval s hbar GN) (v : E4) :
    |actualLowering s hbar GN p v v-eta v v| ≤ (1/16 : ℝ)*(∑ i,v i^2) := by
  have hb := P6639.actual_fourier_coefficient_bounds s hbar GN p.1 he
  have h := quadratic_error (P6639.actualField s hbar GN p.1 p.2-P6639.flat) v
  have heq : actualLowering s hbar GN p v v-eta v v=
      ∑ i,∑ j,v i*(P6639.actualField s hbar GN p.1 p.2-P6639.flat) i j*v j := by
    rw [actual_pair,← raw_flat]
    simp [P6639.B,Matrix.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [heq]
  exact h.trans (mul_le_mul_of_nonneg_right (hb.small p.2)
    (Finset.sum_nonneg (fun i _ => sq_nonneg _)))

theorem actual_seedGood (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : ℝ × E4)
    (he : |p.1| ≤ P6639.sourceInterval s hbar GN) : SeedGood (actualLowering s hbar GN p) := by
  have hb := P6639.actual_fourier_coefficient_bounds s hbar GN p.1 he
  refine ⟨?_,?_,?_⟩
  · intro u v
    rw [actual_pair,actual_pair]
    unfold P6639.B
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hb.symmetric p.2 j i]
    ring
  · have h := actual_quad_near s hbar GN p he (basis 0)
    norm_num [eta,sign,basis,Fin.sum_univ_succ] at h
    change actualLowering s hbar GN p (Pi.single (0 : Fin 4) (1 : ℝ))
      (Pi.single (0 : Fin 4) (1 : ℝ)) < 0
    linarith [(abs_le.1 h).2]
  · intro v hv0 hv
    have h := actual_quad_near s hbar GN p he v
    have heq : eta v v=∑ i,v i^2 := by
      simp [eta,sign,Fin.sum_univ_succ,hv0,pow_two]
    rw [heq] at h
    have hs := square_sum_pos v hv
    linarith [(abs_le.1 h).1]

theorem actual_lowering_smooth (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    ContDiff ℝ ∞ (actualLowering s hbar GN) := by
  have hh : ContDiff ℝ ∞ (P6614.metric s hbar GN) :=
    contDiff_pi.2 (fun i => contDiff_pi.2 (fun j => P6614.actual_metric_smooth s hbar GN i j))
  have hH := P6619.tensorEmbed.contDiff.comp (hh.comp P6619.chart.symm.contDiff)
  have heq : actualLowering s hbar GN=fun p : ℝ × E4 =>
      P6619.flat+p.1 • P6619.liftMetric (P6614.metric s hbar GN) p.2 := by
    funext p
    simp [actualLowering,P6619.liftMetric,P6619.family,P6619.flat,map_add,map_smul]
  rw [heq]
  exact contDiff_const.add (contDiff_fst.smul (hH.comp contDiff_snd))

def actualFrame (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : ℝ × E4) : E4 →L[ℝ] E4 :=
  frame (actualLowering s hbar GN p)

theorem actualFrame_smoothAt (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : ℝ × E4)
    (he : |p.1| ≤ P6639.sourceInterval s hbar GN) : ContDiffAt ℝ ∞ (actualFrame s hbar GN) p :=
  frame_smoothAt _ p (actual_lowering_smooth s hbar GN).contDiffAt (actual_seedGood s hbar GN p he)

def Lorentz (L : E4 →L[ℝ] E4) : Prop := ∀ u v, eta (L u) (L v)=eta u v
def FutureLorentz (L : E4 →L[ℝ] E4) : Prop := Lorentz L ∧ 0<L (basis 0) 0

@[simp] theorem eta_add_left (u v w : E4) : eta (u+v) w=eta u w+eta v w := by
  simp [eta,add_mul,mul_add,Finset.sum_add_distrib]
@[simp] theorem eta_add_right (u v w : E4) : eta u (v+w)=eta u v+eta u w := by
  simp [eta,add_mul,mul_add,Finset.sum_add_distrib]
@[simp] theorem eta_smul_left (t : ℝ) (u v : E4) : eta (t • u) v=t*eta u v := by
  simp [eta,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
@[simp] theorem eta_smul_right (t : ℝ) (u v : E4) : eta u (t • v)=t*eta u v := by
  simp [eta,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
theorem eta_symmetric (u v : E4) : eta u v=eta v u := by
  apply Finset.sum_congr rfl
  intro i hi
  ring

@[simp] theorem eta_sum_left (V : Fin 4 → E4) (w : E4) :
    eta (∑ i,V i) w=∑ i,eta (V i) w := by
  have h (S : Finset (Fin 4)) : eta (∑ i∈S,V i) w=∑ i∈S,eta (V i) w := by
    induction S using Finset.induction_on with
    | empty => simp [eta]
    | @insert i S hi hS => simp [hi,eta_add_left,hS]
  exact h Finset.univ

@[simp] theorem eta_sum_right (u : E4) (V : Fin 4 → E4) :
    eta u (∑ i,V i)=∑ i,eta u (V i) := by
  rw [eta_symmetric,eta_sum_left]
  apply Finset.sum_congr rfl
  intro i hi
  exact eta_symmetric _ _

/-- ONE actual reference boost, for any original future unit timelike u.
This constructs the missing spatial triad even when only u was supplied. -/
def boostColumn (u : E4) (i : Fin 4) : E4 :=
  if i=0 then u else basis i+(u i/(1+u 0)) • (u+basis 0)
def referenceBoost (u : E4) : E4 →L[ℝ] E4 := assemble (boostColumn u)

theorem boostColumn_gram (u : E4) (hu : eta u u=-1) (hut : 0<u 0) (i j : Fin 4) :
    eta (boostColumn u i) (boostColumn u j)=if i=j then sign i else 0 := by
  have hd : (1+u 0)≠0 := by linarith
  have hu0 : eta u (basis 0)=-u 0 := by simp [eta_basis,sign]
  have h0u : eta (basis 0) u=-u 0 := (eta_symmetric _ _).trans hu0
  have h00 : eta (basis 0) (basis 0)=-1 := by rw [eta_basis]; norm_num [basis,sign]
  have hii (k l : Fin 4) : eta (basis k) (basis l)=if k=l then sign k else 0 := by
    rw [eta_basis]
    by_cases hkl : k=l
    · subst l; simp [basis]
    · simp [basis,Pi.single_apply,hkl,Ne.symm hkl]
  by_cases hi : i=0
  · subst i
    by_cases hj : j=0
    · subst j; simp [boostColumn,hu,sign]
    · have hs : sign j=1 := by simp [sign,hj]
      simp [boostColumn,hj,Ne.symm hj,eta_basis,hu,hu0,sign,hs]
      field_simp [hd]
      <;> ring
  · by_cases hj : j=0
    · subst j
      rw [eta_symmetric]
      have hs : sign i=1 := by simp [sign,hi]
      simp [boostColumn,hi,Ne.symm hi,eta_basis,hu,hu0,sign,hs]
      field_simp [hd]
      <;> ring
    · have hsi : sign i=1 := by simp [sign,hi]
      have hsj : sign j=1 := by simp [sign,hj]
      have hbi : eta (basis i) u=u i := by rw [eta_symmetric,eta_basis,hsi,one_mul]
      have hbj : eta u (basis j)=u j := by rw [eta_basis,hsj,one_mul]
      have hbb : eta (basis i) (basis j)=if i=j then 1 else 0 := by rw [hii,hsi]
      simp only [boostColumn,if_neg hi,if_neg hj,eta_add_left,eta_add_right,
        eta_smul_left,eta_smul_right,hbi,hbj,hu,hu0,h0u,h00,hbb]
      have hb0i : eta (basis i) (basis 0)=0 := by rw [hii]; simp [hi]
      have hb0j : eta (basis 0) (basis j)=0 := by rw [hii]; simp [hj,Ne.symm hj]
      rw [hb0i,hb0j]
      rw [hsi]
      field_simp [hd]
      <;> ring

theorem referenceBoost_lorentz (u : E4) (hu : eta u u=-1) (hut : 0<u 0) :
    FutureLorentz (referenceBoost u) := by
  have hpair : Lorentz (referenceBoost u) := by
    intro v w
    change eta (∑ i,v i • boostColumn u i) (∑ j,w j • boostColumn u j)=eta v w
    simp only [eta_sum_left,eta_sum_right,eta_smul_left,eta_smul_right,
      boostColumn_gram u hu hut]
    simp [eta,mul_assoc,mul_comm,mul_left_comm]
  have hcol : referenceBoost u (basis 0)=u := by
    simp [referenceBoost,assemble,basis,boostColumn,Pi.single_apply,Fin.sum_univ_succ]
  exact ⟨hpair,by simpa [hcol] using hut⟩

theorem referenceBoost_time_column (u : E4) : referenceBoost u (basis 0)=u := by
  simp [referenceBoost,assemble,basis,boostColumn,Pi.single_apply,Fin.sum_univ_succ]

theorem referenceBoost_smoothAt (u : E4) (hut : 0<u 0) :
    ContDiffAt ℝ ∞ referenceBoost u := by
  have hd : (1+u 0)≠0 := by linarith
  apply assemble.contDiff.contDiffAt.comp u
  apply contDiffAt_pi.2
  intro i
  by_cases hi : i=0
  · simpa [boostColumn,hi] using (contDiffAt_id : ContDiffAt ℝ ∞ (fun u : E4 => u) u)
  · have hc : ContDiffAt ℝ ∞ (fun v : E4 => v i/(1+v 0)) u :=
      (ContinuousLinearMap.proj i : E4 →L[ℝ] ℝ).contDiff.contDiffAt.div
        (contDiffAt_const.add (ContinuousLinearMap.proj 0 : E4 →L[ℝ] ℝ).contDiff.contDiffAt) hd
    have hb : ContDiffAt ℝ ∞ (fun _ : E4 => basis i) u := contDiffAt_const
    have h0 : ContDiffAt ℝ ∞ (fun _ : E4 => basis 0) u := contDiffAt_const
    simpa only [boostColumn,if_neg hi] using hb.add (hc.smul (contDiffAt_id.add h0))

def physicalFrame (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (p : (ℝ × E4) × (E4 →L[ℝ] E4)) : E4 →L[ℝ] E4 :=
  (actualFrame s hbar GN p.1).comp p.2

theorem physicalFrame_pairing (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (p : (ℝ × E4) × (E4 →L[ℝ] E4))
    (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (hL : Lorentz p.2) (u v : E4) :
    actualLowering s hbar GN p.1 (physicalFrame s hbar GN p u) (physicalFrame s hbar GN p v)=eta u v :=
  (frame_pairing _ (actual_seedGood s hbar GN p.1 he) (p.2 u) (p.2 v)).trans (hL u v)

theorem physicalFrame_future (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (p : (ℝ × E4) × (E4 →L[ℝ] E4))
    (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (hL : FutureLorentz p.2) :
    0<physicalFrame s hbar GN p (basis 0) 0 := by
  rw [physicalFrame,ContinuousLinearMap.comp_apply,actualFrame,frame_time _ (actual_seedGood _ _ _ _ he)]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2
    (traw_negative _ (actual_seedGood _ _ _ _ he))))) hL.2

theorem physicalFrame_native_future (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (p : (ℝ × E4) × (E4 →L[ℝ] E4))
    (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (hL : FutureLorentz p.2) :
    P6639.Future (P6639.actualField s hbar GN p.1.1) p.1.2
      (physicalFrame s hbar GN p (basis 0)) := by
  refine ⟨(physicalFrame_future s hbar GN p he hL).le,?_⟩
  have h := physicalFrame_pairing s hbar GN p he hL.1 (basis 0) (basis 0)
  rw [actual_pair] at h
  have hη : eta (basis 0) (basis 0)=-1 := by simp [eta,basis,sign,Fin.sum_univ_succ]
  rw [hη] at h
  change P6639.B _ _ _ ≤ 0
  linarith

theorem physicalFrame_injective (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (p : (ℝ × E4) × (E4 →L[ℝ] E4))
    (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (hL : Lorentz p.2) :
    Injective (physicalFrame s hbar GN p) := by
  intro u v huv
  apply sub_eq_zero.1
  apply eta_separating
  intro w
  rw [← physicalFrame_pairing s hbar GN p he hL,map_sub,huv,sub_self,map_zero]
  rfl

def physicalFrameEquiv (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (p : (ℝ × E4) × (E4 →L[ℝ] E4))
    (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (hL : Lorentz p.2) : E4 ≃L[ℝ] E4 :=
  (LinearEquiv.ofBijective (physicalFrame s hbar GN p).toLinearMap
    ⟨physicalFrame_injective s hbar GN p he hL,
      LinearMap.injective_iff_surjective.1 (physicalFrame_injective s hbar GN p he hL)⟩).toContinuousLinearEquiv

theorem physicalFrame_continuousOn (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set ((ℝ × E4) × (E4 →L[ℝ] E4)))
    (he : ∀ p ∈ K, |p.1.1| ≤ P6639.sourceInterval s hbar GN) :
    ContinuousOn (physicalFrame s hbar GN) K := by
  intro p hp
  exact (((actualFrame_smoothAt s hbar GN p.1 (he p hp)).continuousAt.comp
    continuousAt_fst).clm_comp continuousAt_snd).continuousWithinAt

theorem actual_zero_pair (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x u v : E4) :
    actualLowering s hbar GN (0,x) u v=eta u v := by
  rw [actual_pair]
  have hu0 : P6639.unindex 0=none := rfl
  have hu1 : P6639.unindex 1=some 0 := rfl
  have hu2 : P6639.unindex 2=some 1 := rfl
  have hu3 : P6639.unindex 3=some 2 := rfl
  have hz : P6639.actualField s hbar GN 0 x=P6639.flat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P6639.actualField,hu0,hu1,hu2,hu3,P6619.family,P6619.eta,P6614.sign,P6639.flat]
  rw [hz,raw_flat]

theorem actualFrame_zero (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : E4) :
    actualFrame s hbar GN (0,x)=ContinuousLinearMap.id ℝ E4 := by
  ext u i
  fin_cases i <;>
    simp [actualFrame,frame_apply,column,a,braw,b,craw,c,traw,time,normalize,
      actual_zero_pair,eta,sign,basis,Fin.sum_univ_succ] <;> ring

theorem physicalFrame_zero (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : E4)
    (L : E4 →L[ℝ] E4) : physicalFrame s hbar GN ((0,x),L)=L := by
  simp [physicalFrame,actualFrame_zero]

theorem equiv_of_pairing (g : Metric) (L : E4 →L[ℝ] E4)
    (hL : ∀ u v, g (L u) (L v)=eta u v) : Function.Bijective L := by
  have hi : Injective L := by
    intro u v huv
    apply sub_eq_zero.1
    apply eta_separating
    intro w
    rw [← hL,map_sub,huv,sub_self,map_zero]
    rfl
  exact ⟨hi,LinearMap.injective_iff_surjective.1 hi⟩

/-- All actual orthonormal/time-oriented frames are represented, not only the
chosen canonical frame. The reference L is recovered by the actual inverse. -/
theorem frame_adapter_surjective (g : Metric) (hg : SeedGood g)
    (B : E4 →L[ℝ] E4) (hB : ∀ u v, g (B u) (B v)=eta u v)
    (hBt : 0<B (basis 0) 0) :
    ∃ L : E4 →L[ℝ] E4, FutureLorentz L ∧ (frame g).comp L=B := by
  let L := (frameEquiv g hg).symm.toContinuousLinearMap.comp B
  have heq : (frame g).comp L=B := by
    apply ContinuousLinearMap.ext
    intro u
    exact (frameEquiv g hg).apply_symm_apply (B u)
  have hL : Lorentz L := by
    intro u v
    rw [← frame_pairing g hg]
    change g (((frame g).comp L) u) (((frame g).comp L) v)=eta u v
    rw [heq,hB]
  have ht := congrArg (fun A : E4 →L[ℝ] E4 => A (basis 0) 0) heq
  change frame g (L (basis 0)) 0=B (basis 0) 0 at ht
  rw [frame_time g hg] at ht
  have hc : 0<(Real.sqrt (-g (traw g) (traw g)))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 (traw_negative g hg)))
  have hLt : 0<L (basis 0) 0 := (mul_pos_iff_of_pos_left hc).1 (ht.symm ▸ hBt)
  exact ⟨L,⟨hL,hLt⟩,heq⟩

section UniformInverse
variable {P : Type*} [TopologicalSpace P]

/-- The actual quantitative inverse-function law on a compact parameter
family. A common positive radius is an OUTPUT of joint derivative continuity.
W is an independently earned ODE-validity neighborhood, not a chart record. -/
theorem uniform_inverse_radius (f : P → E4 → E4)
    (hd : Continuous (fun z : P × E4 => fderiv ℝ (f z.1) z.2))
    (hf : ∀ p v, DifferentiableAt ℝ (f p) v)
    (K : Set P) (hK : IsCompact K)
    (h0 : ∀ p ∈ K, fderiv ℝ (f p) 0=ContinuousLinearMap.id ℝ E4)
    (W : Set (P × E4)) (hWo : IsOpen W) (hKW : K ×ˢ ({0} : Set E4) ⊆ W) :
    ∃ r : ℝ, 0<r ∧ ∀ p ∈ K,
      (∀ v ∈ Metric.ball (0 : E4) r, (p,v) ∈ W ∧
        ‖fderiv ℝ (f p) v-ContinuousLinearMap.id ℝ E4‖<1/2) ∧
      ApproximatesLinearOn (f p) (ContinuousLinearMap.id ℝ E4) (Metric.ball 0 r) (1/2) ∧
      ∃ χ : OpenPartialHomeomorph E4 E4,
        χ.source=Metric.ball 0 r ∧ (∀ v, χ v=f p v) := by
  let O : Set (P × E4) := {z | ‖fderiv ℝ (f z.1) z.2-ContinuousLinearMap.id ℝ E4‖<1/2} ∩ W
  have hOo : IsOpen O :=
    (isOpen_lt ((hd.sub continuous_const).norm) continuous_const).inter hWo
  have hKO : K ×ˢ ({0} : Set E4) ⊆ O := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    have hv0 : v=0 := Set.mem_singleton_iff.1 hv
    subst v
    exact ⟨by simp [h0 p hp],hKW ⟨hp,by simp⟩⟩
  obtain ⟨A,B,hAo,hBo,hKA,h0B,hAB⟩ := generalized_tube_lemma hK isCompact_singleton hOo hKO
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.1 (hBo.mem_nhds (h0B (show (0 : E4) ∈ ({0} : Set E4) by simp)))
  refine ⟨r,hr,?_⟩
  intro p hp
  have hgood (v : E4) (hv : v ∈ Metric.ball 0 r) :
      (p,v) ∈ W ∧ ‖fderiv ℝ (f p) v-ContinuousLinearMap.id ℝ E4‖<1/2 := by
    have h := hAB (show (p,v) ∈ A ×ˢ B from ⟨hKA hp,hrB hv⟩)
    exact ⟨h.2,h.1⟩
  have happ : ApproximatesLinearOn (f p) (ContinuousLinearMap.id ℝ E4)
      (Metric.ball 0 r) (1/2) := by
    intro v hv w hw
    have h := (convex_ball (0 : E4) r).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hf p z) (fun z hz => (hgood z hz).2.le) hw hv
    simpa using h
  let I := ContinuousLinearEquiv.refl ℝ E4
  have hs : Subsingleton E4 ∨
      (1/2 : ℝ≥0)<‖(I.symm : E4 →L[ℝ] E4)‖₊⁻¹ := by
    right
    norm_num [I,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.nnnorm_id]
  let χ := happ.toOpenPartialHomeomorph (f p) (Metric.ball 0 r) (f' := I) hs Metric.isOpen_ball
  exact ⟨hgood,happ,χ,rfl,fun _ => rfl⟩
end UniformInverse

theorem close_identity_bijective (D : E4 →L[ℝ] E4)
    (hD : ‖D-ContinuousLinearMap.id ℝ E4‖<1/2) : Function.Bijective D := by
  have hn : ‖ContinuousLinearMap.id ℝ E4-D‖<1 := by rw [norm_sub_rev]; linarith
  have hu := isUnit_one_sub_of_norm_lt_one hn
  have heq : (1 : E4 →L[ℝ] E4)-(ContinuousLinearMap.id ℝ E4-D)=D := by
    change ContinuousLinearMap.id ℝ E4-(ContinuousLinearMap.id ℝ E4-D)=D
    abel
  rw [heq] at hu
  exact ContinuousLinearMap.isUnit_iff_bijective.1 hu

theorem chart_inverse_C2 (χ : OpenPartialHomeomorph E4 E4) (hχ : ContDiff ℝ 2 χ)
    (hi : ∀ v ∈ χ.source, Function.Bijective (fderiv ℝ χ v)) :
    ContDiffOn ℝ 2 χ.symm χ.target := by
  apply χ.open_target.contDiffOn_iff.2
  intro x hx
  have hv := χ.map_target hx
  let D := fderiv ℝ χ (χ.symm x)
  let J : E4 ≃L[ℝ] E4 := (LinearEquiv.ofBijective D.toLinearMap (hi _ hv)).toContinuousLinearEquiv
  apply χ.contDiffAt_symm hx (f₀' := J)
  · exact (hχ.differentiable (by norm_num) _).hasFDerivAt
  · exact hχ.contDiffAt

def rawExp (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : ℝ × E4) (v : E4) : E4 := unitExp G hG hGc (p.1,(p.2,v))

def rawDExp (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : ℝ × E4) (v : E4) : E4 →L[ℝ] E4 :=
  (fderiv ℝ (unitExp G hG hGc) (p.1,(p.2,v))).comp velocityInsertion

theorem rawExp_C2 (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    ContDiff ℝ 2 (fun z : (ℝ × E4) × E4 => rawExp G hG hGc z.1 z.2) :=
  (unitExp_C2 G hG hGc).comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))

theorem rawExp_hasFDerivAt (G : Aug → Aug) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (p : ℝ × E4) (v : E4) :
    HasFDerivAt (rawExp G hG hGc p) (rawDExp G hG hGc p v) v := by
  have hp : HasFDerivAt (fun w : E4 => (p.1,(p.2,w))) velocityInsertion v := by
    exact (hasFDerivAt_const (𝕜 := ℝ) p.1 v).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) p.2 v).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))
  exact ((unitExp_C2 G hG hGc).differentiable (by norm_num) _).hasFDerivAt.comp v hp

theorem rawDExp_continuous (G : Aug → Aug) (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) :
    Continuous (fun z : (ℝ × E4) × E4 => rawDExp G hG hGc z.1 z.2) :=
  (((unitExp_firstJet_C1 G hG hGc).continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).clm_comp continuous_const)

abbrev Family := (ℝ × E4) × (E4 →L[ℝ] E4)
private abbrev familyNormedGroup : NormedAddCommGroup Family := inferInstance
attribute [local instance] familyNormedGroup
private abbrev familyNormedSpace : NormedSpace ℝ Family := inferInstance
attribute [local instance] familyNormedSpace
private abbrev familyVelocityNormedGroup : NormedAddCommGroup (Family × E4) := inferInstance
attribute [local instance] familyVelocityNormedGroup
private abbrev familyVelocityNormedSpace : NormedSpace ℝ (Family × E4) := inferInstance
attribute [local instance] familyVelocityNormedSpace
abbrev E3 := Fin 3 → ℝ

def spatialInsertion : E3 →L[ℝ] E4 := ContinuousLinearMap.pi (fun i => Fin.cases
  (0 : E3 →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j) i)

@[simp] theorem spatialInsertion_zero (v : E3) : spatialInsertion v 0=0 := rfl
@[simp] theorem spatialInsertion_succ (v : E3) (i : Fin 3) : spatialInsertion v i.succ=v i := rfl
theorem spatialInsertion_injective : Injective spatialInsertion := by
  intro u v huv
  ext i
  exact congrFun huv i.succ

theorem spatialInsertion_euclidean_bound (z : EuclideanSpace ℝ (Fin 3)) :
    ‖spatialInsertion (fun i => z i)‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · exact PiLp.norm_apply_le z j

def normalExp (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (v : E4) : E4 := rawExp G hG hGc p.1 (physicalFrame s hbar GN p v)

def spatialTangent (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (v : E4) : E3 →L[ℝ] E4 :=
  (rawDExp G hG hGc p.1 (physicalFrame s hbar GN p v)).comp
    ((physicalFrame s hbar GN p).comp spatialInsertion)

def spatialGram (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (v : E4) : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  actualLowering s hbar GN (p.1.1,normalExp s hbar GN G hG hGc p v)
    (spatialTangent s hbar GN G hG hGc p v (Pi.single i 1))
    (spatialTangent s hbar GN G hG hGc p v (Pi.single j 1))

def gramError (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (v : E4) : ℝ :=
  ∑ i,∑ j,|spatialGram s hbar GN G hG hGc p v i j-(if i=j then 1 else 0)|

theorem gram_pairing (g : Metric) (T : E3 →L[ℝ] E4) (w : E3) :
    g (T w) (T w)=∑ i,∑ j,w i*g (T (Pi.single i 1)) (T (Pi.single j 1))*w j := by
  have hw : w=∑ i,w i • (Pi.single i (1 : ℝ) : E3) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem positive_of_gram_error (g : Metric) (T : E3 →L[ℝ] E4)
    (h : (∑ i,∑ j,|g (T (Pi.single i 1)) (T (Pi.single j 1))-
      (if i=j then 1 else 0)|)<1/2) (w : E3) (hw : w≠0) :
    (1/2 : ℝ)*(∑ i,w i^2) ≤ g (T w) (T w) ∧ 0<g (T w) (T w) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
    g (T (Pi.single i 1)) (T (Pi.single j 1))-(if i=j then 1 else 0)
  have heq : (∑ i,∑ j,w i*A i j*w j)=g (T w) (T w)-(∑ i,w i^2) := by
    rw [gram_pairing]
    simp [A,mul_sub,sub_mul,Finset.sum_sub_distrib,pow_two]
  have hb := quadratic_error A w
  have hs := square_sum_pos w hw
  have hm : (∑ i,∑ j,|A i j|)<1/2 := h
  rw [heq] at hb
  have hq := (abs_le.1 hb).1
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hm.le hs.le]

theorem normalExp_C2 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (p : Family) :
    ContDiff ℝ 2 (normalExp s hbar GN G hG hGc p) := by
  have harg : ContDiff ℝ 2 (fun v : E4 => (p.1,physicalFrame s hbar GN p v)) :=
    (contDiff_const (c := p.1)).prodMk (physicalFrame s hbar GN p).contDiff
  simpa only [normalExp,Function.comp_def] using (rawExp_C2 G hG hGc).comp harg

theorem normalExp_hasFDerivAt (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (v : E4) :
    HasFDerivAt (normalExp s hbar GN G hG hGc p)
      ((rawDExp G hG hGc p.1 (physicalFrame s hbar GN p v)).comp
        (physicalFrame s hbar GN p)) v :=
  (rawExp_hasFDerivAt G hG hGc p.1 _).comp v (physicalFrame s hbar GN p).hasFDerivAt

theorem gramError_continuousOn (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (K : Set Family) (he : ∀ p ∈ K, |p.1.1| ≤ P6639.sourceInterval s hbar GN) :
    Continuous (fun z : K × E4 => gramError s hbar GN G hG hGc z.1.val z.2) := by
  have hF : Continuous (fun z : K × E4 => physicalFrame s hbar GN z.1.val) :=
    (physicalFrame_continuousOn s hbar GN K he).restrict.comp continuous_fst
  have hp : Continuous (fun z : K × E4 => z.1.val.1) :=
    (continuous_fst.comp continuous_subtype_val).comp continuous_fst
  have hV : Continuous (fun z : K × E4 => physicalFrame s hbar GN z.1.val z.2) :=
    hF.clm_apply continuous_snd
  have hpair : Continuous (fun z : K × E4 =>
      (z.1.val.1,physicalFrame s hbar GN z.1.val z.2)) := hp.prodMk hV
  have hX : Continuous (fun z : K × E4 => normalExp s hbar GN G hG hGc z.1.val z.2) := by
    simpa only [normalExp,Function.comp_def] using
      (rawExp_C2 G hG hGc).continuous.comp hpair
  have hD : Continuous (fun z : K × E4 =>
      rawDExp G hG hGc z.1.val.1 (physicalFrame s hbar GN z.1.val z.2)) :=
    (rawDExp_continuous G hG hGc).comp hpair
  have hFI : Continuous (fun z : K × E4 =>
      (physicalFrame s hbar GN z.1.val).comp spatialInsertion) :=
    hF.clm_comp (continuous_const : Continuous (fun _ : K × E4 => spatialInsertion))
  have hT : Continuous (fun z : K × E4 => spatialTangent s hbar GN G hG hGc z.1.val z.2) :=
    hD.clm_comp hFI
  have hm := (actual_lowering_smooth s hbar GN).continuous.comp
    ((continuous_fst.comp hp).prodMk hX)
  apply continuous_finset_sum
  intro i hi
  apply continuous_finset_sum
  intro j hj
  exact ((((hm.clm_apply (hT.clm_apply continuous_const)).clm_apply
    (hT.clm_apply continuous_const)).sub continuous_const).abs)

theorem gramError_zero (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (hL : Lorentz p.2)
    (hX : rawExp G hG hGc p.1 0=p.1.2)
    (hD : rawDExp G hG hGc p.1 0=ContinuousLinearMap.id ℝ E4) :
    gramError s hbar GN G hG hGc p 0=0 := by
  have hg (i j : Fin 3) : spatialGram s hbar GN G hG hGc p 0 i j=if i=j then 1 else 0 := by
    simp only [spatialGram,normalExp,spatialTangent,map_zero,hX,hD,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
    rw [physicalFrame_pairing s hbar GN p he hL]
    simp [eta,sign,spatialInsertion,basis,Pi.single_apply,Fin.sum_univ_succ,eq_comm]
  simp [gramError,hg]

theorem uniform_spatial_radius (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (K : Set Family) (hK : IsCompact K)
    (he : ∀ p ∈ K, |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (hL : ∀ p ∈ K, Lorentz p.2)
    (hX : ∀ p ∈ K, rawExp G hG hGc p.1 0=p.1.2)
    (hD : ∀ p ∈ K, rawDExp G hG hGc p.1 0=ContinuousLinearMap.id ℝ E4) :
    ∃ r : ℝ, 0<r ∧ ∀ p ∈ K, ∀ v ∈ Metric.ball (0 : E4) r,
      gramError s hbar GN G hG hGc p v<1/2 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let F : K × E4 → ℝ := fun z => gramError s hbar GN G hG hGc z.1.val z.2
  have hFc : Continuous F := gramError_continuousOn s hbar GN G hG hGc K he
  have hF0 (p : K) : F (p,0)=0 :=
    gramError_zero s hbar GN G hG hGc p.val (he _ p.property) (hL _ p.property)
      (hX _ p.property) (hD _ p.property)
  let O : Set (K × E4) := {z | F z<1/2}
  have hOo : IsOpen O := isOpen_lt hFc continuous_const
  have hKO : (univ : Set K) ×ˢ ({0} : Set E4) ⊆ O := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    have hv0 : v=0 := Set.mem_singleton_iff.1 hv
    subst v
    change F (p,0)<1/2
    rw [hF0 p]
    norm_num
  obtain ⟨A,B,hAo,hBo,hKA,h0B,hAB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hOo hKO
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.1 (hBo.mem_nhds (h0B (show (0 : E4) ∈ ({0} : Set E4) by simp)))
  refine ⟨r,hr,?_⟩
  intro p hp v hv
  have hout : ((⟨p,hp⟩ : K),v) ∈ O :=
    hAB (show ((⟨p,hp⟩ : K),v) ∈ A ×ˢ B from
      ⟨hKA (show (⟨p,hp⟩ : K) ∈ univ from trivial),hrB hv⟩)
  exact hout

theorem physicalFrame_smoothAt (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : Family)
    (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) :
    ContDiffAt ℝ ∞ (physicalFrame s hbar GN) p :=
  ((actualFrame_smoothAt s hbar GN p.1 he).comp p contDiffAt_fst).clm_comp contDiffAt_snd

theorem normalExp_joint_C2At (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (v : E4) :
    ContDiffAt ℝ 2 (fun z : Family × E4 => normalExp s hbar GN G hG hGc z.1 z.2) (p,v) := by
  have hFp : ContDiffAt ℝ 2 (physicalFrame s hbar GN) p :=
    contDiffAt_infty.1 (physicalFrame_smoothAt s hbar GN p he) 2
  have hF : ContDiffAt ℝ 2 (fun z : Family × E4 => physicalFrame s hbar GN z.1) (p,v) :=
    hFp.comp (p,v) contDiffAt_fst
  have harg : ContDiffAt ℝ 2 (fun z : Family × E4 =>
      (z.1.1,physicalFrame s hbar GN z.1 z.2)) (p,v) :=
    (contDiffAt_fst.comp (p,v) contDiffAt_fst).prodMk (hF.clm_apply contDiffAt_snd)
  simpa only [normalExp,Function.comp_def] using
    (rawExp_C2 G hG hGc).contDiffAt.comp (p,v) harg

/-- ORIGINAL normal-chart applicability: ONE positive radius is chosen before
varying the source/center/reference boost or ball vector. The chart is the
actual UNCUT unit-time exponential composed with its constructed physical
orthonormal/time-oriented frame, and its spatial hypersurface is proved
spacelike on the whole common ball. No normal-domain hypothesis is an input.
-/
theorem actual_uniform_normal_chart (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set Family) (hK : IsCompact K)
    (he : ∀ p ∈ K, |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (hL : ∀ p ∈ K, FutureLorentz p.2) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
      (ρ : ℝ), 0<ρ ∧ ∀ p ∈ K, ∃ χ : OpenPartialHomeomorph E4 E4,
        χ.source=Metric.ball 0 (2*ρ) ∧
        (∀ v, χ v=normalExp s hbar GN G hG hGc p v) ∧ χ 0=p.1.2 ∧
        ContDiff ℝ 2 χ ∧ ContDiffOn ℝ 2 χ.symm χ.target ∧
        HasFDerivAt χ (physicalFrame s hbar GN p) 0 ∧
        (∀ u v, actualLowering s hbar GN p.1
          (physicalFrame s hbar GN p u) (physicalFrame s hbar GN p v)=eta u v) ∧
        0<physicalFrame s hbar GN p (basis 0) 0 ∧
        (∀ v : E4, ‖v‖≤ρ → ∀ w : E3, w≠0 →
          (1/2 : ℝ)*(∑ i,w i^2) ≤ actualLowering s hbar GN (p.1.1,χ v)
            (spatialTangent s hbar GN G hG hGc p v w)
            (spatialTangent s hbar GN G hG hGc p v w) ∧
          0<actualLowering s hbar GN (p.1.1,χ v)
            (spatialTangent s hbar GN G hG hGc p v w)
            (spatialTangent s hbar GN G hG hGc p v w)) ∧
        (∀ v : E4, ‖v‖≤ρ → ∀ t : Time,
          (unitFlow G hG hGc (p.1.1,(p.1.2,physicalFrame s hbar GN p v)) t).1=p.1.1 ∧
          HasDerivAt (realUnitFlow G hG hGc (p.1.1,(p.1.2,physicalFrame s hbar GN p v)))
            (actualSpray s hbar GN
              (unitFlow G hG hGc (p.1.1,(p.1.2,physicalFrame s hbar GN p v)) t)) t.val) := by
  let B := Prod.fst '' K
  have hBc : IsCompact B := hK.image continuous_fst
  have hBe : ∀ p ∈ B, |p.1| ≤ P6639.sourceInterval s hbar GN := by
    rintro p ⟨q,hq,rfl⟩
    exact he q hq
  obtain ⟨G,hG,hGc,U,V,hUo,hVo,hBV,hUΩ,hGF,hflow,hder⟩ :=
    actual_fourier_unit_geodesics s hbar GN B hBc hBe
  have hgerm (p : ℝ × E4) (hp : p ∈ B) :
      G =ᶠ[𝓝 (p.1,(p.2,0))] actualSpray s hbar GN := by
    have hyU : (p.1,(p.2,0)) ∈ U := by
      have h := hflow (p.1,(p.2,0)) (hBV p hp) ⟨tzero,rfl⟩
      simpa only [unitFlow_initial] using h
    filter_upwards [hUo.mem_nhds hyU] with y hy
    exact hGF hy
  have hX (p : ℝ × E4) (hp : p ∈ B) : rawExp G hG hGc p 0=p.2 := by
    have hz : G (p.1,(p.2,0))=0 := (hgerm p hp).self_of_nhds.trans
      (actualSpray_zero_velocity s hbar GN p.1 p.2)
    simp [rawExp,unitExp,unitFlow_constant G hG hGc _ hz,positionProjection]
  have hHD (p : ℝ × E4) (hp : p ∈ B) :
      HasFDerivAt (rawExp G hG hGc p) (ContinuousLinearMap.id ℝ E4) 0 :=
    actual_unitExp_velocity_derivative s hbar GN p.1 p.2
      (actual_sourceInterval_in_locus s hbar GN p.1 (hBe p hp) p.2 0)
      G hG hGc (hgerm p hp)
  have hD0 (p : ℝ × E4) (hp : p ∈ B) :
      rawDExp G hG hGc p 0=ContinuousLinearMap.id ℝ E4 :=
    (rawExp_hasFDerivAt G hG hGc p 0).unique (hHD p hp)
  have hdcont : Continuous (fun z : (ℝ × E4) × E4 => fderiv ℝ (rawExp G hG hGc z.1) z.2) := by
    have heq : (fun z : (ℝ × E4) × E4 => fderiv ℝ (rawExp G hG hGc z.1) z.2)=
        fun z => rawDExp G hG hGc z.1 z.2 := by
      funext z
      exact (rawExp_hasFDerivAt G hG hGc z.1 z.2).fderiv
    rw [heq]
    exact rawDExp_continuous G hG hGc
  let W : Set ((ℝ × E4) × E4) := {z | (z.1.1,(z.1.2,z.2)) ∈ V}
  have hWo : IsOpen W := hVo.preimage
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hBW : B ×ˢ ({0} : Set E4) ⊆ W := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    have hv0 : v=0 := Set.mem_singleton_iff.1 hv
    subst v
    exact hBV p hp
  obtain ⟨r,hr,hraw⟩ := uniform_inverse_radius (rawExp G hG hGc) hdcont
    (fun p v => (rawExp_hasFDerivAt G hG hGc p v).differentiableAt)
    B hBc (fun p hp => (hHD p hp).fderiv) W hWo hBW
  obtain ⟨rS,hrS,hS⟩ := uniform_spatial_radius s hbar GN G hG hGc K hK he
    (fun p hp => (hL p hp).1) (fun p hp => hX p.1 ⟨p,hp,rfl⟩)
    (fun p hp => hD0 p.1 ⟨p,hp,rfl⟩)
  obtain ⟨M,hM⟩ := hK.bddAbove_image (physicalFrame_continuousOn s hbar GN K he).norm
  let C := max 0 M
  have hC : 0≤C := le_max_left _ _
  have hFb (p : Family) (hp : p ∈ K) : ‖physicalFrame s hbar GN p‖≤C :=
    (hM ⟨p,hp,rfl⟩).trans (le_max_right _ _)
  let ρ := min (r/(C+1)) rS/4
  have hρ : 0<ρ := div_pos (lt_min (div_pos hr (by positivity)) hrS) (by norm_num)
  have hρr : 2*ρ<r/(C+1) := by
    have hm := min_le_left (r/(C+1)) rS
    have hp := div_pos hr (show 0<C+1 by positivity)
    dsimp [ρ]
    linarith
  have hρS : 2*ρ<rS := by
    have hm := min_le_right (r/(C+1)) rS
    dsimp [ρ]
    linarith
  have hFball (p : Family) (hp : p ∈ K) (v : E4) (hv : ‖v‖<2*ρ) :
      physicalFrame s hbar GN p v ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right]
    calc
      ‖physicalFrame s hbar GN p v‖ ≤ ‖physicalFrame s hbar GN p‖*‖v‖ :=
        (physicalFrame s hbar GN p).le_opNorm v
      _ ≤ (C+1)*‖v‖ := mul_le_mul_of_nonneg_right ((hFb p hp).trans (by linarith)) (norm_nonneg _)
      _ < (C+1)*(r/(C+1)) := mul_lt_mul_of_pos_left (hv.trans hρr) (by positivity)
      _ = r := by field_simp
  refine ⟨G,hG,hGc,ρ,hρ,?_⟩
  intro p hp
  have hpB : p.1 ∈ B := ⟨p,hp,rfl⟩
  obtain ⟨hgood,happ,χ₀,hχ₀s,hχ₀f⟩ := hraw p.1 hpB
  let L := physicalFrameEquiv s hbar GN p (he p hp) (hL p hp).1
  let χ₁ := L.toHomeomorph.toOpenPartialHomeomorph.trans χ₀
  let χ := χ₁.restrOpen (Metric.ball 0 (2*ρ)) Metric.isOpen_ball
  have hsmall : Metric.ball (0 : E4) (2*ρ) ⊆ χ₁.source := by
    intro v hv
    change v ∈ univ ∧ L v ∈ χ₀.source
    rw [hχ₀s]
    exact ⟨trivial,hFball p hp v (by simpa using hv)⟩
  have hχs : χ.source=Metric.ball 0 (2*ρ) := by
    rw [show χ.source=χ₁.source ∩ Metric.ball 0 (2*ρ) from rfl]
    exact Set.inter_eq_right.2 hsmall
  have hχf (v : E4) : χ v=normalExp s hbar GN G hG hGc p v := hχ₀f (L v)
  have hχeq : (χ : E4 → E4)=normalExp s hbar GN G hG hGc p := funext hχf
  have hχC : ContDiff ℝ 2 χ := by rw [hχeq]; exact normalExp_C2 s hbar GN G hG hGc p
  have hχbij : ∀ v ∈ χ.source, Function.Bijective (fderiv ℝ χ v) := by
    intro v hv
    have hvb : ‖v‖<2*ρ := by simpa [hχs] using hv
    have hrawv := (hgood _ (hFball p hp v hvb)).2
    have hrawD : ‖rawDExp G hG hGc p.1 (physicalFrame s hbar GN p v)-
        ContinuousLinearMap.id ℝ E4‖<1/2 := by
      simpa only [(rawExp_hasFDerivAt G hG hGc p.1 _).fderiv] using hrawv
    rw [hχeq,(normalExp_hasFDerivAt s hbar GN G hG hGc p v).fderiv]
    exact (close_identity_bijective _ hrawD).comp
      (equiv_of_pairing _ _ (physicalFrame_pairing s hbar GN p (he p hp) (hL p hp).1))
  have hχ0 : χ 0=p.1.2 := by rw [hχf]; simpa [normalExp] using hX p.1 hpB
  have hχD : HasFDerivAt χ (physicalFrame s hbar GN p) 0 := by
    rw [hχeq]
    simpa only [map_zero,hD0 p.1 hpB,ContinuousLinearMap.id_comp] using
      normalExp_hasFDerivAt s hbar GN G hG hGc p 0
  refine ⟨χ,hχs,hχf,hχ0,hχC,chart_inverse_C2 χ hχC hχbij,hχD,
    physicalFrame_pairing s hbar GN p (he p hp) (hL p hp).1,
    physicalFrame_future s hbar GN p (he p hp) (hL p hp),?_,?_⟩
  · intro v hv w hw
    have hvS : v ∈ Metric.ball 0 rS := by
      rw [Metric.mem_ball,dist_zero_right]
      exact hv.trans_lt ((by linarith : ρ<2*ρ).trans hρS)
    rw [hχf]
    exact positive_of_gram_error _ _ (hS p hp v hvS) w hw
  · intro v hv t
    have hvb : ‖v‖<2*ρ := hv.trans_lt (by linarith)
    have hyV : (p.1.1,(p.1.2,physicalFrame s hbar GN p v)) ∈ V :=
      (hgood _ (hFball p hp v hvb)).1
    exact ⟨actual_unitFlow_source_constant s hbar GN G hG hGc U hGF _ (hflow _ hyV) t,
      hder _ hyV t⟩

def recoverReferenceFrame (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : Family) : E4 →L[ℝ] E4 :=
  (actualFrame s hbar GN p.1).inverse.comp p.2

theorem recoverReferenceFrame_smoothAt (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : Family)
    (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) :
    ContDiffAt ℝ ∞ (recoverReferenceFrame s hbar GN) p := by
  have hi : (actualFrame s hbar GN p.1).IsInvertible :=
    ⟨frameEquiv _ (actual_seedGood s hbar GN p.1 he),rfl⟩
  have hF := (actualFrame_smoothAt s hbar GN p.1 he).comp p contDiffAt_fst
  exact ((hi.contDiffAt_map_inverse (n := ∞)).comp p hF).clm_comp contDiffAt_snd

theorem recoverReferenceFrame_return (s : P6614.SpinTwoSource) (hbar GN : ℝ) (p : Family)
    (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (hB : ∀ u v, actualLowering s hbar GN p.1 (p.2 u) (p.2 v)=eta u v)
    (hBt : 0<p.2 (basis 0) 0) :
    FutureLorentz (recoverReferenceFrame s hbar GN p) ∧
      physicalFrame s hbar GN (p.1,recoverReferenceFrame s hbar GN p)=p.2 := by
  let g := actualLowering s hbar GN p.1
  have hg := actual_seedGood s hbar GN p.1 he
  obtain ⟨L,hL,hret⟩ := frame_adapter_surjective g hg p.2 hB hBt
  have hi : (frame g).IsInvertible := ⟨frameEquiv g hg,rfl⟩
  have heq : recoverReferenceFrame s hbar GN p=L := by
    apply ContinuousLinearMap.ext
    intro u
    change (frame g).inverse (p.2 u)=L u
    rw [← hret]
    exact hi.inverse_apply_self (L u)
  rw [heq]
  exact ⟨hL,hret⟩

theorem spatialTangent_actual (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (v : E4) :
    HasFDerivAt (fun w : E3 => normalExp s hbar GN G hG hGc p (v+spatialInsertion w))
      (spatialTangent s hbar GN G hG hGc p v) 0 := by
  have hS : HasFDerivAt (fun w : E3 => v+spatialInsertion w) spatialInsertion 0 := by
    simpa using (hasFDerivAt_const (𝕜 := ℝ) v (0 : E3)).add spatialInsertion.hasFDerivAt
  have hF : HasFDerivAt (normalExp s hbar GN G hG hGc p)
      ((rawDExp G hG hGc p.1 (physicalFrame s hbar GN p v)).comp
        (physicalFrame s hbar GN p)) (v+spatialInsertion 0) := by
    simpa only [map_zero,add_zero] using normalExp_hasFDerivAt s hbar GN G hG hGc p v
  have h := hF.comp (0 : E3) hS
  simpa [spatialTangent,ContinuousLinearMap.comp_assoc] using h

def euclideanSpatialInsertion : EuclideanSpace ℝ (Fin 3) →L[ℝ] E4 :=
  LinearMap.mkContinuous
    { toFun := fun z => spatialInsertion (fun i => z i)
      map_add' := by
        intro u v
        have h : (fun i => (u+v) i)=(fun i => u i)+(fun i => v i) := by
          funext i; simp only [PiLp.add_apply,Pi.add_apply]
        rw [h,map_add]
      map_smul' := by
        intro t v
        have h : (fun i => (t • v) i)=t • (fun i => v i) := by
          funext i; simp only [PiLp.smul_apply,Pi.smul_apply]
        rw [h,map_smul]
        rfl }
    1 (by intro z; simpa using spatialInsertion_euclidean_bound z)

theorem euclideanSpatialInsertion_injective : Injective euclideanSpatialInsertion := by
  intro u v huv
  ext i
  exact congrFun huv i.succ

/-- The actual Euclidean reference ball, including its boundary, lies inside
the earned normal chart. This retains the original physical radius convention
and gives a genuinely injective spatial geodesic parameterization. -/
theorem actual_spatial_ball_chart (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (ρ : ℝ) (hρ : 0<ρ) (χ : OpenPartialHomeomorph E4 E4)
    (hχs : χ.source=Metric.ball 0 (2*ρ))
    (hχf : ∀ v, χ v=normalExp s hbar GN G hG hGc p v) :
    InjOn (fun z : EuclideanSpace ℝ (Fin 3) =>
      normalExp s hbar GN G hG hGc p (euclideanSpatialInsertion z)) (Metric.closedBall 0 ρ) ∧
      ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) =>
        normalExp s hbar GN G hG hGc p (euclideanSpatialInsertion z)) := by
  constructor
  · intro u hu v hv huv
    have hsource (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ Metric.closedBall 0 ρ) :
        euclideanSpatialInsertion z ∈ χ.source := by
      rw [hχs,Metric.mem_ball,dist_zero_right]
      have hzn : ‖z‖≤ρ := by simpa using hz
      exact (spatialInsertion_euclidean_bound z).trans_lt (hzn.trans_lt (by linarith))
    apply euclideanSpatialInsertion_injective
    apply χ.injOn (hsource u hu) (hsource v hv)
    simpa only [hχf] using huv
  · exact (normalExp_C2 s hbar GN G hG hGc p).comp euclideanSpatialInsertion.contDiff

theorem physical_radius_normalization (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (p : Family) (he : |p.1.1| ≤ P6639.sourceInterval s hbar GN) (hL : Lorentz p.2)
    (z : EuclideanSpace ℝ (Fin 3)) :
    actualLowering s hbar GN p.1
      (physicalFrame s hbar GN p (euclideanSpatialInsertion z))
      (physicalFrame s hbar GN p (euclideanSpatialInsertion z))=‖z‖^2 := by
  rw [physicalFrame_pairing s hbar GN p he hL,EuclideanSpace.norm_sq_eq]
  simp [eta,sign,euclideanSpatialInsertion,spatialInsertion,Fin.sum_univ_succ,
    Real.norm_eq_abs,smul_eq_mul,pow_two]

/-- Direct original small-ball return, on every closed Euclidean reference
ball up to one common positive radius. Injectivity and actual spacelikeness
are outputs of the constructed normal chart, not supplied hypotheses. -/
theorem actual_uniform_spatial_ball_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set Family) (hK : IsCompact K)
    (he : ∀ p ∈ K, |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (hL : ∀ p ∈ K, FutureLorentz p.2) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
      (ρ : ℝ), 0<ρ ∧ ∀ p ∈ K,
        InjOn (fun z : EuclideanSpace ℝ (Fin 3) =>
          normalExp s hbar GN G hG hGc p (euclideanSpatialInsertion z)) (Metric.closedBall 0 ρ) ∧
        ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) =>
          normalExp s hbar GN G hG hGc p (euclideanSpatialInsertion z)) ∧
        (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ, ∀ w : E3, w≠0 →
          0<actualLowering s hbar GN
            (p.1.1,normalExp s hbar GN G hG hGc p (euclideanSpatialInsertion z))
            (spatialTangent s hbar GN G hG hGc p (euclideanSpatialInsertion z) w)
            (spatialTangent s hbar GN G hG hGc p (euclideanSpatialInsertion z) w)) ∧
        (∀ z : EuclideanSpace ℝ (Fin 3), actualLowering s hbar GN p.1
          (physicalFrame s hbar GN p (euclideanSpatialInsertion z))
          (physicalFrame s hbar GN p (euclideanSpatialInsertion z))=‖z‖^2) := by
  obtain ⟨G,hG,hGc,ρ,hρ,hret⟩ := actual_uniform_normal_chart s hbar GN K hK he hL
  refine ⟨G,hG,hGc,ρ,hρ,?_⟩
  intro p hp
  obtain ⟨χ,hχs,hχf,hχ0,hχC,hχi,hχD,hpair,hfuture,hspace,hODE⟩ := hret p hp
  have hball := actual_spatial_ball_chart s hbar GN G hG hGc p ρ hρ χ hχs hχf
  refine ⟨hball.1,hball.2,?_,physical_radius_normalization s hbar GN p (he p hp) (hL p hp).1⟩
  intro z hz w hw
  have hzn : ‖z‖≤ρ := by simpa using hz
  have hv : ‖euclideanSpatialInsertion z‖≤ρ := (spatialInsertion_euclidean_bound z).trans hzn
  have h := (hspace (euclideanSpatialInsertion z) hv w hw).2
  simpa only [hχf] using h

/-- Unit-timelike-u formulation of the original P6515 convention. A complete
reference triad is constructed by one rotation-free boost, rather than assumed.
The preceding Family theorem also retains every independently chosen tangent
rotation/boost in an arbitrary compact family. -/
theorem actual_uniform_unit_tangent_chart (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set ((ℝ × E4) × E4)) (hK : IsCompact K)
    (he : ∀ p ∈ K, |p.1.1| ≤ P6639.sourceInterval s hbar GN)
    (hu : ∀ p ∈ K, eta p.2 p.2=-1 ∧ 0<p.2 0) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
      (ρ : ℝ), 0<ρ ∧ ∀ p ∈ K, ∃ χ : OpenPartialHomeomorph E4 E4,
        χ.source=Metric.ball 0 (2*ρ) ∧ χ 0=p.1.2 ∧ ContDiff ℝ 2 χ ∧
        ContDiffOn ℝ 2 χ.symm χ.target ∧
        (∀ v, χ v=normalExp s hbar GN G hG hGc (p.1,referenceBoost p.2) v) ∧
        actualLowering s hbar GN p.1
          (actualFrame s hbar GN p.1 p.2) (actualFrame s hbar GN p.1 p.2)=-1 ∧
        0<actualFrame s hbar GN p.1 p.2 0 ∧
        (∀ v : E4, ‖v‖≤ρ → ∀ w : E3, w≠0 →
          0<actualLowering s hbar GN (p.1.1,χ v)
            (spatialTangent s hbar GN G hG hGc (p.1,referenceBoost p.2) v w)
            (spatialTangent s hbar GN G hG hGc (p.1,referenceBoost p.2) v w)) := by
  let F : ((ℝ × E4) × E4) → Family := fun p => (p.1,referenceBoost p.2)
  have hF : ContinuousOn F K := by
    intro p hp
    exact (continuousAt_fst.prodMk
      ((referenceBoost_smoothAt p.2 (hu p hp).2).continuousAt.comp continuousAt_snd)).continuousWithinAt
  let J := F '' K
  have hJ : IsCompact J := hK.image_of_continuousOn hF
  have heJ : ∀ p ∈ J, |p.1.1|≤P6639.sourceInterval s hbar GN := by
    rintro p ⟨q,hq,rfl⟩
    exact he q hq
  have hLJ : ∀ p ∈ J, FutureLorentz p.2 := by
    rintro p ⟨q,hq,rfl⟩
    exact referenceBoost_lorentz q.2 (hu q hq).1 (hu q hq).2
  obtain ⟨G,hG,hGc,ρ,hρ,hret⟩ := actual_uniform_normal_chart s hbar GN J hJ heJ hLJ
  refine ⟨G,hG,hGc,ρ,hρ,?_⟩
  intro p hp
  obtain ⟨χ,hχs,hχf,hχ0,hχC,hχi,hχD,hpair,hfuture,hspace,hODE⟩ := hret (F p) ⟨p,hp,rfl⟩
  have hclock : physicalFrame s hbar GN (F p) (basis 0)=actualFrame s hbar GN p.1 p.2 := by
    simp [physicalFrame,F,referenceBoost_time_column]
  have hnorm := hpair (basis 0) (basis 0)
  rw [hclock] at hnorm
  have heta : eta (basis 0) (basis 0)=-1 := by simp [eta,sign,basis,Fin.sum_univ_succ]
  rw [heta] at hnorm
  rw [hclock] at hfuture
  refine ⟨χ,hχs,hχ0,hχC,hχi,hχf,hnorm,hfuture,?_⟩
  intro v hv w hw
  exact (hspace v hv w hw).2

end SixBirdsQGGR.Continuum.P6656

end
