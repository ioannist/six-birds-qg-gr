import Lean.Util.CollectAxioms
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import SixBirdsQGGR.Continuum.ActualUniformNormalChart
import SixBirdsQGGR.Continuum.ActualWeightedBallReturn
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace


/-! P6674Implicit: In-packet compact-parameter IFT component, adapted from the UNQUALIFIED P6664 candidate.
No compiler, tests, agents or review are run in this lane. ROOT qualifies.
The label parameter varies only the original fixed source's actual compact
center/frame/radius family. The independent law is ordinary joint C1 and an
independently positive radius derivative; no radius/volume solution is a field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter Function
open scoped Topology ContDiff Manifold

namespace SixBirdsQGGR.Continuum.P6674Implicit

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

def radiusPartial (V : (P × ℝ) × ℝ → ℝ) (a : P × ℝ) (q : ℝ) : ℝ :=
  fderiv ℝ V (a,q) (0,1)

private theorem radius_derivative (V : (P × ℝ) × ℝ → ℝ)
    (hV : ContDiff ℝ 1 V) (a : P × ℝ) (q : ℝ) :
    HasDerivAt (fun q => V (a,q)) (radiusPartial V a q) q := by
  exact (hV.differentiable_one (a,q)).hasFDerivAt.comp_hasDerivAt q
    ((hasDerivAt_const q a).prodMk (hasDerivAt_id q))

/-- Actual derivative positivity is spread over ONE compact parameter
collar by the tube lemma, before any root is chosen. -/
private theorem uniform_positive_collar (V : (P × ℝ) × ℝ → ℝ)
    (hV : ContDiff ℝ 1 V) (K : Set P) (hK : IsCompact K)
    (hpos : ∀ p∈K,0<radiusPartial V (p,0) 1) (β : ℝ) (hβ : 0<β) :
    ∃ (N : Set P) (δ : ℝ),IsOpen N ∧ K⊆N ∧ 0<δ ∧ δ≤1/2 ∧ δ≤β ∧
      ∀ p∈N,∀ e∈Ioo (-δ) δ,∀ q∈Ioo (1-δ) (1+δ),
        0<radiusPartial V (p,e) q := by
  let f : P × (ℝ × ℝ) → ℝ := fun z => radiusPartial V (z.1,z.2.1) z.2.2
  have hf : Continuous f :=
    ((hV.continuous_fderiv (by norm_num)).comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))).clm_apply continuous_const
  let O : Set (P × (ℝ × ℝ)) := {z | 0<f z}
  have hO : IsOpen O := isOpen_lt continuous_const hf
  have hKO : K ×ˢ ({((0:ℝ),(1:ℝ))} : Set (ℝ × ℝ)) ⊆ O := by
    rintro ⟨p,e,q⟩ ⟨hp,heq⟩
    have heq' : (e,q)=(0,1) := Set.mem_singleton_iff.1 heq
    cases heq'
    exact hpos p hp
  obtain ⟨N,W,hNo,hWo,hKN,h0W,hNW⟩ := generalized_tube_lemma hK isCompact_singleton hO hKO
  have h01W : ((0:ℝ),(1:ℝ))∈W := h0W (by simp)
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.1 (hWo.mem_nhds h01W)
  let δ : ℝ := min a (min (1/2) β)
  have hδ : 0<δ := lt_min ha (lt_min (by norm_num) hβ)
  refine ⟨N,δ,hNo,hKN,hδ,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro p hp e he q hq
  change (p,(e,q))∈O
  apply hNW
  refine ⟨hp,hball ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  have he' : |e-0|<a := by
    simpa only [sub_zero] using (abs_lt.2 he).trans_le (min_le_left _ _)
  have hq' : |q-1|<a := (abs_lt.2 ⟨by linarith [hq.1],by linarith [hq.2]⟩).trans_le
    (min_le_left _ _)
  exact max_lt_iff.2 ⟨he',hq'⟩

/-- ONE joint root branch on ONE common source interval. The branch is
chosen as the unique actual volume root in a common radius band, then proved
joint C1 by local IFT identification. No per-label radius cases are inputs. -/
private theorem compact_parameter_implicit_volume
    (V : (P × ℝ) × ℝ → ℝ) (hV : ContDiff ℝ 1 V)
    (K : Set P) (hK : IsCompact K)
    (href : ∀ p,V ((p,0),1)=0)
    (hpos : ∀ p∈K,0<radiusPartial V (p,0) 1) (β : ℝ) (hβ : 0<β) :
    ∃ (N : Set P) (ε δ : ℝ) (Q : P × ℝ → ℝ),
      IsOpen N ∧ K⊆N ∧ 0<ε ∧ 0<δ ∧ δ≤1/2 ∧ δ≤β ∧
      ContDiffOn ℝ 1 Q (N ×ˢ Ioo (-ε) ε) ∧
      (∀ p∈N,Q (p,0)=1) ∧
      (∀ p∈N,∀ e∈Ioo (-ε) ε,
        Q (p,e)∈Ioo (1-δ/2) (1+δ/2) ∧ V ((p,e),Q (p,e))=0) ∧
      (∀ p∈N,∀ e∈Ioo (-ε) ε,∀ q∈Ioo (1-δ) (1+δ),
        V ((p,e),q)=0 → q=Q (p,e)) := by
  classical
  obtain ⟨N₀,δ,hN₀o,hKN₀,hδ,hδle,hδβ,hpositive⟩ :=
    uniform_positive_collar V hV K hK hpos β hβ
  let J := Ioo (1-δ) (1+δ)
  have hmono (p : P) (hp : p∈N₀) (e : ℝ) (he : e∈Ioo (-δ) δ) :
      StrictMonoOn (fun q => V ((p,e),q)) J := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (hV.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    intro q hq
    change 0 < deriv (fun q : ℝ => V ((p,e),q)) q
    rw [(radius_derivative V hV (p,e) q).deriv]
    exact hpositive p hp e he q (interior_subset hq)
  let qLow : ℝ := 1-δ/2
  let qHigh : ℝ := 1+δ/2
  have hqLow : qLow∈J := by constructor <;> dsimp [qLow,J] <;> linarith
  have hqHigh : qHigh∈J := by constructor <;> dsimp [qHigh,J] <;> linarith
  have h1J : (1:ℝ)∈J := by constructor <;> dsimp [J] <;> linarith
  have hqorder : qLow<qHigh := by dsimp [qLow,qHigh];linarith
  have hsign (p : P) (hp : p∈K) : V ((p,0),qLow)<0 ∧ 0<V ((p,0),qHigh) := by
    have hm := hmono p (hKN₀ hp) 0 ⟨by linarith,by linarith⟩
    constructor
    · simpa only [href p] using hm hqLow h1J (by dsimp [qLow];linarith)
    · simpa only [href p] using hm h1J hqHigh (by dsimp [qHigh];linarith)
  let O : Set (P × ℝ) := {a | V (a,qLow)<0 ∧ 0<V (a,qHigh)}
  have hOo : IsOpen O :=
    (isOpen_lt (hV.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const).inter
      (isOpen_lt continuous_const (hV.continuous.comp (continuous_id.prodMk continuous_const)))
  have hKO : K ×ˢ ({(0:ℝ)} : Set ℝ)⊆O := by
    rintro ⟨p,e⟩ ⟨hp,he⟩
    have he':e=0:=Set.mem_singleton_iff.1 he
    subst e
    exact hsign p hp
  obtain ⟨N₁,I,hN₁o,hIo,hKN₁,h0I,hNI⟩ := generalized_tube_lemma hK isCompact_singleton hOo hKO
  have h0Iactual : (0:ℝ)∈I := h0I (by simp)
  obtain ⟨η,hη,hηI⟩ := Metric.mem_nhds_iff.1 (hIo.mem_nhds h0Iactual)
  let N := N₀∩N₁
  let ε : ℝ := min δ η
  let D : Set (P × ℝ) := N ×ˢ Ioo (-ε) ε
  have hε : 0<ε := lt_min hδ hη
  have hNo : IsOpen N := hN₀o.inter hN₁o
  have hDo : IsOpen D := hNo.prod isOpen_Ioo
  have heδ {e : ℝ} (he : e∈Ioo (-ε) ε) : e∈Ioo (-δ) δ := by
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left δ η)) he.1,
      lt_of_lt_of_le he.2 (min_le_left δ η)⟩
  have hesign (p : P) (hp : p∈N) (e : ℝ) (he : e∈Ioo (-ε) ε) :
      V ((p,e),qLow)<0 ∧ 0<V ((p,e),qHigh) := by
    apply hNI ⟨hp.2,hηI ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_lt.2 he).trans_le (min_le_right _ _)
  have hroot (a : P × ℝ) (ha : a∈D) :
      ∃ q∈Ioo qLow qHigh,V (a,q)=0 := by
    have hs := hesign a.1 ha.1 a.2 ha.2
    exact intermediate_value_Ioo hqorder.le
      (hV.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        ⟨hs.1,hs.2⟩
  let Q : P × ℝ → ℝ := fun a => if ha:a∈D then (hroot a ha).choose else 1
  have hQ (a : P × ℝ) (ha : a∈D) : Q a∈Ioo qLow qHigh ∧ V (a,Q a)=0 := by
    dsimp only [Q]
    rw [dif_pos ha]
    exact (hroot a ha).choose_spec
  have hQJ (a : P × ℝ) (ha : a∈D) : Q a∈J := by
    have hq := (hQ a ha).1
    exact ⟨hqLow.1.trans hq.1,hq.2.trans hqHigh.2⟩
  have hQuniq (a : P × ℝ) (ha : a∈D) (q : ℝ) (hq : q∈J) (hz : V (a,q)=0) : q=Q a := by
    exact (hmono a.1 ha.1.1 a.2 (heδ ha.2)).injOn hq (hQJ a ha)
      (hz.trans (hQ a ha).2.symm)
  have hQc : ContDiffOn ℝ 1 Q D := by
    apply hDo.contDiffOn_iff.2
    intro a ha
    let q := Q a
    let L := fderiv ℝ V (a,q)
    have hd := (hV.differentiable_one (a,q)).hasFDerivAt
    have hb : 0<radiusPartial V a q := hpositive a.1 ha.1.1 a.2 (heδ ha.2) q (hQJ a ha)
    have hs (t : ℝ) : L (0,t)=t*radiusPartial V a q := by
      rw [show ((0:P × ℝ),t)=t • ((0:P × ℝ),(1:ℝ)) by simp,map_smul]
      rfl
    have hi : IsContDiffImplicitAt 1 V L (a,q) := by
      refine ⟨hd,hV.contDiffAt,?_,by norm_num⟩
      constructor
      · intro x y hxy
        have h : x*radiusPartial V a q=y*radiusPartial V a q := by
          simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,hs] using hxy
        exact mul_right_cancel₀ hb.ne' h
      · intro y
        refine ⟨y/radiusPartial V a q,?_⟩
        simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,hs]
        exact div_mul_cancel₀ _ hb.ne'
    have hφ₀ : hi.implicitFunction a=q := hi.eventually_implicitFunction_apply_eq.self_of_nhds rfl
    have hφc : ContDiffAt ℝ 1 hi.implicitFunction a := hi.contDiffAt_implicitFunction
    have hφJ : ∀ᶠ b in 𝓝 a,hi.implicitFunction b∈J :=
      hφc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hφ₀];exact hQJ a ha))
    have hev : Q=ᶠ[𝓝 a] hi.implicitFunction := by
      filter_upwards [hDo.mem_nhds ha,hφJ,hi.apply_implicitFunction] with b hbD hbJ hbV
      apply (hQuniq b hbD (hi.implicitFunction b) hbJ ?_).symm
      exact hbV.trans (hQ a ha).2
    exact hφc.congr_of_eventuallyEq hev
  refine ⟨N,ε,δ,Q,hNo,fun p hp=>⟨hKN₀ hp,hKN₁ hp⟩,hε,hδ,hδle,hδβ,hQc,?_,?_,?_⟩
  · intro p hp
    apply (hQuniq (p,0) ⟨hp,by constructor <;> linarith⟩ 1 h1J (href p)).symm
  · intro p hp e he
    exact hQ (p,e) ⟨hp,he⟩
  · intro p hp e he q hq hz
    exact hQuniq (p,e) ⟨hp,he⟩ q hq hz

def sourcePartial (W : (P × ℝ) × ℝ → ℝ) (p : P) (R : ℝ) : ℝ :=
  fderiv ℝ W ((p,0),R) ((0,1),0)

def normalizedVolume (W : (P × ℝ) × ℝ → ℝ) (r : P → ℝ)
    (z : (P × ℝ) × ℝ) : ℝ :=
  W (z.1,r z.1.1*z.2)-W ((z.1.1,0),r z.1.1)

/-- Actual geometric-volume return. W is the SAME jointly C1 volume
functional and r the reference radius, not a target-valued radius field.
Only its independently positive physical radius derivative is admitted.
The normalized-root construction returns ONE joint/local C1 actual radius
branch on ONE common source interval, with exact volume and its source jet.
The prescribed beta retains the original positive normal-domain margin. -/
private theorem compact_actual_volume_radius
    (W : (P × ℝ) × ℝ → ℝ) (hW : ContDiff ℝ 1 W)
    (r : P → ℝ) (hr : ContDiff ℝ 1 r) (K : Set P) (hK : IsCompact K)
    (hrpos : ∀ p∈K,0<r p)
    (hpos : ∀ p∈K,0<radiusPartial W (p,0) (r p)) (β : ℝ) (hβ : 0<β) :
    ∃ (N : Set P) (ε δ : ℝ) (R : P × ℝ → ℝ),
      IsOpen N ∧ K⊆N ∧ 0<ε ∧ 0<δ ∧ δ≤1/2 ∧ δ≤β ∧
      ContDiffOn ℝ 1 R (N ×ˢ Ioo (-ε) ε) ∧
      (∀ p∈N,R (p,0)=r p) ∧
      (∀ p∈N,∀ e∈Ioo (-ε) ε,W ((p,e),R (p,e))=W ((p,0),r p)) ∧
      (∀ p∈K,∀ e∈Ioo (-ε) ε,0<R (p,e) ∧ |R (p,e)/r p-1|<δ/2) ∧
      (∀ p∈K,HasDerivAt (fun e=>R (p,e))
        (-sourcePartial W p (r p)/radiusPartial W (p,0) (r p)) 0) ∧
      (∀ p∈K,∀ e∈Ioo (-ε) ε,∀ T:ℝ,|T/r p-1|<δ →
        W ((p,e),T)=W ((p,0),r p) → T=R (p,e)) := by
  let V := normalizedVolume W r
  have hρ : ContDiff ℝ 1 (fun z : (P × ℝ) × ℝ=>r z.1.1) :=
    hr.comp (contDiff_fst.comp contDiff_fst)
  have hV : ContDiff ℝ 1 V :=
    (hW.comp (contDiff_fst.prodMk (hρ.mul contDiff_snd))).sub
      (hW.comp (((contDiff_fst.comp contDiff_fst).prodMk contDiff_const).prodMk hρ))
  have href (p : P) : V ((p,0),1)=0 := by simp [V,normalizedVolume]
  have hVp (p : P) : radiusPartial V (p,0) 1=
      r p*radiusPartial W (p,0) (r p) := by
    have hp := (hasDerivAt_const (1:ℝ) (p,(0:ℝ))).prodMk
      ((hasDerivAt_id (1:ℝ)).const_mul (r p))
    have hd := ((hW.differentiable_one ((p,0),r p*(1:ℝ))).hasFDerivAt.comp_hasDerivAt (1:ℝ) hp).sub
        (hasDerivAt_const (1:ℝ) (W ((p,0),r p)))
    simp only [id_eq,mul_one] at hd
    have hv : HasDerivAt (fun q=>V ((p,0),q))
        (r p*radiusPartial W (p,0) (r p)) 1 := by
      convert hd using 1
      change r p*radiusPartial W (p,0) (r p) =
        (fderiv ℝ W ((p,0),r p)) (((0:P),(0:ℝ)),r p)-0
      rw [show (((0:P),(0:ℝ)),r p)=(r p) • (((0:P),(0:ℝ)),(1:ℝ)) by simp,map_smul]
      simp only [radiusPartial,smul_eq_mul,sub_zero] <;> rfl
    exact (radius_derivative V hV (p,0) 1).unique hv
  have hVpos (p : P) (hp : p∈K) : 0<radiusPartial V (p,0) 1 := by
    rw [hVp]
    exact mul_pos (hrpos p hp) (hpos p hp)
  obtain ⟨N,ε,δ,Q,hNo,hKN,hε,hδ,hδle,hδβ,hQc,hQ₀,hQroot,hQuniq⟩ :=
    compact_parameter_implicit_volume V hV K hK href hVpos β hβ
  let R : P × ℝ → ℝ := fun a=>r a.1*Q a
  let D : Set (P × ℝ) := N ×ˢ Ioo (-ε) ε
  have hDo : IsOpen D := hNo.prod isOpen_Ioo
  have hRc : ContDiffOn ℝ 1 R D := (hr.comp contDiff_fst).contDiffOn.mul hQc
  have hR₀ (p : P) (hp : p∈N) : R (p,0)=r p := by simp only [R,hQ₀ p hp,mul_one]
  have hfix (p : P) (hp : p∈N) (e : ℝ) (he : e∈Ioo (-ε) ε) :
      W ((p,e),R (p,e))=W ((p,0),r p) := by
    exact sub_eq_zero.1 (hQroot p hp e he).2
  refine ⟨N,ε,δ,R,hNo,hKN,hε,hδ,hδle,hδβ,hRc,hR₀,hfix,?_,?_,?_⟩
  · intro p hp e he
    have hq := (hQroot p (hKN hp) e he).1
    have hqpos : 0<Q (p,e) := by linarith [hδle,hq.1]
    refine ⟨mul_pos (hrpos p hp) hqpos,?_⟩
    change |(r p*Q (p,e))/r p-1|<δ/2
    rw [mul_div_cancel_left₀ _ (hrpos p hp).ne']
    exact abs_lt.2 ⟨by linarith [hq.1],by linarith [hq.2]⟩
  · intro p hp
    have hpD : (p,(0:ℝ))∈D := ⟨hKN hp,by constructor <;> linarith⟩
    have hRlocal : ContDiffAt ℝ 1 (fun e=>R (p,e)) 0 :=
      (hRc.contDiffAt (hDo.mem_nhds hpD)).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    have hRd := (hRlocal.differentiableAt (by norm_num)).hasDerivAt
    let d := deriv (fun e=>R (p,e)) 0
    have hpath := ((hasDerivAt_const (0:ℝ) p).prodMk (hasDerivAt_id (0:ℝ))).prodMk hRd
    have hd := (hW.differentiable_one ((p,0),R (p,0))).hasFDerivAt.comp_hasDerivAt (0:ℝ) hpath
    simp only [hR₀ p (hKN hp)] at hd
    have hder : HasDerivAt (fun e=>W ((p,e),R (p,e)))
        (sourcePartial W p (r p)+d*radiusPartial W (p,0) (r p)) 0 := by
      convert hd using 1
      change sourcePartial W p (r p)+d*radiusPartial W (p,0) (r p)=
        (fderiv ℝ W ((p,0),r p)) (((0:P),(1:ℝ)),d)
      rw [show (((0:P),(1:ℝ)),d)=(((0:P),(1:ℝ)),(0:ℝ))+d • (((0:P),(0:ℝ)),(1:ℝ)) by
        ext <;> simp,map_add,map_smul]
      rfl
    have hev : (fun e=>W ((p,e),R (p,e)))=ᶠ[𝓝 (0:ℝ)]
        (fun _=>W ((p,0),r p)) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -ε<(0:ℝ)) hε] with e he
      exact hfix p (hKN hp) e he
    have hz : sourcePartial W p (r p)+d*radiusPartial W (p,0) (r p)=0 :=
      hder.unique ((hasDerivAt_const (0:ℝ) (W ((p,0),r p))).congr_of_eventuallyEq hev)
    have hdval : d= -sourcePartial W p (r p)/radiusPartial W (p,0) (r p) := by
      apply (eq_div_iff (hpos p hp).ne').2
      linarith
    simpa only [d,hdval] using hRd
  · intro p hp e he T hT hvol
    have hq : T/r p∈Ioo (1-δ) (1+δ) := by
      have hh:=abs_lt.1 hT
      constructor <;> linarith [hh.1,hh.2]
    have hz : V ((p,e),T/r p)=0 := by
      unfold V normalizedVolume
      rw [mul_div_cancel₀ _ (hrpos p hp).ne',hvol,sub_self]
    have hqeq:=hQuniq p (hKN hp) e he (T/r p) hq hz
    have hm:=congrArg (fun q:ℝ=>r p*q) hqeq
    simpa only [R,mul_div_cancel₀ _ (hrpos p hp).ne'] using hm

private theorem compact_C1_extension {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (f : Y → ℝ) (Ω : Set Y) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (K : Set Y) (hK : IsCompact K) (hKΩ : K⊆Ω) :
    ∃ (g : Y → ℝ) (U : Set Y),ContDiff ℝ 1 g ∧ IsOpen U ∧ K⊆U ∧ U⊆Ω ∧ EqOn g f U := by
  classical
  obtain ⟨V,hVo,hKV,hVΩ,hVc⟩ := exists_open_between_and_isCompact_closure hK hΩ hKΩ
  obtain ⟨χ,hχ,hχzero,hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I:=𝓘(ℝ,Y))
      (s:=K) (t:=V) (n:=(⊤:ℕ∞)) hK.isClosed
        (by simpa [hVo.interior_eq] using hKV)
  have hχc : ContDiff ℝ 1 (fun y=>χ y) := χ.contMDiff.contDiff.of_le (by simp)
  obtain ⟨U,hUo,hKU,hUχ⟩ := eventually_nhdsSet_iff_exists.1 hχ
  let g : Y → ℝ := fun y=>χ y*f y
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy:y∈closure V
    · exact hχc.contDiffAt.mul (hf.contDiffAt (hΩ.mem_nhds (hVΩ hy)))
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
      have hzV:z∉V:=fun h=>hz (subset_closure h)
      simp [g,hχzero z hzV]
  exact ⟨g,U∩Ω,hg,hUo.inter hΩ,fun y hy=>⟨hKU hy,hKΩ hy⟩,
    inter_subset_right,by intro y hy;simp [g,hUχ y hy.1]⟩

/-- LOCAL ACTUAL-VOLUME ENDPOINT. Actual joint C1 is needed only on its
original open normal domain. A scalar cutoff is eliminated from every
equation and source derivative. ONE common epsilon and ONE joint/local C1
radius branch cover the entire original compact label family. -/
theorem local_compact_actual_volume_radius
    (W : (P × ℝ) × ℝ → ℝ) (Ω : Set ((P × ℝ) × ℝ)) (hΩ : IsOpen Ω)
    (hW : ContDiffOn ℝ 1 W Ω) (r : P → ℝ) (hr : ContDiff ℝ 1 r)
    (K : Set P) (hK : IsCompact K) (hrpos : ∀ p∈K,0<r p)
    (hbase : ∀ p∈K,((p,0),r p)∈Ω)
    (hpos : ∀ p∈K,0<radiusPartial W (p,0) (r p)) (β : ℝ) (hβ : 0<β) :
    ∃ (N : Set P) (ε δ : ℝ) (R : P × ℝ → ℝ),
      IsOpen N ∧ K⊆N ∧ 0<ε ∧ 0<δ ∧ δ≤1/2 ∧ δ≤β ∧
      ContDiffOn ℝ 1 R (N ×ˢ Ioo (-ε) ε) ∧
      (∀ p∈N,R (p,0)=r p) ∧
      (∀ p∈K,∀ e∈Ioo (-ε) ε,
        ((p,e),R (p,e))∈Ω ∧ W ((p,e),R (p,e))=W ((p,0),r p)) ∧
      (∀ p∈K,∀ e∈Ioo (-ε) ε,0<R (p,e) ∧ |R (p,e)/r p-1|<δ/2) ∧
      (∀ p∈K,HasDerivAt (fun e=>R (p,e))
        (-sourcePartial W p (r p)/radiusPartial W (p,0) (r p)) 0) ∧
      (∀ p∈K,∀ e∈Ioo (-ε) ε,∀ T:ℝ,|T/r p-1|<δ →
        W ((p,e),T)=W ((p,0),r p) → T=R (p,e)) := by
  let B : P → (P × ℝ) × ℝ := fun p=>((p,0),r p)
  have hB : Continuous B := (continuous_id.prodMk continuous_const).prodMk hr.continuous
  let L := B '' K
  have hL : IsCompact L := hK.image hB
  have hLΩ : L⊆Ω := by rintro z ⟨p,hp,rfl⟩;exact hbase p hp
  obtain ⟨Z,U,hZ,hUo,hLU,hUΩ,hZW⟩ := compact_C1_extension W Ω hΩ hW L hL hLΩ
  have hder (p : P) (hp : p∈K) : fderiv ℝ Z ((p,0),r p)=fderiv ℝ W ((p,0),r p) := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hUo.mem_nhds (hLU ⟨p,hp,rfl⟩)] with z hz
    exact hZW hz
  have hZpos (p : P) (hp : p∈K) : 0<radiusPartial Z (p,0) (r p) := by
    unfold radiusPartial
    rw [hder p hp]
    exact hpos p hp
  let A : P × (ℝ × ℝ) → (P × ℝ) × ℝ := fun z=>((z.1,z.2.1),r z.1*z.2.2)
  have hA : Continuous A :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      ((hr.continuous.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
  let O := A ⁻¹' U
  have hOo : IsOpen O := hUo.preimage hA
  have hKO : K ×ˢ ({((0:ℝ),(1:ℝ))} : Set (ℝ × ℝ))⊆O := by
    rintro ⟨p,e,q⟩ ⟨hp,heq⟩
    have heq':(e,q)=(0,1):=Set.mem_singleton_iff.1 heq
    cases heq'
    change ((p,0),r p*(1:ℝ))∈U
    simpa only [B,mul_one] using hLU ⟨p,hp,rfl⟩
  obtain ⟨N₀,J,hN₀o,hJo,hKN₀,h0J,hNJ⟩ := generalized_tube_lemma hK isCompact_singleton hOo hKO
  have h01J : ((0:ℝ),(1:ℝ))∈J := h0J (by simp)
  obtain ⟨η,hη,hηJ⟩ := Metric.mem_nhds_iff.1 (hJo.mem_nhds h01J)
  obtain ⟨N₁,ε₁,δ,R,hN₁o,hKN₁,hε₁,hδ,hδle,hδcap,hRc,hR₀,hfix,hbound,hjet,huniq⟩ :=
    compact_actual_volume_radius Z hZ r hr K hK hrpos hZpos (min β η) (lt_min hβ hη)
  let N := N₀∩N₁
  let ε := min ε₁ η
  have hε : 0<ε := lt_min hε₁ hη
  have hδβ : δ≤β := hδcap.trans (min_le_left _ _)
  have hδη : δ≤η := hδcap.trans (min_le_right _ _)
  have he₁ {e : ℝ} (he : e∈Ioo (-ε) ε) : e∈Ioo (-ε₁) ε₁ := by
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε₁ η)) he.1,
      lt_of_lt_of_le he.2 (min_le_left ε₁ η)⟩
  have hpoint (p : P) (hp : p∈K) (e T : ℝ) (he : e∈Ioo (-ε) ε)
      (hT : |T/r p-1|<δ) : ((p,e),T)∈U := by
    have hq : (e,T/r p)∈Metric.ball ((0:ℝ),(1:ℝ)) η := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero]
      exact max_lt_iff.2 ⟨(abs_lt.2 he).trans_le (min_le_right _ _),hT.trans_le hδη⟩
    have hU : (p,(e,T/r p))∈O := hNJ ⟨hKN₀ hp,hηJ hq⟩
    change ((p,e),r p*(T/r p))∈U at hU
    have hc : r p*(T/r p)=T := by field_simp [(hrpos p hp).ne']
    simpa only [hc] using hU
  refine ⟨N,ε,δ,R,hN₀o.inter hN₁o,fun p hp=>⟨hKN₀ hp,hKN₁ hp⟩,
    hε,hδ,hδle,hδβ,hRc.mono (fun a ha=>⟨ha.1.2,he₁ ha.2⟩),
      fun p hp=>hR₀ p hp.2,?_,?_,?_,?_⟩
  · intro p hp e he
    have hb:=hbound p hp e (he₁ he)
    have hU:=hpoint p hp e (R (p,e)) he (hb.2.trans (by linarith))
    refine ⟨hUΩ hU,?_⟩
    exact (hZW hU).symm.trans ((hfix p (hKN₁ hp) e (he₁ he)).trans (hZW (hLU ⟨p,hp,rfl⟩)))
  · intro p hp e he
    exact hbound p hp e (he₁ he)
  · intro p hp
    simpa only [sourcePartial,radiusPartial,hder p hp] using hjet p hp
  · intro p hp e he T hT hv
    apply huniq p hp e (he₁ he) T hT
    exact (hZW (hpoint p hp e T he hT)).trans
      (hv.trans (hZW (hLU ⟨p,hp,rfl⟩)).symm)

end SixBirdsQGGR.Continuum.P6674Implicit
end



/-! P6674 actual normal-chart applicability construction. Proposed source;
ROOT alone compiles and qualifies. All normal-domain, flow and flat-reference
facts below are constructed from the accepted P6651/P6656 source.
No intrinsic distance-ball identification is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators NNReal Matrix

namespace SixBirdsQGGR.Continuum.P6674
open C2AmbientLorentzChartConnection P6651

abbrev Family := P6656.Family
abbrev Space := P6658.Space
abbrev Coord := P6614.Coord
abbrev M3 := P6658Geometry.M3
abbrev Label := Family × ℝ

def atSource (p : Family) (e : ℝ) : Family := ((e,p.1.2),p.2)

def referenceOrigin (p : Family) : Coord := P6619.chart.symm p.1.2
def referenceSpace (p : Family) : Space →L[ℝ] Coord :=
  P6619.chart.symm.toContinuousLinearMap.comp
    (p.2.comp P6656.euclideanSpatialInsertion)
def referenceTime (p : Family) : Coord := P6619.chart.symm (p.2 (P6656.basis 0))

def normalEmbedding (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (z : ℝ × Space) : Coord :=
  P6619.chart.symm (P6656.normalExp s hbar GN G hG hGc
    (atSource p z.1) (P6656.euclideanSpatialInsertion z.2))

def jointEmbedding (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (Family × ℝ) × Space) : Coord :=
  normalEmbedding s hbar GN G hG hGc z.1.1 (z.1.2,z.2)

/-- Exact earned P6656 chart/flow payload, retained for a complementary
Gauss/lapse consumer on this SAME G and rho. This predicate is populated
below from actual_uniform_normal_chart; it is never an area/volume premise. -/
def NormalChartAt (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (ρ : ℝ) (p : Family) : Prop :=
  ∃ χ : OpenPartialHomeomorph E4 E4,
    χ.source=Metric.ball 0 (2*ρ) ∧
    (∀ v,χ v=P6656.normalExp s hbar GN G hG hGc p v) ∧ χ 0=p.1.2 ∧
    ContDiff ℝ 2 χ ∧ ContDiffOn ℝ 2 χ.symm χ.target ∧
    HasFDerivAt χ (P6656.physicalFrame s hbar GN p) 0 ∧
    (∀ u v,actualLowering s hbar GN p.1
      (P6656.physicalFrame s hbar GN p u) (P6656.physicalFrame s hbar GN p v)=P6656.eta u v) ∧
    0<P6656.physicalFrame s hbar GN p (P6656.basis 0) 0 ∧
    (∀ v : E4,‖v‖≤ρ → ∀ w : P6656.E3,w≠0 →
      (1/2:ℝ)*(∑ i,w i^2)≤actualLowering s hbar GN (p.1.1,χ v)
        (P6656.spatialTangent s hbar GN G hG hGc p v w)
        (P6656.spatialTangent s hbar GN G hG hGc p v w) ∧
      0<actualLowering s hbar GN (p.1.1,χ v)
        (P6656.spatialTangent s hbar GN G hG hGc p v w)
        (P6656.spatialTangent s hbar GN G hG hGc p v w)) ∧
    (∀ v : E4,‖v‖≤ρ → ∀ t : Time,
      (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p v)) t).1=p.1.1 ∧
      HasDerivAt (realUnitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p v)))
        (actualSpray s hbar GN
          (unitFlow G hG hGc (p.1.1,(p.1.2,P6656.physicalFrame s hbar GN p v)) t)) t.val)

def SpatialPositive (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (e : ℝ) (y : Space) : Prop := ∀ w : P6656.E3,w≠0 →
  0<actualLowering s hbar GN
    (e,P6656.normalExp s hbar GN G hG hGc (atSource p e) (P6656.euclideanSpatialInsertion y))
    (P6656.spatialTangent s hbar GN G hG hGc (atSource p e) (P6656.euclideanSpatialInsertion y) w)
    (P6656.spatialTangent s hbar GN G hG hGc (atSource p e) (P6656.euclideanSpatialInsertion y) w)

def sourceDomain (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    Set ((Family × ℝ) × Space) :=
  {z | |z.1.2| < P6639.sourceInterval s hbar GN}

theorem sourceDomain_open (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    IsOpen (sourceDomain s hbar GN) := by
  exact isOpen_lt ((continuous_snd.comp continuous_fst).abs) continuous_const

theorem jointEmbedding_C2 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    ContDiffOn ℝ 2 (jointEmbedding s hbar GN G hG hGc) (sourceDomain s hbar GN) := by
  apply (sourceDomain_open s hbar GN).contDiffOn_iff.2
  intro z hz
  have he : |(atSource z.1.1 z.1.2).1.1| ≤ P6639.sourceInterval s hbar GN := hz.le
  have hf := P6656.normalExp_joint_C2At s hbar GN G hG hGc
    (atSource z.1.1 z.1.2) he (P6656.euclideanSpatialInsertion z.2)
  have ha : ContDiffAt ℝ 2 (fun q : (Family × ℝ) × Space =>
      (atSource q.1.1 q.1.2,P6656.euclideanSpatialInsertion q.2)) z := by
    unfold atSource
    fun_prop
  have hc : ContDiffAt ℝ 2
      ((fun q : Family × E4 => P6656.normalExp s hbar GN G hG hGc q.1 q.2) ∘
        (fun q : (Family × ℝ) × Space => (atSource q.1.1 q.1.2,P6656.euclideanSpatialInsertion q.2))) z :=
    hf.comp z ha
  have hout := (P6619.chart.symm.contDiff.contDiffAt (n := 2)).comp z hc
  simpa only [Function.comp_def,jointEmbedding,normalEmbedding] using hout

theorem normalEmbedding_C2 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (p : Family) :
    ContDiffOn ℝ 2 (normalEmbedding s hbar GN G hG hGc p)
      {z : ℝ × Space | |z.1| < P6639.sourceInterval s hbar GN} := by
  have hO : IsOpen {z : ℝ × Space | |z.1| < P6639.sourceInterval s hbar GN} :=
    isOpen_lt continuous_fst.abs continuous_const
  apply hO.contDiffOn_iff.2
  intro z hz
  have hf := (jointEmbedding_C2 s hbar GN G hG hGc).contDiffAt
    ((sourceDomain_open s hbar GN).mem_nhds (show ((p,z.1),z.2)∈sourceDomain s hbar GN from hz))
  have ha : ContDiffAt ℝ 2 (fun w : ℝ × Space => ((p,w.1),w.2)) z := by fun_prop
  have hc : ContDiffAt ℝ 2
      (jointEmbedding s hbar GN G hG hGc ∘ (fun w : ℝ × Space => ((p,w.1),w.2))) z :=
    hf.comp z ha
  simpa only [Function.comp_def,jointEmbedding] using hc

theorem actualConnection_zero (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : E4) :
    actualConnection s hbar GN (0,x)=0 := by
  have hf : P6619.liftMetric (P6619.family (P6614.metric s hbar GN) 0) =
      (fun _ : E4 => P6619.flat) := by
    funext y
    simp [P6619.liftMetric,P6619.family,P6619.flat,map_add,map_smul]
  unfold actualConnection
  rw [hf]
  simp [Gamma,firstKind,metricDerivative]

/-- Flat affine normalization is earned from the returned actual time ODE,
not from an assumption about the spatial exponential or its area. -/
theorem flat_endpoint_from_actual_ODE
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (x v : E4)
    (hsource : ∀ t : Time,(unitFlow G hG hGc (0,(x,v)) t).1=0)
    (hODE : ∀ t : Time,HasDerivAt (realUnitFlow G hG hGc (0,(x,v)))
      (actualSpray s hbar GN (unitFlow G hG hGc (0,(x,v)) t)) t.val) :
    unitExp G hG hGc (0,(x,v))=x+v := by
  let U : ℝ → Aug := realUnitFlow G hG hGc (0,(x,v))
  let V : ℝ → E4 := fun t => velocityProjection (U t)
  let X : ℝ → E4 := fun t => positionProjection (U t)
  have hV (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt V 0 t := by
    have hd := velocityProjection.hasFDerivAt.comp_hasDerivAt t (hODE ⟨t,ht⟩)
    have hz := hsource ⟨t,ht⟩
    simpa only [V,U,actualSpray,velocityProjection,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.snd,ContinuousLinearMap.fst,hz,
      actualConnection_zero,ContinuousLinearMap.zero_apply,neg_zero] using hd
  have hV₀ : V 0=v := by simp [V,U,realUnitFlow,velocityProjection]
  have hVc : ∀ t∈Icc (0:ℝ) 1,V t=v := by
    apply eq_of_has_deriv_right_eq
      (fun t ht => (hV t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
      (fun t ht => (hasDerivAt_const t v).hasDerivWithinAt)
      (fun t ht => (hV t ht).continuousAt.continuousWithinAt)
      continuous_const.continuousOn hV₀
  have hX (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt X v t := by
    have hd := positionProjection.hasFDerivAt.comp_hasDerivAt t (hODE ⟨t,ht⟩)
    have hv := hVc t ht
    have hu : U t=unitFlow G hG hGc (0,(x,v)) ⟨t,ht⟩ := by
      simpa only [U] using realUnitFlow_on G hG hGc (0,(x,v)) ⟨t,ht⟩
    have hd' : HasDerivAt X (velocityProjection (unitFlow G hG hGc (0,(x,v)) ⟨t,ht⟩)) t := by
      simpa only [X,actualSpray,positionProjection,velocityProjection,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.snd,
        ContinuousLinearMap.fst] using hd
    have hd'' : HasDerivAt X (V t) t := by simpa only [V,hu] using hd'
    simpa only [hv] using hd''
  have hX₀ : X 0=x+(0:ℝ) • v := by simp [X,U,realUnitFlow,positionProjection]
  have hXc : ∀ t∈Icc (0:ℝ) 1,X t=x+t • v := by
    apply eq_of_has_deriv_right_eq
      (fun t ht => (hX t (mem_Icc_of_Ico ht)).hasDerivWithinAt)
      (fun t ht => by simpa only [one_smul,zero_add] using
        ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)).hasDerivWithinAt)
      (fun t ht => (hX t ht).continuousAt.continuousWithinAt)
      (by fun_prop) hX₀
  have h := hXc 1 (by constructor <;> norm_num)
  have hu1 : U 1=unitFlow G hG hGc (0,(x,v)) tone := realUnitFlow_on G hG hGc _ tone
  change positionProjection (U 1)=x+(1:ℝ) • v at h
  rw [hu1,one_smul] at h
  exact h

/-- Choose the actual cutoff/flow and ONE normal radius after saturating
the original compact center/frame family by the full earned source slab.
In particular the source-zero flat reference and every sufficiently small
source perturbation use the SAME G and the SAME spatial embeddings. -/
theorem actual_compact_normal_family
    (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set Family) (hK : IsCompact K) (hL : ∀ p∈K,P6656.FutureLorentz p.2) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ρ : ℝ),
      0<ρ ∧
      (∀ p∈K,∀ (e : ℝ),|e|≤P6639.sourceInterval s hbar GN →
        NormalChartAt s hbar GN G hG hGc ρ (atSource p e)) ∧
      (∀ p∈K,∀ (e : ℝ),|e|≤P6639.sourceInterval s hbar GN →
        InjOn (fun y : Space => normalEmbedding s hbar GN G hG hGc p (e,y))
          (Metric.closedBall 0 ρ)) ∧
      (∀ p∈K,∀ (e : ℝ),|e|≤P6639.sourceInterval s hbar GN →∀ y∈Metric.closedBall (0:Space) ρ,
        SpatialPositive s hbar GN G hG hGc p e y) ∧
      (∀ p∈K,∀ y : Space,‖y‖<ρ →
        normalEmbedding s hbar GN G hG hGc p (0,y)=referenceOrigin p+referenceSpace p y) := by
  let a := P6639.sourceInterval s hbar GN
  let H : Set Family := (fun z : ℝ × Family => atSource z.2 z.1) '' (Icc (-a) a ×ˢ K)
  have hH : IsCompact H := (isCompact_Icc.prod hK).image (by unfold atSource; fun_prop)
  have hHe : ∀ p∈H,|p.1.1|≤a := by
    rintro p ⟨⟨e,q⟩,⟨he,hq⟩,rfl⟩
    exact abs_le.2 he
  have hHL : ∀ p∈H,P6656.FutureLorentz p.2 := by
    rintro p ⟨⟨e,q⟩,⟨he,hq⟩,rfl⟩
    exact hL q hq
  have hmem (p : Family) (hp : p∈K) (e : ℝ) (he : |e|≤a) : atSource p e∈H :=
    ⟨(e,p),⟨abs_le.1 he,hp⟩,rfl⟩
  obtain ⟨G,hG,hGc,ρ,hρ,hret⟩ := P6656.actual_uniform_normal_chart s hbar GN H hH hHe hHL
  refine ⟨G,hG,hGc,ρ,hρ,?_,?_,?_,?_⟩
  · intro p hp e he
    exact hret _ (hmem p hp e he)
  · intro p hp e he
    obtain ⟨χ,hχs,hχf,hχ0,hχC,hχi,hχD,hpair,hfuture,hspace,hODE⟩ := hret _ (hmem p hp e he)
    have h := (P6656.actual_spatial_ball_chart s hbar GN G hG hGc _ ρ hρ χ hχs hχf).1
    intro y hy z hz heq
    apply h hy hz
    exact P6619.chart.symm.injective heq
  · intro p hp e he y hy w hw
    obtain ⟨χ,hχs,hχf,hχ0,hχC,hχi,hχD,hpair,hfuture,hspace,hODE⟩ := hret _ (hmem p hp e he)
    have hzn : ‖y‖≤ρ := by simpa using hy
    have hv : ‖P6656.euclideanSpatialInsertion y‖≤ρ :=
      (P6656.spatialInsertion_euclidean_bound y).trans hzn
    simpa only [SpatialPositive,atSource,hχf] using
      (hspace (P6656.euclideanSpatialInsertion y) hv w hw).2
  · intro p hp y hy
    have he : |(0:ℝ)|≤a := by simpa using (P6639.sourceInterval_positive s hbar GN).le
    obtain ⟨χ,hχs,hχf,hχ0,hχC,hχi,hχD,hpair,hfuture,hspace,hODE⟩ := hret _ (hmem p hp 0 he)
    let v := P6656.euclideanSpatialInsertion y
    have hv : ‖v‖≤ρ := (P6656.spatialInsertion_euclidean_bound y).trans hy.le
    have hode := hODE v hv
    simp only [atSource,P6656.physicalFrame_zero] at hode
    have hx := flat_endpoint_from_actual_ODE s hbar GN G hG hGc p.1.2 (p.2 v)
      (fun t => (hode t).1) (fun t => (hode t).2)
    simpa only [normalEmbedding,atSource,P6656.normalExp,P6656.rawExp,
      P6656.physicalFrame_zero,referenceOrigin,referenceSpace,
      ContinuousLinearMap.comp_apply,map_add] using congrArg P6619.chart.symm hx

end SixBirdsQGGR.Continuum.P6674
end



/-! In-packet parent ActualNormalFamily is proposed/unqualified. The two
physical imports behind it (P6656 and P6658) are accepted. ROOT owns intake.
This component constructs the joint actual Gram volume on one unit ball;
no C1 volume, flat normalization or radial positivity is an admission. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators NNReal Matrix Pointwise

namespace SixBirdsQGGR.Continuum.P6674
open C2AmbientLorentzChartConnection P6651 P6658Geometry

private abbrev rawM3NormedGroup : NormedAddCommGroup M3 :=
  inferInstanceAs (NormedAddCommGroup (Fin 3 → Fin 3 → ℝ))
attribute [local instance] rawM3NormedGroup
private abbrev rawM3NormedSpace : NormedSpace ℝ M3 :=
  inferInstanceAs (NormedSpace ℝ (Fin 3 → Fin 3 → ℝ))
attribute [local instance] rawM3NormedSpace

def jointJacobian (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (Family × ℝ) × Space) (i : Fin 3) : Coord :=
  fderiv ℝ (jointEmbedding s hbar GN G hG hGc) z (0,P6658.spatialBasis i)

def jointGram (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (z : (Family × ℝ) × Space) : M3 := fun i j =>
  Matrix.toBilin' (P6619.family (P6614.metric s hbar GN) z.1.2
    (jointEmbedding s hbar GN G hG hGc z))
    (jointJacobian s hbar GN G hG hGc z i) (jointJacobian s hbar GN G hG hGc z j)

theorem jointGram_C1 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (i j : Fin 3) :
    ContDiffOn ℝ 1 (fun z => jointGram s hbar GN G hG hGc z i j)
      (sourceDomain s hbar GN) := by
  have hC := jointEmbedding_C2 s hbar GN G hG hGc
  have hJ := hC.fderiv_of_isOpen (sourceDomain_open s hbar GN) (show (1:WithTop ℕ∞)+1≤2 by norm_num)
  have hj (i : Fin 3) (a : P6614.Index) : ContDiffOn ℝ 1
      (fun z => jointJacobian s hbar GN G hG hGc z i a) (sourceDomain s hbar GN) := by
    exact (contDiff_apply ℝ ℝ a).comp_contDiffOn (hJ.clm_apply contDiffOn_const)
  unfold jointGram
  simp only [Matrix.toBilin'_apply]
  apply ContDiffOn.sum
  intro a ha
  apply ContDiffOn.sum
  intro b hb
  have hg : ContDiffOn ℝ 1 (fun z : (Family × ℝ) × Space =>
      P6619.family (P6614.metric s hbar GN) z.1.2
        (jointEmbedding s hbar GN G hG hGc z) a b) (sourceDomain s hbar GN) := by
    exact contDiffOn_const.add (((contDiff_fst.snd).contDiffOn).mul
      (((P6614.actual_metric_smooth s hbar GN a b).of_le (by simp)).comp_contDiffOn
        (hC.of_le (by norm_num))))
  exact ((hj i a).mul hg).mul (hj j b)

theorem jointGram_actual (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (e : ℝ) (he : |e|<P6639.sourceInterval s hbar GN) (y : Space) :
    jointGram s hbar GN G hG hGc ((p,e),y)=
      actualGram (P6614.metric s hbar GN) (normalEmbedding s hbar GN G hG hGc p) (e,y) := by
  have hCJ := (jointEmbedding_C2 s hbar GN G hG hGc).contDiffAt
    ((sourceDomain_open s hbar GN).mem_nhds (show ((p,e),y)∈sourceDomain s hbar GN from he))
  have hCO := (normalEmbedding_C2 s hbar GN G hG hGc p).contDiffAt
    ((isOpen_lt (continuous_fst : Continuous (Prod.fst : ℝ × Space → ℝ)).abs continuous_const).mem_nhds
      (show (e,y)∈{z : ℝ × Space | |z.1|<P6639.sourceInterval s hbar GN} from he))
  have hJ (i : Fin 3) : jointJacobian s hbar GN G hG hGc ((p,e),y) i=
      spatialJacobian (normalEmbedding s hbar GN G hG hGc p) (e,y) i := by
    have hdJ := (hCJ.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (p,e) y)
    have hdC := (hCO.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right e y)
    have hd := congrArg (fun L : Space →L[ℝ] Coord=>L (P6658.spatialBasis i)) (hdJ.unique hdC)
    simpa only [jointJacobian,spatialJacobian,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using hd
  ext i j
  simp only [jointGram,actualGram,jointEmbedding,hJ]

theorem lowering_bilinear_adapter (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (x u v : E4) :
    actualLowering s hbar GN (e,x) u v=
      Matrix.toBilin' (P6619.family (P6614.metric s hbar GN) e (P6619.chart.symm x))
        (P6619.chart.symm u) (P6619.chart.symm v) := by
  unfold actualLowering P6619.liftMetric P6619.tensorEmbed
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Matrix.toBilin'_apply,P6619.chart_symm_apply]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem eta_bilinear_adapter (s : P6614.SpinTwoSource) (hbar GN : ℝ) (u v : E4) :
    Matrix.toBilin' P6619.eta (P6619.chart.symm u) (P6619.chart.symm v)=P6656.eta u v := by
  have h := lowering_bilinear_adapter s hbar GN 0 0 u v
  simpa only [P6656.actual_zero_pair,P6619.family,zero_smul,add_zero] using h.symm

theorem reference_frame_pairing (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (p : Family) (hL : P6656.Lorentz p.2) :
    ∀ a b,Matrix.toBilin' P6619.eta
      (P6658Einstein.frameColumn (referenceTime p) (referenceSpace p) a)
      (P6658Einstein.frameColumn (referenceTime p) (referenceSpace p) b)=P6619.eta a b := by
  have hc (a : P6614.Index) :
      P6658Einstein.frameColumn (referenceTime p) (referenceSpace p) a=
        P6619.chart.symm (p.2 (P6656.basis (P6619.slot a))) := by
    cases a with
    | none => rfl
    | some i =>
      change P6619.chart.symm (p.2 (P6656.euclideanSpatialInsertion (P6658.spatialBasis i)))=
        P6619.chart.symm (p.2 (P6656.basis (P6619.slot (some i))))
      congr 2
      ext k
      refine Fin.cases ?_ (fun j => ?_) k <;>
        simp [P6656.euclideanSpatialInsertion,P6656.spatialInsertion,
          P6658.spatialBasis,P6656.basis,P6619.slot,Pi.single_apply]
  intro a b
  rw [hc a,hc b,eta_bilinear_adapter s hbar GN,hL]
  cases a <;> cases b <;>
    simp [P6656.eta,P6656.sign,P6656.basis,P6619.slot,P6619.eta,P6614.sign,
      Fin.sum_univ_succ,Pi.single_apply,eq_comm]

/-- The actual spatial derivative at source zero is determined by the
earned affine source-zero restriction, only on its actual open ball. -/
theorem jointGram_flat (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (hL : P6656.Lorentz p.2) (ρ : ℝ) (hρ : 0<ρ)
    (hflat : ∀ y : Space,‖y‖<ρ →
      normalEmbedding s hbar GN G hG hGc p (0,y)=referenceOrigin p+referenceSpace p y)
    (y : Space) (hy : ‖y‖<ρ) : jointGram s hbar GN G hG hGc ((p,0),y)=1 := by
  have he : |(0:ℝ)|<P6639.sourceInterval s hbar GN := by
    simpa using P6639.sourceInterval_positive s hbar GN
  rw [jointGram_actual s hbar GN G hG hGc p 0 he y]
  have hCO := (normalEmbedding_C2 s hbar GN G hG hGc p).contDiffAt
    ((isOpen_lt (continuous_fst : Continuous (Prod.fst : ℝ × Space → ℝ)).abs continuous_const).mem_nhds
      (show ((0:ℝ),y)∈{z : ℝ × Space | |z.1|<P6639.sourceInterval s hbar GN} from he))
  have hJ (i : Fin 3) : spatialJacobian (normalEmbedding s hbar GN G hG hGc p)
      (0,y) i=referenceSpace p (P6658.spatialBasis i) := by
    have hd := (hCO.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (0:ℝ) y)
    have ha := (hasFDerivAt_const (referenceOrigin p) y).add (referenceSpace p).hasFDerivAt
    have hev : (fun z : Space => normalEmbedding s hbar GN G hG hGc p (0,z))=ᶠ[𝓝 y]
        (fun z => referenceOrigin p+referenceSpace p z) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      exact hflat z hz
    have hs := congrArg (fun L : Space →L[ℝ] Coord=>L (P6658.spatialBasis i))
      (hd.unique (ha.congr_of_eventuallyEq hev))
    simpa only [spatialJacobian,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,zero_add] using hs
  have hf := reference_frame_pairing s hbar GN p hL
  ext i j
  simp only [actualGram,P6619.family,zero_smul,add_zero,hJ,Matrix.one_apply]
  simpa only [P6658Einstein.frameColumn,P6619.eta,P6614.sign,Option.some.injEq] using hf (some i) (some j)

def compactVolume (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (a : (Label × ℝ) × ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : Space) 1,
    a.2^3 * Real.sqrt (jointGram s hbar GN G hG hGc ((a.1.1.1,a.1.2),a.2 • z)).det

def volumeDensityDomain (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    Set (((Label × ℝ) × ℝ) × Space) := {z |
      |z.1.1.2|<P6639.sourceInterval s hbar GN ∧
      0<(jointGram s hbar GN G hG hGc ((z.1.1.1.1,z.1.1.2),z.1.2 • z.2)).det}

private theorem det_C1At {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (M : Y → M3) (y : Y) (hM : ∀ i j,ContDiffAt ℝ 1 (fun z=>M z i j) y) :
    ContDiffAt ℝ 1 (fun z=>(M z).det) y := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ hσ
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i hi
  exact hM (σ i) i

theorem volumeDensityDomain_open (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    IsOpen (volumeDensityDomain s hbar GN G hG hGc) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let A : (((Label × ℝ) × ℝ) × Space) → (Family × ℝ) × Space :=
    fun q => ((q.1.1.1.1,q.1.1.2),q.1.2 • q.2)
  have hA : ContDiff ℝ 1 A := by unfold A; fun_prop
  have hdet : ContDiffAt ℝ 1 (fun q => (jointGram s hbar GN G hG hGc (A q)).det) z := by
    apply det_C1At
    intro i j
    exact ((jointGram_C1 s hbar GN G hG hGc i j).contDiffAt
      ((sourceDomain_open s hbar GN).mem_nhds hz.1)).comp z hA.contDiffAt
  have hsource : ∀ᶠ q in 𝓝 z,|q.1.1.2|<P6639.sourceInterval s hbar GN :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hz.1
  filter_upwards [hsource,hdet.continuousAt.eventually (Ioi_mem_nhds hz.2)] with q hq hd
  exact ⟨hq,hd⟩

def volumeDomain (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    Set ((Label × ℝ) × ℝ) := {a | ∀ z∈Metric.closedBall (0:Space) 1,
      (a,z)∈volumeDensityDomain s hbar GN G hG hGc}

theorem volumeDomain_open (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    IsOpen (volumeDomain s hbar GN G hG hGc) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  have hsub : ({a} : Set ((Label × ℝ) × ℝ)) ×ˢ Metric.closedBall (0:Space) 1 ⊆
      volumeDensityDomain s hbar GN G hG hGc := by
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    rcases Set.mem_singleton_iff.1 hb with rfl
    exact ha z hz
  obtain ⟨U,V,hUo,hVo,haU,hBV,hUV⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_closedBall (0:Space) 1)
    (volumeDensityDomain_open s hbar GN G hG hGc) hsub
  filter_upwards [hUo.mem_nhds (haU (by simp))] with b hb
  intro z hz
  exact hUV ⟨hb,hBV hz⟩

theorem compactVolume_C1 (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    ContDiffOn ℝ 1 (compactVolume s hbar GN G hG hGc) (volumeDomain s hbar GN G hG hGc) := by
  apply (volumeDomain_open s hbar GN G hG hGc).contDiffOn_iff.2
  intro a ha
  let D := volumeDensityDomain s hbar GN G hG hGc
  have hD := volumeDensityDomain_open s hbar GN G hG hGc
  let A : (((Label × ℝ) × ℝ) × Space) → (Family × ℝ) × Space :=
    fun q => ((q.1.1.1.1,q.1.1.2),q.1.2 • q.2)
  have hA : ContDiff ℝ 1 A := by unfold A; fun_prop
  have hρ : ContDiffOn ℝ 1 (fun q : (((Label × ℝ) × ℝ) × Space) =>
      q.1.2^3 * Real.sqrt (jointGram s hbar GN G hG hGc (A q)).det) D := by
    apply hD.contDiffOn_iff.2
    intro q hq
    have hd : ContDiffAt ℝ 1 (fun z => (jointGram s hbar GN G hG hGc (A z)).det) q := by
      apply det_C1At
      intro i j
      exact ((jointGram_C1 s hbar GN G hG hGc i j).contDiffAt
        ((sourceDomain_open s hbar GN).mem_nhds hq.1)).comp q hA.contDiffAt
    exact ((contDiffAt_fst.snd).pow 3).mul (hd.sqrt hq.2.ne')
  exact P6658Geometry.local_compact_density_integral_C1 _ D hD hρ volume
    (Metric.closedBall (0:Space) 1) (isCompact_closedBall _ _) a ha

theorem compactVolume_flat (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : Label) (hL : P6656.Lorentz q.1.2) (ρ : ℝ) (hρ : 0<ρ)
    (hflat : ∀ y : Space,‖y‖<ρ →
      normalEmbedding s hbar GN G hG hGc q.1 (0,y)=referenceOrigin q.1+referenceSpace q.1 y)
    (R : ℝ) (hR : 0<R) (hRρ : R<ρ) :
    ((q,0),R)∈volumeDomain s hbar GN G hG hGc ∧
      compactVolume s hbar GN G hG hGc ((q,0),R)=(4*Real.pi/3)*R^3 := by
  have hg (z : Space) (hz : z∈Metric.closedBall (0:Space) 1) :
      jointGram s hbar GN G hG hGc ((q.1,0),R • z)=1 := by
    apply jointGram_flat s hbar GN G hG hGc q.1 hL ρ hρ hflat
    have hzn : ‖z‖≤1 := by simpa using hz
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_le_mul_of_nonneg_left hzn hR.le).trans_lt (by simpa using hRρ)
  constructor
  · intro z hz
    exact ⟨by simpa using P6639.sourceInterval_positive s hbar GN,by simp [hg z hz]⟩
  · unfold compactVolume
    have hi : (∫ z in Metric.closedBall (0:Space) 1,
        R^3 * Real.sqrt (jointGram s hbar GN G hG hGc ((q.1,0),R • z)).det)=
        ∫ z in Metric.closedBall (0:Space) 1,R^3 := by
      apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
      intro z hz
      simp [hg z hz]
    rw [hi]
    simp only [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,
      EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1),one_pow,
      ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤Real.pi*4/3)]
    ring

/-- Literal Euclidean three-volume change of variables. This is the
ambient-volume bridge, with its real r^3 Jacobian, to the fixed unit ball. -/
theorem unit_ball_integral_dilation (f : Space → ℝ) (r : ℝ) (hr : 0<r) :
    (∫ z in Metric.closedBall (0:Space) 1,r^3 * f (r • z))=
      ∫ y in Metric.closedBall (0:Space) r,f y := by
  have hs : r • Metric.closedBall (0:Space) 1=Metric.closedBall (0:Space) r := by
    rw [smul_closedBall' hr.ne']
    simp only [smul_zero,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  have h := Measure.setIntegral_comp_smul_of_pos volume f (Metric.closedBall (0:Space) 1) hr
  rw [hs] at h
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at h
  rw [integral_const_mul,h]
  field_simp [hr.ne']

theorem normal_dilated_Gram (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (R : ℝ → ℝ) (r e : ℝ)
    (he : |e|<P6639.sourceInterval s hbar GN) (hR : ContDiffAt ℝ 1 R e) (y : Space) :
    actualGram (P6614.metric s hbar GN)
        (radiusEmbedding (normalEmbedding s hbar GN G hG hGc p) R r) (e,y)=
      radiusGram (actualGram (P6614.metric s hbar GN)
        (normalEmbedding s hbar GN G hG hGc p)) R r (e,y) := by
  let C := normalEmbedding s hbar GN G hG hGc p
  let A : ℝ × Space → ℝ × Space := fun z => (z.1,(R z.1/r) • z.2)
  have hCA : ContDiffAt ℝ 2 C (A (e,y)) :=
    (normalEmbedding_C2 s hbar GN G hG hGc p).contDiffAt
      ((isOpen_lt (continuous_fst : Continuous (Prod.fst : ℝ × Space → ℝ)).abs continuous_const).mem_nhds
      (show A (e,y)∈{z : ℝ × Space | |z.1|<P6639.sourceInterval s hbar GN} from he))
  have hA : ContDiffAt ℝ 1 A (e,y) :=
    contDiffAt_fst.prodMk (((hR.comp (e,y) contDiffAt_fst).div_const r).smul contDiffAt_snd)
  have hdA := (hA.differentiableAt (by norm_num)).hasFDerivAt
  have hdC := (hCA.differentiableAt (by norm_num)).hasFDerivAt.comp (e,y) hdA
  have hAi (i : Fin 3) : fderiv ℝ A (e,y) (0,P6658.spatialBasis i)=
      (0,(R e/r) • P6658.spatialBasis i) := by
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (e,y))).prodMk
      (((((hR.differentiableAt (by norm_num)).hasFDerivAt.comp (e,y)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (e,y)))).mul_const (r⁻¹))).smul
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (e,y))))
    change HasFDerivAt A _ (e,y) at hd
    rw [hd.fderiv]
    change ((0:ℝ),(R e/r) • P6658.spatialBasis i+
      (r⁻¹ * fderiv ℝ R e 0) • y)=(0,(R e/r) • P6658.spatialBasis i)
    simp only [map_zero,mul_zero,zero_smul,add_zero]
  have hJ (i : Fin 3) : spatialJacobian (radiusEmbedding C R r) (e,y) i=
      (R e/r) • spatialJacobian C (A (e,y)) i := by
    unfold spatialJacobian
    change fderiv ℝ (C ∘ A) (e,y) (0,P6658.spatialBasis i)=_
    rw [hdC.fderiv,ContinuousLinearMap.comp_apply,hAi]
    rw [show ((0:ℝ),(R e/r) • P6658.spatialBasis i)=
      (R e/r) • ((0:ℝ),P6658.spatialBasis i) by simp]
    exact map_smul _ _ _
  ext i j
  change Matrix.toBilin' (P6619.family (P6614.metric s hbar GN) e (C (A (e,y))))
      (spatialJacobian (radiusEmbedding C R r) (e,y) i)
      (spatialJacobian (radiusEmbedding C R r) (e,y) j)=
    (R e/r)^2 * Matrix.toBilin' (P6619.family (P6614.metric s hbar GN) e (C (A (e,y))))
      (spatialJacobian C (A (e,y)) i) (spatialJacobian C (A (e,y)) j)
  rw [hJ i,hJ j]
  simp only [Matrix.toBilin'_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- Equality to the actual induced geometric volume of the very same
radius-dilated normal embedding, not just a normalized integral surrogate. -/
theorem compactVolume_physical (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : Label) (R : ℝ → ℝ) (e : ℝ) (hr : 0<q.2)
    (he : |e|<P6639.sourceInterval s hbar GN) (hR : ContDiffAt ℝ 1 R e) (hRe : 0≤R e) :
    gramVolume (actualGram (P6614.metric s hbar GN)
      (radiusEmbedding (normalEmbedding s hbar GN G hG hGc q.1) R q.2)) q.2 e=
      compactVolume s hbar GN G hG hGc ((q,e),R e) := by
  let C := normalEmbedding s hbar GN G hG hGc q.1
  let H := actualGram (P6614.metric s hbar GN) C
  have hV : gramVolume (actualGram (P6614.metric s hbar GN) (radiusEmbedding C R q.2)) q.2 e=
      gramVolume (radiusGram H R q.2) q.2 e := by
    apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
    intro y hy
    dsimp only
    rw [normal_dilated_Gram s hbar GN G hG hGc q.1 R q.2 e he hR y]
  have hU : compactVolume s hbar GN G hG hGc ((q,e),R e)=radiusVolume H q.2 (e,R e) := by
    let f : Space → ℝ := fun y => (R e/q.2)^3 * Real.sqrt (H (e,(R e/q.2) • y)).det
    calc
      _ = ∫ z in Metric.closedBall (0:Space) 1,q.2^3 * f (q.2 • z) := by
        unfold compactVolume
        apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
        intro z hz
        change (R e)^3*Real.sqrt (jointGram s hbar GN G hG hGc ((q.1,e),R e • z)).det =
          q.2^3*f (q.2 • z)
        rw [jointGram_actual s hbar GN G hG hGc q.1 e he (R e • z)]
        have hs : (R e/q.2) • (q.2 • z)=R e • z := by
          rw [smul_smul,div_mul_cancel₀ _ hr.ne']
        dsimp [f,H,C]
        rw [hs]
        field_simp [hr.ne']
        <;> ring
      _ = _ := unit_ball_integral_dilation f q.2 hr
  exact hV.trans ((radiusGram_volume H R q.2 e hr hRe).trans hU.symm)

theorem normal_area_radius_germ (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (p : Family) (R S : ℝ → ℝ) (r : ℝ) (hRS : R=ᶠ[𝓝 (0:ℝ)] S) :
    (fun e=>gramArea (actualGram (P6614.metric s hbar GN)
      (radiusEmbedding (normalEmbedding s hbar GN G hG hGc p) R r)) r e)=ᶠ[𝓝 0]
    (fun e=>gramArea (actualGram (P6614.metric s hbar GN)
      (radiusEmbedding (normalEmbedding s hbar GN G hG hGc p) S r)) r e) := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.1 hRS
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with e he
  have hGram (y : Space) : actualGram (P6614.metric s hbar GN)
      (radiusEmbedding (normalEmbedding s hbar GN G hG hGc p) R r) (e,y)=
    actualGram (P6614.metric s hbar GN)
      (radiusEmbedding (normalEmbedding s hbar GN G hG hGc p) S r) (e,y) := by
    have hev : radiusEmbedding (normalEmbedding s hbar GN G hG hGc p) R r=ᶠ[𝓝 (e,y)]
        radiusEmbedding (normalEmbedding s hbar GN G hG hGc p) S r := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds he)] with z hz
      unfold radiusEmbedding
      rw [hball hz]
    ext i j
    simp only [actualGram,spatialJacobian,hev.self_of_nhds,hev.fderiv_eq]
  unfold gramArea
  apply congrArg (fun z : ℝ=>r^2*z)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun n=>by simp only [gramAreaDensity,hGram])

end SixBirdsQGGR.Continuum.P6674
end



/-! P6674 proposed physical compact return. The two in-packet parents are
UNQUALIFIED source constructions, not accepted imports. ROOT alone stages,
compiles and audits this packet. The P6651/P6656/P6658 physical parents are
accepted. No area/volume identity, C1-volume field or per-label IFT is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators NNReal Matrix Pointwise

namespace SixBirdsQGGR.Continuum.P6674
open C2AmbientLorentzChartConnection P6651 P6658Geometry

private theorem compact_radius_margin (J : Set Label) (hJ : IsCompact J) (ρ : ℝ)
    (hrρ : ∀ q∈J,q.2<ρ) : ∃ β:ℝ,0<β ∧ ∀ q∈J,q.2*(1+β)<ρ := by
  let O : Set (Label × ℝ) := {z | z.1.2*(1+z.2)<ρ}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hJO : J ×ˢ ({(0:ℝ)} : Set ℝ)⊆O := by
    rintro ⟨q,t⟩ ⟨hq,ht⟩
    rcases Set.mem_singleton_iff.1 ht with rfl
    change q.2*(1+(0:ℝ))<ρ
    simpa only [add_zero,mul_one] using hrρ q hq
  obtain ⟨U,V,hUo,hVo,hJU,h0V,hUV⟩ := generalized_tube_lemma
    hJ isCompact_singleton hO hJO
  have h0Vactual : (0:ℝ)∈V := h0V (by simp)
  obtain ⟨η,hη,hηV⟩ := Metric.mem_nhds_iff.1 (hVo.mem_nhds h0Vactual)
  refine ⟨η/2,by positivity,?_⟩
  intro q hq
  change (q,η/2)∈O
  apply hUV
  refine ⟨hJU hq,hηV ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity : 0<η/2)]
  linarith

theorem compactVolume_radius_derivative (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (q : Label) (hL : P6656.Lorentz q.1.2) (ρ : ℝ) (hρ : 0<ρ)
    (hflat : ∀ y : Space,‖y‖<ρ →
      normalEmbedding s hbar GN G hG hGc q.1 (0,y)=referenceOrigin q.1+referenceSpace q.1 y)
    (hr : 0<q.2) (hrρ : q.2<ρ) :
    P6674Implicit.radiusPartial (compactVolume s hbar GN G hG hGc) (q,0) q.2=
      4*Real.pi*q.2^2 := by
  let W := compactVolume s hbar GN G hG hGc
  have hb := (compactVolume_flat s hbar GN G hG hGc q hL ρ hρ hflat q.2 hr hrρ).1
  have hW := (compactVolume_C1 s hbar GN G hG hGc).contDiffAt
    ((volumeDomain_open s hbar GN G hG hGc).mem_nhds hb)
  have hd := (hW.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 (q,(0:ℝ))).prodMk (hasDerivAt_id q.2))
  have heq : (fun R : ℝ => W ((q,0),R))=ᶠ[𝓝 q.2] (fun R=>(4*Real.pi/3)*R^3) := by
    filter_upwards [Ioo_mem_nhds hr hrρ] with R hR
    exact (compactVolume_flat s hbar GN G hG hGc q hL ρ hρ hflat R hR.1 hR.2).2
  have hdref : HasDerivAt (fun R : ℝ=>W ((q,0),R)) (4*Real.pi*q.2^2) q.2 := by
    have h := ((hasDerivAt_id q.2).pow 3).const_mul (4*Real.pi/3)
    convert h.congr_of_eventuallyEq heq using 1 <;> norm_num <;> ring
  exact hd.unique hdref

/-- ONE actual normal flow/radius is constructed first for the arbitrary
compact center/reference-frame family. For every compact original positive
radius subfamily below that radius, ONE common source interval and ONE joint
C1 exact-volume branch are then constructed. All geometric measures below
are those of the SAME actual P6656 normal embeddings and Fourier metric.

The returned regions are normal-chart images of spatial Euclidean balls.
Intrinsic distance-ball identification is a separate Gauss/distance duty.
-/
theorem actual_compact_normal_ball_return
    (s : P6614.SpinTwoSource) (hbar GN : ℝ) (hhbar : 0<hbar) (hGN : 0<GN)
    (K : Set Family) (hK : IsCompact K) (hL : ∀ p∈K,P6656.FutureLorentz p.2) :
    ∃ (G : Aug → Aug) (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (ρ : ℝ),
      0<ρ ∧
      (∀ p∈K,∀ (e : ℝ),|e|≤P6639.sourceInterval s hbar GN →
        NormalChartAt s hbar GN G hG hGc ρ (atSource p e)) ∧
      (∀ p∈K,∀ (e : ℝ),|e|≤P6639.sourceInterval s hbar GN →∀ y∈Metric.closedBall (0:Space) ρ,
        SpatialPositive s hbar GN G hG hGc p e y) ∧
      ∀ (J : Set Label),IsCompact J →
      (∀ q∈J,q.1∈K ∧ 0<q.2 ∧ q.2<ρ) →
      ∃ (N : Set Label) (ε δ : ℝ) (R : Label × ℝ → ℝ),
        IsOpen N ∧ J⊆N ∧ 0<ε ∧ ε≤P6639.sourceInterval s hbar GN ∧
        0<δ ∧ δ≤1/2 ∧ ContDiffOn ℝ 1 R (N ×ˢ Ioo (-ε) ε) ∧
        (∀ q∈N,R (q,0)=q.2) ∧
        (∀ q∈J,∀ e∈Ioo (-ε) ε,
          0<R (q,e) ∧ |R (q,e)/q.2-1|<δ/2 ∧
          InjOn (fun y : Space=>normalEmbedding s hbar GN G hG hGc q.1 (e,y))
            (Metric.closedBall 0 (R (q,e))) ∧
          gramVolume (actualGram (P6614.metric s hbar GN)
            (radiusEmbedding (normalEmbedding s hbar GN G hG hGc q.1)
              (fun t=>R (q,t)) q.2)) q.2 e=
            gramVolume (actualGram (P6614.metric s hbar GN)
              (normalEmbedding s hbar GN G hG hGc q.1)) q.2 0) ∧
        (∀ q∈J,HasDerivAt (fun e=>gramVolume (actualGram (P6614.metric s hbar GN)
            (normalEmbedding s hbar GN G hG hGc q.1)) q.2 e)
            (P6674Implicit.sourcePartial (compactVolume s hbar GN G hG hGc) q q.2) 0 ∧
          HasDerivAt (fun e=>R (q,e))
          (-P6674Implicit.sourcePartial (compactVolume s hbar GN G hG hGc) q q.2 /
            (4*Real.pi*q.2^2)) 0) ∧
        (∀ q∈J,
          HasDerivAt (fun e=>gramArea (actualGram (P6614.metric s hbar GN)
            (radiusEmbedding (normalEmbedding s hbar GN G hG hGc q.1)
              (fun t=>R (q,t)) q.2)) q.2 e)
            (-P6658Source.weightedGeometricEinsteinJet s hbar GN
              (referenceOrigin q.1) (referenceTime q.1) (referenceSpace q.1) q.2) 0 ∧
          HasDerivAt (fun e=>(1/(4*GN*hbar))*gramArea (actualGram (P6614.metric s hbar GN)
            (radiusEmbedding (normalEmbedding s hbar GN G hG hGc q.1)
              (fun t=>R (q,t)) q.2)) q.2 e)
            (-(2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
              (referenceOrigin q.1) (referenceTime q.1) (referenceSpace q.1) q.2) 0) := by
  obtain ⟨G,hG,hGc,ρ₀,hρ₀,hChart,hInj,hSpace,hFlat⟩ := actual_compact_normal_family s hbar GN K hK hL
  let ρ := ρ₀
  have hρ : 0<ρ := hρ₀
  refine ⟨G,hG,hGc,ρ,hρ,hChart,hSpace,?_⟩
  intro J hJ hJK
  let W := compactVolume s hbar GN G hG hGc
  let Ω := volumeDomain s hbar GN G hG hGc
  have hΩ : IsOpen Ω := volumeDomain_open s hbar GN G hG hGc
  have hW : ContDiffOn ℝ 1 W Ω := compactVolume_C1 s hbar GN G hG hGc
  have hqρ (q : Label) (hq : q∈J) : q.2<ρ₀ := (hJK q hq).2.2
  obtain ⟨β,hβ,hβmargin⟩ := compact_radius_margin J hJ ρ₀ hqρ
  have hbase (q : Label) (hq : q∈J) : ((q,0),q.2)∈Ω :=
    (compactVolume_flat s hbar GN G hG hGc q (hL q.1 (hJK q hq).1).1 ρ₀ hρ₀
      (hFlat q.1 (hJK q hq).1) q.2 (hJK q hq).2.1 (hqρ q hq)).1
  have hrad (q : Label) (hq : q∈J) :
      P6674Implicit.radiusPartial W (q,0) q.2=4*Real.pi*q.2^2 :=
    compactVolume_radius_derivative s hbar GN G hG hGc q
      (hL q.1 (hJK q hq).1).1 ρ₀ hρ₀ (hFlat q.1 (hJK q hq).1)
      (hJK q hq).2.1 (hqρ q hq)
  obtain ⟨N,ε₀,δ,R,hNo,hJN,hε₀,hδ,hδle,hδβ,hRc,hR₀,hfix,hbound,hjet,huniq⟩ :=
    P6674Implicit.local_compact_actual_volume_radius W Ω hΩ hW
      (fun q : Label=>q.2) contDiff_snd J hJ (fun q hq=>(hJK q hq).2.1)
      hbase (fun q hq=>by
        rw [hrad q hq]
        exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_pos (hJK q hq).2.1)) β hβ
  let a := P6639.sourceInterval s hbar GN
  have ha : 0<a := P6639.sourceInterval_positive s hbar GN
  let ε := min ε₀ a
  have hε : 0<ε := lt_min hε₀ ha
  have he₀ {e : ℝ} (he : e∈Ioo (-ε) ε) : e∈Ioo (-ε₀) ε₀ := by
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε₀ a)) he.1,
      lt_of_lt_of_le he.2 (min_le_left ε₀ a)⟩
  have hea {e : ℝ} (he : e∈Ioo (-ε) ε) : |e|<a :=
    (abs_lt.2 he).trans_le (min_le_right ε₀ a)
  have hezero : |(0:ℝ)|<a := by simpa using ha
  have hRlocal (q : Label) (hq : q∈J) (e : ℝ) (he : e∈Ioo (-ε) ε) :
      ContDiffAt ℝ 1 (fun t=>R (q,t)) e :=
    (hRc.contDiffAt ((hNo.prod isOpen_Ioo).mem_nhds ⟨hJN hq,he₀ he⟩)).comp e
      (contDiffAt_const.prodMk contDiffAt_id)
  have hVbase (q : Label) (hq : q∈J) : W ((q,0),q.2)=
      gramVolume (actualGram (P6614.metric s hbar GN)
        (normalEmbedding s hbar GN G hG hGc q.1)) q.2 0 := by
    have hv := compactVolume_physical s hbar GN G hG hGc q (fun _=>q.2) 0
      (hJK q hq).2.1 hezero contDiffAt_const (hJK q hq).2.1.le
    have hC : radiusEmbedding (normalEmbedding s hbar GN G hG hGc q.1) (fun _ => q.2) q.2 =
        normalEmbedding s hbar GN G hG hGc q.1 := by
      funext z
      simp only [radiusEmbedding,div_self (hJK q hq).2.1.ne',one_smul]
    rw [hC] at hv
    exact hv.symm
  refine ⟨N,ε,δ,R,hNo,hJN,hε,min_le_right _ _,hδ,hδle,
    hRc.mono (fun z hz=>⟨hz.1,he₀ hz.2⟩),hR₀,?_,?_,?_⟩
  · intro q hq e he
    have hr := (hJK q hq).2.1
    have hb := hbound q hq e (he₀ he)
    have hRρ : R (q,e)≤ρ₀ := by
      have hu := (abs_lt.1 hb.2).2
      have hv : R (q,e)<(1+δ/2)*q.2 :=
        (div_lt_iff₀ hr).1 (by linarith)
      have hd : (1+δ/2)*q.2≤(1+β)*q.2 :=
        mul_le_mul_of_nonneg_right (by linarith [hδβ]) hr.le
      exact (hv.trans_le hd).le.trans (by simpa only [mul_comm] using (hβmargin q hq).le)
    refine ⟨hb.1,hb.2,(hInj q.1 (hJK q hq).1 e (hea he).le).mono
      (Metric.closedBall_subset_closedBall hRρ),?_⟩
    exact (compactVolume_physical s hbar GN G hG hGc q (fun t=>R (q,t)) e hr
      (hea he) (hRlocal q hq e he) hb.1.le).trans
        ((hfix q hq e (he₀ he)).2.trans (hVbase q hq))
  · intro q hq
    refine ⟨?_,by simpa only [hrad q hq] using hjet q hq⟩
    have hWa := hW.contDiffAt (hΩ.mem_nhds (hbase q hq))
    have hd := (hWa.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      (((hasDerivAt_const (0:ℝ) q).prodMk (hasDerivAt_id (0:ℝ))).prodMk
        (hasDerivAt_const (0:ℝ) q.2))
    have hev : (fun e=>gramVolume (actualGram (P6614.metric s hbar GN)
        (normalEmbedding s hbar GN G hG hGc q.1)) q.2 e)=ᶠ[𝓝 (0:ℝ)]
        (fun e=>W ((q,e),q.2)) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -ε<(0:ℝ)) hε] with e he
      have hv := compactVolume_physical s hbar GN G hG hGc q (fun _=>q.2) e
        (hJK q hq).2.1 (hea he) contDiffAt_const (hJK q hq).2.1.le
      have hC : radiusEmbedding (normalEmbedding s hbar GN G hG hGc q.1) (fun _ => q.2) q.2 =
          normalEmbedding s hbar GN G hG hGc q.1 := by
        funext z
        simp only [radiusEmbedding,div_self (hJK q hq).2.1.ne',one_smul]
      rw [hC] at hv
      exact hv
    exact hd.congr_of_eventuallyEq hev
  · intro q hq
    have hr := (hJK q hq).2.1
    let C := normalEmbedding s hbar GN G hG hGc q.1
    let D : Set (ℝ × Space) := {z | |z.1|<a ∧ ‖z.2‖<ρ₀}
    have hDo : IsOpen D :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    have hCD : ContDiffOn ℝ 2 C D :=
      (normalEmbedding_C2 s hbar GN G hG hGc q.1).mono inter_subset_left
    let d := (q.2+ρ₀)/2
    have hrd : q.2<d := by dsimp [d];linarith [hqρ q hq]
    have hdρ : d<ρ₀ := by dsimp [d];linarith [hqρ q hq]
    have hC₀ : ∀ y,(0,y)∈D → C (0,y)=referenceOrigin q.1+referenceSpace q.1 y :=
      fun y hy=>hFlat q.1 (hJK q hq).1 y hy.2
    have hDb : ∀ y∈Metric.closedBall (0:Space) d,(0,y)∈D := by
      intro y hy
      exact ⟨hezero,(show ‖y‖≤d by simpa using hy).trans_lt hdρ⟩
    obtain ⟨S,hS₀,hSc,hSfix,hSη⟩ := P6658Einstein.actual_local_fourier_fixed_volume_ck_return
      s hbar GN hhbar hGN C D hDo hCD (referenceOrigin q.1) (referenceTime q.1)
      (referenceSpace q.1) hC₀ (reference_frame_pairing s hbar GN q.1 (hL q.1 (hJK q hq).1).1)
      q.2 d hr hrd hDb
    have hSpos : ∀ᶠ e in 𝓝 (0:ℝ),0<S e :=
      hSc.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [hS₀];exact hr))
    have hSW : ∀ᶠ e in 𝓝 (0:ℝ),W ((q,e),S e)=W ((q,0),q.2) := by
      filter_upwards [hSfix,hSpos,Ioo_mem_nhds (by linarith : -ε<(0:ℝ)) hε] with e hf hp he
      exact (compactVolume_physical s hbar GN G hG hGc q S e hr (hea he)
        hSc.contDiffAt hp.le).symm.trans (hf.trans (hVbase q hq).symm)
    have hSb : ∀ᶠ e in 𝓝 (0:ℝ),|S e/q.2-1|<δ := by
      have hc : ContinuousAt (fun e=>|S e/q.2-1|) 0 :=
        ((hSc.continuous.continuousAt.div_const q.2).sub_const 1).abs
      have h0 : |S (0:ℝ)/q.2-1|<δ := by
        simpa only [hS₀,div_self hr.ne',sub_self,abs_zero] using hδ
      exact hc.eventually (Iio_mem_nhds h0)
    have hRS : (fun e=>R (q,e))=ᶠ[𝓝 (0:ℝ)] S := by
      filter_upwards [hSW,hSb,Ioo_mem_nhds (by linarith : -ε<(0:ℝ)) hε] with e hf hb he
      exact (huniq q hq e (he₀ he) (S e) hb hf).symm
    have hareaGerm := normal_area_radius_germ s hbar GN G hG hGc q.1
      (fun e=>R (q,e)) S q.2 hRS
    have hη : HasDerivAt (fun e=>(1/(4*GN*hbar))*gramArea
        (actualGram (P6614.metric s hbar GN) (radiusEmbedding C (fun t=>R (q,t)) q.2)) q.2 e)
        (-(2*Real.pi/hbar)*P6658Source.ckEnergy s hbar
          (referenceOrigin q.1) (referenceTime q.1) (referenceSpace q.1) q.2) 0 := by
      apply hSη.congr_of_eventuallyEq
      filter_upwards [hareaGerm] with e he
      rw [he]
    refine ⟨?_,hη⟩
    have hraw := hη.const_mul (4*GN*hbar)
    rw [P6658Source.actual_weightedEinstein_same_source]
    convert hraw using 1
    · funext e
      field_simp [hGN.ne',hhbar.ne'] <;> rfl
    · field_simp [hGN.ne',hhbar.ne']
      <;> ring

end SixBirdsQGGR.Continuum.P6674
end

