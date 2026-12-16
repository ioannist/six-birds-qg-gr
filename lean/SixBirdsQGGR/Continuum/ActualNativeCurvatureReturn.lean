import Lean.Util.CollectAxioms
import SixBirdsQGGR.Continuum.ActualNativeMetricJets
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000


/-! P6671 SOURCE ONLY. ROOT owns all compilation and qualification.
Only the already checked P6662 finite metric/source jets enter the native
readouts. Derivatives below are of fixed finite-dimensional smooth algebra,
or of the actual smooth physical field, never of a native sampler.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter
open scoped Topology ContDiff BigOperators Classical NNReal
namespace SixBirdsQGGR.Continuum.P6671
open C2AmbientLorentzChartConnection P6639 P6662

abbrev QData := Fin 3 → Fin 4 → Fin 4 → Mat

private abbrev rawMatrixNormedGroup : NormedAddCommGroup Mat :=
  inferInstanceAs (NormedAddCommGroup (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedGroup
private abbrev rawMatrixNormedSpace : NormedSpace ℝ Mat :=
  inferInstanceAs (NormedSpace ℝ (Fin 4 → Fin 4 → ℝ))
attribute [local instance] rawMatrixNormedSpace
private abbrev covectorNormedGroup : NormedAddCommGroup Covector := inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] ℝ))
attribute [local instance] covectorNormedGroup
private abbrev covectorNormedSpace : NormedSpace ℝ Covector := inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] ℝ))
attribute [local instance] covectorNormedSpace
private abbrev metricNormedGroup : NormedAddCommGroup Metric := inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] Covector))
attribute [local instance] metricNormedGroup
private abbrev metricNormedSpace : NormedSpace ℝ Metric := inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] Covector))
attribute [local instance] metricNormedSpace
private abbrev metricJetNormedGroup : NormedAddCommGroup MetricJet := inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] Metric))
attribute [local instance] metricJetNormedGroup
private abbrev metricJetNormedSpace : NormedSpace ℝ MetricJet := inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] Metric))
attribute [local instance] metricJetNormedSpace

abbrev HMetric := E4 →L[ℝ] MetricJet
private abbrev hmetricNormedGroup : NormedAddCommGroup HMetric :=
  inferInstanceAs (NormedAddCommGroup (E4 →L[ℝ] MetricJet))
attribute [local instance] hmetricNormedGroup
private abbrev hmetricNormedSpace : NormedSpace ℝ HMetric :=
  inferInstanceAs (NormedSpace ℝ (E4 →L[ℝ] MetricJet))
attribute [local instance] hmetricNormedSpace
abbrev AJet := Metric × (MetricJet × HMetric)
abbrev Pair := Metric × MetricJet
abbrev Out := Fin 6 → P6619.Index → P6619.Index → P6619.Index → P6619.Index → ℝ
private abbrev matrixRowNormedGroup : NormedAddCommGroup (Fin 4 → Mat) := inferInstance
attribute [local instance] matrixRowNormedGroup
private abbrev matrixRowNormedSpace : NormedSpace ℝ (Fin 4 → Mat) := inferInstance
attribute [local instance] matrixRowNormedSpace
private abbrev matrixBlockNormedGroup : NormedAddCommGroup (Fin 4 → Fin 4 → Mat) := inferInstance
attribute [local instance] matrixBlockNormedGroup
private abbrev matrixBlockNormedSpace : NormedSpace ℝ (Fin 4 → Fin 4 → Mat) := inferInstance
attribute [local instance] matrixBlockNormedSpace
private abbrev qdataNormedGroup : NormedAddCommGroup (QData) := inferInstance
attribute [local instance] qdataNormedGroup
private abbrev qdataNormedSpace : NormedSpace ℝ (QData) := inferInstance
attribute [local instance] qdataNormedSpace
private abbrev outOneNormedGroup : NormedAddCommGroup (P6619.Index → ℝ) := inferInstance
attribute [local instance] outOneNormedGroup
private abbrev outOneNormedSpace : NormedSpace ℝ (P6619.Index → ℝ) := inferInstance
attribute [local instance] outOneNormedSpace
private abbrev outTwoNormedGroup : NormedAddCommGroup (P6619.Index → P6619.Index → ℝ) := inferInstance
attribute [local instance] outTwoNormedGroup
private abbrev outTwoNormedSpace : NormedSpace ℝ (P6619.Index → P6619.Index → ℝ) := inferInstance
attribute [local instance] outTwoNormedSpace
private abbrev outThreeNormedGroup : NormedAddCommGroup (P6619.Index → P6619.Index → P6619.Index → ℝ) := inferInstance
attribute [local instance] outThreeNormedGroup
private abbrev outThreeNormedSpace : NormedSpace ℝ (P6619.Index → P6619.Index → P6619.Index → ℝ) := inferInstance
attribute [local instance] outThreeNormedSpace
private abbrev outFourNormedGroup : NormedAddCommGroup (P6619.Index → P6619.Index → P6619.Index → P6619.Index → ℝ) := inferInstance
attribute [local instance] outFourNormedGroup
private abbrev outFourNormedSpace : NormedSpace ℝ (P6619.Index → P6619.Index → P6619.Index → P6619.Index → ℝ) := inferInstance
attribute [local instance] outFourNormedSpace
private abbrev outNormedGroup : NormedAddCommGroup (Out) := inferInstance
attribute [local instance] outNormedGroup
private abbrev outNormedSpace : NormedSpace ℝ (Out) := inferInstance
attribute [local instance] outNormedSpace
private abbrev qdataComplete : CompleteSpace QData := inferInstance
attribute [local instance] qdataComplete
private abbrev outComplete : CompleteSpace Out := inferInstance
attribute [local instance] outComplete
private abbrev endomorphismNormedGroup : NormedAddCommGroup (E4 →L[ℝ] E4) := inferInstance
attribute [local instance] endomorphismNormedGroup
private abbrev endomorphismNormedSpace : NormedSpace ℝ (E4 →L[ℝ] E4) := inferInstance
attribute [local instance] endomorphismNormedSpace
private abbrev connectionNormedGroup : NormedAddCommGroup (Connection) := inferInstance
attribute [local instance] connectionNormedGroup
private abbrev connectionNormedSpace : NormedSpace ℝ (Connection) := inferInstance
attribute [local instance] connectionNormedSpace
private abbrev inverseNormedGroup : NormedAddCommGroup (Covector →L[ℝ] E4) := inferInstance
attribute [local instance] inverseNormedGroup
private abbrev inverseNormedSpace : NormedSpace ℝ (Covector →L[ℝ] E4) := inferInstance
attribute [local instance] inverseNormedSpace
private abbrev compositionNormedGroup : NormedAddCommGroup (Metric →L[ℝ] (E4 →L[ℝ] E4)) := inferInstance
attribute [local instance] compositionNormedGroup
private abbrev compositionNormedSpace : NormedSpace ℝ (Metric →L[ℝ] (E4 →L[ℝ] E4)) := inferInstance
attribute [local instance] compositionNormedSpace
private abbrev pairNormedGroup : NormedAddCommGroup (Pair) := inferInstance
attribute [local instance] pairNormedGroup
private abbrev pairNormedSpace : NormedSpace ℝ (Pair) := inferInstance
attribute [local instance] pairNormedSpace
private abbrev pairConnectionNormedGroup : NormedAddCommGroup (Pair →L[ℝ] Connection) := inferInstance
attribute [local instance] pairConnectionNormedGroup
private abbrev pairConnectionNormedSpace : NormedSpace ℝ (Pair →L[ℝ] Connection) := inferInstance
attribute [local instance] pairConnectionNormedSpace
private abbrev connectionJetNormedGroup : NormedAddCommGroup (E4 →L[ℝ] Connection) := inferInstance
attribute [local instance] connectionJetNormedGroup
private abbrev connectionJetNormedSpace : NormedSpace ℝ (E4 →L[ℝ] Connection) := inferInstance
attribute [local instance] connectionJetNormedSpace

/-- Fixed coordinate embedding, not an inverse or metric-valued oracle. -/
def tensorize : Mat →L[ℝ] P6614.Tensor :=
  ContinuousLinearMap.pi (fun a => ContinuousLinearMap.pi (fun b =>
    (ContinuousLinearMap.proj (P6619.slot b) : (Fin 4 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (P6619.slot a) : Mat →L[ℝ] (Fin 4 → ℝ))))
def lowerMatrix : Mat →L[ℝ] Metric := P6619.tensorEmbed.comp tensorize

section Assembly
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- The unique linear map with the four specified coordinate-vector values. -/
def basisAssembly : (Fin 4 → F) →L[ℝ] (E4 →L[ℝ] F) :=
  ∑ i : Fin 4, (ContinuousLinearMap.smulRightL ℝ E4 F
    (ContinuousLinearMap.proj i)).comp (ContinuousLinearMap.proj i)
theorem basisAssembly_apply (A : Fin 4 → F) (v : E4) :
    basisAssembly A v = ∑ i : Fin 4, v i • A i := by simp [basisAssembly]
theorem basisAssembly_values (T : E4 →L[ℝ] F) :
    basisAssembly (fun i => T (coordinate i)) = T := by
  ext v
  rw [basisAssembly_apply]
  have hv : (∑ i : Fin 4, v i • coordinate i) = v := by
    ext j
    simp [coordinate,Pi.single_apply]
  calc
    (∑ i : Fin 4, v i • T (coordinate i)) = T (∑ i : Fin 4, v i • coordinate i) := by simp
    _ = T v := by rw [hv]
end Assembly

def assemble (q : QData) : AJet :=
  (lowerMatrix (q 0 0 0),
    (basisAssembly (fun i => lowerMatrix (q 1 i 0)),
      basisAssembly (fun i => basisAssembly (fun j => lowerMatrix (q 2 i j)))))
theorem assemble_smooth : ContDiff ℝ ∞ assemble := by
  have hq (r : Fin 3) (i j : Fin 4) :
      ContDiff ℝ ∞ (fun q : QData => q r i j) := by fun_prop
  unfold assemble
  apply ContDiff.prodMk
  · exact lowerMatrix.contDiff.comp (hq 0 0 0)
  apply ContDiff.prodMk
  · exact (basisAssembly (F:=Metric)).contDiff.comp
      (contDiff_pi.2 fun i => lowerMatrix.contDiff.comp (hq 1 i 0))
  · exact (basisAssembly (F:=MetricJet)).contDiff.comp
      (contDiff_pi.2 fun i => (basisAssembly (F:=Metric)).contDiff.comp
        (contDiff_pi.2 fun j => lowerMatrix.contDiff.comp (hq 2 i j)))

def fieldJet (G : E4 → Metric) (x : E4) : AJet :=
  (G x,(fderiv ℝ G x,fderiv ℝ (fderiv ℝ G) x))
def coordinateJet (f : E4 → Mat) (x : E4) : QData :=
  fun r i j => rawJet f r (coordinate i) (coordinate j) x

theorem assemble_coordinateJet (f : E4 → Mat) (hf : ContDiff ℝ ∞ f) (x : E4) :
    assemble (coordinateJet f x) = fieldJet (fun y => lowerMatrix (f y)) x := by
  let L₁ : (E4 →L[ℝ] Mat) →L[ℝ] (E4 →L[ℝ] Metric) :=
    ContinuousLinearMap.compL ℝ E4 Mat Metric lowerMatrix
  have hD (y : E4) : fderiv ℝ (fun z => lowerMatrix (f z)) y = L₁ (fderiv ℝ f y) :=
    (lowerMatrix.hasFDerivAt.comp y ((hf.differentiable (by simp) y).hasFDerivAt)).fderiv
  have hDfun : fderiv ℝ (fun z => lowerMatrix (f z)) = fun y => L₁ (fderiv ℝ f y) := funext hD
  have hH : fderiv ℝ (fderiv ℝ (fun z => lowerMatrix (f z))) x =
      L₁.comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [hDfun]
    exact (L₁.hasFDerivAt.comp x
      (((hf.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x).hasFDerivAt)).fderiv
  apply Prod.ext
  · simp [assemble,coordinateJet,fieldJet,rawJet]
  apply Prod.ext
  · change basisAssembly (fun i => lowerMatrix (fderiv ℝ f x (coordinate i))) =
      fderiv ℝ (fun z => lowerMatrix (f z)) x
    rw [hD]
    exact basisAssembly_values (L₁ (fderiv ℝ f x))
  · change basisAssembly (fun i => basisAssembly
        (fun j => lowerMatrix (fderiv ℝ (fderiv ℝ f) x (coordinate i) (coordinate j)))) =
        fderiv ℝ (fderiv ℝ (fun z => lowerMatrix (f z))) x
    rw [hH]
    have heq (i : Fin 4) : basisAssembly
        (fun j => lowerMatrix (fderiv ℝ (fderiv ℝ f) x (coordinate i) (coordinate j))) =
        L₁ (fderiv ℝ (fderiv ℝ f) x (coordinate i)) := by
      have hb := basisAssembly_values (F:=Metric)
        (L₁ (fderiv ℝ (fderiv ℝ f) x (coordinate i)))
      simpa only [L₁,ContinuousLinearMap.compL_apply,ContinuousLinearMap.comp_apply] using hb
    simp_rw [heq]
    exact basisAssembly_values (L₁.comp (fderiv ℝ (fderiv ℝ f) x))

def flipMetric : Metric →L[ℝ] Metric :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 ℝ).toContinuousLinearEquiv.toContinuousLinearMap
def flipJet : MetricJet →L[ℝ] MetricJet :=
  (ContinuousLinearMap.flipₗᵢ ℝ E4 E4 Covector).toContinuousLinearEquiv.toContinuousLinearMap
def koszul (D : MetricJet) : MetricJet :=
  (2 : ℝ)⁻¹ • (D+D.flip-flipMetric.comp D.flip)
def connectionMap (p : Pair) : Connection :=
  (ContinuousLinearMap.compL ℝ E4 Covector E4 p.1.inverse).comp (koszul p.2)
def jetPair (J : AJet) : Pair := (J.1,J.2.1)
def jetVariation (J : AJet) : E4 →L[ℝ] Pair := J.2.1.prod J.2.2
def connectionD (J : AJet) : E4 →L[ℝ] Connection :=
  (fderiv ℝ connectionMap (jetPair J)).comp (jetVariation J)

theorem connectionMap_field (G : E4 → Metric) (x : E4) :
    connectionMap (jetPair (fieldJet G x)) = Gamma G x := rfl

theorem connectionMap_smooth (p : Pair) (hp : p.1.IsInvertible) :
    ContDiffAt ℝ ∞ connectionMap p := by
  have hi := (hp.contDiffAt_map_inverse (n:=∞)).comp p contDiffAt_fst
  have hk : ContDiffAt ℝ ∞ (fun q : Pair => koszul q.2) p := by
    have hD : ContDiffAt ℝ ∞ (fun q : Pair => q.2) p := contDiffAt_snd
    have hF := flipJet.contDiff.contDiffAt.comp p hD
    have hR : ContDiffAt ℝ ∞ (fun q : Pair => flipMetric.comp q.2.flip) p :=
      contDiffAt_const.clm_comp hF
    exact ((hD.add hF).sub hR).const_smul _
  have hP : ContDiffAt ℝ ∞ (fun q : Pair =>
      ContinuousLinearMap.compL ℝ E4 Covector E4 q.1.inverse) p :=
    by
      let L : (Covector →L[ℝ] E4) →L[ℝ]
          ((E4 →L[ℝ] Covector) →L[ℝ] (E4 →L[ℝ] E4)) :=
        ContinuousLinearMap.compL ℝ E4 Covector E4
      exact L.contDiff.contDiffAt.comp p hi
  exact hP.clm_comp hk

theorem connectionD_field (G : E4 → Metric) (hG : ContDiff ℝ ∞ G)
    (x : E4) (hx : (G x).IsInvertible) :
    connectionD (fieldJet G x) = fderiv ℝ (Gamma G) x := by
  have hpair : HasFDerivAt (fun y => (G y,fderiv ℝ G y))
      ((fderiv ℝ G x).prod (fderiv ℝ (fderiv ℝ G) x)) x :=
    ((hG.differentiable (by simp) x).hasFDerivAt).prodMk
      (((hG.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
  have hc := ((connectionMap_smooth (G x,fderiv ℝ G x) hx).differentiableAt (by simp)).hasFDerivAt.comp x hpair
  exact hc.fderiv.symm

def inverseComponent (J : AJet) (a b : P6619.Index) : ℝ :=
  J.1.inverse (ContinuousLinearMap.proj (P6619.slot b)) (P6619.slot a)
def gammaComponent (J : AJet) (a b d : P6619.Index) : ℝ :=
  connectionMap (jetPair J) (P6619.frame b) (P6619.frame d) (P6619.slot a)
def gammaDerivative (J : AJet) (a b d c : P6619.Index) : ℝ :=
  connectionD J (P6619.frame c) (P6619.frame b) (P6619.frame d) (P6619.slot a)
def riemannComponent (J : AJet) (a b c d : P6619.Index) : ℝ :=
  gammaDerivative J a b d c-gammaDerivative J a b c d+
    ∑ f, (gammaComponent J a f c*gammaComponent J f b d-
      gammaComponent J a f d*gammaComponent J f b c)
def ricciComponent (J : AJet) (b d : P6619.Index) : ℝ := ∑ a, riemannComponent J a b a d
def scalarComponent (J : AJet) : ℝ := ∑ a, ∑ b, inverseComponent J a b*ricciComponent J a b
def einsteinComponent (J : AJet) (b d : P6619.Index) : ℝ :=
  ricciComponent J b d-(1/2 : ℝ)*J.1 (P6619.frame b) (P6619.frame d)*scalarComponent J
def readJet (J : AJet) : Out := fun k a b c d =>
  if k=0 then inverseComponent J a b else if k=1 then gammaComponent J a b c else
  if k=2 then riemannComponent J a b c d else if k=3 then ricciComponent J a b else
  if k=4 then scalarComponent J else einsteinComponent J a b
def read (q : QData) : Out := readJet (assemble q)
def response (q h : QData) : Out := fderiv ℝ read q h
def pairRead (z : QData × QData) : Out × Out := (read z.1,response z.1 z.2)
def admissible : Set QData := {q | (assemble q).1.IsInvertible}

theorem admissible_open : IsOpen admissible := by
  have h : IsOpen {L : Metric | L.IsInvertible} := by
    delta ContinuousLinearMap.IsInvertible
    exact ContinuousLinearEquiv.isOpen (𝕜:=ℝ) (E:=E4) (F:=Covector)
  exact h.preimage (continuous_fst.comp assemble_smooth.continuous)

theorem readJet_smooth (J : AJet) (hJ : J.1.IsInvertible) :
    ContDiffAt ℝ ∞ readJet J := by
  have hp : ContDiffAt ℝ ∞ jetPair J := by unfold jetPair; fun_prop
  have hi := (hJ.contDiffAt_map_inverse (n:=∞)).comp J contDiffAt_fst
  have hc := (connectionMap_smooth (jetPair J) hJ).comp J hp
  have hd : ContDiffAt ℝ ∞ (fun L : AJet => fderiv ℝ connectionMap (jetPair L)) J :=
    ((connectionMap_smooth (jetPair J) hJ).fderiv_right (m:=∞) (by simp)).comp J hp
  have hv : ContDiffAt ℝ ∞ jetVariation J := by
    unfold jetVariation
    have heq : (fun L : AJet => L.2.1.prod L.2.2) =
        (fun L : AJet => (ContinuousLinearMap.inl ℝ Metric MetricJet).comp L.2.1+
          (ContinuousLinearMap.inr ℝ Metric MetricJet).comp L.2.2) := by
      funext L
      ext v <;> simp
    rw [heq]
    exact (contDiffAt_const.clm_comp (by fun_prop)).add
      (contDiffAt_const.clm_comp (by fun_prop))
  have hdC : ContDiffAt ℝ ∞ connectionD J := hd.clm_comp hv
  apply contDiffAt_pi.2
  intro k
  apply contDiffAt_pi.2
  intro a
  apply contDiffAt_pi.2
  intro b
  apply contDiffAt_pi.2
  intro c
  apply contDiffAt_pi.2
  intro d
  have hI (u v : P6619.Index) : ContDiffAt ℝ ∞ (fun L => inverseComponent L u v) J := by
    exact (ContinuousLinearMap.proj (P6619.slot u) : E4 →L[ℝ] ℝ).contDiff.contDiffAt.comp J
      (hi.clm_apply contDiffAt_const)
  have hC (u v w : P6619.Index) : ContDiffAt ℝ ∞ (fun L => gammaComponent L u v w) J := by
    exact (ContinuousLinearMap.proj (P6619.slot u) : E4 →L[ℝ] ℝ).contDiff.contDiffAt.comp J
      ((hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hDC (u v w t : P6619.Index) : ContDiffAt ℝ ∞ (fun L => gammaDerivative L u v w t) J := by
    exact (ContinuousLinearMap.proj (P6619.slot u) : E4 →L[ℝ] ℝ).contDiff.contDiffAt.comp J
      (((hdC.clm_apply contDiffAt_const).clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  have hR (u v w t : P6619.Index) : ContDiffAt ℝ ∞ (fun L => riemannComponent L u v w t) J :=
    ((hDC u v t w).sub (hDC u v w t)).add
      (ContDiffAt.sum fun f _ => ((hC u f w).mul (hC f v t)).sub ((hC u f t).mul (hC f v w)))
  have hRic (u v : P6619.Index) : ContDiffAt ℝ ∞ (fun L => ricciComponent L u v) J :=
    ContDiffAt.sum fun f _ => hR f u f v
  have hSc : ContDiffAt ℝ ∞ scalarComponent J :=
    ContDiffAt.sum fun u _ => ContDiffAt.sum fun v _ => (hI u v).mul (hRic u v)
  fin_cases k
  · simpa [readJet] using hI a b
  · simpa [readJet] using hC a b c
  · simpa [readJet] using hR a b c d
  · simpa [readJet] using hRic a b
  · simpa [readJet] using hSc
  · simpa [readJet,einsteinComponent] using (hRic a b).sub
      (((contDiffAt_const.mul ((contDiffAt_fst.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).mul hSc))

theorem read_smooth (q : QData) (hq : q ∈ admissible) : ContDiffAt ℝ ∞ read q :=
  (readJet_smooth (assemble q) hq).comp q assemble_smooth.contDiffAt
theorem pairRead_smooth (z : QData × QData) (hz : z.1 ∈ admissible) :
    ContDiffAt ℝ ∞ pairRead z := by
  have h := read_smooth z.1 hz
  exact (h.comp z contDiffAt_fst).prodMk
    (((h.fderiv_right (m:=∞) (by simp)).comp z contDiffAt_fst).clm_apply contDiffAt_snd)

def evaluateConnection (a b d : P6619.Index) : Connection →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (P6619.slot a) : E4 →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.apply ℝ E4 (P6619.frame d)).comp
      (ContinuousLinearMap.apply ℝ (E4 →L[ℝ] E4) (P6619.frame b)))

theorem gammaDerivative_actual (g : P6619.Coord → P6619.Tensor)
    (hg : ContDiff ℝ ∞ g) (x : P6619.Coord)
    (hx : (P6619.liftMetric g (P6619.chart x)).IsInvertible)
    (a b d c : P6619.Index) :
    gammaDerivative (fieldJet (P6619.liftMetric g) (P6619.chart x)) a b d c =
      fderiv ℝ (fun y => P6619.actualGamma g y a b d) x (P6614.basis c) := by
  let G := P6619.liftMetric g
  have hG : ContDiff ℝ ∞ G := P6619.tensorEmbed.contDiff.comp (hg.comp P6619.chart.symm.contDiff)
  have hpair : HasFDerivAt (fun y => (G y,fderiv ℝ G y))
      ((fderiv ℝ G (P6619.chart x)).prod
        (fderiv ℝ (fderiv ℝ G) (P6619.chart x))) (P6619.chart x) :=
    ((hG.differentiable (by simp) _).hasFDerivAt).prodMk
      (((hG.fderiv_right (m:=∞) (by simp)).differentiable (by simp) _).hasFDerivAt)
  have hΓ : HasFDerivAt (Gamma G)
      (connectionD (fieldJet G (P6619.chart x))) (P6619.chart x) := by
    have hcomp :=
      ((connectionMap_smooth (G (P6619.chart x),fderiv ℝ G (P6619.chart x)) hx).differentiableAt
        (by simp)).hasFDerivAt.comp (P6619.chart x) hpair
    simpa only [connectionD,jetPair,jetVariation,fieldJet,Function.comp_def] using hcomp
  have he := (evaluateConnection a b d).hasFDerivAt.comp (P6619.chart x) hΓ
  have hc := he.comp x P6619.chart.hasFDerivAt
  have hfun : (fun y => evaluateConnection a b d (Gamma G (P6619.chart y))) =
      (fun y => P6619.actualGamma g y a b d) := rfl
  change HasFDerivAt
    (fun y => evaluateConnection a b d (Gamma G (P6619.chart y))) _ x at hc
  rw [hfun] at hc
  rw [hc.fderiv]
  simp only [gammaDerivative,ContinuousLinearMap.comp_apply,evaluateConnection,
    ContinuousLinearMap.apply_apply,ContinuousLinearMap.proj_apply]
  exact (congrArg (fun v : E4 => connectionD (fieldJet G (P6619.chart x)) v
      (P6619.frame b) (P6619.frame d) (P6619.slot a))
    (show P6619.chart.toContinuousLinearMap (P6614.basis c)=P6619.frame c
      from P6619.chart_basis c)).symm

theorem liftMetric_frame (g : P6619.Coord → P6619.Tensor) (x : P6619.Coord)
    (a b : P6619.Index) :
    P6619.liftMetric g (P6619.chart x) (P6619.frame a) (P6619.frame b) = g x a b := by
  simp [P6619.liftMetric]

def actualOut (g : P6619.Coord → P6619.Tensor) (x : P6619.Coord) : Out := fun k a b c d =>
  if k=0 then P6619.actualInverse g x a b else if k=1 then P6619.actualGamma g x a b c else
  if k=2 then P6619.actualRiemann g x a b c d else if k=3 then P6619.actualRicci g x a b else
  if k=4 then P6619.actualScalar g x else P6619.actualEinstein g x a b

/-- Exact identification with the EXISTING actual lowering-inverse,
Koszul connection and the SAME R^a_bcd sign/index convention. -/
theorem readJet_actual (g : P6619.Coord → P6619.Tensor) (hg : ContDiff ℝ ∞ g)
    (x : P6619.Coord) (hx : (P6619.liftMetric g (P6619.chart x)).IsInvertible) :
    readJet (fieldJet (P6619.liftMetric g) (P6619.chart x)) = actualOut g x := by
  have hD := gammaDerivative_actual g hg x hx
  have hR (a b c d : P6619.Index) :
      riemannComponent (fieldJet (P6619.liftMetric g) (P6619.chart x)) a b c d =
      P6619.actualRiemann g x a b c d := by
    simp only [riemannComponent,hD,gammaComponent,connectionMap_field,P6619.actualRiemann,
      P6619.actualGamma]
  have hRic (a b : P6619.Index) :
      ricciComponent (fieldJet (P6619.liftMetric g) (P6619.chart x)) a b = P6619.actualRicci g x a b := by
    simp only [ricciComponent,hR,P6619.actualRicci]
  have hI (a b : P6619.Index) :
      inverseComponent (fieldJet (P6619.liftMetric g) (P6619.chart x)) a b = P6619.actualInverse g x a b := rfl
  have hS : scalarComponent (fieldJet (P6619.liftMetric g) (P6619.chart x)) = P6619.actualScalar g x := by
    simp only [scalarComponent,hI,hRic,P6619.actualScalar]
  ext k a b c d
  fin_cases k
  · simp [readJet,actualOut,hI]
  · rfl
  · simpa [readJet,actualOut] using hR a b c d
  · simpa [readJet,actualOut] using hRic a b
  · simpa [readJet,actualOut] using hS
  · simpa only [readJet,actualOut,Fin.reduceFinMk,einsteinComponent,hRic,hS,
      fieldJet,Prod.fst, liftMetric_frame,P6619.actualEinstein] using
      (show (ricciComponent (fieldJet (P6619.liftMetric g) (P6619.chart x)) a b-
        (1/2 : ℝ)*P6619.liftMetric g (P6619.chart x) (P6619.frame a) (P6619.frame b)*
          scalarComponent (fieldJet (P6619.liftMetric g) (P6619.chart x))) =
        P6619.actualEinstein g x a b by rw [hRic,hS,liftMetric_frame]; rfl)

def actualQ (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (x : E4) : QData :=
  coordinateJet (actualField s hbar GN e) x
def actualSourceQ (s : P6614.SpinTwoSource) (hbar GN : ℝ) (x : E4) : QData :=
  coordinateJet (perturbation s hbar GN) x
def nativeQ (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (k : ℕ) (x : E4) : QData :=
  fun r i j => nativeJet s hbar GN e (diagonalStage k) r i j (diagonalStep k) x
def nativeSourceQ (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (k : ℕ) (x : E4) : QData :=
  fun r i j => nativeSourceJet s hbar GN e (diagonalStage k) r i j (diagonalStep k) (diagonalStep k) x
def nativeOut (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (k : ℕ) (x : E4) : Out :=
  read (nativeQ s hbar GN e k x)
def nativeResponse (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (k : ℕ) (x : E4) : Out :=
  response (nativeQ s hbar GN e k x) (nativeSourceQ s hbar GN e k x)

theorem actualField_smooth (s : P6614.SpinTwoSource) (hbar GN e : ℝ) :
    ContDiff ℝ ∞ (actualField s hbar GN e) := by
  rw [actual_affine]
  exact contDiff_const.add ((perturbation_smooth s hbar GN).const_smul e)

theorem lower_actual (s : P6614.SpinTwoSource) (hbar GN e : ℝ) :
    (fun y => lowerMatrix (actualField s hbar GN e y)) =
      P6619.liftMetric (P6619.family (P6614.metric s hbar GN) e) := by
  funext y
  apply congrArg P6619.tensorEmbed
  ext a b
  cases a <;> cases b <;> rfl

theorem assemble_actual (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (x : E4) :
    assemble (actualQ s hbar GN e x) =
      fieldJet (P6619.liftMetric (P6619.family (P6614.metric s hbar GN) e)) x := by
  rw [actualQ,assemble_coordinateJet _ (actualField_smooth s hbar GN e),lower_actual]

theorem actual_admissible (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) (x : E4) : actualQ s hbar GN e x ∈ admissible := by
  rw [admissible,Set.mem_setOf_eq,assemble_actual]
  exact P6651.actual_sourceInterval_in_locus s hbar GN e he x 0

theorem actual_read_identification (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (x : E4)
    (hq : actualQ s hbar GN e x ∈ admissible) :
    read (actualQ s hbar GN e x) =
      actualOut (P6619.family (P6614.metric s hbar GN) e) (P6619.chart.symm x) := by
  have hg : ContDiff ℝ ∞ (P6619.family (P6614.metric s hbar GN) e) := by
    exact contDiff_const.add
      ((contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
        P6614.actual_metric_smooth s hbar GN a b).const_smul e)
  have h := readJet_actual (P6619.family (P6614.metric s hbar GN) e) hg (P6619.chart.symm x)
    (by simpa [assemble_actual,admissible,fieldJet] using hq)
  simpa only [read,assemble_actual,ContinuousLinearEquiv.apply_symm_apply] using h

theorem coordinateJet_smooth (f : E4 → Mat) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (coordinateJet f) := by
  apply contDiff_pi.2
  intro r
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  have hD := hf.fderiv_right (m:=∞) (by simp)
  have hH := hD.fderiv_right (m:=∞) (by simp)
  fin_cases r
  · simpa [coordinateJet,rawJet] using hf
  · simpa [coordinateJet,rawJet] using hD.clm_apply contDiff_const
  · simpa [coordinateJet,rawJet] using (hH.clm_apply contDiff_const).clm_apply contDiff_const

theorem actual_pair_continuous (s : P6614.SpinTwoSource) (hbar GN : ℝ) :
    Continuous (fun z : ℝ × E4 => (actualQ s hbar GN z.1 z.2,actualSourceQ s hbar GN z.2)) := by
  have hH := (coordinateJet_smooth _ (perturbation_smooth s hbar GN)).continuous
  have hq : (fun z : ℝ × E4 => actualQ s hbar GN z.1 z.2) =
      (fun z => (fun r i j => if r=0 then flat else (0 : Mat))+z.1 • actualSourceQ s hbar GN z.2) := by
    funext z r i j
    exact actual_jet_affine s hbar GN z.1 r i j z.2
  apply Continuous.prodMk
  · rw [hq]
    exact continuous_const.add (continuous_fst.smul (hH.comp continuous_snd))
  · exact hH.comp continuous_snd

theorem actualQ_source_derivative (s : P6614.SpinTwoSource) (hbar GN e : ℝ) (x : E4) :
    HasDerivAt (fun t => actualQ s hbar GN t x) (actualSourceQ s hbar GN x) e := by
  exact hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j =>
    actual_jet_source_derivative s hbar GN e r i j x

/-- Physical first source response of every actual inverse/connection/
curvature readout, retaining every source-space mixed metric jet. -/
theorem actual_response_derivative (s : P6614.SpinTwoSource) (hbar GN e : ℝ)
    (he : |e| ≤ sourceInterval s hbar GN) (x : E4) :
    HasDerivAt (fun t => actualOut (P6619.family (P6614.metric s hbar GN) t) (P6619.chart.symm x))
      (response (actualQ s hbar GN e x) (actualSourceQ s hbar GN x)) e := by
  have hq := actual_admissible s hbar GN e he x
  have hD := actualQ_source_derivative s hbar GN e x
  have h := ((read_smooth _ hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt e hD
  have hnear : ∀ᶠ t in 𝓝 e, actualQ s hbar GN t x ∈ admissible :=
    hD.continuousAt.eventually (admissible_open.mem_nhds hq)
  apply h.congr_of_eventuallyEq
  filter_upwards [hnear] with t ht
  exact (actual_read_identification s hbar GN t x ht).symm

section Stability
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [FiniteDimensional ℝ W]

/-- Universal composition/stability law. The collar and Lipschitz constant
are EARNED from smoothness near a compact set. Neither is supplied as a
desired estimator bound or a target-valued record field. -/
theorem compact_smooth_stability (f : V → W) (Ω : Set V) (hΩ : IsOpen Ω)
    (hf : ∀ v ∈ Ω, ContDiffAt ℝ ∞ f v) (C : Set V) (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∃ (δ : ℝ) (A : ℝ≥0), 0 < δ ∧ ∀ v ∈ C, ∀ w : V,
      ‖w-v‖ < δ → w ∈ Ω ∧ ‖f w-f v‖ ≤ (A : ℝ)*‖w-v‖ := by
  let C' : Set (V × W) := (fun v : V => (v,(0 : W))) '' C
  let Ω' : Set (V × W) := Ω ×ˢ Set.univ
  let F : V × W → V × W := fun z => (0,f z.1)
  have hC' : IsCompact C' := hC.image (continuous_id.prodMk continuous_const)
  have hΩ' : IsOpen Ω' := hΩ.prod isOpen_univ
  have hCΩ' : C' ⊆ Ω' := by rintro z ⟨v,hv,rfl⟩; exact ⟨hCΩ hv,Set.mem_univ _⟩
  have hF : ContDiffOn ℝ ∞ F Ω' := by
    intro z hz
    exact (contDiffAt_const.prodMk ((hf z.1 hz.1).comp z contDiffAt_fst)).contDiffWithinAt
  obtain ⟨G,U,hU,hCU,hUΩ,hG,hGc,hGF⟩ :=
    P6651.compact_field_extension F Ω' hΩ' hF C' hC' hCΩ'
  obtain ⟨δ,hδ,hδU⟩ := hC'.exists_thickening_subset_open hU hCU
  obtain ⟨A,hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hGc hG (by simp)
  refine ⟨δ,A,hδ,?_⟩
  intro v hv w hw
  have hvC : (v,(0 : W)) ∈ C' := ⟨v,hv,rfl⟩
  have hwU : (w,(0 : W)) ∈ U := hδU (Metric.mem_thickening_iff.2
    ⟨(v,0),hvC,by simpa [dist_eq_norm,Prod.norm_def] using hw⟩)
  have hvU : (v,(0 : W)) ∈ U := hCU hvC
  refine ⟨(hUΩ hwU).1,?_⟩
  have hb := hA.dist_le_mul (w,(0 : W)) (v,0)
  rw [hGF hwU,hGF hvU] at hb
  simpa [F,dist_eq_norm,Prod.norm_def] using hb
end Stability

def actualCompact (s : P6614.SpinTwoSource) (hbar GN : ℝ) (K : Set E4) : Set (QData × QData) :=
  (fun z : ℝ × E4 => (actualQ s hbar GN z.1 z.2,actualSourceQ s hbar GN z.2)) ''
    (Icc (-sourceInterval s hbar GN) (sourceInterval s hbar GN) ×ˢ K)

/-- Actual full-interval compact family earns ONE common nondegenerate
collar for every output AND its physical first-source response. -/
theorem actual_uniform_stability (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E4) (hK : IsCompact K) :
    ∃ (δ : ℝ) (A : ℝ≥0), 0 < δ ∧
      ∀ z ∈ actualCompact s hbar GN K, ∀ w : QData × QData,
        ‖w-z‖ < δ → w.1 ∈ admissible ∧
          ‖pairRead w-pairRead z‖ ≤ (A : ℝ)*‖w-z‖ := by
  have hC : IsCompact (actualCompact s hbar GN K) :=
    (isCompact_Icc.prod hK).image (actual_pair_continuous s hbar GN)
  have hΩ : IsOpen (admissible ×ˢ (Set.univ : Set QData)) := admissible_open.prod isOpen_univ
  have hCΩ : actualCompact s hbar GN K ⊆ admissible ×ˢ (Set.univ : Set QData) := by
    rintro z ⟨⟨e,x⟩,heK,rfl⟩
    exact ⟨actual_admissible s hbar GN e (abs_le.mpr heK.1) x,Set.mem_univ _⟩
  obtain ⟨δ,A,hδ,hA⟩ := compact_smooth_stability pairRead _ hΩ
    (fun z hz => pairRead_smooth z hz.1) _ hC hCΩ
  exact ⟨δ,A,hδ,fun z hz w hw => ⟨(hA z hz w hw).1.1,(hA z hz w hw).2⟩⟩

def nativeBudget (k : ℕ) : ℝ := (diagonalStep k)^5+diagonalStep k
theorem nativeBudget_nonneg (k : ℕ) : 0 ≤ nativeBudget k := by
  have h := Decoder.scale_pos k
  unfold nativeBudget diagonalStep
  positivity
theorem nativeBudget_zero : Tendsto nativeBudget atTop (𝓝 0) := by
  simpa [nativeBudget] using ((Decoder.scale_zero.pow 5).add Decoder.scale_zero)

/-- Accepted all-coordinate metric/source-jet estimates assembled in ONE
finite-dimensional carrier, on the SAME cofinal native stages and steps. -/
theorem actual_native_pair_error (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E4) (hK : IsCompact K) (J : Set ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hJ : ∀ e ∈ J, |e|+μ ≤ sourceInterval s hbar GN) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ e ∈ J, ∀ x ∈ K,
      ‖(nativeQ s hbar GN e k x,nativeSourceQ s hbar GN e k x)-
        (actualQ s hbar GN e x,actualSourceQ s hbar GN x)‖ ≤ B*nativeBudget k := by
  obtain ⟨B,hB,hquant⟩ := actual_native_metric_source_jet_error s hbar GN K hK
  have hmargin : ∀ᶠ k : ℕ in atTop, diagonalStep k ≤ μ :=
    (Decoder.scale_zero.eventually (Iio_mem_nhds hμ)).mono (fun k h => h.le)
  refine ⟨B,hB,?_⟩
  filter_upwards [diagonal_stage_cofinal.eventually hquant,hmargin] with k hk hm
  intro e he x hx
  have hbound (r : Fin 3) (i j : Fin 4) :=
    hk e (diagonalStep k) (diagonalStep k) (Decoder.scale_pos k) (Decoder.scale_le_one k)
      (by linarith [hJ e he]) (Decoder.scale_pos k) (Decoder.scale_le_one k) x hx r i j
  have hb (r : Fin 3) := mul_le_mul_of_nonneg_left (diagonal_budget k r) hB
  have hnon : 0 ≤ B*nativeBudget k := mul_nonneg hB (nativeBudget_nonneg k)
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hnon).2
    intro r
    apply (pi_norm_le_iff_of_nonneg hnon).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hnon).2
    intro j
    exact (hbound r i j).1.trans (hb r)
  · apply (pi_norm_le_iff_of_nonneg hnon).2
    intro r
    apply (pi_norm_le_iff_of_nonneg hnon).2
    intro i
    apply (pi_norm_le_iff_of_nonneg hnon).2
    intro j
    exact (hbound r i j).2.trans (hb r)

/-- ACTUAL CONSUMER ENDPOINT. The six output kinds are inverse,
Christoffel, Riemann, Ricci, scalar, Einstein in that order. The response
target is proved to be their physical first source derivative above.
Every reconstructed lowering is eventually invertible, earned uniformly.
No new global/Lambda/field-equation premise occurs. -/
theorem actual_native_curvature_response_return (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E4) (hK : IsCompact K) (J : Set ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hJ : ∀ e ∈ J, |e|+μ ≤ sourceInterval s hbar GN) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ e ∈ J, ∀ x ∈ K,
      (assemble (nativeQ s hbar GN e k x)).1.IsInvertible ∧
      ‖nativeOut s hbar GN e k x-
        actualOut (P6619.family (P6614.metric s hbar GN) e) (P6619.chart.symm x)‖ ≤ C*nativeBudget k ∧
      ‖nativeResponse s hbar GN e k x-
        response (actualQ s hbar GN e x) (actualSourceQ s hbar GN x)‖ ≤ C*nativeBudget k := by
  obtain ⟨δ,A,hδ,hA⟩ := actual_uniform_stability s hbar GN K hK
  obtain ⟨B,hB,hinput⟩ := actual_native_pair_error s hbar GN K hK J μ hμ hJ
  have hsmall : ∀ᶠ k : ℕ in atTop, B*nativeBudget k < δ :=
    (nativeBudget_zero.const_mul B).eventually (Iio_mem_nhds (by simpa using hδ))
  refine ⟨(A : ℝ)*B,mul_nonneg A.coe_nonneg hB,?_⟩
  filter_upwards [hinput,hsmall] with k hk hsmallk
  intro e he x hx
  have he0 : |e| ≤ sourceInterval s hbar GN := by linarith [hJ e he]
  have hz : (actualQ s hbar GN e x,actualSourceQ s hbar GN x) ∈ actualCompact s hbar GN K :=
    ⟨(e,x),⟨abs_le.mp he0,hx⟩,rfl⟩
  have herr := hk e he x hx
  have hs := hA _ hz (nativeQ s hbar GN e k x,nativeSourceQ s hbar GN e k x)
    (herr.trans_lt hsmallk)
  have hnorm : ‖pairRead (nativeQ s hbar GN e k x,nativeSourceQ s hbar GN e k x)-
      pairRead (actualQ s hbar GN e x,actualSourceQ s hbar GN x)‖ ≤
      ((A : ℝ)*B)*nativeBudget k := hs.2.trans (by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left herr A.coe_nonneg)
  rw [show pairRead (nativeQ s hbar GN e k x,nativeSourceQ s hbar GN e k x) =
      (nativeOut s hbar GN e k x,nativeResponse s hbar GN e k x) by rfl,
    pairRead,actual_read_identification s hbar GN e x (actual_admissible s hbar GN e he0 x)] at hnorm
  rw [Prod.norm_def] at hnorm
  exact ⟨hs.1,(le_max_left _ _).trans hnorm,(le_max_right _ _).trans hnorm⟩

theorem actual_native_curvature_response_uniform (s : P6614.SpinTwoSource) (hbar GN : ℝ)
    (K : Set E4) (hK : IsCompact K) (J : Set ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hJ : ∀ e ∈ J, |e|+μ ≤ sourceInterval s hbar GN) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ e ∈ J, ∀ x ∈ K,
      (assemble (nativeQ s hbar GN e k x)).1.IsInvertible ∧
      ‖nativeOut s hbar GN e k x-
        actualOut (P6619.family (P6614.metric s hbar GN) e) (P6619.chart.symm x)‖ < ε ∧
      ‖nativeResponse s hbar GN e k x-
        response (actualQ s hbar GN e x) (actualSourceQ s hbar GN x)‖ < ε := by
  obtain ⟨C,hC,hquant⟩ := actual_native_curvature_response_return s hbar GN K hK J μ hμ hJ
  intro ε hε
  have hb : ∀ᶠ k : ℕ in atTop, C*nativeBudget k < ε :=
    (nativeBudget_zero.const_mul C).eventually (Iio_mem_nhds (by simpa using hε))
  filter_upwards [hquant,hb] with k hk hbk
  intro e he x hx
  have h := hk e he x hx
  exact ⟨h.1,h.2.1.trans_lt hbk,h.2.2.trans_lt hbk⟩

end SixBirdsQGGR.Continuum.P6671
end

