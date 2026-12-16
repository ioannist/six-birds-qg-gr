import SixBirdsQGGR.Literature.ActualNumberGraphFields
import SixBirdsQGGR.Literature.ActualSourceStrongEquation
import SixBirdsQGGR.Literature.ActualPhysicalNormalOrdering

/-! Actual full-L2 source covariance and vacuum return.
The actual graph-field and source-equation qualification is bound separately.
No field transport, source equation, uniqueness or vacuum law is supplied as data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators TensorProduct InnerProductSpace Topology
open Set Filter MeasureTheory UniformSpace

namespace SixBirdsQGGR.Literature.ActualSourceCovariance
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors PhysicalOccupationDomains PhysicalOccupationGenerators
open ActualQuadraticFieldLaw ActualNumberGraphFields
open BoundedVolterraEvolution ActualCutoffEvolutionMoments ActualOccupationEvolutionLimit
open ActualOccupationGraphLimit ActualSourceStrongEquation

local instance covarianceFockNormed : NormedAddCommGroup Fock := domainFockNormed
local instance covarianceFockSeminormed : SeminormedAddCommGroup Fock := domainFockSeminormed
local instance covarianceFockAddGroup : AddCommGroup Fock := domainFockAddGroup
local instance covarianceFockAddMonoid : AddCommMonoid Fock := domainFockAddMonoid
local instance covarianceFockInner : InnerProductSpace ℂ Fock := domainFockInner
local instance covarianceFockComplex : NormedSpace ℂ Fock := domainFockComplex
local instance covarianceFockModule : Module ℂ Fock := domainFockModule
local instance covarianceFockReal : NormedSpace ℝ Fock := domainFockReal
local instance covarianceFockRealModule : Module ℝ Fock := domainFockRealModule
local instance covarianceSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := domainSectorInner n m
local instance covarianceSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := domainSectorComplex n m
local instance covarianceSectorModule (n m : ℕ) : Module ℂ (Sector n m) := domainSectorModule n m
local instance covarianceCoreModule : Module ℂ Core := domainCoreModule
local instance covarianceDecidableNonzero (p : Index) (x : Fiber p) : Decidable (x ≠ 0) := domainDecidableNonzero p x
local instance covarianceSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance covarianceSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance covarianceCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance covariancePairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance covariancePairModule : Module ℂ PairTensor := physicalPairModule

/- The actual L2 conjugation, not momentum reflection. -/
def J (f : OneParticle) : OneParticle := star f

@[simp] theorem J_involutive (f : OneParticle) : J (J f)=f := star_star f

theorem J_add (f g : OneParticle) : J (f+g)=J f+J g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (f+g),Lp.coeFn_add f g,
    Lp.coeFn_add (J f) (J g),Lp.coeFn_star f,Lp.coeFn_star g] with x ha hb hc hd he
  change J (f+g) x=star ((f+g) x) at ha
  change (f+g) x=f x+g x at hb
  change (J f+J g) x=J f x+J g x at hc
  change J f x=star (f x) at hd
  change J g x=star (g x) at he
  change J (f+g) x=(J f+J g) x
  rw [ha,hb,hc,hd,he,star_add]

theorem J_smul (a : ℂ) (f : OneParticle) : J (a • f)=star a • J f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (a • f),Lp.coeFn_smul a f,
    Lp.coeFn_smul (star a) (J f),Lp.coeFn_star f] with x ha hb hc hd
  change J (a • f) x=star ((a • f) x) at ha
  change (a • f) x=a*f x at hb
  change (star a • J f) x=star a*J f x at hc
  change J f x=star (f x) at hd
  change J (a • f) x=(star a • J f) x
  rw [ha,hb,hc,hd]
  exact (star_mul a (f x)).trans (mul_comm _ _)

@[simp] theorem J_norm (f : OneParticle) : ‖J f‖=‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [Lp.coeFn_star f] with x hx
  change J f x=star (f x) at hx
  rw [hx]
  exact norm_star (f x)

/-- A genuine continuous conjugate-linear operator on all original L2. -/
def conjugation : OneParticle →L⋆[ℂ] OneParticle :=
  ({ toFun := J, map_add' := J_add, map_smul' := J_smul } :
    OneParticle →ₗ⋆[ℂ] OneParticle).mkContinuous 1 (by
      intro f
      change ‖J f‖≤1*‖f‖
      rw [J_norm,one_mul])

@[simp] theorem conjugation_apply (f : OneParticle) : conjugation f=J f := rfl

theorem J_inner (f g : OneParticle) : inner ℂ (J f) (J g)=inner ℂ g f := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star f,Lp.coeFn_star g] with x hf hg
  change J f x=star (f x) at hf
  change J g x=star (g x) at hg
  simp (config := {congrConsts := false}) only [RCLike.inner_apply',hf,hg,starRingEnd_apply,star_star,mul_comm]

theorem J_inner_flip (f g : OneParticle) : inner ℂ (J f) g=inner ℂ (J g) f := by
  simpa (config := {congrConsts := false}) only [J_involutive] using J_inner f (J g)

private theorem slice_profile_add (f g : OneParticle) (C : PairTensor) :
    leftSlice (f+g) C=leftSlice f C+leftSlice g C := by
  have ht := map_add (HilbertTensor.tmul (E := OneParticle) (F := OneParticle)) f g
  have ha := map_add (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := OneParticle) (F := PairTensor))
    (HilbertTensor.tmul f) (HilbertTensor.tmul g)
  have he := congrArg (fun L : PairTensor →L[ℂ] OneParticle => L C) ha
  exact (congrArg (fun L : OneParticle →L[ℂ] PairTensor => L.adjoint C) ht).trans he
private theorem slice_profile_smul (a : ℂ) (f : OneParticle) (C : PairTensor) :
    leftSlice (a • f) C=star a • leftSlice f C := by
  have ht := map_smul (HilbertTensor.tmul (E := OneParticle) (F := OneParticle)) a f
  have ha := map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := OneParticle) (F := PairTensor))
    a (HilbertTensor.tmul f)
  have he := congrArg (fun L : PairTensor →L[ℂ] OneParticle => L C) ha
  exact (congrArg (fun L : OneParticle →L[ℂ] PairTensor => L.adjoint C) ht).trans he

/-- Complex linear lower pair block, on the full physical L2 space. -/
def pairBlock (C : PairTensor) : OneParticle →L[ℂ] OneParticle :=
  ({ toFun := fun f => leftSlice (J f) C
     map_add' := by intro f g; rw [J_add,slice_profile_add]
     map_smul' := by
       intro a f
       change leftSlice (J (a • f)) C=a • leftSlice (J f) C
       rw [J_smul,slice_profile_smul,star_star] } :
    OneParticle →ₗ[ℂ] OneParticle).mkContinuous ‖C‖ (by
      intro f
      simpa (config := {congrConsts := false}) only [J_norm,mul_comm] using leftSlice_bound (J f) C)

@[simp] theorem pairBlock_apply (C : PairTensor) (f : OneParticle) :
    pairBlock C f=leftSlice (J f) C := rfl

/-- The upper pair block is earned as the adjoint of this SAME tensor slice. -/
theorem pairBlock_adjoint (C : PairTensor) (g : OneParticle) :
    (pairBlock C).adjoint g=J (rightSlice g C) := by
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hj : inner ℂ f (J (rightSlice g C))=inner ℂ (rightSlice g C) (J f) := by
    simpa (config := {congrConsts := false}) only [J_involutive] using J_inner (J f) (rightSlice g C)
  have hs := (leftSlice_inner (J f) g C).trans (rightSlice_inner g (J f) C).symm
  have hc := congrArg (starRingEnd ℂ) hs
  simp (config := {congrConsts := false}) only [inner_conj_symm] at hc
  exact hc.trans hj.symm

/-- Dependence on C is independently bounded and complex linear. -/
def pairBlockFamily : PairTensor →L[ℂ] (OneParticle →L[ℂ] OneParticle) :=
  ({ toFun := pairBlock
     map_add' := by
       intro C D
       apply ContinuousLinearMap.ext
       intro f
       exact leftSlice_add (J f) C D
     map_smul' := by
       intro a C
       apply ContinuousLinearMap.ext
       intro f
       change leftSlice (J f) (a • C)=a • leftSlice (J f) C
       exact map_smul (HilbertTensor.tmul (J f)).adjoint a C } :
    PairTensor →ₗ[ℂ] (OneParticle →L[ℂ] OneParticle)).mkContinuous 1 (by
      intro C
      simpa (config := {congrConsts := false}) only [one_mul] using (pairBlock C).opNorm_le_bound (norm_nonneg C)
        (fun f => by simpa (config := {congrConsts := false}) only [J_norm,mul_comm] using leftSlice_bound (J f) C))

def transposeOp (A : OneParticle →L[ℂ] OneParticle) : OneParticle →L[ℂ] OneParticle :=
  ({ toFun := fun f => J (A.adjoint (J f))
     map_add' := by intro f g; rw [J_add,map_add,J_add]
     map_smul' := by
       intro a f
       change J (A.adjoint (J (a • f)))=a • J (A.adjoint (J f))
       rw [J_smul,map_smul,J_smul,star_star] } :
    OneParticle →ₗ[ℂ] OneParticle).mkContinuous ‖A‖ (by
      intro f
      change ‖J (A.adjoint (J f))‖≤‖A‖*‖f‖
      have hc : ‖A.adjoint‖=‖A‖ := ContinuousLinearMap.adjoint.norm_map A
      have hf : ‖J f‖=‖f‖ := J_norm f
      have he := congrArg₂ (fun a b : ℝ => a*b) hc hf
      calc
        _ = ‖A.adjoint (J f)‖ := J_norm _
        _ ≤ ‖A.adjoint‖*‖J f‖ := A.adjoint.le_opNorm (J f)
        _ = _ := he)

@[simp] theorem transposeOp_apply (A : OneParticle →L[ℂ] OneParticle) (f : OneParticle) :
    transposeOp A f=J (A.adjoint (J f)) := rfl

def transposeFamily : (OneParticle →L[ℂ] OneParticle) →L[ℂ] (OneParticle →L[ℂ] OneParticle) :=
  ({ toFun := transposeOp
     map_add' := by
       intro A B
       apply ContinuousLinearMap.ext
       intro f
       change J ((A+B).adjoint (J f))=J (A.adjoint (J f))+J (B.adjoint (J f))
       rw [map_add,ContinuousLinearMap.add_apply,J_add]
     map_smul' := by
       intro a A
       apply ContinuousLinearMap.ext
       intro f
       change J ((a • A).adjoint (J f))=a • J (A.adjoint (J f))
       rw [map_smulₛₗ,ContinuousLinearMap.smul_apply,J_smul,starRingEnd_apply,star_star] } :
    (OneParticle →L[ℂ] OneParticle) →ₗ[ℂ] (OneParticle →L[ℂ] OneParticle)).mkContinuous 1 (by
      intro A
      change ‖transposeOp A‖≤1*‖A‖
      rw [one_mul]
      apply (transposeOp A).opNorm_le_bound (norm_nonneg A)
      intro f
      change ‖J (A.adjoint (J f))‖≤‖A‖*‖f‖
      have hc : ‖A.adjoint‖=‖A‖ := ContinuousLinearMap.adjoint.norm_map A
      have hf : ‖J f‖=‖f‖ := J_norm f
      calc
        _ = ‖A.adjoint (J f)‖ := J_norm _
        _ ≤ ‖A.adjoint‖*‖J f‖ := A.adjoint.le_opNorm (J f)
        _ = _ := congrArg₂ (fun a b : ℝ => a*b) hc hf)

abbrev Profile := OneParticle × OneParticle

/-- Actual [F,H] coefficient; no evolution or covariance occurs in this definition. -/
def profileLaw (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) : Profile →L[ℂ] Profile :=
  ((transposeOp A).comp (ContinuousLinearMap.fst ℂ OneParticle OneParticle)-
      ((pairBlock C).adjoint).comp (ContinuousLinearMap.snd ℂ OneParticle OneParticle)).prod
    ((pairBlock C).comp (ContinuousLinearMap.fst ℂ OneParticle OneParticle)-
      B.comp (ContinuousLinearMap.snd ℂ OneParticle OneParticle))

@[simp] theorem profileLaw_apply (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (z : Profile) :
    profileLaw A B C z=(J (A.adjoint (J z.1))-J (rightSlice z.2 C),
      leftSlice (J z.1) C-B z.2) := by
  simp (config := {congrConsts := false}) only [profileLaw,ContinuousLinearMap.prod_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
    transposeOp_apply,pairBlock_apply,pairBlock_adjoint]

variable {T : ℝ}

/-- Compact-time bounded coefficient path, built only from primitive coefficients. -/
def profileGenerator (hbar : ℝ) (P : Coefficients T) : Curves T (Profile →L[ℂ] Profile) :=
  ⟨fun t => -phaseRate hbar • profileLaw (P.A t) (P.B t) (P.C t), by
    apply continuous_const.smul
    have htop : Continuous (fun t : Window T =>
        (transposeOp (P.A t)).comp (ContinuousLinearMap.fst ℂ OneParticle OneParticle)-
        ((pairBlock (P.C t)).adjoint).comp (ContinuousLinearMap.snd ℂ OneParticle OneParticle)) := ((transposeFamily.continuous.comp P.A.continuous).clm_comp continuous_const).sub
      (((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := OneParticle) (F := OneParticle)).continuous.comp
        (pairBlockFamily.continuous.comp P.C.continuous)).clm_comp continuous_const)
    have hbottom : Continuous (fun t : Window T =>
        (pairBlock (P.C t)).comp (ContinuousLinearMap.fst ℂ OneParticle OneParticle)-
        (P.B t).comp (ContinuousLinearMap.snd ℂ OneParticle OneParticle)) := ((pairBlockFamily.continuous.comp P.C.continuous).clm_comp continuous_const).sub
      (P.B.continuous.clm_comp continuous_const)
    exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℂ) (E := Profile) (F := OneParticle)
      (G := OneParticle) ℂ).continuous.comp (htop.prodMk hbottom)⟩

/-- Independent bounded Volterra transport, before any Fock transport theorem. -/
def profileTransport (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (t : Window T) : Profile →L[ℂ] Profile := propagator hT (profileGenerator hbar P) t

theorem profileTransport_initial (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T) (z : Profile) :
    profileTransport hT hbar P (initialPoint T hT) z=z := propagator_zero hT _ z

theorem profileTransport_strongEquation (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (z : Profile) (t : Window T) :
    HasDerivWithinAt (fun s : ℝ => profileTransport hT hbar P (clip T hT s) z)
      (-phaseRate hbar • profileLaw (P.A t) (P.B t) (P.C t)
        (profileTransport hT hbar P t z)) (Window T) (t : ℝ) :=
  solution_hasDerivWithinAt hT _ z t

/-- TWO inverse products, inherited from independently constructed bounded reverse transport. -/
def profileEndpointEquiv (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T) : Profile ≃L[ℂ] Profile :=
  endpointEquiv hT (profileGenerator hbar P)

theorem profileEndpoint_leftInverse (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T) (z : Profile) :
    (profileEndpointEquiv hT hbar P).symm (profileTransport hT hbar P (terminalPoint T hT) z)=z :=
  (profileEndpointEquiv hT hbar P).symm_apply_apply z

theorem profileEndpoint_rightInverse (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T) (z : Profile) :
    profileTransport hT hbar P (terminalPoint T hT) ((profileEndpointEquiv hT hbar P).symm z)=z :=
  (profileEndpointEquiv hT hbar P).apply_symm_apply z

/-- The indefinite form is on the full product Banach space; no Hilbert
product-norm instance is silently attached to the sup product norm. -/
def profileMetric (z w : Profile) : ℂ := inner ℂ z.1 w.1-inner ℂ z.2 w.2

private theorem transposeOp_symmetric (A : OneParticle →L[ℂ] OneParticle)
    (hA : IsSelfAdjoint A) (f g : OneParticle) :
    inner ℂ (transposeOp A f) g=inner ℂ f (transposeOp A g) := by
  have hr : inner ℂ f (J (A.adjoint (J g)))=inner ℂ (A.adjoint (J g)) (J f) := by
    simpa (config := {congrConsts := false}) only [J_involutive] using J_inner (J f) (A.adjoint (J g))
  rw [transposeOp_apply,transposeOp_apply,J_inner_flip,
    ContinuousLinearMap.adjoint_inner_right,hr]
  rw [show A.adjoint=A from hA]

/-- Generator form identity earned from selfadjoint primitive A/B and the
actual pair adjoint. This is independent of any Fock covariance. -/
theorem profileLaw_metric (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (z w : Profile) :
    profileMetric (profileLaw A B C z) w=profileMetric z (profileLaw A B C w) := by
  change inner ℂ (transposeOp A z.1-(pairBlock C).adjoint z.2) w.1-
      inner ℂ (pairBlock C z.1-B z.2) w.2=
    inner ℂ z.1 (transposeOp A w.1-(pairBlock C).adjoint w.2)-
      inner ℂ z.2 (pairBlock C w.1-B w.2)
  simp (config := {congrConsts := false}) only [inner_sub_left,inner_sub_right,transposeOp_symmetric A hA,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  have hb : inner ℂ (B z.2) w.2=inner ℂ z.2 (B w.2) := by
    rw [← ContinuousLinearMap.adjoint_inner_right,show B.adjoint=B from hB]
  rw [hb]
  ring

/-- Full indefinite metric preservation for the independently built transport. -/
theorem profileTransport_metric (hT : 0≤T) (hbar : ℝ) (P : Coefficients T)
    (z w : Profile) (t : Window T) :
    profileMetric (profileTransport hT hbar P t z) (profileTransport hT hbar P t w)=
      profileMetric z w := by
  let f := extend hT (solutionMap hT (profileGenerator hbar P) z)
  let g := extend hT (solutionMap hT (profileGenerator hbar P) w)
  have hphase : starRingEnd ℂ (-phaseRate hbar)=phaseRate hbar := by
    simp [phaseRate,map_div₀,neg_div]
  have hd : ∀ u ∈ Window T, HasDerivWithinAt
      (fun s => profileMetric (f s) (g s)) 0 (Window T) u := by
    intro u hu
    let v : Window T := ⟨u,hu⟩
    have hf := solution_hasDerivWithinAt hT (profileGenerator hbar P) z v
    have hg := solution_hasDerivWithinAt hT (profileGenerator hbar P) w v
    have hf1 := (ContinuousLinearMap.fst ℝ OneParticle OneParticle).hasFDerivAt.comp_hasDerivWithinAt (v:ℝ) hf
    have hf2 := (ContinuousLinearMap.snd ℝ OneParticle OneParticle).hasFDerivAt.comp_hasDerivWithinAt (v:ℝ) hf
    have hg1 := (ContinuousLinearMap.fst ℝ OneParticle OneParticle).hasFDerivAt.comp_hasDerivWithinAt (v:ℝ) hg
    have hg2 := (ContinuousLinearMap.snd ℝ OneParticle OneParticle).hasFDerivAt.comp_hasDerivWithinAt (v:ℝ) hg
    have hi := (hf1.inner ℂ hg1).sub (hf2.inner ℂ hg2)
    simp (config := {congrConsts := false}) only [Function.comp_apply,ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd'] at hi
    have he1 : f u=propagator hT (profileGenerator hbar P) v z := extend_on_window hT _ v
    have he2 : g u=propagator hT (profileGenerator hbar P) v w := extend_on_window hT _ v
    rw [← he1,← he2] at hi
    have hs := profileLaw_metric (P.A v) (P.B v) (P.C v)
      (P.selfAdjointA v) (P.selfAdjointB v) (f u) (g u)
    change HasDerivWithinAt (fun s => profileMetric (f s) (g s)) _ (Window T) u at hi
    simp (config := {congrConsts := false}) only [profileGenerator,ContinuousMap.coe_mk,ContinuousLinearMap.smul_apply,
      Prod.smul_fst,Prod.smul_snd,inner_smul_left,inner_smul_right,hphase] at hi
    have hz :
        inner ℂ (f u).1 ((-phaseRate hbar) • (profileLaw (P.A v) (P.B v) (P.C v) (g u)).1)+
        inner ℂ ((-phaseRate hbar) • (profileLaw (P.A v) (P.B v) (P.C v) (f u)).1) (g u).1-
        (inner ℂ (f u).2 ((-phaseRate hbar) • (profileLaw (P.A v) (P.B v) (P.C v) (g u)).2)+
        inner ℂ ((-phaseRate hbar) • (profileLaw (P.A v) (P.B v) (P.C v) (f u)).2) (g u).2)=0 := by
      simp (config := {congrConsts := false}) only [inner_smul_left,inner_smul_right,hphase]
      have hm := congrArg (fun a : ℂ => phaseRate hbar*a) hs
      dsimp only [profileMetric] at hm
      linear_combination hm
    simp (config := {congrConsts := false}) only [inner_smul_left,inner_smul_right,hphase] at hz
    exact hz ▸ hi
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0:ℝ)) (b := T)
    (C := (0:ℝ)) hd (fun u _ => by simp (config := {congrConsts := false}) only [norm_zero,le_refl]) (t:ℝ) t.property
  have he : profileMetric (f t) (g t)=profileMetric (f 0) (g 0) := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa (config := {congrConsts := false}) only [zero_mul] using hn
  have hz : f 0=z := (extend_on_window hT _ (initialPoint T hT)).trans (propagator_zero hT _ z)
  have hw : g 0=w := (extend_on_window hT _ (initialPoint T hT)).trans (propagator_zero hT _ w)
  rw [hz,hw,extend_on_window hT _ t,extend_on_window hT _ t] at he
  exact he

/-- The inverse preserves the SAME form, using the right inverse product.
Together with the preceding theorem and the separate left product this retains
both metric directions needed by a later diagonal-block inverse argument. -/
theorem profileEndpoint_inverse_metric (hT : 0≤T) (hbar : ℝ) (P : Coefficients T)
    (z w : Profile) :
    profileMetric ((profileEndpointEquiv hT hbar P).symm z)
      ((profileEndpointEquiv hT hbar P).symm w)=profileMetric z w := by
  have h := profileTransport_metric hT hbar P
    ((profileEndpointEquiv hT hbar P).symm z) ((profileEndpointEquiv hT hbar P).symm w)
    (terminalPoint T hT)
  rw [profileEndpoint_rightInverse,profileEndpoint_rightInverse] at h
  exact h.symm

/- Only profile identities immediately consumed by the transport product rule. -/
private theorem createASector_smul (n m : ℕ) (a : ℂ) (f : OneParticle) :
    createASector n m (a • f)=a • createASector n m f := by
  have h := congrArg (fun L : symmetricPower n →L[ℂ] symmetricPower (n+1) =>
      HilbertTensor.map L (ContinuousLinearMap.id ℂ (symmetricPower m)))
    (createDegree_smul n a f)
  exact h.trans (tensor_map_smul_left a _ _)
private theorem createBSector_smul (n m : ℕ) (a : ℂ) (f : OneParticle) :
    createBSector n m (a • f)=a • createBSector n m f := by
  have h := congrArg (fun L : symmetricPower m →L[ℂ] symmetricPower (m+1) =>
      HilbertTensor.map (ContinuousLinearMap.id ℂ (symmetricPower n)) L)
    (createDegree_smul m a f)
  exact h.trans (tensor_map_smul_right a _ _)

private theorem annihilateASector_add (n m : ℕ) (f g : OneParticle) :
    annihilateASuccSector n m (f+g)=annihilateASuccSector n m f+annihilateASuccSector n m g := by
  have h := congrArg (fun L : Sector n m →L[ℂ] Sector (n+1) m => L.adjoint)
    (createASector_add n m f g)
  have ha := map_add (ContinuousLinearMap.adjoint (𝕜 := ℂ)
    (E := Sector n m) (F := Sector (n+1) m)) (createASector n m f) (createASector n m g)
  exact (createASector_adjoint n m (f+g)).symm.trans
    (h.trans (ha.trans (congrArg₂ (fun L M : Sector (n+1) m →L[ℂ] Sector n m => L+M)
      (createASector_adjoint n m f) (createASector_adjoint n m g))))
private theorem annihilateASector_smul (n m : ℕ) (a : ℂ) (f : OneParticle) :
    annihilateASuccSector n m (a • f)=star a • annihilateASuccSector n m f := by
  have h := congrArg (fun L : Sector n m →L[ℂ] Sector (n+1) m => L.adjoint)
    (createASector_smul n m a f)
  have ha := map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ)
    (E := Sector n m) (F := Sector (n+1) m)) a (createASector n m f)
  exact (createASector_adjoint n m (a • f)).symm.trans
    (h.trans (ha.trans (congrArg (fun L : Sector (n+1) m →L[ℂ] Sector n m => star a • L)
      (createASector_adjoint n m f))))

private theorem core_pointwise_add {ι : Type*} {M : ι → Type*} {E : Type*}
    [DecidableEq ι] [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] [AddCommMonoid E] [Module ℂ E]
    (L K N : (Π₀ i, M i) →ₗ[ℂ] E)
    (h : ∀ i, ∀ x : M i,
      L (DFinsupp.single i x)=K (DFinsupp.single i x)+N (DFinsupp.single i x))
    (v : Π₀ i, M i) : L v=K v+N v := by
  classical
  induction v using DFinsupp.induction with
  | h0 => rw [map_zero,map_zero,map_zero,zero_add]
  | @ha p x v hp hx ih =>
    rw [map_add,map_add,map_add,h p x,ih]
    abel

private theorem core_pointwise_smul {ι : Type*} {M : ι → Type*} {E : Type*}
    [DecidableEq ι] [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] [AddCommMonoid E] [Module ℂ E]
    (L K : (Π₀ i, M i) →ₗ[ℂ] E) (a : ℂ)
    (h : ∀ i, ∀ x : M i,
      L (DFinsupp.single i x)=a • K (DFinsupp.single i x))
    (v : Π₀ i, M i) : L v=a • K v := by
  classical
  induction v using DFinsupp.induction with
  | h0 => rw [map_zero,map_zero,smul_zero]
  | @ha p x v hp hx ih =>
    rw [map_add,map_add,smul_add,h p x,ih]

private theorem createBFinite_profile_add (f g : OneParticle) (v : Core) :
    createBFinite (f+g) v=createBFinite f v+createBFinite g v := by
  apply core_pointwise_add (M := Fiber) (E := Core) (createBFinite (f+g)) (createBFinite f) (createBFinite g) ?_ v
  intro p x
  let S : Sector p.1 (p.2+1) →ₗ[ℂ] Core :=
    DFinsupp.lsingle (R := ℂ) (M := Fiber) (p.1,p.2+1)
  have h1 : createBFinite (f+g) (DFinsupp.single p x)=S (createBSector p.1 p.2 (f+g) x) :=
    createBFinite_single p.1 p.2 (f+g) x
  have h2 : createBFinite f (DFinsupp.single p x)=S (createBSector p.1 p.2 f x) :=
    createBFinite_single p.1 p.2 f x
  have h3 : createBFinite g (DFinsupp.single p x)=S (createBSector p.1 p.2 g x) :=
    createBFinite_single p.1 p.2 g x
  have he : createBSector p.1 p.2 (f+g) x=createBSector p.1 p.2 f x+createBSector p.1 p.2 g x :=
    congrArg (fun K : Sector p.1 p.2 →L[ℂ] Sector p.1 (p.2+1) => K x)
      (createBSector_add p.1 p.2 f g)
  exact h1.trans ((congrArg S he).trans ((map_add S _ _).trans
    (congrArg₂ (fun u v : Core => u+v) h2.symm h3.symm)))

private theorem createBFinite_profile_smul (a : ℂ) (f : OneParticle) (v : Core) :
    createBFinite (a • f) v=a • createBFinite f v := by
  apply core_pointwise_smul (M := Fiber) (E := Core) (createBFinite (a • f)) (createBFinite f) a ?_ v
  intro p x
  let S : Sector p.1 (p.2+1) →ₗ[ℂ] Core :=
    DFinsupp.lsingle (R := ℂ) (M := Fiber) (p.1,p.2+1)
  have h1 : createBFinite (a • f) (DFinsupp.single p x)=S (createBSector p.1 p.2 (a • f) x) :=
    createBFinite_single p.1 p.2 (a • f) x
  have h2 : createBFinite f (DFinsupp.single p x)=S (createBSector p.1 p.2 f x) :=
    createBFinite_single p.1 p.2 f x
  have he : createBSector p.1 p.2 (a • f) x=a • createBSector p.1 p.2 f x :=
    congrArg (fun K : Sector p.1 p.2 →L[ℂ] Sector p.1 (p.2+1) => K x)
      (createBSector_smul p.1 p.2 a f)
  exact h1.trans ((congrArg S he).trans ((map_smul S a _).trans
    (congrArg (fun u : Core => a • u) h2.symm)))

private theorem annihilateAFinite_single_profile_add (n m : ℕ) (f g : OneParticle)
    (x : Sector (n+1) m) :
    annihilateAFinite (f+g) (DFinsupp.single (n+1,m) x)=
      annihilateAFinite f (DFinsupp.single (n+1,m) x)+annihilateAFinite g (DFinsupp.single (n+1,m) x) := by
  let S : Sector n m →ₗ[ℂ] Core := DFinsupp.lsingle (R := ℂ) (M := Fiber) (n,m)
  have h1 : annihilateAFinite (f+g) (DFinsupp.single (n+1,m) x)=S (annihilateASuccSector n m (f+g) x) :=
    annihilateAFinite_single_succ n m (f+g) x
  have h2 : annihilateAFinite f (DFinsupp.single (n+1,m) x)=S (annihilateASuccSector n m f x) :=
    annihilateAFinite_single_succ n m f x
  have h3 : annihilateAFinite g (DFinsupp.single (n+1,m) x)=S (annihilateASuccSector n m g x) :=
    annihilateAFinite_single_succ n m g x
  have he : annihilateASuccSector n m (f+g) x=annihilateASuccSector n m f x+annihilateASuccSector n m g x :=
    congrArg (fun K : Sector (n+1) m →L[ℂ] Sector n m => K x) (annihilateASector_add n m f g)
  have hleft := congrArg S he
  have hmap := map_add S (annihilateASuccSector n m f x) (annihilateASuccSector n m g x)
  have hright := congrArg₂ (fun u v : Core => u+v) h2.symm h3.symm
  exact h1.trans (hleft.trans (hmap.trans hright))

private theorem annihilateAFinite_single_profile_smul (n m : ℕ) (a : ℂ) (f : OneParticle)
    (x : Sector (n+1) m) :
    annihilateAFinite (a • f) (DFinsupp.single (n+1,m) x)=
      star a • annihilateAFinite f (DFinsupp.single (n+1,m) x) := by
  let S : Sector n m →ₗ[ℂ] Core := DFinsupp.lsingle (R := ℂ) (M := Fiber) (n,m)
  have h1 : annihilateAFinite (a • f) (DFinsupp.single (n+1,m) x)=S (annihilateASuccSector n m (a • f) x) :=
    annihilateAFinite_single_succ n m (a • f) x
  have h2 : annihilateAFinite f (DFinsupp.single (n+1,m) x)=S (annihilateASuccSector n m f x) :=
    annihilateAFinite_single_succ n m f x
  have he : annihilateASuccSector n m (a • f) x=star a • annihilateASuccSector n m f x :=
    congrArg (fun K : Sector (n+1) m →L[ℂ] Sector n m => K x) (annihilateASector_smul n m a f)
  have hleft := congrArg S he
  have hmap := map_smul S (star a) (annihilateASuccSector n m f x)
  have hright := congrArg (fun u : Core => star a • u) h2.symm
  exact h1.trans (hleft.trans (hmap.trans hright))

private theorem annihilateAFinite_profile_add (f g : OneParticle) (v : Core) :
    annihilateAFinite (f+g) v=annihilateAFinite f v+annihilateAFinite g v := by
  apply core_pointwise_add (M := Fiber) (E := Core) (annihilateAFinite (f+g)) (annihilateAFinite f) (annihilateAFinite g) ?_ v
  rintro ⟨n,m⟩ x
  cases n with
  | zero => rw [annihilateAFinite_single_zero,annihilateAFinite_single_zero,annihilateAFinite_single_zero,zero_add]
  | succ n => exact annihilateAFinite_single_profile_add n m f g x

private theorem annihilateAFinite_profile_smul (a : ℂ) (f : OneParticle) (v : Core) :
    annihilateAFinite (a • f) v=star a • annihilateAFinite f v := by
  apply core_pointwise_smul (M := Fiber) (E := Core) (annihilateAFinite (a • f)) (annihilateAFinite f) (star a) ?_ v
  rintro ⟨n,m⟩ x
  cases n with
  | zero => rw [annihilateAFinite_single_zero,annihilateAFinite_single_zero,smul_zero]
  | succ n => exact annihilateAFinite_single_profile_smul n m a f x


private theorem createBGraph_profile_add (q : ℕ) (f g : OneParticle) :
    createBGraph q (f+g)=createBGraph q f+createBGraph q g := by
  ext w
  refine (weightedEmbedding_denseRange (q+1)).induction_on w ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp (config := {congrConsts := false}) only [createBGraph_core,ContinuousLinearMap.add_apply,
      createBFinite_profile_add,LinearMap.add_apply,map_add]
private theorem createBGraph_profile_smul (q : ℕ) (a : ℂ) (f : OneParticle) :
    createBGraph q (a • f)=a • createBGraph q f := by
  ext w
  refine (weightedEmbedding_denseRange (q+1)).induction_on w ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp (config := {congrConsts := false}) only [createBGraph_core,ContinuousLinearMap.smul_apply,
      createBFinite_profile_smul,LinearMap.smul_apply,map_smul]
private theorem annihilateAGraph_profile_add (q : ℕ) (f g : OneParticle) :
    annihilateAGraph q (f+g)=annihilateAGraph q f+annihilateAGraph q g := by
  ext w
  refine (weightedEmbedding_denseRange (q+1)).induction_on w ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp (config := {congrConsts := false}) only [annihilateAGraph_core,ContinuousLinearMap.add_apply,
      annihilateAFinite_profile_add,LinearMap.add_apply,map_add]
private theorem annihilateAGraph_profile_smul (q : ℕ) (a : ℂ) (f : OneParticle) :
    annihilateAGraph q (a • f)=star a • annihilateAGraph q f := by
  ext w
  refine (weightedEmbedding_denseRange (q+1)).induction_on w ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp (config := {congrConsts := false}) only [annihilateAGraph_core,ContinuousLinearMap.smul_apply,
      annihilateAFinite_profile_smul,LinearMap.smul_apply,map_smul]

/-- F(f,g)=a_A(Jf)+create_B(g), with complex linear profile dependence. -/
def field (q : ℕ) (z : Profile) : Graph (q+1) →L[ℂ] Graph q :=
  annihilateAGraph q (J z.1)+createBGraph q z.2

/-- The genuine weak adjoint family, conjugate-linear in the same z. -/
def adjointField (q : ℕ) (z : Profile) : Graph (q+1) →L[ℂ] Graph q :=
  createAGraph q (J z.1)+annihilateBGraph q z.2

theorem field_profile_add (q : ℕ) (z w : Profile) : field q (z+w)=field q z+field q w := by
  simp (config := {congrConsts := false}) only [field,Prod.fst_add,Prod.snd_add,J_add,annihilateAGraph_profile_add,
    createBGraph_profile_add]
  abel

theorem field_profile_smul (q : ℕ) (a : ℂ) (z : Profile) : field q (a • z)=a • field q z := by
  simp (config := {congrConsts := false}) only [field,Prod.smul_fst,Prod.smul_snd,J_smul,annihilateAGraph_profile_smul,
    createBGraph_profile_smul,star_star,smul_add]

theorem field_norm_le (q : ℕ) (z : Profile) : ‖field q z‖≤(1+(2:ℝ)^q)*‖z‖ := by
  calc
    _ ≤ ‖annihilateAGraph q (J z.1)‖+‖createBGraph q z.2‖ := norm_add_le _ _
    _ ≤ ‖z.1‖+(2:ℝ)^q*‖z.2‖ := add_le_add
      (by simpa (config := {congrConsts := false}) only [J_norm] using annihilateAGraph_norm_le q (J z.1))
      (createBGraph_norm_le q z.2)
    _ ≤ ‖z‖+(2:ℝ)^q*‖z‖ := add_le_add (norm_fst_le z)
      (mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity))
    _ = _ := by ring

/-- The bounded bilinear profile/state adapter actually used below. -/
def fieldFamily (q : ℕ) : Profile →L[ℂ] (Graph (q+1) →L[ℂ] Graph q) :=
  ({ toFun := field q, map_add' := field_profile_add q,
     map_smul' := field_profile_smul q } :
    Profile →ₗ[ℂ] (Graph (q+1) →L[ℂ] Graph q)).mkContinuous (1+(2:ℝ)^q) (field_norm_le q)

@[simp] theorem fieldFamily_apply (q : ℕ) (z : Profile) : fieldFamily q z=field q z := rfl

theorem field_inclusion (q r : ℕ) (hqr : q≤r) (z : Profile) (w : Graph (r+1)) :
    graphInclusion q r (field r z w)=field q z (graphInclusion (q+1) (r+1) w) := by
  simp (config := {congrConsts := false}) only [field,ContinuousLinearMap.add_apply,map_add,
    annihilateAGraph_inclusion q r hqr,createBGraph_inclusion q r hqr]

theorem field_physical_return (q : ℕ) (z : Profile) (w : Graph (q+1)) :
    embedGraph q (field q z w)=field 0 z (graphInclusion 1 (q+1) w) := by
  simp (config := {congrConsts := false}) only [field,ContinuousLinearMap.add_apply,map_add,
    annihilateAGraph_physical_return,createBGraph_physical_return]

theorem adjointField_physical_return (q : ℕ) (z : Profile) (w : Graph (q+1)) :
    embedGraph q (adjointField q z w)=adjointField 0 z (graphInclusion 1 (q+1) w) := by
  simp (config := {congrConsts := false}) only [adjointField,ContinuousLinearMap.add_apply,map_add,
    createAGraph_physical_return,annihilateBGraph_physical_return]

/-- Actual Graph(q+2)->Graphq full-H bracket, with no scalar or CCR premise. -/
theorem field_hGraph (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (z : Profile) (w : Graph (q+2)) :
    field q z (hGraph (q+1) nu A B C w)-
      hGraph q nu A B C (field (q+1) z w)=
        field q (profileLaw A B C z) (graphInclusion (q+1) (q+2) w) := by
  let I : Graph (q+2) →L[ℂ] Graph (q+1) := graphInclusion (q+1) (q+2)
  let zp : Profile := (J (A.adjoint (J z.1)),leftSlice (J z.1) C)
  let zm : Profile := (J (rightSlice z.2 C),B z.2)
  have hp : profileLaw A B C z=zp-zm := by
    rw [profileLaw_apply]
    rfl
  have hf : field q (profileLaw A B C z)=field q zp-field q zm :=
    (congrArg (field q) hp).trans (map_sub (fieldFamily q) zp zm)
  have hv : field q (profileLaw A B C z) (I w)=field q zp (I w)-field q zm (I w) :=
    congrArg (fun L : Graph (q+1) →L[ℂ] Graph q => L (I w)) hf
  change field q z (hGraph (q+1) nu A B C w)-
    hGraph q nu A B C (field (q+1) z w)=field q (profileLaw A B C z) (I w)
  rw [hv]
  have ha := annihilateA_hGraph q nu A B C (J z.1) w
  have hb := createB_hGraph q nu A B C z.2 w
  have hab := congrArg₂ (fun x y : Graph q => x+y) ha hb
  simp (config := {congrConsts := false}) only [field,ContinuousLinearMap.add_apply,
    J_involutive,ContinuousLinearMap.sub_apply,map_add,zp,zm] at ⊢
  dsimp only [I] at ⊢
  abel_nf at hab ⊢
  exact hab

private theorem phase_energy_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a : ℂ) (ha : star a=-a) (x y : E) (hs : inner ℂ y x=inner ℂ x y) :
    inner ℂ x (a • y)+inner ℂ (a • y) x=0 := by
  rw [inner_smul_left,inner_smul_right,starRingEnd_apply,ha,hs]
  ring

private theorem zero_curve_of_innerDerivative {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hT : 0 ≤ T) (f : ℝ → E)
    (hd : ∀ u ∈ Window T, HasDerivWithinAt (fun s => inner ℂ (f s) (f s))
      0 (Window T) u) (h0 : f 0=0) (t : Window T) : f (t:ℝ)=0 := by
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0:ℝ)) (b := T)
    (C := (0:ℝ)) hd (fun u _ => by simp only [norm_zero,le_refl]) (t:ℝ) t.property
  have he : inner ℂ (f t) (f t)=inner ℂ (f 0) (f 0) := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    simpa only [zero_mul] using hn
  rw [h0,inner_zero_left] at he
  exact inner_self_eq_zero.mp he

private theorem embedded_symmetric_zero {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (hT : 0 ≤ T) (j : D →L[ℂ] E) (hj : Function.Injective j)
    (H : Window T → D →L[ℂ] E)
    (hH : ∀ t x y, inner ℂ (H t x) (j y)=inner ℂ (j x) (H t y))
    (a : ℂ) (ha : star a=-a) (d : Curves T D)
    (hd : ∀ t : Window T, HasDerivWithinAt
      (fun s : ℝ => j (d (clip T hT s))) (a • H t (d t)) (Window T) (t:ℝ))
    (h0 : d (initialPoint T hT)=0) (t : Window T) : d t=0 := by
  let f : ℝ → E := fun s => j (d (clip T hT s))
  have hinner : ∀ u ∈ Window T, HasDerivWithinAt
      (fun s => inner ℂ (f s) (f s)) 0 (Window T) u := by
    intro u hu
    have hi := (hd ⟨u,hu⟩).inner ℂ (hd ⟨u,hu⟩)
    have hc : clip T hT u=(⟨u,hu⟩ : Window T) := by
      change projIcc 0 T hT u=⟨u,hu⟩
      exact projIcc_of_mem hT hu
    change HasDerivWithinAt (fun s => inner ℂ (f s) (f s)) _ (Window T) u at hi
    have hz := phase_energy_zero a ha (j (d (⟨u,hu⟩ : Window T)))
      (H ⟨u,hu⟩ (d ⟨u,hu⟩)) (hH ⟨u,hu⟩ (d ⟨u,hu⟩) (d ⟨u,hu⟩))
    rw [hc,hz] at hi
    exact hi
  have hzero : f 0=0 := by
    have hc : clip T hT 0=initialPoint T hT := by
      change projIcc 0 T hT 0=initialPoint T hT
      exact projIcc_of_mem hT ⟨le_rfl,hT⟩
    exact (congrArg j ((congrArg d hc).trans h0)).trans (map_zero j)
  have hz := zero_curve_of_innerDerivative hT f hinner hzero t
  have hc : clip T hT (t:ℝ)=t := by
    change projIcc 0 T hT t=t
    exact projIcc_of_mem hT t.property
  have ht : f t=j (d t) := congrArg (fun u : Window T => j (d u)) hc
  exact hj ((ht.symm.trans hz).trans ((map_zero j).symm))

/-- Actual scalar interval uniqueness, earned from physicalH_symmetric.
There is no assumption of uniqueness for an unbounded operator. -/
theorem zero_of_actual_strongEquation (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (d : Curves T (Graph 1))
    (hd : ∀ t : Window T, HasDerivWithinAt
      (fun s : ℝ => embedGraph 1 (d (clip T hT s)))
      (phaseRate hbar • physicalH (P.nu t) (P.A t) (P.B t) (P.C t) (d t))
      (Window T) (t : ℝ))
    (h0 : d (initialPoint T hT)=0) (t : Window T) : d t=0 := by
  apply embedded_symmetric_zero (D := Graph 1) (E := Fock) hT (embedGraph 1)
    (embedGraph_injective 1) (fun t => physicalH (P.nu t) (P.A t) (P.B t) (P.C t))
    (fun t x y => physicalH_symmetric (P.nu t) (P.A t) (P.B t) (P.C t)
      (P.selfAdjointA t) (P.selfAdjointB t) x y)
    (phaseRate hbar) ?_ d hd h0 t
  change starRingEnd ℂ (phaseRate hbar)=-phaseRate hbar
  simp [phaseRate,map_div₀,neg_div]

/-- One actual Graph1 residual, for all full L2 profiles and every Graph2 input. -/
def intertwiningResidual (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (z : Profile) (w : Graph 2) : Curves T (Graph 1) :=
  ⟨fun t => field 1 (profileTransport hT hbar P t z)
      (graphSourceEvolution hT hbar hhbar 2 P t w)-
    graphSourceEvolution hT hbar hhbar 1 P t (field 1 z w),
   (((fieldFamily 1).continuous.comp (solutionMap hT (profileGenerator hbar P) z).continuous).clm_apply
      (graphSourceEvolution_continuous hT hbar hhbar 2 P w)).sub
        (graphSourceEvolution_continuous hT hbar hhbar 1 P (field 1 z w))⟩

private theorem field_bracket_cancellation {X D E W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : X →L[ℂ] D →L[ℂ] E) (G : X → W → D) (H : D →L[ℂ] E)
    (J I : W → D) (L : X → X) (a : ℂ) (z : X) (w : W) (y : D)
    (h : F z (J w)-H (G z w)=F (L z) (I w)) :
    F (-a • L z) (I w)+F z (a • J w)-a • H y=a • H (G z w-y) := by
  have hh : F z (J w)=F (L z) (I w)+H (G z w) := sub_eq_iff_eq_add.mp h
  have hf : F (-a • L z) (I w)=-(a • F (L z) (I w)) := by
    calc
      _ = ((-a) • F (L z)) (I w) :=
        congrArg (fun K : D →L[ℂ] E => K (I w)) (map_smul F (-a) (L z))
      _ = (-a) • F (L z) (I w) := ContinuousLinearMap.smul_apply _ _ _
      _ = _ := neg_smul a _
  have hs : F z (a • J w)=a • F z (J w) := map_smul (F z) a (J w)
  have hr : H (G z w-y)=H (G z w)-H y := map_sub H (G z w) y
  rw [hf,hs,hr,smul_sub,hh,smul_add]
  abel

private theorem intertwiningResidual_physical (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (z : Profile) (w : Graph 2) (u : Window T) :
    embedGraph 1 (intertwiningResidual hT hbar hhbar P z w u)=
      field 0 (profileTransport hT hbar P u z)
        (graphSourceEvolution hT hbar hhbar 1 P u (graphInclusion 1 2 w))-
      graphSourceEvolution hT hbar hhbar 0 P u (graphInclusion 0 1 (field 1 z w)) := by
  have he (v : Graph 1) : embedGraph 1 v=graphInclusion 0 1 v := by
    simpa (config := {congrConsts := false}) only [embedGraph_zero,ContinuousLinearMap.id_apply] using
      (graphInclusion_physical 0 1 (by omega) v).symm
  have hf := field_physical_return 1 (profileTransport hT hbar P u z)
    (graphSourceEvolution hT hbar hhbar 2 P u w)
  have hleft := congrArg (field 0 (profileTransport hT hbar P u z))
    (graphSourceEvolution_inclusion hT hbar hhbar 1 2 (by omega) P w u)
  have hright := (he (graphSourceEvolution hT hbar hhbar 1 P u (field 1 z w))).trans
    (graphSourceEvolution_inclusion hT hbar hhbar 0 1 (by omega) P (field 1 z w) u)
  exact ((embedGraph 1).map_sub
    (field 1 (profileTransport hT hbar P u z) (graphSourceEvolution hT hbar hhbar 2 P u w))
    (graphSourceEvolution hT hbar hhbar 1 P u (field 1 z w))).trans
      (congrArg₂ (fun a b : Fock => a-b) (hf.trans hleft) hright)

private theorem intertwiningResidual_derivative_identity (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (z : Profile) (w : Graph 2) (t : Window T) :
      field 0 (-phaseRate hbar • profileLaw (P.A t) (P.B t) (P.C t)
        (profileTransport hT hbar P t z))
        (graphSourceEvolution hT hbar hhbar 1 P t (graphInclusion 1 2 w))+
      field 0 (profileTransport hT hbar P t z)
        (phaseRate hbar • hGraph 1 (P.nu t) (P.A t) (P.B t) (P.C t)
          (graphSourceEvolution hT hbar hhbar 2 P t w))-
      phaseRate hbar • hGraph 0 (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphSourceEvolution hT hbar hhbar 1 P t (field 1 z w))=
      phaseRate hbar • physicalH (P.nu t) (P.A t) (P.B t) (P.C t)
        (intertwiningResidual hT hbar hhbar P z w t) := by
  have hb := field_hGraph 0 (P.nu t) (P.A t) (P.B t) (P.C t)
    (profileTransport hT hbar P t z) (graphSourceEvolution hT hbar hhbar 2 P t w)
  have he := field_bracket_cancellation (fieldFamily 0) (fun z v => field 1 z v)
    (hGraph 0 (P.nu t) (P.A t) (P.B t) (P.C t))
    (hGraph 1 (P.nu t) (P.A t) (P.B t) (P.C t)) (graphInclusion 1 2)
    (profileLaw (P.A t) (P.B t) (P.C t)) (phaseRate hbar)
    (profileTransport hT hbar P t z) (graphSourceEvolution hT hbar hhbar 2 P t w)
    (graphSourceEvolution hT hbar hhbar 1 P t (field 1 z w)) hb
  change field 0 (-phaseRate hbar • profileLaw (P.A t) (P.B t) (P.C t)
      (profileTransport hT hbar P t z))
      (graphInclusion 1 2 (graphSourceEvolution hT hbar hhbar 2 P t w))+
    field 0 (profileTransport hT hbar P t z)
      (phaseRate hbar • hGraph 1 (P.nu t) (P.A t) (P.B t) (P.C t)
        (graphSourceEvolution hT hbar hhbar 2 P t w))-
    phaseRate hbar • hGraph 0 (P.nu t) (P.A t) (P.B t) (P.C t)
      (graphSourceEvolution hT hbar hhbar 1 P t (field 1 z w))=_ at he
  rw [graphSourceEvolution_inclusion hT hbar hhbar 1 2 (by omega) P w t] at he
  exact he

private theorem bilinear_curve_sub_derivative {X D E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedSpace ℝ D] [IsScalarTower ℝ ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (F : X →L[ℂ] D →L[ℂ] E) (n : ℝ → X) (x : ℝ → D) (y : ℝ → E)
    (nd : X) (xd : D) (yd : E) (s : Set ℝ) (t : ℝ)
    (hn : HasDerivWithinAt n nd s t) (hx : HasDerivWithinAt x xd s t)
    (hy : HasDerivWithinAt y yd s t) :
    HasDerivWithinAt (fun u => F (n u) (x u)-y u)
      (F nd (x t)+F (n t) xd-yd) s t := by
  have hf := (F.bilinearRestrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hn
  simpa only [Function.comp_apply,ContinuousLinearMap.bilinearRestrictScalars_apply_apply] using (hf.clm_apply hx).sub hy

/-- Product differentiation uses the actual q=1 strong equation on the SAME U.
No derivative of U inverse or unbounded composition is used. -/
theorem intertwiningResidual_strongEquation (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (z : Profile) (w : Graph 2) (t : Window T) :
    HasDerivWithinAt
      (fun s : ℝ => embedGraph 1 (intertwiningResidual hT hbar hhbar P z w (clip T hT s)))
      (phaseRate hbar • physicalH (P.nu t) (P.A t) (P.B t) (P.C t)
        (intertwiningResidual hT hbar hhbar P z w t)) (Window T) (t:ℝ) := by
  have hc := bilinear_curve_sub_derivative (fieldFamily 0)
    (fun s => profileTransport hT hbar P (clip T hT s) z)
    (fun s => graphSourceEvolution hT hbar hhbar 1 P (clip T hT s) (graphInclusion 1 2 w))
    (fun s => graphSourceEvolution hT hbar hhbar 0 P (clip T hT s) (graphInclusion 0 1 (field 1 z w)))
    _ _ _ (Window T) (t:ℝ)
    (profileTransport_strongEquation hT hbar P z t)
    (graphSourceEvolution_strongEquation hT hbar hhbar 1 P w t)
    (graphSourceEvolution_strongEquation hT hbar hhbar 0 P (field 1 z w) t)
  have hclip : clip T hT (t:ℝ)=t := by
    change projIcc 0 T hT t=t
    exact projIcc_of_mem hT t.property
  simp (config := {congrConsts := false}) only [hclip,fieldFamily_apply] at hc
  rw [intertwiningResidual_derivative_identity hT hbar hhbar P z w t] at hc
  apply hc.congr_of_mem _ t.property
  intro s hs
  exact intertwiningResidual_physical hT hbar hhbar P z w (clip T hT s)

/-- Actual full-L2 field intertwining, one universal Graph2 theorem. -/
theorem actual_field_intertwining_graph (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (z : Profile) (w : Graph 2) (t : Window T) :
    field 1 (profileTransport hT hbar P t z) (graphSourceEvolution hT hbar hhbar 2 P t w)=
      graphSourceEvolution hT hbar hhbar 1 P t (field 1 z w) := by
  apply sub_eq_zero.mp
  exact zero_of_actual_strongEquation hT hbar P
    (intertwiningResidual hT hbar hhbar P z w)
    (intertwiningResidual_strongEquation hT hbar hhbar P z w)
    (by
      change field 1 (profileTransport hT hbar P (initialPoint T hT) z)
        (graphSourceEvolution hT hbar hhbar 2 P (initialPoint T hT) w)-
        graphSourceEvolution hT hbar hhbar 1 P (initialPoint T hT) (field 1 z w)=0
      rw [profileTransport_initial,graphSourceEvolution_initial,graphSourceEvolution_initial,sub_self]) t

/-- Physical OLD sourceEvolution return, not an independently supplied U. -/
theorem actual_field_intertwining (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (z : Profile) (w : Graph 2) (t : Window T) :
    field 0 (profileTransport hT hbar P t z)
      (graphSourceEvolution hT hbar hhbar 1 P t (graphInclusion 1 2 w))=
      sourceEvolution hT hbar hhbar P t (field 0 z (graphInclusion 1 2 w)) := by
  have hi := congrArg (embedGraph 1) (actual_field_intertwining_graph hT hbar hhbar P z w t)
  rw [field_physical_return,
    graphSourceEvolution_inclusion hT hbar hhbar 1 2 (by omega) P w t,
    graphSourceEvolution_physical,field_physical_return] at hi
  exact hi

/- Weak adjoints are proved on actual sectors, then on Core and by TWO graph
   density passes. They are not assumptions about domains of Hilbert adjoints. -/
private theorem createACore_weakAdjoint (f : OneParticle) (v w : Core) :
    inner ℂ (createACore f v) (finiteEmbedding w)=
      inner ℂ (finiteEmbedding v) (annihilateACore f w) := by
  delta createACore annihilateACore
  induction v using DFinsupp.induction generalizing w with
  | h0 => simp (config := {congrConsts := false}) only [map_zero,inner_zero_left]
  | @ha p x v hp hx ih =>
    simp (config := {congrConsts := false}) only [map_add,inner_add_left,ih]
    congr 1
    induction w using DFinsupp.induction with
    | h0 => simp (config := {congrConsts := false}) only [map_zero,inner_zero_right]
    | @ha r y w hr hy ihw =>
      simp (config := {congrConsts := false}) only [map_add,inner_add_right,ihw]
      congr 1
      rcases p with ⟨n,m⟩
      rcases r with ⟨i,j⟩
      cases i with
      | zero =>
        simp (config := {congrConsts := false}) only [LinearMap.comp_apply,
          createAFinite_single,annihilateAFinite_single_zero,map_zero,
          finiteEmbedding_single,inner_zero_right]
        exact sector_orthogonal (n+1,m) (0,j) (by intro h; have := congrArg Prod.fst h; omega) _ _
      | succ i =>
        simp (config := {congrConsts := false}) only [LinearMap.comp_apply,
          createAFinite_single,annihilateAFinite_single_succ,finiteEmbedding_single]
        by_cases h : (n,m)=(i,j)
        · have hn : n=i := congrArg (fun z : Index => z.1) h
          have hm : m=j := congrArg (fun z : Index => z.2) h
          subst i; subst j
          have hl := (sectorInclusion (n+1) m).inner_map_map (createASector n m f x) y
          have hr := (sectorInclusion n m).inner_map_map x (annihilateASuccSector n m f y)
          have ha : inner ℂ (createASector n m f x) y=
              inner ℂ x ((createASector n m f).adjoint y) :=
            (ContinuousLinearMap.adjoint_inner_right (createASector n m f) x y).symm
          have he := congrArg (fun L : Sector (n+1) m →L[ℂ] Sector n m => inner ℂ x (L y))
            (createASector_adjoint n m f)
          exact hl.trans (ha.trans (he.trans hr.symm))
        · have hs : (n+1,m)≠(i+1,j) := by
            intro he
            apply h
            have hx := congrArg (fun z : Index => z.1) he
            have hy := congrArg (fun z : Index => z.2) he
            exact Prod.ext (Nat.add_right_cancel hx) hy
          have hl := sector_orthogonal (n+1,m) (i+1,j) hs (createASector n m f x) y
          have hr := sector_orthogonal (n,m) (i,j) h x (annihilateASuccSector i j f y)
          exact hl.trans hr.symm

private theorem createBCore_weakAdjoint (f : OneParticle) (v w : Core) :
    inner ℂ (createBCore f v) (finiteEmbedding w)=
      inner ℂ (finiteEmbedding v) (annihilateBCore f w) := by
  delta createBCore annihilateBCore
  induction v using DFinsupp.induction generalizing w with
  | h0 => simp (config := {congrConsts := false}) only [map_zero,inner_zero_left]
  | @ha p x v hp hx ih =>
    simp (config := {congrConsts := false}) only [map_add,inner_add_left,ih]
    congr 1
    induction w using DFinsupp.induction with
    | h0 => simp (config := {congrConsts := false}) only [map_zero,inner_zero_right]
    | @ha r y w hr hy ihw =>
      simp (config := {congrConsts := false}) only [map_add,inner_add_right,ihw]
      congr 1
      rcases p with ⟨n,m⟩
      rcases r with ⟨i,j⟩
      cases j with
      | zero =>
        simp (config := {congrConsts := false}) only [LinearMap.comp_apply,
          createBFinite_single,annihilateBFinite_single_zero,map_zero,
          finiteEmbedding_single,inner_zero_right]
        exact sector_orthogonal (n,m+1) (i,0) (by intro h; have := congrArg Prod.snd h; omega) _ _
      | succ j =>
        simp (config := {congrConsts := false}) only [LinearMap.comp_apply,
          createBFinite_single,annihilateBFinite_single_succ,finiteEmbedding_single]
        by_cases h : (n,m)=(i,j)
        · have hn : n=i := congrArg (fun z : Index => z.1) h
          have hm : m=j := congrArg (fun z : Index => z.2) h
          subst i; subst j
          have hl := (sectorInclusion n (m+1)).inner_map_map (createBSector n m f x) y
          have hr := (sectorInclusion n m).inner_map_map x (annihilateBSuccSector n m f y)
          have ha : inner ℂ (createBSector n m f x) y=
              inner ℂ x ((createBSector n m f).adjoint y) :=
            (ContinuousLinearMap.adjoint_inner_right (createBSector n m f) x y).symm
          have he := congrArg (fun L : Sector n (m+1) →L[ℂ] Sector n m => inner ℂ x (L y))
            (createBSector_adjoint n m f)
          exact hl.trans (ha.trans (he.trans hr.symm))
        · have hs : (n,m+1)≠(i,j+1) := by
            intro he
            apply h
            have hx := congrArg (fun z : Index => z.1) he
            have hy := congrArg (fun z : Index => z.2) he
            exact Prod.ext hx (Nat.add_right_cancel hy)
          rw [sector_orthogonal _ _ hs,sector_orthogonal _ _ h]

/-- Full physical Graph1 weak adjoint, from the independently defined sectors. -/
theorem field_weakAdjoint (z : Profile) (v w : Graph 1) :
    inner ℂ (field 0 z v) (embedGraph 1 w)=
      inner ℂ (embedGraph 1 v) (adjointField 0 z w) := by
  refine (weightedEmbedding_denseRange 1).induction_on v ?_ ?_
  · exact isClosed_eq ((field 0 z).continuous.inner continuous_const)
      ((embedGraph 1).continuous.inner continuous_const)
  · intro x
    refine (weightedEmbedding_denseRange 1).induction_on w ?_ ?_
    · exact isClosed_eq (continuous_const.inner (embedGraph 1).continuous)
        (continuous_const.inner (adjointField 0 z).continuous)
    · intro y
      simp (config := {congrConsts := false}) only [field,adjointField,ContinuousLinearMap.add_apply,
        annihilateAGraph_zero_core,createBGraph_zero_core,createAGraph_zero_core,
        annihilateBGraph_zero_core,embedGraph_core,inner_add_left,inner_add_right]
      have ha := congrArg (starRingEnd ℂ) (createACore_weakAdjoint (J z.1) y x)
      simp (config := {congrConsts := false}) only [inner_conj_symm] at ha
      rw [← ha,createBCore_weakAdjoint]

private theorem weakAdjoint_transport_dense {C D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (j : D →L[ℂ] E) (i : C → E) (hi : DenseRange i)
    (U : E ≃ₗᵢ[ℂ] E) (old new : C → D)
    (hold : ∀ c, j (old c)=i c) (hnew : ∀ c, j (new c)=U (i c))
    (F G FN GN : D →L[ℂ] E)
    (hF : ∀ v w, inner ℂ (F v) (j w)=inner ℂ (j v) (G w))
    (hFN : ∀ v w, inner ℂ (FN v) (j w)=inner ℂ (j v) (GN w))
    (hinter : ∀ c, FN (new c)=U (F (old c)))
    (v w : D) (hw : j w=U (j v)) : GN w=U (G v) := by
  apply ext_inner_left ℂ
  intro y
  have htest (x : E) : inner ℂ (U x) (GN w)=inner ℂ (U x) (U (G v)) := by
    refine hi.induction_on x ?_ ?_
    · exact isClosed_eq (U.continuous.inner continuous_const) (U.continuous.inner continuous_const)
    · intro c
      have hl := hFN (new c) w
      have hr := hF (old c) v
      rw [hnew c,hw,hinter c] at hl
      rw [hold c] at hr
      have hu1 := U.inner_map_map (F (old c)) (j v)
      have hu2 := U.inner_map_map (i c) (G v)
      exact hl.symm.trans (hu1.trans (hr.trans hu2.symm))
  simpa only [U.apply_symm_apply] using htest (U.symm y)


/-- Terminal adjoint transport, earned by physical unitarity and density.
Only the accepted physical endpoint unitary is used, with no graph inverse derivative. -/
theorem actual_adjointField_intertwining (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (z : Profile) (w : Graph 2) :
    adjointField 0 (profileTransport hT hbar P (terminalPoint T hT) z)
      (graphSourceEvolution hT hbar hhbar 1 P (terminalPoint T hT) (graphInclusion 1 2 w))=
      sourceEvolution hT hbar hhbar P (terminalPoint T hT)
        (adjointField 0 z (graphInclusion 1 2 w)) := by
  let t := terminalPoint T hT
  let U := sourceEndpointUnitary hT hbar hhbar P
  let old : Core → Graph 1 := weightedEmbedding 1
  let new : Core → Graph 1 := fun c => graphSourceEvolution hT hbar hhbar 1 P t (old c)
  change adjointField 0 (profileTransport hT hbar P t z)
    (graphSourceEvolution hT hbar hhbar 1 P t (graphInclusion 1 2 w))=
      U (adjointField 0 z (graphInclusion 1 2 w))
  apply weakAdjoint_transport_dense (embedGraph 1) finiteEmbedding finiteEmbedding_denseRange U
    old new (fun c => embedGraph_core 1 c) ?_
    (field 0 z) (adjointField 0 z)
    (field 0 (profileTransport hT hbar P t z)) (adjointField 0 (profileTransport hT hbar P t z))
    (field_weakAdjoint z) (field_weakAdjoint (profileTransport hT hbar P t z)) ?_
    (graphInclusion 1 2 w)
    (graphSourceEvolution hT hbar hhbar 1 P t (graphInclusion 1 2 w)) ?_
  · intro c
    change embedGraph 1 (graphSourceEvolution hT hbar hhbar 1 P t (weightedEmbedding 1 c))=
      U (finiteEmbedding c)
    rw [graphSourceEvolution_physical,embedGraph_core]
    rfl
  · intro c
    have hi := actual_field_intertwining hT hbar hhbar P z (weightedEmbedding 2 c) t
    rw [graphInclusion_core 1 2 (by omega)] at hi
    exact hi
  · change embedGraph 1 (graphSourceEvolution hT hbar hhbar 1 P t (graphInclusion 1 2 w))=
      U (embedGraph 1 (graphInclusion 1 2 w))
    rw [graphSourceEvolution_physical]
    rfl

/-- The actual scalar-tensor degree-(0,0) vacuum, independently of any H or U. -/
def vacuumSector : Sector 0 0 := HilbertTensor.tmul
  (symVector (fun i : Fin 0 => Fin.elim0 i)) (symVector (fun i : Fin 0 => Fin.elim0 i))
def vacuumCore : Core := DFinsupp.single (0,0) vacuumSector
def trueVacuum : Fock := finiteEmbedding vacuumCore

theorem trueVacuum_eq_physicalVacuum :
    trueVacuum=ActualPhysicalNormalOrdering.physicalVacuum := by
  rw [trueVacuum,vacuumCore,finiteEmbedding_single,vacuumSector,sectorInclusion_tmul]
  delta ActualPhysicalNormalOrdering.physicalVacuum
    ActualPhysicalNormalOrdering.jointVacuumFinite ActualPhysicalNormalOrdering.finiteVacuum
  simp (config := {congrConsts := false}) only [jointEmbedding,LinearMap.comp_apply,TensorProduct.map_tmul,
    ActualFiniteModeFockIdentification.finiteEmbedding,DFinsupp.lsum_single,lp.lsingle_apply,
    symVector]
  rfl

/-- Every number graph contains the same true vacuum. -/
def vacuumGraph (q : ℕ) : Graph q := weightedEmbedding q vacuumCore

@[simp] theorem vacuumGraph_physical (q : ℕ) : embedGraph q (vacuumGraph q)=trueVacuum :=
  embedGraph_core q vacuumCore

private theorem annihilateAGraph_vacuum (q : ℕ) (f : OneParticle) :
    annihilateAGraph q f (vacuumGraph (q+1))=0 := by
  simp (config := {congrConsts := false}) only [vacuumGraph,annihilateAGraph_core,vacuumCore,annihilateAFinite_single_zero,map_zero]
private theorem annihilateBGraph_vacuum (q : ℕ) (f : OneParticle) :
    annihilateBGraph q f (vacuumGraph (q+1))=0 := by
  simp (config := {congrConsts := false}) only [vacuumGraph,annihilateBGraph_core,vacuumCore,annihilateBFinite_single_zero,map_zero]
private theorem createAGraph_zero_profile (q : ℕ) : createAGraph q 0=0 := by
  apply norm_le_zero_iff.mp
  simpa (config := {congrConsts := false}) only [norm_zero,mul_zero] using createAGraph_norm_le q 0
private theorem createBGraph_zero_profile (q : ℕ) : createBGraph q 0=0 := by
  apply norm_le_zero_iff.mp
  simpa (config := {congrConsts := false}) only [norm_zero,mul_zero] using createBGraph_norm_le q 0

/-- ALL true-vacuum annihilator equations for the actual OLD source, not a
classification of a supplied Gaussian vector. No nonzero-overlap premise occurs. -/
theorem actual_trueVacuum_annihilators (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (f g : OneParticle) :
    let t := terminalPoint T hT
    let v := graphSourceEvolution hT hbar hhbar 1 P t (vacuumGraph 1)
    (annihilateAGraph 0 (J (profileTransport hT hbar P t (f,0)).1) v+
      createBGraph 0 (profileTransport hT hbar P t (f,0)).2 v=0) ∧
    (createAGraph 0 (J (profileTransport hT hbar P t (0,g)).1) v+
      annihilateBGraph 0 (profileTransport hT hbar P t (0,g)).2 v=0) := by
  dsimp only
  have hv : graphInclusion 1 2 (vacuumGraph 2)=vacuumGraph 1 :=
    graphInclusion_core 1 2 (by omega) vacuumCore
  constructor
  · have hi := actual_field_intertwining hT hbar hhbar P (f,0) (vacuumGraph 2) (terminalPoint T hT)
    rw [hv] at hi
    change _=0
    change field 0 (profileTransport hT hbar P (terminalPoint T hT) (f,0))
      (graphSourceEvolution hT hbar hhbar 1 P (terminalPoint T hT) (vacuumGraph 1))=0
    rw [hi]
    have h0 : field 0 (f,0) (vacuumGraph 1)=0 := by
      simp (config := {congrConsts := false}) only [field,ContinuousLinearMap.add_apply,annihilateAGraph_vacuum,
        createBGraph_zero_profile,ContinuousLinearMap.zero_apply,add_zero]
    rw [h0,map_zero]
  · have hi := actual_adjointField_intertwining hT hbar hhbar P (0,g) (vacuumGraph 2)
    rw [hv] at hi
    change _=0
    change adjointField 0 (profileTransport hT hbar P (terminalPoint T hT) (0,g))
      (graphSourceEvolution hT hbar hhbar 1 P (terminalPoint T hT) (vacuumGraph 1))=0
    rw [hi]
    have h0 : adjointField 0 (0,g) (vacuumGraph 1)=0 := by
      have hJ0 : J (0:OneParticle)=0 := map_zero conjugation
      simp (config := {congrConsts := false}) only [adjointField,ContinuousLinearMap.add_apply,hJ0,
        createAGraph_zero_profile,ContinuousLinearMap.zero_apply,
        annihilateBGraph_vacuum,zero_add]
    rw [h0,map_zero]

/-- The vector in these equations embeds as the actual normalized source vacuum. -/
theorem actual_trueVacuum_physical (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (t : Window T) :
    embedGraph 1 (graphSourceEvolution hT hbar hhbar 1 P t (vacuumGraph 1))=
      sourceEvolution hT hbar hhbar P t ActualPhysicalNormalOrdering.physicalVacuum := by
  rw [graphSourceEvolution_physical,vacuumGraph_physical,trueVacuum_eq_physicalVacuum]

/-- Actual finite-source covariance: the original Riesz/Bochner source and its
real physical strength g appear ONCE in primitive coefficients. -/
theorem actualSource_field_intertwining {c mu Lambda : ℝ}
    (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : ActualPhysicalSourceKernel.Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (hhbar : 0<hbar)
    (Phi1 : ActualPhysicalSourceKernel.Space → ℝ) (hPhi : Integrable Phi1)
    (hT : 0≤T) (g : ℝ) (z : Profile) (w : Graph 2) (t : Window T) :
    let P := ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g
      (ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar Phi1 hPhi)
    field 0 (profileTransport hT hbar P t z)
      (graphSourceEvolution hT hbar hhbar 1 P t (graphInclusion 1 2 w))=
      sourceEvolution hT hbar hhbar P t (field 0 z (graphInclusion 1 2 w)) := by
  dsimp only
  exact actual_field_intertwining hT hbar hhbar _ z w t

/-- Actual physical-source true-vacuum equations, full profiles and real g once. -/
theorem actualSource_trueVacuum_annihilators {c mu Lambda : ℝ}
    (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : ActualPhysicalSourceKernel.Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ) (hhbar : 0<hbar)
    (Phi1 : ActualPhysicalSourceKernel.Space → ℝ) (hPhi : Integrable Phi1)
    (hT : 0≤T) (g : ℝ) (f k : OneParticle) :
    let P := ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g
      (ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar Phi1 hPhi)
    let t := terminalPoint T hT
    let v := graphSourceEvolution hT hbar hhbar 1 P t (vacuumGraph 1)
    (annihilateAGraph 0 (J (profileTransport hT hbar P t (f,0)).1) v+
      createBGraph 0 (profileTransport hT hbar P t (f,0)).2 v=0) ∧
    (createAGraph 0 (J (profileTransport hT hbar P t (0,k)).1) v+
      annihilateBGraph 0 (profileTransport hT hbar P t (0,k)).2 v=0) := by
  dsimp only
  exact actual_trueVacuum_annihilators hT hbar hhbar _ f k

end SixBirdsQGGR.Literature.ActualSourceCovariance
end
