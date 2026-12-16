import SixBirdsQGGR.Continuum.ActualSmoothConstraintAdmission
import Mathlib.Analysis.Calculus.Deriv.Mul

/- Frozen input: ActualThreeBracketAlgebra.lean -/

/-!
P6570 construction source; ROOT alone compiles/integrates/qualifies.
Original V2.C3.BRACKETS is unchanged. This file constructs the ACTUAL
finite-jet geometric brackets from the checked native normal law. It does
not import an HDA/normal-derivative/bracket premise. No norm on full F.
The full expression/quotient return is in DERIVATION.md, not claimed checked.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualThreeBracketAlgebra

abbrev E := ActualNativeNormalVariation.E
abbrev S := ActualNativeNormalVariation.S
abbrev Jet := ActualNativeNormalVariation.Jet
abbrev SourceCov := ActualNativeNormalVariation.SourceCov
abbrev Frame := S →L[ℝ] E
abbrev Hessian := S →L[ℝ] Frame

variable (M : ℝ) (hM : 0 < M)

def normalD (j : Jet) : Jet →L[ℝ] E := fderiv ℝ (ActualNativeNormalVariation.normal M hM) j

/-- The neighborhood premise of the accepted normal law is EARNED from the
accepted open spacelike locus, even for arbitrary finite-jet directions.
No neighborhood or derivative premise remains in this theorem. -/
theorem normal_variation_at (j dj : Jet) (hj : ActualNativeNormalVariation.Spacelike M hM j) :
    normalD M hM j dj =
      -j.2 ((ActualNativeNormalVariation.gram M hM j).inverse (ActualNativeNormalVariation.variationCovector M hM j dj)) -
        ActualNativeNormalVariation.Gamma M hM j.1 dj.1 (ActualNativeNormalVariation.normal M hM j) := by
  have hnear : ∀ᶠ k : Jet in 𝓝 j, ActualNativeNormalVariation.Spacelike M hM k :=
    (ActualSmoothConstraintAdmission.Geometry.spacelike_open M hM).mem_nhds hj
  exact ActualNativeNormalVariation.actual_normal_variation M hM (fun k : Jet => k) j
    (ContinuousLinearMap.id ℝ Jet) (hasFDerivAt_id j) hj hnear dj

/-- A pure change of frame by dN⊗n has a COMPUTED normal derivative.
The sign uses the actual Lorentzian unit identity g(n,n)=-1. -/
theorem normal_vertical_response (j : Jet) (hj : ActualNativeNormalVariation.Spacelike M hM j)
    (dN : SourceCov) :
    normalD M hM j (0,dN.smulRight (ActualNativeNormalVariation.normal M hM j)) =
      j.2 ((ActualNativeNormalVariation.gram M hM j).inverse dN) := by
  have hv : ActualNativeNormalVariation.variationCovector M hM j
      (0,dN.smulRight (ActualNativeNormalVariation.normal M hM j)) = -dN := by
    ext s
    change ActualNativeNormalVariation.metric M hM j.1 (ActualNativeNormalVariation.normal M hM j)
      (dN s • ActualNativeNormalVariation.normal M hM j + ActualNativeNormalVariation.Gamma M hM j.1 0 (j.2 s)) = -dN s
    simp (config := {congrConsts := false}) only [map_zero,ContinuousLinearMap.zero_apply,add_zero,map_smul,
      smul_eq_mul,ActualNativeNormalVariation.normal_unit M hM j hj,mul_neg,mul_one]
  rw [normal_variation_at M hM j _ hj,hv]
  simp (config := {congrConsts := false}) only [map_neg,neg_neg,map_zero,ContinuousLinearMap.zero_apply,sub_zero]

/-- Reparameterizing the tangent frame inside its OWN tangent space does
not change the actual future unit normal. This is derived from the native
variation law and normal_orthogonal, not supplied as normal covariance. -/
theorem tangent_vertical_response (j : Jet) (hj : ActualNativeNormalVariation.Spacelike M hM j)
    (dY : S →L[ℝ] S) :
    normalD M hM j (0,j.2.comp dY) = 0 := by
  have hv : ActualNativeNormalVariation.variationCovector M hM j (0,j.2.comp dY) = 0 := by
    ext s
    change ActualNativeNormalVariation.metric M hM j.1 (ActualNativeNormalVariation.normal M hM j)
      (j.2 (dY s) + ActualNativeNormalVariation.Gamma M hM j.1 0 (j.2 s)) = 0
    simp (config := {congrConsts := false}) only [map_zero,ContinuousLinearMap.zero_apply,add_zero,
      ActualNativeNormalVariation.normal_orthogonal M hM j hj]
  rw [normal_variation_at M hM j _ hj,hv]
  simp (config := {congrConsts := false}) only [map_zero,neg_zero,ContinuousLinearMap.zero_apply,sub_self]

/-- The actual first jet of N*n when A is the actual source derivative of n.
Allowing an arbitrary A makes the cancellation law stronger; no law about
A or a frozen normal is assumed. -/
def lapseJet (j : Jet) (A0 : Frame) (a : ℝ) (da : SourceCov) : Jet :=
  (a • ActualNativeNormalVariation.normal M hM j, da.smulRight (ActualNativeNormalVariation.normal M hM j) + a • A0)

theorem lapseJet_decompose (j : Jet) (A0 : Frame) (a : ℝ) (da : SourceCov) :
    lapseJet M hM j A0 a da =
      a • (ActualNativeNormalVariation.normal M hM j,A0) + (0,da.smulRight (ActualNativeNormalVariation.normal M hM j)) := by
  apply Prod.ext
  · change a • ActualNativeNormalVariation.normal M hM j = a • ActualNativeNormalVariation.normal M hM j + 0
    rw [add_zero]
  · change da.smulRight (ActualNativeNormalVariation.normal M hM j) + a • A0 =
      a • A0 + da.smulRight (ActualNativeNormalVariation.normal M hM j)
    exact add_comm _ _

/-- Genuine point-dependent inverse-Gram structure function. -/
def beta (j : Jet) (a b : ℝ) (da db : SourceCov) : S :=
  (ActualNativeNormalVariation.gram M hM j).inverse (a • db - b • da)

/-- NN geometric bracket, with [X,Y]=DY[X]-DX[Y]. All spatial-normal and
native nonflat-Gamma terms cancel by LINEARITY of the actual derivative;
they are not discarded or separately set to zero. -/
theorem normal_normal (j : Jet) (hj : ActualNativeNormalVariation.Spacelike M hM j)
    (A0 : Frame) (a b : ℝ) (da db : SourceCov) :
    b • normalD M hM j (lapseJet M hM j A0 a da) -
      a • normalD M hM j (lapseJet M hM j A0 b db) =
      -j.2 (beta M hM j a b da db) := by
  rw [lapseJet_decompose M hM j A0 a da,
    lapseJet_decompose M hM j A0 b db]
  simp (config := {congrConsts := false}) only [map_add,map_smul,normal_vertical_response M hM j hj]
  simp (config := {congrConsts := false}) only [beta,map_sub,map_smul]
  module

def sourceJet (j : Jet) (H : Hessian) : S →L[ℝ] Jet := j.2.prod H

def normalSource (j : Jet) (H : Hessian) : Frame :=
  (normalD M hM j).comp (sourceJet j H)

def shiftJet (j : Jet) (H : Hessian) (Y : S) (dY : S →L[ℝ] S) : Jet :=
  sourceJet j H Y + (0,j.2.comp dY)

/-- The missing source-covariance bridge is an actual vertical-tangent
calculation, after the actual mixed derivative identifies shiftJet. -/
theorem shift_normal_derivative (j : Jet) (hj : ActualNativeNormalVariation.Spacelike M hM j)
    (H : Hessian) (Y : S) (dY : S →L[ℝ] S) :
    normalD M hM j (shiftJet j H Y dY) = normalSource M hM j H Y := by
  simp (config := {congrConsts := false}) only [shiftJet,map_add,tangent_vertical_response M hM j hj,add_zero]
  rfl

/-- YN source-right-action sign: [G_Y,F_N]=-F_(Y N), where G_Y=DE*Y.
The operator D_Y=-L_(G_Y) therefore gives [D_Y,H_N]=H_(Y N). -/
theorem shift_normal (j : Jet) (hj : ActualNativeNormalVariation.Spacelike M hM j)
    (H : Hessian) (Y : S) (dY : S →L[ℝ] S) (a : ℝ) (da : SourceCov) :
    a • normalD M hM j (shiftJet j H Y dY) -
      (lapseJet M hM j (normalSource M hM j H) a da).2 Y =
        -(da Y) • ActualNativeNormalVariation.normal M hM j := by
  rw [shift_normal_derivative M hM j hj H Y dY]
  change a • normalSource M hM j H Y -
    (da Y • ActualNativeNormalVariation.normal M hM j + a • normalSource M hM j H Y) = _
  module

/-- YZ cancellation is the actual Schwarz identity at an embedding, supplied
below as a theorem of the embedding rather than as a bracket premise. -/
theorem shift_shift (j : Jet) (H : Hessian)
    (hH : ∀ Y Z : S, H Y Z = H Z Y)
    (Y Z : S) (dY dZ : S →L[ℝ] S) :
    (shiftJet j H Y dY).2 Z - (shiftJet j H Z dZ).2 Y =
      -j.2 (dZ Y-dY Z) := by
  change H Y Z + j.2 (dY Z) - (H Z Y + j.2 (dZ Y)) = _
  rw [hH Y Z,map_sub]
  module

/-! The next adapter uses actual source-space derivatives of ONE arbitrary
smooth native embedding. It is not a finite Fourier or flat-metric model. -/
def embeddingJet (e : S → E) (x : S) : Jet := (e x,fderiv ℝ e x)
def embeddingHessian (e : S → E) (x : S) : Hessian := fderiv ℝ (fderiv ℝ e) x

theorem embeddingJet_hasFDerivAt (e : S → E) (he : ContDiff ℝ ∞ e) (x : S) :
    HasFDerivAt (embeddingJet e)
      (sourceJet (embeddingJet e x) (embeddingHessian e x)) x := by
  have hfd := he.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))
  exact ((he.differentiable (by simp (config := {congrConsts := false})) x).hasFDerivAt).prodMk
    ((hfd.differentiable (by simp (config := {congrConsts := false})) x).hasFDerivAt)

theorem embeddingHessian_symmetric (e : S → E) (he : ContDiff ℝ ∞ e)
    (x Y Z : S) : embeddingHessian e x Y Z = embeddingHessian e x Z Y := by
  exact (he.contDiffAt.isSymmSndFDerivAt
    (by simpa (config := {congrConsts := false}) only [minSmoothness_of_isRCLikeNormedField] using
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))).eq Y Z

theorem normalSource_is_actual (e : S → E) (he : ContDiff ℝ ∞ e) (x : S)
    (hj : ActualNativeNormalVariation.Spacelike M hM (embeddingJet e x)) :
    HasFDerivAt (fun y => ActualNativeNormalVariation.normal M hM (embeddingJet e y))
      (normalSource M hM (embeddingJet e x) (embeddingHessian e x)) x :=
  (ActualNativeNormalVariation.normal_hasFDerivAt M hM _ hj).comp x (embeddingJet_hasFDerivAt e he x)

def lapseValue (e : S → E) (N : S → ℝ) (x : S) : E :=
  N x • ActualNativeNormalVariation.normal M hM (embeddingJet e x)

def shiftValue (e : S → E) (Y : S → S) (x : S) : E := fderiv ℝ e x (Y x)

/-- Full actual D_x(N*n), including the derivative of the varying normal. -/
theorem lapseValue_hasFDerivAt (e : S → E) (he : ContDiff ℝ ∞ e)
    (N : S → ℝ) (hN : ContDiff ℝ ∞ N) (x : S)
    (hj : ActualNativeNormalVariation.Spacelike M hM (embeddingJet e x)) :
    HasFDerivAt (lapseValue M hM e N)
      (lapseJet M hM (embeddingJet e x)
        (normalSource M hM (embeddingJet e x) (embeddingHessian e x))
          (N x) (fderiv ℝ N x)).2 x := by
  have hd := ((hN.differentiable (by simp (config := {congrConsts := false})) x).hasFDerivAt).smul
    (normalSource_is_actual M hM e he x hj)
  simpa (config := {congrConsts := false}) only [lapseValue,lapseJet,add_comm] using hd

/-- Actual first jet of N*n; the spatial-normal derivative is computed. -/
theorem lapseValue_jet (e : S → E) (he : ContDiff ℝ ∞ e)
    (N : S → ℝ) (hN : ContDiff ℝ ∞ N) (x : S)
    (hj : ActualNativeNormalVariation.Spacelike M hM (embeddingJet e x)) :
    embeddingJet (lapseValue M hM e N) x =
      lapseJet M hM (embeddingJet e x)
        (normalSource M hM (embeddingJet e x) (embeddingHessian e x))
          (N x) (fderiv ℝ N x) := by
  apply Prod.ext
  · rfl
  · exact (lapseValue_hasFDerivAt M hM e he N hN x hj).fderiv

/-- Actual first jet of DE*Y. Schwarz pays the mixed source derivative;
no supplied reparameterization/normal covariance premise is used. -/
theorem shiftValue_jet (e : S → E) (he : ContDiff ℝ ∞ e)
    (Y : S → S) (hY : ContDiff ℝ ∞ Y) (x : S) :
    embeddingJet (shiftValue e Y) x =
      shiftJet (embeddingJet e x) (embeddingHessian e x) (Y x) (fderiv ℝ Y x) := by
  apply Prod.ext
  · change fderiv ℝ e x (Y x) = fderiv ℝ e x (Y x) + 0
    exact (add_zero _).symm
  · have hfd := he.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))
    have hd := ((hfd.differentiable (by simp (config := {congrConsts := false})) x).hasFDerivAt).clm_apply
      ((hY.differentiable (by simp (config := {congrConsts := false})) x).hasFDerivAt)
    apply ContinuousLinearMap.ext
    intro s
    have heq := congrArg (fun L : S →L[ℝ] E => L s) hd.fderiv
    change fderiv ℝ (shiftValue e Y) x s = _
    calc
      _ = fderiv ℝ e x (fderiv ℝ Y x s) + embeddingHessian e x s (Y x) := heq
      _ = embeddingHessian e x (Y x) s + fderiv ℝ e x (fderiv ℝ Y x s) := by
        rw [embeddingHessian_symmetric e he x s (Y x),add_comm]
      _ = _ := rfl

/-- Actual geometric NN identity in source-space derivatives of E, N, M.
The parameter derivative of the normal is the actual finite-jet fderiv. -/
theorem actual_normal_normal (e : S → E) (he : ContDiff ℝ ∞ e)
    (N L : S → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (x : S) (hj : ActualNativeNormalVariation.Spacelike M hM (embeddingJet e x)) :
    L x • normalD M hM (embeddingJet e x) (embeddingJet (lapseValue M hM e N) x) -
      N x • normalD M hM (embeddingJet e x) (embeddingJet (lapseValue M hM e L) x) =
        -fderiv ℝ e x
          (beta M hM (embeddingJet e x) (N x) (L x)
            (fderiv ℝ N x) (fderiv ℝ L x)) := by
  rw [lapseValue_jet M hM e he N hN x hj,lapseValue_jet M hM e he L hL x hj]
  exact normal_normal M hM _ hj _ _ _ _ _

theorem actual_shift_normal (e : S → E) (he : ContDiff ℝ ∞ e)
    (Y : S → S) (hY : ContDiff ℝ ∞ Y)
    (N : S → ℝ) (hN : ContDiff ℝ ∞ N)
    (x : S) (hj : ActualNativeNormalVariation.Spacelike M hM (embeddingJet e x)) :
    N x • normalD M hM (embeddingJet e x) (embeddingJet (shiftValue e Y) x) -
      fderiv ℝ (lapseValue M hM e N) x (Y x) =
        -(fderiv ℝ N x (Y x)) • ActualNativeNormalVariation.normal M hM (embeddingJet e x) := by
  rw [shiftValue_jet e he Y hY x,
    (lapseValue_hasFDerivAt M hM e he N hN x hj).fderiv]
  exact shift_normal M hM _ hj _ _ _ _ _

theorem actual_shift_shift (e : S → E) (he : ContDiff ℝ ∞ e)
    (Y Z : S → S) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) (x : S) :
    fderiv ℝ (shiftValue e Y) x (Z x) - fderiv ℝ (shiftValue e Z) x (Y x) =
      -fderiv ℝ e x (fderiv ℝ Z x (Y x)-fderiv ℝ Y x (Z x)) := by
  have hy := congrArg Prod.snd (shiftValue_jet e he Y hY x)
  have hz := congrArg Prod.snd (shiftValue_jet e he Z hZ x)
  change fderiv ℝ (shiftValue e Y) x = _ at hy
  change fderiv ℝ (shiftValue e Z) x = _ at hz
  rw [hy,hz]
  exact shift_shift _ _ (embeddingHessian_symmetric e he x) _ _ _ _

/-- Final geometric consumer on the ONE original coefficient brick.
There is no user-supplied hj/hnear/hadmit in this endpoint: chosenBrick_mem
earns hj before every original coefficient and every closed-cube point.
The source smearings may be any smooth functions here; the original compact
support alphabet is the subset used by normalGenerator/shiftGenerator and
the periodized commonBetaGenerator. -/
theorem original_brick_three_brackets
    {T0 ell : ℝ} (c : NativeCutoffFourierPerturbation.Cutoff T0 ell)
    (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
    (a : NativeCommonFourierEnvelope.Coefficients c
      ActualSmoothConstraintDomain.Brick.modes
      (ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell))
    (x : ActualSmoothFiniteJetDomain.SmoothTangent.Cube)
    (N L : S → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (Y Z : S → S) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    let u := ActualSmoothConstraintDomain.Brick.S c ActualSmoothConstraintDomain.Brick.modes
      (ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell) a
    let e := ActualSmoothConstraintDomain.ActualNativeFields.embedding T0 ell u
    let j := embeddingJet e x.val
    (L x.val • normalD M hM j (embeddingJet (lapseValue M hM e N) x.val) -
      N x.val • normalD M hM j (embeddingJet (lapseValue M hM e L) x.val) =
        -j.2 (beta M hM j (N x.val) (L x.val)
          (fderiv ℝ N x.val) (fderiv ℝ L x.val))) ∧
    (N x.val • normalD M hM j (embeddingJet (shiftValue e Y) x.val) -
      fderiv ℝ (lapseValue M hM e N) x.val (Y x.val) =
        -(fderiv ℝ N x.val (Y x.val)) • ActualNativeNormalVariation.normal M hM j) ∧
    (fderiv ℝ (shiftValue e Y) x.val (Z x.val) -
      fderiv ℝ (shiftValue e Z) x.val (Y x.val) =
        -j.2 (fderiv ℝ Z x.val (Y x.val)-fderiv ℝ Y x.val (Z x.val))) := by
  dsimp only
  let u := ActualSmoothConstraintDomain.Brick.S c ActualSmoothConstraintDomain.Brick.modes
    (ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell) a
  let e := ActualSmoothConstraintDomain.ActualNativeFields.embedding T0 ell u
  have he : ContDiff ℝ ∞ e :=
    ActualSmoothConstraintDomain.ActualNativeFields.embedding_smooth T0 ell u
  have hj : ActualNativeNormalVariation.Spacelike M hM (embeddingJet e x.val) :=
    (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a).1 x
  exact ⟨actual_normal_normal M hM e he N L hN hL x.val hj,
    actual_shift_normal M hM e he Y hY N hN x.val hj,
    actual_shift_shift e he Y Z hY hZ x.val⟩

end SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualThreeBracketAlgebra
end

/- Frozen input: ActualStructureFunction.lean -/

/-!
P6570 source-only ACTUAL variable structure-function consumer.
This file is independent of the other P6570 candidate files. ROOT alone
compiles/integrates/qualifies. The final commonBetaGenerator has NO extra
admission, normal-derivative, bracket, invariance or density premise.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualStructureFunction
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.ActualNativeFields
open ActualSmoothConstraintDomain.ZeroCollar
open ActualSmoothConstraintDomain.Brick
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope

abbrev Src := ActualSmoothFiniteJetDomain.SmoothTangent.Source

def supportSet (N L : Src → ℝ) : Set Src := tsupport N ∪ tsupport L

theorem supportSet_closed (N L : Src → ℝ) : IsClosed (supportSet N L) :=
  (isClosed_tsupport N).union (isClosed_tsupport L)

def betaDensity (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (q : Carrier 1) : Src :=
  (ActualNativeNormalVariation.gram M hM (jetDensity T0 ell q)).inverse
    (N q.1 • fderiv ℝ L q.1 - L q.1 • fderiv ℝ N q.1)

/-- Positive shift generator; D_beta is its NEGATIVE derivation. The beta
coefficient stays inside this finite-dimensional density on every word. -/
def betaShiftDensity (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (q : Carrier 1) : TX :=
  nativeToTX ((jetDensity T0 ell q).2 (betaDensity M hM T0 ell N L q))

def betaLocus (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (N L : Src → ℝ) :
    Set (Carrier 1) :=
  {q | q.1 ∉ supportSet N L ∨ ActualNativeNormalVariation.Spacelike M hM (jetDensity T0 ell q)}

theorem betaLocus_open (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (N L : Src → ℝ) :
    IsOpen (betaLocus M hM T0 ell N L) :=
  ((supportSet_closed N L).isOpen_compl.preimage continuous_fst).union
    ((ActualSmoothConstraintAdmission.Geometry.spacelike_open M hM).preimage (jetDensity_smooth T0 ell).continuous)

theorem betaShiftDensity_zero (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (q : Carrier 1) (hq : q.1 ∉ supportSet N L) :
    betaShiftDensity M hM T0 ell N L q = 0 := by
  have hn : N q.1 = 0 := by
    by_contra hne
    exact hq (Or.inl (subset_closure hne))
  have hl : L q.1 = 0 := by
    by_contra hne
    exact hq (Or.inr (subset_closure hne))
  simp (config := {congrConsts := false}) only [betaShiftDensity,betaDensity,hn,hl,zero_smul,sub_self,map_zero]

theorem betaDensity_smoothAt (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (q : Carrier 1) (hq : ActualNativeNormalVariation.Spacelike M hM (jetDensity T0 ell q)) :
    ContDiffAt ℝ ∞ (betaDensity M hM T0 ell N L) q := by
  have hJ : ContDiffAt ℝ ∞ (jetDensity T0 ell) q :=
    (jetDensity_smooth T0 ell).contDiffAt
  have hgram := ((ActualNativeNormalVariation.gram_smooth M hM).contDiffAt
    (ActualNativeNormalVariation.nativeJetDomain_open.mem_nhds hq.1)).comp q hJ
  have hinv := (ActualNativeNormalVariation.gram_isInvertible M hM _ hq).contDiffAt_map_inverse.comp q hgram
  have hn : ContDiffAt ℝ ∞ (fun p : Carrier 1 => N p.1) q :=
    (hN.comp contDiff_fst).contDiffAt
  have hl : ContDiffAt ℝ ∞ (fun p : Carrier 1 => L p.1) q :=
    (hL.comp contDiff_fst).contDiffAt
  have hdn : ContDiffAt ℝ ∞ (fun p : Carrier 1 => fderiv ℝ N p.1) q :=
    ((hN.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).comp contDiff_fst).contDiffAt
  have hdl : ContDiffAt ℝ ∞ (fun p : Carrier 1 => fderiv ℝ L p.1) q :=
    ((hL.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).comp contDiff_fst).contDiffAt
  exact hinv.clm_apply ((hn.smul hdl).sub (hl.smul hdn))

theorem betaShiftDensity_smoothOn (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L) :
    ContDiffOn ℝ ∞ (betaShiftDensity M hM T0 ell N L)
      (betaLocus M hM T0 ell N L) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  rcases hq with hq | hq
  · have hn : ∀ᶠ p in 𝓝 q, p.1 ∉ supportSet N L :=
      continuous_fst.continuousAt ((supportSet_closed N L).isOpen_compl.mem_nhds hq)
    have heq : betaShiftDensity M hM T0 ell N L =ᶠ[𝓝 q] (fun _ => (0 : TX)) :=
      hn.mono (fun p hp => betaShiftDensity_zero M hM T0 ell N L p hp)
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · exact nativeToTX.contDiff.contDiffAt.comp q
      ((jetDensity_smooth T0 ell).snd.contDiffAt.clm_apply
        (betaDensity_smoothAt M hM T0 ell N L hN hL q hq))

theorem supportSet_subset (N L : Src → ℝ)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) :
    supportSet N L ⊆ openCube := by
  intro x hx
  exact hx.elim (fun h => hNs h) (fun h => hLs h)

/-- One source collar for both original smearings; the finite jets are
UNRESTRICTED on this collar, so wrapping does not freeze or change beta. -/
theorem beta_periodic_density (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) :
    IsOpen (ActualSmoothConstraintDomain.JointPeriodization.wrap ⁻¹' betaLocus M hM T0 ell N L) ∧
      ContDiffOn ℝ ∞ (ActualSmoothConstraintDomain.JointPeriodization.density (betaShiftDensity M hM T0 ell N L))
        (ActualSmoothConstraintDomain.JointPeriodization.wrap ⁻¹' betaLocus M hM T0 ell N L) := by
  obtain ⟨R,hR,hK⟩ := exists_pos_lt_subset_ball Real.pi_pos
    (supportSet_closed N L) (supportSet_subset N L hNs hLs)
  have hout : ∀ x : Src, R ≤ ‖x‖ → x ∉ supportSet N L := by
    intro x hx hk
    have hh : ‖x‖ < R := by
      simpa (config := {congrConsts := false}) only [Metric.mem_ball,dist_zero_right] using hK hk
    exact (not_lt_of_ge hx) hh
  have hcollar : ∀ x z, R ≤ ‖x‖ → (x,z) ∈ betaLocus M hM T0 ell N L :=
    fun x z hx => Or.inl (hout x hx)
  have hzero : ∀ x z, R ≤ ‖x‖ → betaShiftDensity M hM T0 ell N L (x,z)=0 :=
    fun x z hx => betaShiftDensity_zero M hM T0 ell N L (x,z) (hout x hx)
  exact ⟨ActualSmoothConstraintDomain.JointPeriodization.locus_open _ (betaLocus_open M hM T0 ell N L) R hR hcollar,
    ActualSmoothConstraintDomain.JointPeriodization.density_smooth _ _ (betaLocus_open M hM T0 ell N L)
      (betaShiftDensity_smoothOn M hM T0 ell N L hN hL) R hR hcollar hzero⟩

def rawBetaShift (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (N L : Src → ℝ)
    (u : F) : Src → TX := localField 1 (betaShiftDensity M hM T0 ell N L) u

theorem rawBetaShift_smooth (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (u : F) (hadmit : ∀ x ∈ supportSet N L,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x)) :
    ContDiff ℝ ∞ (rawBetaShift M hM T0 ell N L u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hmem : (x,jetAt 1 u x) ∈ betaLocus M hM T0 ell N L := by
    by_cases hx : x ∈ supportSet N L
    · exact Or.inr (by rw [jetDensity_actual]; exact hadmit x hx)
    · exact Or.inl hx
  change ContDiffAt ℝ ∞ (fun y => betaShiftDensity M hM T0 ell N L (y,jetAt 1 u y)) x
  exact ContDiffAt.comp (f := fun y : Src => (y,jetAt 1 u y))
    (g := betaShiftDensity M hM T0 ell N L) x
    ((betaShiftDensity_smoothOn M hM T0 ell N L hN hL).contDiffAt
      ((betaLocus_open M hM T0 ell N L).mem_nhds hmem))
    (contDiff_id.prodMk (jetAt_smooth 1 u)).contDiffAt

theorem rawBetaShift_support (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (u : F) :
    tsupport (rawBetaShift M hM T0 ell N L u) ⊆ supportSet N L := by
  apply closure_minimal
  · intro x hx
    by_contra hn
    exact hx (betaShiftDensity_zero M hM T0 ell N L (x,jetAt 1 u x) hn)
  · exact supportSet_closed N L

def betaField (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube)
    (u : F) (hadmit : ∀ x ∈ supportSet N L,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x)) : F :=
  periodicField (rawBetaShift M hM T0 ell N L u)
    (rawBetaShift_smooth M hM T0 ell N L hN hL u hadmit)
    ((rawBetaShift_support M hM T0 ell N L u).trans
      (supportSet_subset N L hNs hLs))

theorem betaField_density (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube)
    (u : F) (hadmit : ∀ x ∈ supportSet N L,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x)) (x : Src) :
    (betaField M hM T0 ell N L hN hL hNs hLs u hadmit).val x =
      ActualSmoothConstraintDomain.JointPeriodization.density (betaShiftDensity M hM T0 ell N L) (x,jetAt 1 u x) := by
  rw [ActualSmoothConstraintDomain.JointPeriodization.density_actual]
  rfl

/-- Exact original native structure-function field on Q; no altered metric,
frozen normal, projection surrogate or scalar readout is used. -/
theorem betaField_return (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube)
    (u : F) (hadmit : ∀ x ∈ supportSet N L,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x))
    (x : Src) (hx : x ∈ openCube) :
    txToNative ((betaField M hM T0 ell N L hN hL hNs hLs u hadmit).val x) =
      (actualJet T0 ell u x).2
        ((ActualNativeNormalVariation.gram M hM (actualJet T0 ell u x)).inverse
          (N x • fderiv ℝ L x-L x • fderiv ℝ N x)) := by
  change txToNative (periodize (rawBetaShift M hM T0 ell N L u) x) = _
  rw [periodize_eq_on_openCube _ x hx]
  simp (config := {congrConsts := false}) only [rawBetaShift,localField,betaShiftDensity,betaDensity,
    jetDensity_actual,txToNative_nativeToTX]

theorem beta_density_admitted (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N L : Src → ℝ) (u : F) (hadmit : ∀ x ∈ supportSet N L,
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x)) (x : Src) :
    (x,jetAt 1 u x) ∈ ActualSmoothConstraintDomain.JointPeriodization.wrap ⁻¹' betaLocus M hM T0 ell N L := by
  change cubeRepresentative x ∉ supportSet N L ∨
    ActualNativeNormalVariation.Spacelike M hM (jetDensity T0 ell (cubeRepresentative x,jetAt 1 u x))
  by_cases hx : cubeRepresentative x ∈ supportSet N L
  · apply Or.inr
    rw [← ActualSmoothConstraintDomain.JointPeriodization.jetAt_representative 1 u x,jetDensity_actual]
    exact hadmit _ hx
  · exact Or.inl hx

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

/-- Populated from finite-dimensional DATA, derived support/periodization,
and ordinary spacelike admission. No HDA bracket or derivative is a field. -/
def betaGenerator (M : ℝ) (hM : 0 < M)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube)
    (hadmit : ∀ (a : Coefficients c modes epsilon) (x : Src), x ∈ supportSet N L →
      ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell (ActualSmoothConstraintDomain.Brick.S c modes hepsilon a) x)) :
    ActualSmoothConstraintDomain.NullQuotient.Generator c hepsilon where
  order := 1
  density := ActualSmoothConstraintDomain.JointPeriodization.density (betaShiftDensity M hM T0 ell N L)
  locus := ActualSmoothConstraintDomain.JointPeriodization.wrap ⁻¹' betaLocus M hM T0 ell N L
  open_locus := (beta_periodic_density M hM T0 ell N L hN hL hNs hLs).1
  smooth_density := (beta_periodic_density M hM T0 ell N L hN hL hNs hLs).2
  admitted a x := beta_density_admitted M hM T0 ell N L _ (hadmit a) x
  field a := betaField M hM T0 ell N L hN hL hNs hLs _ (hadmit a)
  field_eq a := funext (betaField_density M hM T0 ell N L hN hL hNs hLs _ (hadmit a))

/-- Final original-brick structure-function consumer. The only data are
the ORIGINAL primitive geometry/source chart and original smooth supported
smearings. The previously unpaid admission is derived from chosenBrick_mem.
Subsequent LocalGenerator.deriveCoefficients DIFFERENTIATES betaDensity inside density. -/
def commonBetaGenerator (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) :
    ActualSmoothConstraintDomain.NullQuotient.Generator c (ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell) :=
  betaGenerator c (ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell) M hM
    N L hN hL hNs hLs (fun a x hx => hx.elim
      (ActualSmoothConstraintAdmission.Geometry.normalGenerator_admission M hM T0 ell _
        (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a).1 N hNs x)
      (ActualSmoothConstraintAdmission.Geometry.normalGenerator_admission M hM T0 ell _
        (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a).1 L hLs x))

end SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualStructureFunction
end

/- Frozen input: ComputedDerivationReturn.lean -/

/-!
P6570 source-only independent laws used by DERIVATION.md.
These laws are NOT themselves an actual geometric HDA claim: the geometric
input is derived separately in ActualThreeBracketAlgebra.lean.
ROOT alone compiles/integrates/qualifies. No full-F fderiv is used here.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualThreeBracketReturn

section FiniteDimensionalChainLaw
variable {P V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ordinary normed-parameter Lie derivative. In the application P is an
actual FINITE jet tower / finite parameter space, NEVER full smooth F. -/
def finiteDerivation (f : P → V) (X : P → P) (a : P) : V :=
  fderiv ℝ f a (X a)

/-- The independent finite-dimensional product/Schwarz law used under each
primitive integral. This earns second-derivative cancellation; a generic
commutator alone does not earn the actual geometric brackets. -/
theorem finite_derivation_commutator (f : P → V) (X Y : P → P) (a : P)
    (hf : ContDiffAt ℝ ∞ f a)
    (hX : DifferentiableAt ℝ X a) (hY : DifferentiableAt ℝ Y a) :
    finiteDerivation (finiteDerivation f Y) X a -
      finiteDerivation (finiteDerivation f X) Y a =
        fderiv ℝ f a (fderiv ℝ Y a (X a)-fderiv ℝ X a (Y a)) := by
  have hfd := ((hf.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).differentiableAt
    (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hdy := hfd.clm_apply hY.hasFDerivAt
  have hdx := hfd.clm_apply hX.hasFDerivAt
  have hs := (hf.isSymmSndFDerivAt
    (by simpa (config := {congrConsts := false}) only [minSmoothness_of_isRCLikeNormedField] using
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))).eq (X a) (Y a)
  unfold finiteDerivation
  rw [hdy.fderiv,hdx.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,map_sub]
  rw [hs]
  abel
end FiniteDimensionalChainLaw

section FiniteTowerLaw
variable {Z W V : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The primitive-integrand law on TWO successive finite jet towers.
p truncates the observation tower; hX,hY are the actual prolonged jets at
the point w. The coherence equalities hpX,hpY are computed truncation laws,
not bracket premises. This is the precise derivative-loss version of the
independent law needed by the accepted primitive grammar. -/
theorem finite_tower_commutator (g : Z → V) (p : W →L[ℝ] Z)
    (x y : W → Z) (w hX hY : W)
    (hg : ContDiffAt ℝ ∞ g (p w))
    (hx : DifferentiableAt ℝ x w) (hy : DifferentiableAt ℝ y w)
    (hpX : p hX = x w) (hpY : p hY = y w) :
    fderiv ℝ (fun q => fderiv ℝ g (p q) (y q)) w hX -
      fderiv ℝ (fun q => fderiv ℝ g (p q) (x q)) w hY =
        fderiv ℝ g (p w) (fderiv ℝ y w hX-fderiv ℝ x w hY) := by
  have hfd := ((hg.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).differentiableAt
    (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hc := hfd.comp w p.hasFDerivAt
  have hdy := hc.clm_apply hy.hasFDerivAt
  have hdx := hc.clm_apply hx.hasFDerivAt
  have hs := (hg.isSymmSndFDerivAt
    (by simpa (config := {congrConsts := false}) only [minSmoothness_of_isRCLikeNormedField] using
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))).eq (x w) (y w)
  simp (config := {congrConsts := false}) only [Function.comp_def] at hdy hdx
  rw [hdy.fderiv,hdx.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,map_sub,hpX,hpY]
  rw [hs]
  abel
end FiniteTowerLaw

section ExactProjectionDefect
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]

/-- ONE algebraic defect for every constant projection, including every
finite spectral subset. DX,DY are the COMPUTED finite-jet field response
maps at v=P*u in the application; this declaration assumes no HDA. -/
def projectionDefect (P DX DY : U →ₗ[R] U) (x y : U) : U :=
  P (DX (y-P y)-DY (x-P x))

/-- Exact identity. Idempotence and an enumeration order are not even
needed for the algebra. Actual Fourier projections supply idempotence and
the same old-brick restriction separately through accepted declarations. -/
theorem projected_bracket_defect (P DX DY : U →ₗ[R] U) (x y : U) :
    P (DY (P x)-DX (P y)) =
      P (DY x-DX y) + projectionDefect P DX DY x y := by
  simp (config := {congrConsts := false}) only [projectionDefect,map_sub]
  abel
end ExactProjectionDefect

section CommonDomainJacobi
variable {R D : Type*} [Semiring R] [AddCommGroup D] [Module R D]

def commutator (A B : D →ₗ[R] D) : D →ₗ[R] D := A.comp B-B.comp A

/-- Exact common-domain Jacobi on genuinely defined endomorphisms. The
actual-domain application uses the accepted ONE all-finite-word theorem;
there is no limit through unbounded products or frozen structure function. -/
theorem endomorphism_jacobi (A B C : D →ₗ[R] D) :
    commutator A (commutator B C) + commutator B (commutator C A) +
      commutator C (commutator A B) = 0 := by
  ext v
  simp (config := {congrConsts := false}) only [commutator,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.zero_apply,map_sub]
  abel
end CommonDomainJacobi

namespace ActualNullQuotient
open ActualSmoothFiniteJetDomain SmoothTangent
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothConstraintDomain.Brick

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- A concrete application to the SAME computed invariant quotient; V can
be the ENTIRE original native K using the already checked NativeReturn
instances. This uses no assumed common-domain or Jacobi field. -/
theorem actual_quotient_jacobi
    (X Y Z : ActualSmoothConstraintDomain.NullQuotient.WeightedGenerator c hepsilon) :
    commutator (ActualSmoothConstraintDomain.NullQuotient.operator c hepsilon V X)
      (commutator (ActualSmoothConstraintDomain.NullQuotient.operator c hepsilon V Y) (ActualSmoothConstraintDomain.NullQuotient.operator c hepsilon V Z)) +
    commutator (ActualSmoothConstraintDomain.NullQuotient.operator c hepsilon V Y)
      (commutator (ActualSmoothConstraintDomain.NullQuotient.operator c hepsilon V Z) (ActualSmoothConstraintDomain.NullQuotient.operator c hepsilon V X)) +
    commutator (ActualSmoothConstraintDomain.NullQuotient.operator c hepsilon V Z)
      (commutator (ActualSmoothConstraintDomain.NullQuotient.operator c hepsilon V X) (ActualSmoothConstraintDomain.NullQuotient.operator c hepsilon V Y)) = 0 :=
  endomorphism_jacobi _ _ _

end ActualNullQuotient
end SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualThreeBracketReturn
end

/- Frozen input: ActualMixedJetReturn.lean -/

/-! P6574 source candidate. ROOT alone compiles/integrates. This is the
actual source/parameter mixed-jet bridge, on normed finite parameter/source
spaces; full smooth F remains nonnormed. No mixed-jet/Schwarz premise. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter
open scoped Topology ContDiff Classical

namespace SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualMixedJetReturn
section JointCalculus
variable {P S V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev T (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => S) V

def sourcePartial (G : P × S → V) (z : P × S) : S →L[ℝ] V :=
  (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ P S)

def parameterPartial (h : P) (G : P × S → V) (z : P × S) : V :=
  fderiv ℝ G z (h,0)

def sourceUncurry (n : ℕ) : (S →L[ℝ] T (S := S) (V := V) n) →L[ℝ]
    T (S := S) (V := V) (n+1) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => S) V).symm.toContinuousLinearEquiv.toContinuousLinearMap

def sourceTower : (n : ℕ) → (P × S → V) → P × S → T (S := S) (V := V) n :=
  Nat.rec (motive := fun n => (P × S → V) → P × S → T (S := S) (V := V) n)
    (fun G z => (continuousMultilinearCurryFin0 ℝ S V).symm (G z))
    (fun n previous G z => sourceUncurry (S := S) (V := V) n (sourcePartial (previous G) z))

theorem sourcePartial_smoothOn (G : P × S → V) (Ω : Set (P × S))
    (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) :
    ContDiffOn ℝ ∞ (sourcePartial G) Ω :=
  (hG.fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))).clm_comp contDiffOn_const

theorem parameterPartial_smoothOn (h : P) (G : P × S → V)
    (Ω : Set (P × S)) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) :
    ContDiffOn ℝ ∞ (parameterPartial h G) Ω :=
  (hG.fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))).clm_apply contDiffOn_const

theorem sourceTower_smoothOn (n : ℕ) (G : P × S → V)
    (Ω : Set (P × S)) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) :
    ContDiffOn ℝ ∞ (sourceTower n G) Ω := by
  induction n with
  | zero => exact (continuousMultilinearCurryFin0 ℝ S V).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hG
  | succ n ih =>
      exact (sourceUncurry (S := S) (V := V) n).contDiff.comp_contDiffOn
        (sourcePartial_smoothOn (sourceTower n G) Ω hΩ ih)

theorem parameter_clm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) (h : P) (G : P × S → V) (z : P × S)
    (hG : DifferentiableAt ℝ G z) :
    parameterPartial h (fun y => L (G y)) z = L (parameterPartial h G z) := by
  have hd := L.hasFDerivAt.comp z hG.hasFDerivAt
  change HasFDerivAt (fun y => L (G y)) _ z at hd
  rw [parameterPartial,hd.fderiv]
  rfl

/-- Actual one-source/one-parameter Schwarz, for an arbitrary normed value
carrier. This is applied to each already constructed source tensor tower. -/
theorem source_parameter_exchange (h : P) (G : P × S → V) (z : P × S)
    (hG : ContDiffAt ℝ ∞ G z) :
    parameterPartial h (sourcePartial G) z = sourcePartial (parameterPartial h G) z := by
  have hfd := ((hG.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hs := hfd.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ P S) z)
  have hp := hfd.clm_apply (hasFDerivAt_const (h,(0:S)) z)
  have hsym := hG.isSymmSndFDerivAt
    (by simpa (config := {congrConsts := false}) only [minSmoothness_of_isRCLikeNormedField] using
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
  change HasFDerivAt (sourcePartial G) _ z at hs
  change HasFDerivAt (parameterPartial h G) _ z at hp
  apply ContinuousLinearMap.ext
  intro s
  change fderiv ℝ (sourcePartial G) z (h,0) s =
    fderiv ℝ (parameterPartial h G) z (0,s)
  rw [hs.fderiv,hp.fderiv]
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.zero_apply,map_zero,add_zero,zero_add] using
      hsym.eq (h,0) (0,s)

/-- ONE induction for all source orders. Every step uses ordinary Schwarz
on the actual smooth joint finite-dimensional family, not on full F. -/
theorem sourceTower_parameter (n : ℕ) (h : P) (G : P × S → V)
    (Ω : Set (P × S)) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (z : P × S) (hz : z ∈ Ω) :
    parameterPartial h (sourceTower n G) z =
      sourceTower n (parameterPartial h G) z := by
  induction n generalizing z with
  | zero =>
      exact parameter_clm (continuousMultilinearCurryFin0 ℝ S V).symm.toContinuousLinearEquiv.toContinuousLinearMap
        h G z ((hG.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp (config := {congrConsts := false})))
  | succ n ih =>
      change parameterPartial h
        (fun y => sourceUncurry (S := S) (V := V) n (sourcePartial (sourceTower n G) y)) z =
          sourceUncurry (S := S) (V := V) n (sourcePartial (sourceTower n (parameterPartial h G)) z)
      rw [parameter_clm (sourceUncurry (S := S) (V := V) n) h _ z
        (((sourcePartial_smoothOn (sourceTower n G) Ω hΩ
          (sourceTower_smoothOn n G Ω hΩ hG)).contDiffAt
            (hΩ.mem_nhds hz)).differentiableAt (by simp (config := {congrConsts := false})))]
      rw [source_parameter_exchange h (sourceTower n G) z
        ((sourceTower_smoothOn n G Ω hΩ hG).contDiffAt (hΩ.mem_nhds hz))]
      have hn : ∀ᶠ y in 𝓝 z, y ∈ Ω := hΩ.mem_nhds hz
      have heq : parameterPartial h (sourceTower n G) =ᶠ[𝓝 z]
          sourceTower n (parameterPartial h G) :=
        hn.mono (fun y hy => ih y hy)
      congr 1
      unfold sourcePartial
      rw [heq.fderiv_eq]

/-- The recursively constructed source tower is the ACTUAL iterated source
derivative of the given joint family; no independent tangent array. -/
theorem sourceTower_actual (n : ℕ) (G : P × S → V)
    (Ω : Set (P × S)) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (a : P) (x : S) (hx : (a,x) ∈ Ω) :
    sourceTower n G (a,x) = iteratedFDeriv ℝ n (fun y => G (a,y)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      have hn : ∀ᶠ y in 𝓝 x, (a,y) ∈ Ω :=
        (continuous_const.prodMk continuous_id).continuousAt (hΩ.mem_nhds hx)
      have heq : (fun y => sourceTower n G (a,y)) =ᶠ[𝓝 x]
          iteratedFDeriv ℝ n (fun y => G (a,y)) := hn.mono (fun y hy => ih y hy)
      have hpair : HasFDerivAt (fun y : S => (a,y)) (ContinuousLinearMap.inr ℝ P S) x := by
        simpa (config := {congrConsts := false}) only [ContinuousLinearMap.inr] using (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
      have hd := (((sourceTower_smoothOn n G Ω hΩ hG).contDiffAt
        (hΩ.mem_nhds hx)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt.comp x hpair
      change HasFDerivAt (fun y => sourceTower n G (a,y)) _ x at hd
      apply ContinuousMultilinearMap.ext
      intro v
      rw [iteratedFDeriv_succ_apply_left,← heq.fderiv_eq,hd.fderiv]
      rfl

/-- Actual all-order mixed-jet theorem. Only ordinary smoothness on the
independent open joint-family locus is an input. -/
theorem actual_source_parameter_mixed (n : ℕ) (h : P) (G : P × S → V)
    (Ω : Set (P × S)) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (a : P) (x : S) (hx : (a,x) ∈ Ω) :
    fderiv ℝ (fun b => iteratedFDeriv ℝ n (fun y => G (b,y)) x) a h =
      iteratedFDeriv ℝ n (fun y => fderiv ℝ G (a,y) (h,0)) x := by
  have hn : ∀ᶠ b in 𝓝 a, (b,x) ∈ Ω :=
    (continuous_id.prodMk continuous_const).continuousAt (hΩ.mem_nhds hx)
  have heq : (fun b => sourceTower n G (b,x)) =ᶠ[𝓝 a]
      (fun b => iteratedFDeriv ℝ n (fun y => G (b,y)) x) :=
    hn.mono (fun b hb => sourceTower_actual n G Ω hΩ hG b x hb)
  have hpair : HasFDerivAt (fun b : P => (b,x)) (ContinuousLinearMap.inl ℝ P S) a := by
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.inl] using (hasFDerivAt_id a).prodMk (hasFDerivAt_const x a)
  have hd := (((sourceTower_smoothOn n G Ω hΩ hG).contDiffAt
    (hΩ.mem_nhds hx)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt.comp a hpair
  change HasFDerivAt (fun b => sourceTower n G (b,x)) _ a at hd
  rw [← heq.fderiv_eq,hd.fderiv]
  change parameterPartial h (sourceTower n G) (a,x) = _
  rw [sourceTower_parameter n h G Ω hΩ hG (a,x) hx]
  exact sourceTower_actual n (parameterPartial h G) Ω hΩ
    (parameterPartial_smoothOn h G Ω hΩ hG) a x hx
end JointCalculus

section ActualLocalFields
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation

abbrev Src := ActualSmoothFiniteJetDomain.SmoothTangent.Source

/-- Accepted all-order observation CLM, evaluated on the one-point compact
carrier. This gives exact affine parameter jets without a norm on F. -/
def pointJet (m : ℕ) (x : Src) : F →L[ℝ] FiniteJet m :=
  (ContinuousMap.evalCLM ℝ ()).comp
    (jetAlong (ContinuousMap.const Unit x) m)

@[simp] theorem pointJet_apply (m : ℕ) (x : Src) (u : F) :
    pointJet m x u = jetAt m u x := rfl

def jointJet (ell : ℕ) (u h : F) (z : ℝ × Src) : Carrier ell :=
  (z.2,jetAt ell u z.2+z.1 • jetAt ell h z.2)

theorem jointJet_smooth (ell : ℕ) (u h : F) : ContDiff ℝ ∞ (jointJet ell u h) :=
  contDiff_snd.prodMk (((jetAt_smooth ell u).comp contDiff_snd).add
    (contDiff_fst.smul ((jetAt_smooth ell h).comp contDiff_snd)))

@[simp] theorem jointJet_zero (ell : ℕ) (u h : F) (x : Src) :
    jointJet ell u h (0,x) = (x,jetAt ell u x) := by
  simp (config := {congrConsts := false}) only [jointJet,zero_smul,add_zero]

theorem jointJet_actual (ell : ℕ) (u h : F) (t : ℝ) (x : Src) :
    jointJet ell u h (t,x) = (x,jetAt ell (u+t • h) x) := by
  rw [← pointJet_apply ell x (u+t • h),map_add,map_smul]
  rfl

def lineJetDerivative (ell : ℕ) (h : F) (x : Src) : ℝ →L[ℝ] Carrier ell :=
  (0 : ℝ →L[ℝ] Src).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight (jetAt ell h x))

theorem jointJet_line_rule (ell : ℕ) (u h : F) (x : Src) :
    HasFDerivAt (fun t => jointJet ell u h (t,x)) (lineJetDerivative ell h x) 0 := by
  exact (hasFDerivAt_const x 0).prodMk
    (((hasFDerivAt_id (0:ℝ)).smul_const (jetAt ell h x)).const_add (jetAt ell u x))

def responseField (ell : ℕ) (V : Carrier ell → TX) (u h : F) (x : Src) : TX :=
  fderiv ℝ V (x,jetAt ell u x) (0,jetAt ell h x)

theorem actual_joint_parameter_response (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u h : F) (x : Src) (hx : (x,jetAt ell u x) ∈ Ω) :
    fderiv ℝ (fun z => V (jointJet ell u h z)) (0,x) (1,0) =
      responseField ell V u h x := by
  have hval : ContDiffAt ℝ ∞ V (jointJet ell u h (0,x)) := by
    rw [jointJet_zero]
    exact hV.contDiffAt (hΩ.mem_nhds hx)
  have hfull := ((hval.comp (0,x) (jointJet_smooth ell u h).contDiffAt).differentiableAt
    (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hpair : HasFDerivAt (fun t : ℝ => (t,x)) (ContinuousLinearMap.inl ℝ ℝ Src) 0 := by
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.inl] using (hasFDerivAt_id (0:ℝ)).prodMk (hasFDerivAt_const x 0)
  have ha := hfull.comp 0 hpair
  have hb := (hval.differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt.comp 0
    (jointJet_line_rule ell u h x)
  have he := congrArg (fun L : ℝ →L[ℝ] TX => L 1) (ha.unique hb)
  simpa (config := {congrConsts := false}) only [responseField,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
    lineJetDerivative,ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul,
    jointJet_zero] using he

/-- Actual finite-jet/parameter bridge consumed by the primitive commutator.
This is an equality with the ACTUAL source derivatives of responseField;
the entire mixed identity is proved above, not supplied in a record. -/
theorem prolonged_response_actual (ell m : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u h : F) (hfield : ∀ x, (x,jetAt ell u x) ∈ Ω) (x : Src) :
    fderiv ℝ (prolongedJet ell m V) (x,jetAt (ell+m) u x)
        (0,jetAt (ell+m) h x) =
      (fun i : Fin (m+1) => iteratedFDeriv ℝ i.val (responseField ell V u h) x) := by
  let G : ℝ × Src → TX := fun z => V (jointJet ell u h z)
  let O : Set (ℝ × Src) := jointJet ell u h ⁻¹' Ω
  have hO : IsOpen O := hΩ.preimage (jointJet_smooth ell u h).continuous
  have hG : ContDiffOn ℝ ∞ G O :=
    hV.comp (jointJet_smooth ell u h).contDiffOn (fun z hz => hz)
  have hx : (0,x) ∈ O := by simpa (config := {congrConsts := false}) only [O,mem_preimage,jointJet_zero] using hfield x
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), (x,jetAt ell (u+t • h) x) ∈ Ω := by
    have hn : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (t,x) ∈ O :=
      (continuous_id.prodMk continuous_const).continuousAt (hO.mem_nhds hx)
    exact hn.mono (fun t ht => by simpa (config := {congrConsts := false}) only [O,mem_preimage,jointJet_actual] using ht)
  have hmem : (x,jetAt (ell+m) u x) ∈ jetLocus ell m Ω :=
    (jetLocus_actual ell m Ω u x).mpr (hfield x)
  have hP := (((prolongedJet_smooth ell m V Ω hΩ hV).contDiffAt
    ((jetLocus_open ell m Ω hΩ).mem_nhds hmem)).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hP0 : HasFDerivAt (prolongedJet ell m V)
      (fderiv ℝ (prolongedJet ell m V) (x,jetAt (ell+m) u x))
        (jointJet (ell+m) u h (0,x)) := by
    simpa (config := {congrConsts := false}) only [jointJet_zero] using hP
  have hp := hP0.comp 0 (jointJet_line_rule (ell+m) u h x)
  have hresponse : (fun y => fderiv ℝ G (0,y) (1,0)) = responseField ell V u h := by
    funext y
    exact actual_joint_parameter_response ell V Ω hΩ hV u h y (hfield y)
  funext i
  have heq : (fun t => prolongedJet ell m V (jointJet (ell+m) u h (t,x)) i) =ᶠ[𝓝 (0:ℝ)]
      (fun t => iteratedFDeriv ℝ i.val (fun y => G (t,y)) x) := by
    filter_upwards [hnear] with t ht
    have hv := congrArg (fun J : FiniteJet m => J i)
      (prolongedJet_actual ell m V Ω hΩ hV (u+t • h) x ht)
    rw [jointJet_actual]
    change _ = iteratedFDeriv ℝ i.val (fun y => V (jointJet ell u h (t,y))) x
    have hfun : (fun y => V (jointJet ell u h (t,y))) = localField ell V (u+t • h) := by
      funext y
      rw [jointJet_actual]
      rfl
    rw [hfun]
    exact hv.symm
  have hproj := (ContinuousLinearMap.proj i).hasFDerivAt.comp 0 hp
  change HasFDerivAt (fun t => prolongedJet ell m V (jointJet (ell+m) u h (t,x)) i) _ (0:ℝ) at hproj
  have hmixed := actual_source_parameter_mixed i.val (1:ℝ) G O hO hG 0 x hx
  rw [← heq.fderiv_eq,hproj.fderiv,hresponse] at hmixed
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    lineJetDerivative,ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul] using hmixed
end ActualLocalFields

end SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualMixedJetReturn
end

/- Frozen input: ExpressionBracketReturn.lean -/

/-! P6574 construction source, ROOT sole compiler/integrator.
Actual primitive/outer/coefficient commutator return. No norm on F and no
supplied Hessian symmetry, density or invariance record. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical

namespace SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualExpressionBracketReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.Expressions
open ActualMixedJetReturn

abbrev Src := ActualSmoothFiniteJetDomain.SmoothTangent.Source

def responseJet (ell m : ℕ) (V : Carrier ell → TX) (u h : F) (x : Src) : FiniteJet m :=
  fun i => iteratedFDeriv ℝ i.val (responseField ell V u h) x

theorem responseField_smooth (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u h : F) (hf : ∀ x, (x,jetAt ell u x) ∈ Ω) :
    ContDiff ℝ ∞ (responseField ell V u h) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (((hV.fderiv_of_isOpen hΩ (by simp (config := {congrConsts := false}))).contDiffAt (hΩ.mem_nhds (hf x))).comp x
    (contDiff_id.prodMk (jetAt_smooth ell u)).contDiffAt).clm_apply
      (contDiff_const.prodMk (jetAt_smooth ell h)).contDiffAt

theorem responseJet_bracket
    (ellX ellY m : ℕ) (VX : Carrier ellX → TX) (VY : Carrier ellY → TX)
    (ΩX : Set (Carrier ellX)) (ΩY : Set (Carrier ellY))
    (hΩX : IsOpen ΩX) (hΩY : IsOpen ΩY)
    (hVX : ContDiffOn ℝ ∞ VX ΩX) (hVY : ContDiffOn ℝ ∞ VY ΩY)
    (u hX hY hZ : F)
    (haX : ∀ x, (x,jetAt ellX u x) ∈ ΩX)
    (haY : ∀ x, (x,jetAt ellY u x) ∈ ΩY)
    (hb : ∀ x, responseField ellY VY u hX x-responseField ellX VX u hY x = hZ.val x)
    (x : Src) :
    responseJet ellY m VY u hX x-responseJet ellX m VX u hY x = jetAt m hZ x := by
  have hx := responseField_smooth ellX VX ΩX hΩX hVX u hY haX
  have heq : responseField ellY VY u hX =
      (responseField ellX VX u hY + hZ.val) := by
    funext y
    calc
      _ = (responseField ellY VY u hX y-responseField ellX VX u hY y) +
          responseField ellX VX u hY y := by abel
      _ = hZ.val y+responseField ellX VX u hY y := by rw [hb y]
      _ = _ := add_comm _ _
  funext i
  apply ContinuousMultilinearMap.ext
  intro v
  change (iteratedFDeriv ℝ i.val (responseField ellY VY u hX) x) v -
    (iteratedFDeriv ℝ i.val (responseField ellX VX u hY) x) v = _
  rw [heq,iteratedFDeriv_add_apply
    ((hx.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
    (((smooth hZ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
  simp (config := {congrConsts := false}) only [ContinuousMultilinearMap.add_apply,add_sub_cancel_left]
  rfl

namespace Atom

def secondIntegrand (p : Atom) (u h k : F) (b : p.B) : ℝ :=
  fderiv ℝ (fderiv ℝ p.density) (p.base b,jetAt p.order u (p.point b))
    (0,jetAt p.order h (p.point b)) (0,jetAt p.order k (p.point b))

theorem secondIntegrand_symm (p : Atom) (u h k : F) (hu : p.Admit u) (b : p.B) :
    secondIntegrand p u h k b = secondIntegrand p u k h b := by
  exact ((p.smooth_density.contDiffAt (p.open_locus.mem_nhds (hu b))).isSymmSndFDerivAt
    (by simpa (config := {congrConsts := false}) only [minSmoothness_of_isRCLikeNormedField] using
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))).eq _ _

private theorem derivative_pairing_chain
    {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : Z → ℝ) (P : W →L[ℝ] Z) (B : W → Z) (q dq : W)
    (hg : ContDiffAt ℝ ∞ g (P q)) (hB : DifferentiableAt ℝ B q) :
    fderiv ℝ (fun z => fderiv ℝ g (P z) (B z)) q dq =
      fderiv ℝ (fderiv ℝ g) (P q) (P dq) (B q) +
      fderiv ℝ g (P q) (fderiv ℝ B q dq) := by
  have hfd := ((hg.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hc := hfd.comp q P.hasFDerivAt
  have hd := hc.clm_apply hB.hasFDerivAt
  simp (config := {congrConsts := false}) only [Function.comp_def] at hd
  rw [hd.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  exact add_comm _ _

/-- Actual derivative of the computed higher primitive Dg[j^mY]. Both
terms are derived by finite-dimensional CLM product/chain rules; the
prolonged-response term is the actual mixed-jet theorem, not a premise. -/
theorem derived_density_response (p : Atom) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u h k : F) (hu : p.Admit u) (hk : k.val = localField ell V u)
    (ha : ∀ x, (x,jetAt ell u x) ∈ Ω) (b : p.B) :
    fderiv ℝ (derivedDensity ell p.order V p.density)
      ((p.base b,p.point b),jetAt (ell+p.order) u (p.point b))
      (0,jetAt (ell+p.order) h (p.point b)) =
        secondIntegrand p u h k b +
        fderiv ℝ p.density (p.base b,jetAt p.order u (p.point b))
          (0,responseJet ell p.order V u h (p.point b)) := by
  let W := (p.Y × Src) × FiniteJet (ell+p.order)
  let P : W →L[ℝ] (p.Y × FiniteJet p.order) :=
    ((ContinuousLinearMap.fst ℝ p.Y Src).comp
      (ContinuousLinearMap.fst ℝ (p.Y × Src) (FiniteJet (ell+p.order)))).prod
      ((restrictJet p.order (ell+p.order) (by omega)).comp
        (ContinuousLinearMap.snd ℝ (p.Y × Src) (FiniteJet (ell+p.order))))
  let Q : W →L[ℝ] Carrier (ell+p.order) :=
    ((ContinuousLinearMap.snd ℝ p.Y Src).comp
      (ContinuousLinearMap.fst ℝ (p.Y × Src) (FiniteJet (ell+p.order)))).prod
        (ContinuousLinearMap.snd ℝ (p.Y × Src) (FiniteJet (ell+p.order)))
  let q : W := ((p.base b,p.point b),jetAt (ell+p.order) u (p.point b))
  let dq : W := (0,jetAt (ell+p.order) h (p.point b))
  have hPq : P q = (p.base b,jetAt p.order u (p.point b)) := by
    change (p.base b,restrictJet p.order (ell+p.order) (by omega)
      (jetAt (ell+p.order) u (p.point b))) = _
    rw [restrictJet_actual]
  have hPdq : P dq = (0,jetAt p.order h (p.point b)) := by
    change ((0:p.Y),restrictJet p.order (ell+p.order) (by omega)
      (jetAt (ell+p.order) h (p.point b))) = _
    rw [restrictJet_actual]
  have hQq : Q q = (p.point b,jetAt (ell+p.order) u (p.point b)) := rfl
  have hQdq : Q dq = (0,jetAt (ell+p.order) h (p.point b)) := rfl
  let B : W → (p.Y × FiniteJet p.order) :=
    fun z => (0,prolongedJet ell p.order V (Q z))
  have hg : ContDiffAt ℝ ∞ p.density (P q) := by
    rw [hPq]
    exact p.smooth_density.contDiffAt (p.open_locus.mem_nhds (hu b))
  have hp := (((prolongedJet_smooth ell p.order V Ω hΩ hV).contDiffAt
    ((jetLocus_open ell p.order Ω hΩ).mem_nhds
      ((jetLocus_actual ell p.order Ω u (p.point b)).mpr (ha _)))).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hpQ := hp.comp q Q.hasFDerivAt
  have harg := (hasFDerivAt_const (0:p.Y) q).prodMk hpQ
  change HasFDerivAt B _ q at harg
  have hv := derivative_pairing_chain p.density P B q dq hg harg.differentiableAt
  rw [harg.fderiv] at hv
  have hj : prolongedJet ell p.order V (p.point b,jetAt (ell+p.order) u (p.point b)) =
      jetAt p.order k (p.point b) := by
    rw [← prolongedJet_actual ell p.order V Ω hΩ hV u (p.point b) (ha _)]
    change (fun i : Fin (p.order+1) => iteratedFDeriv ℝ i.val (localField ell V u) (p.point b)) = _
    rw [← hk]
    rfl
  have hr := prolonged_response_actual ell p.order V Ω hΩ hV u h ha (p.point b)
  change fderiv ℝ (derivedDensity ell p.order V p.density) q dq =
    fderiv ℝ (fderiv ℝ p.density) (P q) (P dq)
      (0,prolongedJet ell p.order V (Q q)) +
    fderiv ℝ p.density (P q)
      (0,fderiv ℝ (prolongedJet ell p.order V)
        (p.point b,jetAt (ell+p.order) u (p.point b)) (Q dq)) at hv
  rw [hPq,hPdq,hQq,hQdq,hj,hr] at hv
  exact hv

theorem differential_integrable (p : Atom) (u h : F) (hu : p.Admit u) :
    Integrable (fun b => p.weight b • fderiv ℝ p.density
      (p.base b,jetAt p.order u (p.point b)) (0,jetAt p.order h (p.point b))) p.measure := by
  have hd : Continuous (fun b => fderiv ℝ p.density
      (p.base b,jetAt p.order u (p.point b))) := by
    apply continuous_iff_continuousAt.mpr
    intro b
    have hD : ContinuousAt (fderiv ℝ p.density)
        (p.base b,jetAt p.order u (p.point b)) :=
      (p.smooth_density.continuousOn_fderiv_of_isOpen p.open_locus (by simp (config := {congrConsts := false}))).continuousAt
        (p.open_locus.mem_nhds (hu b))
    have hGraph : ContinuousAt (fun b : p.B => (p.base b,jetAt p.order u (p.point b))) b :=
      (p.base.continuous.prodMk ((jetAt_smooth p.order u).continuous.comp p.point.continuous)).continuousAt
    exact ContinuousAt.comp (f := fun b : p.B => (p.base b,jetAt p.order u (p.point b)))
      (g := fderiv ℝ p.density) (x := b) hD hGraph
  let profile : C(p.B,ℝ) :=
    ⟨fun b => fderiv ℝ p.density (p.base b,jetAt p.order u (p.point b))
        ((0:p.Y),jetAt p.order h (p.point b)),
      hd.clm_apply ((continuous_const : Continuous (fun _ : p.B => (0:p.Y))).prodMk
        ((jetAt_smooth p.order h).continuous.comp p.point.continuous))⟩
  exact Primitive.weighted_profile_integrable p.measure p.weight p.integrable profile

/-- One primitive Hessian cancellation for arbitrary local generator orders,
all atom orders and the SAME original compact carrier/rough L1 weight. -/
theorem commutator_differential (p : Atom)
    (ellX ellY : ℕ) (VX : Carrier ellX → TX) (VY : Carrier ellY → TX)
    (ΩX : Set (Carrier ellX)) (ΩY : Set (Carrier ellY))
    (hΩX : IsOpen ΩX) (hΩY : IsOpen ΩY)
    (hVX : ContDiffOn ℝ ∞ VX ΩX) (hVY : ContDiffOn ℝ ∞ VY ΩY)
    (u hX hY hZ : F) (hu : p.Admit u)
    (hx : hX.val = localField ellX VX u) (hy : hY.val = localField ellY VY u)
    (haX : ∀ x, (x,jetAt ellX u x) ∈ ΩX)
    (haY : ∀ x, (x,jetAt ellY u x) ∈ ΩY)
    (hb : ∀ x, responseField ellY VY u hX x-responseField ellX VX u hY x = hZ.val x) :
    (p.derive ellY VY ΩY hΩY hVY).differential u
        (p.derive_admit ellY VY ΩY hΩY hVY u hu haY) hX -
      (p.derive ellX VX ΩX hΩX hVX).differential u
        (p.derive_admit ellX VX ΩX hΩX hVX u hu haX) hY = p.differential u hu hZ := by
  let pY := p.derive ellY VY ΩY hΩY hVY
  let pX := p.derive ellX VX ΩX hΩX hVX
  have hiY := differential_integrable pY u hX (p.derive_admit ellY VY ΩY hΩY hVY u hu haY)
  have hiX := differential_integrable pX u hY (p.derive_admit ellX VX ΩX hΩX hVX u hu haX)
  unfold ActualSmoothConstraintDomain.Expressions.Atom.differential
  rw [Primitive.primitiveDifferential_apply,Primitive.primitiveDifferential_apply,
    Primitive.primitiveDifferential_apply]
  delta Primitive.graph
  simp (config := {congrConsts := false}) only [zero_add,jetAlong_apply]
  change Integrable (fun b : p.B => p.weight b •
    fderiv ℝ (derivedDensity ellY p.order VY p.density)
      ((p.base b,p.point b),jetAt (ellY+p.order) u (p.point b))
      (0,jetAt (ellY+p.order) hX (p.point b))) p.measure at hiY
  change Integrable (fun b : p.B => p.weight b •
    fderiv ℝ (derivedDensity ellX p.order VX p.density)
      ((p.base b,p.point b),jetAt (ellX+p.order) u (p.point b))
      (0,jetAt (ellX+p.order) hY (p.point b))) p.measure at hiX
  change (∫ b : p.B, p.weight b •
    fderiv ℝ (derivedDensity ellY p.order VY p.density)
      ((p.base b,p.point b),jetAt (ellY+p.order) u (p.point b))
      (0,jetAt (ellY+p.order) hX (p.point b)) ∂p.measure) -
    (∫ b : p.B, p.weight b •
    fderiv ℝ (derivedDensity ellX p.order VX p.density)
      ((p.base b,p.point b),jetAt (ellX+p.order) u (p.point b))
      (0,jetAt (ellX+p.order) hY (p.point b)) ∂p.measure) = _
  rw [← integral_sub hiY hiX]
  apply integral_congr_ae
  apply ae_of_all
  intro b
  change p.weight b • (fderiv ℝ (derivedDensity ellY p.order VY p.density)
      ((p.base b,p.point b),jetAt (ellY+p.order) u (p.point b))
        (0,jetAt (ellY+p.order) hX (p.point b))) -
    p.weight b • (fderiv ℝ (derivedDensity ellX p.order VX p.density)
      ((p.base b,p.point b),jetAt (ellX+p.order) u (p.point b))
        (0,jetAt (ellX+p.order) hY (p.point b))) = _
  rw [derived_density_response p ellY VY ΩY hΩY hVY u hX hY hu hy haY b,
    derived_density_response p ellX VX ΩX hΩX hVX u hY hX hu hx haX b,
    secondIntegrand_symm p u hX hY hu b]
  rw [← smul_sub,add_sub_add_left_eq_sub,← map_sub]
  have hj := responseJet_bracket ellX ellY p.order VX VY ΩX ΩY hΩX hΩY hVX hVY
    u hX hY hZ haX haY hb (p.point b)
  have hp : ((0:p.Y),responseJet ellY p.order VY u hX (p.point b)) -
      (0,responseJet ellX p.order VX u hY (p.point b)) =
        (0,jetAt p.order hZ (p.point b)) := by
    apply Prod.ext
    · simp (config := {congrConsts := false}) only [Prod.fst_sub,sub_self]
    · exact hj
  rw [hp]
end Atom

namespace Expr
def atomDifferentials (e : Expr) (u : F) (hu : e.Admit u) (h : F) : e.I → ℝ :=
  fun i => (e.atoms i).differential u (hu.1 i) h

/-- Finite-dimensional outer chain rule for the ACTUAL computed derived
expression. The new primitive slots are evaluated at their actual values. -/
theorem derived_differential (e : Expr) (ell : ℕ) (V : Carrier ell → TX)
    (Ω : Set (Carrier ell)) (hΩ : IsOpen Ω) (hV : ContDiffOn ℝ ∞ V Ω)
    (u h k : F) (hu : e.Admit u) (hk : k.val = localField ell V u)
    (ha : ∀ x, (x,jetAt ell u x) ∈ Ω) :
    (e.derive ell V Ω hΩ hV).differential u
      (e.derive_admit ell V Ω hΩ hV u hu ha) h =
        fderiv ℝ (fderiv ℝ e.outer) (e.values u)
          (atomDifferentials e u hu h) (atomDifferentials e u hu k) +
        fderiv ℝ e.outer (e.values u)
          (fun i => ((e.atoms i).derive ell V Ω hΩ hV).differential u
            ((e.atoms i).derive_admit ell V Ω hΩ hV u (hu.1 i) ha) h) := by
  let r := (e.derive ell V Ω hΩ hV).values u
  have hleft : e.left r = e.values u := rfl
  have hright : e.right r = atomDifferentials e u hu k := by
    ext i
    exact (e.atoms i).derive_eval ell V Ω hΩ hV u k (hu.1 i) hk ha
  have ho := e.smooth_outer.contDiffAt (e.open_outerLocus.mem_nhds hu.2)
  have hfd := ((ho.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).differentiableAt (by simp (config := {congrConsts := false}))).hasFDerivAt
  have hl := hfd.comp r e.left.hasFDerivAt
  have hd := hl.clm_apply e.right.hasFDerivAt
  change fderiv ℝ (fun q => fderiv ℝ e.outer (e.left q) (e.right q)) r
    (fun i => ((e.derive ell V Ω hΩ hV).atoms i).differential u
      ((e.derive_admit ell V Ω hΩ hV u hu ha).1 i) h) = _
  change HasFDerivAt (fun q => fderiv ℝ e.outer (e.left q) (e.right q)) _ r at hd
  rw [hd.fderiv]
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,hleft,hright]
  change fderiv ℝ e.outer (e.values u)
      (fun i => ((e.atoms i).derive ell V Ω hΩ hV).differential u
        ((e.atoms i).derive_admit ell V Ω hΩ hV u (hu.1 i) ha) h) +
    fderiv ℝ (fderiv ℝ e.outer) (e.values u)
      (atomDifferentials e u hu h) (atomDifferentials e u hu k) = _
  exact add_comm _ _

/-- Actual expression commutator, for every finite primitive/outer
expression and every finite local generator order. The sole field identity
hb is a pointwise finite-jet response to be proved geometrically, not a
commutator assumption or a differential-on-F record. -/
theorem commutator_differential (e : Expr)
    (ellX ellY : ℕ) (VX : Carrier ellX → TX) (VY : Carrier ellY → TX)
    (ΩX : Set (Carrier ellX)) (ΩY : Set (Carrier ellY))
    (hΩX : IsOpen ΩX) (hΩY : IsOpen ΩY)
    (hVX : ContDiffOn ℝ ∞ VX ΩX) (hVY : ContDiffOn ℝ ∞ VY ΩY)
    (u hX hY hZ : F) (hu : e.Admit u)
    (hx : hX.val = localField ellX VX u) (hy : hY.val = localField ellY VY u)
    (haX : ∀ x, (x,jetAt ellX u x) ∈ ΩX)
    (haY : ∀ x, (x,jetAt ellY u x) ∈ ΩY)
    (hb : ∀ x, responseField ellY VY u hX x-responseField ellX VX u hY x = hZ.val x) :
    (e.derive ellY VY ΩY hΩY hVY).differential u
        (e.derive_admit ellY VY ΩY hΩY hVY u hu haY) hX -
      (e.derive ellX VX ΩX hΩX hVX).differential u
        (e.derive_admit ellX VX ΩX hΩX hVX u hu haX) hY = e.differential u hu hZ := by
  rw [derived_differential e ellY VY ΩY hΩY hVY u hX hY hu hy haY,
    derived_differential e ellX VX ΩX hΩX hVX u hY hX hu hx haX]
  have hs := (e.smooth_outer.contDiffAt (e.open_outerLocus.mem_nhds hu.2)).isSymmSndFDerivAt
    (by simpa (config := {congrConsts := false}) only [minSmoothness_of_isRCLikeNormedField] using
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
  rw [hs.eq (atomDifferentials e u hu hX) (atomDifferentials e u hu hY),
    add_sub_add_left_eq_sub,← map_sub]
  have hv : (fun i => ((e.atoms i).derive ellY VY ΩY hΩY hVY).differential u
        ((e.atoms i).derive_admit ellY VY ΩY hΩY hVY u (hu.1 i) haY) hX) -
      (fun i => ((e.atoms i).derive ellX VX ΩX hΩX hVX).differential u
        ((e.atoms i).derive_admit ellX VX ΩX hΩX hVX u (hu.1 i) haX) hY) =
      atomDifferentials e u hu hZ := by
    ext i
    exact Atom.commutator_differential (e.atoms i) ellX ellY VX VY ΩX ΩY hΩX hΩY
      hVX hVY u hX hY hZ (hu.1 i) hx hy haX haY hb
  rw [hv]
  rfl

theorem commutator_eval (e : Expr)
    (ellX ellY : ℕ) (VX : Carrier ellX → TX) (VY : Carrier ellY → TX)
    (ΩX : Set (Carrier ellX)) (ΩY : Set (Carrier ellY))
    (hΩX : IsOpen ΩX) (hΩY : IsOpen ΩY)
    (hVX : ContDiffOn ℝ ∞ VX ΩX) (hVY : ContDiffOn ℝ ∞ VY ΩY)
    (u hX hY hZ : F) (hu : e.Admit u)
    (hx : hX.val = localField ellX VX u) (hy : hY.val = localField ellY VY u)
    (haX : ∀ x, (x,jetAt ellX u x) ∈ ΩX)
    (haY : ∀ x, (x,jetAt ellY u x) ∈ ΩY)
    (hb : ∀ x, responseField ellY VY u hX x-responseField ellX VX u hY x = hZ.val x) :
    ((e.derive ellY VY ΩY hΩY hVY).derive ellX VX ΩX hΩX hVX).eval u -
      ((e.derive ellX VX ΩX hΩX hVX).derive ellY VY ΩY hΩY hVY).eval u =
        e.differential u hu hZ := by
  rw [(e.derive ellY VY ΩY hΩY hVY).derive_eval ellX VX ΩX hΩX hVX u hX
      (e.derive_admit ellY VY ΩY hΩY hVY u hu haY) hx haX,
    (e.derive ellX VX ΩX hΩX hVX).derive_eval ellY VY ΩY hΩY hVY u hY
      (e.derive_admit ellX VX ΩX hΩX hVX u hu haX) hy haY]
  exact commutator_differential e ellX ellY VX VY ΩX ΩY hΩX hΩY hVX hVY
    u hX hY hZ hu hx hy haX haY hb
end Expr

namespace CoefficientReturn
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.NullQuotient

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private theorem weighted_mapDomain {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : ι → ι) (w : ι → ℝ) (s : ι →₀ E) :
    (s.mapDomain f).sum (fun e v => w e • v) = s.sum (fun e v => w (f e) • v) :=
  Finsupp.sum_mapDomain_index (fun e => smul_zero (w e))
    (fun e v v' => smul_add (w e) v v')

/-- Full-K finite coefficient return. The vectors are arbitrary constants
in V; NativeReturn instantiates V with the ENTIRE original completed K. -/
theorem coefficient_commutator_value (X Y Z : Generator c hepsilon)
    (hb : ∀ (a : A c (epsilon := epsilon)) (x : Src),
      responseField Y.order Y.density (S c modes hepsilon a) (X.field a) x -
        responseField X.order X.density (S c modes hepsilon a) (Y.field a) x =
          (Z.field a).val x)
    (s : Coeff c hepsilon V) (a : A c (epsilon := epsilon)) :
    value c hepsilon V
      (X.toLocalGenerator.deriveCoefficients c hepsilon V
        (Y.toLocalGenerator.deriveCoefficients c hepsilon V s)) (S c modes hepsilon a) -
      value c hepsilon V
        (Y.toLocalGenerator.deriveCoefficients c hepsilon V
          (X.toLocalGenerator.deriveCoefficients c hepsilon V s)) (S c modes hepsilon a) =
      value c hepsilon V (Z.toLocalGenerator.deriveCoefficients c hepsilon V s)
        (S c modes hepsilon a) := by
  have hscalar (e : Eligible c hepsilon) :
      Eligible.eval c hepsilon
        (X.toLocalGenerator.deriveExpr c hepsilon (Y.toLocalGenerator.deriveExpr c hepsilon e))
          (S c modes hepsilon a) -
      Eligible.eval c hepsilon
        (Y.toLocalGenerator.deriveExpr c hepsilon (X.toLocalGenerator.deriveExpr c hepsilon e))
          (S c modes hepsilon a) =
      Eligible.eval c hepsilon (Z.toLocalGenerator.deriveExpr c hepsilon e)
        (S c modes hepsilon a) := by
    have hcomm := Expr.commutator_eval e.val X.order Y.order X.density Y.density
      X.locus Y.locus X.open_locus Y.open_locus X.smooth_density Y.smooth_density
      (S c modes hepsilon a) (X.field a) (Y.field a) (Z.field a) (e.property a)
      (X.field_eq a) (Y.field_eq a) (X.admitted a) (Y.admitted a) (hb a)
    exact hcomm.trans (e.val.derive_eval Z.order Z.density Z.locus Z.open_locus Z.smooth_density
      _ (Z.field a) (e.property a) (Z.field_eq a) (Z.admitted a)).symm
  unfold LocalGenerator.deriveCoefficients
  simp (config := {congrConsts := false}) only [Finsupp.lmapDomain_apply,value]
  rw [weighted_mapDomain,weighted_mapDomain,weighted_mapDomain,weighted_mapDomain,
    weighted_mapDomain]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [← sub_smul,hscalar e]

/-- Values on this SAME brick determine equality in the accepted computed
evaluation-kernel quotient. No new null-invariance or density assumption. -/
theorem mkQ_eq_of_values (s t : Coeff c hepsilon V)
    (hval : ∀ a, value c hepsilon V s (S c modes hepsilon a) =
      value c hepsilon V t (S c modes hepsilon a)) :
    (nullSubmodule c hepsilon V).mkQ s = (nullSubmodule c hepsilon V).mkQ t := by
  have hc : continuousEvaluation c hepsilon V s = continuousEvaluation c hepsilon V t := by
    ext a
    rw [continuousEvaluation_apply,continuousEvaluation_apply]
    exact hval a
  have he : evaluation c hepsilon V s = evaluation c hepsilon V t := by
    unfold evaluation
    simp (config := {congrConsts := false}) only [LinearMap.comp_apply]
    rw [hc]
  apply (quotientToActualDomain c hepsilon V).injective
  apply Subtype.ext
  exact he

def localOperator (X : Generator c hepsilon) : Q c hepsilon V →ₗ[ℂ] Q c hepsilon V :=
  X.toLocalGenerator.quotientOperator c hepsilon V X.field X.field_eq

theorem localOperator_mkQ (X : Generator c hepsilon) (s : Coeff c hepsilon V) :
    localOperator c hepsilon V X ((nullSubmodule c hepsilon V).mkQ s) =
      (nullSubmodule c hepsilon V).mkQ (X.toLocalGenerator.deriveCoefficients c hepsilon V s) :=
  by rfl

theorem single_operator_eq_local (X : Generator c hepsilon) :
    operator c hepsilon V (WeightedGenerator.single c hepsilon X) =
      localOperator c hepsilon V X := by
  apply LinearMap.ext
  intro q
  obtain ⟨s,rfl⟩ := (nullSubmodule c hepsilon V).mkQ_surjective q
  rw [localOperator_mkQ]
  rw [show operator c hepsilon V (WeightedGenerator.single c hepsilon X)
      ((nullSubmodule c hepsilon V).mkQ s) =
      (nullSubmodule c hepsilon V).mkQ
        ((WeightedGenerator.single c hepsilon X).deriveCoefficients c hepsilon V s) from
      by rfl]
  apply mkQ_eq_of_values c hepsilon V
  intro a
  rw [(WeightedGenerator.single c hepsilon X).derived_value c hepsilon V s a,
    X.toLocalGenerator.derived_value c hepsilon V s a (X.field a) (X.field_eq a)]
  congr 1
  delta WeightedGenerator.field WeightedGenerator.single
  simp (config := {congrConsts := false}) only [Fin.sum_univ_one]
  change (1:ℝ) • X.field a = X.field a
  exact one_smul ℝ _

/-- The structural expression result descends to the SAME accepted
NullQuotient.operator. This theorem consumes a computed local RESPONSE
identity, not an assumed operator commutator or an unproved domain record. -/
theorem operator_commutator (X Y Z : Generator c hepsilon)
    (hb : ∀ (a : A c (epsilon := epsilon)) (x : Src),
      responseField Y.order Y.density (S c modes hepsilon a) (X.field a) x -
        responseField X.order X.density (S c modes hepsilon a) (Y.field a) x =
          (Z.field a).val x) :
    (operator c hepsilon V (WeightedGenerator.single c hepsilon X)).comp
        (operator c hepsilon V (WeightedGenerator.single c hepsilon Y)) -
      (operator c hepsilon V (WeightedGenerator.single c hepsilon Y)).comp
        (operator c hepsilon V (WeightedGenerator.single c hepsilon X)) =
      operator c hepsilon V (WeightedGenerator.single c hepsilon Z) := by
  simp (config := {congrConsts := false}) only [single_operator_eq_local]
  apply LinearMap.ext
  intro q
  obtain ⟨s,rfl⟩ := (nullSubmodule c hepsilon V).mkQ_surjective q
  simp (config := {congrConsts := false}) only [LinearMap.sub_apply,LinearMap.comp_apply,localOperator_mkQ]
  rw [← map_sub]
  apply mkQ_eq_of_values c hepsilon V
  intro a
  have hv := coefficient_commutator_value c hepsilon V X Y Z hb s a
  have hmap : value c hepsilon V
      (X.toLocalGenerator.deriveCoefficients c hepsilon V
        (Y.toLocalGenerator.deriveCoefficients c hepsilon V s) -
        Y.toLocalGenerator.deriveCoefficients c hepsilon V
          (X.toLocalGenerator.deriveCoefficients c hepsilon V s)) (S c modes hepsilon a) =
      value c hepsilon V
        (X.toLocalGenerator.deriveCoefficients c hepsilon V
          (Y.toLocalGenerator.deriveCoefficients c hepsilon V s)) (S c modes hepsilon a) -
      value c hepsilon V
        (Y.toLocalGenerator.deriveCoefficients c hepsilon V
          (X.toLocalGenerator.deriveCoefficients c hepsilon V s)) (S c modes hepsilon a) := by
    simp (config := {congrConsts := false}) only [← continuousEvaluation_apply,map_sub,ContinuousMap.sub_apply]
  exact hmap.trans hv

/-- Literal return through the already checked quotient/range equivalence.
All products are the accepted all-word products on the SAME dense domain. -/
theorem actualDomain_commutator (X Y Z : Generator c hepsilon)
    (hb : ∀ (a : A c (epsilon := epsilon)) (x : Src),
      responseField Y.order Y.density (S c modes hepsilon a) (X.field a) x -
        responseField X.order X.density (S c modes hepsilon a) (Y.field a) x =
          (Z.field a).val x)
    (d : actualDomain c hepsilon V) :
    actualDomainWord c hepsilon V [WeightedGenerator.single c hepsilon X,WeightedGenerator.single c hepsilon Y] d -
      actualDomainWord c hepsilon V [WeightedGenerator.single c hepsilon Y,WeightedGenerator.single c hepsilon X] d =
      actualDomainWord c hepsilon V [WeightedGenerator.single c hepsilon Z] d := by
  have h := congrArg (fun L : Q c hepsilon V →ₗ[ℂ] Q c hepsilon V =>
    L ((quotientToActualDomain c hepsilon V).symm d))
      (operator_commutator c hepsilon V X Y Z hb)
  have he := congrArg (quotientToActualDomain c hepsilon V) h
  delta actualDomainWord quotientWord
  simpa (config := {congrConsts := false}) only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub] using he
end CoefficientReturn

end SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualExpressionBracketReturn
end

/- Frozen input: ActualPeriodicBracketReturn.lean -/

/-! P6574 actual native/periodic response adapter. ROOT alone compiles.
P6570 native geometric identities are consumed, never rederived or assumed.
The final three consumers have only the original primitive data. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators Classical

namespace SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualPeriodicBracketReturn
open ActualSmoothFiniteJetDomain SmoothTangent
open ActualSmoothConstraintDomain.JetProlongation
open ActualSmoothConstraintDomain.ZeroCollar
open ActualSmoothConstraintDomain.ActualNativeFields
open NativeCutoffFourierPerturbation NativeCommonFourierEnvelope
open ActualMixedJetReturn ActualExpressionBracketReturn

abbrev Src := ActualSmoothFiniteJetDomain.SmoothTangent.Source
abbrev Native := ActualNativeNormalVariation.E
abbrev NativeJet := ActualNativeNormalVariation.Jet

theorem native_injective : Function.Injective txToNative := by
  intro u v h
  have he := congrArg nativeToTX h
  simpa (config := {congrConsts := false}) only [nativeToTX_txToNative] using he

theorem cube_mem_closure_open {x : Src} (hx : x ∈ closedCube) : x ∈ closure openCube := by
  rw [show openCube = Metric.ball (0:Src) Real.pi from rfl,
    closure_ball (0:Src) (ne_of_gt Real.pi_pos)]
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
  intro i
  exact (Real.norm_eq_abs (x i)).trans_le ((abs_le).mpr ⟨hx.1 i,hx.2 i⟩)

/-- This pays the seam/boundary jet return by continuity, using the
ALREADY proved zero-collar smoothness. It does not assert affine E periodic. -/
theorem periodize_jet_closedCube (f : Src → TX) (hf : ContDiff ℝ ∞ f)
    (hsub : tsupport f ⊆ openCube) (x : Src) (hx : x ∈ closedCube) :
    (periodize f x,fderiv ℝ (periodize f) x) = (f x,fderiv ℝ f x) := by
  have hp := periodize_smooth f hf hsub
  have hc1 : Continuous (fun y => (periodize f y,fderiv ℝ (periodize f) y)) :=
    hp.continuous.prodMk (hp.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).continuous
  have hc2 : Continuous (fun y => (f y,fderiv ℝ f y)) :=
    hf.continuous.prodMk (hf.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).continuous
  have hon : openCube ⊆ {y | (periodize f y,fderiv ℝ (periodize f) y) = (f y,fderiv ℝ f y)} := by
    intro y hy
    have hn : ∀ᶠ z : Src in 𝓝 y, z ∈ openCube := Metric.isOpen_ball.mem_nhds hy
    have heq : periodize f =ᶠ[𝓝 y] f :=
      hn.mono (fun z hz => periodize_eq_on_openCube f z hz)
    exact Prod.ext (heq.self_of_nhds) heq.fderiv_eq
  exact closure_minimal hon (isClosed_eq hc1 hc2) (cube_mem_closure_open hx)

theorem postcomp_jet (f : Src → TX) (hf : ContDiff ℝ ∞ f) (x : Src) :
    ActualThreeBracketAlgebra.embeddingJet (fun y => txToNative (f y)) x =
      (txToNative (f x),txToNative.comp (fderiv ℝ f x)) := by
  apply Prod.ext
  · rfl
  · exact (txToNative.hasFDerivAt.comp x
      ((hf.differentiable (by simp (config := {congrConsts := false})) x).hasFDerivAt)).fderiv

def nativeVariationJet (h : F) (x : Src) : NativeJet :=
  ActualThreeBracketAlgebra.embeddingJet (fun y => txToNative (h.val y)) x

/-- Partial derivative in the FINITE jet variable commutes with the literal
wrapping map even on seams: the source point is constant on this line.
Both full finite-dimensional derivatives exist by the accepted smooth loci. -/
theorem wrapped_vertical_derivative {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (V : Src × Z → TX) (x : Src) (z dz : Z)
    (hV : DifferentiableAt ℝ V (cubeRepresentative x,z))
    (hW : DifferentiableAt ℝ (ActualSmoothConstraintDomain.JointPeriodization.density V) (x,z)) :
    fderiv ℝ (ActualSmoothConstraintDomain.JointPeriodization.density V) (x,z) (0,dz) =
      fderiv ℝ V (cubeRepresentative x,z) (0,dz) := by
  have ha := hW.hasFDerivAt.hasLineDerivAt ((0:Src),dz)
  have hb := hV.hasFDerivAt.hasLineDerivAt ((0:Src),dz)
  change HasDerivAt (fun t : ℝ =>
    ActualSmoothConstraintDomain.JointPeriodization.density V ((x,z)+t • (0,dz))) _ 0 at ha
  change HasDerivAt (fun t : ℝ => V ((cubeRepresentative x,z)+t • (0,dz))) _ 0 at hb
  have heq : (fun t : ℝ => ActualSmoothConstraintDomain.JointPeriodization.density V
      ((x,z)+t • (0,dz))) =
      (fun t : ℝ => V ((cubeRepresentative x,z)+t • (0,dz))) := by
    funext t
    delta ActualSmoothConstraintDomain.JointPeriodization.density
      ActualSmoothConstraintDomain.JointPeriodization.wrap
    simp (config := {congrConsts := false}) only [Function.comp_apply,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
    have hp : (cubeRepresentative x,z)+t • ((0:Src),dz) =
        (cubeRepresentative x,z+t • dz) := by
      apply Prod.ext
      · change cubeRepresentative x+t • (0:Src) = cubeRepresentative x
        rw [smul_zero,add_zero]
      · rfl
    rw [hp]
  rw [heq] at ha
  exact ha.unique hb

def verticalNativeJet (z : FiniteJet 1) : NativeJet :=
  (txToNative (extractValue z),txToNative.comp (extractDerivative z))

theorem verticalNativeJet_actual (h : F) (x : Src) :
    verticalNativeJet (jetAt 1 h x) = nativeVariationJet h x := by
  rw [nativeVariationJet,postcomp_jet h.val (smooth h) x]
  apply Prod.ext
  · change txToNative (extractValue (jetAt 1 h x)) = txToNative (h.val x)
    rfl
  · change txToNative.comp (extractDerivative (jetAt 1 h x)) = txToNative.comp (fderiv ℝ h.val x)
    congr 1
    apply ContinuousLinearMap.ext
    intro s
    change continuousMultilinearCurryFin1 ℝ Src TX (iteratedFDeriv ℝ 1 h.val x) s = _
    rw [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply]
    rfl

theorem jetDensity_vertical_line (T0 ell : ℝ) (x : Src) (z dz : FiniteJet 1) (t : ℝ) :
    jetDensity T0 ell (x,z+t • dz) = jetDensity T0 ell (x,z)+t • verticalNativeJet dz := by
  apply Prod.ext
  · change reference T0 ell x + txToNative (extractValue (z+t • dz)) =
      (reference T0 ell x + txToNative (extractValue z)) + t • txToNative (extractValue dz)
    rw [map_add,map_smul,map_add,map_smul]
    module
  · change fderiv ℝ (reference T0 ell) x + txToNative.comp (extractDerivative (z+t • dz)) =
      (fderiv ℝ (reference T0 ell) x + txToNative.comp (extractDerivative z)) +
        t • txToNative.comp (extractDerivative dz)
    rw [map_add,map_smul,ContinuousLinearMap.comp_add,ContinuousLinearMap.comp_smul]
    module

theorem jetDensity_vertical_rule (T0 ell : ℝ) (x : Src) (z dz : FiniteJet 1) :
    HasDerivAt (fun t : ℝ => jetDensity T0 ell (x,z+t • dz)) (verticalNativeJet dz) (0:ℝ) := by
  have heq : (fun t : ℝ => jetDensity T0 ell (x,z+t • dz)) =
      (fun t : ℝ => jetDensity T0 ell (x,z)+t • verticalNativeJet dz) := by
    funext t
    exact jetDensity_vertical_line T0 ell x z dz t
  rw [heq]
  simpa (config := {congrConsts := false}) only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (verticalNativeJet dz)).const_add
    (jetDensity T0 ell (x,z))

theorem normal_raw_response (M : ℝ) (hM : 0 < M) (T0 ell : ℝ)
    (N : Src → ℝ) (hN : ContDiff ℝ ∞ N) (u h : F) (x : Src)
    (hx : ActualNativeNormalVariation.Spacelike M hM (actualJet T0 ell u x)) :
    txToNative (responseField 1 (normalDensity M hM T0 ell N) u h x) =
      N x • ActualThreeBracketAlgebra.normalD M hM (actualJet T0 ell u x)
        (nativeVariationJet h x) := by
  let z := jetAt 1 u x
  let dz := jetAt 1 h x
  have hj : ActualNativeNormalVariation.Spacelike M hM (jetDensity T0 ell (x,z)) := by
    simpa (config := {congrConsts := false}) only [z,jetDensity_actual] using hx
  have hn0 : HasFDerivAt (ActualNativeNormalVariation.normal M hM)
      (fderiv ℝ (ActualNativeNormalVariation.normal M hM) (jetDensity T0 ell (x,z)))
      (jetDensity T0 ell (x,z+(0:ℝ) • dz)) := by
    simpa (config := {congrConsts := false}) only [zero_smul,add_zero] using ActualNativeNormalVariation.normal_hasFDerivAt M hM _ hj
  have hn := hn0.comp_hasDerivAt (0:ℝ)
    (jetDensity_vertical_rule T0 ell x z dz)
  have hr := (txToNative.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (HasDerivAt.const_smul (N x) (nativeToTX.hasFDerivAt.comp_hasDerivAt (0:ℝ) hn)))
  have hd := (((normalDensity_smoothAt M hM T0 ell N hN (x,z) hj).differentiableAt
    (by simp (config := {congrConsts := false}))).hasFDerivAt.hasLineDerivAt ((0:Src),dz))
  have hdB := txToNative.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have heq : (fun t : ℝ => txToNative (normalDensity M hM T0 ell N ((x,z)+t • (0,dz)))) =
      (fun t => txToNative (N x • nativeToTX
        (ActualNativeNormalVariation.normal M hM (jetDensity T0 ell (x,z+t • dz))))) := by
    funext t
    have hp : (x,z)+t • ((0:Src),dz) = (x,z+t • dz) := by
      apply Prod.ext
      · change x+t • (0:Src) = x
        rw [smul_zero,add_zero]
      · rfl
    rw [hp]
    rfl
  change HasDerivAt (fun t : ℝ => txToNative
    (normalDensity M hM T0 ell N ((x,z)+t • (0,dz)))) _ 0 at hdB
  rw [heq] at hdB
  have hv := hdB.unique hr
  simpa (config := {congrConsts := false}) only [responseField,ActualThreeBracketAlgebra.normalD,z,dz,jetDensity_actual,
    verticalNativeJet_actual,map_smul,txToNative_nativeToTX] using hv

theorem shift_raw_response (T0 ell : ℝ) (Y : Src → Src) (hY : ContDiff ℝ ∞ Y)
    (u h : F) (x : Src) :
    txToNative (responseField 1 (shiftDensity T0 ell Y) u h x) =
      (nativeVariationJet h x).2 (Y x) := by
  let z := jetAt 1 u x
  let dz := jetAt 1 h x
  have hj := jetDensity_vertical_rule T0 ell x z dz
  have hjs := (ContinuousLinearMap.snd ℝ Native (Src →L[ℝ] Native)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hj
  change HasDerivAt (fun t : ℝ => (jetDensity T0 ell (x,z+t • dz)).2)
    (verticalNativeJet dz).2 (0:ℝ) at hjs
  have hf := HasDerivAt.clm_apply hjs (hasDerivAt_const (0:ℝ) (Y x))
  have hr := txToNative.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (nativeToTX.hasFDerivAt.comp_hasDerivAt (0:ℝ) hf)
  have hd := (((shiftDensity_smooth T0 ell Y hY).differentiable (by simp (config := {congrConsts := false})) (x,z)).hasFDerivAt.hasLineDerivAt
    ((0:Src),dz))
  have hdB := txToNative.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have heq : (fun t : ℝ => txToNative (shiftDensity T0 ell Y ((x,z)+t • (0,dz)))) =
      (fun t => txToNative (nativeToTX ((jetDensity T0 ell (x,z+t • dz)).2 (Y x)))) := by
    funext t
    have hp : (x,z)+t • ((0:Src),dz) = (x,z+t • dz) := by
      apply Prod.ext
      · change x+t • (0:Src) = x
        rw [smul_zero,add_zero]
      · rfl
    rw [hp]
    rfl
  change HasDerivAt (fun t : ℝ => txToNative
    (shiftDensity T0 ell Y ((x,z)+t • (0,dz)))) _ 0 at hdB
  rw [heq] at hdB
  have hv := hdB.unique hr
  simpa (config := {congrConsts := false}) only [responseField,z,dz,verticalNativeJet_actual,txToNative_nativeToTX,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,map_zero,add_zero] using hv

def normalAt (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (u : F)
    (hu : u ∈ ActualSmoothConstraintAdmission.Geometry.spacelikeAdmissible M hM T0 ell)
    (N : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube) : F :=
  normalField M hM T0 ell N hN hNs u
    (ActualSmoothConstraintAdmission.Geometry.normalGenerator_admission M hM T0 ell u hu N hNs)

def betaAt (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (u : F)
    (hu : u ∈ ActualSmoothConstraintAdmission.Geometry.spacelikeAdmissible M hM T0 ell)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) : F :=
  ActualStructureFunction.betaField M hM T0 ell N L hN hL hNs hLs u
    (fun x hx => hx.elim
      (ActualSmoothConstraintAdmission.Geometry.normalGenerator_admission M hM T0 ell u hu N hNs x)
      (ActualSmoothConstraintAdmission.Geometry.normalGenerator_admission M hM T0 ell u hu L hLs x))

theorem normalAt_nativeJet (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (u : F)
    (hu : u ∈ ActualSmoothConstraintAdmission.Geometry.spacelikeAdmissible M hM T0 ell)
    (N : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube)
    (x : Src) (hx : x ∈ closedCube) :
    nativeVariationJet (normalAt M hM T0 ell u hu N hN hNs) x =
      ActualThreeBracketAlgebra.embeddingJet
        (ActualThreeBracketAlgebra.lapseValue M hM (embedding T0 ell u) N) x := by
  let f := rawNormal M hM T0 ell N u
  have hf := rawNormal_smooth M hM T0 ell N hN u
    (ActualSmoothConstraintAdmission.Geometry.normalGenerator_admission M hM T0 ell u hu N hNs)
  have hs : tsupport f ⊆ openCube := (rawNormal_support M hM T0 ell N u).trans hNs
  have hj := periodize_jet_closedCube f hf hs x hx
  have hfun : (fun y => txToNative (f y)) =
      ActualThreeBracketAlgebra.lapseValue M hM (embedding T0 ell u) N := by
    funext y
    change txToNative (N y • nativeToTX (ActualNativeNormalVariation.normal M hM
      (actualJet T0 ell u y))) = N y • ActualNativeNormalVariation.normal M hM
        (ActualThreeBracketAlgebra.embeddingJet (embedding T0 ell u) y)
    rw [map_smul,txToNative_nativeToTX]
    rfl
  change ActualThreeBracketAlgebra.embeddingJet (fun y => txToNative (periodize f y)) x = _
  rw [postcomp_jet (periodize f) (periodize_smooth f hf hs) x]
  have hv : periodize f x = f x := congrArg Prod.fst hj
  have hd : fderiv ℝ (periodize f) x = fderiv ℝ f x := congrArg Prod.snd hj
  rw [hv,hd]
  rw [← postcomp_jet f hf x,hfun]

theorem shiftField_nativeJet (T0 ell : ℝ) (u : F)
    (Y : Src → Src) (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube)
    (x : Src) (hx : x ∈ closedCube) :
    nativeVariationJet (shiftField T0 ell Y hY hYs u) x =
      ActualThreeBracketAlgebra.embeddingJet (ActualThreeBracketAlgebra.shiftValue (embedding T0 ell u) Y) x := by
  let f := rawShift T0 ell Y u
  have hf := rawShift_smooth T0 ell Y hY u
  have hs : tsupport f ⊆ openCube := (rawShift_support T0 ell Y u).trans hYs
  have hj := periodize_jet_closedCube f hf hs x hx
  have hfun : (fun y => txToNative (f y)) =
      ActualThreeBracketAlgebra.shiftValue (embedding T0 ell u) Y := by
    funext y
    change txToNative (nativeToTX ((actualJet T0 ell u y).2 (Y y))) =
      fderiv ℝ (embedding T0 ell u) y (Y y)
    rw [txToNative_nativeToTX]
    rfl
  change ActualThreeBracketAlgebra.embeddingJet (fun y => txToNative (periodize f y)) x = _
  rw [postcomp_jet (periodize f) (periodize_smooth f hf hs) x]
  have hv : periodize f x = f x := congrArg Prod.fst hj
  have hd : fderiv ℝ (periodize f) x = fderiv ℝ f x := congrArg Prod.snd hj
  rw [hv,hd]
  rw [← postcomp_jet f hf x,hfun]

theorem normal_periodic_response (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (u : F)
    (hu : u ∈ ActualSmoothConstraintAdmission.Geometry.spacelikeAdmissible M hM T0 ell)
    (N : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube)
    (h : F) (x : Src) :
    txToNative (responseField 1
      (ActualSmoothConstraintDomain.JointPeriodization.density (normalDensity M hM T0 ell N)) u h x) =
      N (cubeRepresentative x) • ActualThreeBracketAlgebra.normalD M hM
        (actualJet T0 ell u (cubeRepresentative x)) (nativeVariationJet h (cubeRepresentative x)) := by
  have ha := ActualSmoothConstraintAdmission.Geometry.normalGenerator_admission M hM T0 ell u hu N hNs
  have hp := normal_periodic_density M hM T0 ell N hN hNs
  have hw := (hp.2.contDiffAt
    (hp.1.mem_nhds (normal_density_admitted M hM T0 ell N u ha x))).differentiableAt (by simp (config := {congrConsts := false}))
  have hsp := hu ⟨cubeRepresentative x,cubeRepresentative_mem x⟩
  have hj : ActualNativeNormalVariation.Spacelike M hM
      (jetDensity T0 ell (cubeRepresentative x,jetAt 1 u x)) := by
    rw [← ActualSmoothConstraintDomain.JointPeriodization.jetAt_representative 1 u x,jetDensity_actual]
    exact hsp
  have hv := (normalDensity_smoothAt M hM T0 ell N hN _ hj).differentiableAt (by simp (config := {congrConsts := false}))
  unfold responseField
  rw [wrapped_vertical_derivative _ x (jetAt 1 u x) (jetAt 1 h x) hv hw,
    ← ActualSmoothConstraintDomain.JointPeriodization.jetAt_representative 1 u x,
    ← ActualSmoothConstraintDomain.JointPeriodization.jetAt_representative 1 h x]
  exact normal_raw_response M hM T0 ell N hN u h (cubeRepresentative x) hsp

theorem shift_periodic_response (T0 ell : ℝ) (u h : F)
    (Y : Src → Src) (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube) (x : Src) :
    txToNative (responseField 1
      (ActualSmoothConstraintDomain.JointPeriodization.density (shiftDensity T0 ell Y)) u h x) =
      (nativeVariationJet h (cubeRepresentative x)).2 (Y (cubeRepresentative x)) := by
  have hw := (shift_periodic_density T0 ell Y hY hYs).differentiable (by simp (config := {congrConsts := false})) (x,jetAt 1 u x)
  have hv := (shiftDensity_smooth T0 ell Y hY).differentiable (by simp (config := {congrConsts := false})) (cubeRepresentative x,jetAt 1 u x)
  unfold responseField
  rw [wrapped_vertical_derivative _ x (jetAt 1 u x) (jetAt 1 h x) hv hw,
    ← ActualSmoothConstraintDomain.JointPeriodization.jetAt_representative 1 u x,
    ← ActualSmoothConstraintDomain.JointPeriodization.jetAt_representative 1 h x]
  exact shift_raw_response T0 ell Y hY u h (cubeRepresentative x)

theorem normalAt_value (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (u : F)
    (hu : u ∈ ActualSmoothConstraintAdmission.Geometry.spacelikeAdmissible M hM T0 ell)
    (N : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube) (x : Src) :
    txToNative ((normalAt M hM T0 ell u hu N hN hNs).val x) =
      N (cubeRepresentative x) • ActualNativeNormalVariation.normal M hM
        (actualJet T0 ell u (cubeRepresentative x)) := by
  change txToNative (periodize (rawNormal M hM T0 ell N u) x) = _
  delta periodize rawNormal
  simp (config := {congrConsts := false}) only [map_smul,txToNative_nativeToTX]

theorem shiftField_value (T0 ell : ℝ) (u : F)
    (Y : Src → Src) (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube) (x : Src) :
    txToNative ((shiftField T0 ell Y hY hYs u).val x) =
      (actualJet T0 ell u (cubeRepresentative x)).2 (Y (cubeRepresentative x)) := by
  change txToNative (periodize (rawShift T0 ell Y u) x) = _
  delta periodize rawShift
  simp (config := {congrConsts := false}) only [txToNative_nativeToTX]

theorem betaAt_value (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (u : F)
    (hu : u ∈ ActualSmoothConstraintAdmission.Geometry.spacelikeAdmissible M hM T0 ell)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) (x : Src) :
    txToNative ((betaAt M hM T0 ell u hu N L hN hL hNs hLs).val x) =
      (actualJet T0 ell u (cubeRepresentative x)).2
        (ActualThreeBracketAlgebra.beta M hM (actualJet T0 ell u (cubeRepresentative x))
          (N (cubeRepresentative x)) (L (cubeRepresentative x))
          (fderiv ℝ N (cubeRepresentative x)) (fderiv ℝ L (cubeRepresentative x))) := by
  change txToNative (periodize (ActualStructureFunction.rawBetaShift M hM T0 ell N L u) x) = _
  delta periodize ActualStructureFunction.rawBetaShift localField
  simp (config := {congrConsts := false}) only [ActualStructureFunction.betaShiftDensity,
    ActualStructureFunction.betaDensity,jetDensity_actual,txToNative_nativeToTX,
    ActualThreeBracketAlgebra.beta]

def actLapse (N : Src → ℝ) (Y : Src → Src) (x : Src) : ℝ := fderiv ℝ N x (Y x)
def sourceLie (Y Z : Src → Src) (x : Src) : Src := fderiv ℝ Z x (Y x)-fderiv ℝ Y x (Z x)

theorem actLapse_smooth (N : Src → ℝ) (Y : Src → Src)
    (hN : ContDiff ℝ ∞ N) (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (actLapse N Y) :=
  (hN.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).clm_apply hY

theorem actLapse_support (N : Src → ℝ) (Y : Src → Src)
    (hYs : tsupport Y ⊆ openCube) : tsupport (actLapse N Y) ⊆ openCube := by
  apply Subset.trans _ hYs
  apply closure_mono
  intro x hx
  by_contra hy
  have hz : Y x = 0 := by simpa (config := {congrConsts := false}) only [Function.mem_support,not_not] using hy
  exact hx (by simp (config := {congrConsts := false}) only [actLapse,hz,map_zero])

theorem sourceLie_smooth (Y Z : Src → Src) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) : ContDiff ℝ ∞ (sourceLie Y Z) :=
  ((hZ.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).clm_apply hY).sub ((hY.fderiv_right (m := ∞) (by simp (config := {congrConsts := false}))).clm_apply hZ)

theorem sourceLie_support (Y Z : Src → Src)
    (hYs : tsupport Y ⊆ openCube) (hZs : tsupport Z ⊆ openCube) :
    tsupport (sourceLie Y Z) ⊆ openCube := by
  have hs : tsupport (sourceLie Y Z) ⊆ tsupport Y ∪ tsupport Z := by
    apply closure_minimal
    · intro x hx
      by_contra hn
      have hy : Y x = 0 := by
        by_contra hne
        exact hn (Or.inl (subset_closure hne))
      have hz : Z x = 0 := by
        by_contra hne
        exact hn (Or.inr (subset_closure hne))
      exact hx (by simp (config := {congrConsts := false}) only [sourceLie,hy,hz,map_zero,sub_self])
    · exact (isClosed_tsupport Y).union (isClosed_tsupport Z)
  intro x hx
  exact (hs hx).elim (fun h => hYs h) (fun h => hZs h)

/-- Actual NN response on the SAME full periodic F. The only geometric
input used is P6570's DERIVED actual_normal_normal theorem. -/
theorem actual_NN_response (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (u : F)
    (hu : u ∈ ActualSmoothConstraintAdmission.Geometry.spacelikeAdmissible M hM T0 ell)
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) (x : Src) :
    responseField 1 (ActualSmoothConstraintDomain.JointPeriodization.density (normalDensity M hM T0 ell L)) u
        (normalAt M hM T0 ell u hu N hN hNs) x -
      responseField 1 (ActualSmoothConstraintDomain.JointPeriodization.density (normalDensity M hM T0 ell N)) u
        (normalAt M hM T0 ell u hu L hL hLs) x =
      -(betaAt M hM T0 ell u hu N L hN hL hNs hLs).val x := by
  apply native_injective
  rw [map_sub,map_neg,normal_periodic_response M hM T0 ell u hu L hL hLs,
    normal_periodic_response M hM T0 ell u hu N hN hNs,betaAt_value]
  rw [normalAt_nativeJet M hM T0 ell u hu N hN hNs _ (cubeRepresentative_mem x),
    normalAt_nativeJet M hM T0 ell u hu L hL hLs _ (cubeRepresentative_mem x)]
  exact ActualThreeBracketAlgebra.actual_normal_normal M hM (embedding T0 ell u)
    (embedding_smooth T0 ell u) N L hN hL (cubeRepresentative x)
      (hu ⟨cubeRepresentative x,cubeRepresentative_mem x⟩)

/-- Actual source-right-action YN response; it is negative before the
operator definition D_Y=-T_GY. No HDA input is supplied by the caller. -/
theorem actual_YN_response (M : ℝ) (hM : 0 < M) (T0 ell : ℝ) (u : F)
    (hu : u ∈ ActualSmoothConstraintAdmission.Geometry.spacelikeAdmissible M hM T0 ell)
    (Y : Src → Src) (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube)
    (N : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube) (x : Src) :
    responseField 1 (ActualSmoothConstraintDomain.JointPeriodization.density (normalDensity M hM T0 ell N)) u
        (shiftField T0 ell Y hY hYs u) x -
      responseField 1 (ActualSmoothConstraintDomain.JointPeriodization.density (shiftDensity T0 ell Y)) u
        (normalAt M hM T0 ell u hu N hN hNs) x =
      -(normalAt M hM T0 ell u hu (actLapse N Y) (actLapse_smooth N Y hN hY)
        (actLapse_support N Y hYs)).val x := by
  apply native_injective
  rw [map_sub,map_neg,normal_periodic_response M hM T0 ell u hu N hN hNs,
    shift_periodic_response T0 ell u _ Y hY hYs,normalAt_value]
  rw [shiftField_nativeJet T0 ell u Y hY hYs _ (cubeRepresentative_mem x),
    normalAt_nativeJet M hM T0 ell u hu N hN hNs _ (cubeRepresentative_mem x)]
  simpa (config := {congrConsts := false}) only [actLapse,neg_smul] using ActualThreeBracketAlgebra.actual_shift_normal M hM
    (embedding T0 ell u) (embedding_smooth T0 ell u) Y hY N hN (cubeRepresentative x)
      (hu ⟨cubeRepresentative x,cubeRepresentative_mem x⟩)

theorem actual_YZ_response (T0 ell : ℝ) (u : F)
    (Y Z : Src → Src) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ openCube) (hZs : tsupport Z ⊆ openCube) (x : Src) :
    responseField 1 (ActualSmoothConstraintDomain.JointPeriodization.density (shiftDensity T0 ell Z)) u
        (shiftField T0 ell Y hY hYs u) x -
      responseField 1 (ActualSmoothConstraintDomain.JointPeriodization.density (shiftDensity T0 ell Y)) u
        (shiftField T0 ell Z hZ hZs u) x =
      -(shiftField T0 ell (sourceLie Y Z) (sourceLie_smooth Y Z hY hZ)
        (sourceLie_support Y Z hYs hZs) u).val x := by
  apply native_injective
  rw [map_sub,map_neg,shift_periodic_response T0 ell u _ Z hZ hZs,
    shift_periodic_response T0 ell u _ Y hY hYs,shiftField_value]
  rw [shiftField_nativeJet T0 ell u Y hY hYs _ (cubeRepresentative_mem x),
    shiftField_nativeJet T0 ell u Z hZ hZs _ (cubeRepresentative_mem x)]
  simpa (config := {congrConsts := false}) only [sourceLie] using ActualThreeBracketAlgebra.actual_shift_shift
    (embedding T0 ell u) (embedding_smooth T0 ell u) Y Z hY hZ (cubeRepresentative x)

section OriginalBrickOperators
open ActualSmoothConstraintDomain.Brick
open ActualSmoothConstraintDomain.NullQuotient
open ActualExpressionBracketReturn.CoefficientReturn

variable {T0 ell epsilon : ℝ} (c : Cutoff T0 ell) (hepsilon : 0 < epsilon)

def negGenerator (X : Generator c hepsilon) : Generator c hepsilon where
  order := X.order
  density q := -X.density q
  locus := X.locus
  open_locus := X.open_locus
  smooth_density := X.smooth_density.neg
  admitted := X.admitted
  field a := -X.field a
  field_eq a := by
    funext x
    change -(X.field a).val x = -X.density (x,jetAt X.order (S c modes hepsilon a) x)
    rw [congrFun (X.field_eq a) x]
    rfl

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

theorem operator_negGenerator (X : Generator c hepsilon) :
    operator c hepsilon V (WeightedGenerator.single c hepsilon (negGenerator c hepsilon X)) =
      -operator c hepsilon V (WeightedGenerator.single c hepsilon X) := by
  simp (config := {congrConsts := false}) only [single_operator_eq_local]
  apply LinearMap.ext
  intro q
  obtain ⟨s,rfl⟩ := (nullSubmodule c hepsilon V).mkQ_surjective q
  simp (config := {congrConsts := false}) only [LinearMap.neg_apply,localOperator_mkQ]
  rw [← map_neg]
  apply mkQ_eq_of_values c hepsilon V
  intro a
  rw [(negGenerator c hepsilon X).toLocalGenerator.derived_value c hepsilon V s a
      ((negGenerator c hepsilon X).field a) ((negGenerator c hepsilon X).field_eq a)]
  rw [show value c hepsilon V
      (-X.toLocalGenerator.deriveCoefficients c hepsilon V s) (S c modes hepsilon a) =
      -value c hepsilon V (X.toLocalGenerator.deriveCoefficients c hepsilon V s)
        (S c modes hepsilon a) by
    simp (config := {congrConsts := false}) only [← continuousEvaluation_apply,map_neg,ContinuousMap.neg_apply]]
  rw [X.toLocalGenerator.derived_value c hepsilon V s a (X.field a) (X.field_eq a)]
  exact map_neg (differential c hepsilon V s a) (X.field a)

def opBracket {D : Type*} [AddCommGroup D] [Module ℂ D]
    (A B : D →ₗ[ℂ] D) : D →ₗ[ℂ] D := A.comp B-B.comp A

theorem opBracket_neg_left {D : Type*} [AddCommGroup D] [Module ℂ D]
    (A B : D →ₗ[ℂ] D) : opBracket (-A) B = -opBracket A B := by
  ext d
  simp (config := {congrConsts := false}) only [opBracket,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.neg_apply,map_neg]
  abel

theorem opBracket_neg_both {D : Type*} [AddCommGroup D] [Module ℂ D]
    (A B : D →ₗ[ℂ] D) : opBracket (-A) (-B) = opBracket A B := by
  ext d
  simp (config := {congrConsts := false}) only [opBracket,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.neg_apply,map_neg,neg_neg]

variable (M : ℝ) (hM : 0 < M) (pole : C2GlobalSphere.Sphere)
    (z : D3CountingMatter.Parameter) (hz : D3CountingMatter.chart z)
    (hT : T0^2 < 1) (hell : 0 < ell)

local notation "η" => ActualSmoothConstraintAdmission.Common.epsilon c M hM pole z hz hT hell
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell

def normalG (N : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube) : Generator c hη :=
  ActualSmoothConstraintAdmission.Common.commonNormalGenerator c M hM pole z hz hT hell N hN hNs

def shiftG (Y : Src → Src) (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube) : Generator c hη :=
  shiftGenerator c hη Y hY hYs

def betaG (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) : Generator c hη :=
  ActualStructureFunction.commonBetaGenerator c M hM pole z hz hT hell N L hN hL hNs hLs

def H (N : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube) :
    Q c hη V →ₗ[ℂ] Q c hη V :=
  operator c hη V (WeightedGenerator.single c hη (normalG c M hM pole z hz hT hell N hN hNs))

def D (Y : Src → Src) (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube) :
    Q c hη V →ₗ[ℂ] Q c hη V :=
  -operator c hη V (WeightedGenerator.single c hη (shiftG c M hM pole z hz hT hell Y hY hYs))

def D_beta (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) :
    Q c hη V →ₗ[ℂ] Q c hη V :=
  -operator c hη V (WeightedGenerator.single c hη (betaG c M hM pole z hz hT hell N L hN hL hNs hLs))

/-- FINAL original-brick NN operator consumer, without an HDA/response
field. The actual periodic response is proved above from P6570 geometry. -/
theorem original_NN (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) :
    opBracket (H c V M hM pole z hz hT hell N hN hNs)
      (H c V M hM pole z hz hT hell L hL hLs) =
      D_beta c V M hM pole z hz hT hell N L hN hL hNs hLs := by
  let X := normalG c M hM pole z hz hT hell N hN hNs
  let Y := normalG c M hM pole z hz hT hell L hL hLs
  let B := betaG c M hM pole z hz hT hell N L hN hL hNs hLs
  have hb : ∀ (a : A c (epsilon := η)) (x : Src),
      responseField Y.order Y.density (S c modes hη a) (X.field a) x -
        responseField X.order X.density (S c modes hη a) (Y.field a) x =
          ((negGenerator c hη B).field a).val x := by
    intro a x
    exact actual_NN_response M hM T0 ell (S c modes hη a)
      (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a).1
        N L hN hL hNs hLs x
  have hr := operator_commutator c hη V X Y (negGenerator c hη B) hb
  rw [operator_negGenerator] at hr
  exact hr

/-- FINAL original supported-alphabet shift/normal consumer. -/
theorem original_YN (Y : Src → Src) (hY : ContDiff ℝ ∞ Y) (hYs : tsupport Y ⊆ openCube)
    (N : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hNs : tsupport N ⊆ openCube) :
    opBracket (D c V M hM pole z hz hT hell Y hY hYs)
      (H c V M hM pole z hz hT hell N hN hNs) =
      H c V M hM pole z hz hT hell (actLapse N Y) (actLapse_smooth N Y hN hY)
        (actLapse_support N Y hYs) := by
  let X := shiftG c M hM pole z hz hT hell Y hY hYs
  let Z := normalG c M hM pole z hz hT hell N hN hNs
  let B := normalG c M hM pole z hz hT hell (actLapse N Y) (actLapse_smooth N Y hN hY)
    (actLapse_support N Y hYs)
  have hb : ∀ (a : A c (epsilon := η)) (x : Src),
      responseField Z.order Z.density (S c modes hη a) (X.field a) x -
        responseField X.order X.density (S c modes hη a) (Z.field a) x =
          ((negGenerator c hη B).field a).val x := by
    intro a x
    exact actual_YN_response M hM T0 ell (S c modes hη a)
      (ActualSmoothConstraintAdmission.Common.chosenBrick_mem c M hM pole z hz hT hell a).1
        Y hY hYs N hN hNs x
  have hr := operator_commutator c hη V X Z (negGenerator c hη B) hb
  rw [operator_negGenerator] at hr
  change opBracket (-operator c hη V (WeightedGenerator.single c hη X))
      (operator c hη V (WeightedGenerator.single c hη Z)) = _
  change opBracket (operator c hη V (WeightedGenerator.single c hη X))
    (operator c hη V (WeightedGenerator.single c hη Z)) = _ at hr
  rw [opBracket_neg_left,hr,neg_neg]
  rfl

/-- FINAL original supported-alphabet shift/shift consumer. -/
theorem original_YZ (Y Z : Src → Src) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ openCube) (hZs : tsupport Z ⊆ openCube) :
    opBracket (D c V M hM pole z hz hT hell Y hY hYs)
      (D c V M hM pole z hz hT hell Z hZ hZs) =
      D c V M hM pole z hz hT hell (sourceLie Y Z) (sourceLie_smooth Y Z hY hZ)
        (sourceLie_support Y Z hYs hZs) := by
  let X := shiftG c M hM pole z hz hT hell Y hY hYs
  let T := shiftG c M hM pole z hz hT hell Z hZ hZs
  let B := shiftG c M hM pole z hz hT hell (sourceLie Y Z) (sourceLie_smooth Y Z hY hZ)
    (sourceLie_support Y Z hYs hZs)
  have hb : ∀ (a : A c (epsilon := η)) (x : Src),
      responseField T.order T.density (S c modes hη a) (X.field a) x -
        responseField X.order X.density (S c modes hη a) (T.field a) x =
          ((negGenerator c hη B).field a).val x := by
    intro a x
    exact actual_YZ_response T0 ell (S c modes hη a) Y Z hY hZ hYs hZs x
  have hr := operator_commutator c hη V X T (negGenerator c hη B) hb
  rw [operator_negGenerator] at hr
  change opBracket (-operator c hη V (WeightedGenerator.single c hη X))
      (-operator c hη V (WeightedGenerator.single c hη T)) = _
  change opBracket (operator c hη V (WeightedGenerator.single c hη X))
    (operator c hη V (WeightedGenerator.single c hη T)) = _ at hr
  rw [opBracket_neg_both,hr]
  rfl

def onDomain (A : Q c hη V →ₗ[ℂ] Q c hη V) :
    actualDomain c hη V →ₗ[ℂ] actualDomain c hη V :=
  (quotientToActualDomain c hη V).toLinearMap.comp
    (A.comp (quotientToActualDomain c hη V).symm.toLinearMap)

theorem onDomain_bracket (A B : Q c hη V →ₗ[ℂ] Q c hη V) :
    onDomain c V M hM pole z hz hT hell (opBracket A B) =
      opBracket (onDomain c V M hM pole z hz hT hell A)
        (onDomain c V M hM pole z hz hT hell B) := by
  apply LinearMap.ext
  intro d
  simp (config := {congrConsts := false}) only [onDomain,opBracket,LinearMap.comp_apply,LinearMap.sub_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,map_sub]

/-- Literal agreement with the ACCEPTED one-word common-domain operator.
No new domain/invariance/representative-independence assumption. -/
theorem onDomain_single (X : Generator c hη) (d : actualDomain c hη V) :
    onDomain c V M hM pole z hz hT hell
      (operator c hη V (WeightedGenerator.single c hη X)) d =
      actualDomainWord c hη V [WeightedGenerator.single c hη X] d := rfl
end OriginalBrickOperators

section WholeOriginalNativeK
open ActualSmoothConstraintDomain.NullQuotient
variable {T0 ell : ℝ} (c : Cutoff T0 ell) (M : ℝ) (hM : 0 < M)
    (pole : C2GlobalSphere.Sphere) (z : D3CountingMatter.Parameter)
    (hz : D3CountingMatter.chart z) (hT : T0^2 < 1) (hell : 0 < ell)

/- Identical inherited data to the accepted NativeReturn specialization;
these are not new user assumptions or a smaller native carrier. -/
private abbrev nativeNormedGroup : NormedAddCommGroup (C2D3CompletedFieldReturn.K M hM) := inferInstance
attribute [local instance] nativeNormedGroup
private abbrev nativeComplexSpace : NormedSpace ℂ (C2D3CompletedFieldReturn.K M hM) := inferInstance
attribute [local instance] nativeComplexSpace
private abbrev nativeComplete : CompleteSpace (C2D3CompletedFieldReturn.K M hM) := inferInstance
attribute [local instance] nativeComplete

local notation "K₀" => C2D3CompletedFieldReturn.K M hM
local notation "hη" => ActualSmoothConstraintAdmission.Common.epsilon_pos c M hM pole z hz hT hell

/-- FINAL original whole-K/common-domain all-three consumer. Only original
primitive geometry/source chart and the complete supported smearing alphabet
remain. There is NO extra HDA, response, derivative, density or invariance
field. All terms live on the same accepted original-K Bochner-L2 domain.
W-conjugation/physical comparison and spectral rates remain ROOT's scope. -/
theorem original_native_domain_three_brackets
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube)
    (Y Z : Src → Src) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z)
    (hYs : tsupport Y ⊆ openCube) (hZs : tsupport Z ⊆ openCube) :
    opBracket
      (onDomain c K₀ M hM pole z hz hT hell (H c K₀ M hM pole z hz hT hell N hN hNs))
      (onDomain c K₀ M hM pole z hz hT hell (H c K₀ M hM pole z hz hT hell L hL hLs)) =
      onDomain c K₀ M hM pole z hz hT hell (D_beta c K₀ M hM pole z hz hT hell N L hN hL hNs hLs) ∧
    opBracket
      (onDomain c K₀ M hM pole z hz hT hell (D c K₀ M hM pole z hz hT hell Y hY hYs))
      (onDomain c K₀ M hM pole z hz hT hell (H c K₀ M hM pole z hz hT hell N hN hNs)) =
      onDomain c K₀ M hM pole z hz hT hell
        (H c K₀ M hM pole z hz hT hell (actLapse N Y) (actLapse_smooth N Y hN hY)
          (actLapse_support N Y hYs)) ∧
    opBracket
      (onDomain c K₀ M hM pole z hz hT hell (D c K₀ M hM pole z hz hT hell Y hY hYs))
      (onDomain c K₀ M hM pole z hz hT hell (D c K₀ M hM pole z hz hT hell Z hZ hZs)) =
      onDomain c K₀ M hM pole z hz hT hell
        (D c K₀ M hM pole z hz hT hell (sourceLie Y Z) (sourceLie_smooth Y Z hY hZ)
          (sourceLie_support Y Z hYs hZs)) := by
  have hNN := congrArg (onDomain c K₀ M hM pole z hz hT hell)
    (original_NN c K₀ M hM pole z hz hT hell N L hN hL hNs hLs)
  have hYN := congrArg (onDomain c K₀ M hM pole z hz hT hell)
    (original_YN c K₀ M hM pole z hz hT hell Y hY hYs N hN hNs)
  have hYZ := congrArg (onDomain c K₀ M hM pole z hz hT hell)
    (original_YZ c K₀ M hM pole z hz hT hell Y Z hY hZ hYs hZs)
  rw [onDomain_bracket] at hNN hYN hYZ
  exact ⟨hNN,hYN,hYZ⟩

/-- Jacobi including the VARIABLE structure-function generator itself.
All products are already well-defined common-domain endomorphisms; this
consumes P6570's exact algebra rather than adding a fresh review/word proof. -/
theorem original_native_domain_beta_jacobi
    (N L : Src → ℝ) (hN : ContDiff ℝ ∞ N) (hL : ContDiff ℝ ∞ L)
    (hNs : tsupport N ⊆ openCube) (hLs : tsupport L ⊆ openCube) :
    let A := onDomain c K₀ M hM pole z hz hT hell (H c K₀ M hM pole z hz hT hell N hN hNs)
    let B := onDomain c K₀ M hM pole z hz hT hell (H c K₀ M hM pole z hz hT hell L hL hLs)
    let C := onDomain c K₀ M hM pole z hz hT hell
      (D_beta c K₀ M hM pole z hz hT hell N L hN hL hNs hLs)
    opBracket A (opBracket B C) + opBracket B (opBracket C A) + opBracket C (opBracket A B) = 0 := by
  exact ActualThreeBracketReturn.endomorphism_jacobi _ _ _
end WholeOriginalNativeK

end SixBirdsQGGR.Continuum.ActualConstraintBrackets.ActualPeriodicBracketReturn
end
