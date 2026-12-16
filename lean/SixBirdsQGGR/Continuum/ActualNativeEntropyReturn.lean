import SixBirdsQGGR.Continuum.ActualMasslessWickForm
import SixBirdsQGGR.D3CountingMatter.ConstructedFiniteReturn
import SixBirdsQGGR.Entropy.DiagonalCalculus
import SixBirdsQGGR.Entropy.Klein
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
P6703 SOURCE ONLY. No compiler, axiom audit or original proof credit.

The independent law is on arbitrary finite positive probability alphabets and
positive normalized functionals on a compact parameter space. The signed first
variation is constructed below from the ORIGINAL P6648 stateFock and an actual
bounded self-adjoint operator, by CFC. It is not a derivative-of-an-inequality
argument. The finite output dimension occurs nowhere in the final functional
estimate. The original parent is not made classical: only its earned material
partial trace is diagonal.

The actual controlled-unitary/whole-spatial-partial-trace identity of P6609 has
not yet been represented in Lean. See DERIVATION.md for the exact surviving
edge. No record below assumes that identification or an entropy target.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Filter Topology Set
open scoped BigOperators Matrix ComplexOrder InnerProductSpace

namespace SixBirdsQGGR.Continuum.P6703

local instance localDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α
open scoped ContinuousFunctionalCalculus

section FiniteLaw
variable {I J X : Type*} [Fintype I] [Fintype J]
  [TopologicalSpace X] [CompactSpace X]

def entropy (p : I → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)
def kl (p q : I → ℝ) : ℝ := ∑ i, p i * (Real.log (p i)-Real.log (q i))

def entropyFunction (p : I → C(X,ℝ)) : C(X,ℝ) :=
  ⟨fun x => entropy (fun i => p i x), by
    unfold entropy
    fun_prop⟩

/-- This continuous expression equals the coordinatewise relative entropy;
its construction needs no moving eigenbasis or matrix logarithm derivative. -/
def klFunction (p : I → C(X,ℝ)) (r : I → ℝ) : C(X,ℝ) :=
  -entropyFunction p - ∑ i, Real.log (r i) • p i

theorem klFunction_apply (p : I → C(X,ℝ)) (r : I → ℝ) (x : X) :
    klFunction p r x = kl (fun i => p i x) r := by
  simp only [klFunction, ContinuousMap.sub_apply, ContinuousMap.neg_apply,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  change -(∑ i, Real.negMulLog (p i x)) - ∑ i, Real.log (r i) * p i x =
    ∑ i, p i x * (Real.log (p i x) - Real.log (r i))
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Real.negMulLog]
  ring

theorem kl_nonneg (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 < q i) (hnp : ∑ i,p i=1) (hnq : ∑ i,q i=1) :
    0 ≤ kl p q := by
  have h (i : I) : p i-q i ≤ p i*(Real.log (p i)-Real.log (q i)) := by
    have h := EntropyVariation.mul_log_support (hp i) (hq i)
    nlinarith
  have hs := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I)) => h i)
  simpa only [Finset.sum_sub_distrib, hnp, hnq, sub_self, kl] using hs

theorem kl_le_chiSquare (p q : I → ℝ) (hp : ∀ i,0<p i)
    (hq : ∀ i,0<q i) (hnp : ∑ i,p i=1) (hnq : ∑ i,q i=1) :
    kl p q ≤ ∑ i,(p i-q i)^2/q i := by
  have h (i : I) :
      p i*(Real.log (p i)-Real.log (q i)) ≤
        (p i-q i)^2/q i+(p i-q i) := by
    have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hp i) (hq i))) (hp i).le
    rw [Real.log_div (hp i).ne' (hq i).ne'] at hh
    have he : p i*(p i/q i-1)=(p i-q i)^2/q i+(p i-q i) := by
      field_simp [(hq i).ne']
      <;> ring
    exact hh.trans_eq he
  have hs := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I)) => h i)
  simpa only [kl, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hnp, hnq, sub_self, add_zero] using hs

/-- Tensor additivity with the full finite alphabet retained. -/
theorem kl_product (p q : I → ℝ) (r s : J → ℝ)
    (hp : ∀ i,0<p i) (hq : ∀ i,0<q i)
    (hr : ∀ j,0<r j) (hs : ∀ j,0<s j)
    (hnp : ∑ i,p i=1) (hnr : ∑ j,r j=1) :
    kl (fun u : I×J => p u.1*r u.2)
      (fun u : I×J => q u.1*s u.2) = kl p q+kl r s := by
  unfold kl
  simp_rw [Real.log_mul (hp _).ne' (hr _).ne',
    Real.log_mul (hq _).ne' (hs _).ne']
  simp only [Fintype.sum_prod_type]
  have he (i : I) (j : J) :
      p i*r j*(Real.log (p i)+Real.log (r j)-
        (Real.log (q i)+Real.log (s j))) =
      r j*(p i*(Real.log (p i)-Real.log (q i)))+
        p i*(r j*(Real.log (r j)-Real.log (s j))) := by ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hnp, hnr, one_mul]

def Positive (E : C(X,ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ f, (∀ x,0≤f x) → 0≤E f

theorem functional_mono (E : C(X,ℝ) →ₗ[ℝ] ℝ) (hE : Positive E)
    (f g : C(X,ℝ)) (h : ∀ x,f x≤g x) : E f≤E g := by
  have hh := hE (g-f) (by intro x; exact sub_nonneg.mpr (h x))
  rw [map_sub] at hh
  linarith

theorem functional_const (E : C(X,ℝ) →ₗ[ℝ] ℝ) (h1 : E 1=1) (c : ℝ) :
    E (ContinuousMap.const X c)=c := by
  have he : ContinuousMap.const X c=c • (1 : C(X,ℝ)) := by ext; simp
  rw [he,map_smul,h1,smul_eq_mul,mul_one]

def logFunction (f : C(X,ℝ)) (hf : ∀ x,0<f x) : C(X,ℝ) :=
  ⟨fun x => Real.log (f x), f.continuous.log (fun x => (hf x).ne')⟩

/-- Jensen for log is earned from its scalar supporting line and positivity
of the ORIGINAL expectation, rather than assumed as a spectral-mixture field. -/
theorem functional_log_jensen (E : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hE : Positive E) (h1 : E 1=1) (f : C(X,ℝ))
    (hf : ∀ x,0<f x) (hEf : 0<E f) :
    E (logFunction f hf) ≤ Real.log (E f) := by
  have hpoint (x : X) : Real.log (f x) ≤
      Real.log (E f)+(f x/E f-1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hf x) hEf)
    rw [Real.log_div (hf x).ne' hEf.ne'] at h
    linarith
  let g : C(X,ℝ) := ContinuousMap.const X (Real.log (E f)-1)+(E f)⁻¹ • f
  have hh := functional_mono E hE (logFunction f hf) g (by
    intro x
    change Real.log (f x) ≤ Real.log (E f)-1+(E f)⁻¹*f x
    simpa only [div_eq_mul_inv,mul_comm,sub_eq_add_neg,add_assoc,
      add_left_comm,add_comm] using hpoint x)
  have hg : E g=Real.log (E f) := by
    simp only [g,map_add,map_smul,smul_eq_mul,
      functional_const E h1,inv_mul_cancel₀ hEf.ne']
    ring
  exact hh.trans_eq hg

theorem functional_lower (E : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hE : Positive E) (h1 : E 1=1) (f : C(X,ℝ))
    (a : ℝ) (ha : ∀ x,a≤f x) : a≤E f := by
  have hh := functional_mono E hE (ContinuousMap.const X a) f ha
  simpa only [functional_const E h1] using hh

/-- Pointwise pairwise relative-entropy control returns to the actual mixture.
B is a single scalar bound, independent of the finite output dimension. -/
theorem kl_to_mixture_bound (E : C(X,ℝ) →ₗ[ℝ] ℝ)
    (hE : Positive E) (h1 : E 1=1) (p : I → C(X,ℝ))
    (hp : ∀ i x,0<p i x) (hn : ∀ x,∑ i,p i x=1)
    (hr : ∀ i,0<E (p i)) (B : ℝ)
    (hpair : ∀ x y,kl (fun i => p i x) (fun i => p i y)≤B) :
    ∀ x,0≤klFunction p (fun i => E (p i)) x ∧
      klFunction p (fun i => E (p i)) x≤B := by
  intro x
  have hnr : ∑ i,E (p i)=1 := by
    rw [← map_sum]
    have he : ∑ i,p i=(1 : C(X,ℝ)) := by ext y; simpa using hn y
    rw [he,h1]
  refine ⟨?_,?_⟩
  · rw [klFunction_apply]
    exact kl_nonneg _ _ (fun i => (hp i x).le) hr (hn x) hnr
  let cross : C(X,ℝ) :=
    ContinuousMap.const X (-entropy (fun i => p i x))-
      ∑ i,p i x • logFunction (p i) (hp i)
  have hcross (y : X) : cross y=kl (fun i => p i x) (fun i => p i y) := by
    simp only [cross, ContinuousMap.sub_apply, ContinuousMap.const_apply,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    change -(∑ i, Real.negMulLog (p i x)) - ∑ i, p i x * Real.log (p i y) =
      ∑ i, p i x * (Real.log (p i x) - Real.log (p i y))
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Real.negMulLog]
    ring
  have hupper : E cross≤B := by
    have h := functional_mono E hE cross (ContinuousMap.const X B)
      (by intro y; simpa only [hcross] using hpair x y)
    simpa only [functional_const E h1] using h
  have hj (i : I) := functional_log_jensen E hE h1 (p i) (hp i) (hr i)
  have hsum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I)) =>
    mul_le_mul_of_nonneg_left (hj i) (hp i x).le)
  have hecross : E cross = -entropy (fun i => p i x)-
      ∑ i,p i x*E (logFunction (p i) (hp i)) := by
    simp only [cross,map_sub,map_sum,map_smul,smul_eq_mul,functional_const E h1]
  have hekl : klFunction p (fun i => E (p i)) x =
      -entropy (fun i => p i x)-∑ i,p i x*Real.log (E (p i)) := by
    simp only [klFunction,ContinuousMap.sub_apply,ContinuousMap.neg_apply,
      entropyFunction,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hekl]
  rw [hecross] at hupper
  linarith

def mixtureMatrix (E : C(X,ℝ) →ₗ[ℝ] ℝ) (p : I → C(X,ℝ)) : CMatrix I I :=
  Matrix.diagonal (fun i => (E (p i) : ℂ))

def holevo (E : C(X,ℝ) →ₗ[ℝ] ℝ) (p : I → C(X,ℝ)) : ℝ :=
  vonNeumannEntropy (mixtureMatrix E p)-E (entropyFunction p)

theorem holevo_identity (E : C(X,ℝ) →ₗ[ℝ] ℝ) (p : I → C(X,ℝ)) :
    holevo E p = E (klFunction p (fun i => E (p i))) := by
  classical
  simp only [holevo,mixtureMatrix,diagonal_entropy_sum,klFunction,
    map_sub,map_neg,map_sum,map_smul,smul_eq_mul,Real.negMulLog]
  simp_rw [neg_mul]
  rw [Finset.sum_neg_distrib]
  have he : (∑ i,Real.log (E (p i))*E (p i))=
      ∑ i,E (p i)*Real.log (E (p i)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  ring

/-- The independent structural derivative identity. A normalized expectation
curve and its independently proved signed derivative are the ONLY inputs;
there is no entropy-bound derivative assumption. -/
theorem holevo_hasDerivAt (E : ℝ → C(X,ℝ) →ₗ[ℝ] ℝ)
    (T : C(X,ℝ) →ₗ[ℝ] ℝ) (p : I → C(X,ℝ))
    (hderiv : ∀ f,HasDerivAt (fun e => E e f) (T f) 0)
    (h1 : ∀ e,E e 1=1) (hn : ∑ i,p i=1)
    (hr : ∀ i,0<E 0 (p i)) :
    HasDerivAt (fun e => holevo (E e) p)
      (T (klFunction p (fun i => E 0 (p i)))) 0 := by
  classical
  have hs := diagonal_entropy_hasDerivAt
    (fun e i => E e (p i)) (fun i => T (p i)) 0
    (fun i => hderiv (p i)) (fun i => (hr i).ne')
    (Filter.Eventually.of_forall (fun e => by rw [← map_sum,hn,h1]))
  have hd := hs.sub (hderiv (entropyFunction p))
  have he : -(∑ i,T (p i)*Real.log (E 0 (p i)))-T (entropyFunction p)=
      T (klFunction p (fun i => E 0 (p i))) := by
    simp only [klFunction,map_sub,map_neg,map_sum,map_smul,smul_eq_mul]
    have hc : (∑ i,Real.log (E 0 (p i))*T (p i))=
        ∑ i,T (p i)*Real.log (E 0 (p i)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hc]
    ring
  simpa only [holevo,mixtureMatrix,he] using hd

/-- Universal dimension-independent zero/first-jet Holevo estimate. The
pairwise hypothesis is a static law subsequently earned from original D3
probabilities; it is not the entropy or derivative target. -/
theorem universal_holevo_jet_bound (E : ℝ → C(X,ℝ) →ₗ[ℝ] ℝ)
    (T : C(X,ℝ) →ₗ[ℝ] ℝ) (p : I → C(X,ℝ))
    (hE : Positive (E 0)) (h1 : ∀ e,E e 1=1)
    (hp : ∀ i x,0<p i x) (hn : ∑ i,p i=1)
    (hr : ∀ i,0<E 0 (p i))
    (hderiv : ∀ f,HasDerivAt (fun e => E e f) (T f) 0)
    (hT : ∀ f,|T f|≤2*‖f‖) (B : ℝ) (hB : 0≤B)
    (hpair : ∀ x y,kl (fun i => p i x) (fun i => p i y)≤B) :
    0≤holevo (E 0) p ∧ holevo (E 0) p≤B ∧
      HasDerivAt (fun e => holevo (E e) p)
        (T (klFunction p (fun i => E 0 (p i)))) 0 ∧
      |T (klFunction p (fun i => E 0 (p i)))|≤2*B := by
  have hnp (x : X) : ∑ i,p i x=1 := by
    have hh := congrArg (fun f : C(X,ℝ) => f x) hn
    simpa only [ContinuousMap.sum_apply,ContinuousMap.one_apply] using hh
  have hb := kl_to_mixture_bound (E 0) hE (h1 0) p hp hnp hr B hpair
  have hv0 := hE _ (fun x => (hb x).1)
  have hvB := functional_mono (E 0) hE
    (klFunction p (fun i => E 0 (p i))) (ContinuousMap.const X B)
    (fun x => (hb x).2)
  have hnorm : ‖klFunction p (fun i => E 0 (p i))‖≤B := by
    apply (ContinuousMap.norm_le _ hB).mpr
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2
  refine ⟨?_,?_,holevo_hasDerivAt E T p hderiv h1 hn hr,?_⟩
  · simpa only [holevo_identity] using hv0
  · simpa only [holevo_identity,functional_const (E 0) (h1 0)] using hvB
  · exact (hT _).trans (mul_le_mul_of_nonneg_left hnorm (by norm_num))
end FiniteLaw

section ActualFock
open SixBirdsQGGR.Literature
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors

abbrev Fock := SymmetricFock
abbrev Observable := Fock →L[ℂ] Fock

private def realPairReadout {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (u v : H) : (H →L[ℂ] H) →ₗ[ℝ] ℝ :=
  (Complex.reCLM.comp
    (((innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)).restrictScalars ℝ)).toLinearMap

private theorem realPairReadout_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    (u v : H) (B : H →L[ℂ] H) :
    realPairReadout u v B = (inner ℂ u (B v)).re := rfl

set_option diagnostics true in
private def realCfcPairReadout {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [Nontrivial H]
    [ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u v : H) :
    C(spectrum ℝ A,ℝ) →ₗ[ℝ] ℝ :=
  (realPairReadout u v).comp (cfcL (R := ℝ) (a := A) hA).toLinearMap

private theorem realCfcPairReadout_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [Nontrivial H]
    [ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u v : H)
    (f : C(spectrum ℝ A,ℝ)) :
    realCfcPairReadout A hA u v f = (inner ℂ u ((cfcHom hA f) v)).re := rfl

private theorem realCfcPairReadout_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [Nontrivial H]
    [ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (ψ : ℝ → H) (d : H)
    (hψ : HasDerivAt ψ d 0) (f : C(spectrum ℝ A,ℝ)) :
    HasDerivAt (fun e => realCfcPairReadout A hA (ψ e) (ψ e) f)
      ((realCfcPairReadout A hA (ψ 0) d+realCfcPairReadout A hA d (ψ 0)) f) 0 := by
  have hb := ((cfcHom hA f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hψ
  have hi := hψ.inner ℂ hb
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hi
  simpa only [realCfcPairReadout_apply,LinearMap.add_apply,Complex.add_re,add_comm] using hr

private theorem realOperatorPair_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : H →L[ℂ] H) (u v : H) :
    |(inner ℂ u (B v)).re|≤‖u‖*‖B‖*‖v‖ := by
  have hinner : ‖inner ℂ u (B v)‖≤‖u‖*‖B v‖ := norm_inner_le_norm u (B v)
  have hop : ‖B v‖≤‖B‖*‖v‖ := B.le_opNorm v
  calc
    |(inner ℂ u (B v)).re|≤‖inner ℂ u (B v)‖ := Complex.abs_re_le_norm _
    _ ≤‖u‖*‖B v‖ := hinner
    _ ≤‖u‖*(‖B‖*‖v‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg u)
    _ =‖u‖*‖B‖*‖v‖ := (mul_assoc _ _ _).symm

private theorem realCfcUnitSigned_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [Nontrivial H]
    [IsometricContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u v : H)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (f : C(spectrum ℝ A,ℝ)) :
    |((realCfcPairReadout A hA u v+realCfcPairReadout A hA v u) f)|≤2*‖f‖ := by
  have hIso : Isometry (cfcHom hA (R := ℝ)) :=
    isometry_cfcHom (R := ℝ) (p := IsSelfAdjoint) A hA
  have hnorm : ‖cfcHom hA f‖=‖f‖ :=
    hIso.norm_map_of_map_zero (map_zero (cfcHom hA)) f
  have hleft := realOperatorPair_bound (cfcHom hA f) u v
  have hright := realOperatorPair_bound (cfcHom hA f) v u
  rw [hu,hv,hnorm,one_mul,mul_one] at hleft hright
  have hsum := (abs_add_le (inner ℂ u ((cfcHom hA f) v)).re
    (inner ℂ v ((cfcHom hA f) u)).re).trans (show _≤2*‖f‖ by linarith)
  simpa only [LinearMap.add_apply,realCfcPairReadout_apply] using hsum

private theorem realCfcSquare_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
    [CompleteSpace H] [Nontrivial H]
    [ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (f g : C(spectrum ℝ A,ℝ))
    (hfg : f*f=g) (ψ : H) :
    inner ℂ ((cfcHom hA f) ψ) ((cfcHom hA f) ψ)=
      (realCfcPairReadout A hA ψ ψ g : ℂ) := by
  let B : H →L[ℂ] H := cfcHom hA f
  have hB : IsSelfAdjoint B := cfcHom_predicate hA _
  have hprod : B*B=cfcHom hA g := by
    dsimp only [B]
    rw [← map_mul,hfg]
  have he : inner ℂ (B ψ) (B ψ)=inner ℂ ψ ((cfcHom hA g) ψ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hB.adjoint_eq]
    change inner ℂ ψ ((B*B) ψ)=_
    rw [hprod]
  rw [realCfcPairReadout_apply,← he]
  exact (inner_self_ofReal_re (𝕜 := ℂ) (B ψ)).symm

instance actualFockNontrivial : Nontrivial Fock := by
  have hv : (P6648.vacuumFock : Fock)≠0 := by
    intro h
    have hn := P6648.vacuumFock_norm
    rw [h,norm_zero] at hn
    norm_num at hn
  exact ⟨⟨P6648.vacuumFock,0,hv⟩⟩

private instance actualFockComplete : CompleteSpace Fock := by
  letI : ∀ k : ℕ, CompleteSpace (symmetricPower k) := fun k => symmetricComplete k
  change CompleteSpace (lp (fun k : ℕ => symmetricPower k) 2)
  exact lp.completeSpace

private abbrev actualObservableCStarAlgebra : CStarAlgebra Observable :=
  inferInstanceAs (CStarAlgebra (Fock →L[ℂ] Fock))
attribute [local instance] actualObservableCStarAlgebra

private instance actualObservableFunctionalCalculus :
    IsometricContinuousFunctionalCalculus ℝ Observable IsSelfAdjoint := inferInstance


def actualExpectation (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (e : ℝ) : C(spectrum ℝ A,ℝ) →ₗ[ℝ] ℝ :=
  realCfcPairReadout (H := Fock) A hA (P6648.stateFock s e) (P6648.stateFock s e)

/-- The two actual coherent cross terms. No measurement/dephasing of the
ORIGINAL Fock parent is used in constructing this signed functional. -/
def actualSigned (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) : C(spectrum ℝ A,ℝ) →ₗ[ℝ] ℝ :=
  realCfcPairReadout (H := Fock) A hA P6648.vacuumFock (P6648.sourceFock s)+
    realCfcPairReadout (H := Fock) A hA (P6648.sourceFock s) P6648.vacuumFock

theorem actual_expectation_one (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (e : ℝ) : actualExpectation s A hA e 1=1 := by
  simp only [actualExpectation,LinearMap.comp_apply,LinearMap.add_apply,realPairReadout_apply,realCfcPairReadout_apply,cfcL_apply,map_one,ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K,P6648.stateFock_norm]
  norm_num

theorem actual_expectation_positive (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (e : ℝ) : Positive (actualExpectation s A hA e) := by
  intro f hf
  have hp : 0≤cfcHom hA f := (cfcHom_nonneg_iff hA).mpr (show 0 ≤ f from hf)
  simpa only [actualExpectation,realCfcPairReadout_apply] using
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hp).re_inner_nonneg_right
      (P6648.stateFock s e)

theorem actual_expectation_derivative (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (f : C(spectrum ℝ A,ℝ)) :
    HasDerivAt (fun e => actualExpectation s A hA e f) (actualSigned s A hA f) 0 := by
  have hnormal : P6648.normalization (0 : ℝ)=1 := by
    norm_num [P6648.normalization]
  have hzero : P6648.stateFock s 0=P6648.vacuumFock := by
    simp only [P6648.stateFock,hnormal,Complex.ofReal_one,one_smul,
      Complex.ofReal_zero,zero_smul,add_zero]
  have h := realCfcPairReadout_hasDerivAt (H := Fock) A hA (P6648.stateFock s)
    (P6648.sourceFock s) (P6648.stateFock_first_jet s) f
  simpa only [actualExpectation,actualSigned,hzero] using h

theorem actual_signed_one (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) : actualSigned s A hA 1=0 := by
  have h := actual_expectation_derivative s A hA 1
  have hc : HasDerivAt (fun e => actualExpectation s A hA e 1) 0 0 := by
    simpa only [actual_expectation_one] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  exact h.unique hc

set_option diagnostics true in
theorem actual_signed_bound (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (f : C(spectrum ℝ A,ℝ)) :
    |actualSigned s A hA f|≤2*‖f‖ := by
  exact realCfcUnitSigned_bound (H := Fock) A hA
    P6648.vacuumFock (P6648.sourceFock s)
    P6648.vacuumFock_norm (P6648.sourceFock_norm s) f


/-- Actual original Fock input, arbitrary bounded selfadjoint regional A,
arbitrary finite material alphabet. No signed derivative is a supplied field. -/
theorem actual_fock_holevo_jet_bound {I : Type*} [Fintype I]
    (s : P6614.SpinTwoSource) (A : Observable) (hA : IsSelfAdjoint A)
    (p : I → C(spectrum ℝ A,ℝ)) (hp : ∀ i k,0<p i k)
    (hn : ∑ i,p i=1) (a : ℝ) (ha : 0<a) (hmargin : ∀ i k,a≤p i k)
    (B : ℝ) (hB : 0≤B)
    (hpair : ∀ k j,kl (fun i => p i k) (fun i => p i j)≤B) :
    0≤holevo (actualExpectation s A hA 0) p ∧
      holevo (actualExpectation s A hA 0) p≤B ∧
      HasDerivAt (fun e => holevo (actualExpectation s A hA e) p)
        (actualSigned s A hA
          (klFunction p (fun i => actualExpectation s A hA 0 (p i)))) 0 ∧
      |actualSigned s A hA
        (klFunction p (fun i => actualExpectation s A hA 0 (p i)))|≤2*B := by
  apply universal_holevo_jet_bound _ _ p
    (actual_expectation_positive s A hA 0) (actual_expectation_one s A hA)
    hp hn _ (actual_expectation_derivative s A hA)
    (actual_signed_bound s A hA) B hB hpair
  intro i
  exact ha.trans_le (functional_lower _ (actual_expectation_positive s A hA 0)
    (actual_expectation_one s A hA 0) (p i) a (hmargin i))
end ActualFock

attribute [local instance] actualObservableCStarAlgebra

universe u
section ProductWords
variable {Q : Type u} [Fintype Q]

/-- Recursive finite tensor alphabet, retaining every ordered output word. -/
def Word (Q : Type u) : ℕ → Type u :=
  Nat.rec (motive := fun _ => Type u) PUnit (fun _ previous => Q × previous)

instance wordFintype (n : ℕ) : Fintype (Word Q n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype (Q × Word Q n))

def wordProbability (p : Q → ℝ) : (n : ℕ) → Word Q n → ℝ :=
  Nat.rec (motive := fun n => Word Q n → ℝ) (fun _ => 1)
    (fun _ previous u => p u.1*previous u.2)

theorem word_positive (p : Q → ℝ) (hp : ∀ i,0<p i) :
    ∀ n u,0<wordProbability p n u := by
  intro n
  induction n with
  | zero => intro u; exact zero_lt_one
  | succ n ih => intro u; exact mul_pos (hp u.1) (ih u.2)

theorem word_normalized (p : Q → ℝ) (hn : ∑ i,p i=1) :
    ∀ n,∑ u,wordProbability p n u=1 := by
  intro n
  induction n with
  | zero => simp [Word,wordProbability]
  | succ n ih =>
    change (∑ u : Q×Word Q n,p u.1*wordProbability p n u.2)=1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ih,mul_one,hn]

theorem word_kl (p q : Q → ℝ) (hp : ∀ i,0<p i) (hq : ∀ i,0<q i)
    (hnp : ∑ i,p i=1) :
    ∀ n,kl (wordProbability p n) (wordProbability q n)=(n : ℝ)*kl p q := by
  intro n
  induction n with
  | zero => simp [kl,Word,wordProbability]
  | succ n ih =>
    change kl (fun u : Q×Word Q n => p u.1*wordProbability p n u.2)
      (fun u : Q×Word Q n => q u.1*wordProbability q n u.2)=_
    rw [kl_product p q _ _ hp hq (word_positive p hp n)
      (word_positive q hq n) hnp (word_normalized p hnp n),ih]
    push_cast
    ring

theorem entropy_product {R : Type*} [Fintype R] (p : Q → ℝ) (r : R → ℝ)
    (hnp : ∑ i,p i=1) (hnr : ∑ i,r i=1) :
    entropy (fun u : Q×R => p u.1*r u.2)=entropy p+entropy r := by
  unfold entropy
  simp only [Fintype.sum_prod_type,Real.negMulLog_mul,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hnp,hnr,
    mul_one,one_mul]

theorem word_entropy (p : Q → ℝ) (hnp : ∑ i,p i=1) :
    ∀ n,entropy (wordProbability p n)=(n : ℝ)*entropy p := by
  intro n
  induction n with
  | zero => simp [entropy,Word,wordProbability]
  | succ n ih =>
    change entropy (fun u : Q×Word Q n => p u.1*wordProbability p n u.2)=_
    rw [entropy_product p _ hnp (word_normalized p hnp n),ih]
    push_cast
    ring

variable {X : Type*} [TopologicalSpace X]

def wordFunction (p : Q → C(X,ℝ)) : (n : ℕ) → Word Q n → C(X,ℝ) :=
  Nat.rec (motive := fun n => Word Q n → C(X,ℝ)) (fun _ => 1)
    (fun _ previous u => p u.1*previous u.2)

theorem wordFunction_apply (p : Q → C(X,ℝ)) : ∀ n u x,
    wordFunction p n u x=wordProbability (fun i => p i x) n u := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro u x; exact congrArg (fun z => p u.1 x*z) (ih u.2 x)

theorem wordFunction_normalized (p : Q → C(X,ℝ)) (hn : ∑ i,p i=1) (n : ℕ) :
    ∑ u,wordFunction p n u=1 := by
  ext x
  simp only [ContinuousMap.sum_apply,ContinuousMap.one_apply,wordFunction_apply]
  apply word_normalized
  have he := congrArg (fun f : C(X,ℝ) => f x) hn
  simpa only [ContinuousMap.sum_apply,ContinuousMap.one_apply] using he

theorem wordFunction_margin (p : Q → C(X,ℝ)) (a : ℝ)
    (ha : 0≤a) (hp : ∀ i x,a≤p i x) :
    ∀ n u x,a^n≤wordFunction p n u x := by
  intro n
  induction n with
  | zero => intros; simp [wordFunction]
  | succ n ih =>
    intro u x
    change a^(n+1)≤p u.1 x*wordFunction p n u.2 x
    rw [pow_succ,mul_comm (a^n)]
    exact mul_le_mul (hp u.1 x) (ih u.2 x) (pow_nonneg ha n)
      (ha.trans (hp u.1 x))

end ProductWords

section OriginalMarginals
open D3CountingMatter

/-- Earn fixed diagonalization from the ORIGINAL full source partial trace;
do not apply this statement to the pure fullState itself. -/
theorem original_boundary_diagonal (p q : ℝ) :
    (fullState p q).marginalRight.matrix=Matrix.diagonal
      (fun u : Physical => ((weight q u.2.1*weight p u.2.2 : ℝ) : ℂ)) :=
  fullState_diagonal p q

theorem original_bulk_diagonal (q : ℝ) :
    OAQEC.logicalMarginal (logicalState q).matrix ()=
      Matrix.diagonal (fun i => (weight q i : ℂ)) := by
  rw [actual_logical_reduction]
  rfl

theorem original_area_diagonal (p : ℝ) :
    (OAQEC.edgeDensity (edgeKet p) (edgeKet_norm p) ()).matrix=
      Matrix.diagonal (fun i => (weight p i : ℂ)) := by
  rw [actual_edge_reduction]
  rfl

def nativeParameter (y : ℝ) : Parameter := (1/4-2*y,1/10+y)

theorem original_uniform_chart {y : ℝ} (hy : |y|≤1/40) :
    chart (nativeParameter y) ∧
      (∀ i,1/20≤weight (nativeParameter y).1 i) ∧
      (∀ i,1/20≤weight (nativeParameter y).2 i) := by
  have hys := abs_le.mp hy
  have hp : 0<1/4-2*y ∧ 1/4-2*y<1 := by constructor <;> linarith
  have hq : 0<1/10+y ∧ 1/10+y<1 := by constructor <;> linarith
  refine ⟨⟨hp.1,hp.2,hq.1,hq.2⟩,?_,?_⟩
  · intro i
    have hs : safe (1/4-2*y)=1/4-2*y := safe_eq ⟨hp.1.le,hp.2.le⟩
    fin_cases i
    · change 1/20≤safe (1/4-2*y)
      rw [hs]
      linarith
    · change 1/20≤1-safe (1/4-2*y)
      rw [hs]
      linarith
  · intro i
    have hs : safe (1/10+y)=1/10+y := safe_eq ⟨hq.1.le,hq.2.le⟩
    fin_cases i
    · change 1/20≤safe (1/10+y)
      rw [hs]
      linarith
    · change 1/20≤1-safe (1/10+y)
      rw [hs]
      linarith

theorem original_binary_pairwise {x z : ℝ}
    (hx : 0<x ∧ x<1) (hz : 0<z ∧ z<1)
    (hmargin : ∀ i,1/20≤weight z i) :
    kl (weight x) (weight z)≤40*(x-z)^2 := by
  have hs := kl_le_chiSquare (weight x) (weight z)
    (weight_positive hx) (weight_positive hz) (weight_sum x) (weight_sum z)
  have hb (i : Q) : (weight x i-weight z i)^2/weight z i≤
      20*(weight x i-weight z i)^2 := by
    apply (div_le_iff₀ (weight_positive hz i)).mpr
    nlinarith [sq_nonneg (weight x i-weight z i),hmargin i]
  have hu := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset Q)) => hb i)
  apply hs.trans (hu.trans_eq _)
  simp [weight,safe_eq ⟨hx.1.le,hx.2.le⟩,safe_eq ⟨hz.1.le,hz.2.le⟩,
    Fin.sum_univ_two]
  <;> ring

theorem original_area_pairwise {y z : ℝ} (hy : |y|≤1/40) (hz : |z|≤1/40) :
    kl (weight (nativeParameter y).1) (weight (nativeParameter z).1)≤
      160*(y-z)^2 := by
  have hyc := (original_uniform_chart hy).1
  have hzc := (original_uniform_chart hz).1
  have h := original_binary_pairwise ⟨hyc.1,hyc.2.1⟩
    ⟨hzc.1,hzc.2.1⟩ (original_uniform_chart hz).2.1
  apply h.trans_eq
  unfold nativeParameter
  ring

theorem original_bulk_pairwise {y z : ℝ} (hy : |y|≤1/40) (hz : |z|≤1/40) :
    kl (weight (nativeParameter y).2) (weight (nativeParameter z).2)≤
      40*(y-z)^2 := by
  have hyc := (original_uniform_chart hy).1
  have hzc := (original_uniform_chart hz).1
  have h := original_binary_pairwise ⟨hyc.2.2.1,hyc.2.2.2⟩
    ⟨hzc.2.2.1,hzc.2.2.2⟩ (original_uniform_chart hz).2.2
  apply h.trans_eq
  unfold nativeParameter
  ring

def originalBoundaryProbability (y : ℝ) (u : Q×Q) : ℝ :=
  weight (nativeParameter y).2 u.1*weight (nativeParameter y).1 u.2

theorem original_boundary_pairwise {y z : ℝ} (hy : |y|≤1/40) (hz : |z|≤1/40) :
    kl (originalBoundaryProbability y) (originalBoundaryProbability z)≤200*(y-z)^2 := by
  have hyc := (original_uniform_chart hy).1
  have hzc := (original_uniform_chart hz).1
  change kl (fun u : Q×Q => weight (nativeParameter y).2 u.1*
      weight (nativeParameter y).1 u.2)
    (fun u : Q×Q => weight (nativeParameter z).2 u.1*
      weight (nativeParameter z).1 u.2)≤200*(y-z)^2
  rw [kl_product _ _ _ _
    (weight_positive ⟨hyc.2.2.1,hyc.2.2.2⟩)
    (weight_positive ⟨hzc.2.2.1,hzc.2.2.2⟩)
    (weight_positive ⟨hyc.1,hyc.2.1⟩)
    (weight_positive ⟨hzc.1,hzc.2.1⟩)
    (weight_sum _) (weight_sum _)]
  linarith [original_bulk_pairwise hy hz,original_area_pairwise hy hz]

/-- Unit-label removal is a fixed basis equivalence, not a quantum channel. -/
def originalBoundaryBasis : Physical ≃ Q×Q where
  toFun u := u.2
  invFun u := ⟨(),u⟩
  left_inv := by rintro ⟨⟨⟩,u⟩; rfl
  right_inv := by intro u; rfl

theorem original_boundary_probability_matrix (y : ℝ) :
    (((fullState (nativeParameter y).1 (nativeParameter y).2).marginalRight.reindex
      originalBoundaryBasis).matrix)=Matrix.diagonal
        (fun u => (originalBoundaryProbability y u : ℂ)) := by
  change Matrix.submatrix
    (fullState (nativeParameter y).1 (nativeParameter y).2).marginalRight.matrix
    originalBoundaryBasis.symm originalBoundaryBasis.symm=Matrix.diagonal
      (fun u => (originalBoundaryProbability y u : ℂ))
  rw [fullState_diagonal]
  ext u v
  by_cases huv : u=v
  · subst v
    simp [originalBoundaryBasis,originalBoundaryProbability]
  · have hi : originalBoundaryBasis.symm u≠originalBoundaryBasis.symm v :=
      fun h => huv (originalBoundaryBasis.symm.injective h)
    simp [Matrix.diagonal_apply,huv,hi]

inductive MarginalKind
  | area | bulk | boundary

def OneAlphabet : MarginalKind → Type
  | .area => Q
  | .bulk => Q
  | .boundary => Q×Q

instance oneAlphabetFintype (kind : MarginalKind) : Fintype (OneAlphabet kind) := by
  cases kind
  · exact inferInstanceAs (Fintype Q)
  · exact inferInstanceAs (Fintype Q)
  · exact inferInstanceAs (Fintype (Q×Q))

def originalProbability (kind : MarginalKind) (y : ℝ) : OneAlphabet kind → ℝ :=
  match kind with
  | .area => weight (nativeParameter y).1
  | .bulk => weight (nativeParameter y).2
  | .boundary => originalBoundaryProbability y

theorem original_probability_normalized (kind : MarginalKind) (y : ℝ) :
    ∑ i,originalProbability kind y i=1 := by
  cases kind
  · exact weight_sum _
  · exact weight_sum _
  · change (∑ u : Q×Q,weight (nativeParameter y).2 u.1*
        weight (nativeParameter y).1 u.2)=1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,weight_sum,mul_one]

theorem original_probability_margin (kind : MarginalKind) {y : ℝ}
    (hy : |y|≤1/40) : ∀ i,(1/400 : ℝ)≤originalProbability kind y i := by
  have hg := (original_uniform_chart hy).2.1
  have hb := (original_uniform_chart hy).2.2
  cases kind
  · intro i
    exact (by norm_num : (1/400 : ℝ)≤1/20).trans (hg i)
  · intro i
    exact (by norm_num : (1/400 : ℝ)≤1/20).trans (hb i)
  · intro i
    have h := mul_le_mul (hb i.1) (hg i.2) (by norm_num : (0 : ℝ)≤1/20)
      ((by norm_num : (0 : ℝ)≤1/20).trans (hb i.1))
    norm_num at h
    exact h

theorem original_probability_pairwise (kind : MarginalKind) {y z : ℝ}
    (hy : |y|≤1/40) (hz : |z|≤1/40) :
    kl (originalProbability kind y) (originalProbability kind z)≤200*(y-z)^2 := by
  cases kind
  · have h := original_area_pairwise hy hz
    exact h.trans (by nlinarith [sq_nonneg (y-z)])
  · have h := original_bulk_pairwise hy hz
    exact h.trans (by nlinarith [sq_nonneg (y-z)])
  · exact original_boundary_pairwise hy hz

theorem original_boundary_conditional_harlow (y : ℝ) :
    entropy (originalProbability .boundary y)=
      entropy (originalProbability .area y)+entropy (originalProbability .bulk y) := by
  change entropy (fun u : Q×Q => weight (nativeParameter y).2 u.1*
    weight (nativeParameter y).1 u.2)=
      entropy (weight (nativeParameter y).1)+entropy (weight (nativeParameter y).2)
  rw [entropy_product _ _ (weight_sum _) (weight_sum _)]
  exact add_comm _ _

theorem original_probability_continuous (kind : MarginalKind) (i : OneAlphabet kind) :
    ContinuousOn (fun y => originalProbability kind y i) (Icc (-1/40) (1/40)) := by
  have hweight (x a : ℝ) (j : Q)
      (hchart : ∀ y∈Icc (-1/40 : ℝ) (1/40),0≤x+a*y ∧ x+a*y≤1) :
      ContinuousOn (fun y => weight (x+a*y) j) (Icc (-1/40) (1/40)) := by
    apply ContinuousOn.congr (f := fun y => if j=0 then x+a*y else 1-(x+a*y))
    · by_cases hj : j=0 <;> simp [hj] <;> fun_prop
    · intro y hy
      fin_cases j <;> simp [weight,safe_eq (hchart y hy)]
  have hp : ∀ y∈Icc (-1/40 : ℝ) (1/40),0≤(1/4 : ℝ)+(-2)*y ∧
      (1/4 : ℝ)+(-2)*y≤1 := by intro y hy; constructor <;> linarith [hy.1,hy.2]
  have hq : ∀ y∈Icc (-1/40 : ℝ) (1/40),0≤(1/10 : ℝ)+1*y ∧
      (1/10 : ℝ)+1*y≤1 := by intro y hy; constructor <;> linarith [hy.1,hy.2]
  cases kind
  · simpa [originalProbability,nativeParameter,sub_eq_add_neg,neg_mul] using hweight (1/4) (-2) i hp
  · simpa [originalProbability,nativeParameter] using hweight (1/10) 1 i hq
  · change ContinuousOn (fun y => weight (nativeParameter y).2 i.1*
        weight (nativeParameter y).1 i.2) (Icc (-1/40) (1/40))
    have hqc : ContinuousOn (fun y => weight (nativeParameter y).2 i.1)
        (Icc (-1/40) (1/40)) := by
      simpa [nativeParameter] using hweight (1/10) 1 i.1 hq
    have hpc : ContinuousOn (fun y => weight (nativeParameter y).1 i.2)
        (Icc (-1/40) (1/40)) := by
      simpa [nativeParameter,sub_eq_add_neg,neg_mul] using hweight (1/4) (-2) i.2 hp
    exact hqc.mul hpc

end OriginalMarginals

section ActualTensorReturn
open SixBirdsQGGR.Literature
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors D3CountingMatter

/-- Original bounded regional spectral coordinate, divided by n. The collar is
earned from the bounded operator norm before defining the controlled protocol. -/
theorem actual_spectral_collar (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (k : spectrum ℝ A) :
    |(k : ℝ)/(n : ℝ)|≤1/40 := by
  have hnp : (0 : ℝ)<n := by exact_mod_cast hn
  rw [abs_div,abs_of_pos hnp]
  apply (div_le_iff₀ hnp).mpr
  have hk : |(k : ℝ)|≤‖A‖ := by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem k.property
  linarith

def actualOneBlock (kind : MarginalKind) (A : Observable) (n : ℕ)
    (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) (i : OneAlphabet kind) :
    C(spectrum ℝ A,ℝ) :=
  ⟨fun k => originalProbability kind ((k : ℝ)/(n : ℝ)) i,
    (original_probability_continuous kind i).comp_continuous
      (continuous_subtype_val.div_const _) (fun k =>
        (by simpa only [Set.mem_Icc,neg_div] using
          abs_le.mp (actual_spectral_collar A n hn hscale k)))⟩

def actualWord (kind : MarginalKind) (A : Observable) (n : ℕ)
    (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    Word (OneAlphabet kind) n → C(spectrum ℝ A,ℝ) :=
  wordFunction (actualOneBlock kind A n hn hscale) n

theorem actual_word_margin (kind : MarginalKind) (A : Observable) (n : ℕ)
    (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    ∀ i k,(1/400 : ℝ)^n≤actualWord kind A n hn hscale i k := by
  apply wordFunction_margin _ (1/400) (by norm_num)
  intro i k
  exact original_probability_margin kind (actual_spectral_collar A n hn hscale k) i

theorem actual_word_pairwise (kind : MarginalKind) (A : Observable) (n : ℕ)
    (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    ∀ k j,kl (fun i => actualWord kind A n hn hscale i k)
      (fun i => actualWord kind A n hn hscale i j)≤800*‖A‖^2/(n : ℝ) := by
  intro k j
  simp only [actualWord,wordFunction_apply,actualOneBlock]
  change kl (wordProbability (originalProbability kind ((k : ℝ)/(n : ℝ))) n)
    (wordProbability (originalProbability kind ((j : ℝ)/(n : ℝ))) n)≤800*‖A‖^2/(n : ℝ)
  rw [word_kl _ _
    (fun i => lt_of_lt_of_le (by norm_num : (0 : ℝ)<1/400)
      (original_probability_margin kind (actual_spectral_collar A n hn hscale k) i))
    (fun i => lt_of_lt_of_le (by norm_num : (0 : ℝ)<1/400)
      (original_probability_margin kind (actual_spectral_collar A n hn hscale j) i))
    (original_probability_normalized kind _)]
  have hp := original_probability_pairwise kind
    (actual_spectral_collar A n hn hscale k) (actual_spectral_collar A n hn hscale j)
  have hnp : (0 : ℝ)<n := by exact_mod_cast hn
  have hk : |(k : ℝ)|≤‖A‖ := by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem k.property
  have hj : |(j : ℝ)|≤‖A‖ := by
    simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem j.property
  have hdiff : ((k : ℝ)-(j : ℝ))^2≤4*‖A‖^2 := by
    have hab := abs_sub_le (k : ℝ) 0 (j : ℝ)
    simp only [sub_zero,zero_sub,abs_neg] at hab
    have hbd : |(k : ℝ)-(j : ℝ)|≤2*‖A‖ := by linarith
    nlinarith [sq_abs ((k : ℝ)-(j : ℝ)),abs_nonneg ((k : ℝ)-(j : ℝ)),norm_nonneg A]
  calc
    (n : ℝ)*kl (originalProbability kind ((k : ℝ)/(n : ℝ)))
        (originalProbability kind ((j : ℝ)/(n : ℝ))) ≤
        (n : ℝ)*(200*(((k : ℝ)/(n : ℝ))-((j : ℝ)/(n : ℝ)))^2) :=
      mul_le_mul_of_nonneg_left hp hnp.le
    _ = 200*((k : ℝ)-(j : ℝ))^2/(n : ℝ) := by field_simp [hnp.ne'] <;> ring
    _ ≤ 800*‖A‖^2/(n : ℝ) := by
      apply div_le_div_of_nonneg_right _ hnp.le
      nlinarith

/-- Universal n, actual ORIGINAL Fock source and original area/bulk/boundary
tensor probabilities. This is a CFC-defined actual material-output density.
Identification with the full P6609 spatial partial trace remains the separately
stated missing representation edge, never a premise of this theorem. -/
theorem actual_original_tensor_holevo_jet (kind : MarginalKind)
    (s : P6614.SpinTwoSource) (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    0≤holevo (actualExpectation s A hA 0) (actualWord kind A n hn hscale) ∧
      holevo (actualExpectation s A hA 0) (actualWord kind A n hn hscale)≤
        800*‖A‖^2/(n : ℝ) ∧
      HasDerivAt
        (fun e => holevo (actualExpectation s A hA e) (actualWord kind A n hn hscale))
        (actualSigned s A hA (klFunction (actualWord kind A n hn hscale)
          (fun i => actualExpectation s A hA 0 (actualWord kind A n hn hscale i)))) 0 ∧
      |actualSigned s A hA (klFunction (actualWord kind A n hn hscale)
        (fun i => actualExpectation s A hA 0 (actualWord kind A n hn hscale i)))|≤
        1600*‖A‖^2/(n : ℝ) := by
  have hmargin := actual_word_margin kind A n hn hscale
  have ha : (0 : ℝ)<(1/400 : ℝ)^n := pow_pos (by norm_num) n
  have hnorm : ∑ i,actualWord kind A n hn hscale i=1 := by
    apply wordFunction_normalized
    ext k
    simp only [ContinuousMap.sum_apply,ContinuousMap.one_apply]
    change (∑ i,originalProbability kind ((k : ℝ)/(n : ℝ)) i)=1
    exact original_probability_normalized kind _
  have h := actual_fock_holevo_jet_bound s A hA (actualWord kind A n hn hscale)
    (fun i k => ha.trans_le (hmargin i k)) hnorm _ ha hmargin
    (800*‖A‖^2/(n : ℝ)) (by positivity)
    (actual_word_pairwise kind A n hn hscale)
  convert h using 1 <;> ring

def actualMaterialEntropy (kind : MarginalKind) (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) : ℝ :=
  vonNeumannEntropy (mixtureMatrix (actualExpectation s A hA e)
    (actualWord kind A n hn hscale))

/-- The selected moving Harlow readout, defined from the original ancillary
edge entropy and the physical regional interaction, before the full entropy. -/
def actualSelectedHarlow (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) : ℝ :=
  actualExpectation s A hA e
    (entropyFunction (actualWord .area A n hn hscale))

theorem actual_conditional_harlow (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) :
    entropyFunction (actualWord .boundary A n hn hscale)=
      entropyFunction (actualWord .area A n hn hscale)+
        entropyFunction (actualWord .bulk A n hn hscale) := by
  ext k
  simp only [entropyFunction,actualWord,wordFunction_apply,ContinuousMap.add_apply]
  change entropy (wordProbability (originalProbability .boundary ((k : ℝ)/(n : ℝ))) n)=
    entropy (wordProbability (originalProbability .area ((k : ℝ)/(n : ℝ))) n)+
      entropy (wordProbability (originalProbability .bulk ((k : ℝ)/(n : ℝ))) n)
  rw [word_entropy _ (original_probability_normalized .boundary _),
    word_entropy _ (original_probability_normalized .area _),
    word_entropy _ (original_probability_normalized .bulk _),
    original_boundary_conditional_harlow]
  ring

theorem actual_harlow_remainder_identity (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    actualMaterialEntropy .boundary s A hA n hn hscale e-
      actualSelectedHarlow s A hA n hn hscale e-
        actualMaterialEntropy .bulk s A hA n hn hscale e =
      holevo (actualExpectation s A hA e) (actualWord .boundary A n hn hscale)-
        holevo (actualExpectation s A hA e) (actualWord .bulk A n hn hscale) := by
  unfold actualMaterialEntropy actualSelectedHarlow holevo
  rw [actual_conditional_harlow,map_add]
  ring

/-- Harlow remainder zero/first source jet, on the SAME interacting CFC output.
The derivative has its own structural proof, separate from the value bound. -/
theorem actual_harlow_remainder_jet (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) :
    let F := fun e => actualMaterialEntropy .boundary s A hA n hn hscale e-
      actualSelectedHarlow s A hA n hn hscale e-
        actualMaterialEntropy .bulk s A hA n hn hscale e
    |F 0|≤1600*‖A‖^2/(n : ℝ) ∧
      ∃ slope,HasDerivAt F slope 0 ∧ |slope|≤3200*‖A‖^2/(n : ℝ) := by
  dsimp only
  have hb := actual_original_tensor_holevo_jet .boundary s A hA n hn hscale
  have hm := actual_original_tensor_holevo_jet .bulk s A hA n hn hscale
  constructor
  · rw [actual_harlow_remainder_identity]
    have hnon : (0 : ℝ)≤800*‖A‖^2/(n : ℝ) := by positivity
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg hb.1,abs_of_nonneg hm.1]
    exact (add_le_add hb.2.1 hm.2.1).trans_eq (by ring)
  · refine ⟨actualSigned s A hA
      (klFunction (actualWord .boundary A n hn hscale)
        (fun i => actualExpectation s A hA 0 (actualWord .boundary A n hn hscale i)))-
      actualSigned s A hA
      (klFunction (actualWord .bulk A n hn hscale)
        (fun i => actualExpectation s A hA 0 (actualWord .bulk A n hn hscale i))),?_,?_⟩
    · apply (hb.2.2.1.sub hm.2.2.1).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall (actual_harlow_remainder_identity s A hA n hn hscale)
    · exact (abs_sub _ _).trans ((add_le_add hb.2.2.2 hm.2.2.2).trans_eq (by ring))

end ActualTensorReturn

section ActualCoherentParent
open SixBirdsQGGR.Literature
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors D3CountingMatter

/-- The original full coherent Schmidt coefficient, in the fixed earned
Physical/unit-label basis. Only its complementary trace is classical. -/
theorem original_full_coefficient (y : ℝ) (a b : Q×Q) :
    schmidt (nativeParameter y).2 (a.1,b.1)*
      schmidt (nativeParameter y).1 (a.2,b.2) =
        (if a=b then (Real.sqrt (originalBoundaryProbability y a) : ℂ) else 0) := by
  rcases a with ⟨i,e⟩
  rcases b with ⟨j,f⟩
  by_cases hij : i=j <;> by_cases hef : e=f
  · subst j
    subst f
    simp only [schmidt,bond,Matrix.diagonal_apply_eq,ite_true,
      originalBoundaryProbability]
    rw [Real.sqrt_mul (weight_nonneg _ _),Complex.ofReal_mul]
  · simp [schmidt,bond,Matrix.diagonal_apply,hij,hef,Prod.mk.injEq]
  · simp [schmidt,bond,Matrix.diagonal_apply,hij,hef,Prod.mk.injEq]
  · simp [schmidt,bond,Matrix.diagonal_apply,hij,hef,Prod.mk.injEq]

def originalTensorCoefficient (y : ℝ) :
    (n : ℕ) → Word (Q×Q) n → Word (Q×Q) n → ℂ :=
  Nat.rec (motive := fun n => Word (Q×Q) n → Word (Q×Q) n → ℂ)
    (fun _ _ => 1)
    (fun _ previous a b =>
      (schmidt (nativeParameter y).2 (a.1.1,b.1.1)*
        schmidt (nativeParameter y).1 (a.1.2,b.1.2))*previous a.2 b.2)

theorem original_tensor_coefficient (y : ℝ) : ∀ n a b,
    originalTensorCoefficient y n a b=
      if a=b then (Real.sqrt (wordProbability (originalBoundaryProbability y) n a) : ℂ)
        else 0 := by
  intro n
  induction n with
  | zero => intro a b; cases a; cases b; simp [Word,originalTensorCoefficient,wordProbability]
  | succ n ih =>
    intro a b
    change (schmidt _ (a.1.1,b.1.1)*schmidt _ (a.1.2,b.1.2))*
      originalTensorCoefficient y n a.2 b.2=_
    rw [original_full_coefficient,ih]
    by_cases hhead : a.1=b.1 <;> by_cases htail : a.2=b.2
    · have hab : a=b := Prod.ext hhead htail
      subst b
      simp only [ite_true,wordProbability]
      have hp : 0≤originalBoundaryProbability y a.1 :=
        mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
      rw [Real.sqrt_mul hp,Complex.ofReal_mul]
    · have hne : a≠b := fun h => htail (congrArg (fun u : Word (Q×Q) (n+1) => u.2) h)
      simp only [if_pos hhead,if_neg htail,if_neg hne,mul_zero]
    · have hne : a≠b := fun h => hhead (congrArg (fun u : Word (Q×Q) (n+1) => u.1) h)
      simp only [if_neg hhead,if_pos htail,if_neg hne,zero_mul]
    · have hne : a≠b := fun h => hhead (congrArg (fun u : Word (Q×Q) (n+1) => u.1) h)
      simp only [if_neg hhead,if_neg htail,if_neg hne,zero_mul]

def actualAmplitude (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (a : Word (Q×Q) n) : C(spectrum ℝ A,ℝ) :=
  ⟨fun k => Real.sqrt (actualWord .boundary A n hn hscale a k),
    (actualWord .boundary A n hn hscale a).continuous.sqrt⟩

/-- Original tensor-source preparation column on the ACTUAL Fock carrier.
The operator is fixed before evaluating e. Offdiagonal full-source Grams remain. -/
def actualParentColumn (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ)
    (u : Word (Q×Q) n × Word (Q×Q) n) : Fock :=
  if u.1=u.2 then (cfcHom hA (actualAmplitude A n hn hscale u.1))
    (P6648.stateFock s e) else 0

def actualParentGram (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    CMatrix (Word (Q×Q) n × Word (Q×Q) n) (Word (Q×Q) n × Word (Q×Q) n) :=
  (Matrix.gram ℂ (actualParentColumn s A hA n hn hscale e)).transpose

theorem actual_amplitude_square (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (a : Word (Q×Q) n) :
    actualAmplitude A n hn hscale a*actualAmplitude A n hn hscale a=
      actualWord .boundary A n hn hscale a := by
  ext k
  change Real.sqrt _*Real.sqrt _=_
  apply Real.mul_self_sqrt
  exact (pow_nonneg (by norm_num : (0 : ℝ)≤1/400) n).trans
    (actual_word_margin .boundary A n hn hscale a k)

theorem actual_parent_diagonal_column (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) (a : Word (Q×Q) n) :
    inner ℂ (actualParentColumn s A hA n hn hscale e (a,a))
      (actualParentColumn s A hA n hn hscale e (a,a)) =
        (actualExpectation s A hA e (actualWord .boundary A n hn hscale a) : ℂ) := by
  simpa only [actualParentColumn,ite_true,actualExpectation] using
    realCfcSquare_inner (H := Fock) A hA (actualAmplitude A n hn hscale a)
      (actualWord .boundary A n hn hscale a) (actual_amplitude_square A n hn hscale a)
      (P6648.stateFock s e)

/-- Actual full coherent Gram partial trace, computed by its ORIGINAL
environmental word indices. Its target is the CFC mixture already used above. -/
theorem actual_parent_material_partial_trace (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    partialTraceRight (actualParentGram s A hA n hn hscale e)=
      mixtureMatrix (actualExpectation s A hA e) (actualWord .boundary A n hn hscale) := by
  ext a b
  change (∑ j,inner ℂ (actualParentColumn s A hA n hn hscale e (b,j))
    (actualParentColumn s A hA n hn hscale e (a,j)))=_
  by_cases hab : a=b
  · subst b
    simp only [mixtureMatrix,Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single a]
    · exact actual_parent_diagonal_column s A hA n hn hscale e a
    · intro j hj hja
      have haj : a≠j := Ne.symm hja
      simp only [actualParentColumn,if_neg haj,inner_zero_left]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · have hzero (j : Word (Q×Q) n) :
        inner ℂ (actualParentColumn s A hA n hn hscale e (b,j))
          (actualParentColumn s A hA n hn hscale e (a,j))=0 := by
      by_cases haj : a=j
      · have hbj : b≠j := by intro h; exact hab (haj.trans h.symm)
        simp only [actualParentColumn,if_neg hbj,inner_zero_left]
      · simp only [actualParentColumn,if_neg haj,inner_zero_right]
    simp only [hzero,Finset.sum_const_zero,mixtureMatrix,Matrix.diagonal_apply_ne _ hab]

theorem actual_parent_positive (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    (actualParentGram s A hA n hn hscale e).PosSemidef :=
  (Matrix.posSemidef_gram ℂ (actualParentColumn s A hA n hn hscale e)).transpose

theorem actual_parent_trace_one (s : P6614.SpinTwoSource)
    (A : Observable) (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    Matrix.trace (actualParentGram s A hA n hn hscale e)=1 := by
  rw [← trace_partialTraceRight,actual_parent_material_partial_trace]
  simp only [mixtureMatrix,Matrix.trace_diagonal,← Complex.ofReal_sum,← map_sum]
  have he : (∑ i : Word (Q×Q) n,actualWord .boundary A n hn hscale i)=(1 : C(spectrum ℝ A,ℝ)) := by
    apply wordFunction_normalized
    ext k
    simp only [ContinuousMap.sum_apply,ContinuousMap.one_apply]
    exact original_probability_normalized .boundary _
  rw [he,actual_expectation_one]
  rfl

def actualProbeDensity (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    Density (Word (Q×Q) n × Word (Q×Q) n) where
  matrix := actualParentGram s A hA n hn hscale e
  positive := actual_parent_positive s A hA n hn hscale e
  trace_one := actual_parent_trace_one s A hA n hn hscale e

theorem actual_probe_boundary_entropy (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    vonNeumannEntropy (actualProbeDensity s A hA n hn hscale e).marginalRight.matrix=
      actualMaterialEntropy .boundary s A hA n hn hscale e := by
  change vonNeumannEntropy (partialTraceRight (actualParentGram s A hA n hn hscale e))=_
  rw [actual_parent_material_partial_trace]
  rfl

/-- A k/z-independent native isometry preserves EVERY retained parent Gram,
not merely diagonal probabilities or a selected prepared ray. Its application
does not require differentiating the isometry. -/
theorem full_parent_gram_isometry {H K I : Type*} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (W : H →ₗᵢ[ℂ] K) (v : I → H) :
    Matrix.gram ℂ (fun i => W (v i))=Matrix.gram ℂ v := by
  ext i j
  exact W.inner_map_map _ _

end ActualCoherentParent

section ReferenceUnits
open D3CountingMatter

/-- The actual reference bulk modular gap is inherited without a spectrum
match hypothesis. Full-reference modular and selected Harlow branches differ. -/
theorem original_bulk_gap :
    (referenceModular (1/4) (1/10) ⟨(),(0,0)⟩ ⟨(),(0,0)⟩).re-
      (referenceModular (1/4) (1/10) ⟨(),(1,0)⟩ ⟨(),(1,0)⟩).re=2*Real.log 3 :=
  actual_modular_matter_gap

def volumeReference : ℝ := 9/20
def areaDensity : ℝ := h (1/4)/volumeReference
def bulkDensity : ℝ := h (1/10)/volumeReference
def energyDensity : ℝ := (1/10)/volumeReference
def energyUnit (hbar : ℝ) : ℝ := hbar*Real.log 3/Real.pi

theorem reference_centering (n : ℕ) :
    areaDensity*((n : ℝ)*volumeReference)=(n : ℝ)*h (1/4) ∧
      bulkDensity*((n : ℝ)*volumeReference)=(n : ℝ)*h (1/10) ∧
      energyDensity*((n : ℝ)*volumeReference)=(n : ℝ)/10 := by
  unfold areaDensity bulkDensity energyDensity volumeReference
  constructor
  · ring
  constructor <;> ring

theorem exact_bulk_centering (n : ℕ) (m : ℝ) :
    (n : ℝ)/10+m-energyDensity*((n : ℝ)*volumeReference)=m := by
  rw [(reference_centering n).2.2]
  ring

theorem exact_energy_modular_units (hbar m : ℝ) (hhbar : hbar≠0) :
    (2*Real.pi/hbar)*(energyUnit hbar*m)=2*Real.log 3*m := by
  unfold energyUnit
  field_simp [hhbar,Real.pi_ne_zero]
  <;> ring

end ReferenceUnits
end SixBirdsQGGR.Continuum.P6703

end
