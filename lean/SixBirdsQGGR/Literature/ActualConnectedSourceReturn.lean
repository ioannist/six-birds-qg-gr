import SixBirdsQGGR.Literature.ActualSourceWordReturn
import SixBirdsQGGR.Literature.ActualSourceSecondTaylorExpansion
import SixBirdsQGGR.Literature.ActualSourceOperationReturn
import SixBirdsQGGR.Literature.ActualSourceTensorIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.LinearCombination

/-! P6423 SOURCE CANDIDATE / UNCOMPILED. Actual prepared four-branch
finite-order return. ROOT alone qualifies this module and its two candidate
parents. No Gaussian, determinant/Taylor-output or success field is data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators TensorProduct InnerProductSpace Topology
open UniformSpace MeasureTheory Set Filter

namespace SixBirdsQGGR.Literature.ActualConnectedSourceReturn
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors PhysicalOccupationDomains
open PhysicalOccupationGenerators BoundedVolterraEvolution
open ActualCutoffEvolutionMoments ActualOccupationEvolutionLimit
open ActualFiniteOrderSourceReturn ActualSourceSecondTaylorExpansion
open ActualSourceSecondTaylorExpansion.Support ActualSourceSecondTaylorExpansion.Homogeneity
open ActualSourceWordReturn ActualSourceWordReturn.OneBody ActualSourceWordReturn.Pair
open ActualSourceWordReturn.Prepared

local instance connectedFockNormed : NormedAddCommGroup Fock := limitFockNormed
local instance connectedFockSeminormed : SeminormedAddCommGroup Fock := limitFockSeminormed
local instance connectedFockAddGroup : AddCommGroup Fock := limitFockAddGroup
local instance connectedFockAddMonoid : AddCommMonoid Fock := limitFockAddMonoid
local instance connectedFockInner : InnerProductSpace ℂ Fock := limitFockInner
local instance connectedFockComplex : NormedSpace ℂ Fock := limitFockComplex
local instance connectedFockModule : Module ℂ Fock := limitFockModule
local instance connectedFockReal : NormedSpace ℝ Fock := limitFockReal
local instance connectedFockRealModule : Module ℝ Fock := limitFockRealModule
local instance connectedCoreModule : Module ℂ Core := domainCoreModule
local instance connectedPairComplex : NormedSpace ℂ PairTensor := limitPairComplex
local instance connectedPairModule : Module ℂ PairTensor := limitPairModule
local instance connectedSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance connectedSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance connectedCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance connectedSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := domainSectorInner n m
local instance connectedSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := domainSectorComplex n m
local instance connectedSectorModule (n m : ℕ) : Module ℂ (Sector n m) := domainSectorModule n m

abbrev Branch := Fin 2 × Fin 2
abbrev Spin := ActualFreeOccupationReturn.Spin
abbrev OneOp := OneParticle →L[ℂ] OneParticle

def firstIndex (i : Fin 2) : Fin 4 := ⟨i.val, by omega⟩
def secondIndex (j : Fin 2) : Fin 4 := ⟨2+j.val, by omega⟩
def branchIndex (b : Branch) (r : Fin 2) : Fin 4 :=
  if r=0 then firstIndex b.1 else secondIndex b.2
def branchModes (e : Fin 4 → OneParticle) (b : Branch) : Fin 2 → OneParticle := e ∘ branchIndex b

theorem branchModes_orthonormal (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (b : Branch) : Orthonormal ℂ (branchModes e b) := by
  apply he.comp (branchIndex b)
  intro r s h
  fin_cases r <;> fin_cases s <;> try rfl
  all_goals
    have hv := congrArg Fin.val h
    simp (config := {congrConsts := false}) [branchIndex, firstIndex, secondIndex] at hv <;> omega

def vacuum0 : symmetricPower 0 :=
  ⟨symTensor 0 (fun j => Fin.elim0 j), symTensor_mem 0 _⟩
def sourceSector (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) : Sector (N+N) 0 :=
  HilbertTensor.tmul (sourceNN (branchModes e b) N) vacuum0
def sourceCore (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) : Core :=
  DFinsupp.single (N+N,0) (sourceSector e N b)
def sourceFock (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) : Fock :=
  finiteEmbedding (sourceCore e N b)

private theorem tensor_inner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x y : E) (z w : F) :
    inner ℂ (HilbertTensor.tmul x z) (HilbertTensor.tmul y w) =
      inner ℂ x y * inner ℂ z w := by
  simp (config := {congrConsts := false}) only [HilbertTensor.tmul_apply, Completion.inner_coe, TensorProduct.inner_tmul]

private theorem tensor_map {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : E →L[ℂ] G) (B : F →L[ℂ] H) (x : E) (y : F) :
    HilbertTensor.map A B (HilbertTensor.tmul x y) = HilbertTensor.tmul (A x) (B y) := by
  simp (config := {congrConsts := false}) only [HilbertTensor.tmul_apply, HilbertTensor.map_coe, TensorProduct.map_tmul] <;> rfl

private theorem vacuum0_self : inner ℂ vacuum0 vacuum0 = 1 := by
  have hp : ‖ActualFiniteModeFockIdentification.pure 0 (fun j => Fin.elim0 j)‖ = 1 := by
    change ‖(1 : ℂ)‖ = 1
    exact norm_one
  simp (config := {congrConsts := false}) [vacuum0, symTensor, completePure, hp]

theorem sourceFock_self (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (b : Branch) : inner ℂ (sourceFock e N b) (sourceFock e N b)=1 := by
  rw [sourceFock, sourceCore, inner_single_embedding]
  simp (config := {congrConsts := false}) only [DFinsupp.single_eq_same, sourceSector, tensor_inner, vacuum0_self,
    sourceNN_normalized _ (branchModes_orthonormal e he b), mul_one]

theorem sourceFock_norm (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (b : Branch) : ‖sourceFock e N b‖=1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), sourceFock_self e he N b]
  norm_num

theorem sourceCore_fixes (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) :
    cutoffFinite (N+N) (sourceCore e N b)=sourceCore e N b := by
  simp (config := {congrConsts := false}) only [sourceCore, cutoffFinite, finiteMultiplier_single, mask]
  simp

def diagonal (e : Fin 4 → OneParticle) (A : OneOp) (a : Fin 4) : ℂ := inner ℂ (e a) (A (e a))
def leftEntry (e : Fin 4 → OneParticle) (A : OneOp) (b : Branch) : ℂ :=
  diagonal e A (firstIndex b.1)
def rightEntry (e : Fin 4 → OneParticle) (A : OneOp) (b : Branch) : ℂ :=
  diagonal e A (secondIndex b.2)
def crossEntry (e : Fin 4 → OneParticle) (A : OneOp) (b : Branch) : ℂ :=
  inner ℂ (e (firstIndex b.1)) (A (e (secondIndex b.2)))
def reverseEntry (e : Fin 4 → OneParticle) (A : OneOp) (b : Branch) : ℂ :=
  inner ℂ (e (secondIndex b.2)) (A (e (firstIndex b.1)))
def alt (z : Branch → ℂ) : ℂ := z (0,0)+z (1,1)-z (0,1)-z (1,0)
def det (z : Branch → ℂ) : ℂ := z (0,0)*z (1,1)-z (0,1)*z (1,0)

def wordOne (e : Fin 4 → OneParticle) (N : ℕ) (nu : ℝ) (A : OneOp) (b : Branch) : ℂ :=
  (nu : ℂ)+(N : ℂ)*(leftEntry e A b+rightEntry e A b)

def wordTwo (e : Fin 4 → OneParticle) (N : ℕ) (nut nus : ℝ)
    (At As : OneOp) (Ct Cs : PairTensor) (b : Branch) : ℂ :=
  (nut : ℂ)*(nus : ℂ)+(nut : ℂ)*(N : ℂ)*(leftEntry e As b+rightEntry e As b)+
  (nus : ℂ)*(N : ℂ)*(leftEntry e At b+rightEntry e At b)+
  (N : ℂ)*(leftEntry e (At.comp As) b+rightEntry e (At.comp As) b+
    leftEntry e (pairKernel Ct Cs) b+rightEntry e (pairKernel Ct Cs) b)+
  (N : ℂ)*((N : ℂ)-1)*(leftEntry e At b*leftEntry e As b+rightEntry e At b*rightEntry e As b)+
  (N : ℂ)^2*(leftEntry e At b*rightEntry e As b+rightEntry e At b*leftEntry e As b+
    crossEntry e At b*reverseEntry e As b+reverseEntry e At b*crossEntry e As b)+
  inner ℂ Ct Cs

private theorem oneBody_sector_expectation (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1 ≤ N) (b : Branch) (A : OneOp) :
    inner ℂ (sourceSector e N b) (oneBodyA (N+N) 0 A (sourceSector e N b)) =
      (N : ℂ)*(leftEntry e A b+rightEntry e A b) := by
  delta oneBodyA
  simp (config := {congrConsts := false}) only [sourceSector, tensor_map, ContinuousLinearMap.id_apply,
    tensor_inner, vacuum0_self, mul_one]
  simpa (config := {congrConsts := false}) only [branchModes, Function.comp_apply, branchIndex, if_pos rfl,
    show (1 : Fin 2) ≠ 0 by decide, if_false, leftEntry, rightEntry, diagonal] using
    sourceNN_oneBody_expectation (branchModes e b) (branchModes_orthonormal e he b) N hN A

theorem firstH_return (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1 ≤ N) (b : Branch) (nu : ℝ) (A B : OneOp) (C : PairTensor) :
    inner ℂ (sourceFock e N b)
      (finiteEmbedding (hFinite nu A B C (sourceCore e N b))) = wordOne e N nu A b := by
  rw [sourceFock, sourceCore, hFinite_prepared_matrix_element]
  simp (config := {congrConsts := false}) only [preparedDiagonal, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right]
  have hs : inner ℂ (sourceSector e N b) (sourceSector e N b)=1 := by
    simp (config := {congrConsts := false}) only [sourceSector, tensor_inner, vacuum0_self,
      sourceNN_normalized _ (branchModes_orthonormal e he b), mul_one]
  rw [hs, oneBody_sector_expectation e he N hN b A]
  simp (config := {congrConsts := false}) only [wordOne, mul_one]

theorem secondH_return (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1 ≤ N) (b : Branch) (nut nus : ℝ)
    (At Bt As Bs : OneOp) (Ct Cs : PairTensor) :
    inner ℂ (sourceFock e N b)
      (finiteEmbedding (hFinite nut At Bt Ct
        (hFinite nus As Bs Cs (sourceCore e N b)))) = wordTwo e N nut nus At As Ct Cs b := by
  rw [sourceFock, sourceCore, hFinite_two_prepared_matrix_element]
  have hp := congrArg (fun L : Sector (N+N) 0 →L[ℂ] Sector (N+N) 0 => L (sourceSector e N b))
    (pair_vacuum_return (N+N) Ct Cs)
  change pairAnnihilateSucc (N+N) 0 Ct (pairCreate (N+N) 0 Cs (sourceSector e N b)) =
    inner ℂ Ct Cs • sourceSector e N b + oneBodyA (N+N) 0 (pairKernel Ct Cs) (sourceSector e N b) at hp
  have hs : inner ℂ (sourceSector e N b) (sourceSector e N b)=1 := by
    simp (config := {congrConsts := false}) only [sourceSector, tensor_inner, vacuum0_self,
      sourceNN_normalized _ (branchModes_orthonormal e he b), mul_one]
  have hnumbers : inner ℂ (sourceSector e N b)
      (oneBodyA (N+N) 0 At (oneBodyA (N+N) 0 As (sourceSector e N b))) =
      (N : ℂ)*(leftEntry e (At.comp As) b+rightEntry e (At.comp As) b)+
      (N : ℂ)*((N : ℂ)-1)*(leftEntry e At b*leftEntry e As b+rightEntry e At b*rightEntry e As b)+
      (N : ℂ)^2*(leftEntry e At b*rightEntry e As b+rightEntry e At b*leftEntry e As b+
        crossEntry e At b*reverseEntry e As b+reverseEntry e At b*crossEntry e As b) := by
    delta oneBodyA
    simp (config := {congrConsts := false}) only [sourceSector, tensor_map, ContinuousLinearMap.id_apply,
      tensor_inner, vacuum0_self, mul_one]
    simpa (config := {congrConsts := false}) only [branchModes, Function.comp_apply, branchIndex, if_pos rfl,
      show (1 : Fin 2) ≠ 0 by decide, if_false, leftEntry, rightEntry, diagonal,
      crossEntry, reverseEntry, ContinuousLinearMap.comp_apply] using
      sourceNN_twoNumber_expectation (branchModes e b) (branchModes_orthonormal e he b) N hN At As
  rw [hp]
  simp (config := {congrConsts := false}) only [preparedDiagonal, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, inner_add_right, inner_smul_right]
  rw [hs, hnumbers, oneBody_sector_expectation e he N hN b At,
    oneBody_sector_expectation e he N hN b As,
    oneBody_sector_expectation e he N hN b (pairKernel Ct Cs)]
  unfold wordTwo
  ring

/-- Full same-slot AtAs, both pair returns, scalar and stimulated one-body
terms are present in secondH_return and cancel in this literal alternation. -/
theorem instantaneous_connected_return (e : Fin 4 → OneParticle) (N : ℕ)
    (nut nus : ℝ) (At As : OneOp) (Ct Cs : PairTensor) :
    alt (wordTwo e N nut nus At As Ct Cs) =
      (N : ℂ)^2 * alt (fun b => leftEntry e At b*rightEntry e As b+
        leftEntry e As b*rightEntry e At b+crossEntry e At b*reverseEntry e As b+
        crossEntry e As b*reverseEntry e At b) := by
  simp (config := {congrConsts := false}) only [alt, wordTwo, leftEntry, rightEntry]
  ring

variable {T : ℝ}

def amplitude (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) (b : Branch) : ℂ :=
  inner ℂ (sourceFock e N b)
    (sourceEvolution hT hbar hhbar (scaleCoefficients g P) (terminalPoint T hT) (sourceFock e N b))

def firstCoefficient (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) : ℂ :=
  inner ℂ (sourceFock e N b)
    (firstOrdered hT hbar (N+N+4) P (sourceFock e N b) (terminalPoint T hT))

def secondCoefficient (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) : ℂ :=
  inner ℂ (sourceFock e N b)
    (secondOrdered hT hbar (N+N+4) P (sourceFock e N b) (terminalPoint T hT))

def cubicBudget (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) : ℝ :=
  27*(T*sourceSize P/hbar)^3*Real.exp (momentRate hbar 3 P.C*T)*
    ‖weightedEmbedding 3 (sourceCore e N b)‖

/-- Scalar projection of the actual earned full-source real-g expansion.
The actual first and second ordered coefficients are fixed independently
of g, with nu retained on the invariant capped/core construction. -/
theorem amplitude_cubic (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (g : ℝ) (hg : |g| ≤ 1) (b : Branch) :
    ‖amplitude hT hbar hhbar P e N g b -
        (1+(g : ℂ)*firstCoefficient hT hbar P e N b+
          (g : ℂ)^2*secondCoefficient hT hbar P e N b)‖ ≤
      |g|^3*cubicBudget hbar P e N b := by
  have hv := sourceEvolution_real_second_expansion hT hbar hhbar P (N+N)
    (sourceCore e N b) (sourceCore_fixes e N b) (terminalPoint T hT) g hg
  have hi := norm_inner_le_norm (𝕜 := ℂ) (sourceFock e N b)
    (sourceEvolution hT hbar hhbar (scaleCoefficients g P) (terminalPoint T hT) (sourceFock e N b)-
      (sourceFock e N b+(g : ℂ) • firstOrdered hT hbar (N+N+4) P
        (sourceFock e N b) (terminalPoint T hT)+
      (g : ℂ)^2 • secondOrdered hT hbar (N+N+4) P
        (sourceFock e N b) (terminalPoint T hT)))
  rw [sourceFock_norm e he N b, one_mul] at hi
  have heq : inner ℂ (sourceFock e N b)
    (sourceEvolution hT hbar hhbar (scaleCoefficients g P) (terminalPoint T hT) (sourceFock e N b)-
      (sourceFock e N b+(g : ℂ) • firstOrdered hT hbar (N+N+4) P
        (sourceFock e N b) (terminalPoint T hT)+
      (g : ℂ)^2 • secondOrdered hT hbar (N+N+4) P
        (sourceFock e N b) (terminalPoint T hT))) =
      amplitude hT hbar hhbar P e N g b-
        (1+(g : ℂ)*firstCoefficient hT hbar P e N b+
          (g : ℂ)^2*secondCoefficient hT hbar P e N b) := by
    simp (config := {congrConsts := false}) only [inner_sub_right, inner_add_right, inner_smul_right,
      sourceFock_self e he N b, amplitude, firstCoefficient, secondCoefficient]
  rw [heq] at hi
  exact hi.trans hv

private def primitive (f : C(ℝ,ℂ)) (t : ℝ) : ℂ := ∫ s in (0:ℝ)..t, f s

private theorem primitive_deriv (f : C(ℝ,ℂ)) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t := f.continuous.integral_hasStrictDerivAt 0 t |>.hasDerivAt

private theorem alt_integral (f : Branch → ℝ → ℂ) (hf : ∀ b, Continuous (f b)) (t : ℝ) :
    alt (fun b => ∫ s in (0:ℝ)..t, f b s) =
      ∫ s in (0:ℝ)..t, alt (fun b => f b s) := by
  unfold alt
  rw [intervalIntegral.integral_sub
    (((hf (0,0)).intervalIntegrable _ _).add ((hf (1,1)).intervalIntegrable _ _) |>.sub
      ((hf (0,1)).intervalIntegrable _ _)) ((hf (1,0)).intervalIntegrable _ _),
    intervalIntegral.integral_sub
      (((hf (0,0)).intervalIntegrable _ _).add ((hf (1,1)).intervalIntegrable _ _))
      ((hf (0,1)).intervalIntegrable _ _),
    intervalIntegral.integral_add ((hf (0,0)).intervalIntegrable _ _) ((hf (1,1)).intervalIntegrable _ _)]

private theorem integral_four (f g h k : C(ℝ,ℂ)) (a b c d : ℂ) (t : ℝ) :
    (∫ s in (0:ℝ)..t, a*f s+b*g s+c*h s+d*k s) =
      a*primitive f t+b*primitive g t+c*primitive h t+d*primitive k t := by
  have hf : IntervalIntegrable (fun s : ℝ => a*f s) volume 0 t :=
    (continuous_const.mul f.continuous).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun s : ℝ => b*g s) volume 0 t :=
    (continuous_const.mul g.continuous).intervalIntegrable _ _
  have hh : IntervalIntegrable (fun s : ℝ => c*h s) volume 0 t :=
    (continuous_const.mul h.continuous).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun s : ℝ => d*k s) volume 0 t :=
    (continuous_const.mul k.continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((hf.add hg).add hh) hk,
    intervalIntegral.integral_add (hf.add hg) hh, intervalIntegral.integral_add hf hg]
  simp (config := {congrConsts := false}) only [intervalIntegral.integral_const_mul, primitive]

private theorem equal_of_derivatives (f g : ℝ → ℂ) (df : ℝ → ℂ)
    (hf : ∀ t, HasDerivAt f (df t) t) (hg : ∀ t, HasDerivAt g (df t) t)
    (h0 : f 0=g 0) (t : ℝ) : f t=g t := by
  have hd (s : ℝ) : HasDerivAt (fun u => f u-g u) 0 s := by
    simpa (config := {congrConsts := false}) only [sub_self] using (hf s).sub (hg s)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  change f t-g t=f 0-g 0 at hc
  rw [h0, sub_self] at hc
  exact sub_eq_zero.mp hc

section OrderedScalarLaw
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]

private def firstState (K : C(ℝ,H →L[ℂ] H)) (x : H) : C(ℝ,H) :=
  ⟨fun t => ∫ s in (0:ℝ)..t, K s x,
    continuous_iff_continuousAt.mpr (fun t =>
      (((K.continuous.clm_apply continuous_const).integral_hasStrictDerivAt 0 t).continuousAt))⟩

private def orderedScalar (K : C(ℝ,H →L[ℂ] H)) (x : H) : C(ℝ,ℂ) :=
  ⟨fun t => ∫ s in (0:ℝ)..t, inner ℂ x (K s (firstState K x s)),
    continuous_iff_continuousAt.mpr (fun t =>
      (((continuous_const.inner (K.continuous.clm_apply (firstState K x).continuous)).integral_hasStrictDerivAt 0 t).continuousAt))⟩

private theorem orderedScalar_deriv (K : C(ℝ,H →L[ℂ] H)) (x : H) (t : ℝ) :
    HasDerivAt (orderedScalar K x)
      (∫ s in (0:ℝ)..t, inner ℂ x (K t (K s x))) t := by
  have hc : Continuous (fun s : ℝ => inner ℂ x (K s (firstState K x s))) := by fun_prop
  have hd := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hi : IntervalIntegrable (fun s : ℝ => K s x) volume 0 t :=
    (K.continuous.clm_apply continuous_const).intervalIntegrable _ _
  have he := ((innerSL ℂ x).comp (K t)).intervalIntegral_comp_comm hi
  change HasDerivAt (orderedScalar K x) (inner ℂ x (K t (∫ s in (0:ℝ)..t, K s x))) t at hd
  change (∫ s in (0:ℝ)..t, inner ℂ x (K t (K s x))) =
    inner ℂ x (K t (∫ s in (0:ℝ)..t, K s x)) at he
  rw [← he] at hd
  exact hd

/-- Fixed-order primitive-product law. Its kernel hypothesis is supplied
by the independently derived actual pointwise prepared-block cancellation,
not by a Taylor, Gaussian or determinant coefficient premise. -/
private theorem connected_ordered_integral
    (K : C(ℝ,H →L[ℂ] H)) (x : Branch → H) (n : ℂ)
    (L R : Fin 2 → C(ℝ,ℂ)) (X Y : Branch → C(ℝ,ℂ))
    (hk : ∀ t s : ℝ, alt (fun b => inner ℂ (x b) (K t (K s (x b)))) =
      n^2*alt (fun b => L b.1 t*R b.2 s+L b.1 s*R b.2 t+
        X b t*Y b s+X b s*Y b t)) (t : ℝ) :
    alt (fun b => orderedScalar K (x b) t) =
      n^2*alt (fun b => primitive (L b.1) t*primitive (R b.2) t+
        primitive (X b) t*primitive (Y b) t) := by
  let d (u : ℝ) := n^2*alt (fun b =>
    L b.1 u*primitive (R b.2) u+R b.2 u*primitive (L b.1) u+
    X b u*primitive (Y b) u+Y b u*primitive (X b) u)
  have hleft (u : ℝ) : HasDerivAt (fun v => alt (fun b => orderedScalar K (x b) v)) (d u) u := by
    have h := (((orderedScalar_deriv K (x (0,0)) u).add
      (orderedScalar_deriv K (x (1,1)) u)).sub
      (orderedScalar_deriv K (x (0,1)) u)).sub (orderedScalar_deriv K (x (1,0)) u)
    change HasDerivAt _ (alt (fun b => ∫ s in (0:ℝ)..u,
      inner ℂ (x b) (K u (K s (x b))))) u at h
    rw [alt_integral _ (fun b => continuous_const.inner
      (continuous_const.clm_apply (K.continuous.clm_apply continuous_const))) u] at h
    have he : (∫ s in (0:ℝ)..u, alt (fun b => inner ℂ (x b) (K u (K s (x b))))) = d u := by
      simp_rw (config := {congrConsts := false}) [hk]
      rw [intervalIntegral.integral_const_mul,
        ← alt_integral _ (fun b => by fun_prop) u]
      congr 1
      apply congrArg alt
      funext b
      have hc := integral_four (R b.2) (L b.1) (Y b) (X b)
        (L b.1 u) (R b.2 u) (X b u) (Y b u) u
      convert hc using 1 <;> congr 1 <;> ext s <;> ring
    rw [he] at h
    exact h
  have hright (u : ℝ) : HasDerivAt (fun v => n^2*alt (fun b =>
      primitive (L b.1) v*primitive (R b.2) v+primitive (X b) v*primitive (Y b) v)) (d u) u := by
    have hp (b : Branch) := ((primitive_deriv (L b.1) u).mul (primitive_deriv (R b.2) u)).add
      ((primitive_deriv (X b) u).mul (primitive_deriv (Y b) u))
    have h := ((((hp (0,0)).add (hp (1,1))).sub (hp (0,1))).sub (hp (1,0))).const_mul (n^2)
    convert h using 1 <;> dsimp [d, alt] <;> ring
  apply equal_of_derivatives _ _ d hleft hright _ t
  simp (config := {congrConsts := false}) [orderedScalar, primitive, alt]

end OrderedScalarLaw

def actualK (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T) (N : ℕ) : C(ℝ,Fock →L[ℂ] Fock) :=
  BoundedVolterraEvolution.extend hT (physicalGenerator hbar (N+N+4) P.nu P.A P.B P.C)

def rateEntry (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (a b : Fin 4) : C(ℝ,ℂ) :=
  ⟨fun t => phaseRate hbar * inner ℂ (e a) (BoundedVolterraEvolution.extend hT P.A t (e b)), by fun_prop⟩

private def scalarRate (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T) : C(ℝ,ℂ) :=
  ⟨fun t => phaseRate hbar * (BoundedVolterraEvolution.extend hT P.nu t : ℂ), by fun_prop⟩

private theorem actualK_first_matrix (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N)
    (b : Branch) (t : ℝ) :
    inner ℂ (sourceFock e N b) (actualK hT hbar P N t (sourceFock e N b)) =
      phaseRate hbar*wordOne e N (P.nu (BoundedVolterraEvolution.clip T hT t)) (P.A (BoundedVolterraEvolution.clip T hT t)) b := by
  change inner ℂ (sourceFock e N b)
    (physicalGenerator hbar (N+N+4) P.nu P.A P.B P.C (BoundedVolterraEvolution.clip T hT t)
      (finiteEmbedding (sourceCore e N b))) = _
  rw [physicalGenerator_core_stable hbar P _ (N+N) (N+N+4) (by omega)
    (sourceCore e N b) (sourceCore_fixes e N b)]
  simp (config := {congrConsts := false}) only [coreStep, LinearMap.smul_apply, map_smul, inner_smul_right]
  rw [firstH_return e he N hN]

private theorem actualK_two_matrix (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N)
    (b : Branch) (t s : ℝ) :
    inner ℂ (sourceFock e N b)
      (actualK hT hbar P N t (actualK hT hbar P N s (sourceFock e N b))) =
      (phaseRate hbar)^2*wordTwo e N (P.nu (BoundedVolterraEvolution.clip T hT t)) (P.nu (BoundedVolterraEvolution.clip T hT s))
        (P.A (BoundedVolterraEvolution.clip T hT t)) (P.A (BoundedVolterraEvolution.clip T hT s)) (P.C (BoundedVolterraEvolution.clip T hT t)) (P.C (BoundedVolterraEvolution.clip T hT s)) b := by
  change inner ℂ (sourceFock e N b)
    (physicalGenerator hbar (N+N+4) P.nu P.A P.B P.C (BoundedVolterraEvolution.clip T hT t)
      (physicalGenerator hbar (N+N+4) P.nu P.A P.B P.C (BoundedVolterraEvolution.clip T hT s)
        (finiteEmbedding (sourceCore e N b)))) = _
  rw [physicalTwoWord_core_stable hbar P _ _ (N+N) (N+N+4) (by omega)
    (sourceCore e N b) (sourceCore_fixes e N b)]
  simp (config := {congrConsts := false}) only [coreStep, LinearMap.smul_apply, map_smul, inner_smul_right]
  rw [secondH_return e he N hN]
  ring

theorem firstCoefficient_return (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) (b : Branch) :
    firstCoefficient hT hbar P e N b = primitive (scalarRate hT hbar P) T+
      (N : ℂ)*(primitive (rateEntry hT hbar P e (firstIndex b.1) (firstIndex b.1)) T+
        primitive (rateEntry hT hbar P e (secondIndex b.2) (secondIndex b.2)) T) := by
  let K := actualK hT hbar P N
  let F := sourceFock e N b
  have hi : IntervalIntegrable (fun s : ℝ => K s F) volume 0 T :=
    (K.continuous.clm_apply continuous_const).intervalIntegrable _ _
  change inner ℂ F (∫ s in (0:ℝ)..T, K s F) = _
  have heIntegral := (innerSL ℂ F).intervalIntegral_comp_comm hi
  change (∫ s in (0:ℝ)..T, inner ℂ F _) = inner ℂ F (∫ s in (0:ℝ)..T, _) at heIntegral
  rw [← heIntegral]
  have heq : (fun s : ℝ => inner ℂ F (K s F)) = fun s =>
      scalarRate hT hbar P s+(N : ℂ)*
        (rateEntry hT hbar P e (firstIndex b.1) (firstIndex b.1) s+
         rateEntry hT hbar P e (secondIndex b.2) (secondIndex b.2) s) := by
    funext s
    rw [actualK_first_matrix hT hbar P e he N hN b s]
    change phaseRate hbar * wordOne e N (P.nu (BoundedVolterraEvolution.clip T hT s))
        (P.A (BoundedVolterraEvolution.clip T hT s)) b =
      phaseRate hbar * (P.nu (BoundedVolterraEvolution.clip T hT s) : ℂ) +
        (N : ℂ) * (phaseRate hbar * leftEntry e (P.A (BoundedVolterraEvolution.clip T hT s)) b +
          phaseRate hbar * rightEntry e (P.A (BoundedVolterraEvolution.clip T hT s)) b)
    unfold wordOne
    ring
  rw [heq, intervalIntegral.integral_add (by exact (scalarRate hT hbar P).continuous.intervalIntegrable _ _)
    (by exact (continuous_const.mul
      ((rateEntry hT hbar P e (firstIndex b.1) (firstIndex b.1)).continuous.add
        (rateEntry hT hbar P e (secondIndex b.2) (secondIndex b.2)).continuous)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((rateEntry hT hbar P e (firstIndex b.1) (firstIndex b.1)).continuous.intervalIntegrable _ _)
      ((rateEntry hT hbar P e (secondIndex b.2) (secondIndex b.2)).continuous.intervalIntegrable _ _)]
  rfl

private theorem secondCoefficient_orderedScalar (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (b : Branch) :
    secondCoefficient hT hbar P e N b = orderedScalar (actualK hT hbar P N) (sourceFock e N b) T := by
  let K := physicalGenerator hbar (N+N+4) P.nu P.A P.B P.C
  let F := sourceFock e N b
  have hi := (integrand hT K (firstOrdered hT hbar (N+N+4) P F)).continuous.intervalIntegrable (μ := volume) 0 T
  change inner ℂ F (∫ s in (0:ℝ)..T,
    integrand hT K (firstOrdered hT hbar (N+N+4) P F) s) = _
  have heIntegral := (innerSL ℂ F).intervalIntegral_comp_comm hi
  change (∫ s in (0:ℝ)..T, inner ℂ F _) = inner ℂ F (∫ s in (0:ℝ)..T, _) at heIntegral
  rw [← heIntegral]
  apply intervalIntegral.integral_congr
  intro s hs
  have hsT : s ∈ Window T := by simpa (config := {congrConsts := false}) only [uIcc_of_le hT] using hs
  have hclip : (BoundedVolterraEvolution.clip T hT s : ℝ)=s := congrArg Subtype.val (projIcc_of_mem hT hsT)
  change inner ℂ F (BoundedVolterraEvolution.extend hT K s (firstOrdered hT hbar (N+N+4) P F (BoundedVolterraEvolution.clip T hT s))) =
    inner ℂ F (BoundedVolterraEvolution.extend hT K s (∫ r in (0:ℝ)..s, BoundedVolterraEvolution.extend hT K r F))
  rw [firstOrdered_apply, hclip]

/-- Literal connected coefficient of the actual order-two source partial. -/
def connectedCoefficient (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) : ℂ :=
  alt (secondCoefficient hT hbar P e N)+det (firstCoefficient hT hbar P e N)

theorem firstCoefficient_alt_zero (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) :
    alt (firstCoefficient hT hbar P e N)=0 := by
  simp (config := {congrConsts := false}) only [alt, firstCoefficient_return hT hbar P e he N hN]
  ring

theorem connectedCoefficient_exchange (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) :
    connectedCoefficient hT hbar P e N = (N : ℂ)^2*alt (fun b =>
      primitive (rateEntry hT hbar P e (firstIndex b.1) (secondIndex b.2)) T*
      primitive (rateEntry hT hbar P e (secondIndex b.2) (firstIndex b.1)) T) := by
  let L (i : Fin 2) := rateEntry hT hbar P e (firstIndex i) (firstIndex i)
  let R (j : Fin 2) := rateEntry hT hbar P e (secondIndex j) (secondIndex j)
  let X (b : Branch) := rateEntry hT hbar P e (firstIndex b.1) (secondIndex b.2)
  let Y (b : Branch) := rateEntry hT hbar P e (secondIndex b.2) (firstIndex b.1)
  have hk (t s : ℝ) : alt (fun b => inner ℂ (sourceFock e N b)
      (actualK hT hbar P N t (actualK hT hbar P N s (sourceFock e N b)))) =
      (N : ℂ)^2*alt (fun b => L b.1 t*R b.2 s+L b.1 s*R b.2 t+X b t*Y b s+X b s*Y b t) := by
    have hi := instantaneous_connected_return e N (P.nu (BoundedVolterraEvolution.clip T hT t)) (P.nu (BoundedVolterraEvolution.clip T hT s))
      (P.A (BoundedVolterraEvolution.clip T hT t)) (P.A (BoundedVolterraEvolution.clip T hT s)) (P.C (BoundedVolterraEvolution.clip T hT t)) (P.C (BoundedVolterraEvolution.clip T hT s))
    simp (config := {congrConsts := false}) only [alt, actualK_two_matrix hT hbar P e he N hN] at hi ⊢
    simp (config := {congrConsts := false}) only [L,R,X,Y,rateEntry,ContinuousMap.coe_mk,
      leftEntry,rightEntry,diagonal,crossEntry,reverseEntry] at hi ⊢
    delta BoundedVolterraEvolution.extend
    simp (config := {congrConsts := false}) only [ContinuousMap.comp_apply]
    linear_combination (phaseRate hbar)^2 * hi
  have hi := connected_ordered_integral (actualK hT hbar P N) (sourceFock e N) (N : ℂ) L R X Y hk T
  change alt (fun b => orderedScalar _ _ T)=_ at hi
  simp_rw (config := {congrConsts := false}) [← secondCoefficient_orderedScalar hT hbar P e N] at hi
  unfold connectedCoefficient
  rw [hi]
  simp (config := {congrConsts := false}) only [alt, det, firstCoefficient_return hT hbar P e he N hN]
  dsimp [L,R,X,Y]
  ring

/-- Actual bounded one-particle time integral, with hbar retained once. -/
def sourceJ (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T) : OneOp :=
  (1/(hbar : ℂ)) • ∫ s in (0:ℝ)..T, BoundedVolterraEvolution.extend hT P.A s

private theorem sourceJ_matrix (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (a b : Fin 4) :
    inner ℂ (e a) (sourceJ hT hbar P (e b)) =
      (1/(hbar : ℂ))*(∫ s in (0:ℝ)..T, inner ℂ (e a) (BoundedVolterraEvolution.extend hT P.A s (e b))) := by
  let V : OneOp →L[ℂ] ℂ := (innerSL ℂ (e a)).comp (ContinuousLinearMap.apply ℂ OneParticle (e b))
  have hi : IntervalIntegrable (BoundedVolterraEvolution.extend hT P.A) volume 0 T :=
    (BoundedVolterraEvolution.extend hT P.A).continuous.intervalIntegrable 0 T
  change inner ℂ (e a) (((1/(hbar : ℂ)) • (∫ s in (0:ℝ)..T, BoundedVolterraEvolution.extend hT P.A s)) (e b)) = _
  rw [ContinuousLinearMap.smul_apply, inner_smul_right]
  exact congrArg (fun z : ℂ => (1/(hbar : ℂ))*z) (V.intervalIntegral_comp_comm hi).symm

private theorem primitiveRate_J (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (a b : Fin 4) :
    primitive (rateEntry hT hbar P e a b) T =
      -Complex.I*inner ℂ (e a) (sourceJ hT hbar P (e b)) := by
  change (∫ s in (0:ℝ)..T, phaseRate hbar * inner ℂ (e a) (BoundedVolterraEvolution.extend hT P.A s (e b))) = _
  rw [intervalIntegral.integral_const_mul, sourceJ_matrix]
  unfold phaseRate
  ring

private theorem sourceJ_hermitian (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (a b : Fin 4) :
    inner ℂ (e b) (sourceJ hT hbar P (e a)) =
      star (inner ℂ (e a) (sourceJ hT hbar P (e b))) := by
  have hp (s : ℝ) : inner ℂ (e b) (BoundedVolterraEvolution.extend hT P.A s (e a)) =
      star (inner ℂ (e a) (BoundedVolterraEvolution.extend hT P.A s (e b))) := by
    change inner ℂ (e b) (P.A (BoundedVolterraEvolution.clip T hT s) (e a)) =
      star (inner ℂ (e a) (P.A (BoundedVolterraEvolution.clip T hT s) (e b)))
    have hs : inner ℂ (P.A (BoundedVolterraEvolution.clip T hT s) (e b)) (e a) =
        inner ℂ (e b) (P.A (BoundedVolterraEvolution.clip T hT s) (e a)) :=
      (P.selfAdjointA (BoundedVolterraEvolution.clip T hT s)).isSymmetric (e b) (e a)
    rw [← hs]
    exact (inner_conj_symm (𝕜 := ℂ) (P.A (BoundedVolterraEvolution.clip T hT s) (e b)) (e a)).symm
  have hi : IntervalIntegrable (fun s : ℝ => inner ℂ (e a) (BoundedVolterraEvolution.extend hT P.A s (e b))) volume 0 T :=
    (by fun_prop : Continuous (fun s : ℝ => inner ℂ (e a) (BoundedVolterraEvolution.extend hT P.A s (e b)))).intervalIntegrable 0 T
  have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm hi
  change (∫ s in (0:ℝ)..T, star (inner ℂ (e a) (BoundedVolterraEvolution.extend hT P.A s (e b)))) =
    star (∫ s in (0:ℝ)..T, inner ℂ (e a) (BoundedVolterraEvolution.extend hT P.A s (e b))) at hc
  rw [sourceJ_matrix, sourceJ_matrix]
  simp_rw (config := {congrConsts := false}) [hp]
  rw [hc]
  simp (config := {congrConsts := false})

/-- Actual connected determinant coefficient, with no Gaussian dictionary.
All common/additive second-order physical pieces have canceled. -/
theorem connectedCoefficient_actual_J (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1 ≤ N) :
    connectedCoefficient hT hbar P e N = -(N : ℂ)^2*alt (fun b =>
      (‖inner ℂ (e (firstIndex b.1)) (sourceJ hT hbar P (e (secondIndex b.2)))‖^2 : ℂ)) := by
  rw [connectedCoefficient_exchange hT hbar P e he N hN]
  have hp (b : Branch) :
      primitive (rateEntry hT hbar P e (firstIndex b.1) (secondIndex b.2)) T*
        primitive (rateEntry hT hbar P e (secondIndex b.2) (firstIndex b.1)) T =
      -(‖inner ℂ (e (firstIndex b.1)) (sourceJ hT hbar P (e (secondIndex b.2)))‖^2 : ℂ) := by
    rw [primitiveRate_J, primitiveRate_J,
      sourceJ_hermitian hT hbar P e (firstIndex b.1) (secondIndex b.2)]
    calc
      _ = -(inner ℂ (e (firstIndex b.1)) (sourceJ hT hbar P (e (secondIndex b.2))) *
          star (inner ℂ (e (firstIndex b.1)) (sourceJ hT hbar P (e (secondIndex b.2))))) := by
        ring_nf
        simp (config := {congrConsts := false}) [Complex.I_sq]
      _ = _ := by
        change -(_ * (starRingEnd ℂ) _) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
  rw [congrArg alt (funext hp)]
  simp (config := {congrConsts := false}) only [alt]
  ring

def weight (z : Branch → ℂ) : ℝ :=
  ‖z (0,0)‖^2+‖z (1,1)‖^2+‖z (0,1)‖^2+‖z (1,0)‖^2

abbrev TaggedFock := PiLp 2 (fun _ : Branch => Fock)

/-- The original four orthogonal tags, each carrying its actual evolved
N/N preparation. The successful projection is controlled by the same tag. -/
def taggedOutput (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) : TaggedFock :=
  WithLp.toLp 2 (fun b => (1/2:ℂ) •
    sourceEvolution hT hbar hhbar (scaleCoefficients g P) (terminalPoint T hT) (sourceFock e N b))

def matchedProjection (e : Fin 4 → OneParticle) (N : ℕ) (v : TaggedFock) : Spin :=
  WithLp.toLp 2 (fun b => inner ℂ (sourceFock e N b) (v b))

def successfulSpin (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) : Spin :=
  matchedProjection e N (taggedOutput hT hbar hhbar P e N g)

theorem taggedOutput_normalized (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (g : ℝ) :
    ‖taggedOutput hT hbar hhbar P e N g‖^2=1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp (config := {congrConsts := false}) only [taggedOutput, PiLp.toLp_apply, norm_smul, sourceEvolution_norm,
    sourceFock_norm e he N, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

theorem successfulSpin_apply (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) (b : Branch) :
    successfulSpin hT hbar hhbar P e N g b = amplitude hT hbar hhbar P e N g b/2 := by
  simp (config := {congrConsts := false}) only [successfulSpin, matchedProjection, taggedOutput, PiLp.toLp_apply,
    inner_smul_right, amplitude]
  ring

theorem successfulSpin_weight (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) :
    ‖successfulSpin hT hbar hhbar P e N g‖^2 = weight (amplitude hT hbar hhbar P e N g)/4 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp (config := {congrConsts := false}) only [successfulSpin_apply, norm_div, Complex.norm_ofNat,
    Fintype.sum_prod_type, Fin.sum_univ_two, weight]
  ring

theorem successfulSpin_probability_bounds (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (g : ℝ) :
    0 ≤ ‖successfulSpin hT hbar hhbar P e N g‖^2 ∧
      ‖successfulSpin hT hbar hhbar P e N g‖^2 ≤ 1 := by
  have hb (b : Branch) : ‖amplitude hT hbar hhbar P e N g b‖ ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (sourceFock e N b)
      (sourceEvolution hT hbar hhbar (scaleCoefficients g P) (terminalPoint T hT) (sourceFock e N b))
    simpa (config := {congrConsts := false}) only [amplitude, sourceEvolution_norm, sourceFock_norm e he N b, one_mul] using h
  constructor
  · exact sq_nonneg _
  · rw [successfulSpin_weight]
    have h0 := hb (0,0); have h1 := hb (1,1); have h2 := hb (0,1); have h3 := hb (1,0)
    unfold weight
    nlinarith [norm_nonneg (amplitude hT hbar hhbar P e N g (0,0)),
      norm_nonneg (amplitude hT hbar hhbar P e N g (1,1)),
      norm_nonneg (amplitude hT hbar hhbar P e N g (0,1)),
      norm_nonneg (amplitude hT hbar hhbar P e N g (1,0))]

def normalizedSpin (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) : Spin :=
  ((1/‖successfulSpin hT hbar hhbar P e N g‖:ℝ):ℂ) • successfulSpin hT hbar hhbar P e N g

def nativeNegativity (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) : ℝ :=
  negativity (TwoQubit.partialTranspose
    (ActualSourceOperationReturn.PureNegativity.pureMatrix (normalizedSpin hT hbar hhbar P e N g)))

theorem normalizedSpin_norm (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ)
    (hp : 0 < weight (amplitude hT hbar hhbar P e N g)) :
    ‖normalizedSpin hT hbar hhbar P e N g‖=1 := by
  have hn : ‖successfulSpin hT hbar hhbar P e N g‖ ≠ 0 := by
    intro hz
    have hs := successfulSpin_weight hT hbar hhbar P e N g
    rw [hz] at hs
    nlinarith
  rw [normalizedSpin, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/‖successfulSpin hT hbar hhbar P e N g‖)]
  exact div_mul_cancel₀ 1 hn

def conditionalDensity (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ)
    (hp : 0 < weight (amplitude hT hbar hhbar P e N g)) : Density (Fin 4) :=
  ActualSourceOperationReturn.PureNegativity.pureState
    (normalizedSpin hT hbar hhbar P e N g) (normalizedSpin_norm hT hbar hhbar P e N g hp)

theorem nativeNegativity_density (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ)
    (hp : 0 < weight (amplitude hT hbar hhbar P e N g)) :
    nativeNegativity hT hbar hhbar P e N g = negativity (TwoQubit.partialTranspose
      (conditionalDensity hT hbar hhbar P e N g hp).matrix) := rfl

/-- Earned positive Born success is the hypothesis permitting the native
pure-state law. No spectral or trace-norm theory is rebuilt here. -/
theorem nativeNegativity_return (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar) (P : Coefficients T)
    (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ)
    (hp : 0 < weight (amplitude hT hbar hhbar P e N g)) :
    nativeNegativity hT hbar hhbar P e N g =
      ‖det (amplitude hT hbar hhbar P e N g)‖/weight (amplitude hT hbar hhbar P e N g) := by
  rw [nativeNegativity, ActualSourceOperationReturn.PureNegativity.pure_negativity _
    (normalizedSpin_norm hT hbar hhbar P e N g hp)]
  let s := successfulSpin hT hbar hhbar P e N g
  have hn : ‖s‖ ≠ 0 := by
    intro hz
    have hs := successfulSpin_weight hT hbar hhbar P e N g
    change ‖s‖^2=_ at hs
    rw [hz] at hs
    nlinarith
  have hd : ActualFreeOccupationReturn.spinDet (normalizedSpin hT hbar hhbar P e N g) =
      (((1/‖s‖:ℝ):ℂ)^2/4)*det (amplitude hT hbar hhbar P e N g) := by
    simp (config := {congrConsts := false}) only [ActualFreeOccupationReturn.spinDet, normalizedSpin, PiLp.smul_apply,
      successfulSpin_apply, smul_eq_mul, det]
    ring
  rw [hd, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 1/‖s‖), Complex.norm_ofNat]
  have hw := successfulSpin_weight hT hbar hhbar P e N g
  change ‖s‖^2=_ at hw
  rw [show weight (amplitude hT hbar hhbar P e N g)=4*‖s‖^2 by linarith]
  field_simp [hn]

private def secondJet (f : ℝ → ℂ) (a : ℂ) (g : ℝ) : ℂ :=
  (f g-1-(g:ℂ)*a)/(g:ℂ)^2

private theorem jet_reconstruct (f : ℝ → ℂ) (a : ℂ) (g : ℝ) (hg : g ≠ 0) :
    f g=1+(g:ℂ)*a+(g:ℂ)^2*secondJet f a g := by
  have hgC : (g:ℂ) ≠ 0 := by exact_mod_cast hg
  unfold secondJet
  field_simp [hgC] <;> ring

private theorem eventually_small : ∀ᶠ g : ℝ in 𝓝 0, |g| ≤ 1 := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1)] with g hg
  have hlt : |g| < 1 := by simpa (config := {congrConsts := false}) only [Metric.mem_ball, Real.dist_eq, sub_zero] using hg
  exact hlt.le

private theorem amplitude_jet_tendsto (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (b : Branch) :
    Tendsto (secondJet (fun g => amplitude hT hbar hhbar P e N g b)
      (firstCoefficient hT hbar P e N b)) (𝓝[≠] (0:ℝ))
      (𝓝 (secondCoefficient hT hbar P e N b)) := by
  let f := fun g => amplitude hT hbar hhbar P e N g b
  let a := firstCoefficient hT hbar P e N b
  let c := secondCoefficient hT hbar P e N b
  let C := cubicBudget hbar P e N b
  have hb : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖secondJet f a g-c‖ ≤ C*|g| := by
    filter_upwards [eventually_small.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with g hg hg0
    have hgn : g ≠ 0 := by simpa using hg0
    have hgC : (g:ℂ) ≠ 0 := by exact_mod_cast hgn
    have h := amplitude_cubic hT hbar hhbar P e he N g hg b
    have heq : secondJet f a g-c=(f g-(1+(g:ℂ)*a+(g:ℂ)^2*c))/(g:ℂ)^2 := by
      unfold secondJet
      field_simp [hgC] <;> ring
    rw [heq, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (|g|^3*C)/|g|^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
      _ = C*|g| := by
        have hga : |g| ≠ 0 := abs_ne_zero.mpr hgn
        field_simp [hga] <;> ring
  have hC : Tendsto (fun g : ℝ => C*|g|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).const_mul C
  have hz := squeeze_zero_norm' hb hC
  simpa (config := {congrConsts := false}) only [sub_add_cancel, zero_add] using hz.add_const c

private def jetPolynomial (a : Branch → ℂ) (p : ℂ × (Branch → ℂ)) : ℂ :=
  alt p.2+det a+p.1*(a (0,0)*p.2 (1,1)+p.2 (0,0)*a (1,1)-
    a (0,1)*p.2 (1,0)-p.2 (0,1)*a (1,0))+p.1^2*det p.2

private theorem determinant_jet_identity (z a r : Branch → ℂ) (g : ℂ) (hg : g ≠ 0)
    (hz : ∀ b, z b=1+g*a b+g^2*r b) (ha : alt a=0) :
    det z/g^2=jetPolynomial a (g,r) := by
  simp (config := {congrConsts := false}) only [det, hz, jetPolynomial, alt]
  field_simp [hg]
  dsimp [alt] at ha
  linear_combination g*ha

/-- Actual divided connected determinant tends to its independently earned
coefficient; the scalar jets come from amplitude_cubic above. -/
theorem actual_determinant_second_limit (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun g : ℝ => det (amplitude hT hbar hhbar P e N g)/(g:ℂ)^2)
      (𝓝[≠] 0) (𝓝 (connectedCoefficient hT hbar P e N)) := by
  let a := firstCoefficient hT hbar P e N
  let r := fun g b => secondJet (fun z => amplitude hT hbar hhbar P e N z b) (a b) g
  have hr : Tendsto r (𝓝[≠] (0:ℝ)) (𝓝 (secondCoefficient hT hbar P e N)) :=
    tendsto_pi_nhds.2 (fun b => amplitude_jet_tendsto hT hbar hhbar P e he N b)
  have hg : Tendsto (fun g : ℝ => (g:ℂ)) (𝓝[≠] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hp : Continuous (jetPolynomial a) := by unfold jetPolynomial alt det; fun_prop
  have hlim := hp.continuousAt.tendsto.comp (hg.prodMk_nhds hr)
  have heq : (fun g : ℝ => jetPolynomial a ((g:ℂ),r g)) =ᶠ[𝓝[≠] 0]
      fun g => det (amplitude hT hbar hhbar P e N g)/(g:ℂ)^2 := by
    filter_upwards [self_mem_nhdsWithin] with g hg0
    have hgn : g ≠ 0 := by simpa using hg0
    exact (determinant_jet_identity _ a (r g) (g:ℂ) (by exact_mod_cast hgn)
      (fun b => jet_reconstruct _ _ g hgn)
      (firstCoefficient_alt_zero hT hbar P e he N hN)).symm
  simpa (config := {congrConsts := false}) only [jetPolynomial, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
    connectedCoefficient] using hlim.congr' heq

private theorem amplitude_tendsto_one (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (b : Branch) :
    Tendsto (fun g => amplitude hT hbar hhbar P e N g b) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  let a := firstCoefficient hT hbar P e N b
  let r := secondJet (fun g => amplitude hT hbar hhbar P e N g b) a
  have hr := amplitude_jet_tendsto hT hbar hhbar P e he N b
  have hg : Tendsto (fun g : ℝ => (g:ℂ)) (𝓝[≠] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun _ : ℝ => (1 : ℂ)) (𝓝[≠] 0) (𝓝 1) := tendsto_const_nhds
  have h := (h1.add (hg.mul_const a)).add ((hg.pow 2).mul hr)
  apply (show Tendsto (fun g : ℝ => 1+(g:ℂ)*a+(g:ℂ)^2*r g) _ (𝓝 1) by simpa using h).congr'
  filter_upwards [self_mem_nhdsWithin] with g hg0
  have hgn : g ≠ 0 := by simpa using hg0
  exact (jet_reconstruct _ a g hgn).symm

private theorem weight_tendsto_four (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) :
    Tendsto (fun g => weight (amplitude hT hbar hhbar P e N g)) (𝓝[≠] (0:ℝ)) (𝓝 4) := by
  have h b := (amplitude_tendsto_one hT hbar hhbar P e he N b).norm.pow 2
  simpa (config := {congrConsts := false}) only [weight, norm_one, one_pow,
    show ((1:ℝ)+1+1+1)=4 by norm_num] using (((h (0,0)).add (h (1,1))).add (h (0,1))).add (h (1,0))

/-- The actual tagged Born event is earned before any division or native
pure-state invocation. It tends to one at fixed source regulators. -/
theorem actual_success_eventually_positive (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) :
    ∀ᶠ g : ℝ in 𝓝[≠] 0, 0 < ‖successfulSpin hT hbar hhbar P e N g‖^2 := by
  have h := (weight_tendsto_four hT hbar hhbar P e he N).eventually
    (isOpen_Ioi.mem_nhds (by norm_num : (4:ℝ) ∈ Ioi 0))
  filter_upwards [h] with g hg
  rw [successfulSpin_weight]
  exact div_pos hg (by norm_num)

/-- Fixed-regulator actual full-source native normalized negativity return.
The coefficient is independently identified with -N^2 Delta|J|^2 above. -/
theorem actual_native_second_limit (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun g : ℝ => nativeNegativity hT hbar hhbar P e N g/g^2)
      (𝓝[≠] 0) (𝓝 (‖connectedCoefficient hT hbar P e N‖/4)) := by
  have hd := (actual_determinant_second_limit hT hbar hhbar P e he N hN).norm
  have hw := weight_tendsto_four hT hbar hhbar P e he N
  have hlim := hd.div hw (by norm_num : (4:ℝ) ≠ 0)
  have hp := actual_success_eventually_positive hT hbar hhbar P e he N
  apply hlim.congr'
  filter_upwards [hp, self_mem_nhdsWithin] with g hg hg0
  have hgn : g ≠ 0 := by simpa using hg0
  have hweight : 0 < weight (amplitude hT hbar hhbar P e N g) := by
    rw [successfulSpin_weight] at hg
    linarith
  change ‖det (amplitude hT hbar hhbar P e N g)/(g:ℂ)^2‖ /
    weight (amplitude hT hbar hhbar P e N g) = nativeNegativity hT hbar hhbar P e N g / g^2
  rw [nativeNegativity_return hT hbar hhbar P e N g hweight,
    norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp [hgn, ne_of_gt hweight]

theorem actual_native_J_second_limit (hT : 0 ≤ T) (hbar : ℝ) (hhbar : 0 < hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1 ≤ N) :
    Tendsto (fun g : ℝ => nativeNegativity hT hbar hhbar P e N g/g^2)
      (𝓝[≠] 0) (𝓝 (‖-(N:ℂ)^2*alt (fun b =>
        (‖inner ℂ (e (firstIndex b.1)) (sourceJ hT hbar P (e (secondIndex b.2)))‖^2 : ℂ))‖/4)) := by
  rw [← connectedCoefficient_actual_J hT hbar P e he N hN]
  exact actual_native_second_limit hT hbar hhbar P e he N hN

/-- Concrete per-unit-strength fixed-regulator source. The accepted Riesz/
Bochner operators earn continuous full A/B and Hilbert C paths and their
self-adjointness. Real g enters ONCE through scaleCoefficients afterward. -/
def actualSourceCoefficients {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi : ActualPhysicalSourceKernel.Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0 ≤ chi k ∧ chi k ≤ 1) (hbar : ℝ)
    (Phi1 : ActualPhysicalSourceKernel.Space → ℝ) (hPhi : Integrable Phi1) : Coefficients T where
  nu := ContinuousMap.const (Window T) 0
  A := ⟨fun t => ActualSourceTensorIntegral.numberOperator (c := c) (Lambda := Lambda)
      hmu chi hchi hbar Phi1 t,
    ((ActualSourceTensorIntegral.coefficients_norm_continuous (c := c) (Lambda := Lambda)
      hmu hLambda chi hchi hchi01 hbar Phi1 hPhi).1).comp continuous_subtype_val⟩
  B := ⟨fun t => ActualSourceTensorIntegral.antiparticleOperator (c := c) (Lambda := Lambda)
      hmu chi hchi hbar Phi1 t,
    ((ActualSourceTensorIntegral.coefficients_norm_continuous (c := c) (Lambda := Lambda)
      hmu hLambda chi hchi hchi01 hbar Phi1 hPhi).1).comp continuous_subtype_val⟩
  C := ⟨fun t => ActualSourceTensorIntegral.pairTensor (c := c) (Lambda := Lambda)
      hmu chi hchi hbar Phi1 t,
    ((ActualSourceTensorIntegral.coefficients_norm_continuous (c := c) (Lambda := Lambda)
      hmu hLambda chi hchi hchi01 hbar Phi1 hPhi).2).comp continuous_subtype_val⟩
  selfAdjointA := fun t => ActualSourceTensorIntegral.numberOperator_selfAdjoint
    (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi1 hPhi t
  selfAdjointB := fun t => ActualSourceTensorIntegral.numberOperator_selfAdjoint
    (c := c) (Lambda := Lambda) hmu hLambda chi hchi hchi01 hbar Phi1 hPhi t

end SixBirdsQGGR.Literature.ActualConnectedSourceReturn
end

/-! P6425 SOURCE CANDIDATE / UNCOMPILED. The actual sourceJ is identified
with the literal full-dispersion number insertion, on unchanged L2 modes.
ROOT alone qualifies this module and its pending connected-return parent.
The physical nonzero-family return is hand evidence in DERIVATION.md. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology
open MeasureTheory Set

namespace SixBirdsQGGR.Literature.ActualConnectedSourceReturn.Physical
open ActualFiniteModeFockIdentification
open ActualPhysicalSourceKernel hiding OneParticle
open ActualPhysicalModeCompression DimensionIndependentPhysicalSectors
open BoundedVolterraEvolution ActualOccupationEvolutionLimit
open ActualConnectedSourceReturn

variable {T c mu Lambda : ℝ}

/-- Exact literal number-kernel return, for EVERY original full-L2 input
pair. No prepared-mode smoothing or source-entry data are introduced. -/
theorem sourceJ_numberCoefficient (hT : 0 ≤ T) (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k, 0 ≤ chi k ∧ chi k ≤ 1)
    (hbar : ℝ) (Phi1 : Space → ℝ) (hPhi : Integrable Phi1) (f g : OneParticle) :
    inner ℂ f (sourceJ hT hbar (actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar Phi1 hPhi) g) =
      (1/(hbar : ℂ)) * ∫ t in (0:ℝ)..T,
        numberCoefficient c hbar mu Lambda chi Phi1 t f g := by
  let P := actualSourceCoefficients (c := c) (T := T)
    hmu hLambda chi hchi hchi01 hbar Phi1 hPhi
  let E : (OneParticle →L[ℂ] OneParticle) →L[ℂ] ℂ :=
    (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ OneParticle g)
  have hi : IntervalIntegrable (BoundedVolterraEvolution.extend hT P.A) volume 0 T :=
    (BoundedVolterraEvolution.extend hT P.A).continuous.intervalIntegrable 0 T
  change inner ℂ f (((1/(hbar : ℂ)) • (∫ t in (0:ℝ)..T, BoundedVolterraEvolution.extend hT P.A t)) g) = _
  rw [ContinuousLinearMap.smul_apply, inner_smul_right]
  have he := E.intervalIntegral_comp_comm hi
  change (∫ t in (0:ℝ)..T, inner ℂ f (BoundedVolterraEvolution.extend hT P.A t g)) =
    inner ℂ f ((∫ t in (0:ℝ)..T, BoundedVolterraEvolution.extend hT P.A t) g) at he
  rw [← he]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have htT : t ∈ Window T := by simpa (config := {congrConsts := false}) only [uIcc_of_le hT] using ht
  have hclip : BoundedVolterraEvolution.clip T hT t = (⟨t,htT⟩ : Window T) := projIcc_of_mem hT htT
  change inner ℂ f (ActualSourceTensorIntegral.numberOperator (c := c) (Lambda := Lambda)
    hmu chi hchi hbar Phi1 (BoundedVolterraEvolution.clip T hT t) g) = numberCoefficient c hbar mu Lambda chi Phi1 t f g
  rw [hclip]
  exact ActualSourceTensorIntegral.numberOperator_matrix (c := c) (Lambda := Lambda)
    hmu hLambda chi hchi hchi01 hbar Phi1 hPhi t f g

/-- The same return in the actual full-frequency momentum-kernel form.
numberDensity contains the original omega_k omega_l - mu^2/2 symbol,
the two field cutoff factors and the literal potential Fourier transform. -/
theorem sourceJ_momentum (hT : 0 ≤ T) (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi : Space → ℝ) (hchi : Continuous chi) (hchi01 : ∀ k, 0 ≤ chi k ∧ chi k ≤ 1)
    (hbar : ℝ) (Phi1 : Space → ℝ) (hPhi : Integrable Phi1) (f g : OneParticle) :
    inner ℂ f (sourceJ hT hbar (actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar Phi1 hPhi) g) =
      (1/(hbar : ℂ)) * ∫ t in (0:ℝ)..T,
        ∫ p, numberDensity c hbar mu chi Phi1 t f g p
          ∂(cutMeasure Lambda).prod (cutMeasure Lambda) := by
  have h := sourceJ_numberCoefficient (c := c) hT hmu hLambda chi hchi hchi01 hbar Phi1 hPhi f g
  exact h

/-- Exact actual spatial pi/mass insertion with prefactor 2/c^2.
The potential Phi1 has UNIT source strength; real g is supplied once to
the evolution through scaleCoefficients, as in the connected parent. -/
theorem sourceJ_spatial (hT : 0 ≤ T) (hc : 0 < c) (hmu : 0 < mu)
    (hLambda : 0 ≤ Lambda) (chi : Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0 ≤ chi k ∧ chi k ≤ 1) (hbar : ℝ) (hhbar : 0 < hbar)
    (Phi1 : Space → ℝ) (hPhi : Integrable Phi1) (f g : OneParticle) :
    inner ℂ f (sourceJ hT hbar (actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar Phi1 hPhi) g) =
      (2/(c:ℂ)^2) * ∫ t in (0:ℝ)..T, ∫ x, (Phi1 x : ℂ) *
        (star (wProfile c mu Lambda chi f t x)*wProfile c mu Lambda chi g t x -
          (mu^2/2 : ℂ)*star (uProfile c mu Lambda chi f t x)*uProfile c mu Lambda chi g t x) := by
  rw [sourceJ_numberCoefficient (c := c) hT hmu hLambda chi hchi hchi01 hbar Phi1 hPhi f g]
  simp_rw (config := {congrConsts := false}) [numberCoefficient_spatial hmu hLambda chi Phi1 hchi hPhi hchi01 f g]
  rw [intervalIntegral.integral_const_mul]
  have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hhC : (hbar:ℂ) ≠ 0 := by exact_mod_cast hhbar.ne'
  unfold prefactor
  push_cast
  field_simp [hcC, hhC] <;> ring

end SixBirdsQGGR.Literature.ActualConnectedSourceReturn.Physical
end
