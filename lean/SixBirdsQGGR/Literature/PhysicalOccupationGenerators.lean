import SixBirdsQGGR.Literature.PhysicalOccupationDomains
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! P6394 SOURCE CANDIDATE. Uniform occupation generators on the SAME
physical Fock. ROOT alone compiles. No propagator is an input or output. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped TensorProduct InnerProductSpace BigOperators Topology ENNReal
open UniformSpace Filter
namespace SixBirdsQGGR.Literature.PhysicalOccupationGenerators
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains

local instance generatorFockNormed : NormedAddCommGroup Fock := domainFockNormed
local instance generatorFockSeminormed : SeminormedAddCommGroup Fock := domainFockSeminormed
local instance generatorFockAddGroup : AddCommGroup Fock := domainFockAddGroup
local instance generatorFockAddMonoid : AddCommMonoid Fock := domainFockAddMonoid
local instance generatorFockInner : InnerProductSpace ℂ Fock := domainFockInner
local instance generatorFockComplex : NormedSpace ℂ Fock := domainFockComplex
local instance generatorFockModule : Module ℂ Fock := domainFockModule
local instance generatorFockReal : NormedSpace ℝ Fock := domainFockReal
local instance generatorFockRealModule : Module ℝ Fock := domainFockRealModule
local instance generatorSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := domainSectorInner n m
local instance generatorSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := domainSectorComplex n m
local instance generatorSectorModule (n m : ℕ) : Module ℂ (Sector n m) := domainSectorModule n m
local instance generatorCoreModule : Module ℂ Core := domainCoreModule
local instance generatorDecidableNonzero (p : Index) (x : Fiber p) : Decidable (x ≠ 0) := domainDecidableNonzero p x

local instance generatorSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance generatorSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance generatorCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance generatorPairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance generatorPairModule : Module ℂ PairTensor := physicalPairModule

section TensorAdjoints
variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']

/-- Adjointness of bounded maps on the ACTUAL completed Hilbert tensor. -/
theorem tensorMap_inner (A : E →L[ℂ] E') (B : F →L[ℂ] F')
    (x : HilbertTensor.T E F) (y : HilbertTensor.T E' F') :
    inner ℂ (HilbertTensor.map A B x) y =
      inner ℂ x (HilbertTensor.map A.adjoint B.adjoint y) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [Completion.coe_zero,map_zero,inner_zero_left]
    | add x z hx hz =>
      simp only [Completion.coe_add,map_add,inner_add_left,hx,hz]
    | tmul a b =>
      induction y using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih y =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [Completion.coe_zero,map_zero,inner_zero_right]
        | add x z hx hz =>
          simp only [Completion.coe_add,map_add,inner_add_right,hx,hz]
        | tmul c d =>
          simp only [HilbertTensor.map_coe,TensorProduct.map_tmul,
            Completion.inner_coe,TensorProduct.inner_tmul]
          change inner ℂ (A a) c * inner ℂ (B b) d =
            inner ℂ a (A.adjoint c) * inner ℂ b (B.adjoint d)
          simp only [ContinuousLinearMap.adjoint_inner_right]

theorem tensorMap_adjoint (A : E →L[ℂ] E') (B : F →L[ℂ] F') :
    (HilbertTensor.map A B).adjoint = HilbertTensor.map A.adjoint B.adjoint := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,tensorMap_inner]

end TensorAdjoints

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

private theorem rawOneBody_succ_value (A : OneParticle →L[ℂ] OneParticle) (n : ℕ) :
    rawOneBody A (n+1) = (powerStep n).toLinearIsometry.toContinuousLinearMap.comp
      ((HilbertTensor.map A (ContinuousLinearMap.id ℂ (CompletedPower n)) +
        HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle) (rawOneBody A n)).comp
          (powerStep n).symm.toLinearIsometry.toContinuousLinearMap) := rfl

/-- The intrinsic tensor-placement sums inherit the TRUE one-body adjoint,
proved by their recursive construction rather than an H-symmetry premise. -/
theorem rawOneBody_adjoint (A : OneParticle →L[ℂ] OneParticle) (n : ℕ) :
    (rawOneBody A n).adjoint = rawOneBody A.adjoint n := by
  induction n with
  | zero => simp [rawOneBody]
  | succ n ih =>
    rw [rawOneBody_succ_value,rawOneBody_succ_value]
    simp only [ContinuousLinearMap.adjoint_comp,map_add,tensorMap_adjoint,
      ih,ContinuousLinearMap.adjoint_id,
      LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
      LinearIsometryEquiv.adjoint_eq_symm,LinearIsometryEquiv.symm_symm] <;> ext x <;> rfl

theorem oneBodyDegree_adjoint (A : OneParticle →L[ℂ] OneParticle) (n : ℕ) :
    (oneBodyDegree n A).adjoint=oneBodyDegree n A.adjoint := by
  delta oneBodyDegree
  simp only [ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjection,rawOneBody_adjoint]
  ext x
  rfl

theorem oneBodyA_adjoint (A : OneParticle →L[ℂ] OneParticle) (n m : ℕ) :
    (oneBodyA n m A).adjoint=oneBodyA n m A.adjoint := by
  delta oneBodyA
  simp only [tensorMap_adjoint,oneBodyDegree_adjoint,ContinuousLinearMap.adjoint_id]

theorem oneBodyB_adjoint (B : OneParticle →L[ℂ] OneParticle) (n m : ℕ) :
    (oneBodyB n m B).adjoint=oneBodyB n m B.adjoint := by
  delta oneBodyB
  simp only [tensorMap_adjoint,oneBodyDegree_adjoint,ContinuousLinearMap.adjoint_id]

/-- Actual full finite-sector quadratic, with both pair shifts. -/
def hFinite (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) : Core →ₗ[ℂ] Core :=
  (nu:ℂ) • LinearMap.id + oneBodyAFinite A + oneBodyBFinite B + pairPlusFinite C + pairMinusFinite C

def hSize (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) : ℝ :=
  |nu|+‖A‖+‖B‖+2*‖C‖

theorem hSize_nonneg (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    0≤hSize nu A B C := by unfold hSize; positivity

theorem hFinite_embedding (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    finiteEmbedding.comp (hFinite nu A B C)=quadraticCore nu A B C := by
  delta quadraticCore
  simp only [hFinite,LinearMap.comp_add,LinearMap.comp_smul,
    LinearMap.comp_id,oneBodyAFinite_embedding,oneBodyBFinite_embedding,
    pairPlusFinite_embedding,pairMinusFinite_embedding]

/-- Explicit core pairing extension: finite-sector density is used only
AFTER the physical sector adjoint formulas have been established. -/
private theorem pairing_from_single (L M : Core →ₗ[ℂ] Fock)
    (h : ∀ p q (x : Fiber p) (y : Fiber q),
      inner ℂ (L (DFinsupp.single p x)) (finiteEmbedding (DFinsupp.single q y)) =
      inner ℂ (finiteEmbedding (DFinsupp.single p x)) (M (DFinsupp.single q y)))
    (v w : Core) : inner ℂ (L v) (finiteEmbedding w)=inner ℂ (finiteEmbedding v) (M w) := by
  have hs (p : Index) (x : Fiber p) (u : Core) :
      inner ℂ (L (DFinsupp.single p x)) (finiteEmbedding u) =
        inner ℂ (finiteEmbedding (DFinsupp.single p x)) (M u) := by
    induction u using DFinsupp.induction with
    | h0 => simp only [map_zero,inner_zero_right]
    | @ha q y u hq hy ih =>
      simp only [map_add,inner_add_right,h p q x y,ih]
  induction v using DFinsupp.induction with
  | h0 => simp only [map_zero,inner_zero_left]
  | @ha p x v hp hx ih =>
    simp only [map_add,inner_add_left,hs,ih]

theorem oneBodyACore_adjoint (A : OneParticle →L[ℂ] OneParticle) (v w : Core) :
    inner ℂ (oneBodyACore A v) (finiteEmbedding w)=
      inner ℂ (finiteEmbedding v) (oneBodyACore A.adjoint w) := by
  apply pairing_from_single
  intro p q x y
  simp only [oneBodyACore,DFinsupp.lsum_single,LinearMap.comp_apply,finiteEmbedding_single]
  change inner ℂ (sectorInclusion p.1 p.2 (oneBodyA p.1 p.2 A x))
      (sectorInclusion q.1 q.2 y) =
    inner ℂ (sectorInclusion p.1 p.2 x)
      (sectorInclusion q.1 q.2 (oneBodyA q.1 q.2 A.adjoint y))
  by_cases hpq : p=q
  · subst q
    rw [LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,
      ← oneBodyA_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right (oneBodyA p.1 p.2 A) x y).symm
  · exact (sector_orthogonal p q hpq (oneBodyA p.1 p.2 A x) y).trans
      (sector_orthogonal p q hpq x (oneBodyA q.1 q.2 A.adjoint y)).symm

theorem oneBodyBCore_adjoint (B : OneParticle →L[ℂ] OneParticle) (v w : Core) :
    inner ℂ (oneBodyBCore B v) (finiteEmbedding w)=
      inner ℂ (finiteEmbedding v) (oneBodyBCore B.adjoint w) := by
  apply pairing_from_single
  intro p q x y
  simp only [oneBodyBCore,DFinsupp.lsum_single,LinearMap.comp_apply,finiteEmbedding_single]
  change inner ℂ (sectorInclusion p.1 p.2 (oneBodyB p.1 p.2 B x))
      (sectorInclusion q.1 q.2 y) =
    inner ℂ (sectorInclusion p.1 p.2 x)
      (sectorInclusion q.1 q.2 (oneBodyB q.1 q.2 B.adjoint y))
  by_cases hpq : p=q
  · subst q
    rw [LinearIsometry.inner_map_map,LinearIsometry.inner_map_map,
      ← oneBodyB_adjoint]
    exact (ContinuousLinearMap.adjoint_inner_right (oneBodyB p.1 p.2 B) x y).symm
  · exact (sector_orthogonal p q hpq (oneBodyB p.1 p.2 B x) y).trans
      (sector_orthogonal p q hpq x (oneBodyB q.1 q.2 B.adjoint y)).symm

/-- True physical core adjoint return for the two independent pair shifts. -/
theorem pairCore_adjoint (C : PairTensor) (v w : Core) :
    inner ℂ (pairPlusCore C v) (finiteEmbedding w)=
      inner ℂ (finiteEmbedding v) (pairMinusCore C w) := by
  apply pairing_from_single
  intro p q x y
  rcases p with ⟨n,m⟩
  rcases q with ⟨r,s⟩
  simp only [pairPlusCore,pairMinusCore,DFinsupp.lsum_single,
    LinearMap.comp_apply,finiteEmbedding_single]
  change inner ℂ (sectorInclusion (n+1) (m+1) (pairCreate n m C x))
      (sectorInclusion r s y) =
    inner ℂ (sectorInclusion n m x) ((pairMinusToFock C (r,s)) y)
  cases r with
  | zero =>
    change inner ℂ (sectorInclusion (n+1) (m+1) (pairCreate n m C x))
      (sectorInclusion 0 s y) = inner ℂ (sectorInclusion n m x) (0 : Fock)
    rw [inner_zero_right]
    exact sector_orthogonal (n+1,m+1) (0,s)
      (by intro he; have hn := congrArg Prod.fst he; omega) (pairCreate n m C x) y
  | succ r =>
    cases s with
    | zero =>
      change inner ℂ (sectorInclusion (n+1) (m+1) (pairCreate n m C x))
        (sectorInclusion (r+1) 0 y) = inner ℂ (sectorInclusion n m x) (0 : Fock)
      rw [inner_zero_right]
      exact sector_orthogonal (n+1,m+1) (r+1,0)
        (by intro he; have hm := congrArg Prod.snd he; omega) (pairCreate n m C x) y
    | succ s =>
      change inner ℂ (sectorInclusion (n+1) (m+1) (pairCreate n m C x))
          (sectorInclusion (r+1) (s+1) y) =
        inner ℂ (sectorInclusion n m x) (sectorInclusion r s (pairAnnihilateSucc r s C y))
      by_cases h : (n,m)=(r,s)
      · have hn : n=r := congrArg Prod.fst h
        have hm : m=s := congrArg Prod.snd h
        subst r
        subst s
        rw [LinearIsometry.inner_map_map,LinearIsometry.inner_map_map]
        exact pairAnnihilate_adjoint n m C x y
      · have hshift : (n+1,m+1) ≠ (r+1,s+1) := by
          intro he
          apply h
          exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst he))
            (Nat.add_right_cancel (congrArg Prod.snd he))
        exact (sector_orthogonal (n+1,m+1) (r+1,s+1) hshift
          (pairCreate n m C x) y).trans
            (sector_orthogonal (n,m) (r,s) h x (pairAnnihilateSucc r s C y)).symm

theorem pairCore_adjoint_reverse (C : PairTensor) (v w : Core) :
    inner ℂ (pairMinusCore C v) (finiteEmbedding w)=
      inner ℂ (finiteEmbedding v) (pairPlusCore C w) := by
  have h := congrArg (starRingEnd ℂ) (pairCore_adjoint C w v)
  simpa only [inner_conj_symm] using h.symm

theorem hFinite_symmetric (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (v w : Core) :
    inner ℂ (finiteEmbedding (hFinite nu A B C v)) (finiteEmbedding w)=
      inner ℂ (finiteEmbedding v) (finiteEmbedding (hFinite nu A B C w)) := by
  have hAe : A.adjoint=A := hA
  have hBe : B.adjoint=B := hB
  have hnu : star (nu : ℂ) = (nu : ℂ) := by
    change (starRingEnd ℂ) (nu : ℂ) = (nu : ℂ)
    exact Complex.conj_ofReal nu
  have he (x : Core) : finiteEmbedding (hFinite nu A B C x)=quadraticCore nu A B C x :=
    LinearMap.congr_fun (hFinite_embedding nu A B C) x
  rw [he v,he w]
  delta quadraticCore
  simp only [LinearMap.add_apply,LinearMap.smul_apply,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    starRingEnd_apply,hnu,oneBodyACore_adjoint,oneBodyBCore_adjoint,
    pairCore_adjoint,pairCore_adjoint_reverse,hAe,hBe]
  ring

private theorem finite_pythagoras (s : Finset Index) (f : Index → Fock)
    (hf : ∀ p ∈ s,∀ r ∈ s,p≠r → inner ℂ (f p) (f r)=0) :
    ‖∑ p ∈ s,f p‖^2=∑ p ∈ s,‖f p‖^2 := by
  have he : inner ℂ (∑ p ∈ s,f p) (∑ p ∈ s,f p)=∑ p ∈ s,inner ℂ (f p) (f p) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro p hp
    rw [inner_sum]
    exact Finset.sum_eq_single p (fun r hr hrp => hf p hp r hr hrp.symm) (fun h => (h hp).elim)
  have hre (x : Fock) : (inner ℂ x x).re = ‖x‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) x
  have h := congrArg Complex.re he
  simpa only [Complex.re_sum,hre] using h

private theorem core_expansion (L : Core →ₗ[ℂ] Fock) (v : Core) :
    L v=∑ p ∈ v.support,L (DFinsupp.single p (v p)) := by
  classical
  have hv : (∑ p ∈ v.support,DFinsupp.single p (v p)) = v :=
    DFinsupp.sum_single
  calc
    L v = L (∑ p ∈ v.support,DFinsupp.single p (v p)) := congrArg L hv.symm
    _ = _ := by simp only [map_sum]

/-- A generic Pythagoras completion law, instantiated below by constructed
sector shifts. The hypotheses are never stored as replacement generators. -/
private theorem weighted_core_bound (q : ℕ) (L : Core →ₗ[ℂ] Fock) (c : ℝ) (hc : 0≤c)
    (horth : ∀ p r : Index,p≠r → ∀ x y,
      inner ℂ (L (DFinsupp.single p x)) (L (DFinsupp.single r y))=0)
    (hloc : ∀ p x,‖L (DFinsupp.single p x)‖≤c*g p^q*‖x‖) (v : Core) :
    ‖L v‖≤c*‖weightedEmbedding q v‖ := by
  classical
  have hs : ‖L v‖^2≤(c*‖weightedEmbedding q v‖)^2 := by
    rw [core_expansion,finite_pythagoras v.support _
      (fun p hp r hr hpr => horth p r hpr _ _),mul_pow,weightedEmbedding_norm_sq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    simpa only [mul_pow,mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) (hloc p (v p)) 2
  nlinarith [norm_nonneg (L v),mul_nonneg hc (norm_nonneg (weightedEmbedding q v))]

@[simp] theorem g_shift (p : Index) : g (p.1+1,p.2+1)=g p+2 := by
  unfold g occupationWeight
  push_cast
  ring

theorem g_shift_le (p : Index) : g (p.1+1,p.2+1)≤3*g p := by
  rw [g_shift]
  linarith [g_one_le p]

theorem weighted_scalar_bound (q : ℕ) (nu : ℝ) (v : Core) :
    ‖weightedEmbedding q ((nu:ℂ) • v)‖≤|nu| * ‖weightedEmbedding (q+1) v‖  := by
  have hb := (graphInclusion q (q+1)).le_of_opNorm_le
    (graphInclusion_norm_le q (q+1) (by omega)) (weightedEmbedding (q+1) v)
  rw [graphInclusion_core q (q+1) (by omega),one_mul] at hb
  simpa only [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_left hb (abs_nonneg nu)

theorem weighted_oneBodyA_bound (q : ℕ) (A : OneParticle →L[ℂ] OneParticle) (v : Core) :
    ‖weightedEmbedding q (oneBodyAFinite A v)‖≤‖A‖*‖weightedEmbedding (q+1) v‖ := by
  apply weighted_core_bound (q+1) ((weightedEmbedding q).comp (oneBodyAFinite A)) ‖A‖ (norm_nonneg _) ?_ ?_ v
  · intro p r hpr x y
    simp only [LinearMap.comp_apply,oneBodyAFinite,DFinsupp.lsum_single,DFinsupp.lsingle_apply,
      weightedEmbedding_single,inner_smul_left,inner_smul_right,sector_orthogonal p r hpr,mul_zero,zero_mul]
  · intro p x
    simp only [LinearMap.comp_apply,oneBodyAFinite,DFinsupp.lsum_single,DFinsupp.lsingle_apply,weightedEmbedding_single,
      norm_smul,weight,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (le_of_lt (occupationWeight_pos p)) q),LinearIsometry.norm_map]
    have hn : (p.1:ℝ)≤g p := by
      unfold g occupationWeight
      exact_mod_cast (show p.1 ≤ p.1+p.2+1 by omega)
    have hgq : 0 ≤ g p^q := pow_nonneg (occupationWeight_pos p).le q
    calc
      _ ≤ g p^q*((p.1:ℝ)*‖A‖*‖x‖) :=
        mul_le_mul_of_nonneg_left (oneBodyA_bound _ _ A x) hgq
      _ ≤ g p^q*(g p*‖A‖*‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hn (norm_nonneg A)) (norm_nonneg x)) hgq
      _ = ‖A‖*g p^(q+1)*‖x‖ := by rw [pow_succ]; ring

theorem weighted_oneBodyB_bound (q : ℕ) (B : OneParticle →L[ℂ] OneParticle) (v : Core) :
    ‖weightedEmbedding q (oneBodyBFinite B v)‖≤‖B‖*‖weightedEmbedding (q+1) v‖ := by
  apply weighted_core_bound (q+1) ((weightedEmbedding q).comp (oneBodyBFinite B)) ‖B‖ (norm_nonneg _) ?_ ?_ v
  · intro p r hpr x y
    simp only [LinearMap.comp_apply,oneBodyBFinite,DFinsupp.lsum_single,DFinsupp.lsingle_apply,
      weightedEmbedding_single,inner_smul_left,inner_smul_right,sector_orthogonal p r hpr,mul_zero,zero_mul]
  · intro p x
    simp only [LinearMap.comp_apply,oneBodyBFinite,DFinsupp.lsum_single,DFinsupp.lsingle_apply,weightedEmbedding_single,
      norm_smul,weight,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (le_of_lt (occupationWeight_pos p)) q),LinearIsometry.norm_map]
    have hm : (p.2:ℝ)≤g p := by
      unfold g occupationWeight
      exact_mod_cast (show p.2 ≤ p.1+p.2+1 by omega)
    have hgq : 0 ≤ g p^q := pow_nonneg (occupationWeight_pos p).le q
    calc
      _ ≤ g p^q*((p.2:ℝ)*‖B‖*‖x‖) :=
        mul_le_mul_of_nonneg_left (oneBodyB_bound _ _ B x) hgq
      _ ≤ g p^q*(g p*‖B‖*‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hm (norm_nonneg B)) (norm_nonneg x)) hgq
      _ = ‖B‖*g p^(q+1)*‖x‖ := by rw [pow_succ]; ring

theorem weighted_pairPlus_bound (q : ℕ) (C : PairTensor) (v : Core) :
    ‖weightedEmbedding q (pairPlusFinite C v)‖≤((3:ℝ)^q*‖C‖)*‖weightedEmbedding (q+1) v‖ := by
  apply weighted_core_bound (q+1) ((weightedEmbedding q).comp (pairPlusFinite C)) ((3:ℝ)^q*‖C‖) (by positivity) ?_ ?_ v
  · intro p r hpr x y
    simp only [LinearMap.comp_apply,pairPlusFinite,DFinsupp.lsum_single,DFinsupp.lsingle_apply,
      weightedEmbedding_single,inner_smul_left,inner_smul_right]
    have hs : (p.1+1,p.2+1)≠(r.1+1,r.2+1) := by
      intro h
      apply hpr
      exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) (Nat.add_right_cancel (congrArg Prod.snd h))
    rw [sector_orthogonal _ _ hs]
    ring
  · intro p x
    simp only [LinearMap.comp_apply,pairPlusFinite,DFinsupp.lsum_single,DFinsupp.lsingle_apply,weightedEmbedding_single,
      norm_smul,weight,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (le_of_lt (occupationWeight_pos _)) q),LinearIsometry.norm_map]
    have hgq : 0 ≤ g (p.1+1,p.2+1)^q :=
      pow_nonneg (occupationWeight_pos (p.1+1,p.2+1)).le q
    have hp : g (p.1+1,p.2+1)^q ≤ (3*g p)^q :=
      pow_le_pow_left₀ (occupationWeight_pos (p.1+1,p.2+1)).le (g_shift_le p) q
    have hc : Real.sqrt (((p.1+1:ℕ):ℝ)*((p.2+1:ℕ):ℝ))*‖C‖*‖x‖ ≤ g p*‖C‖*‖x‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pair_sqrt_le_weight p) (norm_nonneg C)) (norm_nonneg x)
    calc
      _ ≤ g (p.1+1,p.2+1)^q*(Real.sqrt _*‖C‖*‖x‖) :=
        mul_le_mul_of_nonneg_left (pairCreate_bound _ _ C x) hgq
      _ ≤ (3*g p)^q*(g p*‖C‖*‖x‖) :=
        mul_le_mul hp hc
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg C)) (norm_nonneg x))
          (pow_nonneg (mul_nonneg (by norm_num) (occupationWeight_pos p).le) q)
      _ = ((3:ℝ)^q*‖C‖)*g p^(q+1)*‖x‖ := by rw [mul_pow,pow_succ]; ring

private theorem weighted_minus_orthogonal (q : ℕ) (C : PairTensor) (p r : Index)
    (hpr : p≠r) (x : Fiber p) (y : Fiber r) :
    inner ℂ (weightedEmbedding q (pairMinusFinite C (DFinsupp.single p x)))
      (weightedEmbedding q (pairMinusFinite C (DFinsupp.single r y)))=0 := by
  rcases p with ⟨n,m⟩
  rcases r with ⟨i,j⟩
  cases n with
  | zero =>
    have hz : pairMinusFinite C (DFinsupp.single (0,m) x) = (0 : Core) :=
      DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (0,m) x
    rw [hz,map_zero,inner_zero_left]
  | succ n =>
    cases m with
    | zero =>
      have hz : pairMinusFinite C (DFinsupp.single (n+1,0) x) = (0 : Core) :=
        DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (n+1,0) x
      rw [hz,map_zero,inner_zero_left]
    | succ m =>
      cases i with
      | zero =>
        have hz : pairMinusFinite C (DFinsupp.single (0,j) y) = (0 : Core) :=
          DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (0,j) y
        rw [hz,map_zero,inner_zero_right]
      | succ i =>
        cases j with
        | zero =>
          have hz : pairMinusFinite C (DFinsupp.single (i+1,0) y) = (0 : Core) :=
            DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (i+1,0) y
          rw [hz,map_zero,inner_zero_right]
        | succ j =>
          have h : (n,m)≠(i,j) := by
            intro h
            apply hpr
            exact Prod.ext (congrArg Nat.succ (congrArg Prod.fst h)) (congrArg Nat.succ (congrArg Prod.snd h))
          simp only [pairMinusFinite,pairMinusFiniteSector,DFinsupp.lsum_single,DFinsupp.lsingle_apply,LinearMap.comp_apply,
            weightedEmbedding_single,inner_smul_left,inner_smul_right,sector_orthogonal _ _ h,mul_zero,zero_mul]

theorem weighted_pairMinus_bound (q : ℕ) (C : PairTensor) (v : Core) :
    ‖weightedEmbedding q (pairMinusFinite C v)‖≤‖C‖*‖weightedEmbedding (q+1) v‖ := by
  apply weighted_core_bound (q+1) ((weightedEmbedding q).comp (pairMinusFinite C)) ‖C‖ (norm_nonneg _)
    (weighted_minus_orthogonal q C) ?_ v
  rintro ⟨n,m⟩ x
  cases n with
  | zero =>
    change ‖weightedEmbedding q (pairMinusFinite C (DFinsupp.single (0,m) x : Core))‖ ≤ _
    have hz : pairMinusFinite C (DFinsupp.single (0,m) x) = (0 : Core) :=
      DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (0,m) x
    rw [hz,map_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg C) (pow_nonneg (occupationWeight_pos (0,m)).le (q+1))) (norm_nonneg x)
  | succ n =>
    cases m with
    | zero =>
      change ‖weightedEmbedding q (pairMinusFinite C (DFinsupp.single (n+1,0) x : Core))‖ ≤ _
      have hz : pairMinusFinite C (DFinsupp.single (n+1,0) x) = (0 : Core) :=
        DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (n+1,0) x
      rw [hz,map_zero,norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg C) (pow_nonneg (occupationWeight_pos (n+1,0)).le (q+1))) (norm_nonneg x)
    | succ m =>
      change ‖weightedEmbedding q (pairMinusFinite C
        (DFinsupp.single (n+1,m+1) x : Core))‖ ≤ _
      have hz : pairMinusFinite C (DFinsupp.single (n+1,m+1) x) =
          (DFinsupp.single (n,m) (pairAnnihilateSucc n m C x) : Core) :=
        DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (n+1,m+1) x
      rw [hz]
      simp only [weightedEmbedding_single,norm_smul,weight,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (le_of_lt (occupationWeight_pos _)) q),LinearIsometry.norm_map]
      have hg : g (n,m)≤g (n+1,m+1) := by
        rw [g_shift (n,m)]
        linarith
      have hgq : 0 ≤ g (n,m)^q := pow_nonneg (occupationWeight_pos (n,m)).le q
      have hp : g (n,m)^q ≤ g (n+1,m+1)^q :=
        pow_le_pow_left₀ (occupationWeight_pos (n,m)).le hg q
      have hc : Real.sqrt (((n+1:ℕ):ℝ)*((m+1:ℕ):ℝ))*‖C‖*‖x‖ ≤
          g (n+1,m+1)*‖C‖*‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pair_minus_sqrt_le_weight (n+1,m+1)) (norm_nonneg C)) (norm_nonneg x)
      calc
        _ ≤ g (n,m)^q*(Real.sqrt (((n+1:ℕ):ℝ)*((m+1:ℕ):ℝ))*‖C‖*‖x‖) :=
          mul_le_mul_of_nonneg_left (pairAnnihilate_bound (n+1) (m+1) C x) hgq
        _ ≤ g (n+1,m+1)^q*(g (n+1,m+1)*‖C‖*‖x‖) :=
          mul_le_mul hp hc
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg C)) (norm_nonneg x))
            (pow_nonneg (occupationWeight_pos (n+1,m+1)).le q)
        _ = ‖C‖*g (n+1,m+1)^(q+1)*‖x‖ := by rw [pow_succ]; ring

/-- Entire all-q number-graph Hamiltonian law, derived from physical maps. -/
theorem hFinite_weighted_bound (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Core) :
    ‖weightedEmbedding q (hFinite nu A B C v)‖≤((3:ℝ)^q*hSize nu A B C)*‖weightedEmbedding (q+1) v‖ := by
  have hn := weighted_scalar_bound q nu v
  have ha := weighted_oneBodyA_bound q A v
  have hb := weighted_oneBodyB_bound q B v
  have hp := weighted_pairPlus_bound q C v
  have hm := weighted_pairMinus_bound q C v
  have h3 : 1≤(3:ℝ)^q := one_le_pow₀ (by norm_num)
  have hs : ‖weightedEmbedding q (hFinite nu A B C v)‖≤
      ‖weightedEmbedding q ((nu:ℂ) • v)‖+‖weightedEmbedding q (oneBodyAFinite A v)‖+
      ‖weightedEmbedding q (oneBodyBFinite B v)‖+‖weightedEmbedding q (pairPlusFinite C v)‖+
      ‖weightedEmbedding q (pairMinusFinite C v)‖ := by
    simp only [hFinite,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add]
    have h1 := norm_add_le (weightedEmbedding q ((nu:ℂ) • v))
      (weightedEmbedding q (oneBodyAFinite A v))
    have h2 := (norm_add_le _ _).trans (add_le_add h1 (le_refl ‖weightedEmbedding q (oneBodyBFinite B v)‖))
    have h3 := (norm_add_le _ _).trans (add_le_add h2 (le_refl ‖weightedEmbedding q (pairPlusFinite C v)‖))
    exact (norm_add_le _ _).trans (add_le_add h3 (le_refl ‖weightedEmbedding q (pairMinusFinite C v)‖))
  unfold hSize
  nlinarith [norm_nonneg (weightedEmbedding (q+1) v),norm_nonneg A,norm_nonneg B,norm_nonneg C,
    abs_nonneg nu,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h3) (norm_nonneg A)) (norm_nonneg (weightedEmbedding (q+1) v)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h3) (norm_nonneg B)) (norm_nonneg (weightedEmbedding (q+1) v)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h3) (abs_nonneg nu)) (norm_nonneg (weightedEmbedding (q+1) v)),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h3) (norm_nonneg C)) (norm_nonneg (weightedEmbedding (q+1) v))]

/-- Actual H:D_(q+1)->D_q, constructed by completing its independently
bounded physical finite-sector operator. -/
def hGraph (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    Graph (q+1) →L[ℂ] Graph q :=
  ((weightedEmbedding q).comp (hFinite nu A B C)).extendOfNorm (weightedEmbedding (q+1))

@[simp] theorem hGraph_core (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Core) :
    hGraph q nu A B C (weightedEmbedding (q+1) v)=weightedEmbedding q (hFinite nu A B C v) :=
  LinearMap.extendOfNorm_eq (weightedEmbedding_denseRange (q+1))
    ⟨(3:ℝ)^q*hSize nu A B C,hFinite_weighted_bound q nu A B C⟩ v

theorem hGraph_norm_le (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    ‖hGraph q nu A B C‖≤(3:ℝ)^q*hSize nu A B C :=
  LinearMap.opNorm_extendOfNorm_le (weightedEmbedding_denseRange (q+1))
    (mul_nonneg (by positivity) (hSize_nonneg nu A B C)) (hFinite_weighted_bound q nu A B C)

theorem hGraph_bound (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Graph (q+1)) :
    ‖hGraph q nu A B C v‖≤((3:ℝ)^q*hSize nu A B C)*‖v‖ :=
  (hGraph q nu A B C).le_of_opNorm_le (hGraph_norm_le q nu A B C) v

/-- The physical H on D1; domain vectors are embedded by embedGraph 1. -/
abbrev physicalH := hGraph 0

theorem hGraph_physical_return (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Graph (q+1)) :
    embedGraph q (hGraph q nu A B C v)=
      physicalH nu A B C (graphInclusion 1 (q+1) v) := by
  refine (weightedEmbedding_denseRange (q+1)).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    rw [hGraph_core,embedGraph_core,graphInclusion_core 1 (q+1) (by omega),hGraph_core]
    simp only [weightedEmbedding_zero]

/-- Independent bounded occupation generator on FULL physical Fock. -/
def cutoffHamiltonian (L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    Fock →L[ℂ] Fock :=
  (occupationCutoff L).comp ((physicalH nu A B C).comp (capLift 1 L))

@[simp] theorem cutoffHamiltonian_core (L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Core) :
    cutoffHamiltonian L nu A B C (finiteEmbedding v)=
      finiteEmbedding (cutoffFinite L (hFinite nu A B C (cutoffFinite L v))) := by
  simp only [cutoffHamiltonian,ContinuousLinearMap.comp_apply,capLift_core,hGraph_core,
    weightedEmbedding_zero,occupationCutoff_core]

theorem cutoffHamiltonian_norm_le (L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    ‖cutoffHamiltonian L nu A B C‖≤hSize nu A B C*((L+1:ℕ):ℝ) := by
  calc
    _ ≤ ‖occupationCutoff L‖*(‖physicalH nu A B C‖*‖capLift 1 L‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1*(((3:ℝ)^0*hSize nu A B C)*(((L+1:ℕ):ℝ)^1)) :=
      mul_le_mul (occupationCutoff_norm_le L)
        (mul_le_mul (hGraph_norm_le 0 nu A B C) (capLift_norm_le 1 L)
          (norm_nonneg _) (mul_nonneg (by positivity) (hSize_nonneg nu A B C)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

theorem cutoffFinite_pairing (L : ℕ) (v w : Core) :
    inner ℂ (finiteEmbedding (cutoffFinite L v)) (finiteEmbedding w)=
      inner ℂ (finiteEmbedding v) (finiteEmbedding (cutoffFinite L w)) := by
  have h := (occupationCutoff_selfAdjoint L).isSymmetric (finiteEmbedding v) (finiteEmbedding w)
  change inner ℂ (occupationCutoff L (finiteEmbedding v)) (finiteEmbedding w) =
    inner ℂ (finiteEmbedding v) (occupationCutoff L (finiteEmbedding w)) at h
  simpa only [occupationCutoff_core] using h

/-- TRUE bounded selfadjointness on the actual full physical Fock, obtained
from tensor placements, sector adjoints and dense-core symmetry. -/
theorem cutoffHamiltonian_selfAdjoint (L : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (cutoffHamiltonian L nu A B C) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (cutoffHamiltonian L nu A B C x) y =
    inner ℂ x (cutoffHamiltonian L nu A B C y)
  refine finiteEmbedding_denseRange.induction_on x ?_ ?_
  · exact isClosed_eq ((cutoffHamiltonian L nu A B C).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  · intro v
    refine finiteEmbedding_denseRange.induction_on y ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner (cutoffHamiltonian L nu A B C).continuous)
    · intro w
      rw [cutoffHamiltonian_core,cutoffHamiltonian_core,cutoffFinite_pairing,
        hFinite_symmetric nu A B C hA hB,← cutoffFinite_pairing]

theorem cutoffHamiltonian_RHR (L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Graph 1) :
    cutoffHamiltonian L nu A B C (embedGraph 1 v)=
      occupationCutoff L (physicalH nu A B C (occupationCutoff L v)) := by
  simp only [cutoffHamiltonian,ContinuousLinearMap.comp_apply,capLift_embedGraph]

/-- The exact capped H:D_(q+1)->D_q, with cap-independent estimate. -/
def cutoffHGraph (q L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    Graph (q+1) →L[ℂ] Graph q :=
  (occupationCutoff L).comp ((hGraph q nu A B C).comp (occupationCutoff L))

theorem cutoffHGraph_norm_le (q L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    ‖cutoffHGraph q L nu A B C‖≤(3:ℝ)^q*hSize nu A B C := by
  calc
    _ ≤ ‖occupationCutoff L‖*(‖hGraph q nu A B C‖*‖occupationCutoff L‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1*(((3:ℝ)^q*hSize nu A B C)*1) :=
      mul_le_mul (occupationCutoff_norm_le L)
        (mul_le_mul (hGraph_norm_le q nu A B C) (occupationCutoff_norm_le L)
          (norm_nonneg _) (mul_nonneg (by positivity) (hSize_nonneg nu A B C)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

@[simp] theorem cutoffHGraph_core (q L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Core) :
    cutoffHGraph q L nu A B C (weightedEmbedding (q+1) v)=
      weightedEmbedding q (cutoffFinite L (hFinite nu A B C (cutoffFinite L v))) := by
  simp only [cutoffHGraph,ContinuousLinearMap.comp_apply,occupationCutoff_weighted,hGraph_core]

theorem cutoffHGraph_physical (q L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Graph (q+1)) :
    embedGraph q (cutoffHGraph q L nu A B C v)=
      cutoffHamiltonian L nu A B C (embedGraph (q+1) v) := by
  refine (weightedEmbedding_denseRange (q+1)).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    rw [cutoffHGraph_core,embedGraph_core,embedGraph_core,cutoffHamiltonian_core]

/-- Every capped generator acts boundedly on every graph, as its whole
occupation range has bounded number weights. -/
def cutoffSameGraph (q L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    Graph q →L[ℂ] Graph q :=
  (occupationCutoff L).comp ((hGraph q nu A B C).comp (capLift 1 L))

theorem cutoffSameGraph_norm_le (q L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    ‖cutoffSameGraph q L nu A B C‖≤((3:ℝ)^q*hSize nu A B C)*((L+1:ℕ):ℝ) := by
  calc
    _ ≤ ‖occupationCutoff L‖*(‖hGraph q nu A B C‖*‖capLift 1 L‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1*(((3:ℝ)^q*hSize nu A B C)*(((L+1:ℕ):ℝ)^1)) :=
      mul_le_mul (occupationCutoff_norm_le L)
        (mul_le_mul (hGraph_norm_le q nu A B C) (capLift_norm_le 1 L)
          (norm_nonneg _) (mul_nonneg (by positivity) (hSize_nonneg nu A B C)))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

private theorem weightedEmbedding_add (q r : ℕ) (v : Core) :
    weightedEmbedding q (finiteMultiplier (weight r) v)=weightedEmbedding (q+r) v := by
  apply component_ext
  intro p
  simp only [component_weightedEmbedding,finiteMultiplier_apply,smul_smul,weight,pow_add,Complex.ofReal_mul]

@[simp] theorem cutoffSameGraph_core (q L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Core) :
    cutoffSameGraph q L nu A B C (weightedEmbedding q v)=
      weightedEmbedding q (cutoffFinite L (hFinite nu A B C (cutoffFinite L v))) := by
  have hc : capLift 1 L (weightedEmbedding q v)=weightedEmbedding (q+1) (cutoffFinite L v) := by
    apply component_ext
    intro p
    rw [capLift,component_diagonal _ _ (by positivity) (capWeight_norm_le 1 L)]
    simp [component_weightedEmbedding,cutoffFinite,finiteMultiplier_apply,smul_smul,weight,pow_succ,mul_comm,mul_left_comm,mul_assoc]
  simp only [cutoffSameGraph,ContinuousLinearMap.comp_apply,hc,hGraph_core,occupationCutoff_weighted]

theorem cutoffSameGraph_physical (q L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : Graph q) :
    embedGraph q (cutoffSameGraph q L nu A B C v)=cutoffHamiltonian L nu A B C (embedGraph q v) := by
  refine (weightedEmbedding_denseRange q).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    rw [cutoffSameGraph_core,embedGraph_core,embedGraph_core,cutoffHamiltonian_core]

/-- Scalar staging estimate for the +2 number shift, uniform in q and g. -/
theorem power_increment_bound (q : ℕ) (t : ℝ) (ht : 1≤t) :
    ((t+2)^q-t^q)*t≤((3:ℝ)^q-1)*t^q := by
  have ht0 : 0≤t := le_trans (by norm_num) ht
  induction q with
  | zero => simp
  | succ q ih =>
    have hd : 0≤(t+2)^q-t^q := sub_nonneg.mpr
      (pow_le_pow_left₀ ht0 (by linarith) q)
    have hh : 0≤((t+2)^q-t^q)*t := mul_nonneg hd ht0
    calc
      _ = (t+2)*(((t+2)^q-t^q)*t)+2*t^(q+1) := by
        rw [pow_succ,pow_succ]
        ring
      _ ≤ (3*t)*(((t+2)^q-t^q)*t)+2*t^(q+1) :=
        add_le_add (mul_le_mul_of_nonneg_right (show t+2≤3*t by linarith) hh)
          (le_refl (2*t^(q+1)))
      _ ≤ (3*t)*(((3:ℝ)^q-1)*t^q)+2*t^(q+1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih
          (show 0≤3*t from mul_nonneg (by norm_num) ht0)) (le_refl (2*t^(q+1)))
      _ = _ := by rw [pow_succ,pow_succ]; ring

theorem two_mul_nat_le_three_pow_sub_one (q : ℕ) : 2*(q:ℝ)≤(3:ℝ)^q-1 := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    have hq : 0≤(q:ℝ) := Nat.cast_nonneg q
    rw [pow_succ]
    push_cast
    nlinarith

/-- The -2 shift vanishes at the species boundary; this estimate is used
only on positive occupations, where g≥3 and t-2≥1. -/
theorem power_decrement_bound (q : ℕ) (t : ℝ) (ht : 2≤t) :
    (t^q-(t-2)^q)*t≤((3:ℝ)^q-1)*t^q := by
  have ht0 : 0≤t := le_trans (by norm_num) ht
  have hq : (t^q-(t-2)^q)*t≤2*(q:ℝ)*t^q := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hd : 0≤t^q-(t-2)^q := sub_nonneg.mpr
        (pow_le_pow_left₀ (show 0≤t-2 by linarith) (by linarith) q)
      have hh : 0≤(t^q-(t-2)^q)*t := mul_nonneg hd ht0
      calc
        _ = (t-2)*((t^q-(t-2)^q)*t)+2*t^(q+1) := by
          rw [pow_succ,pow_succ]
          ring
        _ ≤ t*((t^q-(t-2)^q)*t)+2*t^(q+1) :=
          add_le_add (mul_le_mul_of_nonneg_right (show t-2≤t by linarith) hh)
            (le_refl (2*t^(q+1)))
        _ ≤ t*(2*(q:ℝ)*t^q)+2*t^(q+1) :=
          add_le_add (mul_le_mul_of_nonneg_left ih ht0) (le_refl (2*t^(q+1)))
        _ = _ := by rw [pow_succ]; push_cast; ring
  exact hq.trans (mul_le_mul_of_nonneg_right
    (two_mul_nat_le_three_pow_sub_one q) (pow_nonneg ht0 q))

def commutatorFinite (q : ℕ) (K : Core →ₗ[ℂ] Core) : Core →ₗ[ℂ] Core :=
  (finiteMultiplier (weight q)).comp K-K.comp (finiteMultiplier (weight q))

private theorem commutator_plus_single (q : ℕ) (C : PairTensor) (p : Index) (x : Fiber p) :
    finiteEmbedding (commutatorFinite q (pairPlusFinite C) (DFinsupp.single p x))=
      (weight q (p.1+1,p.2+1)-weight q p) •
        sectorInclusion (p.1+1) (p.2+1) (pairCreate p.1 p.2 C x) := by
  simp only [commutatorFinite,LinearMap.sub_apply,LinearMap.comp_apply,pairPlusFinite,
    DFinsupp.lsum_single,DFinsupp.lsingle_apply,finiteMultiplier_single,map_smul,map_sub,finiteEmbedding_single,sub_smul]
  rfl

private theorem commutator_minus_single (q : ℕ) (C : PairTensor) (n m : ℕ) (x : Sector (n+1) (m+1)) :
    finiteEmbedding (commutatorFinite q (pairMinusFinite C) (DFinsupp.single (n+1,m+1) x))=
      (weight q (n,m)-weight q (n+1,m+1)) • sectorInclusion n m (pairAnnihilateSucc n m C x) := by
  simp only [commutatorFinite,LinearMap.sub_apply,LinearMap.comp_apply,pairMinusFinite,pairMinusFiniteSector,
    DFinsupp.lsum_single,DFinsupp.lsingle_apply,finiteMultiplier_single,map_smul,map_sub,finiteEmbedding_single,sub_smul]
  rfl

theorem plus_commutator_bound (q : ℕ) (C : PairTensor) (v : Core) :
    ‖finiteEmbedding (commutatorFinite q (pairPlusFinite C) v)‖≤
      (((3:ℝ)^q-1)*‖C‖)*‖weightedEmbedding q v‖ := by
  apply weighted_core_bound q (finiteEmbedding.comp (commutatorFinite q (pairPlusFinite C)))
    (((3:ℝ)^q-1)*‖C‖)
    (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (norm_nonneg _)) ?_ ?_ v
  · intro p r hpr x y
    simp only [LinearMap.comp_apply,commutator_plus_single,inner_smul_left,inner_smul_right]
    have hs : (p.1+1,p.2+1)≠(r.1+1,r.2+1) := by
      intro h
      apply hpr
      exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h)) (Nat.add_right_cancel (congrArg Prod.snd h))
    rw [sector_orthogonal _ _ hs]
    ring
  · intro p x
    have hg0 : 0≤g p := (occupationWeight_pos p).le
    have hd : 0≤(g p+2)^q-g p^q := sub_nonneg.mpr
      (pow_le_pow_left₀ hg0 (by linarith) q)
    simp only [LinearMap.comp_apply,commutator_plus_single,norm_smul,LinearIsometry.norm_map,
      weight,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,g_shift,abs_of_nonneg hd]
    calc
      _ ≤ ((g p+2)^q-g p^q)*(Real.sqrt _*‖C‖*‖x‖) :=
        mul_le_mul_of_nonneg_left (pairCreate_bound _ _ C x) hd
      _ ≤ ((g p+2)^q-g p^q)*(g p*‖C‖*‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pair_sqrt_le_weight p) (norm_nonneg C))
            (norm_nonneg x)) hd
      _ = (((g p+2)^q-g p^q)*g p)*‖C‖*‖x‖ := by ring
      _ ≤ (((3:ℝ)^q-1)*g p^q)*‖C‖*‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (power_increment_bound q (g p) (g_one_le p))
            (norm_nonneg C)) (norm_nonneg x)
      _ = _ := by ring

private theorem minus_toFock_orthogonal (C : PairTensor) (p r : Index) (hpr : p≠r)
    (x : Fiber p) (y : Fiber r) : inner ℂ (pairMinusToFock C p x) (pairMinusToFock C r y)=0 := by
  rcases p with ⟨n,m⟩
  rcases r with ⟨i,j⟩
  cases n with
  | zero =>
    change inner ℂ (0 : Fock) (pairMinusToFock C (i,j) y)=0
    exact inner_zero_left _
  | succ n =>
    cases m with
    | zero =>
      change inner ℂ (0 : Fock) (pairMinusToFock C (i,j) y)=0
      exact inner_zero_left _
    | succ m =>
      cases i with
      | zero =>
        change inner ℂ (pairMinusToFock C (n+1,m+1) x) (0 : Fock)=0
        exact inner_zero_right _
      | succ i =>
        cases j with
        | zero =>
          change inner ℂ (pairMinusToFock C (n+1,m+1) x) (0 : Fock)=0
          exact inner_zero_right _
        | succ j =>
          have h : (n,m)≠(i,j) := by
            intro he
            apply hpr
            exact Prod.ext (congrArg Nat.succ (congrArg Prod.fst he))
              (congrArg Nat.succ (congrArg Prod.snd he))
          change inner ℂ (sectorInclusion n m (pairAnnihilateSucc n m C x))
            (sectorInclusion i j (pairAnnihilateSucc i j C y))=0
          exact sector_orthogonal (n,m) (i,j) h
            (pairAnnihilateSucc n m C x) (pairAnnihilateSucc i j C y)

private theorem commutator_minus_single_all (q : ℕ) (C : PairTensor) (p : Index) (x : Fiber p) :
    finiteEmbedding (commutatorFinite q (pairMinusFinite C) (DFinsupp.single p x))=
      (weight q (p.1-1,p.2-1)-weight q p) • pairMinusToFock C p x := by
  rcases p with ⟨n,m⟩
  cases n with
  | zero =>
    have hz : pairMinusToFock C (0,m) x = (0 : Fock) := rfl
    rw [hz]
    simp only [commutatorFinite,LinearMap.sub_apply,LinearMap.comp_apply,
      pairMinusFinite,pairMinusFiniteSector,DFinsupp.lsum_single,DFinsupp.lsingle_apply,
      finiteMultiplier_single,map_smul,map_sub,map_zero,smul_zero,
      LinearMap.zero_apply,sub_self]
  | succ n =>
    cases m with
    | zero =>
      have hz : pairMinusToFock C (n+1,0) x = (0 : Fock) := rfl
      rw [hz]
      simp only [commutatorFinite,LinearMap.sub_apply,LinearMap.comp_apply,
        pairMinusFinite,pairMinusFiniteSector,DFinsupp.lsum_single,DFinsupp.lsingle_apply,
        finiteMultiplier_single,map_smul,map_sub,map_zero,smul_zero,
        LinearMap.zero_apply,sub_self]
    | succ m => exact commutator_minus_single q C n m x

theorem minus_commutator_bound (q : ℕ) (C : PairTensor) (v : Core) :
    ‖finiteEmbedding (commutatorFinite q (pairMinusFinite C) v)‖≤
      (((3:ℝ)^q-1)*‖C‖)*‖weightedEmbedding q v‖ := by
  have h3 : 0≤(3:ℝ)^q-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  apply weighted_core_bound q (finiteEmbedding.comp (commutatorFinite q (pairMinusFinite C)))
    (((3:ℝ)^q-1)*‖C‖) (mul_nonneg h3 (norm_nonneg C)) ?_ ?_ v
  · intro p r hpr x y
    simp only [LinearMap.comp_apply,commutator_minus_single_all,inner_smul_left,inner_smul_right,
      minus_toFock_orthogonal C p r hpr,mul_zero,zero_mul]
  · rintro ⟨n,m⟩ x
    cases n with
    | zero =>
      simp only [LinearMap.comp_apply,commutator_minus_single_all]
      have hz : pairMinusToFock C (0,m) x = (0 : Fock) := rfl
      rw [hz]
      simp only [smul_zero,norm_zero]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg h3 (norm_nonneg C))
          (pow_nonneg (occupationWeight_pos (0,m)).le q)) (norm_nonneg x)
    | succ n =>
      cases m with
      | zero =>
        simp only [LinearMap.comp_apply,commutator_minus_single_all]
        have hz : pairMinusToFock C (n+1,0) x = (0 : Fock) := rfl
        rw [hz]
        simp only [smul_zero,norm_zero]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg h3 (norm_nonneg C))
            (pow_nonneg (occupationWeight_pos (n+1,0)).le q)) (norm_nonneg x)
      | succ m =>
        have hs : g (n+1,m+1)=g (n,m)+2 := g_shift (n,m)
        have hg : g (n,m)≤g (n+1,m+1) := by rw [hs]; linarith
        have hpow : g (n,m)^q≤g (n+1,m+1)^q :=
          pow_le_pow_left₀ (occupationWeight_pos (n,m)).le hg q
        have hd : 0≤g (n+1,m+1)^q-g (n,m)^q := sub_nonneg.mpr hpow
        have ht : 2≤g (n+1,m+1) := by rw [hs]; linarith [g_one_le (n,m)]
        have hminus : g (n+1,m+1)-2=g (n,m) := by rw [hs]; ring
        simp only [LinearMap.comp_apply,commutator_minus_single,norm_smul,LinearIsometry.norm_map,
          weight,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hpow),neg_sub]
        calc
          _ ≤ (g (n+1,m+1)^q-g (n,m)^q)*(Real.sqrt (((n+1:ℕ):ℝ)*((m+1:ℕ):ℝ))*‖C‖*‖x‖) :=
            mul_le_mul_of_nonneg_left (pairAnnihilate_bound (n+1) (m+1) C x) hd
          _ ≤ (g (n+1,m+1)^q-g (n,m)^q)*(g (n+1,m+1)*‖C‖*‖x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pair_minus_sqrt_le_weight (n+1,m+1))
                  (norm_nonneg C)) (norm_nonneg x)) hd
          _ = ((g (n+1,m+1)^q-g (n,m)^q)*g (n+1,m+1))*‖C‖*‖x‖ := by ring
          _ ≤ (((3:ℝ)^q-1)*g (n+1,m+1)^q)*‖C‖*‖x‖ := by
            have hp : (g (n+1,m+1)^q-g (n,m)^q)*g (n+1,m+1)≤
                ((3:ℝ)^q-1)*g (n+1,m+1)^q := by
              simpa only [hminus] using power_decrement_bound q (g (n+1,m+1)) ht
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hp (norm_nonneg C)) (norm_nonneg x)
          _ = _ := by ring

private theorem commutator_add (q : ℕ) (K J : Core →ₗ[ℂ] Core) :
    commutatorFinite q (K+J)=commutatorFinite q K+commutatorFinite q J := by
  ext v
  simp only [commutatorFinite,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,map_add]
  abel

private theorem commutator_smul (q : ℕ) (a : ℂ) (K : Core →ₗ[ℂ] Core) :
    commutatorFinite q (a • K)=a • commutatorFinite q K := by
  ext v
  simp only [commutatorFinite,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,smul_sub]

private theorem commutator_id (q : ℕ) : commutatorFinite q LinearMap.id=0 := by
  ext v
  simp [commutatorFinite]

private theorem commutator_zeroShift (q : ℕ) (K : ∀ p : Index,Fiber p →ₗ[ℂ] Fiber p) :
    commutatorFinite q (DFinsupp.lsum ℂ (fun p => (DFinsupp.lsingle p).comp (K p)))=0 := by
  apply DFinsupp.lhom_ext'
  intro p
  ext x
  simp only [commutatorFinite,LinearMap.sub_apply,LinearMap.comp_apply,DFinsupp.lsum_single,DFinsupp.lsingle_apply,
    finiteMultiplier_single,map_smul,DFinsupp.single_smul,sub_self,LinearMap.zero_apply]

theorem hFinite_commutator_pair_only (q : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    commutatorFinite q (hFinite nu A B C)=
      commutatorFinite q (pairPlusFinite C)+commutatorFinite q (pairMinusFinite C) := by
  simp only [hFinite,commutator_add,commutator_smul,commutator_id,smul_zero,
    oneBodyAFinite,oneBodyBFinite,commutator_zeroShift,zero_add]

def commutatorSize (q : ℕ) (C : PairTensor) : ℝ := 2*((3:ℝ)^q-1)*‖C‖

theorem commutatorSize_nonneg (q : ℕ) (C : PairTensor) : 0≤commutatorSize q C := by
  unfold commutatorSize
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (norm_nonneg _)

/-- Exact dimension- and cap-independent commutator budget. q=0 also
holds and vanishes; the consuming moment theorem uses integer q≥1. -/
theorem hFinite_commutator_bound (q : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Core) :
    ‖finiteEmbedding (commutatorFinite q (hFinite nu A B C) v)‖≤
      commutatorSize q C*‖weightedEmbedding q v‖ := by
  rw [hFinite_commutator_pair_only,LinearMap.add_apply,map_add]
  calc
    _ ≤ ‖finiteEmbedding (commutatorFinite q (pairPlusFinite C) v)‖+
        ‖finiteEmbedding (commutatorFinite q (pairMinusFinite C) v)‖ := norm_add_le _ _
    _ ≤ (((3:ℝ)^q-1)*‖C‖)*‖weightedEmbedding q v‖+
        (((3:ℝ)^q-1)*‖C‖)*‖weightedEmbedding q v‖ :=
      add_le_add (plus_commutator_bound q C v) (minus_commutator_bound q C v)
    _ = _ := by unfold commutatorSize; ring

/-- Actual bounded commutator D_q -> physical Fock, extended from the
constructed literal [G^q,H] on the full finite-particle core. -/
def commutatorGraph (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    Graph q →L[ℂ] Fock :=
  (finiteEmbedding.comp (commutatorFinite q (hFinite nu A B C))).extendOfNorm (weightedEmbedding q)

@[simp] theorem commutatorGraph_core (q : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Core) :
    commutatorGraph q nu A B C (weightedEmbedding q v)=
      finiteEmbedding (commutatorFinite q (hFinite nu A B C) v) :=
  LinearMap.extendOfNorm_eq (weightedEmbedding_denseRange q)
    ⟨commutatorSize q C,hFinite_commutator_bound q nu A B C⟩ v

theorem commutatorGraph_norm_le (q : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    ‖commutatorGraph q nu A B C‖≤commutatorSize q C :=
  LinearMap.opNorm_extendOfNorm_le (weightedEmbedding_denseRange q) (commutatorSize_nonneg q C)
    (hFinite_commutator_bound q nu A B C)

/-- Literal commutator identity on its common domain D_(q+1). hGraph q
is G^q H, while physicalH on the SAME weighted coordinate is H G^q. -/
theorem commutatorGraph_identity (q : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Graph (q+1)) :
    hGraph q nu A B C v-physicalH nu A B C v=
      commutatorGraph q nu A B C (graphInclusion q (q+1) v) := by
  refine (weightedEmbedding_denseRange (q+1)).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    rw [hGraph_core,graphInclusion_core q (q+1) (by omega),commutatorGraph_core]
    have he : weightedEmbedding (q+1) x=weightedEmbedding 1 (finiteMultiplier (weight q) x) := by
      simpa only [Nat.add_comm] using (weightedEmbedding_add 1 q x).symm
    rw [he,hGraph_core,weightedEmbedding_zero]
    simp only [commutatorFinite,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,
      weightedEmbedding,coreDiagonal]

/-- Actual H is symmetric on D1, by graph-core density and actual sector
adjoints. No abstract H-symmetry field supplies this result. -/
theorem physicalH_symmetric (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (v w : Graph 1) :
    inner ℂ (physicalH nu A B C v) (embedGraph 1 w)=
      inner ℂ (embedGraph 1 v) (physicalH nu A B C w) := by
  refine (weightedEmbedding_denseRange 1).induction_on v ?_ ?_
  · exact isClosed_eq ((physicalH nu A B C).continuous.inner continuous_const)
      ((embedGraph 1).continuous.inner continuous_const)
  · intro x
    refine (weightedEmbedding_denseRange 1).induction_on w ?_ ?_
    · exact isClosed_eq (continuous_const.inner (embedGraph 1).continuous)
        (continuous_const.inner (physicalH nu A B C).continuous)
    · intro y
      rw [hGraph_core,hGraph_core,embedGraph_core,embedGraph_core]
      simp only [weightedEmbedding_zero]
      exact hFinite_symmetric nu A B C hA hB x y

/-- The capped commutator is exactly R_L [G^q,H] R_L, with the SAME
norm bound independently of L. -/
def cutoffCommutator (q L : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) : Graph q →L[ℂ] Fock :=
  (occupationCutoff L).comp ((commutatorGraph q nu A B C).comp (occupationCutoff L))

theorem cutoffCommutator_norm_le (q L : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    ‖cutoffCommutator q L nu A B C‖≤commutatorSize q C := by
  calc
    _ ≤ ‖occupationCutoff L‖*(‖commutatorGraph q nu A B C‖*‖occupationCutoff L‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1*(commutatorSize q C*1) :=
      mul_le_mul (occupationCutoff_norm_le L)
        (mul_le_mul (commutatorGraph_norm_le q nu A B C) (occupationCutoff_norm_le L)
          (norm_nonneg _) (commutatorSize_nonneg q C))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

private theorem weight_cutoff_commute (q L : ℕ) :
    (finiteMultiplier (weight q)).comp (cutoffFinite L)=
      (cutoffFinite L).comp (finiteMultiplier (weight q)) := by
  rw [cutoffFinite,finiteMultiplier_comp,finiteMultiplier_comp]
  congr 1
  funext p
  exact mul_comm _ _

theorem cutoffCommutator_identity (q L : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Graph q) :
    cutoffSameGraph q L nu A B C v-cutoffHamiltonian L nu A B C v=
      cutoffCommutator q L nu A B C v := by
  refine (weightedEmbedding_denseRange q).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    rw [cutoffSameGraph_core]
    have he : weightedEmbedding q x=finiteEmbedding (finiteMultiplier (weight q) x) := rfl
    rw [he,cutoffHamiltonian_core]
    change _=occupationCutoff L (commutatorGraph q nu A B C (occupationCutoff L (weightedEmbedding q x)))
    rw [occupationCutoff_weighted,commutatorGraph_core,occupationCutoff_core]
    unfold commutatorFinite
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
    have hw := LinearMap.congr_fun (weight_cutoff_commute q L) x
    have hy := LinearMap.congr_fun (weight_cutoff_commute q L)
      (hFinite nu A B C (cutoffFinite L x))
    simp only [LinearMap.comp_apply] at hw hy
    rw [← hw,← hy]
    rfl

/-- Complementary finite-sector projection. -/
def uncutFinite (L : ℕ) : Core →ₗ[ℂ] Core := LinearMap.id-cutoffFinite L

private theorem uncutFinite_single_of_le (L : ℕ) (p : Index)
    (hp : p.1+p.2≤L) (x : Fiber p) : uncutFinite L (DFinsupp.single p x)=0 := by
  simp only [uncutFinite,LinearMap.sub_apply,LinearMap.id_apply,
    cutoffFinite_single,if_pos hp,sub_self]

private theorem leakage_pairMinusFinite_single (C : PairTensor) (p : Index) (x : Fiber p) :
    pairMinusFinite C (DFinsupp.single p x) =
      (DFinsupp.single (p.1-1,p.2-1) (pairAnnihilate C p.1 p.2 x) : Core) := by
  rcases p with ⟨n,m⟩
  rw [pairMinusFinite,DFinsupp.lsum_single]
  cases n with
  | zero =>
    change (0 : Core) = DFinsupp.single (0,m-1) (0 : Sector 0 (m-1))
    exact (DFinsupp.single_zero (0,m-1)).symm
  | succ n =>
    cases m with
    | zero =>
      change (0 : Core) = DFinsupp.single (n,0) (0 : Sector n 0)
      exact (DFinsupp.single_zero (n,0)).symm
    | succ m => rfl

private theorem leakage_hFinite_single (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (p : Index) (x : Fiber p) :
    hFinite nu A B C (DFinsupp.single p x) =
      (nu:ℂ) • (DFinsupp.single p x : Core) +
      (DFinsupp.single p (oneBodyA p.1 p.2 A x) : Core) +
      (DFinsupp.single p (oneBodyB p.1 p.2 B x) : Core) +
      (DFinsupp.single (p.1+1,p.2+1) (pairCreate p.1 p.2 C x) : Core) +
      (DFinsupp.single (p.1-1,p.2-1) (pairAnnihilate C p.1 p.2 x) : Core) := by
  simp only [hFinite,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    oneBodyAFinite,oneBodyBFinite,pairPlusFinite,DFinsupp.lsum_single,
    LinearMap.comp_apply,DFinsupp.lsingle_apply,leakage_pairMinusFinite_single] <;> rfl



/-- A quadratic generator changes total particle number by at most two.
Low-occupation sectors therefore cannot leak above the cap. -/
theorem hFinite_no_upward_leakage (L : ℕ) (hL : 2≤L) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    (uncutFinite L).comp ((hFinite nu A B C).comp (cutoffFinite (L-2)))=0 := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  change uncutFinite L (hFinite nu A B C
    (cutoffFinite (L-2) (DFinsupp.single (n,m) x))) = 0
  by_cases hp : n+m≤L-2
  · rw [cutoffFinite_single,if_pos hp]
    have hd : n+m≤L := by omega
    have hu : (n+1)+(m+1)≤L := by omega
    have hl : (n-1)+(m-1)≤L := by omega
    have hz0 := uncutFinite_single_of_le L (n,m) hd x
    have hzA := uncutFinite_single_of_le L (n,m) hd (oneBodyA n m A x)
    have hzB := uncutFinite_single_of_le L (n,m) hd (oneBodyB n m B x)
    have hzPlus := uncutFinite_single_of_le L (n+1,m+1) hu (pairCreate n m C x)
    have hzMinus := uncutFinite_single_of_le L (n-1,m-1) hl (pairAnnihilate C n m x)
    rw [leakage_hFinite_single]
    simp only [map_add,map_smul,hz0,hzA,hzB,hzPlus,hzMinus,smul_zero,add_zero]
  · simp only [cutoffFinite_single,if_neg hp,map_zero]

theorem physical_no_upward_leakage (L : ℕ) (hL : 2≤L) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Graph 1) :
    complementaryCutoff L (physicalH nu A B C (occupationCutoff (L-2) v))=0 := by
  refine (weightedEmbedding_denseRange 1).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · intro x
    rw [occupationCutoff_weighted,hGraph_core,weightedEmbedding_zero,complementaryCutoff_core]
    have h := LinearMap.congr_fun (hFinite_no_upward_leakage L hL nu A B C) x
    simp only [LinearMap.comp_apply,uncutFinite,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.zero_apply] at h
    rw [h,map_zero]

/-- Exact boundary identity requested by the occupation construction:
(I-R_L) H R_L = (I-R_L) H (R_L-R_(L-2)). -/
theorem occupation_boundary_identity (L : ℕ) (hL : 2≤L) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Graph 1) :
    complementaryCutoff L (physicalH nu A B C (occupationCutoff L v))=
      complementaryCutoff L (physicalH nu A B C (occupationCutoff L v-occupationCutoff (L-2) v)) := by
  rw [map_sub,map_sub,physical_no_upward_leakage L hL nu A B C,sub_zero]

/-- The actual scalar number tail, retaining all full sector wavefunctions. -/
theorem tailWeight_bound (q L K : ℕ) (hq : 1≤q) (hL : 1≤L) (hLK : L≤K+2)
    (p : Index) (hp : ¬p.1+p.2≤K) :
    g p ≤ (1/(L:ℝ)^(q-1))*g p^q := by
  have hg : (L:ℝ)≤g p := by
    unfold g occupationWeight
    exact_mod_cast (show L≤p.1+p.2+1 by omega)
  have hLp : 0<(L:ℝ)^(q-1) := pow_pos (by exact_mod_cast (show 0<L by omega)) _
  have hpow : (L:ℝ)^(q-1)≤g p^(q-1) := pow_le_pow_left₀ (by positivity) hg _
  have he : q-1+1=q := Nat.sub_add_cancel hq
  have hm : g p*((L:ℝ)^(q-1))≤g p^q := by
    calc
      _ ≤ g p*(g p^(q-1)) := mul_le_mul_of_nonneg_left hpow (le_of_lt (occupationWeight_pos p))
      _ = g p^(q-1+1) := by rw [pow_succ]; ring
      _ = _ := by rw [he]
  have hd := (le_div_iff₀ hLp).mpr hm
  simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using hd

theorem graph_one_tail_bound (q L K : ℕ) (hq : 1≤q) (hL : 1≤L) (hLK : L≤K+2) (v : Core) :
    ‖weightedEmbedding 1 (v-cutoffFinite K v)‖≤
      (1/(L:ℝ)^(q-1))*‖weightedEmbedding q v‖ := by
  apply weighted_core_bound q ((weightedEmbedding 1).comp (uncutFinite K))
    (1/(L:ℝ)^(q-1)) (by positivity) ?_ ?_ v
  · intro p r hpr x y
    simp only [LinearMap.comp_apply,uncutFinite,LinearMap.sub_apply,LinearMap.id_apply,
      map_sub,cutoffFinite_single]
    split_ifs <;> simp only [sub_self,map_zero,inner_zero_left,inner_zero_right]
    simp only [sub_zero,weightedEmbedding_single,inner_smul_left,inner_smul_right,
      sector_orthogonal p r hpr,mul_zero,zero_mul]
  · intro p x
    simp only [LinearMap.comp_apply,uncutFinite,LinearMap.sub_apply,LinearMap.id_apply,cutoffFinite_single]
    split_ifs with hp
    · simp only [sub_self,map_zero,norm_zero]
      exact mul_nonneg
        (mul_nonneg (by positivity) (pow_nonneg (occupationWeight_pos p).le q)) (norm_nonneg x)
    · simp only [sub_zero,weightedEmbedding_single,norm_smul,weight,pow_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (occupationWeight_pos p),LinearIsometry.norm_map]
      exact mul_le_mul_of_nonneg_right (tailWeight_bound q L K hq hL hLK p hp) (norm_nonneg x)

private theorem physicalH_core_bound (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Core) :
    ‖finiteEmbedding (hFinite nu A B C v)‖≤hSize nu A B C*‖weightedEmbedding 1 v‖ := by
  simpa only [weightedEmbedding_zero,pow_zero,one_mul] using hFinite_weighted_bound 0 nu A B C v

/-- Exact two-tail decomposition on the physical full finite-particle core. -/
theorem cutoff_tail_decomposition (L : ℕ) (hL : 2≤L) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Core) :
    finiteEmbedding (hFinite nu A B C v)-cutoffHamiltonian L nu A B C (finiteEmbedding v)=
      complementaryCutoff L (finiteEmbedding (hFinite nu A B C (v-cutoffFinite (L-2) v)))+
      occupationCutoff L (finiteEmbedding (hFinite nu A B C (v-cutoffFinite L v))) := by
  have hz : complementaryCutoff L (finiteEmbedding (hFinite nu A B C (cutoffFinite (L-2) v)))=0 := by
    have h := physical_no_upward_leakage L hL nu A B C (weightedEmbedding 1 v)
    simpa only [occupationCutoff_weighted,hGraph_core,weightedEmbedding_zero] using h
  simp only [map_sub]
  rw [hz,sub_zero,cutoffHamiltonian_core]
  rw [← occupationCutoff_core L (hFinite nu A B C (cutoffFinite L v)),complementaryCutoff_eq]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply]
  abel

theorem cutoff_tail_core_bound (q L : ℕ) (hq : 2≤q) (hL : 2≤L) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Core) :
    ‖finiteEmbedding (hFinite nu A B C v)-cutoffHamiltonian L nu A B C (finiteEmbedding v)‖≤
      (2*hSize nu A B C/(L:ℝ)^(q-1))*‖weightedEmbedding q v‖ := by
  rw [cutoff_tail_decomposition L hL nu A B C]
  have hs := graph_one_tail_bound q L (L-2) (by omega) (by omega) (by omega) v
  have ht := graph_one_tail_bound q L L (by omega) (by omega) (by omega) v
  calc
    _ ≤ ‖complementaryCutoff L (finiteEmbedding (hFinite nu A B C (v-cutoffFinite (L-2) v)))‖+
        ‖occupationCutoff L (finiteEmbedding (hFinite nu A B C (v-cutoffFinite L v)))‖ := norm_add_le _ _
    _ ≤ hSize nu A B C*‖weightedEmbedding 1 (v-cutoffFinite (L-2) v)‖+
        hSize nu A B C*‖weightedEmbedding 1 (v-cutoffFinite L v)‖ := by
      apply add_le_add
      · exact ((complementaryCutoff L).le_of_opNorm_le (complementaryCutoff_norm_le L) _).trans
          (by simpa only [one_mul] using physicalH_core_bound nu A B C (v-cutoffFinite (L-2) v))
      · exact ((occupationCutoff L).le_of_opNorm_le (occupationCutoff_norm_le L) _).trans
          (by simpa only [one_mul] using physicalH_core_bound nu A B C (v-cutoffFinite L v))
    _ ≤ hSize nu A B C*((1/(L:ℝ)^(q-1))*‖weightedEmbedding q v‖)+
        hSize nu A B C*((1/(L:ℝ)^(q-1))*‖weightedEmbedding q v‖) :=
      add_le_add (mul_le_mul_of_nonneg_left hs (hSize_nonneg nu A B C))
        (mul_le_mul_of_nonneg_left ht (hSize_nonneg nu A B C))
    _ = _ := by ring

/-- Actual H-H_L:D_q->Fock, with the original uniform L^(1-q) tail. -/
def cutoffTail (q L : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    Graph q →L[ℂ] Fock :=
  (physicalH nu A B C).comp (graphInclusion 1 q)-
    (cutoffHamiltonian L nu A B C).comp (embedGraph q)

theorem cutoffTail_norm_le (q L : ℕ) (hq : 2≤q) (hL : 2≤L) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    ‖cutoffTail q L nu A B C‖≤2*hSize nu A B C/(L:ℝ)^(q-1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold hSize; positivity)
  intro v
  refine (weightedEmbedding_denseRange q).induction_on v ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro x
    simp only [cutoffTail,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      graphInclusion_core 1 q (by omega),hGraph_core,weightedEmbedding_zero,embedGraph_core]
    exact cutoff_tail_core_bound q L hq hL nu A B C x

theorem cutoffTail_bound (q L : ℕ) (hq : 2≤q) (hL : 2≤L) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (v : Graph q) :
    ‖physicalH nu A B C (graphInclusion 1 q v)-
        cutoffHamiltonian L nu A B C (embedGraph q v)‖≤
      (2*hSize nu A B C/(L:ℝ)^(q-1))*‖v‖ :=
  (cutoffTail q L nu A B C).le_of_opNorm_le (cutoffTail_norm_le q L hq hL nu A B C) v

section TensorSubtraction
variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']

theorem tensorMap_sub_left (A D : E →L[ℂ] E') (B : F →L[ℂ] F') :
    HilbertTensor.map (A-D) B=HilbertTensor.map A B-HilbertTensor.map D B := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [Completion.coe_add,hx,hy]; abel
    | tmul x y => simp [HilbertTensor.map_coe,TensorProduct.sub_tmul,Completion.coe_sub]

theorem tensorMap_sub_right (A : E →L[ℂ] E') (B D : F →L[ℂ] F') :
    HilbertTensor.map A (B-D)=HilbertTensor.map A B-HilbertTensor.map A D := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [Completion.coe_add,hx,hy]; abel
    | tmul x y => simp [HilbertTensor.map_coe,TensorProduct.tmul_sub,Completion.coe_sub]
end TensorSubtraction

theorem rawOneBody_sub (A D : OneParticle →L[ℂ] OneParticle) (n : ℕ) :
    rawOneBody (A-D) n=rawOneBody A n-rawOneBody D n := by
  induction n with
  | zero => simp [rawOneBody]
  | succ n ih =>
    rw [rawOneBody_succ_value,rawOneBody_succ_value,rawOneBody_succ_value]
    ext x
    simp only [tensorMap_sub_left,ih,tensorMap_sub_right,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,map_sub,map_add]
    abel

theorem oneBodyDegree_sub (A D : OneParticle →L[ℂ] OneParticle) (n : ℕ) :
    oneBodyDegree n (A-D)=oneBodyDegree n A-oneBodyDegree n D := by
  ext x
  delta oneBodyDegree
  simp only [rawOneBody_sub,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply,map_sub]

theorem oneBodyA_sub (A D : OneParticle →L[ℂ] OneParticle) (n m : ℕ) :
    oneBodyA n m (A-D)=oneBodyA n m A-oneBodyA n m D := by
  delta oneBodyA
  simp only [oneBodyDegree_sub,tensorMap_sub_left]

theorem oneBodyB_sub (B D : OneParticle →L[ℂ] OneParticle) (n m : ℕ) :
    oneBodyB n m (B-D)=oneBodyB n m B-oneBodyB n m D := by
  delta oneBodyB
  simp only [oneBodyDegree_sub,tensorMap_sub_right]

theorem pairCreate_sub (n m : ℕ) (C D : PairTensor) :
    pairCreate n m (C-D)=pairCreate n m C-pairCreate n m D :=
  (pairCreateFamily n m).map_sub C D

theorem pairAnnihilateSucc_sub (n m : ℕ) (C D : PairTensor) :
    pairAnnihilateSucc n m (C-D)=pairAnnihilateSucc n m C-pairAnnihilateSucc n m D := by
  simp only [pairAnnihilateSucc,pairCreate_sub,map_sub]

theorem oneBodyAFinite_sub (A D : OneParticle →L[ℂ] OneParticle) :
    oneBodyAFinite (A-D)=oneBodyAFinite A-oneBodyAFinite D := by
  apply DFinsupp.lhom_ext'
  intro p
  apply LinearMap.ext
  intro x
  simp only [oneBodyAFinite,DFinsupp.lsum_single,DFinsupp.lsingle_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    oneBodyA_sub,ContinuousLinearMap.sub_apply,map_sub,DFinsupp.single_sub]
  change (DFinsupp.single p ((oneBodyA p.1 p.2 A - oneBodyA p.1 p.2 D) x) : Core) =
    DFinsupp.single p (oneBodyA p.1 p.2 A x) - DFinsupp.single p (oneBodyA p.1 p.2 D x)
  rw [ContinuousLinearMap.sub_apply,DFinsupp.single_sub]

theorem oneBodyBFinite_sub (B D : OneParticle →L[ℂ] OneParticle) :
    oneBodyBFinite (B-D)=oneBodyBFinite B-oneBodyBFinite D := by
  apply DFinsupp.lhom_ext'
  intro p
  apply LinearMap.ext
  intro x
  simp only [oneBodyBFinite,DFinsupp.lsum_single,DFinsupp.lsingle_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    oneBodyB_sub,ContinuousLinearMap.sub_apply,map_sub,DFinsupp.single_sub]
  change (DFinsupp.single p ((oneBodyB p.1 p.2 B - oneBodyB p.1 p.2 D) x) : Core) =
    DFinsupp.single p (oneBodyB p.1 p.2 B x) - DFinsupp.single p (oneBodyB p.1 p.2 D x)
  rw [ContinuousLinearMap.sub_apply,DFinsupp.single_sub]

theorem pairPlusFinite_sub (C D : PairTensor) :
    pairPlusFinite (C-D)=pairPlusFinite C-pairPlusFinite D := by
  apply DFinsupp.lhom_ext'
  intro p
  apply LinearMap.ext
  intro x
  simp only [pairPlusFinite,DFinsupp.lsum_single,DFinsupp.lsingle_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    pairCreate_sub,ContinuousLinearMap.sub_apply,map_sub,DFinsupp.single_sub]
  change (DFinsupp.single (p.1+1,p.2+1) ((pairCreate p.1 p.2 C - pairCreate p.1 p.2 D) x) : Core) =
    DFinsupp.single (p.1+1,p.2+1) (pairCreate p.1 p.2 C x) - DFinsupp.single (p.1+1,p.2+1) (pairCreate p.1 p.2 D x)
  rw [ContinuousLinearMap.sub_apply,DFinsupp.single_sub]

theorem pairMinusFinite_sub (C D : PairTensor) :
    pairMinusFinite (C-D)=pairMinusFinite C-pairMinusFinite D := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  change pairMinusFinite (C-D) (DFinsupp.single (n,m) x : Core) =
    pairMinusFinite C (DFinsupp.single (n,m) x : Core) -
      pairMinusFinite D (DFinsupp.single (n,m) x : Core)
  rw [leakage_pairMinusFinite_single,leakage_pairMinusFinite_single,
    leakage_pairMinusFinite_single]
  cases n with
  | zero =>
    have hz (E : PairTensor) : pairAnnihilate E 0 m x = (0 : Sector 0 (m-1)) := rfl
    rw [hz (C-D),hz C,hz D]
    simp only [DFinsupp.single_zero,sub_self]
  | succ n =>
    cases m with
    | zero =>
      have hz (E : PairTensor) : pairAnnihilate E (n+1) 0 x = (0 : Sector n 0) := rfl
      rw [hz (C-D),hz C,hz D]
      simp only [DFinsupp.single_zero,sub_self]
    | succ m =>
      change (DFinsupp.single (n,m) (pairAnnihilateSucc n m (C-D) x) : Core) =
        (DFinsupp.single (n,m) (pairAnnihilateSucc n m C x) : Core) -
          (DFinsupp.single (n,m) (pairAnnihilateSucc n m D x) : Core)
      have hs : pairAnnihilateSucc n m (C-D) x =
          pairAnnihilateSucc n m C x - pairAnnihilateSucc n m D x :=
        DFunLike.congr_fun (pairAnnihilateSucc_sub n m C D) x
      exact (congrArg (fun z : Sector n m => (DFinsupp.single (n,m) z : Core)) hs).trans
        (DFinsupp.single_sub (n,m) _ _)

theorem hFinite_sub (nu mu : ℝ) (A B D E : OneParticle →L[ℂ] OneParticle) (C F : PairTensor) :
    hFinite (nu-mu) (A-D) (B-E) (C-F)=hFinite nu A B C-hFinite mu D E F := by
  apply LinearMap.ext
  intro v
  simp only [hFinite,oneBodyAFinite_sub,oneBodyBFinite_sub,pairPlusFinite_sub,pairMinusFinite_sub,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    Complex.ofReal_sub]
  rw [sub_smul]
  abel

/-- Actual coefficient norm continuity is earned by the literal generator
subtraction identity; no time-regularity field is supplied as generator data. -/
theorem hGraph_sub (q : ℕ) (nu mu : ℝ)
    (A B D E : OneParticle →L[ℂ] OneParticle) (C F : PairTensor) :
    hGraph q (nu-mu) (A-D) (B-E) (C-F)=hGraph q nu A B C-hGraph q mu D E F := by
  ext v
  refine (weightedEmbedding_denseRange (q+1)).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    simp only [hGraph_core,hFinite_sub,LinearMap.sub_apply,map_sub,ContinuousLinearMap.sub_apply]

theorem hGraph_difference_bound (q : ℕ) (nu mu : ℝ)
    (A B D E : OneParticle →L[ℂ] OneParticle) (C F : PairTensor) :
    ‖hGraph q nu A B C-hGraph q mu D E F‖≤
      (3:ℝ)^q*hSize (nu-mu) (A-D) (B-E) (C-F) := by
  rw [← hGraph_sub]
  exact hGraph_norm_le _ _ _ _ _

theorem cutoffHamiltonian_sub (L : ℕ) (nu mu : ℝ)
    (A B D E : OneParticle →L[ℂ] OneParticle) (C F : PairTensor) :
    cutoffHamiltonian L (nu-mu) (A-D) (B-E) (C-F)=
      cutoffHamiltonian L nu A B C-cutoffHamiltonian L mu D E F := by
  ext v
  simp only [cutoffHamiltonian,ContinuousLinearMap.comp_apply,hGraph_sub,ContinuousLinearMap.sub_apply,map_sub]

theorem cutoffSameGraph_sub (q L : ℕ) (nu mu : ℝ)
    (A B D E : OneParticle →L[ℂ] OneParticle) (C F : PairTensor) :
    cutoffSameGraph q L (nu-mu) (A-D) (B-E) (C-F)=
      cutoffSameGraph q L nu A B C-cutoffSameGraph q L mu D E F := by
  ext v
  simp only [cutoffSameGraph,ContinuousLinearMap.comp_apply,hGraph_sub,ContinuousLinearMap.sub_apply,map_sub]

theorem cutoffHamiltonian_difference_bound (L : ℕ) (nu mu : ℝ)
    (A B D E : OneParticle →L[ℂ] OneParticle) (C F : PairTensor) :
    ‖cutoffHamiltonian L nu A B C-cutoffHamiltonian L mu D E F‖≤
      (((L+1:ℕ):ℝ))*hSize (nu-mu) (A-D) (B-E) (C-F) := by
  rw [← cutoffHamiltonian_sub]
  simpa only [mul_comm] using cutoffHamiltonian_norm_le L (nu-mu) (A-D) (B-E) (C-F)

theorem cutoffSameGraph_difference_bound (q L : ℕ) (nu mu : ℝ)
    (A B D E : OneParticle →L[ℂ] OneParticle) (C F : PairTensor) :
    ‖cutoffSameGraph q L nu A B C-cutoffSameGraph q L mu D E F‖≤
      ((3:ℝ)^q*((L+1:ℕ):ℝ))*hSize (nu-mu) (A-D) (B-E) (C-F) := by
  rw [← cutoffSameGraph_sub]
  exact (cutoffSameGraph_norm_le q L (nu-mu) (A-D) (B-E) (C-F)).trans_eq (by ring)

private theorem continuous_of_generator_difference {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] (T : ℝ → (OneParticle →L[ℂ] OneParticle) →
      (OneParticle →L[ℂ] OneParticle) → PairTensor → Y) (K : ℝ)
    (hbound : ∀ nu mu A B D E C F,‖T nu A B C-T mu D E F‖≤
      K*hSize (nu-mu) (A-D) (B-E) (C-F))
    (nu : X → ℝ) (A B : X → OneParticle →L[ℂ] OneParticle) (C : X → PairTensor)
    (hnu : Continuous nu) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
    Continuous (fun t => T (nu t) (A t) (B t) (C t)) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Continuous (fun t => K*hSize (nu t-nu s) (A t-A s) (B t-B s) (C t-C s)) := by
    unfold hSize
    fun_prop
  have hl : Tendsto (fun t => K*hSize (nu t-nu s) (A t-A s) (B t-B s) (C t-C s)) (𝓝 s) (𝓝 0) := by
    simpa only [hSize,sub_self,abs_zero,norm_zero,mul_zero,add_zero] using (hc.continuousAt (x := s)).tendsto
  exact squeeze_zero (fun t => norm_nonneg _) (fun t => hbound (nu t) (nu s) (A t) (B t) (A s) (B s) (C t) (C s)) hl

theorem continuous_hGraph {X : Type*} [TopologicalSpace X] (q : ℕ)
    (nu : X → ℝ) (A B : X → OneParticle →L[ℂ] OneParticle) (C : X → PairTensor)
    (hnu : Continuous nu) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
    Continuous (fun t => hGraph q (nu t) (A t) (B t) (C t)) :=
  continuous_of_generator_difference (hGraph q) ((3:ℝ)^q) (hGraph_difference_bound q) nu A B C hnu hA hB hC

theorem continuous_cutoffHamiltonian {X : Type*} [TopologicalSpace X] (L : ℕ)
    (nu : X → ℝ) (A B : X → OneParticle →L[ℂ] OneParticle) (C : X → PairTensor)
    (hnu : Continuous nu) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
    Continuous (fun t => cutoffHamiltonian L (nu t) (A t) (B t) (C t)) :=
  continuous_of_generator_difference (cutoffHamiltonian L) (((L+1:ℕ):ℝ))
    (cutoffHamiltonian_difference_bound L) nu A B C hnu hA hB hC

/-- ROOT's immediate Banach-Volterra consumer on EACH graph domain. -/
theorem continuous_cutoffSameGraph {X : Type*} [TopologicalSpace X] (q L : ℕ)
    (nu : X → ℝ) (A B : X → OneParticle →L[ℂ] OneParticle) (C : X → PairTensor)
    (hnu : Continuous nu) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
    Continuous (fun t => cutoffSameGraph q L (nu t) (A t) (B t) (C t)) :=
  continuous_of_generator_difference (cutoffSameGraph q L) ((3:ℝ)^q*((L+1:ℕ):ℝ))
    (cutoffSameGraph_difference_bound q L) nu A B C hnu hA hB hC

end SixBirdsQGGR.Literature.PhysicalOccupationGenerators
end
