import SixBirdsQGGR.Literature.DimensionIndependentPhysicalSectors
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! P6394 SOURCE CANDIDATE / ROOT alone checks. Actual weighted number
coordinates on the SAME physical Fock and full occupation sectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped TensorProduct InnerProductSpace BigOperators Topology ENNReal
open UniformSpace Filter
namespace SixBirdsQGGR.Literature.PhysicalOccupationDomains
open ActualFiniteModeFockIdentification (ChargedFock)
open DimensionIndependentPhysicalSectors

abbrev Fock := ChargedFock
abbrev Core := FiniteParticle
abbrev Index := SectorIndex
abbrev Fiber := SectorFamily

local instance domainFockNormed : NormedAddCommGroup Fock := physicalFockNormed
local instance domainFockSeminormed : SeminormedAddCommGroup Fock := physicalFockSeminormed
local instance domainFockAddGroup : AddCommGroup Fock := physicalFockAddGroup
local instance domainFockAddMonoid : AddCommMonoid Fock := physicalFockAddMonoid
local instance domainFockInner : InnerProductSpace ℂ Fock := physicalFockInner
local instance domainFockComplex : NormedSpace ℂ Fock := physicalFockComplex
local instance domainFockModule : Module ℂ Fock := physicalFockModule
local instance domainFockReal : NormedSpace ℝ Fock := physicalFockReal
local instance domainFockRealModule : Module ℝ Fock := physicalFockRealModule
local instance domainSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := physicalSectorInner n m
local instance domainSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := physicalSectorComplex n m
local instance domainSectorModule (n m : ℕ) : Module ℂ (Sector n m) := physicalSectorModule n m
local instance domainCoreModule : Module ℂ Core := inferInstance
local instance domainDecidableNonzero (p : Index) (x : Fiber p) : Decidable (x ≠ 0) :=
  Classical.propDecidable _
abbrev g := occupationWeight

theorem g_one_le (p : Index) : 1 ≤ g p := by
  unfold g occupationWeight
  exact_mod_cast (show 1 ≤ p.1+p.2+1 by omega)
theorem g_ne_zero (p : Index) : g p ≠ 0 := ne_of_gt (occupationWeight_pos p)

/-- Scalar multiplication of every FULL sector, with finite sector support. -/
def finiteMultiplier (a : Index → ℂ) : Core →ₗ[ℂ] Core :=
  DFinsupp.lsum ℂ (fun p => (DFinsupp.lsingle p).comp (a p • LinearMap.id))

@[simp] theorem finiteMultiplier_single (a : Index → ℂ) (p : Index) (x : Fiber p) :
    finiteMultiplier a (DFinsupp.single p x) = DFinsupp.single p (a p • x) := by
  simp [finiteMultiplier,DFinsupp.lsum_single]

@[simp] theorem finiteMultiplier_apply (a : Index → ℂ) (v : Core) (p : Index) :
    finiteMultiplier a v p = a p • v p := by
  induction v using DFinsupp.induction with
  | h0 => simp
  | @ha i x v hi hx ih =>
    simp only [map_add,DFinsupp.add_apply,finiteMultiplier_single,smul_add,ih]
    by_cases h : i=p
    · subst p; simp
    · simp [h,Ne.symm h]

theorem finiteMultiplier_comp (a b : Index → ℂ) :
    (finiteMultiplier a).comp (finiteMultiplier b) = finiteMultiplier (fun p => a p*b p) := by
  ext v p
  simp only [LinearMap.comp_apply,finiteMultiplier_apply,smul_smul]

@[simp] theorem finiteMultiplier_one : finiteMultiplier (fun _ => 1) = LinearMap.id := by
  ext v p
  simp

/-- Concrete finite-core physical diagonal, before any completion. -/
def coreDiagonal (a : Index → ℂ) : Core →ₗ[ℂ] Fock :=
  finiteEmbedding.comp (finiteMultiplier a)

@[simp] theorem coreDiagonal_single (a : Index → ℂ) (p : Index) (x : Fiber p) :
    coreDiagonal a (DFinsupp.single p x) = a p • sectorInclusion p.1 p.2 x := by
  simp [coreDiagonal]

theorem coreDiagonal_expansion (a : Index → ℂ) (v : Core) :
    coreDiagonal a v = ∑ p ∈ v.support, sectorInclusion p.1 p.2 (a p • v p) := by
  classical
  have he : coreDiagonal a = DFinsupp.lsum ℂ
      (fun p => (sectorInclusion p.1 p.2).toLinearMap.comp (a p • LinearMap.id)) := by
    apply DFinsupp.lhom_ext'
    intro p
    ext x
    simp [coreDiagonal,DFinsupp.lsum_single]
  rw [he,DFinsupp.lsum_apply_apply,DFinsupp.sumAddHom_apply]
  rfl

theorem coreDiagonal_norm_sq (a : Index → ℂ) (v : Core) :
    ‖coreDiagonal a v‖^2 = ∑ p ∈ v.support,(‖a p‖*‖v p‖)^2 := by
  classical
  rw [coreDiagonal_expansion,sectorOrthogonalFamily.norm_sum]
  simp only [norm_smul]

theorem finiteEmbedding_norm_sq (v : Core) :
    ‖finiteEmbedding v‖^2 = ∑ p ∈ v.support,‖v p‖^2 := by
  have he : coreDiagonal (fun _ => 1) v=finiteEmbedding v := by simp [coreDiagonal]
  simpa only [he,norm_one,one_mul] using coreDiagonal_norm_sq (fun _ => 1) v

theorem coreDiagonal_bound (a : Index → ℂ) (c : ℝ) (hc : 0≤c)
    (ha : ∀ p,‖a p‖≤c) (v : Core) : ‖coreDiagonal a v‖ ≤ c*‖finiteEmbedding v‖ := by
  classical
  have hs : ‖coreDiagonal a v‖^2 ≤ (c*‖finiteEmbedding v‖)^2 := by
    rw [coreDiagonal_norm_sq,mul_pow,finiteEmbedding_norm_sq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    simpa only [mul_pow] using pow_le_pow_left₀ (show 0≤‖a p‖*‖v p‖ by positivity)
      (mul_le_mul_of_nonneg_right (ha p) (norm_nonneg _)) 2
  nlinarith [norm_nonneg (coreDiagonal a v),mul_nonneg hc (norm_nonneg (finiteEmbedding v))]

/-- Actual bounded diagonal extension to physical Fock. Every use below
proves the coefficient bound that makes this extension agree with the core. -/
def diagonal (a : Index → ℂ) : Fock →L[ℂ] Fock :=
  (coreDiagonal a).extendOfNorm finiteEmbedding

theorem diagonal_core (a : Index → ℂ) (c : ℝ) (hc : 0≤c) (ha : ∀ p,‖a p‖≤c) (v : Core) :
    diagonal a (finiteEmbedding v) = coreDiagonal a v :=
  LinearMap.extendOfNorm_eq finiteEmbedding_denseRange ⟨c,coreDiagonal_bound a c hc ha⟩ v

theorem diagonal_norm_le (a : Index → ℂ) (c : ℝ) (hc : 0≤c) (ha : ∀ p,‖a p‖≤c) :
    ‖diagonal a‖≤c :=
  LinearMap.opNorm_extendOfNorm_le finiteEmbedding_denseRange hc (coreDiagonal_bound a c hc ha)

/-- Actual sector coordinate map, using the independently constructed old
physical Fock/sector Hilbert unitary rather than modal coordinates. -/
def component (p : Index) : Fock →L[ℂ] Fiber p :=
  ({ toFun := fun v => (sectorsToFock.symm v) p
     map_add' := fun v w => by simp
     map_smul' := fun c v => by simp } : Fock →ₗ[ℂ] Fiber p).mkContinuous 1 (by
       intro v
       simpa only [one_mul,LinearIsometryEquiv.norm_map] using
         lp.norm_apply_le_norm (show (2:ℝ≥0∞)≠0 by norm_num) (sectorsToFock.symm v) p)

@[simp] theorem component_inclusion (p q : Index) (x : Fiber q) :
    component p (sectorInclusion q.1 q.2 x) = (lp.single 2 q x : SectorHilbert) p := by
  change (sectorsToFock.symm (sectorInclusion q.1 q.2 x)) p = _
  rw [← sectorsToFock_single,LinearIsometryEquiv.symm_apply_apply]

@[simp] theorem component_core (p : Index) (v : Core) : component p (finiteEmbedding v)=v p := by
  induction v using DFinsupp.induction with
  | h0 => simp
  | @ha i x v hi hx ih =>
    simp only [map_add,finiteEmbedding_single,DFinsupp.add_apply,ih,component_inclusion]
    simp only [lp.single_apply,DFinsupp.single_apply]
    by_cases h : i = p
    · subst p; simp
    · simp [Pi.single,h,Ne.symm h]

theorem component_ext {v w : Fock} (h : ∀ p,component p v=component p w) : v=w := by
  apply sectorsToFock.symm.injective
  ext p
  exact h p

theorem component_diagonal (a : Index → ℂ) (c : ℝ) (hc : 0≤c) (ha : ∀ p,‖a p‖≤c)
    (p : Index) (v : Fock) : component p (diagonal a v)=a p • component p v := by
  refine finiteEmbedding_denseRange.induction_on v ?_ ?_
  · exact isClosed_eq ((component p).continuous.comp (diagonal a).continuous)
      (continuous_const.smul (component p).continuous)
  · intro x
    rw [diagonal_core a c hc ha]
    change component p (finiteEmbedding (finiteMultiplier a x)) = _
    rw [component_core,finiteMultiplier_apply,component_core]

/-- Integer graph coordinates G^q, on the complete physical sector core. -/
def weight (q : ℕ) (p : Index) : ℂ := (g p ^ q : ℝ)
def inverseWeight (q : ℕ) (p : Index) : ℂ := (weight q p)⁻¹

def weightedEmbedding (q : ℕ) : Core →ₗ[ℂ] Fock := coreDiagonal (weight q)

@[simp] theorem weight_ne_zero (q : ℕ) (p : Index) : weight q p≠0 := by
  change ((g p ^ q : ℝ) : ℂ) ≠ 0
  exact_mod_cast pow_ne_zero q (g_ne_zero p)

@[simp] theorem weightedEmbedding_zero : weightedEmbedding 0 = finiteEmbedding := by
  unfold weightedEmbedding
  have hw : weight 0 = fun _ => (1:ℂ) := by
    funext p
    simp [weight]
  rw [hw]
  simp only [coreDiagonal,finiteMultiplier_one,LinearMap.comp_id]

@[simp] theorem weightedEmbedding_single (q : ℕ) (p : Index) (x : Fiber p) :
    weightedEmbedding q (DFinsupp.single p x) = weight q p • sectorInclusion p.1 p.2 x := by
  simp [weightedEmbedding]

@[simp] theorem component_weightedEmbedding (q : ℕ) (p : Index) (v : Core) :
    component p (weightedEmbedding q v) = weight q p • v p := by
  simp [weightedEmbedding,coreDiagonal,finiteMultiplier_apply]

theorem weightedEmbedding_denseRange (q : ℕ) : DenseRange (weightedEmbedding q) := by
  apply finiteEmbedding_denseRange.mono
  rintro _ ⟨v,rfl⟩
  refine ⟨finiteMultiplier (inverseWeight q) v,?_⟩
  change finiteEmbedding (finiteMultiplier (weight q) (finiteMultiplier (inverseWeight q) v))=finiteEmbedding v
  have hm := LinearMap.congr_fun (finiteMultiplier_comp (weight q) (inverseWeight q)) v
  simp only [LinearMap.comp_apply] at hm
  rw [hm]
  have hi : (fun p => weight q p*inverseWeight q p)=(fun _ => (1:ℂ)) := by
    funext p
    exact mul_inv_cancel₀ (weight_ne_zero q p)
  rw [hi,finiteMultiplier_one,LinearMap.id_apply]

theorem weightedEmbedding_injective (q : ℕ) : Function.Injective (weightedEmbedding q) := by
  intro v w h
  ext p
  have hp := congrArg (component p) h
  simpa only [component_weightedEmbedding,smul_right_inj (weight_ne_zero q p)] using hp

theorem weightedEmbedding_norm_sq (q : ℕ) (v : Core) :
    ‖weightedEmbedding q v‖^2 = ∑ p ∈ v.support,(g p^q*‖v p‖)^2 := by
  simpa only [weightedEmbedding,weight,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (le_of_lt (occupationWeight_pos _)) _)] using coreDiagonal_norm_sq (weight q) v

theorem inverseWeight_norm_le (q : ℕ) (p : Index) : ‖inverseWeight q p‖≤1 := by
  simp only [inverseWeight,norm_inv,weight,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (le_of_lt (occupationWeight_pos p)) q)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (g_one_le p))

/-- D_q is a Banach space of weighted physical coordinates; its ambient
embedding is G^(-q). The range is identified with the actual lp domain below. -/
abbrev Graph (_q : ℕ) := Fock

def embedGraph (q : ℕ) : Graph q →L[ℂ] Fock := diagonal (inverseWeight q)

theorem embedGraph_norm_le (q : ℕ) : ‖embedGraph q‖≤1 :=
  diagonal_norm_le _ 1 (by norm_num) (inverseWeight_norm_le q)

@[simp] theorem embedGraph_component (q : ℕ) (p : Index) (v : Graph q) :
    component p (embedGraph q v) = inverseWeight q p • component p v :=
  component_diagonal _ 1 (by norm_num) (inverseWeight_norm_le q) p v

@[simp] theorem embedGraph_core (q : ℕ) (v : Core) :
    embedGraph q (weightedEmbedding q v)=finiteEmbedding v := by
  apply component_ext
  intro p
  simp only [embedGraph_component,component_weightedEmbedding,component_core,smul_smul,
    inverseWeight,inv_mul_cancel₀ (weight_ne_zero q p),one_smul]

theorem embedGraph_injective (q : ℕ) : Function.Injective (embedGraph q) := by
  intro v w h
  apply component_ext
  intro p
  have hp := congrArg (component p) h
  rw [embedGraph_component,embedGraph_component] at hp
  exact (smul_right_inj (show inverseWeight q p ≠ 0 from inv_ne_zero (weight_ne_zero q p))).mp hp

/-- Literal weighted sector wavefunction; no finite-modal restriction. -/
def weightedCoordinates (q : ℕ) (v : Fock) : ∀ p : Index,Fiber p :=
  fun p => weight q p • component p v

def InDomain (q : ℕ) (v : Fock) : Prop := Memℓp (weightedCoordinates q v) 2

/-- Exact range/domain identification for all full sector wavefunctions. -/
theorem inDomain_iff_range (q : ℕ) (v : Fock) :
    InDomain q v ↔ v ∈ LinearMap.range (embedGraph q).toLinearMap := by
  constructor
  · intro hv
    let w : SectorHilbert := ⟨weightedCoordinates q v,hv⟩
    refine ⟨sectorsToFock w,?_⟩
    change embedGraph q (sectorsToFock w) = v
    apply component_ext
    intro p
    rw [embedGraph_component]
    change inverseWeight q p • ((sectorsToFock.symm (sectorsToFock w)) p) = component p v
    rw [LinearIsometryEquiv.symm_apply_apply]
    change inverseWeight q p • (weight q p • component p v)=component p v
    rw [smul_smul,inverseWeight,inv_mul_cancel₀ (weight_ne_zero q p),one_smul]
  · rintro ⟨w,rfl⟩
    change InDomain q (embedGraph q w)
    have he : weightedCoordinates q (embedGraph q w) = fun p => (sectorsToFock.symm w) p := by
      funext p
      simp only [weightedCoordinates,embedGraph_component,smul_smul,inverseWeight,
        mul_inv_cancel₀ (weight_ne_zero q p),one_smul]
      rfl
    rw [InDomain,he]
    exact lp.memℓp _

/-- The Banach norm is EXACTLY ||G^q v||, in actual full sector coordinates. -/
theorem graph_norm_identification (q : ℕ) (w : Graph q) :
    ‖(⟨weightedCoordinates q (embedGraph q w),(inDomain_iff_range q _).mpr ⟨w,rfl⟩⟩ : SectorHilbert)‖ = ‖w‖ := by
  have he : (⟨weightedCoordinates q (embedGraph q w),(inDomain_iff_range q _).mpr ⟨w,rfl⟩⟩ : SectorHilbert) =
      sectorsToFock.symm w := by
    ext p
    simp only [weightedCoordinates,embedGraph_component,smul_smul,inverseWeight,
      mul_inv_cancel₀ (weight_ne_zero q p),one_smul]
    rfl
  rw [he,LinearIsometryEquiv.norm_map]

/-- Actual physical domain as a submodule, with the previously proved
literal weighted-lp membership criterion. Its graph Banach realization is Graph q. -/
def actualDomain (q : ℕ) : Submodule ℂ Fock := LinearMap.range (embedGraph q).toLinearMap

def graphDomainEquiv (q : ℕ) : Graph q ≃ₗ[ℂ] actualDomain q :=
  LinearEquiv.ofInjective (embedGraph q).toLinearMap (embedGraph_injective q)

theorem actualDomain_mem_iff (q : ℕ) (v : Fock) : v ∈ actualDomain q ↔ InDomain q v :=
  (inDomain_iff_range q v).symm

/-- Literal unbounded G^q on its actual domain. No bounded G^q on all
Fock is presumed: only its graph-coordinate inverse is used. -/
def numberPower (q : ℕ) : actualDomain q →ₗ[ℂ] Fock := (graphDomainEquiv q).symm.toLinearMap

@[simp] theorem numberPower_physical (q : ℕ) (v : actualDomain q) :
    embedGraph q (numberPower q v)=(v:Fock) := by
  exact congrArg Subtype.val ((graphDomainEquiv q).apply_symm_apply v)

@[simp] theorem numberPower_graph (q : ℕ) (v : Graph q) :
    numberPower q (graphDomainEquiv q v)=v := (graphDomainEquiv q).symm_apply_apply v

theorem numberPower_component (q : ℕ) (p : Index) (v : actualDomain q) :
    component p (numberPower q v)=weight q p • component p (v:Fock) := by
  have h := congrArg (component p) (numberPower_physical q v)
  rw [embedGraph_component] at h
  rw [← h,smul_smul,inverseWeight,mul_inv_cancel₀ (weight_ne_zero q p),one_smul]

/-- The actual graph norm is ||G^q v||; Graph q is its complete isometric
coordinate realization, and the ambient inclusion is contractive. -/
def actualGraphNorm (q : ℕ) (v : actualDomain q) : ℝ := ‖numberPower q v‖

theorem actualGraphNorm_graph (q : ℕ) (v : Graph q) :
    actualGraphNorm q (graphDomainEquiv q v)=‖v‖ := by simp [actualGraphNorm]

/-- Every complete sector wavefunction lies in every number graph domain;
sharp packet membership needs no free-energy hypothesis or modal filter. -/
theorem sector_in_domain (q : ℕ) (p : Index) (x : Fiber p) :
    InDomain q (sectorInclusion p.1 p.2 x) := by
  apply (inDomain_iff_range q _).mpr
  refine ⟨weightedEmbedding q (DFinsupp.single p x),?_⟩
  change embedGraph q (weightedEmbedding q (DFinsupp.single p x)) = _
  rw [embedGraph_core,finiteEmbedding_single]

/-- Finite physical sector support is dense in EVERY graph norm. -/
theorem graph_core_dense (q : ℕ) : DenseRange (weightedEmbedding q : Core → Graph q) :=
  weightedEmbedding_denseRange q

@[simp] theorem embedGraph_zero : embedGraph 0 = ContinuousLinearMap.id ℂ Fock := by
  ext v
  apply component_ext
  intro p
  simp [weight,inverseWeight]

/-- Graph inclusion D_r -> D_q, implemented in actual weighted coordinates.
Its boundedness is proved below for q≤r. -/
def graphInclusion (q r : ℕ) : Graph r →L[ℂ] Graph q :=
  diagonal (fun p => weight q p * inverseWeight r p)

theorem weight_ratio_norm_le (q r : ℕ) (hqr : q≤r) (p : Index) :
    ‖weight q p * inverseWeight r p‖≤1 := by
  have hw (s : ℕ) : ‖weight s p‖ = g p ^ s := by
    simp only [weight,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (le_of_lt (occupationWeight_pos p)) s)]
  rw [norm_mul,inverseWeight,norm_inv,hw q,hw r,← div_eq_mul_inv]
  apply (div_le_one (pow_pos (occupationWeight_pos p) r)).mpr
  exact pow_le_pow_right₀ (g_one_le p) hqr

theorem graphInclusion_norm_le (q r : ℕ) (hqr : q≤r) : ‖graphInclusion q r‖≤1 :=
  diagonal_norm_le _ 1 (by norm_num) (weight_ratio_norm_le q r hqr)

@[simp] theorem graphInclusion_core (q r : ℕ) (hqr : q≤r) (v : Core) :
    graphInclusion q r (weightedEmbedding r v)=weightedEmbedding q v := by
  apply component_ext
  intro p
  rw [graphInclusion,component_diagonal _ 1 (by norm_num) (weight_ratio_norm_le q r hqr)]
  simp [inverseWeight,smul_smul,weightedEmbedding,coreDiagonal,mul_assoc]

theorem graphInclusion_physical (q r : ℕ) (hqr : q≤r) (v : Graph r) :
    embedGraph q (graphInclusion q r v)=embedGraph r v := by
  refine (weightedEmbedding_denseRange r).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    rw [graphInclusion_core q r hqr,embedGraph_core,embedGraph_core]

/-- Actual occupation projection: a whole infinite-dimensional sector is
kept exactly when n+m≤L. No assertion of finite rank is made. -/
def mask (L : ℕ) (p : Index) : ℂ := if p.1+p.2≤L then 1 else 0

def cutoffFinite (L : ℕ) : Core →ₗ[ℂ] Core := finiteMultiplier (mask L)
def occupationCutoff (L : ℕ) : Fock →L[ℂ] Fock := diagonal (mask L)

theorem mask_norm_le (L : ℕ) (p : Index) : ‖mask L p‖≤1 := by
  unfold mask
  split_ifs <;> simp

theorem occupationCutoff_norm_le (L : ℕ) : ‖occupationCutoff L‖≤1 :=
  diagonal_norm_le _ 1 (by norm_num) (mask_norm_le L)

@[simp] theorem occupationCutoff_core (L : ℕ) (v : Core) :
    occupationCutoff L (finiteEmbedding v)=finiteEmbedding (cutoffFinite L v) :=
  diagonal_core _ 1 (by norm_num) (mask_norm_le L) v

@[simp] theorem cutoffFinite_single (L : ℕ) (p : Index) (x : Fiber p) :
    cutoffFinite L (DFinsupp.single p x) = if p.1+p.2≤L then DFinsupp.single p x else 0 := by
  simp only [cutoffFinite,finiteMultiplier_single,mask]
  split_ifs <;> simp

@[simp] theorem occupationCutoff_component (L : ℕ) (p : Index) (v : Fock) :
    component p (occupationCutoff L v)=mask L p • component p v :=
  component_diagonal _ 1 (by norm_num) (mask_norm_le L) p v

theorem occupationCutoff_idempotent (L : ℕ) :
    (occupationCutoff L).comp (occupationCutoff L)=occupationCutoff L := by
  ext v
  apply component_ext
  intro p
  simp only [ContinuousLinearMap.comp_apply,occupationCutoff_component,smul_smul,mask]
  split_ifs <;> simp

theorem occupationCutoff_embedGraph (L q : ℕ) (v : Graph q) :
    occupationCutoff L (embedGraph q v)=embedGraph q (occupationCutoff L v) := by
  apply component_ext
  intro p
  simp only [occupationCutoff_component,embedGraph_component,smul_smul,mul_comm]

@[simp] theorem occupationCutoff_weighted (L q : ℕ) (v : Core) :
    occupationCutoff L (weightedEmbedding q v)=weightedEmbedding q (cutoffFinite L v) := by
  apply component_ext
  intro p
  simp [occupationCutoff_component,cutoffFinite,finiteMultiplier_apply,smul_smul,mul_comm]

theorem occupationCutoff_graphInclusion (L q r : ℕ) (hqr : q≤r) (v : Graph r) :
    occupationCutoff L (graphInclusion q r v)=graphInclusion q r (occupationCutoff L v) := by
  refine (weightedEmbedding_denseRange r).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    rw [graphInclusion_core q r hqr,occupationCutoff_weighted,occupationCutoff_weighted,
      graphInclusion_core q r hqr]


theorem inner_eq_components (x y : Fock) :
    inner ℂ x y = ∑' p : Index,inner ℂ (component p x) (component p y) := by
  rw [← sectorsToFock.symm.inner_map_map x y,lp.inner_eq_tsum]
  rfl

theorem occupationCutoff_selfAdjoint (L : ℕ) : IsSelfAdjoint (occupationCutoff L) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (occupationCutoff L x) y = inner ℂ x (occupationCutoff L y)
  rw [inner_eq_components,inner_eq_components]
  apply tsum_congr
  intro p
  rw [occupationCutoff_component,occupationCutoff_component,inner_smul_left,inner_smul_right]
  unfold mask
  split_ifs <;> simp

/-- The complementary projection is contractive too; estimating it by
||I||+||R_L|| would destroy the sharp uniform tail constant. -/
def complementaryCutoff (L : ℕ) : Fock →L[ℂ] Fock := diagonal (fun p => 1-mask L p)

theorem complementMask_norm_le (L : ℕ) (p : Index) : ‖1-mask L p‖≤1 := by
  unfold mask
  split_ifs <;> simp

theorem complementaryCutoff_norm_le (L : ℕ) : ‖complementaryCutoff L‖≤1 :=
  diagonal_norm_le _ 1 (by norm_num) (complementMask_norm_le L)

theorem complementaryCutoff_eq (L : ℕ) :
    complementaryCutoff L = ContinuousLinearMap.id ℂ Fock-occupationCutoff L := by
  ext x
  apply component_ext
  intro p
  rw [complementaryCutoff,component_diagonal _ 1 (by norm_num) (complementMask_norm_le L)]
  simp only [ContinuousLinearMap.sub_apply,map_sub,ContinuousLinearMap.id_apply,
    occupationCutoff_component,sub_smul,one_smul]

theorem complementaryCutoff_core (L : ℕ) (v : Core) :
    complementaryCutoff L (finiteEmbedding v)=finiteEmbedding (v-cutoffFinite L v) := by
  rw [complementaryCutoff_eq]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,
    occupationCutoff_core,map_sub]

/-- A bounded lift of occupation-capped vectors to the ACTUAL graph space. -/
def capLift (q L : ℕ) : Fock →L[ℂ] Graph q :=
  diagonal (fun p => weight q p * mask L p)

theorem capWeight_norm_le (q L : ℕ) (p : Index) :
    ‖weight q p*mask L p‖ ≤ ((L+1:ℕ):ℝ)^q := by
  unfold mask
  split_ifs with hp
  · simp only [mul_one,weight,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (le_of_lt (occupationWeight_pos p)) q)]
    apply pow_le_pow_left₀ (le_of_lt (occupationWeight_pos p))
    change ((p.1+p.2+1:ℕ):ℝ) ≤ ((L+1:ℕ):ℝ)
    exact_mod_cast Nat.add_le_add_right hp 1
  · simp only [mul_zero,norm_zero]
    positivity

theorem capLift_norm_le (q L : ℕ) : ‖capLift q L‖≤((L+1:ℕ):ℝ)^q :=
  diagonal_norm_le _ _ (by positivity) (capWeight_norm_le q L)

@[simp] theorem capLift_core (q L : ℕ) (v : Core) :
    capLift q L (finiteEmbedding v)=weightedEmbedding q (cutoffFinite L v) := by
  rw [capLift,diagonal_core _ _ (by positivity) (capWeight_norm_le q L)]
  apply component_ext
  intro p
  simp [coreDiagonal,cutoffFinite,weightedEmbedding,finiteMultiplier_apply,smul_smul]

theorem capLift_physical (q L : ℕ) (v : Fock) :
    embedGraph q (capLift q L v)=occupationCutoff L v := by
  apply component_ext
  intro p
  rw [embedGraph_component,capLift,component_diagonal _ _ (by positivity) (capWeight_norm_le q L)]
  simp only [occupationCutoff_component,smul_smul,inverseWeight,
    ← mul_assoc,inv_mul_cancel₀ (weight_ne_zero q p),one_mul]

/-- Whole-sector cutoff on a graph vector equals its capped physical
vector lifted back to the SAME graph norm. -/
theorem capLift_embedGraph (q L : ℕ) (v : Graph q) :
    capLift q L (embedGraph q v)=occupationCutoff L v := by
  apply embedGraph_injective q
  rw [capLift_physical,occupationCutoff_embedGraph]

theorem cutoffFinite_comp_of_le (K L : ℕ) (hKL : K≤L) :
    (cutoffFinite L).comp (cutoffFinite K)=cutoffFinite K := by
  apply DFinsupp.lhom_ext'
  intro p
  ext x
  by_cases hp : p.1+p.2≤K
  · simp [cutoffFinite_single,hp,hp.trans hKL]
  · simp [cutoffFinite_single,hp]

theorem occupationCutoff_comp_of_le (K L : ℕ) (hKL : K≤L) :
    (occupationCutoff L).comp (occupationCutoff K)=occupationCutoff K := by
  ext x
  apply component_ext
  intro p
  simp only [ContinuousLinearMap.comp_apply,occupationCutoff_component,smul_smul,mask]
  split_ifs <;> simp_all <;> omega

end SixBirdsQGGR.Literature.PhysicalOccupationDomains
end
