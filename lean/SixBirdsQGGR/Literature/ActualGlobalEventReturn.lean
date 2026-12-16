import SixBirdsQGGR.Literature.ActualSourceCovariance
import SixBirdsQGGR.Literature.ActualSourceOperatorHS
import SixBirdsQGGR.Literature.ActualConnectedSourceReturn
import SixBirdsQGGR.Literature.ActualPhysicalFourierState
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach

/-! P6489 SOURCE ONLY / UNCOMPILED. ROOT alone compiles.
Actual physical one-pair overlap and all-finite-word GLOBAL event return.
No Gaussianity, CCR, desired vacuum law or success probability is data.
The only later analytic applicability is the actual offdiagonal tensor and its
norm growth, together with the independently earned uniform alpha bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped TensorProduct InnerProductSpace BigOperators Topology
open Set Filter UniformSpace

namespace SixBirdsQGGR.Literature.ActualGlobalEventReturn
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors PhysicalOccupationDomains PhysicalOccupationGenerators
open ActualQuadraticFieldLaw ActualNumberGraphFields ActualSourceCovariance
open BoundedVolterraEvolution ActualCutoffEvolutionMoments ActualOccupationEvolutionLimit
open ActualOccupationGraphLimit ActualSourceStrongEquation

private theorem completed_map_tmul {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : E →L[ℂ] G) (B : F →L[ℂ] H) (x : E) (y : F) :
    HilbertTensor.map A B (HilbertTensor.tmul x y)=HilbertTensor.tmul (A x) (B y) :=
  HilbertTensor.map_tmul A B x y

local instance eventFockNormed : NormedAddCommGroup Fock := domainFockNormed
local instance eventFockSeminormed : SeminormedAddCommGroup Fock := domainFockSeminormed
local instance eventFockAddGroup : AddCommGroup Fock := domainFockAddGroup
local instance eventFockAddMonoid : AddCommMonoid Fock := domainFockAddMonoid
local instance eventFockInner : InnerProductSpace ℂ Fock := domainFockInner
local instance eventFockComplex : NormedSpace ℂ Fock := domainFockComplex
local instance eventFockModule : Module ℂ Fock := domainFockModule
local instance eventFockReal : NormedSpace ℝ Fock := domainFockReal
local instance eventFockRealModule : Module ℝ Fock := domainFockRealModule
local instance eventSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := domainSectorInner n m
local instance eventSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := domainSectorComplex n m
local instance eventSectorModule (n m : ℕ) : Module ℂ (Sector n m) := domainSectorModule n m
local instance eventCoreModule : Module ℂ Core := domainCoreModule
local instance eventDecidableNonzero (p : Index) (x : Fiber p) : Decidable (x ≠ 0) := domainDecidableNonzero p x
local instance eventSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance eventSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance eventCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance eventPairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance eventPairModule : Module ℂ PairTensor := physicalPairModule
abbrev OneOp := OneParticle →L[ℂ] OneParticle

private theorem zeroSymmetric_self :
    inner ℂ (symVector (fun i : Fin 0 => Fin.elim0 i)) (symVector (fun i : Fin 0 => Fin.elim0 i))=1 := by
  change inner ℂ (symTensor 0 (fun i => Fin.elim0 i)) (symTensor 0 (fun i => Fin.elim0 i))=1
  rw [symTensor_inner]
  simp (config := {congrConsts := false})

private theorem completed_inner_tmul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x z : E) (y w : F) :
    inner ℂ (HilbertTensor.tmul x y) (HilbertTensor.tmul z w)=inner ℂ x z*inner ℂ y w := by
  simp (config := {congrConsts := false}) only [HilbertTensor.tmul_apply,Completion.inner_coe,TensorProduct.inner_tmul]

private theorem metric_apply (z w : Profile) :
    profileMetric z w=inner ℂ z.1 w.1-inner ℂ z.2 w.2 := rfl

private theorem metric_self_re (z : Profile) :
    (profileMetric z z).re=‖z.1‖^2-‖z.2‖^2 := by
  change (inner ℂ z.1 z.1-inner ℂ z.2 z.2).re=‖z.1‖^2-‖z.2‖^2
  rw [Complex.sub_re]
  exact congrArg₂ (fun a b:ℝ => a-b) (inner_self_eq_norm_sq (𝕜 := ℂ) z.1) (inner_self_eq_norm_sq (𝕜 := ℂ) z.2)

theorem vacuumSector_self : inner ℂ vacuumSector vacuumSector=1 := by
  change inner ℂ (HilbertTensor.tmul _ _) (HilbertTensor.tmul _ _)=1
  rw [completed_inner_tmul,zeroSymmetric_self]
  norm_num

private theorem trueVacuum_sector : trueVacuum=sectorInclusion 0 0 vacuumSector :=
  finiteEmbedding_single (0,0) vacuumSector

theorem trueVacuum_norm : ‖trueVacuum‖=1 := by
  rw [trueVacuum,vacuumCore,finiteEmbedding_single]
  rw [(sectorInclusion 0 0).norm_map,norm_eq_sqrt_re_inner (𝕜 := ℂ),vacuumSector_self]
  norm_num

private theorem zeroSymmetric_rankOne :
    ContinuousLinearMap.id ℂ (symmetricPower 0)=InnerProductSpace.rankOne ℂ
      (symVector (fun i : Fin 0 => Fin.elim0 i)) (symVector (fun i : Fin 0 => Fin.elim0 i)) := by
  apply symmetric_ext 0
  intro v
  have hv : v=(fun i : Fin 0 => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
  rw [hv,InnerProductSpace.rankOne_apply,zeroSymmetric_self,one_smul]
  rfl

private theorem tensor_scalar {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u : E) (v : F) (hE : ∀ x:E,x=inner ℂ u x • u) (hF : ∀ y:F,y=inner ℂ v y • v)
    (x : HilbertTensor.T E F) : x=inner ℂ (HilbertTensor.tmul u v) x • HilbertTensor.tmul u v := by
  have he : ContinuousLinearMap.id ℂ (HilbertTensor.T E F)=
      InnerProductSpace.rankOne ℂ (HilbertTensor.tmul u v) (HilbertTensor.tmul u v) := by
    apply tensor_ext
    intro a b
    change HilbertTensor.tmul a b=inner ℂ (HilbertTensor.tmul u v) (HilbertTensor.tmul a b) • HilbertTensor.tmul u v
    rw [completed_inner_tmul]
    calc
      _ = HilbertTensor.tmul (inner ℂ u a • u) (inner ℂ v b • v) :=
        congrArg₂ (fun e f => HilbertTensor.tmul e f) (hE a) (hF b)
      _ = _ := by simp (config := {congrConsts := false}) only [map_smul,ContinuousLinearMap.smul_apply,smul_smul,mul_comm]
  exact DFunLike.congr_fun he x

private theorem zeroSector_scalar (x : Sector 0 0) : x=inner ℂ vacuumSector x • vacuumSector := by
  let z : symmetricPower 0 := symVector (fun i : Fin 0 => Fin.elim0 i)
  have hz (v : symmetricPower 0) : v=inner ℂ z v • z := by
    have h := DFunLike.congr_fun zeroSymmetric_rankOne v
    exact h
  exact tensor_scalar z z hz hz x

/-- Physical global no-antiparticle projection: ALL A sectors and B degree zero. -/
def noAntiMask (p : Index) : ℂ := if p.2=0 then 1 else 0
def noAnti : Fock →L[ℂ] Fock := diagonal noAntiMask

/-- The actual integer charge sectors, with no modal alphabet or finite rank. -/
def chargeMask (z : ℤ) (p : Index) : ℂ := if (p.1:ℤ)-(p.2:ℤ)=z then 1 else 0
def chargeProjection (z : ℤ) : Fock →L[ℂ] Fock := diagonal (chargeMask z)

private theorem mask_norm_le (a : Index → ℂ) (ha : ∀ p,a p=0 ∨ a p=1) (p : Index) : ‖a p‖≤1 := by
  rcases ha p with h|h <;> rw [h] <;> norm_num
private theorem noAntiMask_bound (p : Index) : ‖noAntiMask p‖≤1 := by unfold noAntiMask; split_ifs <;> norm_num
private theorem chargeMask_bound (z : ℤ) (p : Index) : ‖chargeMask z p‖≤1 := by unfold chargeMask; split_ifs <;> norm_num

theorem noAnti_norm_le : ‖noAnti‖≤1 := diagonal_norm_le _ 1 (by norm_num) noAntiMask_bound

theorem noAnti_core (v : Core) : noAnti (finiteEmbedding v)=finiteEmbedding (finiteMultiplier noAntiMask v) :=
  diagonal_core _ 1 (by norm_num) noAntiMask_bound v

theorem chargeProjection_core (z : ℤ) (v : Core) :
    chargeProjection z (finiteEmbedding v)=finiteEmbedding (finiteMultiplier (chargeMask z) v) :=
  diagonal_core _ 1 (by norm_num) (chargeMask_bound z) v

private theorem diagonal_weighted_core (a : Index → ℂ) (ha : ∀ p,‖a p‖≤1)
    (q : ℕ) (v : Core) : diagonal a (weightedEmbedding q v)=weightedEmbedding q (finiteMultiplier a v) := by
  have he : weightedEmbedding q v=finiteEmbedding (finiteMultiplier (weight q) v) := rfl
  rw [he,diagonal_core a 1 (by norm_num) ha]
  change finiteEmbedding (finiteMultiplier a (finiteMultiplier (weight q) v))=
    finiteEmbedding (finiteMultiplier (weight q) (finiteMultiplier a v))
  congr 1
  apply DFinsupp.ext
  intro p
  simp (config := {congrConsts := false}) only [finiteMultiplier_apply,smul_smul,mul_comm]

private theorem diagonal_embedGraph (a : Index → ℂ) (ha : ∀ p,‖a p‖≤1)
    (q : ℕ) (v : Graph q) : diagonal a (embedGraph q v)=embedGraph q (diagonal a v) := by
  refine (weightedEmbedding_denseRange q).induction_on v ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro w
    rw [embedGraph_core,diagonal_core a 1 (by norm_num) ha,
      diagonal_weighted_core a ha q,embedGraph_core]
    rfl

private theorem commute_from_singles {ι : Type*} {M : ι → Type*}
    [DecidableEq ι] [∀ i,AddCommMonoid (M i)] [∀ i,Module ℂ (M i)]
    (D L : (Π₀ i,M i) →ₗ[ℂ] (Π₀ i,M i))
    (h : ∀ i,∀ x:M i,D (L (DFinsupp.single i x))=L (D (DFinsupp.single i x)))
    (v : Π₀ i,M i) : D (L v)=L (D v) := by
  classical
  induction v using DFinsupp.induction with
  | h0 => simp (config := {congrConsts := false}) only [map_zero]
  | @ha p x v hp hx ih => rw [map_add,map_add,map_add,map_add,h p x,ih]

private theorem commute_eigen {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (D L : V →ₗ[ℂ] V) (x y : V) (a : ℂ)
    (hL : L x=y) (hx : D x=a • x) (hy : D y=a • y) : D (L x)=L (D x) :=
  (congrArg D hL).trans (hy.trans ((congrArg (fun v:V => a • v) hL.symm).trans
    ((map_smul L a x).symm.trans (congrArg L hx.symm))))

private theorem commute_four {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (D K1 K2 K3 K4 : V →ₗ[ℂ] V) (a : ℂ)
    (h1 : ∀ v,D (K1 v)=K1 (D v)) (h2 : ∀ v,D (K2 v)=K2 (D v))
    (h3 : ∀ v,D (K3 v)=K3 (D v)) (h4 : ∀ v,D (K4 v)=K4 (D v)) (v : V) :
    D (a • v+K1 v+K2 v+K3 v+K4 v)=a • D v+K1 (D v)+K2 (D v)+K3 (D v)+K4 (D v) := by
  rw [map_add,map_add,map_add,map_add,map_smul,h1,h2,h3,h4]

private theorem finiteMultiplier_eigen (a : Index → ℂ) (p : Index) (x : Fiber p) :
    finiteMultiplier a (DFinsupp.single p x)=a p • DFinsupp.single p x :=
  (finiteMultiplier_single a p x).trans (DFinsupp.single_smul (i := p) (a p) x)

private theorem chargeMask_succ (z : ℤ) (n m : ℕ) :
    chargeMask z (n+1,m+1)=chargeMask z (n,m) := by
  unfold chargeMask
  have he : ((n+1:ℕ):ℤ)-((m+1:ℕ):ℤ)=(n:ℤ)-(m:ℤ) := by push_cast; ring
  exact congrArg (fun j:ℤ => if j=z then (1:ℂ) else 0) he

private theorem charge_oneBodyA (z : ℤ) (A : OneOp) (w : Core) :
    finiteMultiplier (chargeMask z) (oneBodyAFinite A w)=oneBodyAFinite A (finiteMultiplier (chargeMask z) w) := by
  let D := finiteMultiplier (chargeMask z)
  apply commute_from_singles D (oneBodyAFinite A) ?_ w
  intro p x
  exact commute_eigen D (oneBodyAFinite A) (DFinsupp.single p x)
    (DFinsupp.single p (oneBodyA p.1 p.2 A x)) (chargeMask z p)
    (oneBodyAFinite_single p.1 p.2 A x) (finiteMultiplier_eigen (chargeMask z) p x)
    (finiteMultiplier_eigen (chargeMask z) p (oneBodyA p.1 p.2 A x))

private theorem charge_oneBodyB (z : ℤ) (B : OneOp) (w : Core) :
    finiteMultiplier (chargeMask z) (oneBodyBFinite B w)=oneBodyBFinite B (finiteMultiplier (chargeMask z) w) := by
  let D := finiteMultiplier (chargeMask z)
  apply commute_from_singles D (oneBodyBFinite B) ?_ w
  intro p x
  exact commute_eigen D (oneBodyBFinite B) (DFinsupp.single p x)
    (DFinsupp.single p (oneBodyB p.1 p.2 B x)) (chargeMask z p)
    (oneBodyBFinite_single p.1 p.2 B x) (finiteMultiplier_eigen (chargeMask z) p x)
    (finiteMultiplier_eigen (chargeMask z) p (oneBodyB p.1 p.2 B x))

private theorem charge_pairPlus (z : ℤ) (C : PairTensor) (w : Core) :
    finiteMultiplier (chargeMask z) (pairPlusFinite C w)=pairPlusFinite C (finiteMultiplier (chargeMask z) w) := by
  let D := finiteMultiplier (chargeMask z)
  apply commute_from_singles D (pairPlusFinite C) ?_ w
  intro p x
  let y : Core := DFinsupp.single (p.1+1,p.2+1) (pairCreate p.1 p.2 C x)
  have he := finiteMultiplier_eigen (chargeMask z) (p.1+1,p.2+1) (pairCreate p.1 p.2 C x)
  have hy : D (DFinsupp.single (p.1+1,p.2+1) (pairCreate p.1 p.2 C x))=
      chargeMask z p • DFinsupp.single (p.1+1,p.2+1) (pairCreate p.1 p.2 C x) :=
    he.trans (congrArg (fun a:ℂ => a • y)
      (chargeMask_succ z p.1 p.2))
  exact commute_eigen D (pairPlusFinite C) (DFinsupp.single p x)
    (DFinsupp.single (p.1+1,p.2+1) (pairCreate p.1 p.2 C x)) (chargeMask z p)
    (pairPlusFinite_single p.1 p.2 C x) (finiteMultiplier_eigen (chargeMask z) p x) hy

private theorem charge_pairMinus_succ (z : ℤ) (C : PairTensor) (n m : ℕ) (x : Sector (n+1) (m+1)) :
    finiteMultiplier (chargeMask z) (pairMinusFinite C (DFinsupp.single (n+1,m+1) x))=
      pairMinusFinite C (finiteMultiplier (chargeMask z) (DFinsupp.single (n+1,m+1) x)) := by
  let D := finiteMultiplier (chargeMask z)
  let y : Core := DFinsupp.single (n,m) (pairAnnihilateSucc n m C x)
  have he := finiteMultiplier_eigen (chargeMask z) (n,m) (pairAnnihilateSucc n m C x)
  have hy : D (DFinsupp.single (n,m) (pairAnnihilateSucc n m C x))=
      chargeMask z (n+1,m+1) • DFinsupp.single (n,m) (pairAnnihilateSucc n m C x) :=
    he.trans (congrArg (fun a:ℂ => a • y)
      (chargeMask_succ z n m).symm)
  exact commute_eigen D (pairMinusFinite C) (DFinsupp.single (n+1,m+1) x)
    (DFinsupp.single (n,m) (pairAnnihilateSucc n m C x)) (chargeMask z (n+1,m+1))
    (pairMinusFinite_single_succ n m C x) (finiteMultiplier_eigen (chargeMask z) (n+1,m+1) x) hy


private theorem charge_pairMinus (z : ℤ) (C : PairTensor) (w : Core) :
    finiteMultiplier (chargeMask z) (pairMinusFinite C w)=pairMinusFinite C (finiteMultiplier (chargeMask z) w) := by
  let D := finiteMultiplier (chargeMask z)
  apply commute_from_singles D (pairMinusFinite C) ?_ w
  rintro ⟨n,m⟩ x
  cases n with
  | zero =>
    exact commute_eigen D (pairMinusFinite C) (DFinsupp.single (0,m) x) 0 (chargeMask z (0,m))
      (pairMinusFinite_single_zero_left m C x) (finiteMultiplier_eigen (chargeMask z) (0,m) x)
      ((map_zero D).trans (smul_zero _).symm)
  | succ n =>
    cases m with
    | zero =>
      exact commute_eigen D (pairMinusFinite C) (DFinsupp.single (n+1,0) x) 0 (chargeMask z (n+1,0))
        (pairMinusFinite_single_zero_right (n+1) C x) (finiteMultiplier_eigen (chargeMask z) (n+1,0) x)
        ((map_zero D).trans (smul_zero _).symm)
    | succ m => exact charge_pairMinus_succ z C n m x

private theorem charge_hFinite (z : ℤ) (nu : ℝ) (A B : OneOp) (C : PairTensor) (v : Core) :
    finiteMultiplier (chargeMask z) (hFinite nu A B C v)=
      hFinite nu A B C (finiteMultiplier (chargeMask z) v) :=
  commute_four (finiteMultiplier (chargeMask z)) (oneBodyAFinite A) (oneBodyBFinite B)
    (pairPlusFinite C) (pairMinusFinite C) (nu:ℂ)
    (charge_oneBodyA z A) (charge_oneBodyB z B) (charge_pairPlus z C) (charge_pairMinus z C) v

private theorem dense_commute {V E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (emb : V → E) (hDense : DenseRange emb) (D H : E →L[ℂ] E) (d k : V → V)
    (hd : ∀ v,D (emb v)=emb (d v)) (hk : ∀ v,H (emb v)=emb (k v))
    (hdk : ∀ v,d (k v)=k (d v)) : D.comp H=H.comp D := by
  apply ContinuousLinearMap.ext
  intro x
  refine hDense.induction_on x (isClosed_eq (D.continuous.comp H.continuous) (H.continuous.comp D.continuous)) ?_
  intro v
  exact (congrArg D (hk v)).trans ((hd (k v)).trans ((congrArg emb (hdk v)).trans
    ((hk (d v)).symm.trans (congrArg H (hd v).symm))))

private theorem charge_cutoffH (z : ℤ) (L : ℕ) (nu : ℝ) (A B : OneOp) (C : PairTensor) :
    (chargeProjection z).comp (cutoffHamiltonian L nu A B C)=
      (cutoffHamiltonian L nu A B C).comp (chargeProjection z) := by
  let d := finiteMultiplier (chargeMask z)
  let k (v:Core) := cutoffFinite L (hFinite nu A B C (cutoffFinite L v))
  have hm (v:Core) : d (cutoffFinite L v)=cutoffFinite L (d v) := by
    apply DFinsupp.ext
    intro p
    simp (config := {congrConsts := false}) only [d,cutoffFinite,finiteMultiplier_apply,smul_smul,mul_comm]
  have hdk (v:Core) : d (k v)=k (d v) :=
    (hm (hFinite nu A B C (cutoffFinite L v))).trans
      ((congrArg (cutoffFinite L) (charge_hFinite z nu A B C (cutoffFinite L v))).trans
        (congrArg (fun w:Core => cutoffFinite L (hFinite nu A B C w)) (hm v)))
  exact dense_commute finiteEmbedding finiteEmbedding_denseRange (chargeProjection z)
    (cutoffHamiltonian L nu A B C) d k (chargeProjection_core z)
    (cutoffHamiltonian_core L nu A B C) hdk

variable {T : ℝ}

/-- Actual charge invariance is earned through ORIGINAL capped H, bounded
Volterra and the accepted strong source limit; no charge field is data. -/
theorem charge_sourceEvolution (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (z : ℤ) (v : Fock) (t : Window T) :
    chargeProjection z (sourceEvolution hT hbar hhbar P t v)=
      sourceEvolution hT hbar hhbar P t (chargeProjection z v) := by
  have hcap (L : ℕ) : chargeProjection z (physicalEvolution hT hbar L P.nu P.A P.B P.C t v)=
      physicalEvolution hT hbar L P.nu P.A P.B P.C t (chargeProjection z v) := by
    apply propagator_intertwining hT _ _ (chargeProjection z)
    intro u x
    change chargeProjection z (phaseRate hbar • cutoffHamiltonian L (P.nu u) (P.A u) (P.B u) (P.C u) x)=_
    rw [map_smul]
    exact congrArg (fun y : Fock => phaseRate hbar • y)
      (DFunLike.congr_fun (charge_cutoffH z L (P.nu u) (P.A u) (P.B u) (P.C u)) x)
  have hl := ((chargeProjection z).continuous.tendsto _).comp (cutoff_to_source_pointwise hT hbar hhbar P v t)
  have hr := cutoff_to_source_pointwise hT hbar hhbar P (chargeProjection z v) t
  exact tendsto_nhds_unique hl (hr.congr (fun n => (hcap (n+2)).symm))

private theorem smul_product_zero {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (a b : ℂ) (h : a*b=0) (x : V) : a • (b • x)=0 := by
  rw [smul_smul,h,zero_smul]

private theorem vacuumSector_return (x : Sector 0 0) :
    sectorInclusion 0 0 x=inner ℂ trueVacuum (sectorInclusion 0 0 x) • trueVacuum := by
  rw [trueVacuum_sector]
  have h1 := congrArg (sectorInclusion 0 0) (zeroSector_scalar x)
  have h2 := map_smul (sectorInclusion 0 0) (inner ℂ vacuumSector x) vacuumSector
  have h3 := (sectorInclusion 0 0).inner_map_map vacuumSector x
  exact h1.trans (h2.trans (congrArg (fun a:ℂ => a • sectorInclusion 0 0 vacuumSector) h3.symm))

private theorem otherSector_return (n m : ℕ) (hx : ¬(n=0 ∧ m=0)) (x : Sector n m) :
    sectorInclusion n m (noAntiMask (n,m) • (chargeMask 0 (n,m) • x))=
      inner ℂ trueVacuum (sectorInclusion n m x) • trueVacuum := by
  have hm : noAntiMask (n,m)*chargeMask 0 (n,m)=0 := by
    unfold noAntiMask chargeMask
    split_ifs <;> simp_all <;> omega
  have hs : (0,0)≠(n,m) := by intro h; apply hx; exact ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
  have hz : noAntiMask (n,m) • (chargeMask 0 (n,m) • x)=0 :=
    smul_product_zero (noAntiMask (n,m)) (chargeMask 0 (n,m)) hm x
  have hi := (congrArg (fun w:Fock => inner ℂ w (sectorInclusion n m x)) trueVacuum_sector).trans
    (sector_orthogonal (0,0) (n,m) hs vacuumSector x)
  exact ((congrArg (sectorInclusion n m) hz).trans (map_zero (sectorInclusion n m))).trans
    ((zero_smul ℂ trueVacuum).symm.trans (congrArg (fun a:ℂ => a • trueVacuum) hi).symm)

private theorem vacuumProjection_single (p : Index) (x : Fiber p) :
    noAnti (chargeProjection 0 (finiteEmbedding (DFinsupp.single p x)))=
      inner ℂ trueVacuum (finiteEmbedding (DFinsupp.single p x)) • trueVacuum := by
  rcases p with ⟨n,m⟩
  rw [chargeProjection_core,noAnti_core,finiteMultiplier_single,
    finiteMultiplier_single,finiteEmbedding_single,finiteEmbedding_single]
  by_cases hz : n=0 ∧ m=0
  · rcases hz with ⟨rfl,rfl⟩
    simpa (config := {congrConsts := false}) only [noAntiMask,chargeMask,sub_self,if_true,one_smul] using
      vacuumSector_return x
  · exact otherSector_return n m hz x

private theorem dense_equal {V E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (emb : V → E) (hDense : DenseRange emb) (D H : E →L[ℂ] F)
    (h : ∀ v,D (emb v)=H (emb v)) (v:E) : D v=H v :=
  hDense.induction_on v (isClosed_eq D.continuous H.continuous) h

private theorem core_maps_equal {ι : Type*} {M : ι → Type*} {E : Type*}
    [DecidableEq ι] [∀ i,AddCommMonoid (M i)] [∀ i,Module ℂ (M i)] [AddCommMonoid E] [Module ℂ E]
    (L K : (Π₀ i,M i) →ₗ[ℂ] E)
    (h : ∀ i,∀ x:M i,L (DFinsupp.single i x)=K (DFinsupp.single i x))
    (v : Π₀ i,M i) : L v=K v := by
  classical
  induction v using DFinsupp.induction with
  | h0 => simp (config := {congrConsts := false}) only [map_zero]
  | @ha p x v hp hx ih =>
    exact (map_add L _ _).trans
      ((congrArg₂ (fun a b:E => a+b) (h p x) ih).trans (map_add K _ _).symm)

private theorem vacuumProjection_identity (v : Fock) :
    noAnti (chargeProjection 0 v)=inner ℂ trueVacuum v • trueVacuum := by
  let D := noAnti.comp (chargeProjection 0)
  let H := InnerProductSpace.rankOne ℂ trueVacuum trueVacuum
  have hc (w:Core) : D (finiteEmbedding w)=H (finiteEmbedding w) :=
    core_maps_equal (D.toLinearMap.comp finiteEmbedding) (H.toLinearMap.comp finiteEmbedding)
      vacuumProjection_single w
  exact dense_equal finiteEmbedding finiteEmbedding_denseRange D H hc v

/-- The actual evolved true vacuum has only c Omega in the SAME global event. -/
theorem noAnti_sourceVacuum (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (t : Window T) :
    noAnti (sourceEvolution hT hbar hhbar P t trueVacuum)=
      inner ℂ trueVacuum (sourceEvolution hT hbar hhbar P t trueVacuum) • trueVacuum := by
  have hv : chargeProjection 0 trueVacuum=trueVacuum := by
    rw [trueVacuum,chargeProjection_core,vacuumCore,finiteMultiplier_single]
    simp (config := {congrConsts := false}) only [chargeMask,sub_self,if_true,one_smul]
  have hc := charge_sourceEvolution hT hbar hhbar P 0 trueVacuum t
  rw [hv] at hc
  exact (congrArg noAnti hc).symm.trans (vacuumProjection_identity _)

/-- Actual pair creation on the TRUE vacuum, for arbitrary Hilbert pairs. -/
def pairVacuum : PairTensor →L[ℂ] Fock :=
  (sectorInclusion 1 1).toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℂ (Sector 1 1) vacuumSector).comp (pairCreateFamily 0 0))

theorem pairVacuum_norm_le : ‖pairVacuum‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro C
  change ‖sectorInclusion 1 1 (pairCreate 0 0 C vacuumSector)‖≤1*‖C‖
  rw [(sectorInclusion 1 1).norm_map,one_mul]
  have hn : ‖vacuumSector‖=1 := by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),vacuumSector_self]; norm_num
  simpa (config := {congrConsts := false}) only [Nat.cast_zero,Nat.cast_one,zero_add,mul_one,Real.sqrt_one,one_mul,mul_one,hn] using pairCreate_bound 0 0 C vacuumSector

private theorem pairVacuum_tmul (f g : OneParticle) :
    pairVacuum (HilbertTensor.tmul f g)=
      finiteEmbedding (createAFinite f (createBFinite g vacuumCore)) := by
  let z : symmetricPower 0 := symVector (fun i : Fin 0 => Fin.elim0 i)
  have hb : createBFinite g vacuumCore=
      DFinsupp.single (0,1) (createBSector 0 0 g vacuumSector) := createBFinite_single 0 0 g vacuumSector
  have ha := createAFinite_single 0 1 f (createBSector 0 0 g vacuumSector)
  have hc := (congrArg (createAFinite f) hb).trans ha
  have h1 := completed_map_tmul (ContinuousLinearMap.id ℂ (symmetricPower 0)) (createDegree 0 g) z z
  have h2 := completed_map_tmul (createDegree 0 f) (ContinuousLinearMap.id ℂ (symmetricPower 1))
    z (createDegree 0 g z)
  have hm : createASector 0 1 f (createBSector 0 0 g vacuumSector)=
      HilbertTensor.tmul (createDegree 0 f z) (createDegree 0 g z) :=
    (congrArg (fun x:Sector 0 1 => createASector 0 1 f x) h1).trans h2
  have hr := (congrArg finiteEmbedding hc).trans
    ((finiteEmbedding_single (1,1) (createASector 0 1 f (createBSector 0 0 g vacuumSector))).trans
      (congrArg (sectorInclusion 1 1) hm))
  have hl := congrArg (sectorInclusion 1 1) (pairCreate_rankOne_tmul 0 0 f g z z)
  exact hl.trans hr.symm

private theorem createB_zero (q : ℕ) : createBGraph q (0:OneParticle)=0 := by
  apply norm_le_zero_iff.mp
  simpa (config := {congrConsts := false}) only [norm_zero,mul_zero] using createBGraph_norm_le q 0
private theorem annihilateB_zero (q : ℕ) : annihilateBGraph q (0:OneParticle)=0 := by
  apply norm_le_zero_iff.mp
  simpa (config := {congrConsts := false}) only [norm_zero] using annihilateBGraph_norm_le q 0
private theorem createA_zero (q : ℕ) : createAGraph q (0:OneParticle)=0 := by
  apply norm_le_zero_iff.mp
  simpa (config := {congrConsts := false}) only [norm_zero,mul_zero] using createAGraph_norm_le q 0
private theorem annihilateA_zero (q : ℕ) : annihilateAGraph q (0:OneParticle)=0 := by
  apply norm_le_zero_iff.mp
  simpa (config := {congrConsts := false}) only [norm_zero] using annihilateAGraph_norm_le q 0

private theorem bVacuum_sector (g h : OneParticle) :
    annihilateBSuccSector 0 0 h (createBSector 0 0 g vacuumSector)=inner ℂ h g • vacuumSector := by
  let z : symmetricPower 0 := symVector (fun i : Fin 0 => Fin.elim0 i)
  have he := DFunLike.congr_fun (degree_ccr_zero h g) z
  change annihilateDegree 0 h (createDegree 0 g z)=inner ℂ h g • z at he
  have h1 := completed_map_tmul (ContinuousLinearMap.id ℂ (symmetricPower 0)) (createDegree 0 g) z z
  have h2 := completed_map_tmul (ContinuousLinearMap.id ℂ (symmetricPower 0)) (annihilateDegree 0 h)
    z (createDegree 0 g z)
  exact (congrArg (fun x:Sector 0 1 => annihilateBSuccSector 0 0 h x) h1).trans
    (h2.trans ((congrArg (fun w:symmetricPower 0 => HilbertTensor.tmul z w) he).trans
      (map_smul (HilbertTensor.tmul z) (inner ℂ h g) z)))

private theorem bVacuum_core (g h : OneParticle) :
    annihilateBFinite h (createBFinite g vacuumCore)=inner ℂ h g • vacuumCore := by
  have hb := createBFinite_single 0 0 g vacuumSector
  have ha := annihilateBFinite_single_succ 0 0 h (createBSector 0 0 g vacuumSector)
  have h1 := (congrArg (annihilateBFinite h) hb).trans ha
  have h2 := congrArg (fun x:Sector 0 0 => (DFinsupp.single (0,0) x : Core)) (bVacuum_sector g h)
  exact h1.trans (h2.trans (DFinsupp.single_smul (β := Fiber) (i := (0,0)) (inner ℂ h g) vacuumSector))

private theorem bVacuum_annihilate (g h : OneParticle) :
    annihilateBGraph 0 h (weightedEmbedding 1 (createBFinite g vacuumCore))=
      inner ℂ h g • trueVacuum := by
  have h0 := annihilateBGraph_zero_core h (createBFinite g vacuumCore)
  have h1 := congrArg finiteEmbedding (bVacuum_core g h)
  have h2 := map_smul finiteEmbedding (inner ℂ h g) vacuumCore
  exact h0.trans (h1.trans h2)

private theorem vacuum_bra_a (f g : OneParticle) (v : Graph 1) :
    inner ℂ (finiteEmbedding (createBFinite g vacuumCore)) (annihilateAGraph 0 f v)=
      inner ℂ (pairVacuum (HilbertTensor.tmul f g)) (embedGraph 1 v) := by
  have hw := field_weakAdjoint (J f,0) v (weightedEmbedding 1 (createBFinite g vacuumCore))
  simp (config := {congrConsts := false}) only [field,adjointField,ContinuousLinearMap.add_apply,J_involutive,
    createB_zero,annihilateB_zero,ContinuousLinearMap.zero_apply,add_zero,
    embedGraph_core,createAGraph_zero_core] at hw
  have hc := congrArg (starRingEnd ℂ) hw
  simp (config := {congrConsts := false}) only [inner_conj_symm] at hc
  rw [pairVacuum_tmul]
  exact hc

private theorem vacuum_bra_b (g h : OneParticle) (v : Graph 1) :
    inner ℂ (finiteEmbedding (createBFinite g vacuumCore)) (createBGraph 0 h v)=
      inner ℂ g h * inner ℂ trueVacuum (embedGraph 1 v) := by
  have hw := field_weakAdjoint (0,h) v (weightedEmbedding 1 (createBFinite g vacuumCore))
  have hJ0 : J (0:OneParticle)=0 := map_zero conjugation
  simp (config := {congrConsts := false}) only [field,adjointField,ContinuousLinearMap.add_apply,hJ0,
    createA_zero,annihilateA_zero,ContinuousLinearMap.zero_apply,zero_add,embedGraph_core] at hw
  have hc := congrArg (starRingEnd ℂ) hw
  simp (config := {congrConsts := false}) only [inner_conj_symm] at hc
  rw [bVacuum_annihilate,inner_smul_left,inner_conj_symm] at hc
  exact hc

/-- Block names are extracted from the CHECKED actual profile transport. -/
def terminalN (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) : Profile →L[ℂ] Profile :=
  profileTransport hT hbar P (terminalPoint T hT)
def alpha (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) : OneOp :=
  (ContinuousLinearMap.fst ℂ OneParticle OneParticle).comp
    ((terminalN hT hbar P).comp (ContinuousLinearMap.inl ℂ OneParticle OneParticle))
def beta (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) : OneOp :=
  (ContinuousLinearMap.fst ℂ OneParticle OneParticle).comp
    ((terminalN hT hbar P).comp (ContinuousLinearMap.inr ℂ OneParticle OneParticle))
def gamma (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) : OneOp :=
  (ContinuousLinearMap.snd ℂ OneParticle OneParticle).comp
    ((terminalN hT hbar P).comp (ContinuousLinearMap.inl ℂ OneParticle OneParticle))
def delta (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) : OneOp :=
  (ContinuousLinearMap.snd ℂ OneParticle OneParticle).comp
    ((terminalN hT hbar P).comp (ContinuousLinearMap.inr ℂ OneParticle OneParticle))

def evolvedVacuum (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T) : Fock :=
  sourceEvolution hT hbar hhbar P (terminalPoint T hT) trueVacuum

def vacuumOverlap (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T) : ℂ :=
  inner ℂ trueVacuum (evolvedVacuum hT hbar hhbar P)

def onePairTensor (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T) : PairTensor :=
  pairVacuum.adjoint (evolvedVacuum hT hbar hhbar P)

theorem onePairTensor_norm_le (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T) :
    ‖onePairTensor hT hbar hhbar P‖≤1 := by
  have hv : ‖evolvedVacuum hT hbar hhbar P‖=1 :=
    (sourceEvolution_norm hT hbar hhbar P trueVacuum _).trans trueVacuum_norm
  calc
    _ ≤ ‖pairVacuum.adjoint‖*‖evolvedVacuum hT hbar hhbar P‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1*1 := by rw [ContinuousLinearMap.adjoint.norm_map,hv]; gcongr; exact pairVacuum_norm_le
    _ = _ := by norm_num

private def evolvedGraph (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T) : Graph 1 :=
  graphSourceEvolution hT hbar hhbar 1 P (terminalPoint T hT) (vacuumGraph 1)

private theorem evolvedGraph_physical (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T) :
    embedGraph 1 (evolvedGraph hT hbar hhbar P)=evolvedVacuum hT hbar hhbar P := by
  change embedGraph 1 (graphSourceEvolution hT hbar hhbar 1 P (terminalPoint T hT) (vacuumGraph 1))=_
  rw [graphSourceEvolution_physical,vacuumGraph_physical]
  rfl

private theorem first_vacuum_equation (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T)
    (f : OneParticle) :
    annihilateAGraph 0 (J (alpha hT hbar P f)) (evolvedGraph hT hbar hhbar P)+
      createBGraph 0 (gamma hT hbar P f) (evolvedGraph hT hbar hhbar P)=0 :=
  (actual_trueVacuum_annihilators hT hbar hhbar P f 0).1

private theorem field_scalar_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (bra x y : E) (q r : ℂ) (hv : x+y=0)
    (hx : inner ℂ bra x=q) (hy : inner ℂ bra y=r) : q+r=0 := by
  have h := congrArg (fun v:E => inner ℂ bra v) hv
  change inner ℂ bra (x+y)=inner ℂ bra 0 at h
  rw [inner_add_right,inner_zero_right,hx,hy] at h
  exact h

private theorem onePair_source_test (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T)
    (f g : OneParticle) :
    inner ℂ (pairVacuum (HilbertTensor.tmul (J (alpha hT hbar P f)) g)) (evolvedVacuum hT hbar hhbar P)+
      inner ℂ g (gamma hT hbar P f)*vacuumOverlap hT hbar hhbar P=0 := by
  let v : Graph 1 := evolvedGraph hT hbar hhbar P
  let bra : Fock := finiteEmbedding (createBFinite g vacuumCore)
  let pair : Fock := pairVacuum (HilbertTensor.tmul (J (alpha hT hbar P f)) g)
  have h := field_scalar_zero bra
    (annihilateAGraph 0 (J (alpha hT hbar P f)) v) (createBGraph 0 (gamma hT hbar P f) v)
    (inner ℂ pair (embedGraph 1 v))
    (inner ℂ g (gamma hT hbar P f)*inner ℂ trueVacuum (embedGraph 1 v))
    (first_vacuum_equation hT hbar hhbar P f)
    (vacuum_bra_a (J (alpha hT hbar P f)) g v) (vacuum_bra_b g (gamma hT hbar P f) v)
  have he := congrArg (fun x:Fock => inner ℂ pair x+inner ℂ g (gamma hT hbar P f)*inner ℂ trueVacuum x)
    (evolvedGraph_physical hT hbar hhbar P)
  exact he.symm.trans h

/-- Actual (0,1)-sector test of the CHECKED vacuum equation. No charge,
Gaussian expansion, product-L2 onto map or nonzero overlap is assumed. -/
theorem actual_onePair_equation (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T) :
    (pairBlock (onePairTensor hT hbar hhbar P)).comp (alpha hT hbar P)+
      vacuumOverlap hT hbar hhbar P • gamma hT hbar P=0 := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  have ht := onePair_source_test hT hbar hhbar P f g
  have hs := leftSlice_inner (J (alpha hT hbar P f)) g (onePairTensor hT hbar hhbar P)
  have ha := ContinuousLinearMap.adjoint_inner_right pairVacuum
    (HilbertTensor.tmul (J (alpha hT hbar P f)) g) (evolvedVacuum hT hbar hhbar P)
  have he : inner ℂ g (pairBlock (onePairTensor hT hbar hhbar P) (alpha hT hbar P f))=
      inner ℂ (pairVacuum (HilbertTensor.tmul (J (alpha hT hbar P f)) g)) (evolvedVacuum hT hbar hhbar P) := hs.trans ha
  change inner ℂ g (pairBlock (onePairTensor hT hbar hhbar P) (alpha hT hbar P f)+
    vacuumOverlap hT hbar hhbar P • gamma hT hbar P f)=inner ℂ g 0
  rw [inner_add_right,inner_smul_right,inner_zero_right,he]
  simpa (config := {congrConsts := false}) only [mul_comm] using ht

/-- pairBlock is faithful on ACTUAL completed Hilbert pairs, by pure-profile
matrix tests and tensor density, not by a product-L2 onto assertion. -/
theorem pairBlock_injective : Function.Injective pairBlock := by
  intro C D h
  apply ext_inner_left ℂ
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    induction x using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [Completion.coe_zero,inner_zero_left]
    | add x y hx hy => simp (config := {congrConsts := false}) only [Completion.coe_add,inner_add_left,hx,hy]
    | tmul f g =>
      have he := congrArg (fun L : OneOp => inner ℂ g (L (J f))) h
      simpa (config := {congrConsts := false}) only [pairBlock_apply,leftSlice_inner,J_involutive] using he

def inputTensor (A : OneOp) (D : PairTensor) : PairTensor :=
  HilbertTensor.map (transposeOp A) (ContinuousLinearMap.id ℂ OneParticle) D

private theorem inputTensor_pairBlock (A : OneOp) (D : PairTensor) :
    pairBlock (inputTensor A D)=(pairBlock D).comp A := by
  change pairBlock (ActualSourceOperatorHS.outerTensor (ContinuousLinearMap.id ℂ OneParticle) A D)=_
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.id_comp] using
    ActualSourceOperatorHS.outerTensor_pairBlock (ContinuousLinearMap.id ℂ OneParticle) A D

private theorem inputTensor_norm_le (A : OneOp) (D : PairTensor) : ‖inputTensor A D‖≤‖A‖*‖D‖ := by
  change ‖ActualSourceOperatorHS.outerTensor (ContinuousLinearMap.id ℂ OneParticle) A D‖≤_
  calc
    _ ≤ ‖ContinuousLinearMap.id ℂ OneParticle‖*‖A‖*‖D‖ :=
      ActualSourceOperatorHS.outerTensor_norm_le _ _ _
    _ ≤ 1*‖A‖*‖D‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg A)) (norm_nonneg D)
    _ = _ := by rw [one_mul]

/-- The temporary Gamma applicability is exactly the actual offdiagonal block
representation ROOT earns, not the desired overlap inequality. -/
theorem actual_vacuumOverlap_tensor_identity (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (Gamma : PairTensor) (hGamma : gamma hT hbar P=pairBlock Gamma) :
    vacuumOverlap hT hbar hhbar P • Gamma=
      -inputTensor (alpha hT hbar P) (onePairTensor hT hbar hhbar P) := by
  apply pairBlock_injective
  change pairBlockFamily (vacuumOverlap hT hbar hhbar P • Gamma)=pairBlockFamily (-inputTensor (alpha hT hbar P) (onePairTensor hT hbar hhbar P))
  rw [map_smul,map_neg]
  change vacuumOverlap hT hbar hhbar P • pairBlock Gamma= -pairBlock (inputTensor (alpha hT hbar P) (onePairTensor hT hbar hhbar P))
  rw [inputTensor_pairBlock]
  have he := actual_onePair_equation hT hbar hhbar P
  rw [hGamma] at he
  exact eq_neg_of_add_eq_zero_right he

/-- Actual one-sector overlap budget, valid ALSO when c=0. -/
theorem actual_vacuumOverlap_budget (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (Gamma : PairTensor) (hGamma : gamma hT hbar P=pairBlock Gamma) :
    ‖vacuumOverlap hT hbar hhbar P‖*‖Gamma‖≤‖alpha hT hbar P‖ := by
  calc
    _ = ‖vacuumOverlap hT hbar hhbar P • Gamma‖ := (norm_smul _ _).symm
    _ = ‖inputTensor (alpha hT hbar P) (onePairTensor hT hbar hhbar P)‖ := by rw [actual_vacuumOverlap_tensor_identity hT hbar hhbar P Gamma hGamma,norm_neg]
    _ ≤ ‖alpha hT hbar P‖*‖onePairTensor hT hbar hhbar P‖ := inputTensor_norm_le _ _
    _ ≤ ‖alpha hT hbar P‖ := by nlinarith [onePairTensor_norm_le hT hbar hhbar P,norm_nonneg (alpha hT hbar P)]

private theorem terminalN_apply (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) (z : Profile) :
    terminalN hT hbar P z=(alpha hT hbar P z.1+beta hT hbar P z.2,
      gamma hT hbar P z.1+delta hT hbar P z.2) := by
  have hz : z=(z.1,0)+(0,z.2) := by ext <;> simp
  calc
    terminalN hT hbar P z=terminalN hT hbar P (z.1,0)+terminalN hT hbar P (0,z.2) := by
      rw [← map_add,← hz]
    _ = _ := rfl

/-- Formula for the inverse is DERIVED from actual indefinite metric
preservation and the right inverse product, using only component adjoints. -/
theorem inverseN_apply (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) (y : Profile) :
    (profileEndpointEquiv hT hbar P).symm y=
      ((alpha hT hbar P).adjoint y.1-(gamma hT hbar P).adjoint y.2,
       -(beta hT hbar P).adjoint y.1+(delta hT hbar P).adjoint y.2) := by
  have hm (z : Profile) : profileMetric (terminalN hT hbar P z) y=
      profileMetric z ((profileEndpointEquiv hT hbar P).symm y) := by
    have h := profileTransport_metric hT hbar P z ((profileEndpointEquiv hT hbar P).symm y) (terminalPoint T hT)
    rw [profileEndpoint_rightInverse] at h
    exact h
  apply Prod.ext
  · apply ext_inner_left ℂ
    intro f
    have h := hm (f,0)
    rw [terminalN_apply] at h
    simpa (config := {congrConsts := false}) only [metric_apply,map_zero,add_zero,zero_add,inner_zero_left,sub_zero,
      inner_sub_right,ContinuousLinearMap.adjoint_inner_right] using h.symm
  · apply ext_inner_left ℂ
    intro f
    have h := hm (0,f)
    rw [terminalN_apply] at h
    simp (config := {congrConsts := false}) only [metric_apply,map_zero,add_zero,zero_add,inner_zero_left,zero_sub,
      inner_add_right,inner_neg_right,ContinuousLinearMap.adjoint_inner_right] at h ⊢
    linear_combination h

/-- BOTH column and row lower bounds; the second and third use inverse metric
preservation and the earned inverse formula. Profile retains its SUP norm. -/
theorem actual_diagonal_lower_bounds (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) :
    (∀ f,‖f‖≤‖delta hT hbar P f‖) ∧
    (∀ f,‖f‖≤‖(delta hT hbar P).adjoint f‖) ∧
    (∀ f,‖f‖≤‖(alpha hT hbar P).adjoint f‖) := by
  have hcol (f : OneParticle) := profileTransport_metric hT hbar P (0,f) (0,f) (terminalPoint T hT)
  have hrowD (f : OneParticle) := profileEndpoint_inverse_metric hT hbar P (0,f) (0,f)
  have hrowA (f : OneParticle) := profileEndpoint_inverse_metric hT hbar P (f,0) (f,0)
  constructor
  · intro f
    have h := congrArg Complex.re (hcol f)
    change Complex.re (profileMetric (terminalN hT hbar P (0,f)) (terminalN hT hbar P (0,f)))=Complex.re (profileMetric (0,f) (0,f)) at h
    rw [terminalN_apply] at h
    simp (config := {congrConsts := false}) only [metric_self_re,map_zero,zero_add,add_zero,zero_sub,sub_zero,neg_zero,norm_zero,norm_neg] at h
    nlinarith [norm_nonneg f,norm_nonneg (delta hT hbar P f),sq_nonneg ‖beta hT hbar P f‖]
  · constructor
    · intro f
      have h := congrArg Complex.re (hrowD f)
      rw [inverseN_apply] at h
      simp (config := {congrConsts := false}) only [metric_self_re,map_zero,zero_add,add_zero,zero_sub,sub_zero,neg_zero,norm_zero,norm_neg] at h
      nlinarith [norm_nonneg f,norm_nonneg ((delta hT hbar P).adjoint f),sq_nonneg ‖(gamma hT hbar P).adjoint f‖]
    · intro f
      have h := congrArg Complex.re (hrowA f)
      rw [inverseN_apply] at h
      simp (config := {congrConsts := false}) only [metric_self_re,map_zero,zero_add,add_zero,zero_sub,sub_zero,neg_zero,norm_zero,norm_neg] at h
      nlinarith [norm_nonneg f,norm_nonneg ((alpha hT hbar P).adjoint f),sq_nonneg ‖(beta hT hbar P).adjoint f‖]

private theorem coercive_kernel (A : OneOp) (hA : ∀ f,‖f‖≤‖A f‖) : A.ker=⊥ := by
  apply (Submodule.eq_bot_iff A.ker).mpr
  intro f hf
  have hn := hA f
  rw [show A f=0 from hf,norm_zero] at hn
  exact norm_le_zero_iff.mp hn

private theorem coercive_range (A : OneOp) (hA : ∀ f,‖f‖≤‖A f‖)
    (hAdj : ∀ f,‖f‖≤‖A.adjoint f‖) : A.range=⊤ := by
  have ha : AntilipschitzWith 1 A := AntilipschitzWith.of_le_mul_dist (fun f g => by
    simpa (config := {congrConsts := false}) only [dist_eq_norm,NNReal.coe_one,one_mul,← map_sub] using hA (f-g))
  letI : CompleteSpace A.range := ha.completeSpace_range_clm
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [A.orthogonal_range,coercive_kernel A.adjoint hAdj]

/-- Actual delta inverse is constructed after BOTH lower bounds, including
surjectivity. A bounded-below diagonal block alone is not inverted. -/
def deltaEquiv (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) : OneParticle ≃L[ℂ] OneParticle :=
  ContinuousLinearEquiv.ofBijective (delta hT hbar P)
    (coercive_kernel _ (actual_diagonal_lower_bounds hT hbar P).1)
    (coercive_range _ (actual_diagonal_lower_bounds hT hbar P).1
      (actual_diagonal_lower_bounds hT hbar P).2.1)

theorem delta_inverse_norm_le (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) :
    ‖(deltaEquiv hT hbar P).symm.toContinuousLinearMap‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  have h := (actual_diagonal_lower_bounds hT hbar P).1 ((deltaEquiv hT hbar P).symm f)
  rw [show delta hT hbar P ((deltaEquiv hT hbar P).symm f)=f from (deltaEquiv hT hbar P).apply_symm_apply f] at h
  simpa (config := {congrConsts := false}) only [one_mul] using h

private theorem alpha_column_identity (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) :
    (alpha hT hbar P).adjoint.comp (alpha hT hbar P)-
      (gamma hT hbar P).adjoint.comp (gamma hT hbar P)=ContinuousLinearMap.id ℂ OneParticle := by
  apply ContinuousLinearMap.ext
  intro f
  have h := congrArg Prod.fst (profileEndpoint_leftInverse hT hbar P (f,0))
  change ((profileEndpointEquiv hT hbar P).symm (terminalN hT hbar P (f,0))).1=f at h
  rw [inverseN_apply,terminalN_apply] at h
  simpa (config := {congrConsts := false}) only [map_zero,add_zero,zero_add,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using h

private theorem alpha_beta_identity (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) :
    (alpha hT hbar P).adjoint.comp (beta hT hbar P)=
      (gamma hT hbar P).adjoint.comp (delta hT hbar P) := by
  apply ContinuousLinearMap.ext
  intro f
  have h := congrArg Prod.fst (profileEndpoint_leftInverse hT hbar P (0,f))
  change ((profileEndpointEquiv hT hbar P).symm (terminalN hT hbar P (0,f))).1=0 at h
  rw [inverseN_apply,terminalN_apply] at h
  simp (config := {congrConsts := false}) only [map_zero,add_zero,zero_add,ContinuousLinearMap.comp_apply] at h ⊢
  exact sub_eq_zero.mp h

/-- The effective all-word block, with the actual source signs. -/
def schur (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) : OneOp :=
  alpha hT hbar P-(beta hT hbar P).comp
    ((deltaEquiv hT hbar P).symm.toContinuousLinearMap.comp (gamma hT hbar P))

private theorem alphaAdjoint_schur (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) :
    (alpha hT hbar P).adjoint.comp (schur hT hbar P)=ContinuousLinearMap.id ℂ OneParticle := by
  apply ContinuousLinearMap.ext
  intro f
  have ha := DFunLike.congr_fun (alpha_column_identity hT hbar P) f
  have hb := DFunLike.congr_fun (alpha_beta_identity hT hbar P)
    ((deltaEquiv hT hbar P).symm (gamma hT hbar P f))
  change (alpha hT hbar P).adjoint (beta hT hbar P ((deltaEquiv hT hbar P).symm (gamma hT hbar P f)))=
    (gamma hT hbar P).adjoint (delta hT hbar P ((deltaEquiv hT hbar P).symm (gamma hT hbar P f))) at hb
  rw [show delta hT hbar P ((deltaEquiv hT hbar P).symm (gamma hT hbar P f))=gamma hT hbar P f from
    (deltaEquiv hT hbar P).apply_symm_apply _] at hb
  simp (config := {congrConsts := false}) only [schur,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,map_sub,
    ContinuousLinearMap.id_apply] at ha hb ⊢
  change (alpha hT hbar P).adjoint (alpha hT hbar P f)-
    (alpha hT hbar P).adjoint (beta hT hbar P ((deltaEquiv hT hbar P).symm (gamma hT hbar P f)))=f
  rw [hb]
  exact ha

def effectiveOp (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) : OneOp :=
  transposeOp (schur hT hbar P).adjoint

@[simp] theorem effectiveOp_apply (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) (f : OneParticle) :
    effectiveOp hT hbar P f=J (schur hT hbar P (J f)) := by
  rw [effectiveOp,transposeOp_apply,ContinuousLinearMap.adjoint_adjoint]

/-- No extra exterior-uniform beta/gamma/delta hypothesis is needed. -/
theorem effectiveOp_contractive (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) :
    ‖effectiveOp hT hbar P‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  rw [effectiveOp_apply,J_norm,one_mul]
  have h := (actual_diagonal_lower_bounds hT hbar P).2.2 (schur hT hbar P (J f))
  have he := DFunLike.congr_fun (alphaAdjoint_schur hT hbar P) (J f)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at he
  rw [he,J_norm] at h
  exact h

/-- The intersection of the ALREADY EARNED number domains, used only to write
one finite-word induction without a ladder of q/N cases. No equation is data. -/
def smoothSpace : Submodule ℂ Fock := ⨅ q : ℕ,actualDomain q
abbrev Smooth := smoothSpace

private def intersectionProjection {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (S : ℕ → Submodule ℂ E) (q : ℕ) : (⨅ r,S r : Submodule ℂ E) →ₗ[ℂ] S q :=
  Submodule.inclusion (iInf_le S q)

def smoothCoordinate (q : ℕ) : Smooth →ₗ[ℂ] Graph q :=
  (numberPower q).comp (intersectionProjection actualDomain q)

@[simp] theorem smoothCoordinate_physical (q : ℕ) (v : Smooth) :
    embedGraph q (smoothCoordinate q v)=(v:Fock) :=
  numberPower_physical q ((intersectionProjection actualDomain q) v)

private theorem smoothCoordinate_inclusion (q r : ℕ) (hqr : q≤r) (v : Smooth) :
    graphInclusion q r (smoothCoordinate r v)=smoothCoordinate q v := by
  apply embedGraph_injective q
  rw [graphInclusion_physical q r hqr,smoothCoordinate_physical,smoothCoordinate_physical]

def smoothFinite : Core →ₗ[ℂ] Smooth where
  toFun v := ⟨finiteEmbedding v,(Submodule.mem_iInf actualDomain).mpr (fun q => ⟨weightedEmbedding q v,embedGraph_core q v⟩)⟩
  map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
  map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _

def smoothVacuum : Smooth := smoothFinite vacuumCore

private theorem smoothCoordinate_core (q : ℕ) (v : Core) : smoothCoordinate q (smoothFinite v)=weightedEmbedding q v := by
  apply embedGraph_injective q
  rw [smoothCoordinate_physical,embedGraph_core]
  rfl

private def liftField (K : (q : ℕ) → Graph (q+1) →L[ℂ] Graph q)
    (hK : ∀ q v,embedGraph q (K q v)=K 0 (graphInclusion 1 (q+1) v)) : Smooth →ₗ[ℂ] Smooth where
  toFun v := ⟨K 0 (smoothCoordinate 1 v),(Submodule.mem_iInf actualDomain).mpr (fun q =>
    ⟨K q (smoothCoordinate (q+1) v),(hK q (smoothCoordinate (q+1) v)).trans
      (congrArg (K 0) (smoothCoordinate_inclusion 1 (q+1) (by omega) v))⟩)⟩
  map_add' v w := by
    apply Subtype.ext
    change K 0 (smoothCoordinate 1 (v+w))=K 0 (smoothCoordinate 1 v)+K 0 (smoothCoordinate 1 w)
    rw [map_add,map_add]
  map_smul' a v := by
    apply Subtype.ext
    change K 0 (smoothCoordinate 1 (a • v))=a • K 0 (smoothCoordinate 1 v)
    rw [map_smul,map_smul]

private theorem liftField_coordinate
    (K : (q : ℕ) → Graph (q+1) →L[ℂ] Graph q)
    (hK : ∀ q v,embedGraph q (K q v)=K 0 (graphInclusion 1 (q+1) v))
    (q : ℕ) (v : Smooth) : smoothCoordinate q (liftField K hK v)=K q (smoothCoordinate (q+1) v) := by
  apply embedGraph_injective q
  rw [smoothCoordinate_physical,hK,smoothCoordinate_inclusion 1 (q+1) (by omega)]
  rfl

def createA (f : OneParticle) : Smooth →ₗ[ℂ] Smooth :=
  liftField (fun q => createAGraph q f) (fun q => createAGraph_physical_return q f)
def annihilateB (f : OneParticle) : Smooth →ₗ[ℂ] Smooth :=
  liftField (fun q => annihilateBGraph q f) (fun q => annihilateBGraph_physical_return q f)

private theorem createA_coordinate (q : ℕ) (f : OneParticle) (v : Smooth) :
    smoothCoordinate q (createA f v)=createAGraph q f (smoothCoordinate (q+1) v) := liftField_coordinate _ _ q v
private theorem annihilateB_coordinate (q : ℕ) (f : OneParticle) (v : Smooth) :
    smoothCoordinate q (annihilateB f v)=annihilateBGraph q f (smoothCoordinate (q+1) v) := liftField_coordinate _ _ q v

private theorem createA_core (f : OneParticle) (v : Core) : createA f (smoothFinite v)=smoothFinite (createAFinite f v) := by
  apply Subtype.ext
  change createAGraph 0 f (smoothCoordinate 1 (smoothFinite v))=finiteEmbedding (createAFinite f v)
  rw [smoothCoordinate_core,createAGraph_zero_core]
  rfl

private theorem core_profile_add {ι : Type*} {M : ι → Type*} {E : Type*}
    [DecidableEq ι] [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] [AddCommMonoid E] [Module ℂ E]
    (L K N : (Π₀ i, M i) →ₗ[ℂ] E)
    (h : ∀ i, ∀ x : M i,L (DFinsupp.single i x)=K (DFinsupp.single i x)+N (DFinsupp.single i x))
    (v : Π₀ i,M i) : L v=K v+N v := by
  classical
  induction v using DFinsupp.induction with
  | h0 => rw [map_zero,map_zero,map_zero,zero_add]
  | @ha p x v hp hx ih => rw [map_add,map_add,map_add,h p x,ih]; abel

private theorem core_profile_smul {ι : Type*} {M : ι → Type*} {E : Type*}
    [DecidableEq ι] [∀ i, AddCommMonoid (M i)] [∀ i, Module ℂ (M i)] [AddCommMonoid E] [Module ℂ E]
    (L K : (Π₀ i,M i) →ₗ[ℂ] E) (a : ℂ)
    (h : ∀ i, ∀ x : M i,L (DFinsupp.single i x)=a • K (DFinsupp.single i x))
    (v : Π₀ i,M i) : L v=a • K v := by
  classical
  induction v using DFinsupp.induction with
  | h0 => rw [map_zero,map_zero,smul_zero]
  | @ha p x v hp hx ih => rw [map_add,map_add,smul_add,h p x,ih]

private theorem createASector_smul (n m : ℕ) (a : ℂ) (f : OneParticle) :
    createASector n m (a • f)=a • createASector n m f := by
  have h := congrArg (fun L : symmetricPower n →L[ℂ] symmetricPower (n+1) =>
      HilbertTensor.map L (ContinuousLinearMap.id ℂ (symmetricPower m)))
    (createDegree_smul n a f)
  exact h.trans (tensor_map_smul_left a _ _)

private theorem createAFinite_add (f g : OneParticle) (v : Core) :
    createAFinite (f+g) v=createAFinite f v+createAFinite g v := by
  apply core_profile_add (M := Fiber) (E := Core) (createAFinite (f+g)) (createAFinite f) (createAFinite g) ?_ v
  intro p x
  let S : Sector (p.1+1) p.2 →ₗ[ℂ] Core := DFinsupp.lsingle (R := ℂ) (M := Fiber) (p.1+1,p.2)
  have h1 : createAFinite (f+g) (DFinsupp.single p x)=S (createASector p.1 p.2 (f+g) x) := createAFinite_single p.1 p.2 (f+g) x
  have h2 : createAFinite f (DFinsupp.single p x)=S (createASector p.1 p.2 f x) := createAFinite_single p.1 p.2 f x
  have h3 : createAFinite g (DFinsupp.single p x)=S (createASector p.1 p.2 g x) := createAFinite_single p.1 p.2 g x
  have he := congrArg (fun L : Sector p.1 p.2 →L[ℂ] Sector (p.1+1) p.2 => L x) (createASector_add p.1 p.2 f g)
  exact h1.trans ((congrArg S he).trans ((map_add S _ _).trans
    (congrArg₂ (fun u v : Core => u+v) h2.symm h3.symm)))

private theorem createAFinite_smul (c : ℂ) (f : OneParticle) (v : Core) :
    createAFinite (c • f) v=c • createAFinite f v := by
  apply core_profile_smul (M := Fiber) (E := Core) (createAFinite (c • f)) (createAFinite f) c ?_ v
  intro p x
  let S : Sector (p.1+1) p.2 →ₗ[ℂ] Core := DFinsupp.lsingle (R := ℂ) (M := Fiber) (p.1+1,p.2)
  have h1 : createAFinite (c • f) (DFinsupp.single p x)=S (createASector p.1 p.2 (c • f) x) := createAFinite_single p.1 p.2 (c • f) x
  have h2 : createAFinite f (DFinsupp.single p x)=S (createASector p.1 p.2 f x) := createAFinite_single p.1 p.2 f x
  have he := congrArg (fun L : Sector p.1 p.2 →L[ℂ] Sector (p.1+1) p.2 => L x) (createASector_smul p.1 p.2 c f)
  exact h1.trans ((congrArg S he).trans ((map_smul S c _).trans (congrArg (fun z : Core => c • z) h2.symm)))

private theorem createACore_apply (f : OneParticle) (v : Core) :
    createACore f v=finiteEmbedding (createAFinite f v) := rfl

private theorem createA_add (f g : OneParticle) : createA (f+g)=createA f+createA g := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change createAGraph 0 (f+g) (smoothCoordinate 1 v)=
    createAGraph 0 f (smoothCoordinate 1 v)+createAGraph 0 g (smoothCoordinate 1 v)
  refine (weightedEmbedding_denseRange 1).induction_on (smoothCoordinate 1 v) ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro w
    simp (config := {congrConsts := false}) only [createAGraph_zero_core,createACore_apply,LinearMap.comp_apply,createAFinite_add,
      LinearMap.add_apply,map_add]
private theorem createAGraph_smul_zero (c:ℂ) (f:OneParticle) (v:Graph 1) :
    createAGraph 0 (c • f) v=c • createAGraph 0 f v := by
  have hcore (w:Core) : createAGraph 0 (c • f) (weightedEmbedding 1 w)=
      (c • createAGraph 0 f) (weightedEmbedding 1 w) :=
    (createAGraph_zero_core (c • f) w).trans
      ((congrArg finiteEmbedding (createAFinite_smul c f w)).trans
        ((map_smul finiteEmbedding c (createAFinite f w)).trans
          (congrArg (fun x:Fock => c • x) (createAGraph_zero_core f w).symm)))
  exact dense_equal (weightedEmbedding 1) (weightedEmbedding_denseRange 1)
    (createAGraph 0 (c • f)) (c • createAGraph 0 f) hcore v

private theorem createA_smul (c : ℂ) (f : OneParticle) : createA (c • f)=c • createA f := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change createAGraph 0 (c • f) (smoothCoordinate 1 v)=c • createAGraph 0 f (smoothCoordinate 1 v)
  exact createAGraph_smul_zero c f (smoothCoordinate 1 v)

private theorem tensor_first_commute {E F G H I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup I] [InnerProductSpace ℂ I]
    (A:E →L[ℂ] G) (B:G →L[ℂ] I) (C:E →L[ℂ] H) (D:H →L[ℂ] I)
    (h:B.comp A=D.comp C) (x:HilbertTensor.T E F) :
    HilbertTensor.map B (ContinuousLinearMap.id ℂ F) (HilbertTensor.map A (ContinuousLinearMap.id ℂ F) x)=
      HilbertTensor.map D (ContinuousLinearMap.id ℂ F) (HilbertTensor.map C (ContinuousLinearMap.id ℂ F) x) := by
  have h1 := DFunLike.congr_fun (tensor_map_comp B (ContinuousLinearMap.id ℂ F) A (ContinuousLinearMap.id ℂ F)) x
  have h2 := DFunLike.congr_fun (tensor_map_comp D (ContinuousLinearMap.id ℂ F) C (ContinuousLinearMap.id ℂ F)) x
  exact h1.trans ((congrArg (fun L:E →L[ℂ] I => HilbertTensor.map L
    ((ContinuousLinearMap.id ℂ F).comp (ContinuousLinearMap.id ℂ F)) x) h).trans h2.symm)

private theorem tensor_factors_commute {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A:E →L[ℂ] G) (B:F →L[ℂ] H) (x:HilbertTensor.T E F) :
    HilbertTensor.map (ContinuousLinearMap.id ℂ G) B (HilbertTensor.map A (ContinuousLinearMap.id ℂ F) x)=
      HilbertTensor.map A (ContinuousLinearMap.id ℂ H) (HilbertTensor.map (ContinuousLinearMap.id ℂ E) B x) := by
  have h1 := DFunLike.congr_fun (tensor_map_comp (ContinuousLinearMap.id ℂ G) B A (ContinuousLinearMap.id ℂ F)) x
  have h2 := DFunLike.congr_fun (tensor_map_comp A (ContinuousLinearMap.id ℂ H) (ContinuousLinearMap.id ℂ E) B) x
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id] using h1.trans h2.symm

private theorem createASector_commute (n m:ℕ) (f g:OneParticle) (x:Sector n m) :
    createASector (n+1) m f (createASector n m g x)=createASector (n+1) m g (createASector n m f x) :=
  tensor_first_commute (createDegree n g) (createDegree (n+1) f)
    (createDegree n f) (createDegree (n+1) g) (create_create_degree n f g) x

private theorem shifted_diagram_commutes {U V W X Y : Type*}
    (a q:Y → Y) (iu:U → Y) (iv:V → Y) (iw:W → Y) (ix:X → Y)
    (A:U → V) (Q:U → W) (A':W → X) (Q':V → X)
    (ha:∀ u,a (iu u)=iv (A u)) (hq:∀ u,q (iu u)=iw (Q u))
    (hA:∀ w,a (iw w)=ix (A' w)) (hQ:∀ v,q (iv v)=ix (Q' v))
    (hc:∀ u,A' (Q u)=Q' (A u)) (u:U) : a (q (iu u))=q (a (iu u)) := by
  rw [hq,hA,hc,ha,hQ]

private theorem createAFinite_commute_single (f g:OneParticle) (p:Index) (x:Fiber p) :
    createAFinite f (createAFinite g (DFinsupp.single p x))=
      createAFinite g (createAFinite f (DFinsupp.single p x)) := by
  rcases p with ⟨n,m⟩
  exact shifted_diagram_commutes (createAFinite f) (createAFinite g)
    (fun y:Sector n m => (DFinsupp.single (n,m) y:Core))
    (fun y:Sector (n+1) m => (DFinsupp.single (n+1,m) y:Core))
    (fun y:Sector (n+1) m => (DFinsupp.single (n+1,m) y:Core))
    (fun y:Sector (n+1+1) m => (DFinsupp.single (n+1+1,m) y:Core))
    (createASector n m f) (createASector n m g)
    (createASector (n+1) m f) (createASector (n+1) m g)
    (createAFinite_single n m f) (createAFinite_single n m g)
    (createAFinite_single (n+1) m f) (createAFinite_single (n+1) m g)
    (createASector_commute n m f g) x

private theorem createAFinite_commute (f g:OneParticle) (v:Core) :
    createAFinite f (createAFinite g v)=createAFinite g (createAFinite f v) :=
  commute_from_singles (createAFinite f) (createAFinite g) (createAFinite_commute_single f g) v

private theorem annihilateB_createAFinite (g f:OneParticle) (v:Core) :
    annihilateBFinite g (createAFinite f v)=createAFinite f (annihilateBFinite g v) := by
  apply commute_from_singles (annihilateBFinite g) (createAFinite f) ?_ v
  rintro ⟨n,m⟩ x
  cases m with
  | zero =>
    have h1 := (congrArg (annihilateBFinite g) (createAFinite_single n 0 f x)).trans
      (annihilateBFinite_single_zero (n+1) g (createASector n 0 f x))
    have h2 := (congrArg (createAFinite f) (annihilateBFinite_single_zero n g x)).trans (map_zero (createAFinite f))
    exact h1.trans h2.symm
  | succ m =>
    have h1 := (congrArg (annihilateBFinite g) (createAFinite_single n (m+1) f x)).trans
      (annihilateBFinite_single_succ (n+1) m g (createASector n (m+1) f x))
    have h2 := (congrArg (createAFinite f) (annihilateBFinite_single_succ n m g x)).trans
      (createAFinite_single n m f (annihilateBSuccSector n m g x))
    have hs := tensor_factors_commute (createDegree n f) (annihilateDegree m g) x
    exact h1.trans ((congrArg (fun y:Sector (n+1) m => (DFinsupp.single (n+1,m) y:Core)) hs).trans h2.symm)

private theorem noAnti_createAFinite (f:OneParticle) (v:Core) :
    finiteMultiplier noAntiMask (createAFinite f v)=createAFinite f (finiteMultiplier noAntiMask v) := by
  apply commute_from_singles (finiteMultiplier noAntiMask) (createAFinite f) ?_ v
  intro p x
  exact commute_eigen (finiteMultiplier noAntiMask) (createAFinite f) (DFinsupp.single p x)
    (DFinsupp.single (p.1+1,p.2) (createASector p.1 p.2 f x)) (noAntiMask p)
    (createAFinite_single p.1 p.2 f x) (finiteMultiplier_eigen noAntiMask p x)
    (finiteMultiplier_eigen noAntiMask (p.1+1,p.2) (createASector p.1 p.2 f x))

private theorem createA_commute (f g : OneParticle) :
    (createA f).comp (createA g)=(createA g).comp (createA f) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have hq := smoothCoordinate_inclusion 1 2 (by omega) v
  change createAGraph 0 f (smoothCoordinate 1 (createA g v))=createAGraph 0 g (smoothCoordinate 1 (createA f v))
  rw [createA_coordinate,createA_coordinate]
  have hcore (w:Core) : createAGraph 0 f (createAGraph 1 g (weightedEmbedding 2 w))=
      createAGraph 0 g (createAGraph 1 f (weightedEmbedding 2 w)) := by
    have h1 := (congrArg (createAGraph 0 f) (createAGraph_core 1 g w)).trans
      (createAGraph_zero_core f (createAFinite g w))
    have h2 := (congrArg (createAGraph 0 g) (createAGraph_core 1 f w)).trans
      (createAGraph_zero_core g (createAFinite f w))
    exact h1.trans ((congrArg finiteEmbedding (createAFinite_commute f g w)).trans h2.symm)
  exact dense_equal (weightedEmbedding 2) (weightedEmbedding_denseRange 2)
    ((createAGraph 0 f).comp (createAGraph 1 g)) ((createAGraph 0 g).comp (createAGraph 1 f)) hcore (smoothCoordinate 2 v)

private theorem annihilateB_createA_commute (g f : OneParticle) :
    (annihilateB g).comp (createA f)=(createA f).comp (annihilateB g) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change annihilateBGraph 0 g (smoothCoordinate 1 (createA f v))=createAGraph 0 f (smoothCoordinate 1 (annihilateB g v))
  rw [createA_coordinate,annihilateB_coordinate]
  have hcore (w:Core) : annihilateBGraph 0 g (createAGraph 1 f (weightedEmbedding 2 w))=
      createAGraph 0 f (annihilateBGraph 1 g (weightedEmbedding 2 w)) := by
    have h1 := (congrArg (annihilateBGraph 0 g) (createAGraph_core 1 f w)).trans
      (annihilateBGraph_zero_core g (createAFinite f w))
    have h2 := (congrArg (createAGraph 0 f) (annihilateBGraph_core 1 g w)).trans
      (createAGraph_zero_core f (annihilateBFinite g w))
    exact h1.trans ((congrArg finiteEmbedding (annihilateB_createAFinite g f w)).trans h2.symm)
  exact dense_equal (weightedEmbedding 2) (weightedEmbedding_denseRange 2)
    ((annihilateBGraph 0 g).comp (createAGraph 1 f)) ((createAGraph 0 f).comp (annihilateBGraph 1 g)) hcore (smoothCoordinate 2 v)

private theorem noAnti_graph_physical (q : ℕ) (v : Graph q) :
    embedGraph q (noAnti v)=noAnti (embedGraph q v) :=
  (diagonal_embedGraph noAntiMask noAntiMask_bound q v).symm

/-- The SAME global event on the earned common number domain. -/
def noAntiSmooth : Smooth →ₗ[ℂ] Smooth where
  toFun v := ⟨noAnti v,(Submodule.mem_iInf actualDomain).mpr fun q =>
    ⟨noAnti (smoothCoordinate q v),(noAnti_graph_physical q (smoothCoordinate q v)).trans
      (congrArg noAnti (smoothCoordinate_physical q v))⟩⟩
  map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
  map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _

private theorem noAnti_createA (f : OneParticle) :
    noAntiSmooth.comp (createA f)=(createA f).comp noAntiSmooth := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change noAnti (createAGraph 0 f (smoothCoordinate 1 v))=createAGraph 0 f (smoothCoordinate 1 (noAntiSmooth v))
  have hc : smoothCoordinate 1 (noAntiSmooth v)=noAnti (smoothCoordinate 1 v) := by
    apply embedGraph_injective 1
    rw [smoothCoordinate_physical,noAnti_graph_physical,smoothCoordinate_physical]
    rfl
  rw [hc]
  have hcore (w:Core) : noAnti (createAGraph 0 f (weightedEmbedding 1 w))=
      createAGraph 0 f (noAnti (weightedEmbedding 1 w)) := by
    have h1 := (congrArg noAnti (createAGraph_zero_core f w)).trans (noAnti_core (createAFinite f w))
    have h2 := (congrArg (createAGraph 0 f) (diagonal_weighted_core noAntiMask noAntiMask_bound 1 w)).trans
      (createAGraph_zero_core f (finiteMultiplier noAntiMask w))
    exact h1.trans ((congrArg finiteEmbedding (noAnti_createAFinite f w)).trans h2.symm)
  exact dense_equal (weightedEmbedding 1) (weightedEmbedding_denseRange 1)
    (noAnti.comp (createAGraph 0 f)) ((createAGraph 0 f).comp noAnti) hcore (smoothCoordinate 1 v)

def smoothU (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T) : Smooth →ₗ[ℂ] Smooth where
  toFun v := ⟨sourceEvolution hT hbar hhbar P (terminalPoint T hT) v,(Submodule.mem_iInf actualDomain).mpr fun q =>
    (actualDomain_mem_iff q _).mpr (sourceEvolution_inDomain hT hbar hhbar q P v
      ((actualDomain_mem_iff q _).mp (((Submodule.mem_iInf actualDomain).mp v.property) q)) _)⟩
  map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
  map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _

private theorem smoothU_coordinate (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (q : ℕ) (v : Smooth) :
    smoothCoordinate q (smoothU hT hbar hhbar P v)=
      graphSourceEvolution hT hbar hhbar q P (terminalPoint T hT) (smoothCoordinate q v) := by
  apply embedGraph_injective q
  rw [smoothCoordinate_physical,graphSourceEvolution_physical,smoothCoordinate_physical]
  rfl

def transportedCreator (hT : 0≤T) (hbar : ℝ) (P : Coefficients T) (f : OneParticle) : Smooth →ₗ[ℂ] Smooth :=
  createA (J (alpha hT hbar P (J f)))+annihilateB (gamma hT hbar P (J f))

private theorem actual_creator_transport (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (f : OneParticle) (v : Smooth) :
    smoothU hT hbar hhbar P (createA f v)=
      transportedCreator hT hbar P f (smoothU hT hbar hhbar P v) := by
  apply Subtype.ext
  have h := actual_adjointField_intertwining hT hbar hhbar P (J f,0) (smoothCoordinate 2 v)
  rw [smoothCoordinate_inclusion 1 2 (by omega)] at h
  simp (config := {congrConsts := false}) only [adjointField,ContinuousLinearMap.add_apply,J_involutive,
    annihilateB_zero,ContinuousLinearMap.zero_apply,add_zero] at h
  change _=createAGraph 0 (J (alpha hT hbar P (J f))) (smoothCoordinate 1 (smoothU hT hbar hhbar P v))+
    annihilateBGraph 0 (gamma hT hbar P (J f)) (smoothCoordinate 1 (smoothU hT hbar hhbar P v))
  rw [smoothU_coordinate]
  exact h.symm

private theorem createA_sub (a b:OneParticle) : createA (a-b)=createA a-createA b := by
  rw [sub_eq_add_neg,createA_add]
  have hp : -b=(-1:ℂ) • b := (neg_one_smul ℂ b).symm
  have hn := (congrArg createA hp).trans ((createA_smul (-1) b).trans (neg_one_smul ℂ (createA b)))
  exact (congrArg (fun L:Smooth →ₗ[ℂ] Smooth => createA a+L) hn).trans (sub_eq_add_neg _ _).symm

private theorem smoothU_vacuum_coordinate (hT : 0≤T) (hbar:ℝ) (hhbar:0<hbar) (P:Coefficients T) :
    smoothCoordinate 1 (smoothU hT hbar hhbar P smoothVacuum)=evolvedGraph hT hbar hhbar P := by
  exact (smoothU_coordinate hT hbar hhbar P 1 smoothVacuum).trans
    (congrArg (graphSourceEvolution hT hbar hhbar 1 P (terminalPoint T hT)) (smoothCoordinate_core 1 vacuumCore))

private theorem sum_zero_return {E : Type*} [AddCommGroup E]
    (a b d c:E) (hv:b+d=0) (hc:c=a-b) : a+d=c := by
  have hd : d = -b := eq_neg_of_add_eq_zero_right hv
  exact (congrArg (fun x:E => a+x) hd).trans ((sub_eq_add_neg a b).symm.trans hc.symm)

private theorem transportedCreator_on_vacuum (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (f : OneParticle) :
    transportedCreator hT hbar P f (smoothU hT hbar hhbar P smoothVacuum)=
      createA (effectiveOp hT hbar P f) (smoothU hT hbar hhbar P smoothVacuum) := by
  let q := (deltaEquiv hT hbar P).symm (gamma hT hbar P (J f))
  have hv := (actual_trueVacuum_annihilators hT hbar hhbar P 0 q).2
  have hd : delta hT hbar P q=gamma hT hbar P (J f) := (deltaEquiv hT hbar P).apply_symm_apply _
  change createAGraph 0 (J (beta hT hbar P q)) _+annihilateBGraph 0 (delta hT hbar P q) _=0 at hv
  rw [hd] at hv
  have he : effectiveOp hT hbar P f=J (alpha hT hbar P (J f))-J (beta hT hbar P q) := by
    rw [effectiveOp_apply,schur,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have hsub (a b : OneParticle) : J (a-b)=J a-J b := map_sub conjugation a b
    rw [hsub]
    rfl
  apply Subtype.ext
  change createAGraph 0 (J (alpha hT hbar P (J f))) (smoothCoordinate 1 (smoothU hT hbar hhbar P smoothVacuum))+
    annihilateBGraph 0 (gamma hT hbar P (J f)) (smoothCoordinate 1 (smoothU hT hbar hhbar P smoothVacuum))=
    createAGraph 0 (effectiveOp hT hbar P f) (smoothCoordinate 1 (smoothU hT hbar hhbar P smoothVacuum))
  have hc : createA (effectiveOp hT hbar P f)=
      createA (J (alpha hT hbar P (J f)))-createA (J (beta hT hbar P q)) := by rw [he,createA_sub]
  have hce := congrArg (fun L : Smooth →ₗ[ℂ] Smooth => (L (smoothU hT hbar hhbar P smoothVacuum):Fock)) hc
  change createAGraph 0 (effectiveOp hT hbar P f) (smoothCoordinate 1 (smoothU hT hbar hhbar P smoothVacuum))=
    createAGraph 0 (J (alpha hT hbar P (J f))) (smoothCoordinate 1 (smoothU hT hbar hhbar P smoothVacuum))-
    createAGraph 0 (J (beta hT hbar P q)) (smoothCoordinate 1 (smoothU hT hbar hhbar P smoothVacuum)) at hce
  rw [smoothU_vacuum_coordinate hT hbar hhbar P] at hce ⊢
  exact sum_zero_return _ _ _ _ hv hce

/-- Physical finite creator word, on the actual all-number domain. -/
def word (fs : List OneParticle) : Smooth →ₗ[ℂ] Smooth :=
  fs.foldr (fun f W => (createA f).comp W) LinearMap.id

private theorem word_commute (L : Smooth →ₗ[ℂ] Smooth) (fs : List OneParticle)
    (h : ∀ f,L.comp (createA f)=(createA f).comp L) : L.comp (word fs)=(word fs).comp L := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    apply LinearMap.ext
    intro v
    change L (createA f (word fs v))=createA f (word fs (L v))
    have hc := DFunLike.congr_fun (h f) (word fs v)
    have hd := DFunLike.congr_fun ih v
    change L (createA f (word fs v))=createA f (L (word fs v)) at hc
    change L (word fs v)=word fs (L v) at hd
    exact hc.trans (congrArg (createA f) hd)

/-- ONE arbitrary-word induction: all profiles and all lengths. Every field
application is on the actual earned common number domain. -/
theorem actual_word_transport (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (fs : List OneParticle) :
    smoothU hT hbar hhbar P (word fs smoothVacuum)=
      word (fs.map (effectiveOp hT hbar P)) (smoothU hT hbar hhbar P smoothVacuum) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change smoothU hT hbar hhbar P (createA f (word fs smoothVacuum))=_
    rw [actual_creator_transport,ih]
    have hc (g : OneParticle) : (transportedCreator hT hbar P f).comp (createA g)=
        (createA g).comp (transportedCreator hT hbar P f) := by
      unfold transportedCreator
      rw [LinearMap.add_comp,LinearMap.comp_add,createA_commute,annihilateB_createA_commute]
    rw [← LinearMap.comp_apply,word_commute _ _ hc,LinearMap.comp_apply,
      transportedCreator_on_vacuum]
    have ha (g : OneParticle) := createA_commute (effectiveOp hT hbar P f) g
    rw [← LinearMap.comp_apply,← word_commute _ _ ha,LinearMap.comp_apply]
    rfl

/-- SAME GLOBAL projection, exact all-word identity with the actual complex
vacuum overlap retained. No charge-zero or Gaussian property is assumed. -/
theorem actual_global_word_identity (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (fs : List OneParticle) :
    noAnti (sourceEvolution hT hbar hhbar P (terminalPoint T hT) (word fs smoothVacuum))=
      vacuumOverlap hT hbar hhbar P • (word (fs.map (effectiveOp hT hbar P)) smoothVacuum : Fock) := by
  have hi := actual_word_transport hT hbar hhbar P fs
  have hc : noAntiSmooth.comp (word (fs.map (effectiveOp hT hbar P)))=
      (word (fs.map (effectiveOp hT hbar P))).comp noAntiSmooth :=
    word_commute _ _ noAnti_createA
  have hv : noAntiSmooth (smoothU hT hbar hhbar P smoothVacuum)=
      vacuumOverlap hT hbar hhbar P • smoothVacuum := by
    apply Subtype.ext
    exact noAnti_sourceVacuum hT hbar hhbar P _
  have hp : noAntiSmooth (smoothU hT hbar hhbar P (word fs smoothVacuum))=
      vacuumOverlap hT hbar hhbar P • word (fs.map (effectiveOp hT hbar P)) smoothVacuum := by
    rw [hi]
    have he := DFunLike.congr_fun hc (smoothU hT hbar hhbar P smoothVacuum)
    exact he.trans ((congrArg (word (fs.map (effectiveOp hT hbar P))) hv).trans
      (map_smul (word (fs.map (effectiveOp hT hbar P))) _ _))
  exact congrArg (fun v:Smooth => (v:Fock)) hp

private def wordSector : (fs : List OneParticle) → symmetricPower fs.length :=
  @List.rec OneParticle (fun fs => symmetricPower fs.length)
    (symVector (fun i:Fin 0 => Fin.elim0 i))
    (fun f fs previous => createDegree fs.length f previous)
private def wordCore (fs : List OneParticle) : Core :=
  DFinsupp.single (fs.length,0) (HilbertTensor.tmul (wordSector fs)
    (symVector (fun i : Fin 0 => Fin.elim0 i)))

private theorem word_vacuum_core (fs : List OneParticle) : word fs smoothVacuum=smoothFinite (wordCore fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change createA f (word fs smoothVacuum)=_
    rw [ih,createA_core]
    congr 1
    rw [wordCore,createAFinite_single]
    simp (config := {congrConsts := false}) only [createASector,completed_map_tmul,ContinuousLinearMap.id_apply,wordCore,wordSector,List.length_cons]

private theorem wordSector_norm (fs : List OneParticle) :
    ‖wordSector fs‖≤Real.sqrt (fs.length.factorial:ℝ)*(fs.map norm).prod := by
  induction fs with
  | nil =>
    have hv : ‖symVector (fun i : Fin 0 => Fin.elim0 i)‖=1 := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),zeroSymmetric_self]; norm_num
    simpa (config := {congrConsts := false}) only [wordSector,List.length_nil,Nat.factorial_zero,Nat.cast_one,Real.sqrt_one,
      List.map_nil,List.prod_nil,mul_one] using hv.le
  | cons f fs ih =>
    have hp : 0≤(fs.map norm).prod := List.prod_nonneg (by intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; exact norm_nonneg _)
    have hr : Real.sqrt (fs.length+1:ℝ)*Real.sqrt (fs.length.factorial:ℝ)=Real.sqrt ((fs.length+1).factorial:ℝ) := by
      rw [← Real.sqrt_mul (by positivity),Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ ≤ Real.sqrt (fs.length+1:ℝ)*‖f‖*‖wordSector fs‖ := createDegree_bound _ _ _
      _ ≤ Real.sqrt (fs.length+1:ℝ)*‖f‖*(Real.sqrt (fs.length.factorial:ℝ)*(fs.map norm).prod) := by gcongr
      _ = _ := by simp (config := {congrConsts := false}) only [List.length_cons,List.map_cons,List.prod_cons]; rw [← hr]; ring

/-- Actual fixed-sector creator bound, one arbitrary-list theorem. -/
theorem actual_word_norm (fs : List OneParticle) :
    ‖(word fs smoothVacuum : Fock)‖≤Real.sqrt (fs.length.factorial:ℝ)*(fs.map norm).prod := by
  rw [word_vacuum_core]
  change ‖finiteEmbedding (wordCore fs)‖≤_
  rw [wordCore,finiteEmbedding_single,(sectorInclusion fs.length 0).norm_map,HilbertTensor.norm_tmul]
  have hv : ‖symVector (fun i : Fin 0 => Fin.elim0 i)‖=1 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),zeroSymmetric_self]; norm_num
  rw [hv,mul_one]
  exact wordSector_norm fs

private theorem effective_word_norm_product (hT : 0≤T) (hbar : ℝ) (P : Coefficients T)
    (fs : List OneParticle) : ((fs.map (effectiveOp hT hbar P)).map norm).prod≤(fs.map norm).prod := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    simp (config := {congrConsts := false}) only [List.map_cons,List.prod_cons]
    apply mul_le_mul
    · simpa (config := {congrConsts := false}) only [one_mul] using (effectiveOp hT hbar P).le_of_opNorm_le (effectiveOp_contractive hT hbar P) f
    · exact ih
    · exact List.prod_nonneg (by intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; exact norm_nonneg _)
    · exact norm_nonneg _

/-- Coarse sufficient all-finite-preparation GLOBAL norm return. No additional
uniform one-particle blocks or uniform Fock moments are hypotheses. -/
theorem actual_global_word_bound (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (fs : List OneParticle) :
    ‖noAnti (sourceEvolution hT hbar hhbar P (terminalPoint T hT) (word fs smoothVacuum))‖≤
      ‖vacuumOverlap hT hbar hhbar P‖*Real.sqrt (fs.length.factorial:ℝ)*(fs.map norm).prod := by
  rw [actual_global_word_identity,norm_smul]
  calc
    _ ≤ ‖vacuumOverlap hT hbar hhbar P‖*
        (Real.sqrt ((fs.map (effectiveOp hT hbar P)).length.factorial:ℝ)*
          ((fs.map (effectiveOp hT hbar P)).map norm).prod) :=
      mul_le_mul_of_nonneg_left (actual_word_norm _) (norm_nonneg _)
    _ ≤ _ := by rw [List.length_map]; nlinarith [effective_word_norm_product hT hbar P fs,
        mul_nonneg (norm_nonneg (vacuumOverlap hT hbar hhbar P)) (Real.sqrt_nonneg (fs.length.factorial:ℝ))]

/-- Arbitrary fixed finite linear preparations, with their ACTUAL norm/Gram
normalization. No postselection success is assumed to normalize the input. -/
def finitePreparation {ι : Type*} [Fintype ι] (a : ι → ℂ) (fs : ι → List OneParticle) : Fock :=
  ∑ i,a i • (word (fs i) smoothVacuum : Fock)

def preparationGram {ι : Type*} [Fintype ι] (a : ι → ℂ) (fs : ι → List OneParticle) : ℝ :=
  Complex.re (∑ i,∑ j,star (a i)*a j*inner ℂ (word (fs i) smoothVacuum : Fock) (word (fs j) smoothVacuum : Fock))

theorem preparationGram_exact {ι : Type*} [Fintype ι] (a : ι → ℂ) (fs : ι → List OneParticle) :
    preparationGram a fs=‖finitePreparation a fs‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  unfold preparationGram finitePreparation
  congr 1
  rw [sum_inner]
  simp (config := {congrConsts := false}) only [inner_sum,inner_smul_left,inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp (config := {congrConsts := false}) only [starRingEnd_apply]
  ring

def preparationBudget {ι : Type*} [Fintype ι] (a : ι → ℂ) (fs : ι → List OneParticle) : ℝ :=
  ∑ i,‖a i‖*Real.sqrt ((fs i).length.factorial:ℝ)*((fs i).map norm).prod

theorem actual_global_finitePreparation_bound {ι : Type*} [Fintype ι]
    (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T)
    (a : ι → ℂ) (fs : ι → List OneParticle) :
    ‖noAnti (sourceEvolution hT hbar hhbar P (terminalPoint T hT) (finitePreparation a fs))‖≤
      ‖vacuumOverlap hT hbar hhbar P‖*preparationBudget a fs := by
  simp (config := {congrConsts := false}) only [finitePreparation,map_sum,map_smul]
  apply (norm_sum_le _ _).trans
  unfold preparationBudget
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_left (actual_global_word_bound hT hbar hhbar P (fs i)) (norm_nonneg _)).trans_eq
  ring

private theorem real_smul_fock (a : ℝ) (v : Fock) : a • v=(a:ℂ) • v := rfl

private theorem complex_scale_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) (v:E) (a:ℂ) (C:ℝ) (h : ‖L v‖≤C) : ‖L (a • v)‖≤‖a‖*C := by
  rw [map_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg a)

theorem actual_global_GramNormalized_bound {ι : Type*} [Fintype ι]
    (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : Coefficients T)
    (a : ι → ℂ) (fs : ι → List OneParticle) (hG : 0<preparationGram a fs) :
    ‖noAnti (sourceEvolution hT hbar hhbar P (terminalPoint T hT)
      (((Real.sqrt (preparationGram a fs))⁻¹:ℝ) • finitePreparation a fs))‖≤
      ‖vacuumOverlap hT hbar hhbar P‖*
        (preparationBudget a fs/Real.sqrt (preparationGram a fs)) := by
  rw [real_smul_fock]
  have hb := complex_scale_bound
    (noAnti.comp (sourceEvolution hT hbar hhbar P (terminalPoint T hT))) (finitePreparation a fs)
    (((Real.sqrt (preparationGram a fs))⁻¹:ℝ):ℂ)
    (‖vacuumOverlap hT hbar hhbar P‖*preparationBudget a fs)
    (actual_global_finitePreparation_bound hT hbar hhbar P a fs)
  have hn : ‖(((Real.sqrt (preparationGram a fs))⁻¹:ℝ):ℂ)‖=(Real.sqrt (preparationGram a fs))⁻¹ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hG))]
  rw [hn] at hb
  apply hb.trans_eq
  ring

/- The original N/N states and spin readout, with their existing normalization. -/
open ActualSourceWordReturn.OneBody

private def liftParticleDegree (n:ℕ) : symmetricPower n →ₗ[ℂ] Fiber (n,0) :=
  ((HilbertTensor.tmul (E := symmetricPower n) (F := symmetricPower 0)).flip
    (symVector (fun i:Fin 0 => Fin.elim0 i))).toLinearMap

private def liftParticleFinite : ActualFiniteModeFockIdentification.FiniteFock →ₗ[ℂ] Core :=
  DFinsupp.lsum ℂ (fun n =>
    (DFinsupp.lsingle (R := ℂ) (M := Fiber) (n,0)).comp (liftParticleDegree n))

private theorem liftParticle_single (n : ℕ) (x : symmetricPower n) :
    liftParticleFinite (DFinsupp.single n x)=DFinsupp.single (n,0)
      (HilbertTensor.tmul x (symVector (fun i:Fin 0 => Fin.elim0 i))) := by
  simp (config := {congrConsts := false}) only [liftParticleFinite,DFinsupp.lsum_single,
    LinearMap.comp_apply,DFinsupp.lsingle_apply]
  rfl

private theorem particle_create_single (f:OneParticle) (n:ℕ) (x:symmetricPower n) :
    ActualFiniteModeFockIdentification.createFinite f (DFinsupp.single n x)=
      DFinsupp.single (n+1) (createDegree n f x) := by
  simp (config := {congrConsts := false}) only [ActualFiniteModeFockIdentification.createFinite,
    DFinsupp.lsum_single,LinearMap.comp_apply,DFinsupp.lsingle_apply]
  rfl

private theorem liftParticle_create_single (f:OneParticle) (n:ℕ) (x:symmetricPower n) :
    liftParticleFinite (ActualFiniteModeFockIdentification.createFinite f (DFinsupp.single n x))=
      createAFinite f (liftParticleFinite (DFinsupp.single n x)) := by
  let z0 : symmetricPower 0 := symVector (fun i:Fin 0 => Fin.elim0 i)
  let S : Sector (n+1) 0 →ₗ[ℂ] Core := DFinsupp.lsingle (R := ℂ) (M := Fiber) (n+1,0)
  have h1 := (congrArg liftParticleFinite (particle_create_single f n x)).trans
    (liftParticle_single (n+1) (createDegree n f x))
  have h2 := (congrArg (createAFinite f) (liftParticle_single n x)).trans
    (createAFinite_single n 0 f (HilbertTensor.tmul x z0))
  have h3 : createASector n 0 f (HilbertTensor.tmul x z0)=
      HilbertTensor.tmul (createDegree n f x) z0 :=
    (completed_map_tmul (createDegree n f) (ContinuousLinearMap.id ℂ (symmetricPower 0)) x z0).trans
      (congrArg (HilbertTensor.tmul (createDegree n f x)) (ContinuousLinearMap.id_apply z0))
  have h4 := congrArg S h3
  exact h1.trans (h4.symm.trans h2.symm)

private theorem liftParticle_create (f : OneParticle) (v : ActualFiniteModeFockIdentification.FiniteFock) :
    liftParticleFinite (ActualFiniteModeFockIdentification.createFinite f v)=
      createAFinite f (liftParticleFinite v) :=
  core_maps_equal (liftParticleFinite.comp (ActualFiniteModeFockIdentification.createFinite f))
    ((createAFinite f).comp liftParticleFinite) (liftParticle_create_single f) v

private theorem word_ofFn_creation {ι : Type*} (q : ι → OneParticle) (n : ℕ) (a : Fin n → ι) :
    word (List.ofFn (fun j => q (a j))) smoothVacuum=
      smoothFinite (liftParticleFinite (creationWord q n a)) := by
  induction n with
  | zero =>
    have he : (fun j:Fin 0 => q (a j))=(fun j:Fin 0 => Fin.elim0 j) := funext (fun j => Fin.elim0 j)
    change smoothVacuum=smoothFinite (liftParticleFinite (rawFiniteWord q 0 a))
    delta rawFiniteWord
    rw [he]
    rw [liftParticle_single]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change createA (q (a 0)) (word (List.ofFn (fun i : Fin n => q (a i.succ))) smoothVacuum)=_
    rw [ih,createA_core,← liftParticle_create]
    rfl

private theorem sourceCore_factor (e : Fin 4 → OneParticle) (N : ℕ)
    (b : ActualConnectedSourceReturn.Branch) :
    ActualConnectedSourceReturn.sourceCore e N b=
      (normalization (SourceModeFockIsometry.blockWord N N):ℂ) •
      liftParticleFinite (rawFiniteWord (ActualConnectedSourceReturn.branchModes e b)
        (N+N) (SourceModeFockIsometry.blockWord N N)) := by
  let q := ActualConnectedSourceReturn.branchModes e b
  let a := SourceModeFockIsometry.blockWord N N
  let z : symmetricPower (N+N) := symVector (fun j => q (a j))
  let z0 : symmetricPower 0 := symVector (fun i:Fin 0 => Fin.elim0 i)
  let S : Sector (N+N) 0 →ₗ[ℂ] Core := DFinsupp.lsingle (R := ℂ) (M := Fiber) (N+N,0)
  have hn : sourceNN q N=(normalization a:ℂ) • z := rfl
  have hm := map_smul ((HilbertTensor.tmul (E := symmetricPower (N+N)) (F := symmetricPower 0)).flip z0)
    (normalization a:ℂ) z
  have h1 := congrArg (fun v:symmetricPower (N+N) => S (HilbertTensor.tmul v z0)) hn
  have h2 := congrArg S hm
  have h3 := map_smul S (normalization a:ℂ) (HilbertTensor.tmul z z0)
  have h4 := congrArg (fun v:Core => (normalization a:ℂ) • v) (liftParticle_single (N+N) z).symm
  exact h1.trans (h2.trans (h3.trans h4))

private theorem word_creation_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → OneParticle) (n : ℕ) (a : Fin n → ι) :
    (word (List.ofFn (fun j => q (a j))) smoothVacuum : Fock)=
      (Real.sqrt (n.factorial:ℝ):ℂ) • finiteEmbedding (liftParticleFinite (rawFiniteWord q n a)) := by
  have h0 := congrArg (fun v:Smooth => (v:Fock)) (word_ofFn_creation q n a)
  have h1 := congrArg (fun v:ActualFiniteModeFockIdentification.FiniteFock => finiteEmbedding (liftParticleFinite v))
    (creation_word_factorial q n a)
  have h2 := congrArg finiteEmbedding
    (map_smul liftParticleFinite (Real.sqrt (n.factorial:ℝ):ℂ) (rawFiniteWord q n a))
  have h3 := map_smul finiteEmbedding (Real.sqrt (n.factorial:ℝ):ℂ)
    (liftParticleFinite (rawFiniteWord q n a))
  exact h0.trans (h1.trans (h2.trans h3))

/-- Exact source N/N normalization factor, fixed before exterior B varies. -/
def nnWordScale (N : ℕ) : ℝ := normalization (SourceModeFockIsometry.blockWord N N)/Real.sqrt ((N+N).factorial:ℝ)
def nnBudget (N : ℕ) : ℝ := normalization (SourceModeFockIsometry.blockWord N N)

theorem original_sourceFock_word (e : Fin 4 → OneParticle) (N : ℕ)
    (b : ActualConnectedSourceReturn.Branch) :
    ActualConnectedSourceReturn.sourceFock e N b=(nnWordScale N:ℂ) •
      (word (List.ofFn (fun j => ActualConnectedSourceReturn.branchModes e b
        (SourceModeFockIsometry.blockWord N N j))) smoothVacuum : Fock) := by
  let q := ActualConnectedSourceReturn.branchModes e b
  let a := SourceModeFockIsometry.blockWord N N
  let v : Fock := finiteEmbedding (liftParticleFinite (rawFiniteWord q (N+N) a))
  have hf : ActualConnectedSourceReturn.sourceFock e N b=(normalization a:ℂ) • v :=
    (congrArg finiteEmbedding (sourceCore_factor e N b)).trans
      (map_smul finiteEmbedding (normalization a:ℂ) (liftParticleFinite (rawFiniteWord q (N+N) a)))
  have hw := word_creation_factor q (N+N) a
  have hn : (Real.sqrt ((N+N).factorial:ℝ):ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos (N+N))).ne'
  have hc : (normalization a:ℂ)=(nnWordScale N:ℂ)*(Real.sqrt ((N+N).factorial:ℝ):ℂ) := by
    change (normalization a:ℂ)=((normalization a/Real.sqrt ((N+N).factorial:ℝ):ℝ):ℂ)*_
    rw [Complex.ofReal_div,div_mul_cancel₀ _ hn]
  calc
    _ = (normalization a:ℂ) • v := hf
    _ = (nnWordScale N:ℂ) • ((Real.sqrt ((N+N).factorial:ℝ):ℂ) • v) := by
      rw [smul_smul]
      exact congrArg (fun a:ℂ => a • v) hc
    _ = _ := congrArg (fun w:Fock => (nnWordScale N:ℂ) • w) hw.symm

/-- Original every-fixed-N>=1 particle preparation, unfiltered full L2 modes. -/
theorem original_sourceFock_global_bound (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1≤N) (b : ActualConnectedSourceReturn.Branch) :
    ‖noAnti (sourceEvolution hT hbar hhbar P (terminalPoint T hT)
      (ActualConnectedSourceReturn.sourceFock e N b))‖≤
      ‖vacuumOverlap hT hbar hhbar P‖*nnBudget N := by
  let fs := List.ofFn (fun j => ActualConnectedSourceReturn.branchModes e b
    (SourceModeFockIsometry.blockWord N N j))
  have hn (j : Fin (N+N)) : ‖ActualConnectedSourceReturn.branchModes e b
      (SourceModeFockIsometry.blockWord N N j)‖=1 := he.norm_eq_one _
  have hprod : (fs.map norm).prod=1 := by
    change ((List.ofFn (fun j => ActualConnectedSourceReturn.branchModes e b
      (SourceModeFockIsometry.blockWord N N j))).map norm).prod=1
    rw [List.map_ofFn]
    have heq : (fun j:Fin (N+N) => ‖ActualConnectedSourceReturn.branchModes e b
        (SourceModeFockIsometry.blockWord N N j)‖)=(fun _ => (1:ℝ)) := funext hn
    change (List.ofFn (fun j:Fin (N+N) => ‖ActualConnectedSourceReturn.branchModes e b
      (SourceModeFockIsometry.blockWord N N j)‖)).prod=1
    rw [heq,List.ofFn_const,List.prod_replicate,one_pow]
  have hlen : fs.length=N+N := List.length_ofFn
  have hscale : 0≤nnWordScale N := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr : Real.sqrt ((N+N).factorial:ℝ)≠0 := (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos (N+N))).ne'
  rw [original_sourceFock_word,map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hscale]
  calc
    _ ≤ nnWordScale N*(‖vacuumOverlap hT hbar hhbar P‖*Real.sqrt (fs.length.factorial:ℝ)*(fs.map norm).prod) :=
      mul_le_mul_of_nonneg_left (actual_global_word_bound hT hbar hhbar P fs) hscale
    _ = ‖vacuumOverlap hT hbar hhbar P‖*nnBudget N := by
      rw [hlen,hprod,mul_one]
      unfold nnWordScale nnBudget
      field_simp [hr] <;> ring

private theorem noAnti_bra (n : ℕ) (x : Sector n 0) (v : Fock) :
    inner ℂ (finiteEmbedding (DFinsupp.single (n,0) x)) (noAnti v)=
      inner ℂ (finiteEmbedding (DFinsupp.single (n,0) x)) v := by
  let bra := finiteEmbedding (DFinsupp.single (n,0) x)
  let L := (innerSL ℂ bra).comp noAnti
  let H := innerSL ℂ bra
  have hc (w:Core) : L (finiteEmbedding w)=H (finiteEmbedding w) := by
    have h1 := congrArg (fun v:Fock => inner ℂ bra v) (noAnti_core w)
    have h2 := ActualSourceWordReturn.Prepared.inner_single_embedding (n,0) x (finiteMultiplier noAntiMask w)
    have h3 := ActualSourceWordReturn.Prepared.inner_single_embedding (n,0) x w
    have h4 : inner ℂ x (finiteMultiplier noAntiMask w (n,0))=inner ℂ x (w (n,0)) := by
      simp (config := {congrConsts := false}) only [finiteMultiplier_apply,noAntiMask,if_true,one_smul]
    exact h1.trans (h2.trans (h4.trans h3.symm))
  exact dense_equal finiteEmbedding finiteEmbedding_denseRange L H hc v

/-- SAME original spin-tagged matched GLOBAL event, with the actual four
orthogonal tags and original N/N Gram normalization. g occurs ONCE. -/
theorem original_successfulSpin_bound (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e)
    (N : ℕ) (hN : 1≤N) (g : ℝ) :
    ‖ActualConnectedSourceReturn.successfulSpin hT hbar hhbar P e N g‖^2≤
      ‖vacuumOverlap hT hbar hhbar (ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g P)‖^2*(nnBudget N)^2 := by
  let Q := ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g P
  have hb (b : ActualConnectedSourceReturn.Branch) :
      ‖ActualConnectedSourceReturn.amplitude hT hbar hhbar P e N g b‖≤
        ‖vacuumOverlap hT hbar hhbar Q‖*nnBudget N := by
    let out := ActualConnectedSourceReturn.sourceFock e N b
    let state := sourceEvolution hT hbar hhbar Q (terminalPoint T hT) out
    have ha : ActualConnectedSourceReturn.amplitude hT hbar hhbar P e N g b=inner ℂ out state := rfl
    have hp : inner ℂ out (noAnti state)=inner ℂ out state :=
      noAnti_bra (N+N) (ActualConnectedSourceReturn.sourceSector e N b) state
    calc
      _ = ‖inner ℂ out (noAnti state)‖ := congrArg norm (ha.trans hp.symm)
      _ ≤ ‖out‖*‖noAnti state‖ := norm_inner_le_norm _ _
      _ ≤ 1*(‖vacuumOverlap hT hbar hhbar Q‖*nnBudget N) :=
        mul_le_mul (ActualConnectedSourceReturn.sourceFock_norm e he N b).le
          (original_sourceFock_global_bound hT hbar hhbar Q e he N hN b)
          (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  rw [ActualConnectedSourceReturn.successfulSpin_weight]
  unfold ActualConnectedSourceReturn.weight
  have h00 := sq_le_sq₀ (norm_nonneg _) (by unfold nnBudget normalization; positivity) |>.mpr (hb (0,0))
  have h11 := sq_le_sq₀ (norm_nonneg _) (by unfold nnBudget normalization; positivity) |>.mpr (hb (1,1))
  have h01 := sq_le_sq₀ (norm_nonneg _) (by unfold nnBudget normalization; positivity) |>.mpr (hb (0,1))
  have h10 := sq_le_sq₀ (norm_nonneg _) (by unfold nnBudget normalization; positivity) |>.mpr (hb (1,0))
  nlinarith

namespace PhysicalFree
open ActualPhysicalSourceKernel hiding OneParticle
open MeasureTheory

private def phaseSymbol (c mu t:ℝ) (k:Space) : ℂ := phase (-omega c mu k*t)
private theorem phaseSymbol_continuous (c mu t:ℝ) : Continuous (phaseSymbol c mu t) := by
  have hw : Continuous (fun k:Space => omega c mu k) := by unfold omega; fun_prop
  exact phase_continuous.comp (hw.neg.mul continuous_const)
private theorem phaseSymbol_bound (c mu t:ℝ) : ∀ᵐ k ∂momentumMeasure,‖phaseSymbol c mu t k‖≤1 :=
  Eventually.of_forall (fun k => (norm_phase (-omega c mu k*t)).le)
private def phaseOp (c mu t:ℝ) : OneParticle →L[ℂ] OneParticle :=
  ActualSourceOperatorHS.mulL2 momentumMeasure (phaseSymbol c mu t)
    (phaseSymbol_continuous c mu t).aestronglyMeasurable 1 (phaseSymbol_bound c mu t)
private def phaseVector (c mu t:ℝ) (f:OneParticle) : OneParticle := phaseOp c mu t f
private theorem phaseVector_ae (c mu t:ℝ) (f:OneParticle) :
    (phaseVector c mu t f : Space → ℂ)=ᵐ[momentumMeasure] fun k => phase (-omega c mu k*t)*f k :=
  ActualSourceOperatorHS.mulL2_ae momentumMeasure (phaseSymbol c mu t)
    (phaseSymbol_continuous c mu t).aestronglyMeasurable 1 (phaseSymbol_bound c mu t) f
private theorem phaseVector_add (c mu t:ℝ) (f g:OneParticle) :
    phaseVector c mu t (f+g)=phaseVector c mu t f+phaseVector c mu t g := map_add (phaseOp c mu t) f g
private theorem phaseVector_smul (c mu t:ℝ) (a:ℂ) (f:OneParticle) :
    phaseVector c mu t (a • f)=a • phaseVector c mu t f := map_smul (phaseOp c mu t) a f
private theorem phaseVector_inverse (c mu t : ℝ) (f : OneParticle) :
    phaseVector c mu (-t) (phaseVector c mu t f)=f := by
  apply Lp.ext
  filter_upwards [phaseVector_ae c mu (-t) (phaseVector c mu t f),phaseVector_ae c mu t f] with k h1 h2
  rw [h1,h2,← mul_assoc]
  have hp : phase (-omega c mu k*(-t))*phase (-omega c mu k*t)=1 := by
    unfold phase
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 1 <;> push_cast <;> ring
  rw [hp,one_mul]
private theorem phaseVector_norm (c mu t : ℝ) (f : OneParticle) : ‖phaseVector c mu t f‖=‖f‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [phaseVector_ae c mu t f] with k hk
  rw [hk,norm_mul,norm_phase,one_mul]

/-- Literal full-dispersion FREE one-particle evolution, with minus phase,
no UV filter and no free-energy domain requirement on the input. -/
def oneParticle (c mu t : ℝ) : OneParticle ≃ₗᵢ[ℂ] OneParticle where
  toFun := phaseVector c mu t
  invFun := phaseVector c mu (-t)
  left_inv := phaseVector_inverse c mu t
  right_inv := by intro f; simpa (config := {congrConsts := false}) only [neg_neg] using phaseVector_inverse c mu (-t) f
  map_add' := phaseVector_add c mu t
  map_smul' := phaseVector_smul c mu t
  norm_map' := phaseVector_norm c mu t

/-- Completion of an independently specified RAW tensor unitary. This is used
only for the required physical free-sector adapter, with actual momentum L2. -/
private def completeUnitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : E ≃ₗᵢ[ℂ] E) : Completion E ≃ₗᵢ[ℂ] Completion E := by
  let F := U.toContinuousLinearEquiv.toContinuousLinearMap.completion
  let G := U.symm.toContinuousLinearEquiv.toContinuousLinearMap.completion
  have hl (v : Completion E) : G (F v)=v := by
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih v => simp (config := {congrConsts := false}) [F,G]
  have hr (v : Completion E) : F (G v)=v := by
    induction v using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih v => simp (config := {congrConsts := false}) [F,G]
  have hi (v w : Completion E) : inner ℂ (F v) (F w)=inner ℂ v w := by
    induction v,w using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v w => simpa (config := {congrConsts := false}) only [F,ContinuousLinearMap.completion_apply_coe,Completion.inner_coe] using U.inner_map_map v w
  exact LinearEquiv.isometryOfInner
    { toLinearMap := F.toLinearMap,invFun := G,left_inv := hl,right_inv := hr } hi

private theorem completeUnitary_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U:E ≃ₗᵢ[ℂ] E) (x:E) : completeUnitary U (x:Completion E)=(U x:Completion E) := by
  change U.toContinuousLinearEquiv.toContinuousLinearMap.completion (x:Completion E)=_
  exact ContinuousLinearMap.completion_apply_coe _ x

private theorem raw_unitary_tmul {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U:E ≃ₗᵢ[ℂ] G) (V:F ≃ₗᵢ[ℂ] H) (x:E) (y:F) :
    TensorProduct.congrIsometry U V (x ⊗ₜ[ℂ] y)=U x ⊗ₜ[ℂ] V y :=
  TensorProduct.congr_tmul U.toLinearEquiv V.toLinearEquiv x y

private def rawTensorUnitary (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) :
    (n : ℕ) → Power n ≃ₗᵢ[ℂ] Power n :=
  @Nat.rec (fun n => Power n ≃ₗᵢ[ℂ] Power n)
    (LinearIsometryEquiv.refl ℂ ℂ)
    (fun _ previous => TensorProduct.congrIsometry U previous)
private theorem rawTensorUnitary_pure (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (n : ℕ) (f : Fin n → OneParticle) : rawTensorUnitary U n (pure n f)=pure n (fun j => U (f j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.congrIsometry U (rawTensorUnitary U n)
      (f 0 ⊗ₜ[ℂ] pure n (fun i => f i.succ))=
        U (f 0) ⊗ₜ[ℂ] pure n (fun i => U (f i.succ))
    exact (raw_unitary_tmul U (rawTensorUnitary U n) (f 0) (pure n (fun i => f i.succ))).trans
      (congrArg (fun y:Power n => U (f 0) ⊗ₜ[ℂ] y) (ih (fun i => f i.succ)))
private def completedTensorUnitary (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (n : ℕ) := completeUnitary (rawTensorUnitary U n)
private theorem completed_symmetric (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (n : ℕ) (f : Fin n → OneParticle) :
    completedTensorUnitary U n (symTensor n f)=symTensor n (fun j => U (f j)) := by
  simp (config := {congrConsts := false}) only [completedTensorUnitary,symTensor,map_smul,map_sum,
    completePure,completeUnitary_coe,rawTensorUnitary_pure]
private theorem preserves_symmetric (n : ℕ)
    (V : CompletedPower n ≃ₗᵢ[ℂ] CompletedPower n)
    (hV : ∀ f : Fin n → OneParticle,V (symTensor n f)∈symmetricPower n)
    (v : symmetricPower n) : V v∈symmetricPower n := by
  let S := (symmetricPower n).comap V.toLinearMap
  have hs : Submodule.span ℂ (Set.range (symTensor n))≤S := by
    apply Submodule.span_le.mpr
    rintro y ⟨f,rfl⟩
    exact hV f
  have hc : IsClosed (S : Set (CompletedPower n)) := (Submodule.isClosed_topologicalClosure _).preimage V.continuous
  exact (Submodule.topologicalClosure_minimal _ hs hc) v.property
private def symmetricUnitary (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (n : ℕ) :
    symmetricPower n ≃ₗᵢ[ℂ] symmetricPower n where
  toFun v := ⟨completedTensorUnitary U n v,preserves_symmetric n _
    (fun f => by rw [completed_symmetric]; exact symTensor_mem _ _) v⟩
  invFun v := ⟨(completedTensorUnitary U n).symm v,preserves_symmetric n _ (fun f => by
    have he : (completedTensorUnitary U n).symm (symTensor n f)=symTensor n (fun j => U.symm (f j)) := by
      apply (completedTensorUnitary U n).injective
      rw [LinearIsometryEquiv.apply_symm_apply,completed_symmetric]
      simp (config := {congrConsts := false}) only [LinearIsometryEquiv.apply_symm_apply]
    rw [he]; exact symTensor_mem _ _) v⟩
  left_inv v := by apply Subtype.ext; exact (completedTensorUnitary U n).symm_apply_apply v
  right_inv v := by apply Subtype.ext; exact (completedTensorUnitary U n).apply_symm_apply v
  map_add' v w := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a v := by apply Subtype.ext; exact map_smul _ _ _
  norm_map' v := (completedTensorUnitary U n).norm_map v

private def sectorUnitary (U : OneParticle ≃ₗᵢ[ℂ] OneParticle) (p : Index) : Fiber p ≃ₗᵢ[ℂ] Fiber p :=
  completeUnitary (TensorProduct.congrIsometry (symmetricUnitary U p.1) (symmetricUnitary U p.2))

private def hilbertSumMap {ι:Type*} {E:ι → Type*}
    [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℂ (E i)]
    (V:∀ i,E i ≃ₗᵢ[ℂ] E i) (v:lp E 2) : lp E 2 :=
  ⟨fun i => V i (v i),by
    change Memℓp (fun i => V i (v i)) 2
    rw [memℓp_gen_iff (by norm_num : 0<(2:ENNReal).toReal)]
    simpa (config := {congrConsts := false}) only [LinearIsometryEquiv.norm_map] using
      (memℓp_gen_iff (by norm_num : 0<(2:ENNReal).toReal)).mp (lp.memℓp v)⟩

private def hilbertSumUnitary {ι:Type*} {E:ι → Type*}
    [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℂ (E i)]
    (V:∀ i,E i ≃ₗᵢ[ℂ] E i) : lp E 2 ≃ₗᵢ[ℂ] lp E 2 where
  toFun := hilbertSumMap V
  invFun := hilbertSumMap (fun i => (V i).symm)
  left_inv v := by apply lp.ext; funext i; exact (V i).symm_apply_apply (v i)
  right_inv v := by apply lp.ext; funext i; exact (V i).apply_symm_apply (v i)
  map_add' v w := by apply lp.ext; funext i; exact map_add (V i) (v i) (w i)
  map_smul' a v := by apply lp.ext; funext i; exact map_smul (V i) a (v i)
  norm_map' v := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ENNReal).toReal),lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ENNReal).toReal)]
    change (∑' i, ‖V i (v i)‖^(2:ENNReal).toReal)^(1/(2:ENNReal).toReal)=
      (∑' i, ‖v i‖^(2:ENNReal).toReal)^(1/(2:ENNReal).toReal)
    exact congrArg (fun s:ℝ => s^(1/(2:ENNReal).toReal))
      (tsum_congr (fun i => congrArg (fun a:ℝ => a^(2:ENNReal).toReal) ((V i).norm_map (v i))))

private def sectorHilbertUnitary (U:OneParticle ≃ₗᵢ[ℂ] OneParticle) : SectorHilbert ≃ₗᵢ[ℂ] SectorHilbert :=
  hilbertSumUnitary (sectorUnitary U)

private theorem hilbertSumUnitary_single {ι:Type*} {E:ι → Type*}
    [DecidableEq ι] [∀ i,NormedAddCommGroup (E i)] [∀ i,NormedSpace ℂ (E i)]
    (V:∀ i,E i ≃ₗᵢ[ℂ] E i) (q:ι) (x:E q) :
    hilbertSumUnitary V (lp.single 2 q x)=lp.single 2 q (V q x) := by
  apply lp.ext
  funext i
  change V i ((lp.single 2 q x) i)=(lp.single 2 q (V q x)) i
  by_cases h:q=i
  · subst i
    simp (config := {congrConsts := false}) only [lp.single_apply,Pi.single_eq_same]
  · simp (config := {congrConsts := false}) [lp.single_apply,h,Ne.symm h,map_zero]

/-- Actual completed charged-Fock free unitary. It is constructed on FULL
physical Hilbert sectors, not on a finite-modal preparation subspace. -/
def full (c mu t : ℝ) : Fock ≃ₗᵢ[ℂ] Fock :=
  sectorsToFock.symm.trans ((sectorHilbertUnitary (oneParticle c mu t)).trans sectorsToFock)

private theorem component_value (p:Index) (v:Fock) :
    component p v=(sectorsToFock.symm v) p := rfl

private theorem full_component (c mu t : ℝ) (p : Index) (v : Fock) :
    component p (full c mu t v)=sectorUnitary (oneParticle c mu t) p (component p v) := by
  rw [component_value,component_value]
  change (sectorsToFock.symm (sectorsToFock
    (sectorHilbertUnitary (oneParticle c mu t) (sectorsToFock.symm v)))) p=_
  rw [sectorsToFock.symm_apply_apply]
  rfl

private theorem full_inclusion (c mu t:ℝ) (p:Index) (x:Fiber p) :
    full c mu t (sectorInclusion p.1 p.2 x)=
      sectorInclusion p.1 p.2 (sectorUnitary (oneParticle c mu t) p x) := by
  rw [← sectorsToFock_single p x]
  change sectorsToFock (sectorHilbertUnitary (oneParticle c mu t)
    (sectorsToFock.symm (sectorsToFock (lp.single 2 p x))))=_
  rw [sectorsToFock.symm_apply_apply]
  exact (congrArg sectorsToFock (hilbertSumUnitary_single
    (sectorUnitary (oneParticle c mu t)) p x)).trans
    (sectorsToFock_single p (sectorUnitary (oneParticle c mu t) p x))

/-- Free Fock evolution preserves the ORIGINAL GLOBAL event, exactly. -/
theorem noAnti_commute (c mu t : ℝ) (v : Fock) : noAnti (full c mu t v)=full c mu t (noAnti v) := by
  apply component_ext
  intro p
  change component p (diagonal noAntiMask (full c mu t v))=
    component p (full c mu t (diagonal noAntiMask v))
  rw [component_diagonal noAntiMask 1 (by norm_num) noAntiMask_bound,full_component,
    full_component,component_diagonal noAntiMask 1 (by norm_num) noAntiMask_bound,map_smul]

/-- Exact total-forward GLOBAL probability adapter, no sharp-packet energy
expectation or free-energy-domain premise. -/
theorem noAnti_norm (c mu t : ℝ) (v : Fock) : ‖noAnti (full c mu t v)‖=‖noAnti v‖ := by
  rw [noAnti_commute,(full c mu t).norm_map]

/-- Literal moving-bra cancellation for the actual full physical free unitary. -/
theorem moving_bra (c mu t : ℝ) (out v : Fock) :
    inner ℂ (full c mu t out) (full c mu t v)=inner ℂ out v := (full c mu t).inner_map_map out v

private theorem symmetric_normalized (U : OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (q : Fin 2 → OneParticle) (n : ℕ) (a : Fin n → Fin 2) :
    symmetricUnitary U n ⟨normalizedWord q n a,normalized_word_mem q n a⟩=
      ⟨normalizedWord (fun r => U (q r)) n a,normalized_word_mem _ _ _⟩ := by
  apply Subtype.ext
  change completedTensorUnitary U n (normalizedWord q n a)=_
  simp (config := {congrConsts := false}) only [normalizedWord,map_smul,completed_symmetric]

private theorem symmetric_vacuum (U:OneParticle ≃ₗᵢ[ℂ] OneParticle) :
    symmetricUnitary U 0 ActualConnectedSourceReturn.vacuum0=ActualConnectedSourceReturn.vacuum0 := by
  apply Subtype.ext
  change completedTensorUnitary U 0 (symTensor 0 (fun j => Fin.elim0 j))=_
  rw [completed_symmetric]
  have he : (fun j:Fin 0 => U (Fin.elim0 j))=(fun j:Fin 0 => Fin.elim0 j) :=
    funext (fun j => Fin.elim0 j)
  rw [he]
  rfl

private theorem completed_unitary_tmul {E F:Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (U:E ≃ₗᵢ[ℂ] E) (V:F ≃ₗᵢ[ℂ] F) (x:E) (y:F) :
    completeUnitary (TensorProduct.congrIsometry U V) (HilbertTensor.tmul x y)=
      HilbertTensor.tmul (U x) (V y) :=
  (completeUnitary_coe (TensorProduct.congrIsometry U V) (x ⊗ₜ[ℂ] y)).trans
    (congrArg (fun z:E ⊗[ℂ] F => (z:Completion (E ⊗[ℂ] F))) (raw_unitary_tmul U V x y))

private theorem sector_source (U:OneParticle ≃ₗᵢ[ℂ] OneParticle)
    (e:Fin 4 → OneParticle) (N:ℕ) (b:ActualConnectedSourceReturn.Branch) :
    sectorUnitary U (N+N,0) (ActualConnectedSourceReturn.sourceSector e N b)=
      ActualConnectedSourceReturn.sourceSector (fun i => U (e i)) N b := by
  have hn : symmetricUnitary U (N+N) (sourceNN (ActualConnectedSourceReturn.branchModes e b) N)=
      sourceNN (fun r => U (ActualConnectedSourceReturn.branchModes e b r)) N :=
    symmetric_normalized U (ActualConnectedSourceReturn.branchModes e b) (N+N)
      (SourceModeFockIsometry.blockWord N N)
  have ht := completed_unitary_tmul (symmetricUnitary U (N+N)) (symmetricUnitary U 0)
    (sourceNN (ActualConnectedSourceReturn.branchModes e b) N) ActualConnectedSourceReturn.vacuum0
  exact ht.trans (congrArg₂ (fun x:symmetricPower (N+N) => fun y:symmetricPower 0 =>
    HilbertTensor.tmul x y) hn (symmetric_vacuum U))

private theorem sourceFock_inclusion (e:Fin 4 → OneParticle) (N:ℕ)
    (b:ActualConnectedSourceReturn.Branch) :
    ActualConnectedSourceReturn.sourceFock e N b=
      sectorInclusion (N+N) 0 (ActualConnectedSourceReturn.sourceSector e N b) :=
  finiteEmbedding_single (N+N,0) (ActualConnectedSourceReturn.sourceSector e N b)

theorem full_original_preparation (c mu t : ℝ) (e : Fin 4 → OneParticle) (N : ℕ)
    (b : ActualConnectedSourceReturn.Branch) :
    full c mu t (ActualConnectedSourceReturn.sourceFock e N b)=
      ActualConnectedSourceReturn.sourceFock (fun i => oneParticle c mu t (e i)) N b := by
  exact (congrArg (full c mu t) (sourceFock_inclusion e N b)).trans
    ((full_inclusion c mu t (N+N,0) (ActualConnectedSourceReturn.sourceSector e N b)).trans
      ((congrArg (sectorInclusion (N+N) 0) (sector_source (oneParticle c mu t) e N b)).trans
        (sourceFock_inclusion (fun i => oneParticle c mu t (e i)) N b).symm))
end PhysicalFree

/-- Literal full-free-forward, moving-bra selected spin vector. This is the
original matched GLOBAL readout after composing the actual interaction U. -/
def totalSuccessfulSpin (c mu : ℝ) (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) : ActualConnectedSourceReturn.Spin :=
  WithLp.toLp 2 (fun b => (inner ℂ
    (PhysicalFree.full c mu T (ActualConnectedSourceReturn.sourceFock e N b))
    (PhysicalFree.full c mu T (sourceEvolution hT hbar hhbar
      (ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g P) (terminalPoint T hT)
      (ActualConnectedSourceReturn.sourceFock e N b))))/2)

theorem totalSuccessfulSpin_eq (c mu : ℝ) (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (e : Fin 4 → OneParticle) (N : ℕ) (g : ℝ) :
    totalSuccessfulSpin c mu hT hbar hhbar P e N g=
      ActualConnectedSourceReturn.successfulSpin hT hbar hhbar P e N g := by
  ext b
  rw [ActualConnectedSourceReturn.successfulSpin_apply]
  change (inner ℂ (PhysicalFree.full c mu T _) (PhysicalFree.full c mu T _))/2=_
  rw [PhysicalFree.moving_bra]
  rfl

/-- Exact actual total-forward GLOBAL norm bound, with sharp/full L2 inputs. -/
theorem total_global_word_bound (c mu : ℝ) (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar)
    (P : Coefficients T) (fs : List OneParticle) :
    ‖noAnti (PhysicalFree.full c mu T (sourceEvolution hT hbar hhbar P (terminalPoint T hT)
      (word fs smoothVacuum)))‖≤
      ‖vacuumOverlap hT hbar hhbar P‖*Real.sqrt (fs.length.factorial:ℝ)*(fs.map norm).prod := by
  rw [PhysicalFree.noAnti_norm]
  exact actual_global_word_bound hT hbar hhbar P fs

/-- Analytic premises are ONLY the actual block tensor and its growth, plus
the independently earned uniform alpha bound. No c or Born limit is a premise. -/
theorem actual_vacuumOverlap_tendsto_zero {ι : Type*} {l : Filter ι}
    (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : ι → Coefficients T)
    (Gamma : ι → PairTensor) (hGamma : ∀ i,gamma hT hbar (P i)=pairBlock (Gamma i))
    (M : ℝ) (hM : 0≤M) (hAlpha : ∀ i,‖alpha hT hbar (P i)‖≤M)
    (hGrowth : Tendsto (fun i => ‖Gamma i‖) l atTop) :
    Tendsto (fun i => vacuumOverlap hT hbar hhbar (P i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_atTop.1 hGrowth) (M/ε+1)] with i hi
  have hb := (actual_vacuumOverlap_budget hT hbar hhbar (P i) (Gamma i) (hGamma i)).trans (hAlpha i)
  have hpos : 0<‖Gamma i‖ := by have := div_nonneg hM hε.le; linarith
  have hlarge : M<ε*‖Gamma i‖ := by
    have hmul := mul_le_mul_of_nonneg_left hi hε.le
    have he : ε*(M/ε+1)=M+ε := by field_simp
    rw [he] at hmul
    linarith
  have hc : ‖vacuumOverlap hT hbar hhbar (P i)‖<ε := by nlinarith
  simpa (config := {congrConsts := false}) only [dist_zero_right] using hc

/-- Same exact GLOBAL selected Born success tends to zero for EVERY fixed
original N/N preparation, after exact sharp/profile normalization and tags. -/
theorem original_success_tendsto_zero {ι : Type*} {l : Filter ι}
    (hT : 0≤T) (hbar : ℝ) (hhbar : 0<hbar) (P : ι → Coefficients T)
    (g : ℝ) (Gamma : ι → PairTensor)
    (hGamma : ∀ i,gamma hT hbar
      (ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g (P i))=pairBlock (Gamma i))
    (M : ℝ) (hM : 0≤M) (hAlpha : ∀ i,‖alpha hT hbar
      (ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g (P i))‖≤M)
    (hGrowth : Tendsto (fun i => ‖Gamma i‖) l atTop)
    (e : Fin 4 → OneParticle) (he : Orthonormal ℂ e) (N : ℕ) (hN : 1≤N) :
    Tendsto (fun i => ‖ActualConnectedSourceReturn.successfulSpin hT hbar hhbar (P i) e N g‖^2) l (𝓝 0) := by
  have hc := actual_vacuumOverlap_tendsto_zero hT hbar hhbar
    (fun i => ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g (P i))
    Gamma hGamma M hM hAlpha hGrowth
  have hu := (hc.norm.pow 2).mul_const ((nnBudget N)^2)
  simp (config := {congrConsts := false}) only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul] at hu
  exact squeeze_zero (fun i => sq_nonneg _) (fun i => original_successfulSpin_bound hT hbar hhbar (P i) e he N hN g) hu

/-- Literal original fixed-source family, not a local/dressed/filtered event.
All regulator-family clauses are retained; no derivative of eta is required. -/
def originalPhi1 {ι : Type*} (c R : ℝ) (centers : Fin 4 → ActualPhysicalSourceKernel.Space)
    (eta : ι → ActualPhysicalSourceKernel.Space → ℝ) (i : ι) (x : ActualPhysicalSourceKernel.Space) : ℝ :=
  c^2*eta i x*FiniteTimeScalarAdapter.Source.potential R 1 R centers x

/-- Direct physical sharp-packet endpoint under actual Gamma applicability
and the two analytic estimates ROOT earns. Coefficients use Phi1 and g exactly once, free omega
matches the full-free adapter and all four preparation modes are unfiltered. -/
theorem original_sphere_sharp_GLOBAL_exterior_return {ι : Type*} {l : Filter ι}
    {c mu Lambda R T : ℝ} (hc : 0<c) (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (hR : 0<R) (hT : 0<T) (hbar : ℝ) (hhbar : 0<hbar) (g : ℝ) (hg : g≠0)
    (centers : Fin 4 → ActualPhysicalSourceKernel.Space)
    (hsep : ∀ a b : Fin 4,a≠b → 2*R<dist (centers a) (centers b))
    (B : ι → ℝ) (hB : ∀ i,0<B i) (hBlim : Tendsto B l atTop)
    (eta : ι → ActualPhysicalSourceKernel.Space → ℝ)
    (hEta : ∀ i x,0≤eta i x ∧ eta i x≤1)
    (hOne : ∀ i x,‖x‖≤B i → eta i x=1)
    (hZero : ∀ i x,2*B i≤‖x‖ → eta i x=0)
    (hPhi : ∀ i,MeasureTheory.Integrable (originalPhi1 c R centers eta i))
    (chi : ActualPhysicalSourceKernel.Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k,0≤chi k ∧ chi k≤1)
    (Gamma : ι → PairTensor) (M : ℝ) (hM : 0≤M)
    (hGamma : ∀ i,
      let P := ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar (originalPhi1 c R centers eta i) (hPhi i)
      gamma hT.le hbar (ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g P)=pairBlock (Gamma i))
    (hAlpha : ∀ i,
      let P := ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar (originalPhi1 c R centers eta i) (hPhi i)
      ‖alpha hT.le hbar (ActualSourceSecondTaylorExpansion.Homogeneity.scaleCoefficients g P)‖≤M)
    (hGrowth : Tendsto (fun i => ‖Gamma i‖) l atTop) (N : ℕ) (hN : 1≤N) :
    Tendsto (fun i =>
      let P := ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
        hmu hLambda chi hchi hchi01 hbar (originalPhi1 c R centers eta i) (hPhi i)
      ‖totalSuccessfulSpin c mu hT.le hbar hhbar P (ActualPhysicalFourierState.sourcePacketModes R centers) N g‖^2)
      l (𝓝 0) := by
  simp (config := {congrConsts := false}) only [totalSuccessfulSpin_eq]
  exact original_success_tendsto_zero hT.le hbar hhbar
    (fun i => ActualConnectedSourceReturn.actualSourceCoefficients (c := c) (T := T)
      hmu hLambda chi hchi hchi01 hbar (originalPhi1 c R centers eta i) (hPhi i))
    g Gamma hGamma M hM hAlpha hGrowth
    (ActualPhysicalFourierState.sourcePacketModes R centers)
    (ActualPhysicalFourierState.source_packet_modes_orthonormal centers hR hsep) N hN

end SixBirdsQGGR.Literature.ActualGlobalEventReturn
end
