import SixBirdsQGGR.Literature.ActualFiniteOrderSourceReturn


/-! P6416 homogeneity appendix SOURCE ONLY / ROOT alone compiles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped TensorProduct InnerProductSpace Topology
open UniformSpace
namespace SixBirdsQGGR.Literature.ActualSourceSecondTaylorExpansion.Homogeneity
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors PhysicalOccupationDomains
open PhysicalOccupationGenerators BoundedVolterraEvolution
open ActualCutoffEvolutionMoments ActualOccupationEvolutionLimit
local instance homFockNormed : NormedAddCommGroup Fock := limitFockNormed
local instance homFockSeminormed : SeminormedAddCommGroup Fock := limitFockSeminormed
local instance homFockAddGroup : AddCommGroup Fock := limitFockAddGroup
local instance homFockAddMonoid : AddCommMonoid Fock := limitFockAddMonoid
local instance homFockInner : InnerProductSpace ℂ Fock := limitFockInner
local instance homFockComplex : NormedSpace ℂ Fock := limitFockComplex
local instance homFockModule : Module ℂ Fock := limitFockModule
local instance homFockReal : NormedSpace ℝ Fock := limitFockReal
local instance homFockRealModule : Module ℝ Fock := limitFockRealModule
local instance homCoreModule : Module ℂ Core := domainCoreModule
local instance homPairComplex : NormedSpace ℂ PairTensor := limitPairComplex
local instance homPairModule : Module ℂ PairTensor := limitPairModule
local instance homSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance homSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance homCompletedNormed (n : ℕ) : NormedAddCommGroup (CompletedPower n) := inferInstance
local instance homCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance homSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := domainSectorInner n m
local instance homSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := domainSectorComplex n m
local instance homSectorModule (n m : ℕ) : Module ℂ (Sector n m) := domainSectorModule n m
local instance homFiberModule (p : Index) : Module ℂ (Fiber p) := domainSectorModule p.1 p.2
local instance homCoreEndoModule : Module ℂ (Core →ₗ[ℂ] Core) := inferInstance
local instance homOneOpComplex : NormedSpace ℂ OneOp := inferInstance
local instance homOneOpModule : Module ℂ OneOp := homOneOpComplex.toModule
local instance homEndoComplex : NormedSpace ℂ (Fock →L[ℂ] Fock) := inferInstance
local instance homEndoModule : Module ℂ (Fock →L[ℂ] Fock) := homEndoComplex.toModule

section Tensor
variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
theorem tensorMap_smul_left (c : ℂ) (A : E →L[ℂ] E') (B : F →L[ℂ] F') :
    HilbertTensor.map (c • A) B = c • HilbertTensor.map A B := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [Completion.coe_zero, map_zero, smul_zero, ContinuousLinearMap.smul_apply]
    | add x y hx hy => simp [Completion.coe_add, hx, hy, smul_add]
    | tmul x y => simp [HilbertTensor.map_coe, ← TensorProduct.smul_tmul', Completion.coe_smul]
theorem tensorMap_smul_right (c : ℂ) (A : E →L[ℂ] E') (B : F →L[ℂ] F') :
    HilbertTensor.map A (c • B) = c • HilbertTensor.map A B := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [Completion.coe_zero, map_zero, smul_zero, ContinuousLinearMap.smul_apply]
    | add x y hx hy => simp [Completion.coe_add, hx, hy, smul_add]
    | tmul x y => simp [HilbertTensor.map_coe, TensorProduct.tmul_smul, Completion.coe_smul]
end Tensor

private theorem rawOneBody_succ_value (A : OneOp) (n : ℕ) :
    rawOneBody A (n+1) = (powerStep n).toLinearIsometry.toContinuousLinearMap.comp
      ((HilbertTensor.map A (ContinuousLinearMap.id ℂ (CompletedPower n)) +
        HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle) (rawOneBody A n)).comp
          (powerStep n).symm.toLinearIsometry.toContinuousLinearMap) := rfl

set_option maxHeartbeats 800000 in
theorem rawOneBody_smul (c : ℂ) (A : OneOp) (n : ℕ) :
    rawOneBody (c • A) n = c • rawOneBody A n := by
  induction n with
  | zero =>
    change (0 : CompletedPower 0 →L[ℂ] CompletedPower 0) = c • 0
    simp only [smul_zero]
  | succ n ih =>
    rw [rawOneBody_succ_value (c • A) n, rawOneBody_succ_value A n]
    ext x
    simp only [tensorMap_smul_left, ih, tensorMap_smul_right,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, map_add, map_smul, smul_add]

theorem oneBodyDegree_smul (c : ℂ) (A : OneOp) (n : ℕ) :
    oneBodyDegree n (c • A) = c • oneBodyDegree n A := by
  ext x
  delta oneBodyDegree
  simp only [rawOneBody_smul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, map_smul]

theorem oneBodyA_smul (c : ℂ) (A : OneOp) (n m : ℕ) :
    oneBodyA n m (c • A) = c • oneBodyA n m A := by
  delta oneBodyA
  rw [oneBodyDegree_smul, tensorMap_smul_left]

theorem oneBodyB_smul (c : ℂ) (B : OneOp) (n m : ℕ) :
    oneBodyB n m (c • B) = c • oneBodyB n m B := by
  delta oneBodyB
  rw [oneBodyDegree_smul, tensorMap_smul_right]

/-- The pair creator is complex linear, while its actual adjoint is conjugate linear. -/
theorem pairCreate_smul (c : ℂ) (C : PairTensor) (n m : ℕ) :
    pairCreate n m (c • C) = c • pairCreate n m C :=
  (pairCreateFamily n m).map_smul c C

private theorem adjoint_real_smul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (g : ℝ) (A : E →L[ℂ] F) :
    ContinuousLinearMap.adjoint ((g : ℂ) • A) =
      (g : ℂ) • ContinuousLinearMap.adjoint A := by
  have hs : starRingEnd ℂ (g : ℂ) = (g : ℂ) := Complex.conj_ofReal g
  have h := map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F := F))
    (g : ℂ) A
  exact h.trans (congrArg (fun c : ℂ => c • ContinuousLinearMap.adjoint A) hs)

set_option maxHeartbeats 800000 in
theorem pairAnnihilateSucc_real_smul (g : ℝ) (C : PairTensor) (n m : ℕ) :
    pairAnnihilateSucc n m ((g : ℂ) • C) = (g : ℂ) • pairAnnihilateSucc n m C := by
  delta pairAnnihilateSucc
  rw [pairCreate_smul]
  exact adjoint_real_smul (E := Sector n m) (F := Sector (n+1) (m+1)) g
    (pairCreate n m C)

set_option maxHeartbeats 800000 in
theorem oneBodyAFinite_smul (c : ℂ) (A : OneOp) :
    oneBodyAFinite (c • A) = c • oneBodyAFinite A := by
  apply DFinsupp.lhom_ext'
  intro p
  apply LinearMap.ext
  intro x
  simp only [oneBodyAFinite, DFinsupp.lsingle_apply, DFinsupp.lsum_single,
    LinearMap.comp_apply, oneBodyA_smul, ContinuousLinearMap.smul_apply,
    LinearMap.smul_apply, map_smul]
  change (DFinsupp.single p ((c • oneBodyA p.1 p.2 A) x) : Core) =
    c • (DFinsupp.single p (oneBodyA p.1 p.2 A x) : Core)
  rw [ContinuousLinearMap.smul_apply]
  exact DFinsupp.single_smul (β := Fiber) (i := p) c (oneBodyA p.1 p.2 A x)

set_option maxHeartbeats 800000 in
theorem oneBodyBFinite_smul (c : ℂ) (B : OneOp) :
    oneBodyBFinite (c • B) = c • oneBodyBFinite B := by
  apply DFinsupp.lhom_ext'
  intro p
  apply LinearMap.ext
  intro x
  simp only [oneBodyBFinite, DFinsupp.lsingle_apply, DFinsupp.lsum_single,
    LinearMap.comp_apply, oneBodyB_smul, ContinuousLinearMap.smul_apply,
    LinearMap.smul_apply, map_smul]
  change (DFinsupp.single p ((c • oneBodyB p.1 p.2 B) x) : Core) =
    c • (DFinsupp.single p (oneBodyB p.1 p.2 B x) : Core)
  rw [ContinuousLinearMap.smul_apply]
  exact DFinsupp.single_smul (β := Fiber) (i := p) c (oneBodyB p.1 p.2 B x)

set_option maxHeartbeats 800000 in
theorem pairPlusFinite_smul (c : ℂ) (C : PairTensor) :
    pairPlusFinite (c • C) = c • pairPlusFinite C := by
  apply DFinsupp.lhom_ext'
  intro p
  apply LinearMap.ext
  intro x
  simp only [pairPlusFinite, DFinsupp.lsingle_apply, DFinsupp.lsum_single,
    LinearMap.comp_apply, pairCreate_smul, ContinuousLinearMap.smul_apply,
    LinearMap.smul_apply, map_smul]
  change (DFinsupp.single (p.1+1,p.2+1) ((c • pairCreate p.1 p.2 C) x) : Core) =
    c • (DFinsupp.single (p.1+1,p.2+1) (pairCreate p.1 p.2 C x) : Core)
  rw [ContinuousLinearMap.smul_apply]
  exact DFinsupp.single_smul (β := Fiber) (i := (p.1+1,p.2+1)) c (pairCreate p.1 p.2 C x)

set_option maxHeartbeats 800000 in
theorem pairMinusFinite_real_smul (g : ℝ) (C : PairTensor) :
    pairMinusFinite ((g : ℂ) • C) = (g : ℂ) • pairMinusFinite C := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  simp only [pairMinusFinite, LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.lsum_single, LinearMap.smul_apply]
  cases n with
  | zero =>
    change (0 : Core) = (g : ℂ) • 0
    simp only [smul_zero]
  | succ n =>
    cases m with
    | zero =>
      change (0 : Core) = (g : ℂ) • 0
      simp only [smul_zero]
    | succ m =>
      change (DFinsupp.single (n,m)
        (pairAnnihilateSucc n m ((g : ℂ) • C) x) : Core) =
          (g : ℂ) • (DFinsupp.single (n,m) (pairAnnihilateSucc n m C x) : Core)
      rw [pairAnnihilateSucc_real_smul, ContinuousLinearMap.smul_apply]
      exact (DFinsupp.lsingle (n,m)).map_smul (g : ℂ) _

set_option maxHeartbeats 800000 in
/-- All four physical coefficients scale once; real g is essential for annihilation. -/
theorem hFinite_real_smul (g nu : ℝ) (A B : OneOp) (C : PairTensor) :
    hFinite (g*nu) ((g : ℂ) • A) ((g : ℂ) • B) ((g : ℂ) • C) =
      (g : ℂ) • hFinite nu A B C := by
  ext v
  simp only [hFinite, oneBodyAFinite_smul, oneBodyBFinite_smul,
    pairPlusFinite_smul, pairMinusFinite_real_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Complex.ofReal_mul,
    smul_smul, smul_add]

/-- Actual bounded H_L homogeneity, proved on the independently dense core. -/
theorem cutoffHamiltonian_real_smul (g nu : ℝ) (A B : OneOp)
    (C : PairTensor) (L : ℕ) :
    cutoffHamiltonian L (g*nu) ((g : ℂ) • A) ((g : ℂ) • B) ((g : ℂ) • C) =
      (g : ℂ) • cutoffHamiltonian L nu A B C := by
  ext x
  refine finiteEmbedding_denseRange.induction_on x ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp only [cutoffHamiltonian_core, hFinite_real_smul,
      LinearMap.smul_apply, map_smul, ContinuousLinearMap.smul_apply]

variable {T : ℝ}
/-- Literal real source scaling; no generator/evolution/remainder is data. -/
def scaleCoefficients (g : ℝ) (P : Coefficients T) : Coefficients T where
  nu := g • P.nu
  A := (g : ℂ) • P.A
  B := (g : ℂ) • P.B
  C := (g : ℂ) • P.C
  selfAdjointA := by
    intro t
    change star ((g : ℂ) • P.A t) = (g : ℂ) • P.A t
    rw [star_smul, P.selfAdjointA t]
    simp only [Complex.star_def, Complex.conj_ofReal]
  selfAdjointB := by
    intro t
    change star ((g : ℂ) • P.B t) = (g : ℂ) • P.B t
    rw [star_smul, P.selfAdjointB t]
    simp only [Complex.star_def, Complex.conj_ofReal]

theorem sourceSize_scale (g : ℝ) (P : Coefficients T) :
    sourceSize (scaleCoefficients g P) = |g| * sourceSize P := by
  letI : NormSMulClass ℂ (Curves T OneOp) :=
    NormedSpace.toNormSMulClass (𝕜 := ℂ) (E := Curves T OneOp)
  have hA : ‖(g : ℂ) • P.A‖ = |g| * ‖P.A‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_smul (g : ℂ) P.A
  have hB : ‖(g : ℂ) • P.B‖ = |g| * ‖P.B‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using norm_smul (g : ℂ) P.B
  change ‖g • P.nu‖ + ‖(g : ℂ) • P.A‖ + ‖(g : ℂ) • P.B‖ + 2*‖(g : ℂ) • P.C‖ =
    |g| * (‖P.nu‖ + ‖P.A‖ + ‖P.B‖ + 2*‖P.C‖)
  simp only [hA, hB, norm_smul, Real.norm_eq_abs, Complex.norm_real]
  ring

theorem momentRate_scale (hbar g : ℝ) (q : ℕ) (P : Coefficients T) :
    momentRate hbar q (scaleCoefficients g P).C =
      |g| * momentRate hbar q P.C := by
  change 2*((3 : ℝ)^q-1)*‖(g : ℂ) • P.C‖/hbar =
    |g| * (2*((3 : ℝ)^q-1)*‖P.C‖/hbar)
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  ring

set_option maxHeartbeats 800000 in
theorem physicalGenerator_scale (hbar g : ℝ) (P : Coefficients T) (L : ℕ) :
    physicalGenerator hbar L (scaleCoefficients g P).nu
      (scaleCoefficients g P).A (scaleCoefficients g P).B (scaleCoefficients g P).C =
        (g : ℂ) • physicalGenerator hbar L P.nu P.A P.B P.C := by
  ext t x
  change phaseRate hbar • cutoffHamiltonian L (g * P.nu t)
      ((g : ℂ) • P.A t) ((g : ℂ) • P.B t) ((g : ℂ) • P.C t) x = _
  rw [cutoffHamiltonian_real_smul g (P.nu t) (P.A t) (P.B t) (P.C t) L]
  change phaseRate hbar • ((g : ℂ) • cutoffHamiltonian L _ _ _ _ x) =
    (g : ℂ) • (phaseRate hbar • cutoffHamiltonian L _ _ _ _ x)
  exact smul_comm _ _ _


private theorem volterra_scale_generator {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H] (hT : 0 ≤ T) (c : ℂ)
    (B : Curves T (H →L[ℂ] H)) (f : Curves T H) :
    volterra hT (c • B) f = c • volterra hT B f := by
  ext t
  rw [volterra_apply, ContinuousMap.smul_apply, volterra_apply]
  change (∫ s in (0 : ℝ)..(t : ℝ),
    c • (extend hT B s (extend hT f s))) = _
  exact intervalIntegral.integral_smul c _

open ActualFiniteOrderSourceReturn

theorem firstOrdered_scale (hT : 0 ≤ T) (hbar g : ℝ) (P : Coefficients T)
    (L : ℕ) (x : Fock) :
    firstOrdered hT hbar L (scaleCoefficients g P) x =
      (g : ℂ) • firstOrdered hT hbar L P x := by
  unfold firstOrdered
  rw [physicalGenerator_scale, volterra_scale_generator]

set_option maxHeartbeats 800000 in
theorem secondOrdered_scale (hT : 0 ≤ T) (hbar g : ℝ) (P : Coefficients T)
    (L : ℕ) (x : Fock) :
    secondOrdered hT hbar L (scaleCoefficients g P) x =
      ((g : ℂ)^2) • secondOrdered hT hbar L P x := by
  unfold secondOrdered
  rw [physicalGenerator_scale, firstOrdered_scale, volterra_scale_generator,
    map_smul, smul_smul, pow_two]

theorem secondPartial_scale (hT : 0 ≤ T) (hbar g : ℝ) (P : Coefficients T)
    (L : ℕ) (x : Fock) (t : Window T) :
    secondPartial hT hbar L (scaleCoefficients g P) x t =
      x + (g : ℂ) • firstOrdered hT hbar L P x t +
        ((g : ℂ)^2) • secondOrdered hT hbar L P x t := by
  unfold secondPartial
  rw [firstOrdered_scale, secondOrdered_scale]
  rfl

end SixBirdsQGGR.Literature.ActualSourceSecondTaylorExpansion.Homogeneity
end


/-! P6416 SOURCE CANDIDATE / ROOT alone compiles. Stable actual ordered
coefficients on the full finite-particle core, and their actual strong-limit
cubic return. Real source homogeneity is deliberately a separate unpaid clause.
No remainder/expansion field, mode dimension or free-energy domain is input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology
open MeasureTheory Set Filter
namespace SixBirdsQGGR.Literature.ActualSourceSecondTaylorExpansion.Support
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors PhysicalOccupationDomains
open PhysicalOccupationGenerators BoundedVolterraEvolution
open ActualCutoffEvolutionMoments ActualOccupationEvolutionLimit
open ActualFiniteOrderSourceReturn
local instance returnFockNormed : NormedAddCommGroup Fock := limitFockNormed
local instance returnFockSeminormed : SeminormedAddCommGroup Fock := limitFockSeminormed
local instance returnFockAddGroup : AddCommGroup Fock := limitFockAddGroup
local instance returnFockAddMonoid : AddCommMonoid Fock := limitFockAddMonoid
local instance returnFockInner : InnerProductSpace ℂ Fock := limitFockInner
local instance returnFockComplex : NormedSpace ℂ Fock := limitFockComplex
local instance returnFockModule : Module ℂ Fock := limitFockModule
local instance returnFockReal : NormedSpace ℝ Fock := limitFockReal
local instance returnFockRealModule : Module ℝ Fock := limitFockRealModule
local instance returnCoreModule : Module ℂ Core := domainCoreModule
local instance returnSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := domainSectorInner n m
local instance returnSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := domainSectorComplex n m
local instance returnSectorModule (n m : ℕ) : Module ℂ (Sector n m) := domainSectorModule n m
local instance returnFiberModule (p : Index) : Module ℂ (Fiber p) := domainSectorModule p.1 p.2
local instance returnCoreEndoModule : Module ℂ (Core →ₗ[ℂ] Core) := Homogeneity.homCoreEndoModule
local instance returnPairComplex : NormedSpace ℂ PairTensor := limitPairComplex
local instance returnPairModule : Module ℂ PairTensor := limitPairModule

variable {T : ℝ}

/-- Larger occupation caps fix a vector already fixed by the smaller cap. -/
theorem cutoffFinite_fix_of_le (N L : ℕ) (hNL : N ≤ L) (v : Core)
    (hv : cutoffFinite N v = v) : cutoffFinite L v = v := by
  have h := LinearMap.congr_fun (cutoffFinite_comp_of_le N L hNL) v
  simpa only [LinearMap.comp_apply, hv] using h

/-- The actual quadratic increases total occupation by at most two. -/
theorem hFinite_support (N : ℕ) (v : Core) (hv : cutoffFinite N v = v)
    (nu : ℝ) (A B : OneOp) (C : PairTensor) :
    cutoffFinite (N+2) (hFinite nu A B C v) = hFinite nu A B C v := by
  have h := LinearMap.congr_fun
    (hFinite_no_upward_leakage (N+2) (by omega) nu A B C) v
  have he : N+2-2 = N := by omega
  simp only [LinearMap.comp_apply, he, hv, uncutFinite,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply] at h
  exact (sub_eq_zero.mp h).symm

/-- Actual phased generator acting on the SAME full-sector finite core. -/
def coreStep (hbar : ℝ) (P : Coefficients T) (t : Window T) : Core →ₗ[ℂ] Core :=
  phaseRate hbar • hFinite (P.nu t) (P.A t) (P.B t) (P.C t)

theorem coreStep_support (hbar : ℝ) (P : Coefficients T) (t : Window T)
    (N : ℕ) (v : Core) (hv : cutoffFinite N v = v) :
    cutoffFinite (N+2) (coreStep hbar P t v) = coreStep hbar P t v := by
  change cutoffFinite (N+2) (phaseRate hbar • hFinite _ _ _ _ v) =
    phaseRate hbar • hFinite _ _ _ _ v
  rw [map_smul, hFinite_support N v hv]

theorem physicalGenerator_core_stable (hbar : ℝ) (P : Coefficients T)
    (t : Window T) (N L : ℕ) (hNL : N+2 ≤ L) (v : Core)
    (hv : cutoffFinite N v = v) :
    physicalGenerator hbar L P.nu P.A P.B P.C t (finiteEmbedding v) =
      finiteEmbedding (coreStep hbar P t v) := by
  have hvL := cutoffFinite_fix_of_le N L (by omega) v hv
  have hHL := cutoffFinite_fix_of_le (N+2) L hNL
    (hFinite (P.nu t) (P.A t) (P.B t) (P.C t) v)
    (hFinite_support N v hv _ _ _ _)
  change phaseRate hbar • cutoffHamiltonian L _ _ _ _ (finiteEmbedding v) = _
  rw [cutoffHamiltonian_core, hvL, hHL]
  simpa only [coreStep, LinearMap.smul_apply] using
    (finiteEmbedding.map_smul (phaseRate hbar)
      (hFinite (P.nu t) (P.A t) (P.B t) (P.C t) v)).symm

/-- Both generator times are independent. No occupation cap enters the return. -/
theorem physicalTwoWord_core_stable (hbar : ℝ) (P : Coefficients T)
    (t s : Window T) (N L : ℕ) (hNL : N+4 ≤ L) (v : Core)
    (hv : cutoffFinite N v = v) :
    physicalGenerator hbar L P.nu P.A P.B P.C t
      (physicalGenerator hbar L P.nu P.A P.B P.C s (finiteEmbedding v)) =
      finiteEmbedding (coreStep hbar P t (coreStep hbar P s v)) := by
  rw [physicalGenerator_core_stable hbar P s N L (by omega) v hv]
  exact physicalGenerator_core_stable hbar P t (N+2) L (by omega)
    (coreStep hbar P s v) (coreStep_support hbar P s N v hv)

/-- The canonical first coefficient can be read at any cap at least N+4. -/
theorem firstOrdered_stable (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (N L : ℕ) (hNL : N+4 ≤ L) (v : Core)
    (hv : cutoffFinite N v = v) :
    firstOrdered hT hbar L P (finiteEmbedding v) =
      firstOrdered hT hbar (N+4) P (finiteEmbedding v) := by
  ext t
  rw [firstOrdered_apply, firstOrdered_apply]
  apply intervalIntegral.integral_congr_ae
  exact Filter.Eventually.of_forall (fun s _hs => by
    change physicalGenerator hbar L P.nu P.A P.B P.C (clip T hT s)
        (finiteEmbedding v) =
      physicalGenerator hbar (N+4) P.nu P.A P.B P.C (clip T hT s)
        (finiteEmbedding v)
    rw [physicalGenerator_core_stable hbar P _ N L (by omega) v hv,
      physicalGenerator_core_stable hbar P _ N (N+4) (by omega) v hv])

set_option maxHeartbeats 800000 in
private theorem secondOrdered_doubleIntegral (hT : 0 ≤ T) (hbar : ℝ)
    (L : ℕ) (P : Coefficients T) (x : Fock) (t : Window T) :
    secondOrdered hT hbar L P x t =
      ∫ s in (0 : ℝ)..(t : ℝ), ∫ r in (0 : ℝ)..(clip T hT s : ℝ),
        physicalGenerator hbar L P.nu P.A P.B P.C (clip T hT s)
          (physicalGenerator hbar L P.nu P.A P.B P.C (clip T hT r) x) := by
  rw [secondOrdered_apply]
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s _hs
  change physicalGenerator hbar L P.nu P.A P.B P.C (clip T hT s)
    (firstOrdered hT hbar L P x (clip T hT s)) = _
  rw [firstOrdered_apply]
  have hi : IntervalIntegrable (fun r : ℝ =>
      extend hT (physicalGenerator hbar L P.nu P.A P.B P.C) r x)
      volume 0 (clip T hT s : ℝ) := by
    exact ((extend hT (physicalGenerator hbar L P.nu P.A P.B P.C)).continuous.clm_apply
      continuous_const).intervalIntegrable _ _
  exact ((physicalGenerator hbar L P.nu P.A P.B P.C (clip T hT s)).intervalIntegral_comp_comm hi).symm

set_option maxHeartbeats 800000 in
/-- Stable actual ordered two-generator coefficient, without a mode truncation. -/
theorem secondOrdered_stable (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (N L : ℕ) (hNL : N+4 ≤ L) (v : Core)
    (hv : cutoffFinite N v = v) :
    secondOrdered hT hbar L P (finiteEmbedding v) =
      secondOrdered hT hbar (N+4) P (finiteEmbedding v) := by
  ext t
  rw [secondOrdered_doubleIntegral, secondOrdered_doubleIntegral]
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s _hs
  apply intervalIntegral.integral_congr_ae
  exact Filter.Eventually.of_forall (fun r _hr => by
    rw [physicalTwoWord_core_stable hbar P _ _ N L hNL v hv,
      physicalTwoWord_core_stable hbar P _ _ N (N+4) (by omega) v hv])

set_option maxHeartbeats 800000 in
theorem secondPartial_stable (hT : 0 ≤ T) (hbar : ℝ) (P : Coefficients T)
    (N L : ℕ) (hNL : N+4 ≤ L) (v : Core)
    (hv : cutoffFinite N v = v) :
    secondPartial hT hbar L P (finiteEmbedding v) =
      secondPartial hT hbar (N+4) P (finiteEmbedding v) := by
  unfold secondPartial
  rw [firstOrdered_stable hT hbar P N L hNL v hv,
    secondOrdered_stable hT hbar P N L hNL v hv]

set_option maxHeartbeats 800000 in
/-- The actual all-cap strong limit inherits the independently constructed
cubic remainder against the now-stable actual degree-two partial. -/
theorem sourceEvolution_secondPartial_remainder (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (P : Coefficients T) (N : ℕ) (v : Core)
    (hv : cutoffFinite N v = v) (t : Window T) :
    ‖sourceEvolution hT hbar hhbar P t (finiteEmbedding v) -
        secondPartial hT hbar (N+4) P (finiteEmbedding v) t‖ ≤
      27 * (T * sourceSize P / hbar)^3 *
        Real.exp (momentRate hbar 3 P.C * T) * ‖weightedEmbedding 3 v‖ := by
  have hlim : Tendsto (fun L : ℕ =>
      physicalEvolution hT hbar (L+2) P.nu P.A P.B P.C t (finiteEmbedding v))
      atTop (𝓝 (sourceEvolution hT hbar hhbar P t (finiteEmbedding v))) :=
    cutoff_to_source_pointwise hT hbar hhbar P (finiteEmbedding v) t
  apply le_of_tendsto (hlim.sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop (N+4)] with L hL
  have h := secondPartial_remainder hT hbar hhbar (L+2) P (weightedEmbedding 3 v) t
  rw [embedGraph_core, secondPartial_stable hT hbar P N (L+2) (by omega) v hv] at h
  exact h

end SixBirdsQGGR.Literature.ActualSourceSecondTaylorExpansion.Support
end


/-! P6416 SOURCE ONLY. Concrete actual sourceEvolution expansion at real g=0.
The two imported candidate modules must be qualified centrally by ROOT first. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped InnerProductSpace Topology
namespace SixBirdsQGGR.Literature.ActualSourceSecondTaylorExpansion
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors PhysicalOccupationDomains
open PhysicalOccupationGenerators BoundedVolterraEvolution
open ActualCutoffEvolutionMoments ActualOccupationEvolutionLimit
open ActualFiniteOrderSourceReturn Support Homogeneity
local instance taylorFockNormed : NormedAddCommGroup Fock := limitFockNormed
local instance taylorFockSeminormed : SeminormedAddCommGroup Fock := limitFockSeminormed
local instance taylorFockAddGroup : AddCommGroup Fock := limitFockAddGroup
local instance taylorFockAddMonoid : AddCommMonoid Fock := limitFockAddMonoid
local instance taylorFockInner : InnerProductSpace ℂ Fock := limitFockInner
local instance taylorFockComplex : NormedSpace ℂ Fock := limitFockComplex
local instance taylorFockModule : Module ℂ Fock := limitFockModule
local instance taylorFockReal : NormedSpace ℝ Fock := limitFockReal
local instance taylorFockRealModule : Module ℝ Fock := limitFockRealModule
local instance taylorCoreModule : Module ℂ Core := domainCoreModule
local instance taylorSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := domainSectorInner n m
local instance taylorSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := domainSectorComplex n m
local instance taylorSectorModule (n m : ℕ) : Module ℂ (Sector n m) := domainSectorModule n m
local instance taylorFiberModule (p : Index) : Module ℂ (Fiber p) := domainSectorModule p.1 p.2
local instance taylorCoreEndoModule : Module ℂ (Core →ₗ[ℂ] Core) := Homogeneity.homCoreEndoModule
local instance taylorPairComplex : NormedSpace ℂ PairTensor := limitPairComplex
local instance taylorPairModule : Module ℂ PairTensor := limitPairModule

/-- Maximum total occupation of the actual finite support; no mode count. -/
def occupationCap (v : Core) : ℕ := by
  classical
  exact v.support.sup (fun p => p.1+p.2)

theorem occupationCap_fixes (v : Core) : cutoffFinite (occupationCap v) v = v := by
  classical
  ext p
  change finiteMultiplier (mask (occupationCap v)) v p = v p
  rw [finiteMultiplier_apply]
  by_cases hp : p ∈ v.support
  · have hle : p.1+p.2 ≤ occupationCap v := by
      delta occupationCap
      exact Finset.le_sup (f := fun q : Index => q.1+q.2) hp
    simp only [mask, if_pos hle, one_smul]
  · rw [DFinsupp.notMem_support_iff.mp hp, smul_zero]

variable {T : ℝ}

set_option maxHeartbeats 800000 in
/-- The uniform real-g cubic estimate on the actual full-Fock evolution.
The order-one and order-two vectors are constructed actual ordered integrals
at the ONE fixed occupation cap N+4, independent of g. -/
theorem sourceEvolution_real_second_expansion (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (P : Coefficients T) (N : ℕ) (v : Core)
    (hv : cutoffFinite N v = v) (t : Window T) (g : ℝ) (hg : |g| ≤ 1) :
    ‖sourceEvolution hT hbar hhbar (scaleCoefficients g P) t (finiteEmbedding v) -
      (finiteEmbedding v + (g : ℂ) • firstOrdered hT hbar (N+4) P (finiteEmbedding v) t +
        ((g : ℂ)^2) • secondOrdered hT hbar (N+4) P (finiteEmbedding v) t)‖ ≤
      |g|^3 * (27 * (T * sourceSize P / hbar)^3 *
        Real.exp (momentRate hbar 3 P.C * T) * ‖weightedEmbedding 3 v‖) := by
  have h := sourceEvolution_secondPartial_remainder hT hbar hhbar
    (scaleCoefficients g P) N v hv t
  rw [secondPartial_scale, sourceSize_scale, momentRate_scale] at h
  have hrate := momentRate_nonneg hbar hhbar 3 P.C
  have he : Real.exp (|g| * momentRate hbar 3 P.C * T) ≤
      Real.exp (momentRate hbar 3 P.C * T) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (1 * momentRate hbar 3 P.C) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg hrate) hT
      _ = _ := by ring
  calc
    _ ≤ 27 * (T * (|g| * sourceSize P) / hbar)^3 *
        Real.exp (|g| * momentRate hbar 3 P.C * T) * ‖weightedEmbedding 3 v‖ := h
    _ ≤ 27 * (T * (|g| * sourceSize P) / hbar)^3 *
        Real.exp (momentRate hbar 3 P.C * T) * ‖weightedEmbedding 3 v‖ := by
      have hs : 0 ≤ sourceSize P := by delta sourceSize; positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (norm_nonneg _)
    _ = _ := by ring

/-- Every actual finite-particle input has the required fixed cap. -/
theorem sourceEvolution_real_second_expansion_core (hT : 0 ≤ T) (hbar : ℝ)
    (hhbar : 0 < hbar) (P : Coefficients T) (v : Core)
    (t : Window T) (g : ℝ) (hg : |g| ≤ 1) :
    ‖sourceEvolution hT hbar hhbar (scaleCoefficients g P) t (finiteEmbedding v) -
      (finiteEmbedding v + (g : ℂ) •
        firstOrdered hT hbar (occupationCap v+4) P (finiteEmbedding v) t +
        ((g : ℂ)^2) • secondOrdered hT hbar (occupationCap v+4) P (finiteEmbedding v) t)‖ ≤
      |g|^3 * (27 * (T * sourceSize P / hbar)^3 *
        Real.exp (momentRate hbar 3 P.C * T) * ‖weightedEmbedding 3 v‖) :=
  sourceEvolution_real_second_expansion hT hbar hhbar P
    (occupationCap v) v (occupationCap_fixes v) t g hg

end SixBirdsQGGR.Literature.ActualSourceSecondTaylorExpansion
end
