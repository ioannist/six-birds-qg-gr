import SixBirdsQGGR.Literature.ActualPhysicalNormalOrdering
import SixBirdsQGGR.Literature.ActualDysonEvolution

/-! P6383 SOURCE CANDIDATE ONLY. The physical Hamiltonian, ordered words,
Dyson terms, partial sums and series below are fixed from actual physical
ladders and spatial FIELD integrals before comparison with canonical W/U.
The later extension is the actual physical series' own extendOfNorm, never a
definition of physical evolution by W conjugation. ROOT alone compiles. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators Topology InnerProductSpace TensorProduct
open MeasureTheory Set Filter
namespace SixBirdsQGGR.Literature.ActualPhysicalDysonReturn
open ActualFiniteModeFockIdentification ActualPhysicalModeCompression
open ActualPhysicalSourceKernel (Space prefactor)
open ActualPhysicalNormalOrdering

-- Canonical scalar structures from the existing physical inner product.
-- Cache the identical ambient group data to avoid repeated tensor hierarchy search.
local instance chargedFockNormed : NormedAddCommGroup ChargedFock := inferInstance
local instance chargedFockSeminormed : SeminormedAddCommGroup ChargedFock :=
  chargedFockNormed.toSeminormedAddCommGroup
local instance chargedFockAddGroup : AddCommGroup ChargedFock :=
  chargedFockSeminormed.toAddCommGroup
local instance chargedFockAddMonoid : AddCommMonoid ChargedFock :=
  chargedFockAddGroup.toAddCommMonoid
-- Restrict scalars on the actual algebraic tensor before completing it.
local instance tensorFockReal : NormedSpace ℝ (SymmetricFock ⊗[ℂ] SymmetricFock) :=
  NormedSpace.restrictScalars ℝ ℂ (SymmetricFock ⊗[ℂ] SymmetricFock)
local instance tensorFockRealModule : Module ℝ (SymmetricFock ⊗[ℂ] SymmetricFock) :=
  tensorFockReal.toModule
local instance chargedFockReal : NormedSpace ℝ ChargedFock := inferInstance
local instance chargedFockRealModule : Module ℝ ChargedFock := chargedFockReal.toModule

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
abbrev Core := ActualGaussianCore.JointCore ι
abbrev Alphabet := ActualQuadraticCore.Alphabet ι
abbrev PhysicalEnd := JointFinite →ₗ[ℂ] JointFinite

/-- Independently integrated physical FIELD densities, before AE/BE/CE. -/
def physicalA (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (e : ι → OneParticle)
    (t : ℝ) (i j : ι) : ℂ := ∫ x,numberSpatialDensity c hbar mu Lambda chi Phi (e i) (e j) t x
def physicalB (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (h : ι → OneParticle)
    (t : ℝ) (i j : ι) : ℂ := ∫ x,numberSpatialDensity c hbar mu Lambda chi Phi (h i) (h j) t x
def physicalC (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ) (e h : ι → OneParticle)
    (t : ℝ) (i j : ι) : ℂ := ∫ x,pairSpatialDensity c hbar mu Lambda chi Phi (e i) (h j) t x

/-- Neutral finite quadratic alphabet, but GENUINE physical tensor operators.
Both pair directions retained; explicit total recursors avoid lazy match APIs. -/
def physicalMonomial (e h : ι → OneParticle) : Alphabet ι → PhysicalEnd :=
  Option.rec LinearMap.id (fun p => ActualQuadraticCore.Kind.rec
    ((createA (e p.2.1)).comp (annihilateA (e p.2.2)))
    ((createB (h p.2.1)).comp (annihilateB (h p.2.2)))
    ((createA (e p.2.1)).comp (createB (h p.2.2)))
    ((annihilateB (h p.2.2)).comp (annihilateA (e p.2.1))) p.1)

def physicalCoefficient (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) : Alphabet ι → ℂ :=
  Option.rec 0 (fun p => ActualQuadraticCore.Kind.rec
    (physicalA ι c hbar mu Lambda chi Phi e t p.2.1 p.2.2)
    (physicalB ι c hbar mu Lambda chi Phi h t p.2.1 p.2.2)
    (physicalC ι c hbar mu Lambda chi Phi e h t p.2.1 p.2.2)
    (star (physicalC ι c hbar mu Lambda chi Phi e h t p.2.1 p.2.2)) p.1)

/-- The actual finite-mode integrated physical normal-ordered Hamiltonian;
the equality to the literal phi/pi spatial integral is EARNED below. -/
def physicalHamiltonian (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) : PhysicalEnd :=
  ∑ a : Alphabet ι,physicalCoefficient ι c hbar mu Lambda chi Phi e h t a • physicalMonomial ι e h a

/-- Physical Hamiltonian words BEFORE any W/core comparison. -/
def physicalWord (e h : ι → OneParticle) : List (Alphabet ι) → PhysicalEnd :=
  List.rec LinearMap.id (fun a _ previous => (physicalMonomial ι e h a).comp previous)

/-- Each scalar word is the existing ACTUAL nested ordered integral functional,
now applied to independently specified physical field-integral coefficients.
The operator words are actual physical words; g_D=1, since Phi has strength. -/
def physicalDysonTerm (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (k : ℕ) (t : ℝ) : PhysicalEnd :=
  ∑ w : Fin k → Alphabet ι,
    (ActualDysonEvolution.rate 1 hbar^k *
      ActualDysonEvolution.wordCoefficient ι
        (physicalCoefficient ι c hbar mu Lambda chi Phi e h) (List.ofFn w) t) •
      physicalWord ι e h (List.ofFn w)

def physicalPartial (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (m : ℕ) (t : ℝ) (y : JointFinite) : JointFinite :=
  ∑ k ∈ Finset.range m,physicalDysonTerm ι c hbar mu Lambda chi Phi e h k t y

/-- Actual physical series primitive. Summability is proved on the actual
modal finite-particle core, not assumed and not asserted for every ambient y. -/
def physicalCurve (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) (y : JointFinite) : ChargedFock :=
  ∑' k,jointEmbedding (physicalDysonTerm ι c hbar mu Lambda chi Phi e h k t y)

private theorem physicalWord_nil (e h : ι → OneParticle) : physicalWord ι e h []=LinearMap.id := rfl
private theorem physicalWord_cons (e h : ι → OneParticle) (a : Alphabet ι) (w : List (Alphabet ι)) :
    physicalWord ι e h (a::w)=(physicalMonomial ι e h a).comp (physicalWord ι e h w) := rfl
private theorem scalarWord_nil (f : ℝ → Alphabet ι → ℂ) (t : ℝ) :
    ActualDysonEvolution.wordCoefficient ι f [] t=1 := rfl
private theorem scalarWord_cons_initial (f : ℝ → Alphabet ι → ℂ) (a : Alphabet ι) (w : List (Alphabet ι)) :
    ActualDysonEvolution.wordCoefficient ι f (a::w) 0=0 := by
  change (∫ u in (0:ℝ)..0,f u a*ActualDysonEvolution.wordCoefficient ι f w u)=0
  exact intervalIntegral.integral_same

/-- Independent physical order-zero and higher-order initial data. -/
theorem physicalDysonTerm_zero (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) :
    physicalDysonTerm ι c hbar mu Lambda chi Phi e h 0 t=LinearMap.id := by
  simp (config := {congrConsts := false}) only [physicalDysonTerm,Fintype.sum_unique,List.ofFn_zero,pow_zero,
    scalarWord_nil,mul_one,one_smul,physicalWord_nil]

theorem physicalDysonTerm_succ_initial (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (k : ℕ) : physicalDysonTerm ι c hbar mu Lambda chi Phi e h (k+1) 0=0 := by
  simp (config := {congrConsts := false}) only [physicalDysonTerm,List.ofFn_succ,scalarWord_cons_initial,mul_zero,zero_smul,
    Finset.sum_const_zero]

private theorem physical_derivative_word_sum (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (k : ℕ) (t : ℝ) (y : JointFinite) :
    (∑ w : Fin (k+1) → Alphabet ι,
      (ActualDysonEvolution.rate 1 hbar^(k+1) *
        (physicalCoefficient ι c hbar mu Lambda chi Phi e h t (w 0)*
          ActualDysonEvolution.wordCoefficient ι (physicalCoefficient ι c hbar mu Lambda chi Phi e h)
            (List.ofFn (fun i => w i.succ)) t)) • jointEmbedding (physicalWord ι e h (List.ofFn w) y)) =
    ActualDysonEvolution.rate 1 hbar • jointEmbedding
      (physicalHamiltonian ι c hbar mu Lambda chi Phi e h t
        (physicalDysonTerm ι c hbar mu Lambda chi Phi e h k t y)) := by
  rw [ActualDysonEvolution.sum_function_succ]
  simp (config := {congrConsts := false}) only [Fin.cons_zero,Fin.cons_succ,List.ofFn_cons,physicalWord_cons,LinearMap.comp_apply,
    physicalHamiltonian,physicalDysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  rw [pow_succ]
  ring

theorem physicalDysonTerm_succ_hasDerivAt (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle)
    (hcoeff : ∀ a,Continuous (fun t => physicalCoefficient ι c hbar mu Lambda chi Phi e h t a))
    (k : ℕ) (y : JointFinite) (t : ℝ) :
    HasDerivAt (fun s => jointEmbedding (physicalDysonTerm ι c hbar mu Lambda chi Phi e h (k+1) s y))
      (ActualDysonEvolution.rate 1 hbar • jointEmbedding
        (physicalHamiltonian ι c hbar mu Lambda chi Phi e h t
          (physicalDysonTerm ι c hbar mu Lambda chi Phi e h k t y))) t := by
  have hw : ∀ w : Fin (k+1) → Alphabet ι,HasDerivAt
      (fun s => (ActualDysonEvolution.rate 1 hbar^(k+1)*
        ActualDysonEvolution.wordCoefficient ι (physicalCoefficient ι c hbar mu Lambda chi Phi e h)
          (List.ofFn w) s) • jointEmbedding (physicalWord ι e h (List.ofFn w) y))
      ((ActualDysonEvolution.rate 1 hbar^(k+1)*
        (physicalCoefficient ι c hbar mu Lambda chi Phi e h t (w 0)*
          ActualDysonEvolution.wordCoefficient ι (physicalCoefficient ι c hbar mu Lambda chi Phi e h)
            (List.ofFn (fun i => w i.succ)) t)) • jointEmbedding (physicalWord ι e h (List.ofFn w) y)) t := by
    intro w
    have hs := (ActualDysonEvolution.wordCoefficient_cons_hasDerivAt ι
      (physicalCoefficient ι c hbar mu Lambda chi Phi e h) hcoeff (w 0)
      (List.ofFn (fun i => w i.succ)) t).const_mul (ActualDysonEvolution.rate 1 hbar^(k+1))
    rw [← List.ofFn_succ] at hs
    exact hs.smul_const _
  have hs := HasDerivAt.fun_sum (u:=Finset.univ) (fun w _ => hw w)
  rw [physical_derivative_word_sum] at hs
  simpa (config := {congrConsts := false}) only [physicalDysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul] using hs

theorem physicalDyson_integrand_continuous (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle)
    (hcoeff : ∀ a,Continuous (fun t => physicalCoefficient ι c hbar mu Lambda chi Phi e h t a))
    (k : ℕ) (y : JointFinite) :
    Continuous (fun t => ActualDysonEvolution.rate 1 hbar • jointEmbedding
      (physicalHamiltonian ι c hbar mu Lambda chi Phi e h t
        (physicalDysonTerm ι c hbar mu Lambda chi Phi e h k t y))) := by
  have hs : Continuous (fun t => ∑ w : Fin (k+1) → Alphabet ι,
      (ActualDysonEvolution.rate 1 hbar^(k+1) *
        (physicalCoefficient ι c hbar mu Lambda chi Phi e h t (w 0)*
          ActualDysonEvolution.wordCoefficient ι (physicalCoefficient ι c hbar mu Lambda chi Phi e h)
            (List.ofFn (fun i => w i.succ)) t)) • jointEmbedding (physicalWord ι e h (List.ofFn w) y)) := by
    apply continuous_finset_sum
    intro w _
    exact (continuous_const.mul ((hcoeff (w 0)).mul
      (ActualDysonEvolution.wordCoefficient_continuous ι _ hcoeff _))).smul continuous_const
  exact hs.congr (fun t => physical_derivative_word_sum ι c hbar mu Lambda chi Phi e h k t y)

/-- Actual PHYSICAL Volterra/Dyson recurrence. Its integrand evaluates the
physical Hamiltonian on an actual finite physical vector BEFORE completion;
no unbounded field is applied to a completed Bochner integral. -/
theorem physicalDysonTerm_Volterra (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle)
    (hcoeff : ∀ a,Continuous (fun t => physicalCoefficient ι c hbar mu Lambda chi Phi e h t a))
    (k : ℕ) (y : JointFinite) (t : ℝ) :
    jointEmbedding (physicalDysonTerm ι c hbar mu Lambda chi Phi e h (k+1) t y) =
      ∫ s in (0:ℝ)..t,ActualDysonEvolution.rate 1 hbar • jointEmbedding
        (physicalHamiltonian ι c hbar mu Lambda chi Phi e h s
          (physicalDysonTerm ι c hbar mu Lambda chi Phi e h k s y)) := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=t) (fun s _ => physicalDysonTerm_succ_hasDerivAt ι c hbar mu Lambda chi Phi e h hcoeff k y s)
    ((physicalDyson_integrand_continuous ι c hbar mu Lambda chi Phi e h hcoeff k y).intervalIntegrable 0 t)
  simpa (config := {congrConsts := false}) only [physicalDysonTerm_succ_initial,LinearMap.zero_apply,map_zero,sub_zero] using hf.symm

/-- Independent physical modal-core inclusion, specified by genuine tensor
monomials and their independently defined closed span, not by W. -/
private theorem physicalCore_mem_modal (e h : ι → OneParticle) (x : Core ι) :
    jointEmbedding (physicalCore e h x) ∈ modalSector e h := by
  induction x using Finsupp.induction_linear with
  | zero => simpa (config := {congrConsts := false}) only [map_zero] using (modalSector e h).zero_mem
  | add x y hx hy => simpa (config := {congrConsts := false}) only [map_add] using (modalSector e h).add_mem hx hy
  | single p z =>
    have hp : jointEmbedding (physicalCore e h (Finsupp.single p z))=z • physicalBasis e h p :=
      (congrArg jointEmbedding (physical_core_single e h p z)).trans
        ((map_smul jointEmbedding z (jointOccupation e h p)).trans
          (congrArg (fun v : ChargedFock => z • v) (joint_occupation_embedding e h p)))
    have hb : physicalBasis e h p ∈ modalSector e h :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p,rfl⟩)
    exact hp.symm ▸ (modalSector e h).smul_mem z hb

def modalCoreInclusion (e h : ι → OneParticle) : Core ι →ₗ[ℂ] modalSector e h :=
  (jointEmbedding.comp (physicalCore e h)).codRestrict _ (physicalCore_mem_modal ι e h)

/-- Comparison dictionary introduced only after the physical primitives. -/
def modelCoefficient (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) : ℝ → Alphabet ι → ℂ :=
  ActualDysonEvolution.sourceCoefficient ι (AE ι c hbar mu Lambda chi Phi e)
    (BE ι c hbar mu Lambda chi Phi h) (CE ι c hbar mu Lambda chi Phi e h) (fun _ => 0)

theorem physical_coefficient_eq_model {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k ≤ 1) (e h : ι → OneParticle) :
    physicalCoefficient ι c hbar mu Lambda chi Phi e h=modelCoefficient ι c hbar mu Lambda chi Phi e h := by
  funext t a
  cases a with
  | none => rfl
  | some p =>
    rcases p with ⟨kind,i,j⟩
    cases kind with
    | numberA => exact (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 (e i) (e j) t).1
    | numberB => exact (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 (h i) (h j) t).1
    | pairCreate => exact (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 (e i) (h j) t).2
    | pairAnnihilate =>
      exact congrArg (fun z : ℂ => star z)
        (spatial_density_integrals hmu hLambda chi Phi hchi hPhi hchi01 (e i) (h j) t).2

private theorem physicalMonomial_core (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (a : Alphabet ι) (x : Core ι) :
    physicalMonomial ι e h a (physicalCore e h x)=physicalCore e h (ActualQuadraticCore.monomial ι a x) := by
  cases a with
  | none => rfl
  | some p =>
    rcases p with ⟨kind,i,j⟩
    cases kind with
    | numberA =>
      change createA (e i) (annihilateA (e j) (physicalCore e h x))=
        physicalCore e h (ActualQuadraticCore.raising ι true i (ActualQuadraticCore.lowering ι true j x))
      rw [← annihilateA_core_intertwining e h he,← createA_core_intertwining]
    | numberB =>
      change createB (h i) (annihilateB (h j) (physicalCore e h x))=
        physicalCore e h (ActualQuadraticCore.raising ι false i (ActualQuadraticCore.lowering ι false j x))
      rw [← annihilateB_core_intertwining e h hh,← createB_core_intertwining]
    | pairCreate =>
      change createA (e i) (createB (h j) (physicalCore e h x))=
        physicalCore e h (ActualQuadraticCore.raising ι true i (ActualQuadraticCore.raising ι false j x))
      rw [← createB_core_intertwining,← createA_core_intertwining]
    | pairAnnihilate =>
      change annihilateB (h j) (annihilateA (e i) (physicalCore e h x))=
        physicalCore e h (ActualQuadraticCore.lowering ι false j (ActualQuadraticCore.lowering ι true i x))
      rw [← annihilateA_core_intertwining e h he,← annihilateB_core_intertwining e h hh]

theorem physicalWord_core (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (w : List (Alphabet ι)) (x : Core ι) :
    physicalWord ι e h w (physicalCore e h x)=physicalCore e h (ActualDysonEvolution.wordAction ι w x) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [physicalWord_cons,LinearMap.comp_apply,ih,physicalMonomial_core ι e h he hh]
    rfl

theorem physicalHamiltonian_core {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k ≤ 1) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (t : ℝ) (x : Core ι) :
    physicalHamiltonian ι c hbar mu Lambda chi Phi e h t (physicalCore e h x)=
      physicalCore e h (ActualQuadraticCore.Hcore ι (AE ι c hbar mu Lambda chi Phi e t)
        (BE ι c hbar mu Lambda chi Phi h t) (CE ι c hbar mu Lambda chi Phi e h t) 0 x) := by
  rw [physicalHamiltonian,physical_coefficient_eq_model ι hmu hLambda chi Phi hchi hPhi hchi01 e h]
  have hcoeff : modelCoefficient ι c hbar mu Lambda chi Phi e h t =
      ActualQuadraticCore.coefficient ι (AE ι c hbar mu Lambda chi Phi e t)
        (BE ι c hbar mu Lambda chi Phi h t) (CE ι c hbar mu Lambda chi Phi e h t) 0 := rfl
  rw [hcoeff]
  simp (config := {congrConsts := false}) only [ActualQuadraticCore.Hcore,
    LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,physicalMonomial_core ι e h he hh]

/-- Essential source arrow: the independently integrated physical monomial
Hamiltonian is the ACTUAL phi/pi normal-ordered spatial action, not merely
another polynomial carrying a physical label. -/
theorem physicalHamiltonian_field_action {c hbar mu Lambda : ℝ}
    (hc : 0 < c) (hhbar : 0 < hbar) (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k ≤ 1) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (t : ℝ) (x : Core ι) :
    jointEmbedding (physicalHamiltonian ι c hbar mu Lambda chi Phi e h t (physicalCore e h x))=
      ∫ r,jointEmbedding (sourceNormalOrderedPhysical ι c hbar mu Lambda chi Phi e h t r (physicalCore e h x)) := by
  exact (congrArg jointEmbedding
    (physicalHamiltonian_core ι hmu hLambda chi Phi hchi hPhi hchi01 e h he hh t x)).trans
    ((W_core e h he hh _).symm.trans
      (ActualPhysicalNormalOrdering.source_physical_Hamiltonian_return ι hc.ne' hhbar.le
        hmu hLambda chi Phi hchi hPhi hchi01 e h he hh t x).symm)

/-- Local scalar integral congruence pays the endpoint-clamp dictionary;
no stronger global source premise is introduced by the checked constructor. -/
private theorem wordCoefficient_congrOn (c d : ℝ → Alphabet ι → ℂ) {T : ℝ}
    (hcd : ∀ u,u ∈ Icc 0 T → c u=d u) (w : List (Alphabet ι)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ActualDysonEvolution.wordCoefficient ι c w t=ActualDysonEvolution.wordCoefficient ι d w t := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    change (∫ u in (0:ℝ)..t,c u a*ActualDysonEvolution.wordCoefficient ι c w u)=
      ∫ u in (0:ℝ)..t,d u a*ActualDysonEvolution.wordCoefficient ι d w u
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have huT : u ∈ Icc 0 T := ⟨hu.1,hu.2.trans ht.2⟩
    change c u a*ActualDysonEvolution.wordCoefficient ι c w u =
      d u a*ActualDysonEvolution.wordCoefficient ι d w u
    rw [hcd u huT,ih huT]

private theorem dysonTerm_interval_eq (c : ℝ → Alphabet ι → ℂ) (hbar : ℝ)
    {T t : ℝ} (ht : t ∈ Icc 0 T) (k : ℕ) :
    ActualDysonEvolution.dysonTerm ι (ActualDysonEvolution.intervalCoefficient ι c T) 1 hbar k t=
      ActualDysonEvolution.dysonTerm ι c 1 hbar k t := by
  unfold ActualDysonEvolution.dysonTerm
  apply Finset.sum_congr rfl
  intro w _
  rw [wordCoefficient_congrOn ι _ c (fun u hu => ActualDysonEvolution.intervalCoefficient_eq ι c hu) _ ht]

theorem physicalDysonTerm_core {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k ≤ 1) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (k : ℕ) (t : ℝ) (x : Core ι) :
    physicalDysonTerm ι c hbar mu Lambda chi Phi e h k t (physicalCore e h x)=
      physicalCore e h (ActualDysonEvolution.dysonTerm ι
        (modelCoefficient ι c hbar mu Lambda chi Phi e h) 1 hbar k t x) := by
  rw [physicalDysonTerm,physical_coefficient_eq_model ι hmu hLambda chi Phi hchi hPhi hchi01 e h]
  simp (config := {congrConsts := false}) only [ActualDysonEvolution.dysonTerm,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    physicalWord_core ι e h he hh]

theorem physicalDysonTerm_W {c hbar mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k,0 ≤ chi k ∧ chi k ≤ 1) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) {T t : ℝ} (ht : t ∈ Icc 0 T)
    (k : ℕ) (x : Core ι) :
    jointEmbedding (physicalDysonTerm ι c hbar mu Lambda chi Phi e h k t (physicalCore e h x))=
      W e h he hh (ActualGaussianCore.inclusion ι
        (ActualDysonEvolution.dysonTerm ι
          (ActualDysonEvolution.intervalCoefficient ι (modelCoefficient ι c hbar mu Lambda chi Phi e h) T)
          1 hbar k t x)) := by
  calc
    _ = jointEmbedding (physicalCore e h (ActualDysonEvolution.dysonTerm ι
        (modelCoefficient ι c hbar mu Lambda chi Phi e h) 1 hbar k t x)) :=
      congrArg jointEmbedding (physicalDysonTerm_core ι hmu hLambda chi Phi hchi hPhi hchi01 e h he hh k t x)
    _ = W e h he hh (ActualGaussianCore.inclusion ι (ActualDysonEvolution.dysonTerm ι
        (modelCoefficient ι c hbar mu Lambda chi Phi e h) 1 hbar k t x)) := (W_core e h he hh _).symm
    _ = _ := congrArg (fun L : Core ι →ₗ[ℂ] Core ι => W e h he hh (ActualGaussianCore.inclusion ι (L x)))
      (dysonTerm_interval_eq ι (modelCoefficient ι c hbar mu Lambda chi Phi e h) hbar ht k).symm

section ActualSource
variable {c hbar mu Lambda : ℝ} (hc : 0 < c) (hhbar : 0 < hbar) (hmu : 0 < mu) (hLambda : 0 ≤ Lambda)
  (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
  (hchi01 : ∀ k,0 ≤ chi k ∧ chi k ≤ 1) (hsupp : ∀ k,2*Lambda < ‖k‖ → chi k=0)
  (e h : ι → OneParticle) (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h)


include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
private theorem model_coefficient_continuous :
    ∀ a,Continuous (fun t => modelCoefficient ι c hbar mu Lambda chi Phi e h t a) :=
  ActualDysonEvolution.sourceCoefficient_continuous ι _ _ _ (fun _ => 0)
    (AE_continuous ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e)
    (BE_continuous ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp h)
    (CE_continuous ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h) continuous_const

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
theorem actual_physical_coefficient_continuous :
    ∀ a,Continuous (fun t => physicalCoefficient ι c hbar mu Lambda chi Phi e h t a) := by
  rw [physical_coefficient_eq_model ι hmu hLambda chi Phi hchi hPhi hchi01 e h]
  exact model_coefficient_continuous ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h

private theorem model_coefficient_adjoint :
    ∀ t a,star (modelCoefficient ι c hbar mu Lambda chi Phi e h t a)=
      modelCoefficient ι c hbar mu Lambda chi Phi e h t (ActualDysonEvolution.adjointLetter ι a) :=
  ActualDysonEvolution.sourceCoefficient_adjoint ι _ _ _ (fun _ => 0)
    (fun t i j => AE_hermitian (ι:=ι) (c:=c) (hbar:=hbar) (mu:=mu) (Lambda:=Lambda) chi Phi e t i j)
    (fun t i j => BE_hermitian (ι:=ι) (c:=c) (hbar:=hbar) (mu:=mu) (Lambda:=Lambda) chi Phi h t i j)

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp he hh in
private theorem model_coefficient_bound {T : ℝ} :
    ∀ a t,t ∈ Icc 0 T → ‖modelCoefficient ι c hbar mu Lambda chi Phi e h t a‖ ≤ sourceBound c hbar mu Lambda Phi := by
  intro a t ht
  exact actual_sourceCoefficient_bound ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh t ht a

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp he hh in
private theorem clamped_model_bound {T : ℝ} (hT : 0 ≤ T) :
    ∀ a t,t ∈ Icc 0 T →
      ‖ActualDysonEvolution.intervalCoefficient ι (modelCoefficient ι c hbar mu Lambda chi Phi e h) T t a‖ ≤
        sourceBound c hbar mu Lambda Phi := by
  intro a t _
  exact model_coefficient_bound ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh
    a (ActualDysonEvolution.intervalTime T t) (ActualDysonEvolution.intervalTime_mem hT t)

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
/-- No new independent source premise is needed for the physical Volterra
recurrence: continuity was earned from the actual physical integrals. -/
theorem actual_physical_Dyson_Volterra (k : ℕ) (y : JointFinite) (t : ℝ) :
    jointEmbedding (physicalDysonTerm ι c hbar mu Lambda chi Phi e h (k+1) t y) =
      ∫ s in (0:ℝ)..t,ActualDysonEvolution.rate 1 hbar • jointEmbedding
        (physicalHamiltonian ι c hbar mu Lambda chi Phi e h s
          (physicalDysonTerm ι c hbar mu Lambda chi Phi e h k s y)) :=
  physicalDysonTerm_Volterra ι c hbar mu Lambda chi Phi e h
    (actual_physical_coefficient_continuous ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h) k y t

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp he hh in
/-- Every actual physical core input has a norm-convergent ordered series
at the SAME existing q<1. Existing analytic summability is reused unchanged. -/
theorem physical_Dyson_terms_summable {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1)
    (x : Core ι) :
    Summable (fun k => jointEmbedding (physicalDysonTerm ι c hbar mu Lambda chi Phi e h k t (physicalCore e h x))) := by
  have hs := ActualDysonEvolution.dyson_terms_summable ι
    (ActualDysonEvolution.intervalCoefficient ι (modelCoefficient ι c hbar mu Lambda chi Phi e h) T)
    1 hbar (sourceBound_nonneg hc hhbar hmu Phi)
    (clamped_model_bound ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT) ht hq x
  apply ((W e h he hh).toContinuousLinearMap.summable hs).congr
  intro k
  exact (physicalDysonTerm_W ι hmu hLambda chi Phi hchi hPhi hchi01 e h he hh ht k x).symm

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp in
private theorem physical_curve_W_series {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) (x : Core ι) :
    physicalCurve ι c hbar mu Lambda chi Phi e h t (physicalCore e h x)=
      W e h he hh (ActualDysonEvolution.dysonCurve ι
        (ActualDysonEvolution.intervalCoefficient ι (modelCoefficient ι c hbar mu Lambda chi Phi e h) T) 1 hbar x t) := by
  have hs := ActualDysonEvolution.dyson_terms_summable ι
    (ActualDysonEvolution.intervalCoefficient ι (modelCoefficient ι c hbar mu Lambda chi Phi e h) T)
    1 hbar (sourceBound_nonneg hc hhbar hmu Phi)
    (clamped_model_bound ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT) ht hq x
  unfold physicalCurve ActualDysonEvolution.dysonCurve
  calc
    _ = ∑' k,W e h he hh (ActualGaussianCore.inclusion ι
        (ActualDysonEvolution.dysonTerm ι
          (ActualDysonEvolution.intervalCoefficient ι (modelCoefficient ι c hbar mu Lambda chi Phi e h) T)
          1 hbar k t x)) :=
      tsum_congr (fun k => physicalDysonTerm_W ι hmu hLambda chi Phi hchi hPhi hchi01 e h he hh ht k x)
    _ = _ := ((W e h he hh).toContinuousLinearMap.map_tsum hs).symm

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp he hh in
/-- Genuine physical Dyson approximants converge on every modal finite core.
No finite occupation cap or full-ambient polynomial bound is asserted. -/
theorem physical_Partials_tendsto {T t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc 0 T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) (x : Core ι) :
    Tendsto (fun m => jointEmbedding (physicalPartial ι c hbar mu Lambda chi Phi e h m t (physicalCore e h x)))
      atTop (𝓝 (physicalCurve ι c hbar mu Lambda chi Phi e h t (physicalCore e h x))) := by
  have hs := physical_Dyson_terms_summable ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT ht hq x
  simpa (config := {congrConsts := false}) only [physicalPartial,map_sum,physicalCurve] using hs.hasSum.tendsto_sum_nat

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp he hh in
/-- Exact existing constructed comparison U, NOT a definition of physical U. -/
def modelUnitary {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) :
    ActualGaussianCore.Hilbert ι ≃ₗᵢ[ℂ] ActualGaussianCore.Hilbert ι :=
  physicalCoefficientUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq

private theorem modelUnitary_on_core {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) (x : Core ι) :
    modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
      (ActualGaussianCore.inclusion ι x)=
      ActualDysonEvolution.dysonCurve ι
        (ActualDysonEvolution.intervalCoefficient ι (modelCoefficient ι c hbar mu Lambda chi Phi e h) T) 1 hbar x T := by
  change ActualDysonEvolution.dysonUnitaryOnInterval ι
    (modelCoefficient ι c hbar mu Lambda chi Phi e h) (sourceBound_nonneg hc hhbar hmu Phi) hT
    (fun a => (model_coefficient_continuous ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h a).continuousOn)
    (fun t _ a => model_coefficient_adjoint ι chi Phi e h t a)
    (model_coefficient_bound ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh)
    1 hbar hq (ActualGaussianCore.inclusion ι x)=_
  exact ActualDysonEvolution.dysonUnitaryOnInterval_on_core ι _ _ _ _ _ _ _ _ _ x

theorem physical_curve_model_return {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) (x : Core ι) :
    physicalCurve ι c hbar mu Lambda chi Phi e h T (physicalCore e h x)=
      W e h he hh (modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
        (ActualGaussianCore.inclusion ι x)) := by
  exact (physical_curve_W_series ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT ⟨hT,le_rfl⟩ hq x).trans
    (congrArg (W e h he hh)
      (modelUnitary_on_core ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq x).symm)

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp he hh in
/-- Literal physical FIELD time-ordering, with the spatial phi/pi integral
at every recursion stage. This is the original source arrow, not just a
second polynomial assigned the same name. No time/space integral is swapped. -/
theorem actual_physical_Dyson_Volterra_fields (k : ℕ) (x : Core ι) (t : ℝ) :
    jointEmbedding (physicalDysonTerm ι c hbar mu Lambda chi Phi e h (k+1) t (physicalCore e h x)) =
      ∫ s in (0:ℝ)..t,ActualDysonEvolution.rate 1 hbar •
        (∫ r,jointEmbedding (sourceNormalOrderedPhysical ι c hbar mu Lambda chi Phi e h s r
          (physicalDysonTerm ι c hbar mu Lambda chi Phi e h k s (physicalCore e h x)))) := by
  refine (actual_physical_Dyson_Volterra ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h
    k (physicalCore e h x) t).trans ?_
  apply intervalIntegral.integral_congr
  intro s _
  apply congrArg (fun v : ChargedFock => ActualDysonEvolution.rate 1 hbar • v)
  let q : Core ι := ActualDysonEvolution.dysonTerm ι
    (modelCoefficient ι c hbar mu Lambda chi Phi e h) 1 hbar k s x
  have hk : physicalDysonTerm ι c hbar mu Lambda chi Phi e h k s (physicalCore e h x)=physicalCore e h q :=
    physicalDysonTerm_core ι hmu hLambda chi Phi hchi hPhi hchi01 e h he hh k s x
  exact (congrArg (fun v : JointFinite => jointEmbedding
    (physicalHamiltonian ι c hbar mu Lambda chi Phi e h s v)) hk).trans
    ((physicalHamiltonian_field_action ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 e h he hh s q).trans
      (integral_congr_ae (Filter.Eventually.of_forall (fun r =>
        congrArg (fun v : JointFinite => jointEmbedding
          (sourceNormalOrderedPhysical ι c hbar mu Lambda chi Phi e h s r v)) hk.symm))))

private theorem core_embedding_equiv (x : Core ι) :
    modalCoreInclusion ι e h x=occupationPhysicalEquiv e h he hh (ActualGaussianCore.inclusion ι x) := by
  apply Subtype.ext
  exact (W_core e h he hh x).symm

include he hh in
private theorem modal_core_dense : DenseRange (modalCoreInclusion ι e h) := by
  have hd := (occupationPhysicalEquiv e h he hh).surjective.denseRange.comp
    (ActualDysonEvolution.inclusion_dense ι) (occupationPhysicalEquiv e h he hh).continuous
  convert hd using 1
  funext x
  exact core_embedding_equiv ι e h he hh x

include he hh in
private theorem modal_core_norm (x : Core ι) :
    ‖modalCoreInclusion ι e h x‖=‖ActualGaussianCore.inclusion ι x‖ := by
  exact (congrArg (fun v : modalSector e h => ‖v‖) (core_embedding_equiv ι e h he hh x)).trans
    (LinearIsometryEquiv.norm_map (occupationPhysicalEquiv e h he hh) (ActualGaussianCore.inclusion ι x))

include hc hhbar hmu hLambda hchi hPhi hchi01 hsupp he hh in
/-- The core map's VALUE is the already fixed actual physical series.
Linearity uses earned physical summability; no comparison U occurs in its
value definition. This is the primitive to which extendOfNorm is applied. -/
def physicalCoreLimit {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) :
    Core ι →ₗ[ℂ] ChargedFock where
  toFun x := physicalCurve ι c hbar mu Lambda chi Phi e h T (physicalCore e h x)
  map_add' x y := by
    simp (config := {congrConsts := false}) only [physicalCurve,map_add]
    exact Summable.tsum_add
      (physical_Dyson_terms_summable ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT ⟨hT,le_rfl⟩ hq x)
      (physical_Dyson_terms_summable ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT ⟨hT,le_rfl⟩ hq y)
  map_smul' z x := by
    simp (config := {congrConsts := false}) only [physicalCurve,map_smul]
    exact Summable.tsum_const_smul z
      (physical_Dyson_terms_summable ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT ⟨hT,le_rfl⟩ hq x)

private theorem physicalCoreLimit_return {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) (x : Core ι) :
    physicalCoreLimit ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq x=
      W e h he hh (modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
        (ActualGaussianCore.inclusion ι x)) :=
  physical_curve_model_return ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq x

private theorem physicalCoreLimit_norm {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) (x : Core ι) :
    ‖physicalCoreLimit ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq x‖=
      ‖modalCoreInclusion ι e h x‖ := by
  calc
    _ = ‖W e h he hh (modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
        (ActualGaussianCore.inclusion ι x))‖ :=
      congrArg (fun v : ChargedFock => ‖v‖)
        (physicalCoreLimit_return ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq x)
    _ = ‖modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
        (ActualGaussianCore.inclusion ι x)‖ := LinearIsometry.norm_map (f:=W e h he hh) _
    _ = ‖ActualGaussianCore.inclusion ι x‖ :=
      LinearIsometryEquiv.norm_map
        (modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq) _
    _ = _ := (modal_core_norm ι e h he hh x).symm

/-- Actual dense Hilbert extension of the PHYSICAL series. Its body contains
ONLY the physical core limit and independent modal core inclusion. It is
NOT defined by W U W^-1. No action on the ambient orthogonal complement. -/
def physicalExtension {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) :
    modalSector e h →L[ℂ] ChargedFock :=
  (physicalCoreLimit ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq).extendOfNorm
    (modalCoreInclusion ι e h)

theorem physicalExtension_on_core {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) (x : Core ι) :
    physicalExtension ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
      (modalCoreInclusion ι e h x)=
      physicalCoreLimit ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq x := by
  have hb : ∃ C : ℝ,∀ y : Core ι,
      ‖physicalCoreLimit ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq y‖ ≤
        C*‖modalCoreInclusion ι e h y‖ := by
    refine ⟨1,fun y => ?_⟩
    simpa (config := {congrConsts := false}) only [one_mul] using
      (physicalCoreLimit_norm ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq y).le
  exact LinearMap.extendOfNorm_eq
    (f:=physicalCoreLimit ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq)
    (e:=modalCoreInclusion ι e h) (modal_core_dense ι e h he hh) hb x

/-- EARNED full modal-Hilbert physical evolution identification, by density
from termwise physical ordered-integral return, not by a conjugacy definition. -/
theorem physicalExtension_W_return {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1)
    (v : ActualGaussianCore.Hilbert ι) :
    physicalExtension ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
      (occupationPhysicalEquiv e h he hh v)=
      W e h he hh (modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq v) := by
  let E := occupationPhysicalEquiv e h he hh
  let U := modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
  let F := physicalExtension ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
  let P : ActualGaussianCore.Hilbert ι → Prop := fun v => F (E v)=W e h he hh (U v)
  have hclosed : IsClosed {v | P v} :=
    isClosed_eq (F.continuous.comp E.continuous) ((W e h he hh).continuous.comp U.continuous)
  have hcore : ∀ x : Core ι,P (ActualGaussianCore.inclusion ι x) := by
    intro x
    exact (congrArg F (core_embedding_equiv ι e h he hh x).symm).trans
      ((physicalExtension_on_core ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq x).trans
        (physicalCoreLimit_return ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq x))
  exact (ActualDysonEvolution.inclusion_dense ι).induction_on (p:=P) v hclosed hcore

private theorem physicalExtension_range {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1)
    (v : modalSector e h) :
    physicalExtension ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq v ∈ modalSector e h := by
  let E := occupationPhysicalEquiv e h he hh
  let U := modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
  let F := physicalExtension ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
  have hr : F v=W e h he hh (U (E.symm v)) :=
    (congrArg F (E.apply_symm_apply v)).symm.trans
      (physicalExtension_W_return ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq (E.symm v))
  have hm : W e h he hh (U (E.symm v)) ∈ modalSector e h := (range_W e h he hh).le ⟨_,rfl⟩
  exact hr.symm ▸ hm

private theorem physicalExtension_norm {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1)
    (v : modalSector e h) :
    ‖physicalExtension ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq v‖=‖v‖ := by
  let E := occupationPhysicalEquiv e h he hh
  let U := modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
  let F := physicalExtension ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
  have hr : F v=W e h he hh (U (E.symm v)) :=
    (congrArg F (E.apply_symm_apply v)).symm.trans
      (physicalExtension_W_return ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq (E.symm v))
  calc
    _ = ‖W e h he hh (U (E.symm v))‖ := congrArg (fun w : ChargedFock => ‖w‖) hr
    _ = ‖U (E.symm v)‖ := LinearIsometry.norm_map (f:=W e h he hh) _
    _ = ‖E.symm v‖ := LinearIsometryEquiv.norm_map U _
    _ = _ := LinearIsometryEquiv.norm_map E.symm v

/-- Isometry bundled only AFTER its independently constructed physical map
and its preserved norm have been earned. -/
def physicalIsometry {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) :
    modalSector e h →ₗᵢ[ℂ] modalSector e h where
  toLinearMap := (physicalExtension ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq).toLinearMap.codRestrict
    _ (physicalExtension_range ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq)
  norm_map' := physicalExtension_norm ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq

private theorem physicalIsometry_surjective {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) :
    Function.Surjective (physicalIsometry ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq) := by
  intro v
  let E := occupationPhysicalEquiv e h he hh
  let U := modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
  refine ⟨E (U.symm (E.symm v)),?_⟩
  apply Subtype.ext
  have hr := physicalExtension_W_return ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
    (U.symm (E.symm v))
  have heq : W e h he hh (E.symm v)=(v:ChargedFock) :=
    congrArg (fun w : modalSector e h => (w:ChargedFock)) (E.apply_symm_apply v)
  exact hr.trans ((congrArg (W e h he hh) (U.apply_symm_apply (E.symm v))).trans heq)

/-- The actual physical time-ordered unitary on its modal Hilbert span.
Its map is the physical series' own extension; the existing actual inverse
is used only to EARN surjectivity AFTER the physical/W return theorem. -/
def physicalEvolution {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) :
    modalSector e h ≃ₗᵢ[ℂ] modalSector e h :=
  LinearIsometryEquiv.ofSurjective
    (physicalIsometry ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq)
    (physicalIsometry_surjective ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq)

/-- EXACT original finite-E physical equation(4), on EVERY modal vector:
U_phys E = E U, where U is the SAME constructed source Dyson unitary. -/
theorem physicalEvolution_intertwining {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1)
    (v : ActualGaussianCore.Hilbert ι) :
    physicalEvolution ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
      (occupationPhysicalEquiv e h he hh v)=
      occupationPhysicalEquiv e h he hh
        (modelUnitary ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq v) := by
  apply Subtype.ext
  exact physicalExtension_W_return ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq v

/-- Actual physical Dyson partials converge to this SAME constructed
physical evolution on every physical modal-core input, not just on vacuum. -/
theorem physical_partials_to_evolution {T : ℝ} (hT : 0 ≤ T)
    (hq : ActualDysonEvolution.radiusParameter ι 1 hbar (sourceBound c hbar mu Lambda Phi) T < 1) (x : Core ι) :
    Tendsto (fun m => jointEmbedding
      (physicalPartial ι c hbar mu Lambda chi Phi e h m T (physicalCore e h x))) atTop
      (𝓝 ((physicalEvolution ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
        (modalCoreInclusion ι e h x)):ChargedFock)) := by
  have hs := physical_Partials_tendsto ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT ⟨hT,le_rfl⟩ hq x
  have heq : ((physicalEvolution ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq
      (modalCoreInclusion ι e h x)):ChargedFock)=
      physicalCurve ι c hbar mu Lambda chi Phi e h T (physicalCore e h x) :=
    physicalExtension_on_core ι hc hhbar hmu hLambda chi Phi hchi hPhi hchi01 hsupp e h he hh hT hq x
  exact heq.symm ▸ hs

end ActualSource
end SixBirdsQGGR.Literature.ActualPhysicalDysonReturn
end
