import SixBirdsQGGR.Literature.ActualFiniteModeFockIdentification
import SixBirdsQGGR.Literature.ActualPhysicalModeCompression
import SixBirdsQGGR.Literature.ActualDysonCCR

/-! P6382 SOURCE CANDIDATE. Physical phi/pi are specified on genuine finite
symmetric tensors before any comparison to the coefficient/Hcore polynomial.
Normal ordering subtracts the TRUE physical free-vacuum expectation. Only
the same canonical modal core is used for CCR, never an assumed ambient law.
ROOT alone compiles; prospective Fock/compression imports are qualified by ROOT.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators InnerProductSpace TensorProduct
open MeasureTheory Set
namespace SixBirdsQGGR.Literature.ActualPhysicalNormalOrdering
open ActualFiniteModeFockIdentification
open ActualPhysicalModeCompression
open ActualPhysicalSourceKernel (Space prefactor)

-- Canonical additive inverses already supplied by the complex module.
local instance jointFiniteGroup : AddCommGroup JointFinite :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
abbrev Core := ActualGaussianCore.JointCore ι
abbrev CoreEnd := Core ι →ₗ[ℂ] Core ι
abbrev PhysicalEnd := JointFinite →ₗ[ℂ] JointFinite

def sigma (hbar : ℝ) : ℝ := Real.sqrt (hbar/2)
def conjugateProfile (u : ι → ℂ) : ι → ℂ := fun i => star (u i)

/-- Independent physical field polynomial, with the actual tensor ladders. -/
def phiPhysical (c hbar : ℝ) (e h : ι → OneParticle) (u v : ι → ℂ) : PhysicalEnd :=
  ((c:ℂ)*(sigma hbar:ℂ)) •
    ((∑ i,u i • annihilateA (e i)) + (∑ j,star (v j) • createB (h j)))
def phiConjugatePhysical (c hbar : ℝ) (e h : ι → OneParticle) (u v : ι → ℂ) : PhysicalEnd :=
  ((c:ℂ)*(sigma hbar:ℂ)) •
    ((∑ i,star (u i) • createA (e i)) + (∑ j,v j • annihilateB (h j)))
def piPhysical (hbar : ℝ) (e h : ι → OneParticle) (w z : ι → ℂ) : PhysicalEnd :=
  (Complex.I*(sigma hbar:ℂ)) •
    ((∑ i,star (w i) • createA (e i)) - (∑ j,z j • annihilateB (h j)))
def piConjugatePhysical (hbar : ℝ) (e h : ι → OneParticle) (w z : ι → ℂ) : PhysicalEnd :=
  (-Complex.I*(sigma hbar:ℂ)) •
    ((∑ i,w i • annihilateA (e i)) - (∑ j,star (z j) • createB (h j)))

/-- Raw reduced AH pi/mass polynomial, before normal ordering. -/
def rawReducedPhysical (c hbar mu Phi : ℝ) (e h : ι → OneParticle)
    (u v w z : ι → ℂ) : PhysicalEnd :=
  (4/c^2*Phi:ℂ) •
    (piPhysical ι hbar e h w z * piConjugatePhysical ι hbar e h w z -
      (mu^2/(2*c^2):ℂ) •
        (phiConjugatePhysical ι c hbar e h u v * phiPhysical ι c hbar e h u v))

/-- Literal source profiles, never a prepared-state filter. -/
def lowProfiles (c mu Lambda : ℝ) (chi : Space → ℝ) (e : ι → OneParticle)
    (t : ℝ) (x : Space) : ι → ℂ := fun i => uProfile c mu Lambda chi (e i) t x
def highProfiles (c mu Lambda : ℝ) (chi : Space → ℝ) (e : ι → OneParticle)
    (t : ℝ) (x : Space) : ι → ℂ := fun i => wProfile c mu Lambda chi (e i) t x

def sourcePhi (c hbar mu Lambda : ℝ) (chi : Space → ℝ) (e h : ι → OneParticle)
    (t : ℝ) (x : Space) : PhysicalEnd :=
  phiPhysical ι c hbar e h (lowProfiles ι c mu Lambda chi e t x) (lowProfiles ι c mu Lambda chi h t x)
def sourcePi (c hbar mu Lambda : ℝ) (chi : Space → ℝ) (e h : ι → OneParticle)
    (t : ℝ) (x : Space) : PhysicalEnd :=
  piPhysical ι hbar e h (highProfiles ι c mu Lambda chi e t x) (highProfiles ι c mu Lambda chi h t x)
def sourcePhiConjugate (c hbar mu Lambda : ℝ) (chi : Space → ℝ) (e h : ι → OneParticle)
    (t : ℝ) (x : Space) : PhysicalEnd :=
  phiConjugatePhysical ι c hbar e h (lowProfiles ι c mu Lambda chi e t x) (lowProfiles ι c mu Lambda chi h t x)
def sourcePiConjugate (c hbar mu Lambda : ℝ) (chi : Space → ℝ) (e h : ι → OneParticle)
    (t : ℝ) (x : Space) : PhysicalEnd :=
  piConjugatePhysical ι hbar e h (highProfiles ι c mu Lambda chi e t x) (highProfiles ι c mu Lambda chi h t x)

/-- Genuine degree-zero physical tensor vacuum, not defined through Hcore
or an occupation map, and independent of the finite mode families. -/
def finiteVacuum : FiniteFock :=
  DFinsupp.single 0 ⟨symTensor 0 (fun i => Fin.elim0 i),symTensor_mem 0 _⟩
def jointVacuumFinite : JointFinite := finiteVacuum ⊗ₜ[ℂ] finiteVacuum
def physicalVacuum : ChargedFock := jointEmbedding jointVacuumFinite

def trueVacuumExpectation (c hbar mu Phi : ℝ) (e h : ι → OneParticle)
    (u v w z : ι → ℂ) : ℂ :=
  inner ℂ physicalVacuum
    (jointEmbedding (rawReducedPhysical ι c hbar mu Phi e h u v w z jointVacuumFinite))

/-- Normal ordering uses the actual physical vacuum expectation, not a
scalar defined by the desired finite coefficient/Hcore equality. -/
def normalReducedPhysical (c hbar mu Phi : ℝ) (e h : ι → OneParticle)
    (u v w z : ι → ℂ) : PhysicalEnd :=
  rawReducedPhysical ι c hbar mu Phi e h u v w z -
    trueVacuumExpectation ι c hbar mu Phi e h u v w z • LinearMap.id

/-- Coordinate sums used ONLY to derive the physical modal-core law. -/
def a (u : ι → ℂ) : CoreEnd ι := ∑ i,u i • ActualQuadraticCore.lowering ι true i
def ad (u : ι → ℂ) : CoreEnd ι := ∑ i,u i • ActualQuadraticCore.raising ι true i
def b (v : ι → ℂ) : CoreEnd ι := ∑ j,v j • ActualQuadraticCore.lowering ι false j
def bd (v : ι → ℂ) : CoreEnd ι := ∑ j,v j • ActualQuadraticCore.raising ι false j

def phiCore (c hbar : ℝ) (u v : ι → ℂ) : CoreEnd ι :=
  ((c:ℂ)*(sigma hbar:ℂ)) • (a ι u + bd ι (conjugateProfile ι v))
def phiConjugateCore (c hbar : ℝ) (u v : ι → ℂ) : CoreEnd ι :=
  ((c:ℂ)*(sigma hbar:ℂ)) • (ad ι (conjugateProfile ι u) + b ι v)
def piCore (hbar : ℝ) (w z : ι → ℂ) : CoreEnd ι :=
  (Complex.I*(sigma hbar:ℂ)) • (ad ι (conjugateProfile ι w) - b ι z)
def piConjugateCore (hbar : ℝ) (w z : ι → ℂ) : CoreEnd ι :=
  (-Complex.I*(sigma hbar:ℂ)) • (a ι w - bd ι (conjugateProfile ι z))
def rawReducedCore (c hbar mu Phi : ℝ) (u v w z : ι → ℂ) : CoreEnd ι :=
  (4/c^2*Phi:ℂ) • (piCore ι hbar w z * piConjugateCore ι hbar w z -
    (mu^2/(2*c^2):ℂ) • (phiConjugateCore ι c hbar u v * phiCore ι c hbar u v))

private theorem phi_intertwining (c hbar : ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (u v : ι → ℂ) (x : Core ι) :
    physicalCore e h (phiCore ι c hbar u v x)=phiPhysical ι c hbar e h u v (physicalCore e h x) := by
  simp (config := {congrConsts := false}) only [phiCore,phiPhysical,a,bd,conjugateProfile,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.sum_apply,map_smul,map_add,map_sum,
    annihilateA_core_intertwining e h he,createB_core_intertwining]
private theorem phiConjugate_intertwining (c hbar : ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (u v : ι → ℂ) (x : Core ι) :
    physicalCore e h (phiConjugateCore ι c hbar u v x)=
      phiConjugatePhysical ι c hbar e h u v (physicalCore e h x) := by
  simp (config := {congrConsts := false}) only [phiConjugateCore,phiConjugatePhysical,ad,b,conjugateProfile,
    LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sum_apply,map_smul,map_add,map_sum,
    createA_core_intertwining,annihilateB_core_intertwining e h hh]
private theorem pi_intertwining (hbar : ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (w z : ι → ℂ) (x : Core ι) :
    physicalCore e h (piCore ι hbar w z x)=piPhysical ι hbar e h w z (physicalCore e h x) := by
  simp (config := {congrConsts := false}) only [piCore,piPhysical,ad,b,conjugateProfile,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.sum_apply,map_smul,map_sub,map_sum,
    createA_core_intertwining,annihilateB_core_intertwining e h hh]
private theorem piConjugate_intertwining (hbar : ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (w z : ι → ℂ) (x : Core ι) :
    physicalCore e h (piConjugateCore ι hbar w z x)=
      piConjugatePhysical ι hbar e h w z (physicalCore e h x) := by
  simp (config := {congrConsts := false}) only [piConjugateCore,piConjugatePhysical,a,bd,conjugateProfile,
    LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.sum_apply,map_smul,map_sub,map_sum,
    annihilateA_core_intertwining e h he,createB_core_intertwining]

theorem raw_reduced_intertwining (c hbar mu Phi : ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (u v w z : ι → ℂ) (x : Core ι) :
    physicalCore e h (rawReducedCore ι c hbar mu Phi u v w z x)=
      rawReducedPhysical ι c hbar mu Phi e h u v w z (physicalCore e h x) := by
  simp (config := {congrConsts := false}) only [rawReducedCore,rawReducedPhysical,LinearMap.smul_apply,LinearMap.sub_apply,
    Module.End.mul_apply,map_smul,map_sub,phi_intertwining ι c hbar e h he hh,
    phiConjugate_intertwining ι c hbar e h he hh,pi_intertwining ι hbar e h he hh,
    piConjugate_intertwining ι hbar e h he hh]

private theorem b_bd_reorder (v w : ι → ℂ) :
    b ι v * bd ι w = bd ι w * b ι v + (∑ j,v j*w j) • LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp (config := {congrConsts := false}) only [b,bd,Module.End.mul_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,LinearMap.add_apply,LinearMap.id_apply,Finset.sum_smul]
  have h : ∀ i j,ActualQuadraticCore.lowering ι false i
      (ActualQuadraticCore.raising ι false j x) =
      ActualQuadraticCore.raising ι false j (ActualQuadraticCore.lowering ι false i x) +
        (if i=j then x else 0) := by
    intro i j
    by_cases hij : i=j
    · subst j
      simpa (config := {congrConsts := false}) only [if_pos rfl] using ActualDysonCCR.CanonicalCommutator.lowering_raising_same ι false i x
    · rw [if_neg hij,add_zero]
      exact ActualDysonCCR.CanonicalCommutator.lowering_raising_other ι
        (by intro he; exact hij (congrArg Prod.snd he)) x
  simp only [h,smul_add,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  · simp only [smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]

/-- Raw versus normally ordered shapes, before physical constants. -/
def rawShape (mu : ℝ) (u v w z : ι → ℂ) : CoreEnd ι :=
  (ad ι (conjugateProfile ι w)-b ι z)*(a ι w-bd ι (conjugateProfile ι z)) -
    (mu^2/2:ℂ) • ((ad ι (conjugateProfile ι u)+b ι v)*(a ι u+bd ι (conjugateProfile ι v)))
def orderedShape (mu : ℝ) (u v w z : ι → ℂ) : CoreEnd ι :=
  ad ι (conjugateProfile ι w)*a ι w + bd ι (conjugateProfile ι z)*b ι z -
    ad ι (conjugateProfile ι w)*bd ι (conjugateProfile ι z) - b ι z*a ι w -
    (mu^2/2:ℂ) • (ad ι (conjugateProfile ι u)*a ι u +
      bd ι (conjugateProfile ι v)*b ι v +
      ad ι (conjugateProfile ι u)*bd ι (conjugateProfile ι v) + b ι v*a ι u)
def contractionScalar (mu : ℝ) (v z : ι → ℂ) : ℂ :=
  (∑ j,z j*star (z j))-(mu^2/2:ℂ)*(∑ j,v j*star (v j))

theorem raw_shape_normal_order (mu : ℝ) (u v w z : ι → ℂ) :
    rawShape ι mu u v w z = orderedShape ι mu u v w z +
      contractionScalar ι mu v z • LinearMap.id := by
  have hz (v w : ι → ℂ) (x : Core ι) :
      b ι v (bd ι w x) = bd ι w (b ι v x) + (∑ j,v j*w j) • x := by
    exact congrArg (fun L : CoreEnd ι => L x) (b_bd_reorder ι v w)
  apply LinearMap.ext
  intro x
  simp only [rawShape,orderedShape,contractionScalar,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,Module.End.mul_apply,
    map_add,map_sub,map_smul,hz,conjugateProfile]
  module

private theorem sigma_square {hbar : ℝ} (hhbar : 0≤hbar) :
    (sigma hbar:ℂ)^2=(hbar:ℂ)/2 := by
  have hs := congrArg (fun r : ℝ => (r:ℂ)) (Real.sq_sqrt (show 0≤hbar/2 by positivity))
  simpa (config := {congrConsts := false}) only [sigma,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_ofNat] using hs

private theorem pi_gain {c hbar : ℝ} (hc : c≠0) (hhbar : 0≤hbar) (Phi : ℝ) :
    (4/c^2*Phi:ℂ)*((Complex.I*(sigma hbar:ℂ))*(-Complex.I*(sigma hbar:ℂ))) =
      (prefactor c hbar:ℂ)*(Phi:ℂ) := by
  have hc' : (c:ℂ)≠0 := by exact_mod_cast hc
  have hs : (Complex.I*(sigma hbar:ℂ))*(-Complex.I*(sigma hbar:ℂ))=(sigma hbar:ℂ)^2 := by
    calc
      _ = -(Complex.I^2)*(sigma hbar:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hs,sigma_square hhbar]
  unfold prefactor
  push_cast
  field_simp [hc']
  <;> ring
private theorem mass_gain {c hbar : ℝ} (hc : c≠0) (hhbar : 0≤hbar) (mu Phi : ℝ) :
    (4/c^2*Phi:ℂ)*((mu^2/(2*c^2):ℂ)*
      (((c:ℂ)*(sigma hbar:ℂ))*((c:ℂ)*(sigma hbar:ℂ)))) =
      ((prefactor c hbar:ℂ)*(Phi:ℂ))*(mu^2/2:ℂ) := by
  have hc' : (c:ℂ)≠0 := by exact_mod_cast hc
  have hs : ((c:ℂ)*(sigma hbar:ℂ))*((c:ℂ)*(sigma hbar:ℂ))=
      (c:ℂ)^2*(sigma hbar:ℂ)^2 := by ring
  rw [hs,sigma_square hhbar]
  unfold prefactor
  push_cast
  field_simp [hc']
  <;> ring

theorem raw_core_factorization {c hbar : ℝ} (hc : c≠0) (hhbar : 0≤hbar)
    (mu Phi : ℝ) (u v w z : ι → ℂ) :
    rawReducedCore ι c hbar mu Phi u v w z =
      ((prefactor c hbar:ℂ)*(Phi:ℂ)) • rawShape ι mu u v w z := by
  apply LinearMap.ext
  intro x
  simp only [rawReducedCore,piCore,piConjugateCore,phiCore,phiConjugateCore,rawShape,
    LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,
    map_smul,map_sub,map_add,smul_sub,smul_add,smul_smul]
  have hp := pi_gain hc hhbar Phi
  have hm := mass_gain hc hhbar mu Phi
  simp only [div_eq_mul_inv,inv_pow,mul_inv_rev] at hp hm
  ring_nf at hp hm
  match_scalars
  all_goals first | (linear_combination hp; done) | (linear_combination -hp; done) |
    (linear_combination hm; done) | (linear_combination -hm; done) | ring

def vacuumScalar (c hbar mu Phi : ℝ) (v z : ι → ℂ) : ℂ :=
  ((prefactor c hbar:ℂ)*(Phi:ℂ))*contractionScalar ι mu v z

theorem raw_core_ordered {c hbar : ℝ} (hc : c≠0) (hhbar : 0≤hbar)
    (mu Phi : ℝ) (u v w z : ι → ℂ) :
    rawReducedCore ι c hbar mu Phi u v w z =
      ((prefactor c hbar:ℂ)*(Phi:ℂ)) • orderedShape ι mu u v w z +
        vacuumScalar ι c hbar mu Phi v z • LinearMap.id := by
  rw [raw_core_factorization ι hc hhbar,raw_shape_normal_order]
  simp (config := {congrConsts := false}) only [smul_add,smul_smul,vacuumScalar]

/-- Canonical vacuum only used AFTER the independent physical degree-zero
vacuum has been specified. -/
def coreVacuum : Core ι := Finsupp.single (0,0) 1

private theorem finite_occupation_zero (q : ι → OneParticle) : finiteOccupation q 0=finiteVacuum := by
  have he : (fun i : Fin 0 => q (Fin.elim0 i))=(fun i : Fin 0 => (Fin.elim0 i : OneParticle)) :=
    Subsingleton.elim _ _
  calc
    _ = finiteWord q 0 (fun i => Fin.elim0 i) :=
      (finite_word_eq_occupation q 0 (fun i => Fin.elim0 i) 0
        (by simp (config := {congrConsts := false}) [ActualGaussianCore.weight]) (by intro i; simp (config := {congrConsts := false}) [colorCount])).symm
    _ = _ := by
      simp (config := {congrConsts := false}) only [finiteWord,finiteVacuum,normalizedWord,normalization,
        stabilizer_card_colors,colorCount,Finset.univ_eq_empty,Finset.sum_empty,Nat.factorial_zero,
        Finset.prod_const_one,Nat.cast_one,div_self (by norm_num : (1:ℝ)≠0),
        Real.sqrt_one,Complex.ofReal_one,one_smul,he]

theorem physical_core_vacuum (e h : ι → OneParticle) :
    physicalCore e h (coreVacuum ι)=jointVacuumFinite := by
  rw [coreVacuum,physical_core_single,one_smul]
  unfold jointOccupation jointVacuumFinite
  rw [finite_occupation_zero,finite_occupation_zero]

theorem physical_vacuum_eq_W (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) :
    physicalVacuum=W e h he hh (ActualGaussianCore.inclusion ι (coreVacuum ι)) := by
  rw [W_core,physical_core_vacuum]
  rfl

theorem physical_vacuum_norm (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) : ‖physicalVacuum‖=1 := by
  calc
    _ = ‖W e h he hh (ActualGaussianCore.inclusion ι (coreVacuum ι))‖ :=
      congrArg norm (physical_vacuum_eq_W ι e h he hh)
    _ = ‖ActualGaussianCore.inclusion ι (coreVacuum ι)‖ :=
      LinearIsometry.norm_map (f:=W e h he hh) _
    _ = ‖(lp.single 2 (0,0) (1:ℂ) : ActualGaussianCore.Hilbert ι)‖ :=
      congrArg (fun q : ActualGaussianCore.Hilbert ι => ‖q‖)
        (show ActualGaussianCore.inclusion ι (coreVacuum ι) =
          (lp.single 2 (0,0) (1:ℂ) : ActualGaussianCore.Hilbert ι) from
          ActualDysonEvolution.inclusion_single ι (0,0) (1:ℂ))
    _ = ‖(1:ℂ)‖ := lp.norm_single (E:=fun _ : ActualGaussianCore.Occ ι × ActualGaussianCore.Occ ι => ℂ) (show (0:ENNReal) < 2 by norm_num) (0,0) (1:ℂ)
    _ = 1 := norm_one

private theorem core_vacuum_pairing (x : Core ι) :
    inner ℂ (ActualGaussianCore.inclusion ι (coreVacuum ι))
      (ActualGaussianCore.inclusion ι x)=x (0,0) := by
  rw [coreVacuum,ActualDysonEvolution.inclusion_single,lp.inner_single_left]
  simp (config := {congrConsts := false}) only [RCLike.inner_apply,starRingEnd_apply,star_one,one_mul,mul_one,ActualGaussianCore.inclusion_apply]

private theorem root_zero : ActualGaussianCore.root 0=0 := by
  change (Real.sqrt ((0:ℕ):ℝ):ℂ)=0
  norm_num
private theorem a_vacuum (u : ι → ℂ) : a ι u (coreVacuum ι)=0 := by
  have hl : ∀ i,ActualQuadraticCore.lowering ι true i (coreVacuum ι)=0 := by
    intro i
    simp (config := {congrConsts := false}) only [coreVacuum,ActualQuadraticCore.lowering,Finsupp.linearCombination_single,
      one_smul,ActualQuadraticCore.entry,if_pos rfl,if_true,Pi.zero_apply,root_zero,zero_smul]
  simp (config := {congrConsts := false}) only [a,LinearMap.sum_apply,LinearMap.smul_apply,hl,smul_zero,Finset.sum_const_zero]
private theorem ad_zero_coordinate (u : ι → ℂ) (x : Core ι) : ad ι u x (0,0)=0 := by
  simp (config := {congrConsts := false}) only [ad,LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.coe_finset_sum,Finset.sum_apply,Finsupp.smul_apply,
    ActualQuadraticCore.raising_coordinate,ActualQuadraticCore.entry,if_pos rfl,if_true,
    Pi.zero_apply,root_zero,zero_mul,smul_eq_mul,mul_zero,Finset.sum_const_zero]
private theorem bd_zero_coordinate (v : ι → ℂ) (x : Core ι) : bd ι v x (0,0)=0 := by
  simp (config := {congrConsts := false}) only [bd,LinearMap.sum_apply,LinearMap.smul_apply,Finsupp.coe_finset_sum,Finset.sum_apply,Finsupp.smul_apply,
    ActualQuadraticCore.raising_coordinate,ActualQuadraticCore.entry,Bool.false_eq_true,if_false,
    Pi.zero_apply,root_zero,zero_mul,smul_eq_mul,mul_zero,Finset.sum_const_zero]

private theorem ordered_vacuum_coordinate (mu : ℝ) (u v w z : ι → ℂ) :
    orderedShape ι mu u v w z (coreVacuum ι) (0,0)=0 := by
  simp (config := {congrConsts := false}) only [orderedShape,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.mul_apply,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,
    ad_zero_coordinate,bd_zero_coordinate,a_vacuum,map_zero,Finsupp.zero_apply,
    smul_eq_mul,mul_zero,add_zero,zero_add,sub_zero,zero_sub]

private theorem W_inner_return (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h)
    (x y : ActualGaussianCore.Hilbert ι) :
    inner ℂ (W e h he hh x) (W e h he hh y) = inner ℂ x y := by
  -- Fix the module structures to those consumed by the general inner-product law.
  letI : Module ℂ (ActualGaussianCore.Hilbert ι) :=
    (inferInstanceAs (InnerProductSpace ℂ (ActualGaussianCore.Hilbert ι))).toNormedSpace.toModule
  letI : Module ℂ ChargedFock :=
    (inferInstanceAs (InnerProductSpace ℂ ChargedFock)).toNormedSpace.toModule
  let J : ActualGaussianCore.Hilbert ι →ₗᵢ[ℂ] ChargedFock :=
    { toFun := fun v => W e h he hh v
      map_add' := fun v w => map_add (W e h he hh).toLinearMap v w
      map_smul' := fun z v => map_smul (W e h he hh).toLinearMap z v
      norm_map' := fun v => LinearIsometry.norm_map (W e h he hh) v }
  exact LinearIsometry.inner_map_map (𝕜:=ℂ) (f:=J) x y

theorem true_vacuum_expectation {c hbar : ℝ} (hc : c≠0) (hhbar : 0≤hbar)
    (mu Phi : ℝ) (e h : ι → OneParticle) (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h)
    (u v w z : ι → ℂ) :
    trueVacuumExpectation ι c hbar mu Phi e h u v w z=vacuumScalar ι c hbar mu Phi v z := by
  have hr : jointEmbedding (rawReducedPhysical ι c hbar mu Phi e h u v w z jointVacuumFinite)=
      W e h he hh (ActualGaussianCore.inclusion ι (rawReducedCore ι c hbar mu Phi u v w z (coreVacuum ι))) := by
    calc
      _ = jointEmbedding (rawReducedPhysical ι c hbar mu Phi e h u v w z
          (physicalCore e h (coreVacuum ι))) :=
        congrArg (fun tensor : JointFinite => jointEmbedding (rawReducedPhysical ι c hbar mu Phi e h u v w z tensor))
          (physical_core_vacuum ι e h).symm
      _ = jointEmbedding (physicalCore e h (rawReducedCore ι c hbar mu Phi u v w z (coreVacuum ι))) :=
        congrArg jointEmbedding (raw_reduced_intertwining ι c hbar mu Phi e h he hh u v w z (coreVacuum ι)).symm
      _ = _ := (W_core e h he hh _).symm
  change inner ℂ physicalVacuum
    (jointEmbedding (rawReducedPhysical ι c hbar mu Phi e h u v w z jointVacuumFinite)) = _
  calc
    _ = inner ℂ (W e h he hh (ActualGaussianCore.inclusion ι (coreVacuum ι)))
        (W e h he hh (ActualGaussianCore.inclusion ι (rawReducedCore ι c hbar mu Phi u v w z (coreVacuum ι)))) :=
      congrArg₂ (inner ℂ) (physical_vacuum_eq_W ι e h he hh) hr
    _ = inner ℂ (ActualGaussianCore.inclusion ι (coreVacuum ι))
        (ActualGaussianCore.inclusion ι (rawReducedCore ι c hbar mu Phi u v w z (coreVacuum ι))) :=
      W_inner_return ι e h he hh _ _
    _ = rawReducedCore ι c hbar mu Phi u v w z (coreVacuum ι) (0,0) := core_vacuum_pairing ι _
    _ = _ := by
      rw [raw_core_ordered ι hc hhbar]
      simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,Finsupp.add_apply,
        Finsupp.smul_apply,smul_eq_mul]
      rw [ordered_vacuum_coordinate]
      simp only [mul_zero,zero_add,coreVacuum,Finsupp.single_eq_same,mul_one]

/-- Actual physical normal ordering on EVERY canonical modal-core input.
The vacuum scalar on the left is its TRUE free-vacuum expectation. -/
theorem normal_reduced_modal_return {c hbar : ℝ} (hc : c≠0) (hhbar : 0≤hbar)
    (mu Phi : ℝ) (e h : ι → OneParticle) (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h)
    (u v w z : ι → ℂ) (x : Core ι) :
    normalReducedPhysical ι c hbar mu Phi e h u v w z (physicalCore e h x)=
      physicalCore e h (((prefactor c hbar:ℂ)*(Phi:ℂ)) • orderedShape ι mu u v w z x) := by
  rw [normalReducedPhysical,true_vacuum_expectation ι hc hhbar mu Phi e h he hh]
  simp (config := {congrConsts := false}) only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply]
  rw [← raw_reduced_intertwining ι c hbar mu Phi e h he hh,
    raw_core_ordered ι hc hhbar]
  simp (config := {congrConsts := false}) only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul]
  module

private theorem sum_product (L R : ι → CoreEnd ι) (u v : ι → ℂ) :
    (∑ i,u i • L i)*(∑ j,v j • R j)=
      ∑ i,∑ j,(u i*v j) • (L i*R j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_smul_comm]
private theorem ad_a_sum (u v : ι → ℂ) :
    ad ι u*a ι v=∑ i,∑ j,(u i*v j) •
      (ActualQuadraticCore.raising ι true i*ActualQuadraticCore.lowering ι true j) :=
  sum_product ι _ _ u v
private theorem bd_b_sum (u v : ι → ℂ) :
    bd ι u*b ι v=∑ i,∑ j,(u i*v j) •
      (ActualQuadraticCore.raising ι false i*ActualQuadraticCore.lowering ι false j) :=
  sum_product ι _ _ u v
private theorem ad_bd_sum (u v : ι → ℂ) :
    ad ι u*bd ι v=∑ i,∑ j,(u i*v j) •
      (ActualQuadraticCore.raising ι true i*ActualQuadraticCore.raising ι false j) :=
  sum_product ι _ _ u v
private theorem b_a_sum (v u : ι → ℂ) :
    b ι v*a ι u=∑ i,∑ j,(v j*u i) •
      (ActualQuadraticCore.lowering ι false j*ActualQuadraticCore.lowering ι true i) := by
  rw [b,a,sum_product,Finset.sum_comm]

/-- Independently computed coefficients of the normally ordered shapes. -/
def shapeA (mu : ℝ) (u w : ι → ℂ) (i j : ι) : ℂ :=
  star (w i)*w j-(mu^2/2:ℂ)*star (u i)*u j
def shapeB (mu : ℝ) (v z : ι → ℂ) (i j : ι) : ℂ :=
  star (z i)*z j-(mu^2/2:ℂ)*star (v i)*v j
def shapeC (mu : ℝ) (u v w z : ι → ℂ) (i j : ι) : ℂ :=
  -(star (w i)*star (z j)+(mu^2/2:ℂ)*star (u i)*star (v j))
def shapeD (mu : ℝ) (u v w z : ι → ℂ) (i j : ι) : ℂ :=
  -(w i*z j+(mu^2/2:ℂ)*u i*v j)

private theorem shape_annihilator (mu : ℝ) (u v w z : ι → ℂ) (i j : ι) :
    star (shapeC ι mu u v w z i j)=shapeD ι mu u v w z i j := by
  simp only [shapeC,shapeD,star_neg,star_add,star_mul,star_star,
    star_div₀,star_pow,star_ofNat,Complex.star_def,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring
private theorem ordered_shape_expanded (mu : ℝ) (u v w z : ι → ℂ) :
    orderedShape ι mu u v w z =
      (∑ i,∑ j,shapeA ι mu u w i j •
        (ActualQuadraticCore.raising ι true i*ActualQuadraticCore.lowering ι true j)) +
      (∑ i,∑ j,shapeB ι mu v z i j •
        (ActualQuadraticCore.raising ι false i*ActualQuadraticCore.lowering ι false j)) +
      (∑ i,∑ j,shapeC ι mu u v w z i j •
        (ActualQuadraticCore.raising ι true i*ActualQuadraticCore.raising ι false j)) +
      (∑ i,∑ j,shapeD ι mu u v w z i j •
        (ActualQuadraticCore.lowering ι false j*ActualQuadraticCore.lowering ι true i)) := by
  have hc1 : ∀ i j,z j*w i=w i*z j := by intro i j; ring
  have hc2 : ∀ i j,v j*u i=u i*v j := by intro i j; ring
  apply LinearMap.ext
  intro x
  simp only [orderedShape,ad_a_sum,bd_b_sum,ad_bd_sum,b_a_sum,
    LinearMap.sum_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    shapeA,shapeB,shapeC,shapeD,conjugateProfile,Finset.smul_sum,
    smul_add,sub_smul,add_smul,neg_smul,smul_smul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,hc1,hc2,mul_assoc]
  module

private theorem gain_star (c hbar Phi : ℝ) :
    star ((prefactor c hbar:ℂ)*(Phi:ℂ))=(prefactor c hbar:ℂ)*(Phi:ℂ) := by
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
  ring
/-- This finite comparison is performed only AFTER the independently
specified physical fields, vacuum, correction and modal normal-order law. -/
theorem source_Qcore_eq_ordered (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) (x : Space) :
    normalOrderedFieldPolynomial ι c hbar mu Lambda chi Phi e h t x =
      ((prefactor c hbar:ℂ)*(Phi x:ℂ)) • orderedShape ι mu
        (lowProfiles ι c mu Lambda chi e t x) (lowProfiles ι c mu Lambda chi h t x)
        (highProfiles ι c mu Lambda chi e t x) (highProfiles ι c mu Lambda chi h t x) := by
  let u := lowProfiles ι c mu Lambda chi e t x
  let v := lowProfiles ι c mu Lambda chi h t x
  let w := highProfiles ι c mu Lambda chi e t x
  let z := highProfiles ι c mu Lambda chi h t x
  let gain : ℂ := (prefactor c hbar:ℂ)*(Phi x:ℂ)
  have hn : spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x none •
      ActualQuadraticCore.monomial ι none=0 := by
    change (0:ℂ) • LinearMap.id=0
    exact zero_smul _ _
  have hA : ∀ i j,spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x (some (.numberA,i,j)) •
      ActualQuadraticCore.monomial ι (some (.numberA,i,j))=
      (gain*shapeA ι mu u w i j) •
        (ActualQuadraticCore.raising ι true i*ActualQuadraticCore.lowering ι true j) := by
    intro i j
    change numberSpatialDensity c hbar mu Lambda chi Phi (e i) (e j) t x • _ = _
    congr 1
    all_goals unfold numberSpatialDensity shapeA gain u w lowProfiles highProfiles
    all_goals ring
  have hB : ∀ i j,spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x (some (.numberB,i,j)) •
      ActualQuadraticCore.monomial ι (some (.numberB,i,j))=
      (gain*shapeB ι mu v z i j) •
        (ActualQuadraticCore.raising ι false i*ActualQuadraticCore.lowering ι false j) := by
    intro i j
    change numberSpatialDensity c hbar mu Lambda chi Phi (h i) (h j) t x • _ = _
    congr 1
    all_goals unfold numberSpatialDensity shapeB gain v z lowProfiles highProfiles
    all_goals ring
  have hC : ∀ i j,spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x (some (.pairCreate,i,j)) •
      ActualQuadraticCore.monomial ι (some (.pairCreate,i,j))=
      (gain*shapeC ι mu u v w z i j) •
        (ActualQuadraticCore.raising ι true i*ActualQuadraticCore.raising ι false j) := by
    intro i j
    change pairSpatialDensity c hbar mu Lambda chi Phi (e i) (h j) t x • _ = _
    congr 1
    unfold pairSpatialDensity shapeC gain u v w z lowProfiles highProfiles
    ring
  have hD : ∀ i j,spatialAlphabetCoefficient ι c hbar mu Lambda chi Phi e h t x (some (.pairAnnihilate,i,j)) •
      ActualQuadraticCore.monomial ι (some (.pairAnnihilate,i,j))=
      (gain*shapeD ι mu u v w z i j) •
        (ActualQuadraticCore.lowering ι false j*ActualQuadraticCore.lowering ι true i) := by
    intro i j
    change star (pairSpatialDensity c hbar mu Lambda chi Phi (e i) (h j) t x) • _ = _
    have hc : pairSpatialDensity c hbar mu Lambda chi Phi (e i) (h j) t x=
        gain*shapeC ι mu u v w z i j := by
      unfold pairSpatialDensity shapeC gain u v w z lowProfiles highProfiles
      ring
    rw [hc,star_mul,gain_star,shape_annihilator]
    change (shapeD ι mu u v w z i j*gain) • _ = (gain*shapeD ι mu u v w z i j) • _
    rw [mul_comm]
    rfl
  unfold normalOrderedFieldPolynomial
  rw [Fintype.sum_option]
  simp (config := {congrConsts := false}) only [Fintype.sum_prod_type]
  have hk : (Finset.univ : Finset ActualQuadraticCore.Kind)=
      {.numberA,.numberB,.pairCreate,.pairAnnihilate} := by decide
  rw [hk]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [hn,hA,hB,hC,hD,zero_add,add_zero]
  rw [ordered_shape_expanded]
  simp (config := {congrConsts := false}) only [smul_add,Finset.smul_sum,smul_smul]
  abel

/-- EXACT P6373 equation(3) normal-ordering node, every SAME canonical core
input: physical phi/pi normal ordering = independently fixed spatial Qcore. -/
theorem source_normal_ordering_core_return {c hbar : ℝ} (hc : c≠0) (hhbar : 0≤hbar)
    (mu Lambda : ℝ) (chi Phi : Space → ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (t : ℝ) (x : Space) (q : Core ι) :
    normalReducedPhysical ι c hbar mu (Phi x) e h
      (lowProfiles ι c mu Lambda chi e t x) (lowProfiles ι c mu Lambda chi h t x)
      (highProfiles ι c mu Lambda chi e t x) (highProfiles ι c mu Lambda chi h t x)
        (physicalCore e h q)=
      physicalCore e h (normalOrderedFieldPolynomial ι c hbar mu Lambda chi Phi e h t x q) := by
  rw [normal_reduced_modal_return ι hc hhbar mu (Phi x) e h he hh,source_Qcore_eq_ordered]
  rfl

private theorem phi_conjugate_core_pairing (c hbar : ℝ) (u v : ι → ℂ) (x y : Core ι) :
    inner ℂ (ActualGaussianCore.inclusion ι (phiCore ι c hbar u v x))
      (ActualGaussianCore.inclusion ι y) =
    inner ℂ (ActualGaussianCore.inclusion ι x)
      (ActualGaussianCore.inclusion ι (phiConjugateCore ι c hbar u v y)) := by
  have hs (r : ℝ) : star (r:ℂ)=(r:ℂ) := Complex.conj_ofReal r
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  simp only [phiCore,phiConjugateCore,a,ad,b,bd,conjugateProfile,LinearMap.smul_apply,
    LinearMap.add_apply,LinearMap.sum_apply,map_smul,map_add,map_sum,
    inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,sum_inner,inner_sum,
    ActualDysonEvolution.lowering_raising_inner,ActualDysonEvolution.raising_lowering_inner,
    starRingEnd_apply,star_mul,star_star,hs,hi]
  ring

private theorem pi_conjugate_core_pairing (hbar : ℝ) (w z : ι → ℂ) (x y : Core ι) :
    inner ℂ (ActualGaussianCore.inclusion ι (piCore ι hbar w z x))
      (ActualGaussianCore.inclusion ι y) =
    inner ℂ (ActualGaussianCore.inclusion ι x)
      (ActualGaussianCore.inclusion ι (piConjugateCore ι hbar w z y)) := by
  have hs (r : ℝ) : star (r:ℂ)=(r:ℂ) := Complex.conj_ofReal r
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  simp only [piCore,piConjugateCore,a,ad,b,bd,conjugateProfile,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearMap.sum_apply,map_smul,map_sub,map_sum,
    inner_smul_left,inner_smul_right,inner_sub_left,inner_sub_right,sum_inner,inner_sum,
    ActualDysonEvolution.lowering_raising_inner,ActualDysonEvolution.raising_lowering_inner,
    starRingEnd_apply,star_mul,star_star,hs,hi]
  ring

/-- The independently specified conjugate polynomial has the actual Hilbert
adjoint PAIRING on the modal finite-particle core. No ambient domain claim. -/
theorem phi_conjugate_modal_pairing (c hbar : ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (u v : ι → ℂ) (x y : Core ι) :
    inner ℂ (jointEmbedding (phiPhysical ι c hbar e h u v (physicalCore e h x)))
      (jointEmbedding (physicalCore e h y)) =
    inner ℂ (jointEmbedding (physicalCore e h x))
      (jointEmbedding (phiConjugatePhysical ι c hbar e h u v (physicalCore e h y))) := by
  have hx : jointEmbedding (phiPhysical ι c hbar e h u v (physicalCore e h x)) =
      W e h he hh (ActualGaussianCore.inclusion ι (phiCore ι c hbar u v x)) :=
    (congrArg jointEmbedding (phi_intertwining ι c hbar e h he hh u v x).symm).trans (W_core e h he hh _).symm
  have hy : jointEmbedding (phiConjugatePhysical ι c hbar e h u v (physicalCore e h y)) =
      W e h he hh (ActualGaussianCore.inclusion ι (phiConjugateCore ι c hbar u v y)) :=
    (congrArg jointEmbedding (phiConjugate_intertwining ι c hbar e h he hh u v y).symm).trans (W_core e h he hh _).symm
  calc
    _ = inner ℂ (W e h he hh (ActualGaussianCore.inclusion ι (phiCore ι c hbar u v x)))
        (W e h he hh (ActualGaussianCore.inclusion ι y)) :=
      congrArg₂ (inner ℂ) hx (W_core e h he hh y).symm
    _ = inner ℂ (ActualGaussianCore.inclusion ι (phiCore ι c hbar u v x)) (ActualGaussianCore.inclusion ι y) :=
      W_inner_return ι e h he hh _ _
    _ = inner ℂ (ActualGaussianCore.inclusion ι x) (ActualGaussianCore.inclusion ι (phiConjugateCore ι c hbar u v y)) :=
      phi_conjugate_core_pairing ι c hbar u v x y
    _ = inner ℂ (W e h he hh (ActualGaussianCore.inclusion ι x))
        (W e h he hh (ActualGaussianCore.inclusion ι (phiConjugateCore ι c hbar u v y))) :=
      (W_inner_return ι e h he hh (ActualGaussianCore.inclusion ι x)
        (ActualGaussianCore.inclusion ι (phiConjugateCore ι c hbar u v y))).symm
    _ = _ := congrArg₂ (inner ℂ) (W_core e h he hh x) hy.symm

theorem pi_conjugate_modal_pairing (hbar : ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (w z : ι → ℂ) (x y : Core ι) :
    inner ℂ (jointEmbedding (piPhysical ι hbar e h w z (physicalCore e h x)))
      (jointEmbedding (physicalCore e h y)) =
    inner ℂ (jointEmbedding (physicalCore e h x))
      (jointEmbedding (piConjugatePhysical ι hbar e h w z (physicalCore e h y))) := by
  have hx : jointEmbedding (piPhysical ι hbar e h w z (physicalCore e h x)) =
      W e h he hh (ActualGaussianCore.inclusion ι (piCore ι hbar w z x)) :=
    (congrArg jointEmbedding (pi_intertwining ι hbar e h he hh w z x).symm).trans (W_core e h he hh _).symm
  have hy : jointEmbedding (piConjugatePhysical ι hbar e h w z (physicalCore e h y)) =
      W e h he hh (ActualGaussianCore.inclusion ι (piConjugateCore ι hbar w z y)) :=
    (congrArg jointEmbedding (piConjugate_intertwining ι hbar e h he hh w z y).symm).trans (W_core e h he hh _).symm
  calc
    _ = inner ℂ (W e h he hh (ActualGaussianCore.inclusion ι (piCore ι hbar w z x)))
        (W e h he hh (ActualGaussianCore.inclusion ι y)) :=
      congrArg₂ (inner ℂ) hx (W_core e h he hh y).symm
    _ = inner ℂ (ActualGaussianCore.inclusion ι (piCore ι hbar w z x)) (ActualGaussianCore.inclusion ι y) :=
      W_inner_return ι e h he hh _ _
    _ = inner ℂ (ActualGaussianCore.inclusion ι x) (ActualGaussianCore.inclusion ι (piConjugateCore ι hbar w z y)) :=
      pi_conjugate_core_pairing ι hbar w z x y
    _ = inner ℂ (W e h he hh (ActualGaussianCore.inclusion ι x))
        (W e h he hh (ActualGaussianCore.inclusion ι (piConjugateCore ι hbar w z y))) :=
      (W_inner_return ι e h he hh (ActualGaussianCore.inclusion ι x)
        (ActualGaussianCore.inclusion ι (piConjugateCore ι hbar w z y))).symm
    _ = _ := congrArg₂ (inner ℂ) (W_core e h he hh x) hy.symm

/-- Source physical raw product uses the independently specified ACTUAL
phi/pi fields, not any coefficient array or canonical Hamiltonian. -/
def sourceRawReducedPhysical (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) (x : Space) : PhysicalEnd :=
  (4/c^2*Phi x:ℂ) •
    (sourcePi ι c hbar mu Lambda chi e h t x * sourcePiConjugate ι c hbar mu Lambda chi e h t x -
      (mu^2/(2*c^2):ℂ) •
        (sourcePhiConjugate ι c hbar mu Lambda chi e h t x * sourcePhi ι c hbar mu Lambda chi e h t x))

def sourceNormalOrderedPhysical (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) (x : Space) : PhysicalEnd :=
  sourceRawReducedPhysical ι c hbar mu Lambda chi Phi e h t x -
    (inner ℂ physicalVacuum
      (jointEmbedding (sourceRawReducedPhysical ι c hbar mu Lambda chi Phi e h t x jointVacuumFinite))) •
        LinearMap.id

private theorem source_normal_order_definition (c hbar mu Lambda : ℝ) (chi Phi : Space → ℝ)
    (e h : ι → OneParticle) (t : ℝ) (x : Space) :
    sourceNormalOrderedPhysical ι c hbar mu Lambda chi Phi e h t x =
      normalReducedPhysical ι c hbar mu (Phi x) e h
        (lowProfiles ι c mu Lambda chi e t x) (lowProfiles ι c mu Lambda chi h t x)
        (highProfiles ι c mu Lambda chi e t x) (highProfiles ι c mu Lambda chi h t x) := rfl

/-- Literal physical field density normal ordering equals P6375 Qcore on
ALL canonical core inputs, with genuine physical ladders/true vacuum. -/
theorem source_field_normal_ordering {c hbar : ℝ} (hc : c≠0) (hhbar : 0≤hbar)
    (mu Lambda : ℝ) (chi Phi : Space → ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (t : ℝ) (x : Space) (q : Core ι) :
    sourceNormalOrderedPhysical ι c hbar mu Lambda chi Phi e h t x (physicalCore e h q)=
      physicalCore e h (normalOrderedFieldPolynomial ι c hbar mu Lambda chi Phi e h t x q) := by
  rw [source_normal_order_definition]
  exact source_normal_ordering_core_return ι hc hhbar mu Lambda chi Phi e h he hh t x q

theorem source_field_normal_ordering_completed {c hbar : ℝ} (hc : c≠0) (hhbar : 0≤hbar)
    (mu Lambda : ℝ) (chi Phi : Space → ℝ) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (t : ℝ) (x : Space) (q : Core ι) :
    jointEmbedding (sourceNormalOrderedPhysical ι c hbar mu Lambda chi Phi e h t x (physicalCore e h q))=
      W e h he hh (ActualGaussianCore.inclusion ι
        (normalOrderedFieldPolynomial ι c hbar mu Lambda chi Phi e h t x q)) := by
  exact (congrArg jointEmbedding
    (source_field_normal_ordering ι hc hhbar mu Lambda chi Phi e h he hh t x q)).trans
    (W_core e h he hh _).symm
/-- The actual completed physical normal-ordered field action is Bochner
integrable. No unbounded ladder is transported as a bounded ambient operator. -/
theorem source_field_action_integrable {c hbar mu Lambda : ℝ}
    (hc : c≠0) (hhbar : 0≤hbar) (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k,0≤chi k ∧ chi k≤1) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (t : ℝ) (q : Core ι) :
    Integrable (fun x => jointEmbedding
      (sourceNormalOrderedPhysical ι c hbar mu Lambda chi Phi e h t x (physicalCore e h q))) := by
  have hi := normalOrderedFieldPolynomial_integrable ι (c:=c) (hbar:=hbar) hmu hLambda chi Phi hchi hPhi hchi01 e h t q
  have hj := (W e h he hh).toContinuousLinearMap.integrable_comp hi
  apply hj.congr
  exact Filter.Eventually.of_forall (fun x =>
    (source_field_normal_ordering_completed ι hc hhbar mu Lambda chi Phi e h he hh t x q).symm)

/-- EXACT integrated physical Hamiltonian return to the checked canonical
Hcore, with all pair terms and physical strength retained exactly once. -/
theorem source_physical_Hamiltonian_return {c hbar mu Lambda : ℝ}
    (hc : c≠0) (hhbar : 0≤hbar) (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi Phi : Space → ℝ) (hchi : Continuous chi) (hPhi : Integrable Phi)
    (hchi01 : ∀ k,0≤chi k ∧ chi k≤1) (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (t : ℝ) (q : Core ι) :
    (∫ x, jointEmbedding
      (sourceNormalOrderedPhysical ι c hbar mu Lambda chi Phi e h t x (physicalCore e h q))) =
      W e h he hh (ActualGaussianCore.inclusion ι
        (ActualQuadraticCore.Hcore ι (AE ι c hbar mu Lambda chi Phi e t)
          (BE ι c hbar mu Lambda chi Phi h t) (CE ι c hbar mu Lambda chi Phi e h t) 0 q)) := by
  calc
    _ = ∫ x, W e h he hh (ActualGaussianCore.inclusion ι
        (normalOrderedFieldPolynomial ι c hbar mu Lambda chi Phi e h t x q)) :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x =>
        source_field_normal_ordering_completed ι hc hhbar mu Lambda chi Phi e h he hh t x q))
    _ = _ := by
      rw [(W e h he hh).integral_comp_comm]
      exact congrArg (W e h he hh)
        (normalOrderedFieldPolynomial_integral ι hmu hLambda chi Phi hchi hPhi hchi01 e h t q)

end SixBirdsQGGR.Literature.ActualPhysicalNormalOrdering
end
