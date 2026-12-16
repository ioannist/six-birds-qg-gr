import SixBirdsQGGR.Literature.ActualSourceWordReturn
import SixBirdsQGGR.Literature.ActualConnectedSourceReturn

/-! Actual full-Core quadratic-field identities on the original physical operators.
P6474 keeps the frozen P6471 mathematical statements; ROOT qualification
receipts are recorded separately. Number-graph and evolution extensions are
separate returns and are not claimed by this module. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators TensorProduct InnerProductSpace Topology
open UniformSpace

namespace SixBirdsQGGR.Literature.ActualQuadraticFieldLaw
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators

local instance fieldSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) :=
  symmetricDegreeNormed n
local instance fieldSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) :=
  symmetricDegreeComplex n
local instance fieldCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) :=
  completedDegreeComplex n
local instance fieldCompletedNormed (n : ℕ) : NormedAddCommGroup (CompletedPower n) :=
  ActualSourceSecondTaylorExpansion.Homogeneity.homCompletedNormed n
local instance fieldFockNormed : NormedAddCommGroup Fock := physicalFockNormed
local instance fieldFockComplex : NormedSpace ℂ Fock := physicalFockComplex
local instance fieldFockModule : Module ℂ Fock := physicalFockModule
local instance fieldSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) :=
  physicalSectorInner n m
local instance fieldSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) :=
  physicalSectorComplex n m
local instance fieldSectorModule (n m : ℕ) : Module ℂ (Sector n m) :=
  physicalSectorModule n m
local instance fieldPairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance fieldPairModule : Module ℂ PairTensor := physicalPairModule
local instance fieldCoreModule : Module ℂ Core := domainCoreModule
local instance fieldDecidableNonzero (p : Index) (x : Fiber p) : Decidable (x ≠ 0) :=
  domainDecidableNonzero p x

def symVector {n : ℕ} (v : Fin n → OneParticle) : symmetricPower n :=
  ⟨symTensor n v, symTensor_mem n v⟩

/-- Extensionality for maps into ANY Hilbert target, on arbitrary physical
tensor lists. Unlike a two-mode word lemma this sees the whole sector. -/
theorem symmetric_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (L K : symmetricPower n →L[ℂ] E)
    (h : ∀ v : Fin n → OneParticle, L (symVector v) = K (symVector v)) : L = K := by
  let Q := (symmetricPower n).orthogonalProjection
  let M : Submodule ℂ (CompletedPower n) := ((L-K).comp Q).ker
  have hM : IsClosed (M : Set (CompletedPower n)) := ((L-K).comp Q).isClosed_ker
  have hs : Submodule.span ℂ (Set.range (symTensor n)) ≤ M := by
    apply Submodule.span_le.mpr
    rintro y ⟨v,rfl⟩
    change (L-K) (Q (symTensor n v)) = 0
    have hq : Q (symTensor n v) = symVector v :=
      (symmetricPower n).orthogonalProjection_mem_subspace_eq_self (symVector v)
    rw [hq,ContinuousLinearMap.sub_apply,h v,sub_self]
  have hc : symmetricPower n ≤ M := Submodule.topologicalClosure_minimal _ hs hM
  ext x
  have hx := hc x.property
  change (L-K) (Q (x : CompletedPower n)) = 0 at hx
  rw [(symmetricPower n).orthogonalProjection_mem_subspace_eq_self x] at hx
  exact sub_eq_zero.mp hx

theorem create_sym (n : ℕ) (f : OneParticle) (v : Fin n → OneParticle) :
    createDegree n f (symVector v) =
      (Real.sqrt (n+1:ℝ) : ℂ) • symVector (Fin.cons f v) := by
  apply Subtype.ext
  exact create_degree_symTensor n f v

theorem annihilate_sym (n : ℕ) (f : OneParticle) (v : Fin (n+1) → OneParticle) :
    annihilateDegree n f (symVector v) =
      ((Real.sqrt (n+1:ℝ) : ℂ)/(n+1:ℂ)) •
        ∑ j : Fin (n+1), inner ℂ f (v j) • symVector (deleteEntry v j) := by
  apply Subtype.ext
  change (annihilateDegree n f ⟨symTensor (n+1) v,symTensor_mem _ _⟩ :
    CompletedPower n) = _
  rw [annihilate_degree_as_contraction,prepend_adjoint_symTensor]
  simp (config := {congrConsts := false}) only [Submodule.coe_smul,Submodule.coe_sum,symVector,smul_smul]
  congr 1
  ring

theorem oneBody_sym (n : ℕ) (A : OneParticle →L[ℂ] OneParticle)
    (v : Fin n → OneParticle) :
    oneBodyDegree n A (symVector v) =
      ∑ j : Fin n, symVector (Function.update v j (A (v j))) := by
  apply Subtype.ext
  simpa (config := {congrConsts := false}) only [Submodule.coe_sum,symVector] using
    oneBodyDegree_symTensor n A v

private theorem root_cancel (n : ℕ) :
    ((Real.sqrt (n+1:ℝ) : ℂ)/(n+1:ℂ)) * (Real.sqrt (n+1:ℝ) : ℂ) = 1 := by
  have hs : (Real.sqrt (n+1:ℝ) : ℂ)^2 = (n+1:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)
  have hn : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  calc
    _ = (Real.sqrt (n+1:ℝ) : ℂ)^2/(n+1:ℂ) := by ring
    _ = 1 := by rw [hs,div_self hn]

private theorem pure_update_smul (n : ℕ) (v : Fin n → OneParticle)
    (j : Fin n) (a : ℂ) (x : OneParticle) :
    pure n (Function.update v j (a • x)) = a • pure n (Function.update v j x) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · have ht (y : OneParticle) :
          (fun i : Fin n => Function.update v 0 y i.succ) = fun i => v i.succ := by
        funext i
        exact Function.update_of_ne (Fin.succ_ne_zero i) y v
      change Function.update v 0 (a • x) 0 ⊗ₜ[ℂ]
          pure n (fun i => Function.update v 0 (a • x) i.succ) =
        a • (Function.update v 0 x 0 ⊗ₜ[ℂ]
          pure n (fun i => Function.update v 0 x i.succ))
      simp (config := {congrConsts := false}) only [Function.update_self,ht,TensorProduct.smul_tmul']
    · have hh (y : OneParticle) : Function.update v j.succ y 0 = v 0 :=
        Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)) y v
      have ht (y : OneParticle) :
          (fun i : Fin n => Function.update v j.succ y i.succ) =
            Function.update (fun i => v i.succ) j y := by
        funext i
        by_cases hij : i=j
        · subst i; simp (config := {congrConsts := false}) only [Function.update_self]
        · have hs : i.succ ≠ j.succ := fun h => hij ((Fin.succ_injective n) h)
          simp (config := {congrConsts := false}) only [Function.update_of_ne hs,Function.update_of_ne hij]
      change Function.update v j.succ (a • x) 0 ⊗ₜ[ℂ]
          pure n (fun i => Function.update v j.succ (a • x) i.succ) =
        a • (Function.update v j.succ x 0 ⊗ₜ[ℂ]
          pure n (fun i => Function.update v j.succ x i.succ))
      simp (config := {congrConsts := false}) only [hh,ht,ih,TensorProduct.tmul_smul]

private theorem update_permuted (n : ℕ) (v : Fin n → OneParticle)
    (j : Fin n) (x : OneParticle) (sigma : Equiv.Perm (Fin n)) :
    (fun i => Function.update v j x (sigma i)) =
      Function.update (fun i => v (sigma i)) (sigma.symm j) x := by
  funext i
  by_cases hij : sigma i=j
  · have hi : i=sigma.symm j := (sigma.apply_eq_iff_eq_symm_apply).mp hij
    rw [hij,Function.update_self,hi,Function.update_self]
  · have hi : i ≠ sigma.symm j := fun h => hij (by rw [h,sigma.apply_symm_apply])
    simp (config := {congrConsts := false}) [Function.update,hij,hi]

theorem sym_update_smul (n : ℕ) (v : Fin n → OneParticle)
    (j : Fin n) (a : ℂ) (x : OneParticle) :
    symVector (Function.update v j (a • x)) =
      a • symVector (Function.update v j x) := by
  apply Subtype.ext
  change symTensor n (Function.update v j (a • x)) =
    a • symTensor n (Function.update v j x)
  rw [symTensor,symTensor]
  simp_rw [update_permuted]
  have hp (w : Fin n → OneParticle) (i : Fin n) :
      completePure n (Function.update w i (a • x)) =
        a • completePure n (Function.update w i x) := by
    simp (config := {congrConsts := false}) only [completePure,pure_update_smul,Completion.coe_smul]
  simp_rw [hp]
  rw [← Finset.smul_sum]
  exact smul_comm _ _ _

theorem sym_prepend_delete (n : ℕ) (v : Fin (n+1) → OneParticle)
    (j : Fin (n+1)) (x : OneParticle) :
    symVector (Fin.cons x (deleteEntry v j)) = symVector (Function.update v j x) := by
  apply Subtype.ext
  have he : (fun i => Function.update v j x (Equiv.swap 0 j i)) =
      Fin.cons x (deleteEntry v j) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · change Function.update v j x ((Equiv.swap (0 : Fin (n+1)) j) 0) = x
      rw [show (Equiv.swap (0 : Fin (n+1)) j) 0=j from Equiv.swap_apply_left _ _]
      exact Function.update_self j x v
    · have hn : Equiv.swap (0 : Fin (n+1)) j i.succ ≠ j := by
        intro h
        have hz : Equiv.swap (0 : Fin (n+1)) j 0=j := by simp (config := {congrConsts := false})
        exact Fin.succ_ne_zero i ((Equiv.swap (0 : Fin (n+1)) j).injective
          (h.trans hz.symm))
      simp (config := {congrConsts := false}) [Function.update,deleteEntry,hn]
  have hp := symTensor_permuted (n+1) (Function.update v j x) (Equiv.swap 0 j)
  rw [he] at hp
  exact hp

/-- The complementary unrestricted identity missing from the public
two-mode WordReturn API. It is an equality of full bounded sector maps. -/
theorem create_annihilate_degree (n : ℕ) (x u : OneParticle) :
    (createDegree n x).comp (annihilateDegree n u) =
      oneBodyDegree (n+1) (InnerProductSpace.rankOne ℂ x u) := by
  apply symmetric_ext (n+1)
  intro v
  rw [ContinuousLinearMap.comp_apply,annihilate_sym,map_smul,map_sum]
  simp (config := {congrConsts := false}) only [map_smul,create_sym,Finset.smul_sum,smul_smul]
  rw [oneBody_sym]
  apply Finset.sum_congr rfl
  intro j _
  rw [InnerProductSpace.rankOne_apply,sym_update_smul,sym_prepend_delete]
  congr 1
  calc
    _ = (((Real.sqrt (n+1:ℝ) : ℂ)/(n+1:ℂ)) *
          (Real.sqrt (n+1:ℝ) : ℂ)) * inner ℂ u (v j) := by ring
    _ = _ := by rw [root_cancel,one_mul]

theorem oneBody_zero_degree (A : OneParticle →L[ℂ] OneParticle) :
    oneBodyDegree 0 A = 0 := by
  have h := oneBodyDegree_opNorm_bound 0 A
  have hz : ‖oneBodyDegree 0 A‖ ≤ 0 := by simpa (config := {congrConsts := false}) using h
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

theorem degree_ccr_zero (u x : OneParticle) :
    (annihilateDegree 0 u).comp (createDegree 0 x) =
      inner ℂ u x • ContinuousLinearMap.id ℂ (symmetricPower 0) := by
  rw [ActualSourceWordReturn.Pair.annihilate_create_degree,oneBody_zero_degree,add_zero]

theorem degree_ccr_succ (n : ℕ) (u x : OneParticle) :
    (annihilateDegree (n+1) u).comp (createDegree (n+1) x) -
      (createDegree n x).comp (annihilateDegree n u) =
      inner ℂ u x • ContinuousLinearMap.id ℂ (symmetricPower (n+1)) := by
  rw [ActualSourceWordReturn.Pair.annihilate_create_degree,create_annihilate_degree]
  abel

private theorem update_cons_zero (n : ℕ) (v : Fin n → OneParticle)
    (f x : OneParticle) : Function.update (Fin.cons f v : Fin (n+1) → OneParticle) 0 x=Fin.cons x v := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp (config := {congrConsts := false})
  · simp (config := {congrConsts := false}) [Function.update,Fin.succ_ne_zero]

private theorem update_cons_succ (n : ℕ) (v : Fin n → OneParticle)
    (f x : OneParticle) (j : Fin n) :
    Function.update (Fin.cons f v : Fin (n+1) → OneParticle) j.succ x = Fin.cons f (Function.update v j x) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp (config := {congrConsts := false}) only
      [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)),Fin.cons_zero]
  · by_cases hi : i=j
    · subst i; simp (config := {congrConsts := false})
    · have hs : i.succ ≠ j.succ := fun h => hi ((Fin.succ_injective n) h)
      simp (config := {congrConsts := false}) [Function.update,hi,hs]

/-- All-sector tensor-placement Leibniz identity, for arbitrary bounded A. -/
theorem oneBody_create_degree (n : ℕ) (A : OneParticle →L[ℂ] OneParticle)
    (f : OneParticle) :
    (oneBodyDegree (n+1) A).comp (createDegree n f) =
      (createDegree n f).comp (oneBodyDegree n A) + createDegree n (A f) := by
  apply symmetric_ext n
  intro v
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply]
  rw [create_sym,map_smul,oneBody_sym,Fin.sum_univ_succ,smul_add,
    oneBody_sym,map_sum,create_sym]
  simp (config := {congrConsts := false}) only [Fin.cons_zero,Fin.cons_succ,update_cons_zero,update_cons_succ,
    create_sym,Finset.smul_sum]
  abel

/-- Annihilator law has A* in its smearing; this is forced by adjointness,
not by a finite matrix index convention. -/
theorem annihilate_oneBody_degree (n : ℕ) (A : OneParticle →L[ℂ] OneParticle)
    (f : OneParticle) :
    (annihilateDegree n f).comp (oneBodyDegree (n+1) A) =
      (oneBodyDegree n A).comp (annihilateDegree n f) + annihilateDegree n (A.adjoint f) := by
  change (createDegree n f).adjoint.comp (oneBodyDegree (n+1) A) =
    (oneBodyDegree n A).comp (createDegree n f).adjoint + (createDegree n (A.adjoint f)).adjoint
  have h := congrArg (fun L => L.adjoint) (oneBody_create_degree n A.adjoint f)
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.adjoint_comp,map_add,oneBodyDegree_adjoint,
    ContinuousLinearMap.adjoint_adjoint] using h

private theorem cons_swap (n : ℕ) (v : Fin n → OneParticle) (f g : OneParticle) :
    symVector (Fin.cons f (Fin.cons g v)) = symVector (Fin.cons g (Fin.cons f v)) := by
  apply Subtype.ext
  have he : (fun i : Fin (n+2) => (Fin.cons f (Fin.cons g v) : Fin (n+2) → OneParticle) (Equiv.swap 0 1 i)) =
      Fin.cons g (Fin.cons f v) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp (config := {congrConsts := false})
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp (config := {congrConsts := false})
      · have h1 : k.succ.succ ≠ (1 : Fin (n+2)) := by
          intro hk
          exact Fin.succ_ne_zero k ((Fin.succ_injective (n+1)) hk)
        simp (config := {congrConsts := false}) [Equiv.swap_apply_def,h1,Fin.succ_ne_zero]
  have h := symTensor_permuted (n+2) (Fin.cons f (Fin.cons g v)) (Equiv.swap 0 1)
  rw [he] at h
  exact h.symm

theorem create_create_degree (n : ℕ) (f g : OneParticle) :
    (createDegree (n+1) f).comp (createDegree n g) =
      (createDegree (n+1) g).comp (createDegree n f) := by
  apply symmetric_ext n
  intro v
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,create_sym,map_smul]
  rw [cons_swap n v f g]

theorem annihilate_annihilate_degree (n : ℕ) (f g : OneParticle) :
    (annihilateDegree n f).comp (annihilateDegree (n+1) g) =
      (annihilateDegree n g).comp (annihilateDegree (n+1) f) := by
  change (createDegree n f).adjoint.comp (createDegree (n+1) g).adjoint =
    (createDegree n g).adjoint.comp (createDegree (n+1) f).adjoint
  have h := congrArg (fun L => L.adjoint) (create_create_degree n f g)
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.adjoint_comp] using h.symm

/-- Actual full-profile particle and antiparticle creators, on every
physical sector wavefunction. -/
def createASector (n m : ℕ) (f : OneParticle) : Sector n m →L[ℂ] Sector (n+1) m :=
  HilbertTensor.map (createDegree n f) (ContinuousLinearMap.id ℂ (symmetricPower m))
def createBSector (n m : ℕ) (f : OneParticle) : Sector n m →L[ℂ] Sector n (m+1) :=
  HilbertTensor.map (ContinuousLinearMap.id ℂ (symmetricPower n)) (createDegree m f)
def annihilateASuccSector (n m : ℕ) (f : OneParticle) : Sector (n+1) m →L[ℂ] Sector n m :=
  HilbertTensor.map (annihilateDegree n f) (ContinuousLinearMap.id ℂ (symmetricPower m))
def annihilateBSuccSector (n m : ℕ) (f : OneParticle) : Sector n (m+1) →L[ℂ] Sector n m :=
  HilbertTensor.map (ContinuousLinearMap.id ℂ (symmetricPower n)) (annihilateDegree m f)

def createAFinite (f : OneParticle) : Core →ₗ[ℂ] Core :=
  DFinsupp.lsum ℂ (fun p => (DFinsupp.lsingle (p.1+1,p.2)).comp
    (createASector p.1 p.2 f).toLinearMap)
def createBFinite (f : OneParticle) : Core →ₗ[ℂ] Core :=
  DFinsupp.lsum ℂ (fun p => (DFinsupp.lsingle (p.1,p.2+1)).comp
    (createBSector p.1 p.2 f).toLinearMap)
def annihilateAFiniteSector (f : OneParticle) : (p : Index) → Fiber p →ₗ[ℂ] Core
  | (0,_) => 0
  | (n+1,m) => (DFinsupp.lsingle (n,m)).comp (annihilateASuccSector n m f).toLinearMap
def annihilateBFiniteSector (f : OneParticle) : (p : Index) → Fiber p →ₗ[ℂ] Core
  | (_,0) => 0
  | (n,m+1) => (DFinsupp.lsingle (n,m)).comp (annihilateBSuccSector n m f).toLinearMap
def annihilateAFinite (f : OneParticle) : Core →ₗ[ℂ] Core :=
  DFinsupp.lsum ℂ (annihilateAFiniteSector f)
def annihilateBFinite (f : OneParticle) : Core →ₗ[ℂ] Core :=
  DFinsupp.lsum ℂ (annihilateBFiniteSector f)

def createACore (f : OneParticle) : Core →ₗ[ℂ] Fock :=
  finiteEmbedding.comp (createAFinite f)
def createBCore (f : OneParticle) : Core →ₗ[ℂ] Fock :=
  finiteEmbedding.comp (createBFinite f)
def annihilateACore (f : OneParticle) : Core →ₗ[ℂ] Fock :=
  finiteEmbedding.comp (annihilateAFinite f)
def annihilateBCore (f : OneParticle) : Core →ₗ[ℂ] Fock :=
  finiteEmbedding.comp (annihilateBFinite f)

def leftSlice (f : OneParticle) (C : PairTensor) : OneParticle :=
  ActualSourceWordReturn.Pair.slice f C
def rightSlice (g : OneParticle) (C : PairTensor) : OneParticle :=
  ActualSourceWordReturn.Pair.slice g (HilbertTensor.comm C)

theorem leftSlice_tmul (f u v : OneParticle) :
    leftSlice f (HilbertTensor.tmul u v) = inner ℂ f u • v :=
  ActualSourceWordReturn.Pair.slice_tmul f u v

theorem rightSlice_tmul (g u v : OneParticle) :
    rightSlice g (HilbertTensor.tmul u v) = inner ℂ g v • u := by
  rw [rightSlice,HilbertTensor.comm_tmul,ActualSourceWordReturn.Pair.slice_tmul]

theorem leftSlice_bound (f : OneParticle) (C : PairTensor) :
    ‖leftSlice f C‖ ≤ ‖f‖*‖C‖ := ActualSourceWordReturn.Pair.slice_bound f C

theorem rightSlice_bound (g : OneParticle) (C : PairTensor) :
    ‖rightSlice g C‖ ≤ ‖g‖*‖C‖ := by
  simpa (config := {congrConsts := false}) only [rightSlice,LinearIsometryEquiv.norm_map] using
    ActualSourceWordReturn.Pair.slice_bound g (HilbertTensor.comm C)

/-- Coordinate evaluation APIs for consuming actual physical pair kernels.
The first slot of the inner product is conjugate-linear. -/
theorem leftSlice_inner (f v : OneParticle) (C : PairTensor) :
    inner ℂ v (leftSlice f C) = inner ℂ (HilbertTensor.tmul f v) C := by
  exact ContinuousLinearMap.adjoint_inner_right (HilbertTensor.tmul f) v C

theorem rightSlice_inner (g u : OneParticle) (C : PairTensor) :
    inner ℂ u (rightSlice g C) = inner ℂ (HilbertTensor.tmul u g) C := by
  have hl : inner ℂ u (rightSlice g C) =
      inner ℂ (HilbertTensor.tmul g u) (HilbertTensor.comm C) :=
    ContinuousLinearMap.adjoint_inner_right (HilbertTensor.tmul g) u (HilbertTensor.comm C)
  have hc := (HilbertTensor.comm (E := OneParticle) (F := OneParticle)).toLinearIsometry.inner_map_map
    (HilbertTensor.tmul u g) C
  exact hl.trans ((congrArg (fun z : PairTensor => inner ℂ z (HilbertTensor.comm C))
    (HilbertTensor.comm_tmul u g)).symm.trans hc)

theorem leftSlice_actual_pair {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : ActualPhysicalSourceKernel.Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ)
    (Phi : ActualPhysicalSourceKernel.Space → ℝ) (hPhi : MeasureTheory.Integrable Phi)
    (t : ℝ) (e f : OneParticle) :
    inner ℂ f (leftSlice e (ActualSourceTensorIntegral.pairTensor
      (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)) =
      ActualPhysicalModeCompression.pairCoefficient c hbar mu Lambda chi Phi t e f := by
  rw [leftSlice_inner]
  exact ActualSourceTensorIntegral.pairTensor_matrix hmu hLambda chi hchi hchi01
    hbar Phi hPhi t e f

theorem rightSlice_actual_pair {c mu Lambda : ℝ} (hmu : 0 < mu) (hLambda : 0≤Lambda)
    (chi : ActualPhysicalSourceKernel.Space → ℝ) (hchi : Continuous chi)
    (hchi01 : ∀ k, 0≤chi k ∧ chi k≤1) (hbar : ℝ)
    (Phi : ActualPhysicalSourceKernel.Space → ℝ) (hPhi : MeasureTheory.Integrable Phi)
    (t : ℝ) (e f : OneParticle) :
    inner ℂ e (rightSlice f (ActualSourceTensorIntegral.pairTensor
      (c := c) (Lambda := Lambda) hmu chi hchi hbar Phi t)) =
      ActualPhysicalModeCompression.pairCoefficient c hbar mu Lambda chi Phi t e f := by
  rw [rightSlice_inner]
  exact ActualSourceTensorIntegral.pairTensor_matrix hmu hLambda chi hchi hchi01
    hbar Phi hPhi t e f

end SixBirdsQGGR.Literature.ActualQuadraticFieldLaw
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators TensorProduct InnerProductSpace Topology
open UniformSpace
namespace SixBirdsQGGR.Literature.ActualQuadraticFieldLaw
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators
attribute [local instance] fieldSymmetricNormed fieldSymmetricComplex
  fieldCompletedComplex fieldCompletedNormed fieldFockNormed fieldFockComplex
  fieldFockModule fieldSectorInner fieldSectorComplex fieldSectorModule
  fieldPairComplex fieldPairModule fieldCoreModule fieldDecidableNonzero

section TensorFunctor
variable {E F G H I J K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup I] [InnerProductSpace ℂ I]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

theorem tensor_ext (L M : HilbertTensor.T E F →L[ℂ] K)
    (h : ∀ e f, L (HilbertTensor.tmul e f) = M (HilbertTensor.tmul e f)) : L=M := by
  ext x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq L.continuous M.continuous
  | ih x =>
    induction x using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false}) only [Completion.coe_zero,map_zero]
    | tmul e f => exact h e f
    | add x y hx hy => simp (config := {congrConsts := false}) only [Completion.coe_add,map_add,hx,hy]

theorem tensor_map_tmul (A : E →L[ℂ] G) (B : F →L[ℂ] H) (e : E) (f : F) :
    HilbertTensor.map A B (HilbertTensor.tmul e f) = HilbertTensor.tmul (A e) (B f) := by
  simp (config := {congrConsts := false}) only [HilbertTensor.tmul_apply,HilbertTensor.map_coe,TensorProduct.map_tmul]
  rfl

theorem tensor_map_comp (U : G →L[ℂ] I) (V : H →L[ℂ] J)
    (A : E →L[ℂ] G) (B : F →L[ℂ] H) :
    (HilbertTensor.map U V).comp (HilbertTensor.map A B) =
      HilbertTensor.map (U.comp A) (V.comp B) := by
  apply tensor_ext
  intro e f
  simp (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,tensor_map_tmul]

theorem tensor_map_add_left (A D : E →L[ℂ] G) (B : F →L[ℂ] H) :
    HilbertTensor.map (A+D) B = HilbertTensor.map A B + HilbertTensor.map D B := by
  apply tensor_ext
  intro e f
  simp (config := {congrConsts := false}) only [tensor_map_tmul,ContinuousLinearMap.add_apply,map_add]

theorem tensor_map_add_right (A : E →L[ℂ] G) (B D : F →L[ℂ] H) :
    HilbertTensor.map A (B+D) = HilbertTensor.map A B + HilbertTensor.map A D := by
  apply tensor_ext
  intro e f
  simp (config := {congrConsts := false}) only [tensor_map_tmul,ContinuousLinearMap.add_apply,map_add]

theorem tensor_map_smul_left (c : ℂ) (A : E →L[ℂ] G) (B : F →L[ℂ] H) :
    HilbertTensor.map (c • A) B = c • HilbertTensor.map A B := by
  apply tensor_ext
  intro e f
  simp (config := {congrConsts := false}) only [tensor_map_tmul,ContinuousLinearMap.smul_apply,map_smul]

theorem tensor_map_smul_right (c : ℂ) (A : E →L[ℂ] G) (B : F →L[ℂ] H) :
    HilbertTensor.map A (c • B) = c • HilbertTensor.map A B := by
  apply tensor_ext
  intro e f
  simp (config := {congrConsts := false}) only [tensor_map_tmul,ContinuousLinearMap.smul_apply,map_smul]

theorem tensor_map_zero_left (B : F →L[ℂ] H) :
    HilbertTensor.map (0 : E →L[ℂ] G) B = 0 := by
  apply tensor_ext
  intro e f
  simp (config := {congrConsts := false}) only [tensor_map_tmul,ContinuousLinearMap.zero_apply,map_zero]

theorem tensor_map_zero_right (A : E →L[ℂ] G) :
    HilbertTensor.map A (0 : F →L[ℂ] H) = 0 := by
  apply tensor_ext
  intro e f
  simp (config := {congrConsts := false}) only [tensor_map_tmul,ContinuousLinearMap.zero_apply,map_zero]

private def tensorLeftLinear (B : F →L[ℂ] H) :
    (E →L[ℂ] G) →ₗ[ℂ] (HilbertTensor.T E F →L[ℂ] HilbertTensor.T G H) where
  toFun A := HilbertTensor.map A B
  map_add' A D := tensor_map_add_left A D B
  map_smul' c A := tensor_map_smul_left c A B

private def tensorRightLinear (A : E →L[ℂ] G) :
    (F →L[ℂ] H) →ₗ[ℂ] (HilbertTensor.T E F →L[ℂ] HilbertTensor.T G H) where
  toFun B := HilbertTensor.map A B
  map_add' B D := tensor_map_add_right A B D
  map_smul' c B := tensor_map_smul_right c A B

def tensorLeft (B : F →L[ℂ] H) :
    (E →L[ℂ] G) →L[ℂ] (HilbertTensor.T E F →L[ℂ] HilbertTensor.T G H) := by
  let L : (E →L[ℂ] G) →ₗ[ℂ] (HilbertTensor.T E F →L[ℂ] HilbertTensor.T G H) :=
    tensorLeftLinear B
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ)
    (E := E →L[ℂ] G) (F := HilbertTensor.T E F →L[ℂ] HilbertTensor.T G H)
    (σ := RingHom.id ℂ) L ‖B‖ ?_
  intro A
  change ‖HilbertTensor.map (E := E) (F := F) (G := G) (H := H) A B‖ ≤ ‖B‖*‖A‖
  exact (HilbertTensor.norm_map_le_op A B).trans_eq (mul_comm _ _)

def tensorRight (A : E →L[ℂ] G) :
    (F →L[ℂ] H) →L[ℂ] (HilbertTensor.T E F →L[ℂ] HilbertTensor.T G H) := by
  let L : (F →L[ℂ] H) →ₗ[ℂ] (HilbertTensor.T E F →L[ℂ] HilbertTensor.T G H) :=
    tensorRightLinear A
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ)
    (E := F →L[ℂ] H) (F := HilbertTensor.T E F →L[ℂ] HilbertTensor.T G H)
    (σ := RingHom.id ℂ) L ‖A‖ ?_
  intro B
  change ‖HilbertTensor.map (E := E) (F := F) (G := G) (H := H) A B‖ ≤ ‖A‖*‖B‖
  exact HilbertTensor.norm_map_le_op A B
end TensorFunctor

/-- Only continuity of the independently defined actual creator is packaged.
This map does not mention H, CCR, or the eventual field equation. -/
def creatorFamily (n : ℕ) :
    OneParticle →L[ℂ] (symmetricPower n →L[ℂ] symmetricPower (n+1)) :=
  ((ContinuousLinearMap.compL ℂ (symmetricPower n)
      (HilbertTensor.T OneParticle (symmetricPower n)) (symmetricPower (n+1)))
    ((Real.sqrt (n+1:ℝ) : ℂ) • insertSymmetric n)).comp
      (HilbertTensor.tmul (E := OneParticle) (F := symmetricPower n))

@[simp] theorem creatorFamily_apply (n : ℕ) (f : OneParticle) :
    creatorFamily n f = createDegree n f := by
  apply ContinuousLinearMap.ext
  intro x
  change (Real.sqrt (n+1:ℝ) : ℂ) •
    insertSymmetric n (HilbertTensor.tmul f x) = createDegree n f x
  rw [insertSymmetric_tmul]
  rfl

theorem createDegree_add (n : ℕ) (f g : OneParticle) :
    createDegree n (f+g) = createDegree n f + createDegree n g := by
  simpa (config := {congrConsts := false}) only [creatorFamily_apply] using map_add (creatorFamily n) f g
theorem createDegree_smul (n : ℕ) (c : ℂ) (f : OneParticle) :
    createDegree n (c • f) = c • createDegree n f := by
  simpa (config := {congrConsts := false}) only [creatorFamily_apply] using map_smul (creatorFamily n) c f
theorem createDegree_zero (n : ℕ) : createDegree n 0=0 := by
  simpa (config := {congrConsts := false}) only [creatorFamily_apply] using map_zero (creatorFamily n)

theorem continuous_createASector (n m : ℕ) : Continuous (createASector n m) := by
  simpa (config := {congrConsts := false}) only [Function.comp_def,creatorFamily_apply,tensorLeft,tensorLeftLinear,createASector] using
    (tensorLeft (ContinuousLinearMap.id ℂ (symmetricPower m))).continuous.comp
      (creatorFamily n).continuous
theorem continuous_createBSector (n m : ℕ) : Continuous (createBSector n m) := by
  simpa (config := {congrConsts := false}) only [Function.comp_def,creatorFamily_apply,tensorRight,tensorRightLinear,createBSector] using
    (tensorRight (ContinuousLinearMap.id ℂ (symmetricPower n))).continuous.comp
      (creatorFamily m).continuous

theorem createASector_add (n m : ℕ) (f g : OneParticle) :
    createASector n m (f+g) = createASector n m f+createASector n m g := by
  simp (config := {congrConsts := false}) only [createASector,createDegree_add,tensor_map_add_left]
theorem createBSector_add (n m : ℕ) (f g : OneParticle) :
    createBSector n m (f+g) = createBSector n m f+createBSector n m g := by
  simp (config := {congrConsts := false}) only [createBSector,createDegree_add,tensor_map_add_right]
theorem createASector_zero (n m : ℕ) : createASector n m 0=0 := by
  simp (config := {congrConsts := false}) only [createASector,createDegree_zero,tensor_map_zero_left]
theorem createBSector_zero (n m : ℕ) : createBSector n m 0=0 := by
  simp (config := {congrConsts := false}) only [createBSector,createDegree_zero,tensor_map_zero_right]

theorem pairCreate_add (n m : ℕ) (C D : PairTensor) :
    pairCreate n m (C+D)=pairCreate n m C+pairCreate n m D := by
  exact map_add (pairCreateFamily n m) C D
theorem pairCreate_zero (n m : ℕ) : pairCreate n m 0=0 := map_zero (pairCreateFamily n m)
theorem continuous_pairCreate (n m : ℕ) : Continuous (pairCreate n m) :=
  (pairCreateFamily n m).continuous

theorem leftSlice_add (f : OneParticle) (C D : PairTensor) :
    leftSlice f (C+D)=leftSlice f C+leftSlice f D := by
  exact map_add (HilbertTensor.tmul f).adjoint C D
theorem leftSlice_zero (f : OneParticle) : leftSlice f 0=0 :=
  map_zero (HilbertTensor.tmul f).adjoint
theorem continuous_leftSlice (f : OneParticle) : Continuous (leftSlice f) :=
  (HilbertTensor.tmul f).adjoint.continuous
theorem rightSlice_add (g : OneParticle) (C D : PairTensor) :
    rightSlice g (C+D)=rightSlice g C+rightSlice g D := by
  simp (config := {congrConsts := false}) only [rightSlice,ActualSourceWordReturn.Pair.slice,map_add]
theorem rightSlice_zero (g : OneParticle) : rightSlice g 0=0 := by
  simp (config := {congrConsts := false}) only [rightSlice,ActualSourceWordReturn.Pair.slice,map_zero]
theorem continuous_rightSlice (g : OneParticle) : Continuous (rightSlice g) :=
  (HilbertTensor.tmul g).adjoint.continuous.comp
    (HilbertTensor.comm (E := OneParticle) (F := OneParticle)).continuous

private theorem pair_induction (P : PairTensor → Prop)
    (hc : IsClosed {C | P C}) (hz : P 0)
    (ha : ∀ C D, P C → P D → P (C+D))
    (ht : ∀ u v, P (HilbertTensor.tmul u v)) (C : PairTensor) : P C := by
  induction C using Completion.induction_on with
  | hp => exact hc
  | ih C =>
    induction C using TensorProduct.induction_on with
    | zero => simpa (config := {congrConsts := false}) only [Completion.coe_zero] using hz
    | tmul u v => exact ht u v
    | add C D hC hD => simpa (config := {congrConsts := false}) only [Completion.coe_add] using ha _ _ hC hD

private theorem degree_ac_succ (n : ℕ) (f u : OneParticle) :
    (annihilateDegree (n+1) f).comp (createDegree (n+1) u) =
      (createDegree n u).comp (annihilateDegree n f) +
        inner ℂ f u • ContinuousLinearMap.id ℂ (symmetricPower (n+1)) := by
  have h := sub_eq_iff_eq_add.mp (degree_ccr_succ n f u)
  exact h.trans (add_comm _ _)

/-- CORE_OPERATOR_RETURN (4a), including the true n=0 boundary, for
EVERY completed Hilbert pair tensor. -/
theorem annihilateA_pairCreate_zero (m : ℕ) (f : OneParticle) (C : PairTensor) :
    (annihilateASuccSector 0 (m+1) f).comp (pairCreate 0 m C) =
      createBSector 0 m (leftSlice f C) := by
  refine pair_induction (fun C =>
    (annihilateASuccSector 0 (m+1) f).comp (pairCreate 0 m C) =
      createBSector 0 m (leftSlice f C)) ?_ ?_ ?_ ?_ C
  · exact isClosed_eq (continuous_const.clm_comp (continuous_pairCreate 0 m))
      ((continuous_createBSector 0 m).comp (continuous_leftSlice f))
  · simp (config := {congrConsts := false}) only [pairCreate_zero,ContinuousLinearMap.comp_zero,leftSlice_zero,createBSector_zero]
  · intro C D hC hD
    simp (config := {congrConsts := false}) only [pairCreate_add,ContinuousLinearMap.comp_add,leftSlice_add,createBSector_add,hC,hD]
  · intro u v
    simp (config := {congrConsts := false}) only [pairCreate_rankOne,annihilateASuccSector,createBSector,tensor_map_comp,
      ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,degree_ccr_zero,
      leftSlice_tmul,createDegree_smul,tensor_map_smul_left,tensor_map_smul_right]

/-- CORE_OPERATOR_RETURN (4b), with unrestricted n,m and C. -/
theorem annihilateA_pairCreate_succ (n m : ℕ) (f : OneParticle) (C : PairTensor) :
    (annihilateASuccSector (n+1) (m+1) f).comp (pairCreate (n+1) m C) =
      (pairCreate n m C).comp (annihilateASuccSector n m f) +
        createBSector (n+1) m (leftSlice f C) := by
  refine pair_induction (fun C =>
    (annihilateASuccSector (n+1) (m+1) f).comp (pairCreate (n+1) m C) =
      (pairCreate n m C).comp (annihilateASuccSector n m f) +
        createBSector (n+1) m (leftSlice f C)) ?_ ?_ ?_ ?_ C
  · exact isClosed_eq (continuous_const.clm_comp (continuous_pairCreate (n+1) m))
      (((continuous_pairCreate n m).clm_comp continuous_const).add
        ((continuous_createBSector (n+1) m).comp (continuous_leftSlice f)))
  · simp (config := {congrConsts := false}) only [pairCreate_zero,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,
      leftSlice_zero,createBSector_zero,add_zero]
  · intro C D hC hD
    simp (config := {congrConsts := false}) only [pairCreate_add,ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp,
      leftSlice_add,createBSector_add,hC,hD]
    abel
  · intro u v
    simp (config := {congrConsts := false}) only [pairCreate_rankOne,annihilateASuccSector,createBSector,tensor_map_comp,
      ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,degree_ac_succ,
      tensor_map_add_left,leftSlice_tmul,createDegree_smul,
      tensor_map_smul_left,tensor_map_smul_right]

theorem annihilateB_pairCreate_zero (n : ℕ) (g : OneParticle) (C : PairTensor) :
    (annihilateBSuccSector (n+1) 0 g).comp (pairCreate n 0 C) =
      createASector n 0 (rightSlice g C) := by
  refine pair_induction (fun C =>
    (annihilateBSuccSector (n+1) 0 g).comp (pairCreate n 0 C) =
      createASector n 0 (rightSlice g C)) ?_ ?_ ?_ ?_ C
  · exact isClosed_eq (continuous_const.clm_comp (continuous_pairCreate n 0))
      ((continuous_createASector n 0).comp (continuous_rightSlice g))
  · simp (config := {congrConsts := false}) only [pairCreate_zero,ContinuousLinearMap.comp_zero,rightSlice_zero,createASector_zero]
  · intro C D hC hD
    simp (config := {congrConsts := false}) only [pairCreate_add,ContinuousLinearMap.comp_add,rightSlice_add,createASector_add,hC,hD]
  · intro u v
    simp (config := {congrConsts := false}) only [pairCreate_rankOne,annihilateBSuccSector,createASector,tensor_map_comp,
      ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,degree_ccr_zero,
      rightSlice_tmul,createDegree_smul,tensor_map_smul_left,tensor_map_smul_right]

theorem annihilateB_pairCreate_succ (n m : ℕ) (g : OneParticle) (C : PairTensor) :
    (annihilateBSuccSector (n+1) (m+1) g).comp (pairCreate n (m+1) C) =
      (pairCreate n m C).comp (annihilateBSuccSector n m g) +
        createASector n (m+1) (rightSlice g C) := by
  refine pair_induction (fun C =>
    (annihilateBSuccSector (n+1) (m+1) g).comp (pairCreate n (m+1) C) =
      (pairCreate n m C).comp (annihilateBSuccSector n m g) +
        createASector n (m+1) (rightSlice g C)) ?_ ?_ ?_ ?_ C
  · exact isClosed_eq (continuous_const.clm_comp (continuous_pairCreate n (m+1)))
      (((continuous_pairCreate n m).clm_comp continuous_const).add
        ((continuous_createASector n (m+1)).comp (continuous_rightSlice g)))
  · simp (config := {congrConsts := false}) only [pairCreate_zero,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,
      rightSlice_zero,createASector_zero,add_zero]
  · intro C D hC hD
    simp (config := {congrConsts := false}) only [pairCreate_add,ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp,
      rightSlice_add,createASector_add,hC,hD]
    abel
  · intro u v
    simp (config := {congrConsts := false}) only [pairCreate_rankOne,annihilateBSuccSector,createASector,tensor_map_comp,
      ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,degree_ac_succ,
      tensor_map_add_right,rightSlice_tmul,createDegree_smul,
      tensor_map_smul_left,tensor_map_smul_right]

theorem createA_pairCreate (n m : ℕ) (f : OneParticle) (C : PairTensor) :
    (createASector (n+1) (m+1) f).comp (pairCreate n m C) =
      (pairCreate (n+1) m C).comp (createASector n m f) := by
  refine pair_induction (fun C =>
    (createASector (n+1) (m+1) f).comp (pairCreate n m C) =
      (pairCreate (n+1) m C).comp (createASector n m f)) ?_ ?_ ?_ ?_ C
  · exact isClosed_eq (continuous_const.clm_comp (continuous_pairCreate n m))
      ((continuous_pairCreate (n+1) m).clm_comp continuous_const)
  · simp (config := {congrConsts := false}) only [pairCreate_zero,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp]
  · intro C D hC hD
    simp (config := {congrConsts := false}) only [pairCreate_add,ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp,hC,hD]
  · intro u v
    simp (config := {congrConsts := false}) only [pairCreate_rankOne,createASector,tensor_map_comp,
      ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,create_create_degree]

/-- CORE_OPERATOR_RETURN (6), for arbitrary completed pair C. -/
theorem createB_pairCreate (n m : ℕ) (g : OneParticle) (C : PairTensor) :
    (createBSector (n+1) (m+1) g).comp (pairCreate n m C) =
      (pairCreate n (m+1) C).comp (createBSector n m g) := by
  refine pair_induction (fun C =>
    (createBSector (n+1) (m+1) g).comp (pairCreate n m C) =
      (pairCreate n (m+1) C).comp (createBSector n m g)) ?_ ?_ ?_ ?_ C
  · exact isClosed_eq (continuous_const.clm_comp (continuous_pairCreate n m))
      ((continuous_pairCreate n (m+1)).clm_comp continuous_const)
  · simp (config := {congrConsts := false}) only [pairCreate_zero,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp]
  · intro C D hC hD
    simp (config := {congrConsts := false}) only [pairCreate_add,ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp,hC,hD]
  · intro u v
    simp (config := {congrConsts := false}) only [pairCreate_rankOne,createBSector,tensor_map_comp,
      ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,create_create_degree]

theorem createASector_adjoint (n m : ℕ) (f : OneParticle) :
    (createASector n m f).adjoint=annihilateASuccSector n m f := by
  delta createASector annihilateASuccSector annihilateDegree
  rw [tensorMap_adjoint,ContinuousLinearMap.adjoint_id]
theorem createBSector_adjoint (n m : ℕ) (f : OneParticle) :
    (createBSector n m f).adjoint=annihilateBSuccSector n m f := by
  delta createBSector annihilateBSuccSector annihilateDegree
  rw [tensorMap_adjoint,ContinuousLinearMap.adjoint_id]
theorem annihilateASuccSector_adjoint (n m : ℕ) (f : OneParticle) :
    (annihilateASuccSector n m f).adjoint=createASector n m f := by
  calc
    _ = ((createASector n m f).adjoint).adjoint :=
      congrArg (fun L : Sector (n+1) m →L[ℂ] Sector n m => L.adjoint)
        (createASector_adjoint n m f).symm
    _ = _ := ContinuousLinearMap.adjoint_adjoint _
theorem annihilateBSuccSector_adjoint (n m : ℕ) (f : OneParticle) :
    (annihilateBSuccSector n m f).adjoint=createBSector n m f := by
  calc
    _ = ((createBSector n m f).adjoint).adjoint :=
      congrArg (fun L : Sector n (m+1) →L[ℂ] Sector n m => L.adjoint)
        (createBSector_adjoint n m f).symm
    _ = _ := ContinuousLinearMap.adjoint_adjoint _

/-- CORE_OPERATOR_RETURN (5), obtained from the earned actual creator law
by bounded sector adjoints; no minus-C continuity hypothesis is supplied. -/
theorem annihilateA_pairAnnihilate (n m : ℕ) (f : OneParticle) (C : PairTensor) :
    (annihilateASuccSector n m f).comp (pairAnnihilateSucc (n+1) m C) =
      (pairAnnihilateSucc n m C).comp (annihilateASuccSector (n+1) (m+1) f) := by
  have h := congrArg (fun L => L.adjoint) (createA_pairCreate n m f C)
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.adjoint_comp,createASector_adjoint,pairAnnihilateSucc] using h.symm

/-- CORE_OPERATOR_RETURN (7a), in additive form. -/
theorem pairAnnihilate_createB_zero (n : ℕ) (g : OneParticle) (C : PairTensor) :
    (pairAnnihilateSucc n 0 C).comp (createBSector (n+1) 0 g) =
      annihilateASuccSector n 0 (rightSlice g C) := by
  have h := congrArg (fun L => L.adjoint) (annihilateB_pairCreate_zero n g C)
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.adjoint_comp,annihilateBSuccSector_adjoint,
    createASector_adjoint,pairAnnihilateSucc] using h

/-- CORE_OPERATOR_RETURN (7b), in additive form. -/
theorem pairAnnihilate_createB_succ (n m : ℕ) (g : OneParticle) (C : PairTensor) :
    (pairAnnihilateSucc n (m+1) C).comp (createBSector (n+1) (m+1) g) =
      (createBSector n m g).comp (pairAnnihilateSucc n m C) +
        annihilateASuccSector n (m+1) (rightSlice g C) := by
  have h := congrArg (fun L => L.adjoint) (annihilateB_pairCreate_succ n m g C)
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.adjoint_comp,map_add,annihilateBSuccSector_adjoint,
    createASector_adjoint,pairAnnihilateSucc] using h

theorem annihilateA_oneBodyA_sector (n m : ℕ) (A : OneParticle →L[ℂ] OneParticle)
    (f : OneParticle) :
    (annihilateASuccSector n m f).comp (oneBodyA (n+1) m A) =
      (oneBodyA n m A).comp (annihilateASuccSector n m f) +
        annihilateASuccSector n m (A.adjoint f) := by
  delta annihilateASuccSector oneBodyA
  simp (config := {congrConsts := false}) only [tensor_map_comp,
    ContinuousLinearMap.id_comp,annihilate_oneBody_degree,tensor_map_add_left]

theorem annihilateA_oneBodyB_sector (n m : ℕ) (B : OneParticle →L[ℂ] OneParticle)
    (f : OneParticle) :
    (annihilateASuccSector n m f).comp (oneBodyB (n+1) m B) =
      (oneBodyB n m B).comp (annihilateASuccSector n m f) := by
  delta annihilateASuccSector oneBodyB
  simp (config := {congrConsts := false}) only [tensor_map_comp,
    ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]

theorem oneBodyB_createB_sector (n m : ℕ) (B : OneParticle →L[ℂ] OneParticle)
    (g : OneParticle) :
    (oneBodyB n (m+1) B).comp (createBSector n m g) =
      (createBSector n m g).comp (oneBodyB n m B) + createBSector n m (B g) := by
  delta createBSector oneBodyB
  simp (config := {congrConsts := false}) only [tensor_map_comp,
    ContinuousLinearMap.id_comp,oneBody_create_degree,tensor_map_add_right]

theorem createB_oneBodyA_sector (n m : ℕ) (A : OneParticle →L[ℂ] OneParticle)
    (g : OneParticle) :
    (createBSector n m g).comp (oneBodyA n m A) =
      (oneBodyA n (m+1) A).comp (createBSector n m g) := by
  delta createBSector oneBodyA
  simp (config := {congrConsts := false}) only [tensor_map_comp,
    ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id]

@[simp] theorem createAFinite_single (n m : ℕ) (f : OneParticle) (x : Sector n m) :
    createAFinite f (DFinsupp.single (n,m) x) =
      DFinsupp.single (n+1,m) (createASector n m f x) := by
  simp (config := {congrConsts := false}) [createAFinite,DFinsupp.lsum_single]
@[simp] theorem createBFinite_single (n m : ℕ) (g : OneParticle) (x : Sector n m) :
    createBFinite g (DFinsupp.single (n,m) x) =
      DFinsupp.single (n,m+1) (createBSector n m g x) := by
  simp (config := {congrConsts := false}) [createBFinite,DFinsupp.lsum_single]
@[simp] theorem annihilateAFinite_single_zero (m : ℕ) (f : OneParticle) (x : Sector 0 m) :
    annihilateAFinite f (DFinsupp.single (0,m) x)=0 := by
  simp (config := {congrConsts := false}) [annihilateAFinite,annihilateAFiniteSector,DFinsupp.lsum_single]
@[simp] theorem annihilateAFinite_single_succ (n m : ℕ) (f : OneParticle) (x : Sector (n+1) m) :
    annihilateAFinite f (DFinsupp.single (n+1,m) x) =
      DFinsupp.single (n,m) (annihilateASuccSector n m f x) := by
  simp (config := {congrConsts := false}) [annihilateAFinite,annihilateAFiniteSector,DFinsupp.lsum_single]
@[simp] theorem oneBodyAFinite_single (n m : ℕ) (A : OneParticle →L[ℂ] OneParticle) (x : Sector n m) :
    oneBodyAFinite A (DFinsupp.single (n,m) x) = DFinsupp.single (n,m) (oneBodyA n m A x) := by
  simp (config := {congrConsts := false}) [oneBodyAFinite,DFinsupp.lsum_single]
@[simp] theorem oneBodyBFinite_single (n m : ℕ) (B : OneParticle →L[ℂ] OneParticle) (x : Sector n m) :
    oneBodyBFinite B (DFinsupp.single (n,m) x) = DFinsupp.single (n,m) (oneBodyB n m B x) := by
  simp (config := {congrConsts := false}) [oneBodyBFinite,DFinsupp.lsum_single]
@[simp] theorem pairPlusFinite_single (n m : ℕ) (C : PairTensor) (x : Sector n m) :
    pairPlusFinite C (DFinsupp.single (n,m) x) =
      DFinsupp.single (n+1,m+1) (pairCreate n m C x) := by
  simp (config := {congrConsts := false}) [pairPlusFinite,DFinsupp.lsum_single]
@[simp] theorem pairMinusFinite_single_zero_left (m : ℕ) (C : PairTensor) (x : Sector 0 m) :
    pairMinusFinite C (DFinsupp.single (0,m) x)=0 := by
  exact DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (0,m) x
@[simp] theorem pairMinusFinite_single_zero_right (n : ℕ) (C : PairTensor) (x : Sector n 0) :
    pairMinusFinite C (DFinsupp.single (n,0) x)=0 := by
  cases n with
  | zero => exact DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (0,0) x
  | succ n => exact DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (n+1,0) x
@[simp] theorem pairMinusFinite_single_succ (n m : ℕ) (C : PairTensor) (x : Sector (n+1) (m+1)) :
    pairMinusFinite C (DFinsupp.single (n+1,m+1) x) =
      DFinsupp.single (n,m) (pairAnnihilateSucc n m C x) := by
  exact DFinsupp.lsum_single ℂ (pairMinusFiniteSector C) (n+1,m+1) x

/-- Full Core lifting of the earned actual number-A equation. -/
theorem annihilateA_oneBodyAFinite (A : OneParticle →L[ℂ] OneParticle) (f : OneParticle) :
    (annihilateAFinite f).comp (oneBodyAFinite A) =
      (oneBodyAFinite A).comp (annihilateAFinite f) + annihilateAFinite (A.adjoint f) := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  cases n with
  | zero => simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,LinearMap.add_apply,oneBodyAFinite_single,
      annihilateAFinite_single_zero,map_zero,zero_add]
  | succ n =>
    simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,LinearMap.add_apply,oneBodyAFinite_single,
      annihilateAFinite_single_succ]
    have h := congrArg (fun L => L x) (annihilateA_oneBodyA_sector n m A f)
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,DFinsupp.single_add]
      using congrArg (fun y : Fiber (n,m) => (DFinsupp.single (n,m) y : Core)) h

theorem annihilateA_oneBodyBFinite (B : OneParticle →L[ℂ] OneParticle) (f : OneParticle) :
    (annihilateAFinite f).comp (oneBodyBFinite B) =
      (oneBodyBFinite B).comp (annihilateAFinite f) := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  cases n with
  | zero => simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,oneBodyBFinite_single,annihilateAFinite_single_zero,map_zero]
  | succ n =>
    simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,oneBodyBFinite_single,annihilateAFinite_single_succ]
    exact congrArg (fun y : Fiber (n,m) => (DFinsupp.single (n,m) y : Core))
      (congrArg (fun L => L x) (annihilateA_oneBodyB_sector n m B f))

/-- Full Core P+ contraction, including n=0 and every Hilbert C. -/
theorem annihilateA_pairPlusFinite (f : OneParticle) (C : PairTensor) :
    (annihilateAFinite f).comp (pairPlusFinite C) =
      (pairPlusFinite C).comp (annihilateAFinite f) + createBFinite (leftSlice f C) := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  cases n with
  | zero =>
    simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,LinearMap.add_apply,pairPlusFinite_single,
      annihilateAFinite_single_succ,annihilateAFinite_single_zero,map_zero,zero_add,createBFinite_single]
    exact congrArg (fun y : Fiber (0,m+1) => (DFinsupp.single (0,m+1) y : Core))
      (congrArg (fun L => L x) (annihilateA_pairCreate_zero m f C))
  | succ n =>
    simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,LinearMap.add_apply,pairPlusFinite_single,
      annihilateAFinite_single_succ,createBFinite_single]
    have h := congrArg (fun L => L x) (annihilateA_pairCreate_succ n m f C)
    simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,DFinsupp.single_add]
      using congrArg (fun y : Fiber (n+1,m+1) => (DFinsupp.single (n+1,m+1) y : Core)) h

private theorem shifted_diagram_commutes {U V W X Y : Type*}
    (a q : Y → Y) (iu : U → Y) (iv : V → Y) (iw : W → Y) (ix : X → Y)
    (A : U → V) (Q : U → W) (A' : W → X) (Q' : V → X)
    (ha : ∀ u, a (iu u)=iv (A u)) (hq : ∀ u, q (iu u)=iw (Q u))
    (hA : ∀ w, a (iw w)=ix (A' w)) (hQ : ∀ v, q (iv v)=ix (Q' v))
    (hc : ∀ u, A' (Q u)=Q' (A u)) (u : U) : a (q (iu u))=q (a (iu u)) := by
  rw [hq,hA,hc,ha,hQ]

private theorem annihilateA_pairMinus_interior (n m : ℕ) (f : OneParticle)
    (C : PairTensor) (x : Sector (n+2) (m+1)) :
    annihilateAFinite f (pairMinusFinite C (DFinsupp.single (n+2,m+1) x)) =
      pairMinusFinite C (annihilateAFinite f (DFinsupp.single (n+2,m+1) x)) := by
  exact shifted_diagram_commutes
    (annihilateAFinite f) (pairMinusFinite C)
    (fun y : Sector (n+2) (m+1) => (DFinsupp.single (n+2,m+1) y : Core))
    (fun y : Sector (n+1) (m+1) => (DFinsupp.single (n+1,m+1) y : Core))
    (fun y : Sector (n+1) m => (DFinsupp.single (n+1,m) y : Core))
    (fun y : Sector n m => (DFinsupp.single (n,m) y : Core))
    (annihilateASuccSector (n+1) (m+1) f) (pairAnnihilateSucc (n+1) m C)
    (annihilateASuccSector n m f) (pairAnnihilateSucc n m C)
    (annihilateAFinite_single_succ (n+1) (m+1) f)
    (pairMinusFinite_single_succ (n+1) m C)
    (annihilateAFinite_single_succ n m f) (pairMinusFinite_single_succ n m C)
    (fun u => congrArg (fun L => L u) (annihilateA_pairAnnihilate n m f C)) x

private theorem annihilateA_pairMinus_zeroA (m : ℕ) (f : OneParticle)
    (C : PairTensor) (x : Sector 0 m) :
    annihilateAFinite f (pairMinusFinite C (DFinsupp.single (0,m) x)) =
      pairMinusFinite C (annihilateAFinite f (DFinsupp.single (0,m) x)) := by
  rw [pairMinusFinite_single_zero_left,map_zero,annihilateAFinite_single_zero,map_zero]

private theorem annihilateA_pairMinus_zeroB (n : ℕ) (f : OneParticle)
    (C : PairTensor) (x : Sector (n+1) 0) :
    annihilateAFinite f (pairMinusFinite C (DFinsupp.single (n+1,0) x)) =
      pairMinusFinite C (annihilateAFinite f (DFinsupp.single (n+1,0) x)) := by
  rw [pairMinusFinite_single_zero_right,map_zero,
    annihilateAFinite_single_succ,pairMinusFinite_single_zero_right]

private theorem annihilateA_pairMinus_oneA (m : ℕ) (f : OneParticle)
    (C : PairTensor) (x : Sector 1 (m+1)) :
    annihilateAFinite f (pairMinusFinite C (DFinsupp.single (1,m+1) x)) =
      pairMinusFinite C (annihilateAFinite f (DFinsupp.single (1,m+1) x)) := by
  rw [pairMinusFinite_single_succ 0 m C x,annihilateAFinite_single_zero,
    annihilateAFinite_single_succ,pairMinusFinite_single_zero_left]

private theorem annihilateA_pairMinus_single (p : Index) (f : OneParticle)
    (C : PairTensor) (x : Fiber p) :
    annihilateAFinite f (pairMinusFinite C (DFinsupp.single p x)) =
      pairMinusFinite C (annihilateAFinite f (DFinsupp.single p x)) := by
  rcases p with ⟨n,m⟩
  cases n with
  | zero => exact annihilateA_pairMinus_zeroA m f C x
  | succ n =>
    cases m with
    | zero => exact annihilateA_pairMinus_zeroB n f C x
    | succ m =>
      cases n with
      | zero => exact annihilateA_pairMinus_oneA m f C x
      | succ n => exact annihilateA_pairMinus_interior n m f C x

/-- Full Core P- commutation, including n=0,1 and m=0 boundaries. -/
theorem annihilateA_pairMinusFinite (f : OneParticle) (C : PairTensor) :
    (annihilateAFinite f).comp (pairMinusFinite C) =
      (pairMinusFinite C).comp (annihilateAFinite f) := by
  apply DFinsupp.lhom_ext'
  intro p
  apply LinearMap.ext
  intro x
  exact annihilateA_pairMinus_single p f C x

theorem createB_oneBodyAFinite (A : OneParticle →L[ℂ] OneParticle) (g : OneParticle) :
    (createBFinite g).comp (oneBodyAFinite A) =
      (oneBodyAFinite A).comp (createBFinite g) := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,oneBodyAFinite_single,createBFinite_single]
  exact congrArg (fun y : Fiber (n,m+1) => (DFinsupp.single (n,m+1) y : Core))
    (congrArg (fun L => L x) (createB_oneBodyA_sector n m A g))

theorem oneBodyB_createBFinite (B : OneParticle →L[ℂ] OneParticle) (g : OneParticle) :
    (oneBodyBFinite B).comp (createBFinite g) =
      (createBFinite g).comp (oneBodyBFinite B) + createBFinite (B g) := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,LinearMap.add_apply,oneBodyBFinite_single,createBFinite_single]
  have h := congrArg (fun L => L x) (oneBodyB_createB_sector n m B g)
  simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,DFinsupp.single_add]
    using congrArg (fun y : Fiber (n,m+1) => (DFinsupp.single (n,m+1) y : Core)) h

theorem createB_pairPlusFinite (g : OneParticle) (C : PairTensor) :
    (createBFinite g).comp (pairPlusFinite C) =
      (pairPlusFinite C).comp (createBFinite g) := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,pairPlusFinite_single,createBFinite_single]
  exact congrArg (fun y : Fiber (n+1,m+1+1) => (DFinsupp.single (n+1,m+1+1) y : Core))
    (congrArg (fun L => L x) (createB_pairCreate n m g C))

/-- Full Core second-species P- contraction, with correct conjugate
smearing and the otherwise easily lost m=0 boundary. -/
theorem pairMinus_createBFinite (g : OneParticle) (C : PairTensor) :
    (pairMinusFinite C).comp (createBFinite g) =
      (createBFinite g).comp (pairMinusFinite C) + annihilateAFinite (rightSlice g C) := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  apply LinearMap.ext
  intro x
  cases n with
  | zero => simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,LinearMap.add_apply,createBFinite_single,
      pairMinusFinite_single_zero_left,annihilateAFinite_single_zero,map_zero,zero_add]
  | succ n =>
    cases m with
    | zero =>
      simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,LinearMap.add_apply,createBFinite_single,
        pairMinusFinite_single_succ,pairMinusFinite_single_zero_right,
        annihilateAFinite_single_succ,map_zero,zero_add]
      exact congrArg (fun y : Fiber (n,0) => (DFinsupp.single (n,0) y : Core))
        (congrArg (fun L => L x) (pairAnnihilate_createB_zero n g C))
    | succ m =>
      simp (config := {congrConsts := false}) only [LinearMap.comp_apply,DFinsupp.lsingle_apply,LinearMap.add_apply,createBFinite_single,
        pairMinusFinite_single_succ,annihilateAFinite_single_succ]
      have h := congrArg (fun L => L x) (pairAnnihilate_createB_succ n m g C)
      simpa (config := {congrConsts := false}) only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,DFinsupp.single_add]
        using congrArg (fun y : Fiber (n,m+1) => (DFinsupp.single (n,m+1) y : Core)) h

private theorem linear_commutator_five {V : Type*} [AddCommGroup V] [Module ℂ V]
    (nu : ℂ) (K A B P Q : V →ₗ[ℂ] V) :
    K.comp (nu • LinearMap.id+A+B+P+Q) -
      (nu • LinearMap.id+A+B+P+Q).comp K =
      (K.comp A-A.comp K)+(K.comp B-B.comp K)+
        (K.comp P-P.comp K)+(K.comp Q-Q.comp K) := by
  simp (config := {congrConsts := false}) only [LinearMap.comp_add,LinearMap.add_comp,
    LinearMap.comp_smul,LinearMap.smul_comp,LinearMap.comp_id,LinearMap.id_comp]
  abel

private theorem linear_commutator_five_positive {V : Type*} [AddCommGroup V] [Module ℂ V]
    (nu : ℂ) (K A B P Q X Y : V →ₗ[ℂ] V)
    (hA : K.comp A=A.comp K+X) (hB : K.comp B=B.comp K)
    (hP : K.comp P=P.comp K+Y) (hQ : K.comp Q=Q.comp K) :
    K.comp (nu • LinearMap.id+A+B+P+Q) -
      (nu • LinearMap.id+A+B+P+Q).comp K = X+Y := by
  rw [linear_commutator_five,hA,hB,hP,hQ]
  abel

private theorem linear_commutator_five_negative {V : Type*} [AddCommGroup V] [Module ℂ V]
    (nu : ℂ) (K A B P Q X Y : V →ₗ[ℂ] V)
    (hA : K.comp A=A.comp K) (hB : B.comp K=K.comp B+X)
    (hP : K.comp P=P.comp K) (hQ : Q.comp K=K.comp Q+Y) :
    K.comp (nu • LinearMap.id+A+B+P+Q) -
      (nu • LinearMap.id+A+B+P+Q).comp K = -X-Y := by
  rw [linear_commutator_five,hA,hB,hP,hQ]
  abel

/-- Terminal actual operator law on the FULL physical finite-particle Core.
No alphabet, prepared word, radius, mode cap or CCR hypothesis occurs. -/
theorem annihilateA_hFinite (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (f : OneParticle) :
    (annihilateAFinite f).comp (hFinite nu A B C) -
      (hFinite nu A B C).comp (annihilateAFinite f) =
        annihilateAFinite (A.adjoint f) + createBFinite (leftSlice f C) := by
  exact linear_commutator_five_positive (nu:ℂ) (annihilateAFinite f)
    (oneBodyAFinite A) (oneBodyBFinite B) (pairPlusFinite C) (pairMinusFinite C)
    (annihilateAFinite (A.adjoint f)) (createBFinite (leftSlice f C))
    (annihilateA_oneBodyAFinite A f) (annihilateA_oneBodyBFinite B f)
    (annihilateA_pairPlusFinite f C) (annihilateA_pairMinusFinite f C)

/-- Terminal actual antiparticle-creator law, with literal B transpose
and pair adjoint signs fixed by physical tensor adjoints. -/
theorem createB_hFinite (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (g : OneParticle) :
    (createBFinite g).comp (hFinite nu A B C) -
      (hFinite nu A B C).comp (createBFinite g) =
        -createBFinite (B g) - annihilateAFinite (rightSlice g C) := by
  exact linear_commutator_five_negative (nu:ℂ) (createBFinite g)
    (oneBodyAFinite A) (oneBodyBFinite B) (pairPlusFinite C) (pairMinusFinite C)
    (createBFinite (B g)) (annihilateAFinite (rightSlice g C))
    (createB_oneBodyAFinite A g) (oneBodyB_createBFinite B g)
    (createB_pairPlusFinite g C) (pairMinus_createBFinite g C)

/-- Same terminal equation as an actual Fock-vector identity on EVERY
Core input, via the accepted injective physical finiteEmbedding. -/
theorem annihilateA_hFinite_physical (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (f : OneParticle) (v : Core) :
    finiteEmbedding (annihilateAFinite f (hFinite nu A B C v)) -
      quadraticCore nu A B C (annihilateAFinite f v) =
        annihilateACore (A.adjoint f) v + createBCore (leftSlice f C) v := by
  have h := congrArg finiteEmbedding
    (LinearMap.congr_fun (annihilateA_hFinite nu A B C f) v)
  have he (w : Core) : finiteEmbedding (hFinite nu A B C w) = quadraticCore nu A B C w :=
    LinearMap.congr_fun (hFinite_embedding nu A B C) w
  simpa (config := {congrConsts := false}) only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    map_sub,map_add,annihilateACore,createBCore,he] using h

theorem createB_hFinite_physical (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (g : OneParticle) (v : Core) :
    finiteEmbedding (createBFinite g (hFinite nu A B C v)) -
      quadraticCore nu A B C (createBFinite g v) =
        -createBCore (B g) v - annihilateACore (rightSlice g C) v := by
  have h := congrArg finiteEmbedding
    (LinearMap.congr_fun (createB_hFinite nu A B C g) v)
  have he (w : Core) : finiteEmbedding (hFinite nu A B C w) = quadraticCore nu A B C w :=
    LinearMap.congr_fun (hFinite_embedding nu A B C) w
  simpa (config := {congrConsts := false}) only [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.comp_apply,
    map_sub,map_neg,annihilateACore,createBCore,he] using h

end SixBirdsQGGR.Literature.ActualQuadraticFieldLaw
end
