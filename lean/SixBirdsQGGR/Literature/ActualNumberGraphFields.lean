import SixBirdsQGGR.Literature.ActualQuadraticFieldLaw

/-! Actual number-graph field extensions. The actual full-Core parent was
checked in P6474; this module's qualification is recorded separately.
Actual finite fields precede their extensions. No graph field, commutator,
or evolution premise is supplied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators TensorProduct InnerProductSpace Topology
open UniformSpace

namespace SixBirdsQGGR.Literature.ActualNumberGraphFields
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors
open PhysicalOccupationDomains PhysicalOccupationGenerators ActualQuadraticFieldLaw

local instance graphFieldFockNormed : NormedAddCommGroup Fock := domainFockNormed
local instance graphFieldFockSeminormed : SeminormedAddCommGroup Fock := domainFockSeminormed
local instance graphFieldFockAddGroup : AddCommGroup Fock := domainFockAddGroup
local instance graphFieldFockAddMonoid : AddCommMonoid Fock := domainFockAddMonoid
local instance graphFieldFockInner : InnerProductSpace ℂ Fock := domainFockInner
local instance graphFieldFockComplex : NormedSpace ℂ Fock := domainFockComplex
local instance graphFieldFockModule : Module ℂ Fock := domainFockModule
local instance graphFieldFockReal : NormedSpace ℝ Fock := domainFockReal
local instance graphFieldFockRealModule : Module ℝ Fock := domainFockRealModule
local instance graphFieldSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := domainSectorInner n m
local instance graphFieldSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := domainSectorComplex n m
local instance graphFieldSectorModule (n m : ℕ) : Module ℂ (Sector n m) := domainSectorModule n m
local instance graphFieldCoreModule : Module ℂ Core := domainCoreModule
local instance graphFieldDecidableNonzero (p : Index) (x : Fiber p) : Decidable (x ≠ 0) :=
  domainDecidableNonzero p x
local instance graphFieldSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance graphFieldSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance graphFieldCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance graphFieldPairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance graphFieldPairModule : Module ℂ PairTensor := physicalPairModule

private theorem scaled_contraction {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : E →L[ℂ] F) (hP : ‖P‖≤1) (c : ℂ) (u : E) :
    ‖c • P u‖≤‖c‖*‖u‖ := by
  calc
    _ = ‖c‖*‖P u‖ := norm_smul c (P u)
    _ ≤ ‖c‖*(1*‖u‖) := mul_le_mul_of_nonneg_left
      (P.le_of_opNorm_le hP u) (norm_nonneg c)
    _ = _ := by rw [one_mul]

/-- Independent actual degree-creator estimate, from insertion followed by
orthogonal projection. No modal occupation ladder is used. -/
theorem createDegree_bound (n : ℕ) (f : OneParticle) (x : symmetricPower n) :
    ‖createDegree n f x‖ ≤ Real.sqrt (n+1:ℝ)*‖f‖*‖x‖ := by
  have he : createDegree n f x = (Real.sqrt (n+1:ℝ):ℂ) •
      insertSymmetric n (HilbertTensor.tmul f x) := by
    rw [insertSymmetric_tmul]
    rfl
  have hc : ‖(Real.sqrt (n+1:ℝ):ℂ)‖=Real.sqrt (n+1:ℝ) := by
    simp (config := {congrConsts := false}) only [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have ht := HilbertTensor.norm_tmul f x
  have hp := congrArg₂ (fun a b : ℝ => a*b) hc ht
  calc
    ‖createDegree n f x‖ = ‖(Real.sqrt (n+1:ℝ):ℂ) •
        insertSymmetric n (HilbertTensor.tmul f x)‖ := congrArg norm he
    _ ≤ ‖(Real.sqrt (n+1:ℝ):ℂ)‖*‖HilbertTensor.tmul f x‖ :=
      scaled_contraction (insertSymmetric n) (norm_insertSymmetric_le n) _ _
    _ = _ := hp.trans (mul_assoc _ _ _).symm

theorem createDegree_norm_le (n : ℕ) (f : OneParticle) :
    ‖createDegree n f‖ ≤ Real.sqrt (n+1:ℝ)*‖f‖ :=
  (createDegree n f).opNorm_le_bound (by positivity) (createDegree_bound n f)

theorem annihilateDegree_norm_le (n : ℕ) (f : OneParticle) :
    ‖annihilateDegree n f‖ ≤ Real.sqrt (n+1:ℝ)*‖f‖ := by
  change ‖(createDegree n f).adjoint‖≤Real.sqrt (n+1:ℝ)*‖f‖
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact createDegree_norm_le n f

private theorem tensor_map_id_norm {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A : E →L[ℂ] G) :
    ‖HilbertTensor.map A (ContinuousLinearMap.id ℂ F)‖ ≤ ‖A‖ := by
  have hi : ‖ContinuousLinearMap.id ℂ F‖≤1 := ContinuousLinearMap.norm_id_le
  have hb := mul_le_mul_of_nonneg_left hi (norm_nonneg A)
  exact (HilbertTensor.norm_map_le_op A (ContinuousLinearMap.id ℂ F)).trans
    (by simpa (config := {congrConsts := false}) only [mul_one] using hb)

private theorem tensor_id_map_norm {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (B : F →L[ℂ] G) :
    ‖HilbertTensor.map (ContinuousLinearMap.id ℂ E) B‖ ≤ ‖B‖ := by
  have hi : ‖ContinuousLinearMap.id ℂ E‖≤1 := ContinuousLinearMap.norm_id_le
  have hb := mul_le_mul_of_nonneg_right hi (norm_nonneg B)
  exact (HilbertTensor.norm_map_le_op (ContinuousLinearMap.id ℂ E) B).trans
    (by simpa (config := {congrConsts := false}) only [one_mul] using hb)

theorem createASector_bound (n m : ℕ) (f : OneParticle) (x : Sector n m) :
    ‖createASector n m f x‖ ≤ Real.sqrt (n+1:ℝ)*‖f‖*‖x‖ :=
  (createASector n m f).le_of_opNorm_le
    ((tensor_map_id_norm (createDegree n f)).trans (createDegree_norm_le n f)) x

theorem createBSector_bound (n m : ℕ) (f : OneParticle) (x : Sector n m) :
    ‖createBSector n m f x‖ ≤ Real.sqrt (m+1:ℝ)*‖f‖*‖x‖ :=
  (createBSector n m f).le_of_opNorm_le
    ((tensor_id_map_norm (createDegree m f)).trans (createDegree_norm_le m f)) x

theorem annihilateASuccSector_bound (n m : ℕ) (f : OneParticle) (x : Sector (n+1) m) :
    ‖annihilateASuccSector n m f x‖ ≤ Real.sqrt (n+1:ℝ)*‖f‖*‖x‖ :=
  (annihilateASuccSector n m f).le_of_opNorm_le
    ((tensor_map_id_norm (annihilateDegree n f)).trans (annihilateDegree_norm_le n f)) x

theorem annihilateBSuccSector_bound (n m : ℕ) (f : OneParticle) (x : Sector n (m+1)) :
    ‖annihilateBSuccSector n m f x‖ ≤ Real.sqrt (m+1:ℝ)*‖f‖*‖x‖ :=
  (annihilateBSuccSector n m f).le_of_opNorm_le
    ((tensor_id_map_norm (annihilateDegree m f)).trans (annihilateDegree_norm_le m f)) x

@[simp] theorem annihilateBFinite_single_zero (n : ℕ) (f : OneParticle) (x : Sector n 0) :
    annihilateBFinite f (DFinsupp.single (n,0) x)=0 := by
  delta annihilateBFinite
  exact DFinsupp.lsum_single ℂ (annihilateBFiniteSector f) (n,0) x

@[simp] theorem annihilateBFinite_single_succ (n m : ℕ) (f : OneParticle) (x : Sector n (m+1)) :
    annihilateBFinite f (DFinsupp.single (n,m+1) x)=
      DFinsupp.single (n,m) (annihilateBSuccSector n m f x) := by
  delta annihilateBFinite
  exact DFinsupp.lsum_single ℂ (annihilateBFiniteSector f) (n,m+1) x

private theorem finite_pythagoras (s : Finset Index) (f : Index → Fock)
    (hf : ∀ p ∈ s,∀ r ∈ s,p≠r → inner ℂ (f p) (f r)=0) :
    ‖∑ p ∈ s,f p‖^2=∑ p ∈ s,‖f p‖^2 := by
  have he : inner ℂ (∑ p ∈ s,f p) (∑ p ∈ s,f p)=∑ p ∈ s,inner ℂ (f p) (f p) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro p hp
    rw [inner_sum]
    exact Finset.sum_eq_single p (fun r hr hrp => hf p hp r hr hrp.symm) (fun h => (h hp).elim)
  have hre (x : Fock) : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have h := congrArg Complex.re he
  simpa (config := {congrConsts := false}) only [Complex.re_sum,hre] using h

private theorem core_expansion (L : Core →ₗ[ℂ] Fock) (v : Core) :
    L v=∑ p ∈ v.support,L (DFinsupp.single p (v p)) := by
  classical
  have hv : (∑ p ∈ v.support,DFinsupp.single p (v p)) = v := DFinsupp.sum_single
  calc
    L v = L (∑ p ∈ v.support,DFinsupp.single p (v p)) := congrArg L hv.symm
    _ = _ := by simp (config := {congrConsts := false}) only [map_sum]

/-- Pythagoras on actual distinct shifted sectors controls the entire Core.
This is a general law instantiated by the actual four finite fields below. -/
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
    simpa (config := {congrConsts := false}) only [mul_pow,mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) (hloc p (v p)) 2
  nlinarith [norm_nonneg (L v),mul_nonneg hc (norm_nonneg (weightedEmbedding q v))]

private theorem sqrt_le_weight (p : Index) (d : ℝ) (hd : d ≤ g p) :
    Real.sqrt d ≤ g p := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨(occupationWeight_pos p).le, ?_⟩
  nlinarith [g_one_le p]

/-- ONE all-q scalar/sector law for shifts. a=2 for creation, a=1 for lowering. -/
private theorem weighted_single_shift_bound (q : ℕ) (p r : Index)
    (D : Fiber p →L[ℂ] Fiber r) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hshift : g r ≤ a*g p) (hD : ∀ x, ‖D x‖≤g p*b*‖x‖) (x : Fiber p) :
    ‖weightedEmbedding q (DFinsupp.single r (D x))‖≤
      (a^q*b)*g p^(q+1)*‖x‖ := by
  simp (config := {congrConsts := false}) only [weightedEmbedding_single,norm_smul,weight,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (occupationWeight_pos r).le q),LinearIsometry.norm_map]
  have hp : g r^q ≤ (a*g p)^q := pow_le_pow_left₀ (occupationWeight_pos r).le hshift q
  calc
    _ ≤ g r^q*(g p*b*‖x‖) :=
      mul_le_mul_of_nonneg_left (hD x) (pow_nonneg (occupationWeight_pos r).le q)
    _ ≤ (a*g p)^q*(g p*b*‖x‖) :=
      mul_le_mul_of_nonneg_right hp
        (mul_nonneg (mul_nonneg (occupationWeight_pos p).le hb) (norm_nonneg x))
    _ = _ := by rw [mul_pow,pow_succ]; ring

private theorem weighted_orthogonal_of_single (q : ℕ) (v w : Core)
    (p r : Index) (x : Fiber p) (y : Fiber r)
    (hv : v=DFinsupp.single p x) (hw : w=DFinsupp.single r y) (hpr : p≠r) :
    inner ℂ (weightedEmbedding q v) (weightedEmbedding q w)=0 := by
  rw [hv,hw]
  simp (config := {congrConsts := false}) only [weightedEmbedding_single,
    inner_smul_left,inner_smul_right,sector_orthogonal _ _ hpr,mul_zero,zero_mul]

private theorem createA_weighted_orthogonal (q : ℕ) (f : OneParticle)
    (p r : Index) (hpr : p≠r) (x : Fiber p) (y : Fiber r) :
    inner ℂ (weightedEmbedding q (createAFinite f (DFinsupp.single p x)))
      (weightedEmbedding q (createAFinite f (DFinsupp.single r y)))=0 := by
  have hs : (p.1+1,p.2)≠(r.1+1,r.2) := by
    intro h
    have hx := congrArg (fun z : Index => z.1) h
    have hy := congrArg (fun z : Index => z.2) h
    apply hpr
    exact Prod.ext (Nat.add_right_cancel hx) hy
  have hv : createAFinite f (DFinsupp.single p x)=
      DFinsupp.single (p.1+1,p.2) (createASector p.1 p.2 f x) := by
    exact ActualQuadraticFieldLaw.createAFinite_single p.1 p.2 f x
  have hw : createAFinite f (DFinsupp.single r y)=
      DFinsupp.single (r.1+1,r.2) (createASector r.1 r.2 f y) := by
    exact ActualQuadraticFieldLaw.createAFinite_single r.1 r.2 f y
  exact weighted_orthogonal_of_single q _ _ _ _ _ _ hv hw hs

private theorem createB_weighted_orthogonal (q : ℕ) (f : OneParticle)
    (p r : Index) (hpr : p≠r) (x : Fiber p) (y : Fiber r) :
    inner ℂ (weightedEmbedding q (createBFinite f (DFinsupp.single p x)))
      (weightedEmbedding q (createBFinite f (DFinsupp.single r y)))=0 := by
  have hs : (p.1,p.2+1)≠(r.1,r.2+1) := by
    intro h
    have hx := congrArg (fun z : Index => z.1) h
    have hy := congrArg (fun z : Index => z.2) h
    apply hpr
    exact Prod.ext hx (Nat.add_right_cancel hy)
  have hv : createBFinite f (DFinsupp.single p x)=
      DFinsupp.single (p.1,p.2+1) (createBSector p.1 p.2 f x) := by
    exact ActualQuadraticFieldLaw.createBFinite_single p.1 p.2 f x
  have hw : createBFinite f (DFinsupp.single r y)=
      DFinsupp.single (r.1,r.2+1) (createBSector r.1 r.2 f y) := by
    exact ActualQuadraticFieldLaw.createBFinite_single r.1 r.2 f y
  exact weighted_orthogonal_of_single q _ _ _ _ _ _ hv hw hs

private theorem annihilateA_weighted_orthogonal (q : ℕ) (f : OneParticle)
    (p r : Index) (hpr : p≠r) (x : Fiber p) (y : Fiber r) :
    inner ℂ (weightedEmbedding q (annihilateAFinite f (DFinsupp.single p x)))
      (weightedEmbedding q (annihilateAFinite f (DFinsupp.single r y)))=0 := by
  rcases p with ⟨n,m⟩
  rcases r with ⟨i,j⟩
  cases n with
  | zero => rw [annihilateAFinite_single_zero,map_zero,inner_zero_left]
  | succ n =>
    cases i with
    | zero => rw [annihilateAFinite_single_zero,map_zero,inner_zero_right]
    | succ i =>
      have hs : (n,m)≠(i,j) := by
        intro h
        have hx := congrArg (fun z : Index => z.1) h
        have hy := congrArg (fun z : Index => z.2) h
        have hsx := congrArg Nat.succ hx
        apply hpr
        exact Prod.ext hsx hy
      simp (config := {congrConsts := false}) only [annihilateAFinite_single_succ,weightedEmbedding_single,
        inner_smul_left,inner_smul_right,sector_orthogonal _ _ hs,mul_zero,zero_mul]

private theorem annihilateB_weighted_orthogonal (q : ℕ) (f : OneParticle)
    (p r : Index) (hpr : p≠r) (x : Fiber p) (y : Fiber r) :
    inner ℂ (weightedEmbedding q (annihilateBFinite f (DFinsupp.single p x)))
      (weightedEmbedding q (annihilateBFinite f (DFinsupp.single r y)))=0 := by
  rcases p with ⟨n,m⟩
  rcases r with ⟨i,j⟩
  cases m with
  | zero => rw [annihilateBFinite_single_zero,map_zero,inner_zero_left]
  | succ m =>
    cases j with
    | zero => rw [annihilateBFinite_single_zero,map_zero,inner_zero_right]
    | succ j =>
      have hs : (n,m)≠(i,j) := by
        intro h
        have hx := congrArg (fun z : Index => z.1) h
        have hy := congrArg (fun z : Index => z.2) h
        have hsy := congrArg Nat.succ hy
        apply hpr
        exact Prod.ext hx hsy
      simp (config := {congrConsts := false}) only [annihilateBFinite_single_succ,weightedEmbedding_single,
        inner_smul_left,inner_smul_right,sector_orthogonal _ _ hs,mul_zero,zero_mul]

/-- Actual full-Core weighted creator bound: one formula for every q and profile. -/
theorem createAFinite_weighted_bound (q : ℕ) (f : OneParticle) (v : Core) :
    ‖weightedEmbedding q (createAFinite f v)‖≤
      ((2:ℝ)^q*‖f‖)*‖weightedEmbedding (q+1) v‖ := by
  apply weighted_core_bound (q+1) ((weightedEmbedding q).comp (createAFinite f))
    ((2:ℝ)^q*‖f‖) (by positivity) (createA_weighted_orthogonal q f) ?_ v
  rintro ⟨n,m⟩ x
  change ‖weightedEmbedding q (createAFinite f (DFinsupp.single (n,m) x))‖≤_
  rw [createAFinite_single]
  apply weighted_single_shift_bound q (n,m) (n+1,m) (createASector n m f) 2 ‖f‖
    (by norm_num) (norm_nonneg _) ?_ ?_ x
  · unfold g occupationWeight
    push_cast
    linarith [(show (0:ℝ)≤(n:ℝ) from Nat.cast_nonneg n),(show (0:ℝ)≤(m:ℝ) from Nat.cast_nonneg m)]
  · intro z
    have hn : (n+1:ℝ)≤g (n,m) := by
      unfold g occupationWeight
      push_cast
      linarith [(show (0:ℝ)≤(m:ℝ) from Nat.cast_nonneg m)]
    exact (createASector_bound n m f z).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sqrt_le_weight (n,m) (n+1:ℝ) hn) (norm_nonneg f))
        (norm_nonneg z))

theorem createBFinite_weighted_bound (q : ℕ) (f : OneParticle) (v : Core) :
    ‖weightedEmbedding q (createBFinite f v)‖≤
      ((2:ℝ)^q*‖f‖)*‖weightedEmbedding (q+1) v‖ := by
  apply weighted_core_bound (q+1) ((weightedEmbedding q).comp (createBFinite f))
    ((2:ℝ)^q*‖f‖) (by positivity) (createB_weighted_orthogonal q f) ?_ v
  rintro ⟨n,m⟩ x
  change ‖weightedEmbedding q (createBFinite f (DFinsupp.single (n,m) x))‖≤_
  rw [createBFinite_single]
  apply weighted_single_shift_bound q (n,m) (n,m+1) (createBSector n m f) 2 ‖f‖
    (by norm_num) (norm_nonneg _) ?_ ?_ x
  · unfold g occupationWeight
    push_cast
    linarith [(show (0:ℝ)≤(n:ℝ) from Nat.cast_nonneg n),(show (0:ℝ)≤(m:ℝ) from Nat.cast_nonneg m)]
  · intro z
    have hm : (m+1:ℝ)≤g (n,m) := by
      unfold g occupationWeight
      push_cast
      linarith [(show (0:ℝ)≤(n:ℝ) from Nat.cast_nonneg n)]
    exact (createBSector_bound n m f z).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sqrt_le_weight (n,m) (m+1:ℝ) hm) (norm_nonneg f))
        (norm_nonneg z))

/-- Lowering has no weight inflation and is zero at the actual species vacuum. -/
theorem annihilateAFinite_weighted_bound (q : ℕ) (f : OneParticle) (v : Core) :
    ‖weightedEmbedding q (annihilateAFinite f v)‖≤
      ‖f‖*‖weightedEmbedding (q+1) v‖ := by
  apply weighted_core_bound (q+1) ((weightedEmbedding q).comp (annihilateAFinite f))
    ‖f‖ (norm_nonneg _) (annihilateA_weighted_orthogonal q f) ?_ v
  rintro ⟨n,m⟩ x
  cases n with
  | zero =>
    change ‖weightedEmbedding q (annihilateAFinite f (DFinsupp.single (0,m) x))‖≤_
    rw [annihilateAFinite_single_zero,map_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg f)
      (pow_nonneg (occupationWeight_pos (0,m)).le (q+1))) (norm_nonneg x)
  | succ n =>
    change ‖weightedEmbedding q (annihilateAFinite f (DFinsupp.single (n+1,m) x))‖≤_
    rw [annihilateAFinite_single_succ]
    have hs : g (n,m)≤1*g (n+1,m) := by
      unfold g occupationWeight
      push_cast
      linarith
    have hD : ∀ z : Sector (n+1) m,
        ‖annihilateASuccSector n m f z‖≤g (n+1,m)*‖f‖*‖z‖ := by
      intro z
      have hn : (n+1:ℝ)≤g (n+1,m) := by
        unfold g occupationWeight
        push_cast
        linarith [(show (0:ℝ)≤(m:ℝ) from Nat.cast_nonneg m)]
      exact (annihilateASuccSector_bound n m f z).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sqrt_le_weight (n+1,m) (n+1:ℝ) hn) (norm_nonneg f))
          (norm_nonneg z))
    simpa (config := {congrConsts := false}) only [one_pow,one_mul] using weighted_single_shift_bound q
      (n+1,m) (n,m) (annihilateASuccSector n m f) 1 ‖f‖
      (by norm_num) (norm_nonneg _) hs hD x

theorem annihilateBFinite_weighted_bound (q : ℕ) (f : OneParticle) (v : Core) :
    ‖weightedEmbedding q (annihilateBFinite f v)‖≤
      ‖f‖*‖weightedEmbedding (q+1) v‖ := by
  apply weighted_core_bound (q+1) ((weightedEmbedding q).comp (annihilateBFinite f))
    ‖f‖ (norm_nonneg _) (annihilateB_weighted_orthogonal q f) ?_ v
  rintro ⟨n,m⟩ x
  cases m with
  | zero =>
    change ‖weightedEmbedding q (annihilateBFinite f (DFinsupp.single (n,0) x))‖≤_
    rw [annihilateBFinite_single_zero,map_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg f)
      (pow_nonneg (occupationWeight_pos (n,0)).le (q+1))) (norm_nonneg x)
  | succ m =>
    change ‖weightedEmbedding q (annihilateBFinite f (DFinsupp.single (n,m+1) x))‖≤_
    rw [annihilateBFinite_single_succ]
    have hs : g (n,m)≤1*g (n,m+1) := by
      unfold g occupationWeight
      push_cast
      linarith
    have hD : ∀ z : Sector n (m+1),
        ‖annihilateBSuccSector n m f z‖≤g (n,m+1)*‖f‖*‖z‖ := by
      intro z
      have hm : (m+1:ℝ)≤g (n,m+1) := by
        unfold g occupationWeight
        push_cast
        linarith [(show (0:ℝ)≤(n:ℝ) from Nat.cast_nonneg n)]
      exact (annihilateBSuccSector_bound n m f z).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sqrt_le_weight (n,m+1) (m+1:ℝ) hm) (norm_nonneg f))
          (norm_nonneg z))
    simpa (config := {congrConsts := false}) only [one_pow,one_mul] using weighted_single_shift_bound q
      (n,m+1) (n,m) (annihilateBSuccSector n m f) 1 ‖f‖
      (by norm_num) (norm_nonneg _) hs hD x

/-- Completion of the EXISTING actual createAFinite, with one number weight lost. -/
def createAGraph (q : ℕ) (f : OneParticle) : Graph (q+1) →L[ℂ] Graph q :=
  ((weightedEmbedding q).comp (createAFinite f)).extendOfNorm (weightedEmbedding (q+1))

@[simp] theorem createAGraph_core (q : ℕ) (f : OneParticle) (v : Core) :
    createAGraph q f (weightedEmbedding (q+1) v)=weightedEmbedding q (createAFinite f v) :=
  LinearMap.extendOfNorm_eq (weightedEmbedding_denseRange (q+1))
    ⟨((2:ℝ)^q*‖f‖),createAFinite_weighted_bound q f⟩ v

theorem createAGraph_norm_le (q : ℕ) (f : OneParticle) :
    ‖createAGraph q f‖≤((2:ℝ)^q*‖f‖) :=
  LinearMap.opNorm_extendOfNorm_le (weightedEmbedding_denseRange (q+1))
    (by positivity) (createAFinite_weighted_bound q f)

theorem createAGraph_bound (q : ℕ) (f : OneParticle) (z : Graph (q+1)) :
    ‖createAGraph q f z‖≤((2:ℝ)^q*‖f‖)*‖z‖ :=
  (createAGraph q f).le_of_opNorm_le (createAGraph_norm_le q f) z

/-- Exact actual Core/physical return, with finiteEmbedding retained. -/
theorem createAGraph_physical_core (q : ℕ) (f : OneParticle) (v : Core) :
    embedGraph q (createAGraph q f (weightedEmbedding (q+1) v))=createACore f v := by
  change embedGraph q (createAGraph q f (weightedEmbedding (q+1) v))=
    finiteEmbedding (createAFinite f v)
  rw [createAGraph_core,embedGraph_core]

/-- Compatibility with every accepted number-graph inclusion. -/
theorem createAGraph_inclusion (q r : ℕ) (hqr : q≤r) (f : OneParticle) (z : Graph (r+1)) :
    graphInclusion q r (createAGraph r f z)=
      createAGraph q f (graphInclusion (q+1) (r+1) z) := by
  refine (weightedEmbedding_denseRange (r+1)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [createAGraph_core,graphInclusion_core q r hqr,
      graphInclusion_core (q+1) (r+1) (by omega),createAGraph_core]

/-- All graph extensions agree with the SAME physical D1 field. -/
theorem createAGraph_physical_return (q : ℕ) (f : OneParticle) (z : Graph (q+1)) :
    embedGraph q (createAGraph q f z)=
      createAGraph 0 f (graphInclusion 1 (q+1) z) := by
  refine (weightedEmbedding_denseRange (q+1)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [createAGraph_core,embedGraph_core,
      graphInclusion_core 1 (q+1) (by omega),createAGraph_core,weightedEmbedding_zero]

/-- Completion of the EXISTING actual createBFinite, with one number weight lost. -/
def createBGraph (q : ℕ) (f : OneParticle) : Graph (q+1) →L[ℂ] Graph q :=
  ((weightedEmbedding q).comp (createBFinite f)).extendOfNorm (weightedEmbedding (q+1))

@[simp] theorem createBGraph_core (q : ℕ) (f : OneParticle) (v : Core) :
    createBGraph q f (weightedEmbedding (q+1) v)=weightedEmbedding q (createBFinite f v) :=
  LinearMap.extendOfNorm_eq (weightedEmbedding_denseRange (q+1))
    ⟨((2:ℝ)^q*‖f‖),createBFinite_weighted_bound q f⟩ v

theorem createBGraph_norm_le (q : ℕ) (f : OneParticle) :
    ‖createBGraph q f‖≤((2:ℝ)^q*‖f‖) :=
  LinearMap.opNorm_extendOfNorm_le (weightedEmbedding_denseRange (q+1))
    (by positivity) (createBFinite_weighted_bound q f)

theorem createBGraph_bound (q : ℕ) (f : OneParticle) (z : Graph (q+1)) :
    ‖createBGraph q f z‖≤((2:ℝ)^q*‖f‖)*‖z‖ :=
  (createBGraph q f).le_of_opNorm_le (createBGraph_norm_le q f) z

/-- Exact actual Core/physical return, with finiteEmbedding retained. -/
theorem createBGraph_physical_core (q : ℕ) (f : OneParticle) (v : Core) :
    embedGraph q (createBGraph q f (weightedEmbedding (q+1) v))=createBCore f v := by
  change embedGraph q (createBGraph q f (weightedEmbedding (q+1) v))=
    finiteEmbedding (createBFinite f v)
  rw [createBGraph_core,embedGraph_core]

/-- Compatibility with every accepted number-graph inclusion. -/
theorem createBGraph_inclusion (q r : ℕ) (hqr : q≤r) (f : OneParticle) (z : Graph (r+1)) :
    graphInclusion q r (createBGraph r f z)=
      createBGraph q f (graphInclusion (q+1) (r+1) z) := by
  refine (weightedEmbedding_denseRange (r+1)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [createBGraph_core,graphInclusion_core q r hqr,
      graphInclusion_core (q+1) (r+1) (by omega),createBGraph_core]

/-- All graph extensions agree with the SAME physical D1 field. -/
theorem createBGraph_physical_return (q : ℕ) (f : OneParticle) (z : Graph (q+1)) :
    embedGraph q (createBGraph q f z)=
      createBGraph 0 f (graphInclusion 1 (q+1) z) := by
  refine (weightedEmbedding_denseRange (q+1)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [createBGraph_core,embedGraph_core,
      graphInclusion_core 1 (q+1) (by omega),createBGraph_core,weightedEmbedding_zero]

/-- Completion of the EXISTING actual annihilateAFinite, with one number weight lost. -/
def annihilateAGraph (q : ℕ) (f : OneParticle) : Graph (q+1) →L[ℂ] Graph q :=
  ((weightedEmbedding q).comp (annihilateAFinite f)).extendOfNorm (weightedEmbedding (q+1))

@[simp] theorem annihilateAGraph_core (q : ℕ) (f : OneParticle) (v : Core) :
    annihilateAGraph q f (weightedEmbedding (q+1) v)=weightedEmbedding q (annihilateAFinite f v) :=
  LinearMap.extendOfNorm_eq (weightedEmbedding_denseRange (q+1))
    ⟨‖f‖,annihilateAFinite_weighted_bound q f⟩ v

theorem annihilateAGraph_norm_le (q : ℕ) (f : OneParticle) :
    ‖annihilateAGraph q f‖≤‖f‖ :=
  LinearMap.opNorm_extendOfNorm_le (weightedEmbedding_denseRange (q+1))
    (by positivity) (annihilateAFinite_weighted_bound q f)

theorem annihilateAGraph_bound (q : ℕ) (f : OneParticle) (z : Graph (q+1)) :
    ‖annihilateAGraph q f z‖≤‖f‖*‖z‖ :=
  (annihilateAGraph q f).le_of_opNorm_le (annihilateAGraph_norm_le q f) z

/-- Exact actual Core/physical return, with finiteEmbedding retained. -/
theorem annihilateAGraph_physical_core (q : ℕ) (f : OneParticle) (v : Core) :
    embedGraph q (annihilateAGraph q f (weightedEmbedding (q+1) v))=annihilateACore f v := by
  change embedGraph q (annihilateAGraph q f (weightedEmbedding (q+1) v))=
    finiteEmbedding (annihilateAFinite f v)
  rw [annihilateAGraph_core,embedGraph_core]

/-- Compatibility with every accepted number-graph inclusion. -/
theorem annihilateAGraph_inclusion (q r : ℕ) (hqr : q≤r) (f : OneParticle) (z : Graph (r+1)) :
    graphInclusion q r (annihilateAGraph r f z)=
      annihilateAGraph q f (graphInclusion (q+1) (r+1) z) := by
  refine (weightedEmbedding_denseRange (r+1)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [annihilateAGraph_core,graphInclusion_core q r hqr,
      graphInclusion_core (q+1) (r+1) (by omega),annihilateAGraph_core]

/-- All graph extensions agree with the SAME physical D1 field. -/
theorem annihilateAGraph_physical_return (q : ℕ) (f : OneParticle) (z : Graph (q+1)) :
    embedGraph q (annihilateAGraph q f z)=
      annihilateAGraph 0 f (graphInclusion 1 (q+1) z) := by
  refine (weightedEmbedding_denseRange (q+1)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [annihilateAGraph_core,embedGraph_core,
      graphInclusion_core 1 (q+1) (by omega),annihilateAGraph_core,weightedEmbedding_zero]

/-- Completion of the EXISTING actual annihilateBFinite, with one number weight lost. -/
def annihilateBGraph (q : ℕ) (f : OneParticle) : Graph (q+1) →L[ℂ] Graph q :=
  ((weightedEmbedding q).comp (annihilateBFinite f)).extendOfNorm (weightedEmbedding (q+1))

@[simp] theorem annihilateBGraph_core (q : ℕ) (f : OneParticle) (v : Core) :
    annihilateBGraph q f (weightedEmbedding (q+1) v)=weightedEmbedding q (annihilateBFinite f v) :=
  LinearMap.extendOfNorm_eq (weightedEmbedding_denseRange (q+1))
    ⟨‖f‖,annihilateBFinite_weighted_bound q f⟩ v

theorem annihilateBGraph_norm_le (q : ℕ) (f : OneParticle) :
    ‖annihilateBGraph q f‖≤‖f‖ :=
  LinearMap.opNorm_extendOfNorm_le (weightedEmbedding_denseRange (q+1))
    (by positivity) (annihilateBFinite_weighted_bound q f)

theorem annihilateBGraph_bound (q : ℕ) (f : OneParticle) (z : Graph (q+1)) :
    ‖annihilateBGraph q f z‖≤‖f‖*‖z‖ :=
  (annihilateBGraph q f).le_of_opNorm_le (annihilateBGraph_norm_le q f) z

/-- Exact actual Core/physical return, with finiteEmbedding retained. -/
theorem annihilateBGraph_physical_core (q : ℕ) (f : OneParticle) (v : Core) :
    embedGraph q (annihilateBGraph q f (weightedEmbedding (q+1) v))=annihilateBCore f v := by
  change embedGraph q (annihilateBGraph q f (weightedEmbedding (q+1) v))=
    finiteEmbedding (annihilateBFinite f v)
  rw [annihilateBGraph_core,embedGraph_core]

/-- Compatibility with every accepted number-graph inclusion. -/
theorem annihilateBGraph_inclusion (q r : ℕ) (hqr : q≤r) (f : OneParticle) (z : Graph (r+1)) :
    graphInclusion q r (annihilateBGraph r f z)=
      annihilateBGraph q f (graphInclusion (q+1) (r+1) z) := by
  refine (weightedEmbedding_denseRange (r+1)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [annihilateBGraph_core,graphInclusion_core q r hqr,
      graphInclusion_core (q+1) (r+1) (by omega),annihilateBGraph_core]

/-- All graph extensions agree with the SAME physical D1 field. -/
theorem annihilateBGraph_physical_return (q : ℕ) (f : OneParticle) (z : Graph (q+1)) :
    embedGraph q (annihilateBGraph q f z)=
      annihilateBGraph 0 f (graphInclusion 1 (q+1) z) := by
  refine (weightedEmbedding_denseRange (q+1)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    rw [annihilateBGraph_core,embedGraph_core,
      graphInclusion_core 1 (q+1) (by omega),annihilateBGraph_core,weightedEmbedding_zero]

/-- Full-H annihilator bracket on the earned number domains, all q at once.
The RHS fields need D_(q+1), so the actual inclusion from D_(q+2) is explicit.
The only algebraic input is the still-unqualified full Core P6471 theorem. -/
theorem annihilateA_hGraph (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (f : OneParticle) (z : Graph (q+2)) :
    annihilateAGraph q f (hGraph (q+1) nu A B C z)-
      hGraph q nu A B C (annihilateAGraph (q+1) f z)=
        annihilateAGraph q (A.adjoint f) (graphInclusion (q+1) (q+2) z)+
          createBGraph q (leftSlice f C) (graphInclusion (q+1) (q+2) z) := by
  refine (weightedEmbedding_denseRange (q+2)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp (config := {congrConsts := false}) only [hGraph_core,annihilateAGraph_core,createBGraph_core,
      graphInclusion_core (q+1) (q+2) (by omega)]
    have h := congrArg (weightedEmbedding q)
      (LinearMap.congr_fun (annihilateA_hFinite nu A B C f) v)
    simpa (config := {congrConsts := false}) only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
      map_sub,map_add] using h

/-- Full-H antiparticle-creator bracket. Both minus signs are inherited from
the actual Core tensor-adjoint law; no selfadjointness restriction is added. -/
theorem createB_hGraph (q : ℕ) (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (f : OneParticle) (z : Graph (q+2)) :
    createBGraph q f (hGraph (q+1) nu A B C z)-
      hGraph q nu A B C (createBGraph (q+1) f z)=
        -createBGraph q (B f) (graphInclusion (q+1) (q+2) z)-
          annihilateAGraph q (rightSlice f C) (graphInclusion (q+1) (q+2) z) := by
  refine (weightedEmbedding_denseRange (q+2)).induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro v
    simp (config := {congrConsts := false}) only [hGraph_core,annihilateAGraph_core,createBGraph_core,
      graphInclusion_core (q+1) (q+2) (by omega)]
    have h := congrArg (weightedEmbedding q)
      (LinearMap.congr_fun (createB_hFinite nu A B C f) v)
    simpa (config := {congrConsts := false}) only [LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.comp_apply,
      map_sub,map_neg] using h

/-- Operator form on the actual full number-graph carriers. -/
theorem annihilateA_hGraph_operator (q : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (f : OneParticle) :
    (annihilateAGraph q f).comp (hGraph (q+1) nu A B C)-
      (hGraph q nu A B C).comp (annihilateAGraph (q+1) f)=
        ((annihilateAGraph q (A.adjoint f))+(createBGraph q (leftSlice f C))).comp
          (graphInclusion (q+1) (q+2)) := by
  ext z
  exact annihilateA_hGraph q nu A B C f z

theorem createB_hGraph_operator (q : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (f : OneParticle) :
    (createBGraph q f).comp (hGraph (q+1) nu A B C)-
      (hGraph q nu A B C).comp (createBGraph (q+1) f)=
        (-(createBGraph q (B f))-(annihilateAGraph q (rightSlice f C))).comp
          (graphInclusion (q+1) (q+2)) := by
  ext z
  exact createB_hGraph q nu A B C f z

/-- Literal physical D1 field Core return, with no modal dictionary needed. -/
@[simp] theorem createAGraph_zero_core (f : OneParticle) (v : Core) :
    createAGraph 0 f (weightedEmbedding 1 v)=createACore f v := by
  simpa (config := {congrConsts := false}) only [embedGraph_zero,ContinuousLinearMap.id_apply] using
    createAGraph_physical_core 0 f v

@[simp] theorem createBGraph_zero_core (f : OneParticle) (v : Core) :
    createBGraph 0 f (weightedEmbedding 1 v)=createBCore f v := by
  simpa (config := {congrConsts := false}) only [embedGraph_zero,ContinuousLinearMap.id_apply] using
    createBGraph_physical_core 0 f v

@[simp] theorem annihilateAGraph_zero_core (f : OneParticle) (v : Core) :
    annihilateAGraph 0 f (weightedEmbedding 1 v)=annihilateACore f v := by
  simpa (config := {congrConsts := false}) only [embedGraph_zero,ContinuousLinearMap.id_apply] using
    annihilateAGraph_physical_core 0 f v

@[simp] theorem annihilateBGraph_zero_core (f : OneParticle) (v : Core) :
    annihilateBGraph 0 f (weightedEmbedding 1 v)=annihilateBCore f v := by
  simpa (config := {congrConsts := false}) only [embedGraph_zero,ContinuousLinearMap.id_apply] using
    annihilateBGraph_physical_core 0 f v

end SixBirdsQGGR.Literature.ActualNumberGraphFields
end
