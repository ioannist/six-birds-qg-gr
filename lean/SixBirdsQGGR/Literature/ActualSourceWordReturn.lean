import SixBirdsQGGR.Literature.ActualSourceSecondTaylorExpansion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FinCases

/-! P6415 SOURCE CANDIDATE / UNCOMPILED. Actual all-degree insertion
and all-Hilbert-pair vacuum return. ROOT alone compiles and integrates.
No ambient CCR, Gaussian conditional operator or determinant is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators TensorProduct InnerProductSpace Topology
open UniformSpace

namespace SixBirdsQGGR.Literature.ActualSourceWordReturn.Pair
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationGenerators
open SixBirdsQGGR.Literature.ActualSourceSecondTaylorExpansion.Homogeneity

local instance pairReturnSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance pairReturnSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance pairReturnCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance pairReturnCompletedNormed (n : ℕ) : NormedAddCommGroup (CompletedPower n) :=
  ActualSourceSecondTaylorExpansion.Homogeneity.homCompletedNormed n
local instance pairReturnOneOpComplex : NormedSpace ℂ (OneParticle →L[ℂ] OneParticle) := inferInstance
local instance pairReturnOneOpModule : Module ℂ (OneParticle →L[ℂ] OneParticle) := pairReturnOneOpComplex.toModule
local instance pairReturnSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := physicalSectorInner n m
local instance pairReturnSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := physicalSectorComplex n m
local instance pairReturnSectorModule (n m : ℕ) : Module ℂ (Sector n m) := physicalSectorModule n m
local instance pairReturnPairComplex : NormedSpace ℂ PairTensor := physicalPairComplex
local instance pairReturnPairModule : Module ℂ PairTensor := physicalPairModule

private theorem pure_update_smul (n : ℕ) (f : Fin n → OneParticle)
    (j : Fin n) (a : ℂ) (x : OneParticle) :
    ActualFiniteModeFockIdentification.pure n (Function.update f j (a • x)) =
      a • ActualFiniteModeFockIdentification.pure n (Function.update f j x) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · have ht (y : OneParticle) :
          (fun i : Fin n => Function.update f 0 y i.succ) = fun i => f i.succ := by
        funext i
        exact Function.update_of_ne (Fin.succ_ne_zero i) y f
      change Function.update f 0 (a • x) 0 ⊗ₜ[ℂ]
          ActualFiniteModeFockIdentification.pure n (fun i => Function.update f 0 (a • x) i.succ) =
        a • (Function.update f 0 x 0 ⊗ₜ[ℂ]
          ActualFiniteModeFockIdentification.pure n (fun i => Function.update f 0 x i.succ))
      simp only [Function.update_self, ht, TensorProduct.smul_tmul']
    · have hh (y : OneParticle) : Function.update f j.succ y 0 = f 0 :=
        Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)) y f
      have ht (y : OneParticle) :
          (fun i : Fin n => Function.update f j.succ y i.succ) =
            Function.update (fun i => f i.succ) j y := by
        funext i
        by_cases hij : i = j
        · subst i; simp only [Function.update_self]
        · have hs : i.succ ≠ j.succ := by
            intro h
            exact hij ((Fin.succ_injective n) h)
          simp only [Function.update_of_ne hs, Function.update_of_ne hij]
      change Function.update f j.succ (a • x) 0 ⊗ₜ[ℂ]
          ActualFiniteModeFockIdentification.pure n (fun i => Function.update f j.succ (a • x) i.succ) =
        a • (Function.update f j.succ x 0 ⊗ₜ[ℂ]
          ActualFiniteModeFockIdentification.pure n (fun i => Function.update f j.succ x i.succ))
      simp only [hh, ht, ih, TensorProduct.tmul_smul]

private theorem completePure_update_smul (n : ℕ) (f : Fin n → OneParticle)
    (j : Fin n) (a : ℂ) (x : OneParticle) :
    completePure n (Function.update f j (a • x)) =
      a • completePure n (Function.update f j x) := by
  simp only [completePure, pure_update_smul, Completion.coe_smul]

private theorem update_permuted (n : ℕ) (f : Fin n → OneParticle)
    (j : Fin n) (x : OneParticle) (sigma : Equiv.Perm (Fin n)) :
    (fun i => Function.update f j x (sigma i)) =
      Function.update (fun i => f (sigma i)) (sigma.symm j) x := by
  funext i
  by_cases hij : sigma i = j
  · have hi : i = sigma.symm j := (sigma.apply_eq_iff_eq_symm_apply).mp hij
    rw [hij, Function.update_self, hi, Function.update_self]
  · have hi : i ≠ sigma.symm j := by
      intro h; exact hij (by rw [h, sigma.apply_symm_apply])
    simp [Function.update, hij, hi]

private theorem symTensor_update_smul (n : ℕ) (f : Fin n → OneParticle)
    (j : Fin n) (a : ℂ) (x : OneParticle) :
    symTensor n (Function.update f j (a • x)) =
      a • symTensor n (Function.update f j x) := by
  rw [symTensor, symTensor]
  simp_rw [update_permuted, completePure_update_smul]
  rw [← Finset.smul_sum]
  exact smul_comm _ _ _

private theorem delete_cons_zero (n : ℕ) (x : OneParticle)
    (f : Fin n → OneParticle) : deleteEntry (Fin.cons x f) 0 = f := by
  funext i
  simp [deleteEntry]

private theorem delete_cons_succ (n : ℕ) (x : OneParticle)
    (f : Fin n → OneParticle) (j : Fin n) :
    deleteEntry (Fin.cons x f) j.succ = Function.update f j x := by
  funext i
  by_cases hij : i = j
  · subst i; simp [deleteEntry]
  · simp [deleteEntry, Equiv.swap_apply_def, Function.update, hij]

set_option maxHeartbeats 800000 in
private theorem degree_ext (n : ℕ)
    (A B : symmetricPower n →L[ℂ] symmetricPower n)
    (h : ∀ f : Fin n → OneParticle,
      A ⟨symTensor n f, symTensor_mem n f⟩ = B ⟨symTensor n f, symTensor_mem n f⟩) :
    A = B := by
  let Q := (symmetricPower n).orthogonalProjection
  let K : Submodule ℂ (CompletedPower n) := ((A-B).comp Q).ker
  have hK : IsClosed (K : Set (CompletedPower n)) := ((A-B).comp Q).isClosed_ker
  have hs : Submodule.span ℂ (Set.range (symTensor n)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro y ⟨f, rfl⟩
    change (A-B) (Q (symTensor n f)) = 0
    have hq : Q (symTensor n f) = ⟨symTensor n f, symTensor_mem n f⟩ :=
      (symmetricPower n).orthogonalProjection_mem_subspace_eq_self
        (⟨symTensor n f, symTensor_mem n f⟩ : symmetricPower n)
    rw [hq, ContinuousLinearMap.sub_apply, h f, sub_self]
  have hc : symmetricPower n ≤ K :=
    Submodule.topologicalClosure_minimal _ hs hK
  apply ContinuousLinearMap.ext
  intro v
  have hv := hc v.property
  change (A-B) (Q (v : CompletedPower n)) = 0 at hv
  rw [(symmetricPower n).orthogonalProjection_mem_subspace_eq_self v] at hv
  exact sub_eq_zero.mp hv

/-- The actual finite-sector insertion identity, derived from the existing
permutation-average deletion formula and actual tensor-placement dGamma.
It is valid at n=0 as well as every unrestricted particle degree. -/
theorem annihilate_create_degree (n : ℕ) (u x : OneParticle) :
    (annihilateDegree n u).comp (createDegree n x) =
      (inner ℂ u x) • ContinuousLinearMap.id ℂ (symmetricPower n) +
        oneBodyDegree n (InnerProductSpace.rankOne ℂ x u) := by
  apply degree_ext n
  intro f
  let z : symmetricPower n := ⟨symTensor n f, symTensor_mem n f⟩
  let z' : symmetricPower (n+1) :=
    ⟨symTensor (n+1) (Fin.cons x f), symTensor_mem (n+1) (Fin.cons x f)⟩
  have hcreate : createDegree n x z = (Real.sqrt (n+1:ℝ) : ℂ) • z' := by
    apply Subtype.ext
    exact create_degree_symTensor n x f
  have hr : (Real.sqrt (n+1:ℝ) : ℂ) *
      (Real.sqrt (n+1:ℝ) : ℂ) * (1/(n+1:ℂ)) = 1 := by
    have hs : (Real.sqrt (n+1:ℝ) : ℂ)^2 = (n+1:ℂ) := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ n+1 by positivity)
    rw [← pow_two, hs]
    have hn : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [hn]
  have hl : (annihilateDegree n u (createDegree n x z) : CompletedPower n) =
      ∑ j : Fin (n+1), inner ℂ u ((Fin.cons x f : Fin (n+1) → OneParticle) j) •
        symTensor n (deleteEntry (Fin.cons x f) j) := by
    rw [hcreate, map_smul]
    change (Real.sqrt (n+1:ℝ) : ℂ) •
      (annihilateDegree n u z' : CompletedPower n) = _
    rw [annihilate_degree_as_contraction, prepend_adjoint_symTensor,
      smul_smul, smul_smul, hr, one_smul]
  apply Subtype.ext
  change (annihilateDegree n u (createDegree n x z) : CompletedPower n) = _
  rw [hl, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, delete_cons_zero, delete_cons_succ,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, Submodule.coe_add, Submodule.coe_smul,
    oneBodyDegree_symTensor, InnerProductSpace.rankOne_apply,
    symTensor_update_smul]

private theorem oneBody_zero (n : ℕ) : oneBodyDegree n 0 = 0 := by
  have h := oneBodyDegree_opNorm_bound n (0 : OneParticle →L[ℂ] OneParticle)
  have hn : ‖oneBodyDegree n 0‖ ≤ 0 := by simpa using h
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

/-- Actual antiparticle slice, using only the completed tensor insertion
and its Hilbert adjoint. It is conjugate-linear in f, linear in C. -/
def slice (f : OneParticle) (C : PairTensor) : OneParticle :=
  (HilbertTensor.tmul f).adjoint C

private theorem tmul_inner (u v x y : OneParticle) :
    inner ℂ (HilbertTensor.tmul u v) (HilbertTensor.tmul x y) =
      inner ℂ u x * inner ℂ v y := by
  simp only [HilbertTensor.tmul_apply, Completion.inner_coe, TensorProduct.inner_tmul]

theorem slice_tmul (f u v : OneParticle) :
    slice f (HilbertTensor.tmul u v) = inner ℂ f u • v := by
  apply ext_inner_left ℂ
  intro w
  rw [slice, ContinuousLinearMap.adjoint_inner_right, tmul_inner, inner_smul_right]

private theorem slice_add_mode (f g : OneParticle) (C : PairTensor) :
    slice (f+g) C = slice f C + slice g C := by
  simp only [slice, map_add, ContinuousLinearMap.add_apply]

private theorem slice_smul_mode (a : ℂ) (f : OneParticle) (C : PairTensor) :
    slice (a • f) C = star a • slice f C := by
  unfold slice
  rw [map_smul]
  have h := map_smulₛₗ (ContinuousLinearMap.adjoint (𝕜 := ℂ)
    (E := OneParticle) (F := PairTensor)) a (HilbertTensor.tmul f)
  exact congrArg (fun L : PairTensor →L[ℂ] OneParticle => L C) h

private theorem slice_add_pair (f : OneParticle) (C D : PairTensor) :
    slice f (C+D) = slice f C + slice f D := by exact map_add _ _ _

private theorem slice_smul_pair (a : ℂ) (f : OneParticle) (C : PairTensor) :
    slice f (a • C) = a • slice f C := by exact map_smul _ _ _

theorem slice_bound (f : OneParticle) (C : PairTensor) :
    ‖slice f C‖ ≤ ‖f‖ * ‖C‖ := by
  have ht : ‖(HilbertTensor.tmul f : OneParticle →L[ℂ] PairTensor)‖ ≤ ‖f‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro v
    exact (HilbertTensor.norm_tmul f v).le
  calc
    _ ≤ ‖(HilbertTensor.tmul f : OneParticle →L[ℂ] PairTensor).adjoint‖ * ‖C‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖(HilbertTensor.tmul f : OneParticle →L[ℂ] PairTensor)‖ * ‖C‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (norm_nonneg C)

private def kernelForm (Ct Cs : PairTensor) :
    OneParticle →ₗ⋆[ℂ] OneParticle →ₗ[ℂ] ℂ where
  toFun g :=
    { toFun := fun f => inner ℂ (slice f Cs) (slice g Ct)
      map_add' := by intro f h; simp only [slice_add_mode, inner_add_left]
      map_smul' := by
        intro a f
        simp only [slice_smul_mode, inner_smul_left, starRingEnd_apply, star_star,
          smul_eq_mul, RingHom.id_apply] }
  map_add' := by
    intro g h
    apply LinearMap.ext
    intro f
    change inner ℂ (slice f Cs) (slice (g+h) Ct) =
      inner ℂ (slice f Cs) (slice g Ct) + inner ℂ (slice f Cs) (slice h Ct)
    rw [slice_add_mode, inner_add_right]
  map_smul' := by
    intro a g
    apply LinearMap.ext
    intro f
    change inner ℂ (slice f Cs) (slice (a • g) Ct) =
      star a * inner ℂ (slice f Cs) (slice g Ct)
    simp only [slice_smul_mode, inner_smul_right, smul_eq_mul]

private theorem kernelForm_bound (Ct Cs : PairTensor) (g f : OneParticle) :
    ‖kernelForm Ct Cs g f‖ ≤ (‖Ct‖*‖Cs‖) * ‖g‖ * ‖f‖ := by
  calc
    _ ≤ ‖slice f Cs‖ * ‖slice g Ct‖ := norm_inner_le_norm _ _
    _ ≤ (‖f‖*‖Cs‖) * (‖g‖*‖Ct‖) :=
      mul_le_mul (slice_bound f Cs) (slice_bound g Ct)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private def boundedKernelForm (Ct Cs : PairTensor) :
    OneParticle →L⋆[ℂ] OneParticle →L[ℂ] ℂ :=
  (kernelForm Ct Cs).mkContinuous₂ (‖Ct‖*‖Cs‖) (kernelForm_bound Ct Cs)

/-- Independently constructed one-body kernel. Its orientation is
<D g,f>=<slice_f Cs,slice_g Ct>; equivalently
<f,D g>=<slice_g Ct,slice_f Cs>. No pair-Fock return is used to define D. -/
def pairKernel (Ct Cs : PairTensor) : OneParticle →L[ℂ] OneParticle :=
  InnerProductSpace.continuousLinearMapOfBilin (boundedKernelForm Ct Cs)

theorem pairKernel_inner (Ct Cs : PairTensor) (g f : OneParticle) :
    inner ℂ (pairKernel Ct Cs g) f = inner ℂ (slice f Cs) (slice g Ct) :=
  InnerProductSpace.continuousLinearMapOfBilin_apply _ g f

set_option maxHeartbeats 800000 in
theorem pairKernel_tmul (u v x y : OneParticle) :
    pairKernel (HilbertTensor.tmul u v) (HilbertTensor.tmul x y) =
      (inner ℂ v y) • InnerProductSpace.rankOne ℂ x u := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  rw [pairKernel_inner, slice_tmul, slice_tmul]
  simp only [ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm, smul_eq_mul]
  ring

theorem pairKernel_bound (Ct Cs : PairTensor) :
    ‖pairKernel Ct Cs‖ ≤ ‖Ct‖*‖Cs‖ := by
  have hB : ‖boundedKernelForm Ct Cs‖ ≤ ‖Ct‖*‖Cs‖ :=
    (kernelForm Ct Cs).mkContinuous₂_norm_le
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (kernelForm_bound Ct Cs)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro g
  calc
    _ = ‖boundedKernelForm Ct Cs g‖ :=
      (InnerProductSpace.toDual ℂ OneParticle).symm.norm_map _
    _ ≤ ‖boundedKernelForm Ct Cs‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (norm_nonneg g)

private theorem kernel_add_left (C D E : PairTensor) :
    pairKernel (C+D) E = pairKernel C E + pairKernel D E := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  simp only [pairKernel_inner, slice_add_pair, inner_add_right,
    ContinuousLinearMap.add_apply, inner_add_left]

private theorem kernel_add_right (C D E : PairTensor) :
    pairKernel C (D+E) = pairKernel C D + pairKernel C E := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  simp only [pairKernel_inner, slice_add_pair, inner_add_left,
    ContinuousLinearMap.add_apply]

private theorem kernel_smul_left (a : ℂ) (C D : PairTensor) :
    pairKernel (a • C) D = star a • pairKernel C D := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  simp only [pairKernel_inner, slice_smul_pair, inner_smul_right,
    ContinuousLinearMap.smul_apply, inner_smul_left, starRingEnd_apply, star_star]

private theorem kernel_smul_right (a : ℂ) (C D : PairTensor) :
    pairKernel C (a • D) = a • pairKernel C D := by
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_right ℂ
  intro f
  simp only [pairKernel_inner, slice_smul_pair, inner_smul_left,
    ContinuousLinearMap.smul_apply]

private def kernelLeft (Cs : PairTensor) :
    PairTensor →L⋆[ℂ] (OneParticle →L[ℂ] OneParticle) :=
  ({ toFun := fun Ct => pairKernel Ct Cs
     map_add' := fun C D => kernel_add_left C D Cs
     map_smul' := fun a C => kernel_smul_left a C Cs } :
      PairTensor →ₗ⋆[ℂ] (OneParticle →L[ℂ] OneParticle)).mkContinuous ‖Cs‖
    (by intro Ct; exact (pairKernel_bound Ct Cs).trans_eq (mul_comm _ _))

private def kernelRight (Ct : PairTensor) :
    PairTensor →L[ℂ] (OneParticle →L[ℂ] OneParticle) :=
  ({ toFun := pairKernel Ct
     map_add' := kernel_add_right Ct
     map_smul' := fun a C => kernel_smul_right a Ct C } :
      PairTensor →ₗ[ℂ] (OneParticle →L[ℂ] OneParticle)).mkContinuous ‖Ct‖
    (pairKernel_bound Ct)

private theorem map_tmul {E F G H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : E →L[ℂ] G) (B : F →L[ℂ] H) (x : E) (y : F) :
    HilbertTensor.map A B (HilbertTensor.tmul x y) = HilbertTensor.tmul (A x) (B y) := by
  simp only [HilbertTensor.tmul_apply, HilbertTensor.map_coe, TensorProduct.map_tmul] <;> rfl

private theorem pairCreate_add (n m : ℕ) (C D : PairTensor) :
    pairCreate n m (C+D) = pairCreate n m C + pairCreate n m D :=
  (pairCreateFamily n m).map_add C D

private theorem pairAnnihilate_add (n m : ℕ) (C D : PairTensor) :
    pairAnnihilateSucc n m (C+D) = pairAnnihilateSucc n m C + pairAnnihilateSucc n m D := by
  simp only [pairAnnihilateSucc, pairCreate_add, map_add]

private theorem oneBodyA_zero (n m : ℕ) : oneBodyA n m 0 = 0 := by
  simpa only [zero_smul] using
    oneBodyA_smul (0 : ℂ) (0 : OneParticle →L[ℂ] OneParticle) n m

private theorem oneBodyA_add (n m : ℕ) (A B : OneParticle →L[ℂ] OneParticle) :
    oneBodyA n m (A+B) = oneBodyA n m A + oneBodyA n m B := by
  have h : oneBodyA n m A = oneBodyA n m (A+B)-oneBodyA n m B := by
    simpa only [add_sub_cancel_right] using oneBodyA_sub (A+B) B n m
  exact sub_eq_iff_eq_add.mp h.symm

private def oneBodyAFamily (n m : ℕ) :
    (OneParticle →L[ℂ] OneParticle) →L[ℂ] (Sector n m →L[ℂ] Sector n m) :=
  ({ toFun := oneBodyA n m
     map_add' := oneBodyA_add n m
     map_smul' := fun a A => oneBodyA_smul a A n m } :
      (OneParticle →L[ℂ] OneParticle) →ₗ[ℂ] (Sector n m →L[ℂ] Sector n m)).mkContinuous n
    (by intro A; apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro w; exact oneBodyA_bound n m A w)

set_option maxHeartbeats 800000 in
private theorem pair_return_rankOne (n : ℕ) (u v x y : OneParticle) :
    (pairAnnihilateSucc n 0 (HilbertTensor.tmul u v)).comp
        (pairCreate n 0 (HilbertTensor.tmul x y)) =
      (inner ℂ (HilbertTensor.tmul u v) (HilbertTensor.tmul x y)) •
          ContinuousLinearMap.id ℂ (Sector n 0) +
        oneBodyA n 0 (pairKernel (HilbertTensor.tmul u v) (HilbertTensor.tmul x y)) := by
  delta oneBodyA pairAnnihilateSucc
  apply ContinuousLinearMap.ext
  intro w
  induction w using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih w =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [Completion.coe_zero, map_zero]
    | add a b ha hb =>
      simpa only [Completion.coe_add, map_add] using congrArg₂ (fun x y => x+y) ha hb
    | tmul p z =>
      have hzero : oneBodyDegree 0 (InnerProductSpace.rankOne ℂ y v) = 0 := by
        apply norm_eq_zero.mp
        apply le_antisymm _ (norm_nonneg _)
        simpa only [Nat.cast_zero, zero_mul] using
          oneBodyDegree_opNorm_bound 0 (InnerProductSpace.rankOne ℂ y v)
      have hn := congrArg (fun L : symmetricPower n →L[ℂ] symmetricPower n => L p)
        (annihilate_create_degree n u x)
      have h0 := congrArg (fun L : symmetricPower 0 →L[ℂ] symmetricPower 0 => L z)
        (annihilate_create_degree 0 v y)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, hzero,
        ContinuousLinearMap.zero_apply, add_zero] at hn h0
      simp only [ContinuousLinearMap.comp_apply,
        pairCreate_rankOne, tensorMap_adjoint, map_tmul,
        show (createDegree n u).adjoint = annihilateDegree n u from rfl,
        show (createDegree 0 v).adjoint = annihilateDegree 0 v from rfl,
        hn, h0, tmul_inner, pairKernel_tmul,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, oneBodyDegree_smul,
        map_tmul, map_add, map_smul, smul_smul]
      change HilbertTensor.map (annihilateDegree n u) (annihilateDegree 0 v)
          (HilbertTensor.map (createDegree n x) (createDegree 0 y) (HilbertTensor.tmul p z)) =
        (inner ℂ u x * inner ℂ v y) • HilbertTensor.tmul p z +
          HilbertTensor.map (inner ℂ v y • oneBodyDegree n (InnerProductSpace.rankOne ℂ x u))
            (ContinuousLinearMap.id ℂ (symmetricPower 0)) (HilbertTensor.tmul p z)
      simp only [map_tmul, hn, h0, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply, map_add, map_smul,
        ContinuousLinearMap.add_apply, smul_smul, smul_add]
      module

set_option maxHeartbeats 800000 in
/-- Actual all-n/all-Hilbert-pair vacuum insertion law on the complete
(n,0) sector. Ct is the annihilated tensor, Cs the created tensor.
The one-body kernel is independently Riesz-constructed from tensor slices. -/
theorem pair_vacuum_return (n : ℕ) (Ct Cs : PairTensor) :
    (pairAnnihilateSucc n 0 Ct).comp (pairCreate n 0 Cs) =
      (inner ℂ Ct Cs) • ContinuousLinearMap.id ℂ (Sector n 0) +
        oneBodyA n 0 (pairKernel Ct Cs) := by
  have hcLeft (D : PairTensor) : Continuous (fun C : PairTensor =>
      (inner ℂ C D) • ContinuousLinearMap.id ℂ (Sector n 0) +
        oneBodyAFamily n 0 (kernelLeft D C)) := by fun_prop
  have hcRight (C : PairTensor) : Continuous (fun D : PairTensor =>
      (inner ℂ C D) • ContinuousLinearMap.id ℂ (Sector n 0) +
        oneBodyAFamily n 0 (kernelRight C D)) := by fun_prop
  have hann : Continuous (fun C : PairTensor => pairAnnihilateSucc n 0 C) := by
    unfold pairAnnihilateSucc
    exact ContinuousLinearMap.adjoint.continuous.comp (pairCreateFamily n 0).continuous
  induction Ct using Completion.induction_on with
  | hp =>
    apply isClosed_eq
      (hann.clm_comp (continuous_const : Continuous (fun _ : PairTensor => pairCreate n 0 Cs)))
      (hcLeft Cs)
  | ih Ct =>
    induction Ct using TensorProduct.induction_on with
    | zero =>
      have hk : pairKernel (0 : PairTensor) Cs = 0 := (kernelLeft Cs).map_zero
      simp only [Completion.coe_zero, pairAnnihilateSucc,
        show pairCreate n 0 (0 : PairTensor) = 0 from (pairCreateFamily n 0).map_zero,
        map_zero, ContinuousLinearMap.zero_comp, inner_zero_left, zero_smul,
        hk, oneBodyA_zero, add_zero]
    | add C D hC hD =>
      simp only [Completion.coe_add, pairAnnihilate_add,
        ContinuousLinearMap.add_comp, hC, hD, inner_add_left,
        add_smul, kernel_add_left, oneBodyA_add]
      abel
    | tmul u v =>
      have denseReturn (E F G : Type)
          [NormedAddCommGroup E] [NormedSpace ℂ E]
          [NormedAddCommGroup F] [NormedSpace ℂ F]
          [NormedAddCommGroup G] [NormedSpace ℂ G]
          (ann : F →L[ℂ] E) (create : PairTensor →L[ℂ] (E →L[ℂ] F))
          (scalar : PairTensor →L[ℂ] ℂ) (ident : E →L[ℂ] E)
          (one : G →L[ℂ] (E →L[ℂ] E)) (kernel : PairTensor →L[ℂ] G)
          (h : ∀ x y : OneParticle,
            ann.comp (create (HilbertTensor.tmul x y)) =
              scalar (HilbertTensor.tmul x y) • ident + one (kernel (HilbertTensor.tmul x y)))
          (C : PairTensor) : ann.comp (create C) = scalar C • ident + one (kernel C) := by
        induction C using Completion.induction_on with
        | hp =>
          apply isClosed_eq
            (continuous_const.clm_comp create.continuous)
            ((scalar.continuous.smul continuous_const).add (one.continuous.comp kernel.continuous))
        | ih C =>
          induction C using TensorProduct.induction_on with
          | zero =>
            simp only [Completion.coe_zero, map_zero,
              ContinuousLinearMap.comp_zero, zero_smul, add_zero]
          | add C D hC hD =>
            simp only [Completion.coe_add, map_add, ContinuousLinearMap.comp_add,
              hC, hD, add_smul]
            abel
          | tmul x y => exact h x y
      exact denseReturn (Sector n 0) (Sector (n+1) 1) (OneParticle →L[ℂ] OneParticle)
        (pairAnnihilateSucc n 0 (HilbertTensor.tmul u v)) (pairCreateFamily n 0)
        (innerSL ℂ (HilbertTensor.tmul u v)) (ContinuousLinearMap.id ℂ (Sector n 0))
        (oneBodyAFamily n 0) (kernelRight (HilbertTensor.tmul u v))
        (fun x y => pair_return_rankOne n u v x y) Cs

end SixBirdsQGGR.Literature.ActualSourceWordReturn.Pair
end

/-! P6419 SOURCE CANDIDATE / UNCOMPILED. Actual balanced two-mode
one-body expectation, using actual tensor-placement and degree adjoints.
ROOT alone compiles. No normalization or expectation is supplied as data. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators TensorProduct InnerProductSpace Topology
open UniformSpace

namespace SixBirdsQGGR.Literature.ActualSourceWordReturn.OneBody
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationGenerators

local instance wordSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance wordSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance wordCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance wordCompletedNormed (n : ℕ) : NormedAddCommGroup (CompletedPower n) :=
  ActualSourceSecondTaylorExpansion.Homogeneity.homCompletedNormed n

def wordVector (q : Fin 2 → OneParticle) {n : ℕ} (a : Fin n → Fin 2) : symmetricPower n :=
  ⟨normalizedWord q n a, normalized_word_mem q n a⟩

private def symVector {n : ℕ} (f : Fin n → OneParticle) : symmetricPower n :=
  ⟨symTensor n f, symTensor_mem n f⟩

private theorem wordVector_eq (q : Fin 2 → OneParticle) {n : ℕ}
    (a : Fin n → Fin 2) :
    wordVector q a = (normalization a : ℂ) • symVector (fun j => q (a j)) := by
  apply Subtype.ext
  rfl

private theorem root_cancel (k : ℕ) :
    ((Real.sqrt (k+1:ℝ) : ℂ)/(k+1:ℂ)) * (Real.sqrt (k+1:ℝ) : ℂ) = 1 := by
  have hs : (Real.sqrt (k+1:ℝ) : ℂ)^2 = (k+1:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ k+1 by positivity)
  have hn : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  calc
    _ = (Real.sqrt (k+1:ℝ) : ℂ)^2 / (k+1:ℂ) := by ring
    _ = 1 := by rw [hs, div_self hn]

private theorem annihilate_sym (k : ℕ) (u : OneParticle)
    (f : Fin (k+1) → OneParticle) :
    annihilateDegree k u (symVector f) =
      ((Real.sqrt (k+1:ℝ) : ℂ)/(k+1:ℂ)) •
        ∑ j : Fin (k+1), inner ℂ u (f j) • symVector (deleteEntry f j) := by
  apply Subtype.ext
  change (annihilateDegree k u ⟨symTensor (k+1) f, symTensor_mem (k+1) f⟩ :
      CompletedPower k) = _
  rw [annihilate_degree_as_contraction, prepend_adjoint_symTensor]
  simp only [Submodule.coe_smul, Submodule.coe_sum, symVector, smul_smul]
  congr 1
  ring

private theorem create_after_annihilate_sym (k : ℕ) (u x : OneParticle)
    (f : Fin (k+1) → OneParticle) :
    (createDegree k x (annihilateDegree k u (symVector f)) : CompletedPower (k+1)) =
      ∑ j : Fin (k+1), inner ℂ u (f j) •
        symTensor (k+1) (Fin.cons x (deleteEntry f j)) := by
  rw [annihilate_sym, map_smul, map_sum]
  simp only [map_smul, Submodule.coe_smul, Submodule.coe_sum, symVector,
    create_degree_symTensor, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  calc
    _ = (((Real.sqrt (k+1:ℝ) : ℂ)/(k+1:ℂ)) *
          (Real.sqrt (k+1:ℝ) : ℂ)) * inner ℂ u (f j) := by ring
    _ = _ := by rw [root_cancel, one_mul]

private theorem sym_prepend_delete (k : ℕ) (f : Fin (k+1) → OneParticle)
    (j : Fin (k+1)) (x : OneParticle) :
    symTensor (k+1) (Fin.cons x (deleteEntry f j)) =
      symTensor (k+1) (Function.update f j x) := by
  have he : (fun i => Function.update f j x (Equiv.swap 0 j i)) =
      Fin.cons x (deleteEntry f j) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · change Function.update f j x ((Equiv.swap (0 : Fin (k+1)) j) 0) = x
      rw [show (Equiv.swap (0 : Fin (k+1)) j) 0 = j from Equiv.swap_apply_left _ _]
      exact Function.update_self j x f
    · have hn : Equiv.swap (0 : Fin (k+1)) j i.succ ≠ j := by
        intro h
        have hz : Equiv.swap (0 : Fin (k+1)) j 0 = j := by simp
        have hi : (i.succ : Fin (k+1)) = 0 :=
          (Equiv.swap (0 : Fin (k+1)) j).injective (h.trans hz.symm)
        exact Fin.succ_ne_zero i hi
      simp [Function.update, deleteEntry, hn]
  have hp := symTensor_permuted (k+1) (Function.update f j x) (Equiv.swap 0 j)
  rw [he] at hp
  exact hp

/-- Actual source-code action with arbitrary full-L2 output vectors A(q r).
This is an equality of actual sector vectors, not a compressed operator. -/
theorem oneBody_word_action (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (A : OneParticle →L[ℂ] OneParticle) :
    oneBodyDegree (k+1) A (wordVector q a) =
      ∑ r : Fin 2, createDegree k (A (q r))
        (annihilateDegree k (q r) (wordVector q a)) := by
  have hb : oneBodyDegree (k+1) A (symVector (fun j => q (a j))) =
      ∑ r : Fin 2, createDegree k (A (q r))
        (annihilateDegree k (q r) (symVector (fun j => q (a j)))) := by
    apply Subtype.ext
    change (oneBodyDegree (k+1) A
        ⟨symTensor (k+1) (fun j => q (a j)), symTensor_mem (k+1) _⟩ : CompletedPower (k+1)) = _
    rw [oneBodyDegree_symTensor]
    simp only [Submodule.coe_sum]
    simp_rw [create_after_annihilate_sym]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [orthonormal_iff_ite.mp hq, ite_smul, one_smul, zero_smul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (sym_prepend_delete k (fun i => q (a i)) j (A (q (a j)))).symm
  rw [wordVector_eq, map_smul, hb, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [wordVector_eq, map_smul]

/-- Exact arbitrary-mode annihilation on this two-mode source word.
Only the INPUT word is in the two-mode code; u remains any full-L2 mode. -/
theorem annihilate_word_expand (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (u : OneParticle) :
    annihilateDegree k u (wordVector q a) =
      ∑ r : Fin 2, (inner ℂ u (q r)) •
        annihilateDegree k (q r) (wordVector q a) := by
  have hb : annihilateDegree k u (symVector (fun j => q (a j))) =
      ∑ r : Fin 2, inner ℂ u (q r) •
        annihilateDegree k (q r) (symVector (fun j => q (a j))) := by
    simp_rw [annihilate_sym]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_smul]
    congr 1
    simp only [orthonormal_iff_ite.mp hq, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  calc
    _ = (normalization a : ℂ) •
        annihilateDegree k u (symVector (fun j => q (a j))) := by
      rw [wordVector_eq, map_smul]
    _ = (normalization a : ℂ) •
        ∑ r : Fin 2, inner ℂ u (q r) •
          annihilateDegree k (q r) (symVector (fun j => q (a j))) := by rw [hb]
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [wordVector_eq, map_smul]
      exact smul_comm _ _ _

private theorem balanced_annihilator_gram (q : Fin 2 → OneParticle)
    (hq : Orthonormal ℂ q) (k N : ℕ) (hN : 1 ≤ N)
    (a : Fin (k+1) → Fin 2) (hc : ∀ r, colorCount a r = N) (r s : Fin 2) :
    inner ℂ (annihilateDegree k (q r) (wordVector q a))
      (annihilateDegree k (q s) (wordVector q a)) = if r=s then (N : ℂ) else 0 := by
  obtain ⟨j, hj⟩ := color_count_positive_exists a r (by rw [hc]; omega)
  have hr : annihilateDegree k (q r) (wordVector q a) =
      (Real.sqrt (N : ℝ) : ℂ) • wordVector q (deleteEntry a j) := by
    apply Subtype.ext
    simpa (config := {congrConsts := false}) only [wordVector, hc] using annihilate_degree_normalized_word q hq k a r j hj
  by_cases hrs : r=s
  · subst s
    rw [hr, inner_smul_left, inner_smul_right]
    have hself : inner ℂ (wordVector q (deleteEntry a j))
        (wordVector q (deleteEntry a j)) = 1 := normalized_word_self q hq k _
    rw [hself]
    simp only [if_pos rfl, Complex.conj_ofReal, mul_one]
    have hs : (Real.sqrt (N : ℝ) : ℂ)^2 = (N : ℂ) := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
    simpa only [pow_two] using hs
  · obtain ⟨l, hl⟩ := color_count_positive_exists a s (by rw [hc]; omega)
    have hs : annihilateDegree k (q s) (wordVector q a) =
        (Real.sqrt (N : ℝ) : ℂ) • wordVector q (deleteEntry a l) := by
      apply Subtype.ext
      simpa (config := {congrConsts := false}) only [wordVector, hc] using annihilate_degree_normalized_word q hq k a s l hl
    have hne : colorCount (deleteEntry a j) r ≠ colorCount (deleteEntry a l) r := by
      have hjc := color_count_delete a j r
      have hlc := color_count_delete a l r
      rw [hc, hj, if_pos rfl] at hjc
      rw [hc, hl, if_neg (Ne.symm hrs)] at hlc
      omega
    have horth : inner ℂ (wordVector q (deleteEntry a j))
        (wordVector q (deleteEntry a l)) = 0 :=
      normalized_word_orthogonal_of_count_ne q hq k _ _ r hne
    rw [hr, hs, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero, if_neg hrs]

private theorem balanced_oneBody (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (a : Fin (k+1) → Fin 2)
    (hc : ∀ r, colorCount a r = N) (A : OneParticle →L[ℂ] OneParticle) :
    inner ℂ (wordVector q a) (oneBodyDegree (k+1) A (wordVector q a)) =
      (N : ℂ) * (inner ℂ (q 0) (A (q 0)) + inner ℂ (q 1) (A (q 1))) := by
  rw [oneBody_word_action q hq k a A, inner_sum]
  have hadj (u : OneParticle) (v : symmetricPower k) :
      inner ℂ (wordVector q a) (createDegree k u v) =
        inner ℂ (annihilateDegree k u (wordVector q a)) v :=
    (ContinuousLinearMap.adjoint_inner_left (createDegree k u) v (wordVector q a)).symm
  have hterm (r : Fin 2) :
      inner ℂ (wordVector q a)
        (createDegree k (A (q r)) (annihilateDegree k (q r) (wordVector q a))) =
        (N : ℂ) * inner ℂ (q r) (A (q r)) := by
    calc
      _ = inner ℂ (annihilateDegree k (A (q r)) (wordVector q a))
          (annihilateDegree k (q r) (wordVector q a)) := hadj _ _
      _ = inner ℂ
          (∑ s : Fin 2, inner ℂ (A (q r)) (q s) •
            annihilateDegree k (q s) (wordVector q a))
          (annihilateDegree k (q r) (wordVector q a)) :=
        congrArg (fun v : symmetricPower k =>
          inner ℂ v (annihilateDegree k (q r) (wordVector q a)))
            (annihilate_word_expand q hq k a (A (q r)))
      _ = _ := by
        simp only [sum_inner, inner_smul_left,
          balanced_annihilator_gram q hq k N hN a hc, inner_conj_symm,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
  simp_rw [hterm]
  rw [Fin.sum_univ_two]
  ring

/-- Actual normalized N/N word in the canonical symmetric 2N sector. -/
def sourceNN (q : Fin 2 → OneParticle) (N : ℕ) : symmetricPower (N+N) :=
  wordVector q (SourceModeFockIsometry.blockWord N N)

theorem sourceNN_normalized (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q) (N : ℕ) :
    inner ℂ (sourceNN q N) (sourceNN q N) = 1 :=
  normalized_word_self q hq (N+N) (SourceModeFockIsometry.blockWord N N)

/-- Required actual N/N one-body expectation. A is arbitrary bounded on
the full one-particle L2 Hilbert space; no two-mode compression is made. -/
theorem sourceNN_oneBody_expectation (q : Fin 2 → OneParticle)
    (hq : Orthonormal ℂ q) (N : ℕ) (hN : 1 ≤ N)
    (A : OneParticle →L[ℂ] OneParticle) :
    inner ℂ (sourceNN q N) (oneBodyDegree (N+N) A (sourceNN q N)) =
      (N : ℂ) * (inner ℂ (q 0) (A (q 0)) + inner ℂ (q 1) (A (q 1))) := by
  have hc : ∀ r : Fin 2, colorCount (SourceModeFockIsometry.blockWord N N) r = N := by
    intro r
    fin_cases r
    · exact SourceModeFockIsometry.block_count_zero N N
    · exact SourceModeFockIsometry.block_count_one N N
  have hgeneral : ∀ (n : ℕ) (a : Fin n → Fin 2),
      (∀ r, colorCount a r=N) →
      inner ℂ (wordVector q a) (oneBodyDegree n A (wordVector q a)) =
        (N : ℂ) * (inner ℂ (q 0) (A (q 0)) + inner ℂ (q 1) (A (q 1))) := by
    intro n a hcounts
    cases n with
    | zero =>
      have hz : colorCount a 0 = 0 := by simp [colorCount]
      have h := hcounts 0
      omega
    | succ k => exact balanced_oneBody q hq k N hN a hcounts A
  exact hgeneral (N+N) (SourceModeFockIsometry.blockWord N N) hc

end SixBirdsQGGR.Literature.ActualSourceWordReturn.OneBody
end

/-! P6421 SOURCE ONLY / ROOT alone compiles. The actual sparse graded
(n,0) block of independently specified quadratic hFinite operators. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped TensorProduct InnerProductSpace Topology
namespace SixBirdsQGGR.Literature.ActualSourceWordReturn.Prepared
open ActualFiniteModeFockIdentification hiding finiteEmbedding
open DimensionIndependentPhysicalSectors PhysicalOccupationDomains
open PhysicalOccupationGenerators
local instance blockFockNormed : NormedAddCommGroup Fock := generatorFockNormed
local instance blockFockSeminormed : SeminormedAddCommGroup Fock := generatorFockSeminormed
local instance blockFockAddGroup : AddCommGroup Fock := generatorFockAddGroup
local instance blockFockAddMonoid : AddCommMonoid Fock := generatorFockAddMonoid
local instance blockFockInner : InnerProductSpace ℂ Fock := generatorFockInner
local instance blockFockComplex : NormedSpace ℂ Fock := generatorFockComplex
local instance blockFockModule : Module ℂ Fock := generatorFockModule
local instance blockCoreModule : Module ℂ Core := generatorCoreModule
local instance blockFiberModule (p : Index) : Module ℂ (Fiber p) := PhysicalOccupationDomains.domainSectorModule p.1 p.2
local instance blockCoreEndoModule : Module ℂ (Core →ₗ[ℂ] Core) := inferInstance
local instance blockSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := generatorSectorInner n m
local instance blockSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) := generatorSectorComplex n m
local instance blockSectorModule (n m : ℕ) : Module ℂ (Sector n m) := generatorSectorModule n m
local instance blockPairComplex : NormedSpace ℂ PairTensor := generatorPairComplex
local instance blockPairModule : Module ℂ PairTensor := generatorPairModule

/-- Actual original-grade diagonal: scalar plus the particle placement sum. -/
def preparedDiagonal (n : ℕ) (nu : ℝ)
    (A : OneParticle →L[ℂ] OneParticle) : Sector n 0 →L[ℂ] Sector n 0 :=
  (nu : ℂ) • ContinuousLinearMap.id ℂ (Sector n 0) + oneBodyA n 0 A

private theorem antiparticle_number_zero (n : ℕ)
    (B : OneParticle →L[ℂ] OneParticle) (x : Sector n 0) : oneBodyB n 0 B x = 0 := by
  have hb := oneBodyB_bound n 0 B x
  have hz : ‖oneBodyB n 0 B x‖ ≤ 0 := by simpa only [Nat.cast_zero, zero_mul] using hb
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

/-- Actual H on antiparticle vacuum has only the original and created grades.
This proves absence of the other branches from the actual definitions. -/
theorem hFinite_prepared_single (n : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (x : Sector n 0) :
    hFinite nu A B C (DFinsupp.single (n,0) x) =
      (DFinsupp.single (n,0) (preparedDiagonal n nu A x) : Core) +
        DFinsupp.single (n+1,1) (pairCreate n 0 C x) := by
  have hm : pairMinusFinite C (DFinsupp.single (n,0) x : Core) = 0 := by
    cases n <;> simp only [pairMinusFinite, DFinsupp.lsum_single,
      pairMinusFiniteSector, LinearMap.zero_apply]
  simp only [hFinite, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, oneBodyAFinite, oneBodyBFinite, pairPlusFinite,
    DFinsupp.lsum_single, LinearMap.comp_apply, DFinsupp.lsingle_apply,
    ContinuousLinearMap.coe_coe, antiparticle_number_zero, DFinsupp.single_zero, hm, add_zero,
    preparedDiagonal, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    DFinsupp.single_add, DFinsupp.single_smul] <;>
    simp only [antiparticle_number_zero n B x, DFinsupp.single_zero, add_zero]

/-- The original-grade coordinate of H on its original grade. -/
theorem hFinite_prepared_component (n : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (x : Sector n 0) :
    (hFinite nu A B C (DFinsupp.single (n,0) x)) (n,0) =
      preparedDiagonal n nu A x := by
  rw [hFinite_prepared_single, DFinsupp.add_apply, DFinsupp.single_eq_same]
  have hne : (n,0) ≠ (n+1,1) := by intro h; have hh := congrArg Prod.snd h; omega
  rw [DFinsupp.single_eq_of_ne hne, add_zero]

set_option maxHeartbeats 800000 in
/-- Returning from the created grade to (n,0) leaves only pair annihilation. -/
theorem hFinite_created_component (n : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor)
    (y : Sector (n+1) 1) :
    (hFinite nu A B C (DFinsupp.single (n+1,1) y)) (n,0) =
      pairAnnihilateSucc n 0 C y := by
  have hne : (n,0) ≠ (n+1,1) := by intro h; have hh := congrArg Prod.snd h; omega
  have hne2 : (n,0) ≠ ((n+1)+1,1+1) := by
    intro h; have hh := congrArg Prod.snd h; omega
  simp only [hFinite, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, oneBodyAFinite, oneBodyBFinite, pairPlusFinite,
    pairMinusFinite, DFinsupp.lsum_single, pairMinusFiniteSector,
    LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.add_apply,
    DFinsupp.smul_apply, DFinsupp.single_eq_of_ne hne,
    DFinsupp.single_eq_of_ne hne2, smul_zero, zero_add,
    DFinsupp.single_eq_same, ContinuousLinearMap.coe_coe]

set_option maxHeartbeats 800000 in
/-- The actual universal two-quadratic prepared block at independent times.
No selfadjointness is needed for this algebraic law; all coefficients may differ. -/
theorem hFinite_two_prepared_component (n : ℕ) (nut nus : ℝ)
    (At Bt As Bs : OneParticle →L[ℂ] OneParticle) (Ct Cs : PairTensor)
    (x : Sector n 0) :
    (hFinite nut At Bt Ct (hFinite nus As Bs Cs (DFinsupp.single (n,0) x))) (n,0) =
      preparedDiagonal n nut At (preparedDiagonal n nus As x) +
        pairAnnihilateSucc n 0 Ct (pairCreate n 0 Cs x) := by
  rw [hFinite_prepared_single n nus As Bs Cs x, map_add, DFinsupp.add_apply,
    hFinite_prepared_component, hFinite_created_component]

/-- Identification of the actual complete-sector coordinate with its Fock
matrix element. This is the original full-Fock embedding, not modal coordinates. -/
theorem inner_single_embedding (p : Index) (x : Fiber p) (v : Core) :
    inner ℂ (finiteEmbedding (DFinsupp.single p x)) (finiteEmbedding v) =
      inner ℂ x (v p) := by
  rw [inner_eq_components]
  simp only [component_core]
  rw [tsum_eq_single p (fun q hq => by
    rw [DFinsupp.single_eq_of_ne hq, inner_zero_left])]
  rw [DFinsupp.single_eq_same]

/-- Actual first-H prepared Fock matrix element, for arbitrary bra and ket. -/
theorem hFinite_prepared_matrix_element (n : ℕ) (nu : ℝ)
    (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) (x y : Sector n 0) :
    inner ℂ (finiteEmbedding (DFinsupp.single (n,0) x))
      (finiteEmbedding (hFinite nu A B C (DFinsupp.single (n,0) y))) =
        inner ℂ x (preparedDiagonal n nu A y) := by
  rw [inner_single_embedding, hFinite_prepared_component]

set_option maxHeartbeats 800000 in
/-- Actual two-H prepared Fock matrix element, with order t then s retained. -/
theorem hFinite_two_prepared_matrix_element (n : ℕ) (nut nus : ℝ)
    (At Bt As Bs : OneParticle →L[ℂ] OneParticle) (Ct Cs : PairTensor)
    (x y : Sector n 0) :
    inner ℂ (finiteEmbedding (DFinsupp.single (n,0) x))
      (finiteEmbedding (hFinite nut At Bt Ct
        (hFinite nus As Bs Cs (DFinsupp.single (n,0) y)))) =
      inner ℂ x (preparedDiagonal n nut At (preparedDiagonal n nus As y)) +
        inner ℂ x (pairAnnihilateSucc n 0 Ct (pairCreate n 0 Cs y)) := by
  rw [inner_single_embedding, hFinite_two_prepared_component, inner_add_right]

end SixBirdsQGGR.Literature.ActualSourceWordReturn.Prepared
end

/-! P6420 SOURCE CANDIDATE / UNCOMPILED. Actual all-N two-number-word
return on the original balanced source, with FULL A(Bq) intermediates.
ROOT alone compiles and integrates. No expectation/Gaussian/d2 premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped BigOperators TensorProduct InnerProductSpace Topology
open UniformSpace

namespace SixBirdsQGGR.Literature.ActualSourceWordReturn
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors
open PhysicalOccupationGenerators ActualSourceWordReturn.Pair
open ActualSourceWordReturn.OneBody

local instance numberWordSymmetricNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := symmetricDegreeNormed n
local instance numberWordSymmetricComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) := symmetricDegreeComplex n
local instance numberWordCompletedComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) := completedDegreeComplex n
local instance twoWordCompletedNormed (n : ℕ) : NormedAddCommGroup (CompletedPower n) :=
  ActualSourceSecondTaylorExpansion.Homogeneity.homCompletedNormed n

private theorem create_smul_mode (k : ℕ) (a : ℂ) (x : OneParticle)
    (v : symmetricPower k) : createDegree k (a • x) v = a • createDegree k x v := by
  change (Real.sqrt (k+1:ℝ) : ℂ) •
    (symmetricPower (k+1)).orthogonalProjection
      (completePrepend k (a • x) (v : CompletedPower k)) =
    a • ((Real.sqrt (k+1:ℝ) : ℂ) •
      (symmetricPower (k+1)).orthogonalProjection
        (completePrepend k x (v : CompletedPower k)))
  rw [← powerStep_prepend, ← powerStep_prepend]
  simp only [map_smul, ContinuousLinearMap.smul_apply]
  exact smul_comm _ _ _

private theorem rankOne_on_word (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → Fin 2) (x u : OneParticle) :
    oneBodyDegree (k+1) (InnerProductSpace.rankOne ℂ x u) (wordVector q a) =
      createDegree k x (annihilateDegree k u (wordVector q a)) := by
  calc
    _ = ∑ r : Fin 2, createDegree k (inner ℂ u (q r) • x)
        (annihilateDegree k (q r) (wordVector q a)) := by
      simpa only [InnerProductSpace.rankOne_apply] using
        oneBody_word_action q hq k a (InnerProductSpace.rankOne ℂ x u)
    _ = ∑ r : Fin 2, inner ℂ u (q r) • createDegree k x
        (annihilateDegree k (q r) (wordVector q a)) := by simp only [create_smul_mode]
    _ = createDegree k x (∑ r : Fin 2, inner ℂ u (q r) •
        annihilateDegree k (q r) (wordVector q a)) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := congrArg (createDegree k x) (annihilate_word_expand q hq k a u).symm

private theorem cast_word_oneBody (q : Fin 2 → OneParticle) {n m : ℕ}
    (h : n=m) (a : Fin n → Fin 2) (A : OneParticle →L[ℂ] OneParticle) :
    inner ℂ (wordVector q (castWord h a))
        (oneBodyDegree m A (wordVector q (castWord h a))) =
      inner ℂ (wordVector q a) (oneBodyDegree n A (wordVector q a)) := by
  cases h
  rfl

private theorem cast_word_twoNumber (q : Fin 2 → OneParticle) {n m : ℕ}
    (h : n=m) (a : Fin n → Fin 2) (A B : OneParticle →L[ℂ] OneParticle) :
    inner ℂ (wordVector q (castWord h a))
        (oneBodyDegree m A (oneBodyDegree m B (wordVector q (castWord h a)))) =
      inner ℂ (wordVector q a) (oneBodyDegree n A (oneBodyDegree n B (wordVector q a))) := by
  cases h
  rfl

/-- Reuse the earned P6419 expectation on any SAME-count permutation of
the original N/N source. This is a proved transport, not a new premise. -/
private theorem balanced_oneBody_from_source (q : Fin 2 → OneParticle)
    (hq : Orthonormal ℂ q) (n N : ℕ) (hN : 1 ≤ N) (hn : n=N+N)
    (a : Fin n → Fin 2) (hc : ∀ r, colorCount a r=N)
    (A : OneParticle →L[ℂ] OneParticle) :
    inner ℂ (wordVector q a) (oneBodyDegree n A (wordVector q a)) =
      (N : ℂ) * (inner ℂ (q 0) (A (q 0)) + inner ℂ (q 1) (A (q 1))) := by
  let b := castWord hn.symm (SourceModeFockIsometry.blockWord N N)
  have hb (r : Fin 2) : colorCount b r=N := by
    rw [cast_word_count]
    fin_cases r
    · exact SourceModeFockIsometry.block_count_zero N N
    · exact SourceModeFockIsometry.block_count_one N N
  have hz : wordVector q a = wordVector q b := by
    apply Subtype.ext
    exact normalized_word_eq_of_counts q n a b (fun r => (hc r).trans (hb r).symm)
  calc
    _ = inner ℂ (wordVector q b) (oneBodyDegree n A (wordVector q b)) := by rw [hz]
    _ = inner ℂ (sourceNN q N) (oneBodyDegree (N+N) A (sourceNN q N)) :=
      cast_word_oneBody q hn.symm (SourceModeFockIsometry.blockWord N N) A
    _ = _ := sourceNN_oneBody_expectation q hq N hN A

private theorem first_delete (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (a : Fin (k+2) → Fin 2)
    (hc : ∀ r, colorCount a r=N) (s : Fin 2) :
    ∃ j : Fin (k+2), a j=s ∧
      annihilateDegree (k+1) (q s) (wordVector q a) =
        (Real.sqrt (N : ℝ) : ℂ) • wordVector q (deleteEntry a j) := by
  obtain ⟨j,hj⟩ := color_count_positive_exists a s (by rw [hc]; omega)
  refine ⟨j,hj,?_⟩
  apply Subtype.ext
  simpa (config := {congrConsts := false}) only [wordVector, hc] using
    annihilate_degree_normalized_word q hq (k+1) a s j hj

private theorem rankOne_on_reduced (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (a : Fin (k+2) → Fin 2)
    (hc : ∀ r, colorCount a r=N) (s : Fin 2) (x u : OneParticle) :
    oneBodyDegree (k+1) (InnerProductSpace.rankOne ℂ x u)
        (annihilateDegree (k+1) (q s) (wordVector q a)) =
      createDegree k x (annihilateDegree k u
        (annihilateDegree (k+1) (q s) (wordVector q a))) := by
  obtain ⟨j,hj,he⟩ := first_delete q hq k N hN a hc s
  rw [he, map_smul, rankOne_on_word q hq k (deleteEntry a j) x u,
    map_smul, map_smul]

private theorem reduced_expand (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (a : Fin (k+2) → Fin 2)
    (hc : ∀ r, colorCount a r=N) (s : Fin 2) (u : OneParticle) :
    annihilateDegree k u (annihilateDegree (k+1) (q s) (wordVector q a)) =
      ∑ r : Fin 2, inner ℂ u (q r) • annihilateDegree k (q r)
        (annihilateDegree (k+1) (q s) (wordVector q a)) := by
  obtain ⟨j,hj,he⟩ := first_delete q hq k N hN a hc s
  simp_rw [he, map_smul]
  rw [annihilate_word_expand q hq k (deleteEntry a j) u, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  exact smul_comm _ _ _

private theorem single_gram (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (hn : k+2=N+N) (a : Fin (k+2) → Fin 2)
    (hc : ∀ r, colorCount a r=N) (r s : Fin 2) :
    inner ℂ (annihilateDegree (k+1) (q r) (wordVector q a))
        (annihilateDegree (k+1) (q s) (wordVector q a)) =
      if r=s then (N : ℂ) else 0 := by
  calc
    _ = inner ℂ (wordVector q a) (createDegree (k+1) (q r)
        (annihilateDegree (k+1) (q s) (wordVector q a))) :=
      ContinuousLinearMap.adjoint_inner_left (createDegree (k+1) (q r)) _ _
    _ = inner ℂ (wordVector q a)
        (oneBodyDegree (k+2) (InnerProductSpace.rankOne ℂ (q r) (q s)) (wordVector q a)) :=
      congrArg (fun v => inner ℂ (wordVector q a) v)
        (rankOne_on_word q hq (k+1) a (q r) (q s)).symm
    _ = _ := by
      rw [balanced_oneBody_from_source q hq (k+2) N hN hn a hc]
      fin_cases r <;> fin_cases s <;>
        simp [InnerProductSpace.rankOne_apply, inner_smul_right,
          orthonormal_iff_ite.mp hq, hq.norm_eq_one]

private def pairCount (r s c : Fin 2) : ℕ :=
  (if r=c then 1 else 0) + (if s=c then 1 else 0)

private def samePair (r s t u : Fin 2) : Prop :=
  pairCount r s 0 = pairCount t u 0 ∧ pairCount r s 1 = pairCount t u 1

private instance samePairDecidable (r s t u : Fin 2) : Decidable (samePair r s t u) :=
  inferInstanceAs (Decidable (pairCount r s 0 = pairCount t u 0 ∧
    pairCount r s 1 = pairCount t u 1))

private theorem samePair_repeat (r s t u : Fin 2) (h : samePair r s t u) :
    (if r=s then (1 : ℕ) else 0) = (if t=u then 1 else 0) := by
  fin_cases r <;> fin_cases s <;> fin_cases t <;> fin_cases u <;>
    simp_all [samePair, pairCount]

private theorem samePair_counts (r s t u : Fin 2) (h : samePair r s t u)
    (c : Fin 2) : pairCount r s c = pairCount t u c := by
  fin_cases c
  · exact h.1
  · exact h.2

private def doubleAnn (q : Fin 2 → OneParticle) {k : ℕ} (a : Fin (k+2) → Fin 2)
    (r s : Fin 2) : symmetricPower k :=
  annihilateDegree k (q r) (annihilateDegree (k+1) (q s) (wordVector q a))

private theorem double_zero (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (a : Fin (k+2) → Fin 2)
    (hc : ∀ r, colorCount a r=N) (r s : Fin 2)
    (hz : N-(if r=s then 1 else 0)=0) : doubleAnn q a r s = 0 := by
  obtain ⟨j,hj,he⟩ := first_delete q hq k N hN a hc s
  have hd := color_count_delete a j r
  have hcount : colorCount (deleteEntry a j) r = 0 := by
    rw [hc, hj] at hd
    have hi : (if s=r then (1 : ℕ) else 0) = (if r=s then 1 else 0) := by
      by_cases h : s=r
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [hi] at hd
    omega
  change annihilateDegree k (q r) _ = 0
  rw [he, map_smul]
  have ha : annihilateDegree k (q r) (wordVector q (deleteEntry a j)) = 0 :=
    annihilate_degree_normalized_zero q hq k _ r hcount
  rw [ha, smul_zero]

private theorem double_normalized (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (a : Fin (k+2) → Fin 2)
    (hc : ∀ r, colorCount a r=N) (r s : Fin 2)
    (hp : 0 < N-(if r=s then 1 else 0)) :
    ∃ b : Fin k → Fin 2,
      (∀ c, colorCount b c + pairCount r s c=N) ∧
      doubleAnn q a r s =
        ((Real.sqrt (N : ℝ) : ℂ) *
          (Real.sqrt ((N-(if r=s then 1 else 0) : ℕ) : ℝ) : ℂ)) • wordVector q b := by
  obtain ⟨j,hj,he⟩ := first_delete q hq k N hN a hc s
  have hd := color_count_delete a j r
  have hcount : colorCount (deleteEntry a j) r=N-(if r=s then 1 else 0) := by
    rw [hc, hj] at hd
    have hi : (if s=r then (1 : ℕ) else 0) = (if r=s then 1 else 0) := by
      by_cases h : s=r
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [hi] at hd
    omega
  obtain ⟨l,hl⟩ := color_count_positive_exists (deleteEntry a j) r (by rw [hcount]; exact hp)
  refine ⟨deleteEntry (deleteEntry a j) l, ?_, ?_⟩
  · intro c
    have hfirst := color_count_delete a j c
    have hsecond := color_count_delete (deleteEntry a j) l c
    rw [hc, hj] at hfirst
    rw [hl] at hsecond
    unfold pairCount
    omega
  · have hsecond : annihilateDegree k (q r) (wordVector q (deleteEntry a j)) =
        (Real.sqrt ((N-(if r=s then 1 else 0) : ℕ) : ℝ) : ℂ) •
          wordVector q (deleteEntry (deleteEntry a j) l) := by
      apply Subtype.ext
      simpa (config := {congrConsts := false}) only [wordVector, hcount] using
        annihilate_degree_normalized_word q hq k (deleteEntry a j) r l hl
    change annihilateDegree k (q r) _ = _
    rw [he, map_smul, hsecond, smul_smul]

private def factorialGram (N : ℕ) (r s t u : Fin 2) : ℂ :=
  if samePair r s t u then (N : ℂ) * ((N-(if r=s then 1 else 0) : ℕ) : ℂ) else 0

/-- Exact uniform second factorial Gram, with the N=1 repeated-label
zero boundary proved using the actual normalized annihilator-zero law. -/
private theorem double_gram (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (a : Fin (k+2) → Fin 2)
    (hc : ∀ r, colorCount a r=N) (r s t u : Fin 2) :
    inner ℂ (doubleAnn q a r s) (doubleAnn q a t u) = factorialGram N r s t u := by
  by_cases hz : N-(if r=s then 1 else 0)=0
  · rw [double_zero q hq k N hN a hc r s hz, inner_zero_left]
    simp [factorialGram, hz]
  · by_cases hz' : N-(if t=u then 1 else 0)=0
    · rw [double_zero q hq k N hN a hc t u hz', inner_zero_right]
      have hn : ¬samePair r s t u := by
        intro h
        exact hz (by rw [samePair_repeat r s t u h]; exact hz')
      simp [factorialGram, hn]
    · obtain ⟨b,hb,heb⟩ := double_normalized q hq k N hN a hc r s (Nat.pos_of_ne_zero hz)
      obtain ⟨c,hc',hec⟩ := double_normalized q hq k N hN a hc t u (Nat.pos_of_ne_zero hz')
      by_cases he : samePair r s t u
      · have hcount (v : Fin 2) : colorCount b v=colorCount c v := by
          have h1 := hb v
          have h2 := hc' v
          have h3 := samePair_counts r s t u he v
          omega
        have hw : wordVector q b = wordVector q c := by
          apply Subtype.ext
          exact normalized_word_eq_of_counts q k b c hcount
        have hd : N-(if r=s then 1 else 0)=N-(if t=u then 1 else 0) := by
          rw [samePair_repeat r s t u he]
        rw [heb, hec, ← hd, hw, inner_smul_left, inner_smul_right]
        have hself : inner ℂ (wordVector q c) (wordVector q c)=1 := normalized_word_self q hq k c
        rw [hself]
        simp only [factorialGram, if_pos he, map_mul, Complex.conj_ofReal, mul_one]
        have hNroot : (Real.sqrt (N : ℝ) : ℂ)^2=(N : ℂ) := by
          exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
        have hdroot : (Real.sqrt ((N-(if r=s then 1 else 0) : ℕ) : ℝ) : ℂ)^2 =
            ((N-(if r=s then 1 else 0) : ℕ) : ℂ) := by
          exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ (N-(if r=s then 1 else 0) : ℕ) by positivity)
        calc
          _ = (Real.sqrt (N : ℝ) : ℂ)^2 *
              (Real.sqrt ((N-(if r=s then 1 else 0) : ℕ) : ℝ) : ℂ)^2 := by ring
          _ = _ := by rw [hNroot, hdroot]
      · have hne : ∃ v : Fin 2, colorCount b v ≠ colorCount c v := by
          by_contra hn
          have hh : ∀ v : Fin 2, colorCount b v=colorCount c v := by simpa using hn
          apply he
          constructor
          · have h1 := hb 0; have h2 := hc' 0; have h3 := hh 0; omega
          · have h1 := hb 1; have h2 := hc' 1; have h3 := hh 1; omega
        obtain ⟨v,hv⟩ := hne
        have ho : inner ℂ (wordVector q b) (wordVector q c)=0 :=
          normalized_word_orthogonal_of_count_ne q hq k b c v hv
        rw [heb, hec, inner_smul_left, inner_smul_right, ho]
        simp [factorialGram, he]

private theorem creator_pair (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (a : Fin (k+2) → Fin 2)
    (hc : ∀ r, colorCount a r=N) (r s : Fin 2) (u x : OneParticle) :
    inner ℂ
      (createDegree (k+1) u (annihilateDegree (k+1) (q r) (wordVector q a)))
      (createDegree (k+1) x (annihilateDegree (k+1) (q s) (wordVector q a))) =
      inner ℂ u x * inner ℂ
        (annihilateDegree (k+1) (q r) (wordVector q a))
        (annihilateDegree (k+1) (q s) (wordVector q a)) +
      inner ℂ
        (annihilateDegree k x (annihilateDegree (k+1) (q r) (wordVector q a)))
        (annihilateDegree k u (annihilateDegree (k+1) (q s) (wordVector q a))) := by
  let ar := annihilateDegree (k+1) (q r) (wordVector q a)
  let az := annihilateDegree (k+1) (q s) (wordVector q a)
  have hi := congrArg (fun L : symmetricPower (k+1) →L[ℂ] symmetricPower (k+1) => L az)
    (annihilate_create_degree (k+1) u x)
  change annihilateDegree (k+1) u (createDegree (k+1) x az) =
    inner ℂ u x • az + oneBodyDegree (k+1) (InnerProductSpace.rankOne ℂ x u) az at hi
  calc
    _ = inner ℂ ar (annihilateDegree (k+1) u (createDegree (k+1) x az)) :=
      (ContinuousLinearMap.adjoint_inner_right (createDegree (k+1) u) ar _).symm
    _ = inner ℂ u x * inner ℂ ar az +
        inner ℂ ar (oneBodyDegree (k+1) (InnerProductSpace.rankOne ℂ x u) az) := by
      rw [hi, inner_add_right, inner_smul_right]
    _ = inner ℂ u x * inner ℂ ar az +
        inner ℂ ar (createDegree k x (annihilateDegree k u az)) := by
      rw [rankOne_on_reduced q hq k N hN a hc s x u]
    _ = _ := by
      rw [← ContinuousLinearMap.adjoint_inner_left (createDegree k x)
        (annihilateDegree k u az) ar] <;> rfl

private theorem balanced_twoNumber (q : Fin 2 → OneParticle) (hq : Orthonormal ℂ q)
    (k N : ℕ) (hN : 1 ≤ N) (hn : k+2=N+N) (a : Fin (k+2) → Fin 2)
    (hc : ∀ r, colorCount a r=N) (A B : OneParticle →L[ℂ] OneParticle) :
    inner ℂ (wordVector q a)
      (oneBodyDegree (k+2) A (oneBodyDegree (k+2) B (wordVector q a))) =
      (N : ℂ) * (inner ℂ (q 0) (A (B (q 0))) + inner ℂ (q 1) (A (B (q 1)))) +
      (N : ℂ) * ((N : ℂ)-1) *
        (inner ℂ (q 0) (A (q 0)) * inner ℂ (q 0) (B (q 0)) +
         inner ℂ (q 1) (A (q 1)) * inner ℂ (q 1) (B (q 1))) +
      (N : ℂ)^2 *
        (inner ℂ (q 0) (A (q 0)) * inner ℂ (q 1) (B (q 1)) +
         inner ℂ (q 1) (A (q 1)) * inner ℂ (q 0) (B (q 0)) +
         inner ℂ (q 0) (A (q 1)) * inner ℂ (q 1) (B (q 0)) +
         inner ℂ (q 1) (A (q 0)) * inner ℂ (q 0) (B (q 1))) := by
  have hterm (r s : Fin 2) :
      inner ℂ
        (createDegree (k+1) (A.adjoint (q r)) (annihilateDegree (k+1) (q r) (wordVector q a)))
        (createDegree (k+1) (B (q s)) (annihilateDegree (k+1) (q s) (wordVector q a))) =
      inner ℂ (q r) (A (B (q s))) * (if r=s then (N : ℂ) else 0) +
      ∑ t : Fin 2, ∑ u : Fin 2,
        (inner ℂ (q r) (A (q u)) * inner ℂ (q t) (B (q s))) * factorialGram N t r u s := by
    rw [creator_pair q hq k N hN a hc r s (A.adjoint (q r)) (B (q s)),
      single_gram q hq k N hN hn a hc r s,
      ContinuousLinearMap.adjoint_inner_left]
    congr 1
    rw [reduced_expand q hq k N hN a hc r (B (q s)),
      reduced_expand q hq k N hN a hc s (A.adjoint (q r)), sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, inner_conj_symm,
      ContinuousLinearMap.adjoint_inner_left]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    have hg := double_gram q hq k N hN a hc t r u s
    dsimp only [doubleAnn] at hg
    rw [hg]
    ring
  rw [← ContinuousLinearMap.adjoint_inner_left (oneBodyDegree (k+2) A)
    (oneBodyDegree (k+2) B (wordVector q a)) (wordVector q a), oneBodyDegree_adjoint]
  rw [oneBody_word_action q hq (k+1) a A.adjoint, oneBody_word_action q hq (k+1) a B]
  simp only [sum_inner, inner_sum]
  simp_rw [hterm]
  have hNm : ((N-1:ℕ) : ℂ) = (N : ℂ)-1 := by rw [Nat.cast_sub hN]; norm_num
  simp [Fin.sum_univ_two, factorialGram, samePair, pairCount, hNm]
  ring

/-- Exact actual original all-N two-number-word formula. The first term
uses A(B(q r)) on the full L2 space, with no intermediate mode projection. -/
theorem sourceNN_twoNumber_expectation (q : Fin 2 → OneParticle)
    (hq : Orthonormal ℂ q) (N : ℕ) (hN : 1 ≤ N)
    (A B : OneParticle →L[ℂ] OneParticle) :
    inner ℂ (sourceNN q N)
      (oneBodyDegree (N+N) A (oneBodyDegree (N+N) B (sourceNN q N))) =
      (N : ℂ) * (inner ℂ (q 0) (A (B (q 0))) + inner ℂ (q 1) (A (B (q 1)))) +
      (N : ℂ) * ((N : ℂ)-1) *
        (inner ℂ (q 0) (A (q 0)) * inner ℂ (q 0) (B (q 0)) +
         inner ℂ (q 1) (A (q 1)) * inner ℂ (q 1) (B (q 1))) +
      (N : ℂ)^2 *
        (inner ℂ (q 0) (A (q 0)) * inner ℂ (q 1) (B (q 1)) +
         inner ℂ (q 1) (A (q 1)) * inner ℂ (q 0) (B (q 0)) +
         inner ℂ (q 0) (A (q 1)) * inner ℂ (q 1) (B (q 0)) +
         inner ℂ (q 1) (A (q 0)) * inner ℂ (q 0) (B (q 1))) := by
  have hc : ∀ r : Fin 2, colorCount (SourceModeFockIsometry.blockWord N N) r=N := by
    intro r
    fin_cases r
    · exact SourceModeFockIsometry.block_count_zero N N
    · exact SourceModeFockIsometry.block_count_one N N
  let k := N+N-2
  have hn : N+N=k+2 := by dsimp [k]; omega
  let a := castWord hn (SourceModeFockIsometry.blockWord N N)
  have ha (r : Fin 2) : colorCount a r=N := by
    rw [cast_word_count]
    exact hc r
  have hreturn := balanced_twoNumber q hq k N hN hn.symm a ha A B
  have hcast := cast_word_twoNumber q hn (SourceModeFockIsometry.blockWord N N) A B
  exact hcast.symm.trans hreturn

end SixBirdsQGGR.Literature.ActualSourceWordReturn
end
