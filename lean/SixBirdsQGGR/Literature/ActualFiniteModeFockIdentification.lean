import SixBirdsQGGR.Literature.ActualPhysicalSourceKernel
import SixBirdsQGGR.Literature.SourceModeFockIsometry
import SixBirdsQGGR.Literature.ActualQuadraticCore
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! P6376 SOURCE CANDIDATE ONLY. Genuine momentum symmetric tensors,
GENERAL finite modes, all occupations. No Fock isometry or ladder law is a
premise. ROOT alone compiles. Fourier kernels/Fubini belong to P6375. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open MeasureTheory Set
open scoped TensorProduct InnerProductSpace BigOperators
namespace SixBirdsQGGR.Literature.ActualFiniteModeFockIdentification
abbrev OneParticle := ActualPhysicalSourceKernel.OneParticle

structure TensorCarrier where
  carrier : Type
  normed : NormedAddCommGroup carrier
  ips : letI := normed; InnerProductSpace ℂ carrier

instance : CoeSort TensorCarrier Type := ⟨TensorCarrier.carrier⟩
instance carrierNormed (E : TensorCarrier) : NormedAddCommGroup E := E.normed
instance carrierInner (E : TensorCarrier) : InnerProductSpace ℂ E := E.ips

def scalarCarrier : TensorCarrier := ⟨ℂ,inferInstance,inferInstance⟩
def sourceCarrier : TensorCarrier := ⟨OneParticle,inferInstance,inferInstance⟩
def tensorCarrier (E F : TensorCarrier) : TensorCarrier :=
  ⟨E ⊗[ℂ] F,inferInstance,inferInstance⟩
def powerCarrier : ℕ → TensorCarrier :=
  Nat.rec scalarCarrier (fun _ previous => tensorCarrier sourceCarrier previous)
abbrev Power (k : ℕ) := (powerCarrier k).carrier
instance powerNormed (k : ℕ) : NormedAddCommGroup (Power k) := (powerCarrier k).normed
instance powerInner (k : ℕ) : InnerProductSpace ℂ (Power k) := (powerCarrier k).ips
instance powerReal (k : ℕ) : NormedSpace ℝ (Power k) :=
  NormedSpace.restrictScalars ℝ ℂ (Power k)
instance completePowerReal (k : ℕ) : NormedSpace ℝ (UniformSpace.Completion (Power k)) :=
  NormedSpace.restrictScalars ℝ ℂ (UniformSpace.Completion (Power k))

/-- Actual unsymmetrized pure tensor, with scalar vacuum in degree zero. -/
def pure : (k : ℕ) → (Fin k → OneParticle) → Power k :=
  @Nat.rec (fun k => (Fin k → OneParticle) → Power k)
    (fun _ => (1 : ℂ))
    (fun k previous f => f 0 ⊗ₜ[ℂ] previous (fun i => f i.succ))

theorem pure_inner (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (pure k f) (pure k g) = ∏ i,inner ℂ (f i) (g i) := by
  induction k with
  | zero =>
    change inner ℂ (1:ℂ) 1 = ∏ i : Fin 0,inner ℂ (f i) (g i)
    simp (config := {congrConsts := false})
  | succ k ih =>
    change inner ℂ (f 0 ⊗ₜ[ℂ] pure k (fun i => f i.succ))
      (g 0 ⊗ₜ[ℂ] pure k (fun i => g i.succ)) = _
    rw [TensorProduct.inner_tmul,ih,Fin.prod_univ_succ]

def completePure (k : ℕ) (f : Fin k → OneParticle) :
    UniformSpace.Completion (Power k) := pure k f

theorem complete_pure_inner (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (completePure k f) (completePure k g) = ∏ i,inner ℂ (f i) (g i) := by
  rw [completePure,completePure,UniformSpace.Completion.inner_coe,pure_inner]

/-- Orthogonal projection normalization, not occupation normalization. -/
def symTensor (k : ℕ) (f : Fin k → OneParticle) : UniformSpace.Completion (Power k) :=
  (1/(k.factorial:ℂ)) • ∑ σ : Equiv.Perm (Fin k), completePure k (fun i => f (σ i))

/-- Genuine symmetric Hilbert tensor sector, constructed from actual source
pure tensors and then closed in the positive tensor completion. -/
def symmetricPower (k : ℕ) : Submodule ℂ (UniformSpace.Completion (Power k)) :=
  (Submodule.span ℂ (Set.range (symTensor k))).topologicalClosure
instance symmetricComplete (k : ℕ) : CompleteSpace (symmetricPower k) :=
  (Submodule.isClosed_topologicalClosure (Submodule.span ℂ (Set.range (symTensor k)))).completeSpace_coe
instance symmetricReal (k : ℕ) : NormedSpace ℝ (symmetricPower k) :=
  NormedSpace.restrictScalars ℝ ℂ (symmetricPower k)
abbrev SymmetricFock := lp (fun k : ℕ => symmetricPower k) 2
instance fockReal : NormedSpace ℝ SymmetricFock :=
  NormedSpace.restrictScalars ℝ ℂ SymmetricFock

theorem symTensor_mem (k : ℕ) (f : Fin k → OneParticle) :
    symTensor k f ∈ symmetricPower k := by
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨f,rfl⟩

/-- Independently derived finite permutation Gram law in genuine Hilbert
tensor powers. This is an exact equality, not an assumed Gram record. -/
theorem symTensor_inner (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (symTensor k f) (symTensor k g) =
      star (1/(k.factorial:ℂ)) * (1/(k.factorial:ℂ)) *
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          ∏ i,inner ℂ (f (σ i)) (g (τ i)) := by
  simp (config := {congrConsts := false}) only [symTensor,inner_smul_left,
    inner_smul_right,sum_inner,inner_sum,complete_pure_inner,starRingEnd_apply]
  rw [← Finset.mul_sum,Finset.sum_comm]
  ring


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def tensorWord (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι) : Power k :=
  pure k (fun i => q (a i))

theorem tensor_word_inner (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a b : Fin k → ι) :
    inner ℂ (tensorWord q k a) (tensorWord q k b) = if a=b then 1 else 0 := by
  rw [tensorWord,tensorWord,pure_inner]
  simp_rw [orthonormal_iff_ite.mp hq]
  rw [Fintype.prod_boole]
  by_cases h : a=b
  · subst b; simp (config := {congrConsts := false})
  · have hn : ¬∀ i,a i=b i := fun he => h (funext he)
    simp (config := {congrConsts := false}) [h,hn]

/-- Actual source-mode symmetric Gram reduces to a FINITE exact
permutation equality count. No occupation coefficient is assumed. -/
theorem sym_word_inner (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a b : Fin k → ι) :
    inner ℂ (symTensor k (fun i => q (a i))) (symTensor k (fun i => q (b i))) =
      star (1/(k.factorial:ℂ)) * (1/(k.factorial:ℂ)) *
        ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
          (if (fun i => a (σ i))=(fun i => b (τ i)) then (1:ℂ) else 0) := by
  rw [symTensor_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  simpa (config := {congrConsts := false}) [tensorWord,pure_inner] using
    tensor_word_inner q hq k (fun i => a (σ i)) (fun i => b (τ i))
abbrev Stabilizer {k : ℕ} (a : Fin k → ι) :=
  {σ : Equiv.Perm (Fin k) // a ∘ σ = a}
def stabilizerCard {k : ℕ} (a : Fin k → ι) : ℕ := Fintype.card (Stabilizer a)

def matchingStabilizerEquiv {k : ℕ} (a : Fin k → ι) (σ : Equiv.Perm (Fin k)) :
    {τ : Equiv.Perm (Fin k) // (fun i => a (σ i)) = (fun i => a (τ i))} ≃ Stabilizer a where
  toFun τ := ⟨σ.symm.trans τ.1,by
    funext i
    have h := congrFun τ.2 (σ.symm i)
    simpa (config := {congrConsts := false}) using h.symm⟩
  invFun ρ := ⟨σ.trans ρ.1,by
    funext i
    exact (congrFun ρ.2 (σ i)).symm⟩
  left_inv τ := by apply Subtype.ext; ext i; simp (config := {congrConsts := false})
  right_inv ρ := by apply Subtype.ext; ext i; simp (config := {congrConsts := false})

theorem matching_row_count {k : ℕ} (a : Fin k → ι) (σ : Equiv.Perm (Fin k)) :
    (∑ τ : Equiv.Perm (Fin k),
      if (fun i => a (σ i)) = (fun i => a (τ i)) then (1:ℂ) else 0) =
      (stabilizerCard a:ℂ) := by
  have hc := Fintype.card_congr (matchingStabilizerEquiv a σ)
  have hs : (∑ τ : Equiv.Perm (Fin k),
      if (fun i => a (σ i)) = (fun i => a (τ i)) then (1:ℂ) else 0) =
      (Fintype.card {τ : Equiv.Perm (Fin k) //
        (fun i => a (σ i)) = (fun i => a (τ i))}:ℂ) := by
    simp (config := {congrConsts := false}) [Fintype.card_subtype,Finset.sum_boole]
  rw [hs,hc]
  rfl

theorem sym_word_self (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin k → ι) :
    inner ℂ (symTensor k (fun i => q (a i))) (symTensor k (fun i => q (a i))) =
      (stabilizerCard a:ℂ)/(k.factorial:ℂ) := by
  rw [sym_word_inner q hq]
  simp_rw [matching_row_count]
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp (config := {congrConsts := false}) [Finset.sum_const,Fintype.card_perm,nsmul_eq_mul]
  field_simp [hk]
  <;> ring

def colorCount {k : ℕ} (a : Fin k → ι) (r : ι) : ℕ :=
  ∑ i, if a i=r then 1 else 0

theorem color_count_eq_card {k : ℕ} (a : Fin k → ι) (r : ι) :
    colorCount a r = Fintype.card {i // a i=r} := by
  simp (config := {congrConsts := false}) [colorCount,Fintype.card_subtype,Finset.sum_boole]

theorem color_count_permuted {k : ℕ} (a : Fin k → ι) (r : ι)
    (σ : Equiv.Perm (Fin k)) : colorCount (fun i => a (σ i)) r = colorCount a r := by
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

theorem matching_preserves_count {k : ℕ} (a b : Fin k → ι)
    (σ τ : Equiv.Perm (Fin k))
    (h : (fun i => a (σ i)) = (fun i => b (τ i))) (r : ι) :
    colorCount a r = colorCount b r := by
  calc
    _ = colorCount (fun i => a (σ i)) r := (color_count_permuted a r σ).symm
    _ = colorCount (fun i => b (τ i)) r := congrArg (fun f => colorCount f r) h
    _ = _ := color_count_permuted b r τ

theorem sym_word_orthogonal_of_count_ne (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a b : Fin k → ι) (r : ι) (h : colorCount a r ≠ colorCount b r) :
    inner ℂ (symTensor k (fun i => q (a i))) (symTensor k (fun i => q (b i))) = 0 := by
  have hn : ∀ σ τ : Equiv.Perm (Fin k),
      (fun i => a (σ i)) ≠ (fun i => b (τ i)) := by
    intro σ τ he
    exact h (matching_preserves_count a b σ τ he r)
  rw [sym_word_inner q hq]
  simp (config := {congrConsts := false}) [hn]

theorem stabilizer_card_positive {k : ℕ} (a : Fin k → ι) : 0 < stabilizerCard a := by
  have : Nonempty (Stabilizer a) := ⟨⟨Equiv.refl _,rfl⟩⟩
  exact Fintype.card_pos

theorem stabilizer_card_colors {k : ℕ} (a : Fin k → ι) :
    stabilizerCard a = ∏ r : ι,(colorCount a r).factorial := by
  rw [stabilizerCard,DomMulAct.stabilizer_card]
  simp (config := {congrConsts := false}) only [← color_count_eq_card]

def normalization {k : ℕ} (a : Fin k → ι) : ℝ :=
  Real.sqrt ((k.factorial:ℝ)/(stabilizerCard a:ℝ))
def normalizedWord (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι) :
    UniformSpace.Completion (Power k) :=
  (normalization a:ℂ) • symTensor k (fun i => q (a i))

theorem normalization_sq {k : ℕ} (a : Fin k → ι) :
    (normalization a:ℂ)^2 = (k.factorial:ℂ)/(stabilizerCard a:ℂ) := by
  unfold normalization
  have hh := congrArg (fun t : ℝ => (t:ℂ))
    (Real.sq_sqrt (show (0:ℝ) ≤ (k.factorial:ℝ)/(stabilizerCard a:ℝ) by positivity))
  push_cast at hh
  exact hh

theorem normalized_word_self (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin k → ι) :
    inner ℂ (normalizedWord q k a) (normalizedWord q k a) = 1 := by
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have ha : (stabilizerCard a:ℂ) ≠ 0 := by exact_mod_cast (stabilizer_card_positive a).ne'
  rw [normalizedWord,inner_smul_left,inner_smul_right,sym_word_self q hq]
  have hs : star (normalization a:ℂ) = (normalization a:ℂ) := by
    change (starRingEnd ℂ) (normalization a:ℂ) = (normalization a:ℂ)
    exact Complex.conj_ofReal _
  simp (config := {congrConsts := false}) only [starRingEnd_apply]
  rw [hs,← mul_assoc,← pow_two,normalization_sq]
  field_simp [hk,ha]

theorem normalized_word_mem (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι) :
    normalizedWord q k a ∈ symmetricPower k :=
  (symmetricPower k).smul_mem _ (symTensor_mem k _)

theorem normalized_word_orthogonal_of_count_ne (q : ι → OneParticle)
    (hq : Orthonormal ℂ q) (k : ℕ) (a b : Fin k → ι) (r : ι)
    (h : colorCount a r ≠ colorCount b r) :
    inner ℂ (normalizedWord q k a) (normalizedWord q k b) = 0 := by
  rw [normalizedWord,normalizedWord,inner_smul_left,inner_smul_right,
    sym_word_orthogonal_of_count_ne q hq k a b r h]
  ring

/-- Actual normalized source symmetric state; no occupation target is read
by its definition. The norm follows from the tensor/permutation laws. -/
def castWord {k l : ℕ} (h : k=l) (a : Fin k → ι) : Fin l → ι :=
  fun i => a (Fin.cast h.symm i)
theorem cast_word_count {k l : ℕ} (h : k=l) (a : Fin k → ι) (r : ι) :
    colorCount (castWord h a) r = colorCount a r := by cases h; rfl

def fockWord (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι) : SymmetricFock :=
  lp.single 2 k ⟨normalizedWord q k a,normalized_word_mem q k a⟩

theorem fock_word_cast (q : ι → OneParticle) {k l : ℕ}
    (h : k=l) (a : Fin k → ι) : fockWord q l (castWord h a) = fockWord q k a := by
  cases h
  rfl

theorem fock_word_same_inner (q : ι → OneParticle) (k : ℕ)
    (a b : Fin k → ι) :
    inner ℂ (fockWord q k a) (fockWord q k b) =
      inner ℂ (normalizedWord q k a) (normalizedWord q k b) := by
  simp (config := {congrConsts := false}) [fockWord,lp.inner_single_left,lp.single_apply]

theorem fock_word_different_degrees (q : ι → OneParticle) (k l : ℕ)
    (a : Fin k → ι) (b : Fin l → ι) (h : k≠l) :
    inner ℂ (fockWord q k a) (fockWord q l b) = 0 := by
  simp (config := {congrConsts := false}) [fockWord,lp.inner_single_left,lp.single_apply,h,h.symm]

def postcomposePerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) where
  toFun σ := σ.trans ρ
  invFun σ := σ.trans ρ.symm
  left_inv σ := by ext i; simp (config := {congrConsts := false})
  right_inv σ := by ext i; simp (config := {congrConsts := false})

theorem symTensor_permuted (k : ℕ) (f : Fin k → OneParticle) (ρ : Equiv.Perm (Fin k)) :
    symTensor k (fun i => f (ρ i)) = symTensor k f := by
  unfold symTensor
  congr 1
  exact Fintype.sum_equiv (postcomposePerm ρ) _ _ (fun _ => rfl)

def precomposePerm {k : ℕ} (ρ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) where
  toFun σ := ρ.trans σ
  invFun σ := ρ.symm.trans σ
  left_inv σ := by ext i; simp (config := {congrConsts := false})
  right_inv σ := by ext i; simp (config := {congrConsts := false})

theorem permanent_second_permuted (k : ℕ) (f g : Fin k → OneParticle)
    (τ : Equiv.Perm (Fin k)) :
    (∑ σ : Equiv.Perm (Fin k), ∏ i,inner ℂ (f (σ i)) (g (τ i))) =
      ∑ σ : Equiv.Perm (Fin k), ∏ i,inner ℂ (f (σ i)) (g i) := by
  apply Fintype.sum_equiv (precomposePerm τ.symm) _ _
  intro σ
  apply Fintype.prod_equiv τ _ _
  intro i
  simp (config := {congrConsts := false}) [precomposePerm]

theorem sym_inner_pure (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (symTensor k f) (symTensor k g) = inner ℂ (symTensor k f) (completePure k g) := by
  rw [symTensor_inner]
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Finset.sum_comm]
  simp_rw [permanent_second_permuted]
  simp (config := {congrConsts := false}) only [symTensor,inner_smul_left,sum_inner,
    complete_pure_inner,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul,starRingEnd_apply]
  field_simp [hk]
  <;> ring

theorem sym_pure_inner (k : ℕ) (f g : Fin k → OneParticle) :
    inner ℂ (symTensor k f) (symTensor k g) = inner ℂ (completePure k f) (symTensor k g) := by
  rw [← inner_conj_symm, sym_inner_pure, ← inner_conj_symm]
  simp (config := {congrConsts := false}) only [starRingEnd_apply,star_star]

theorem project_completePure (k : ℕ) (f : Fin k → OneParticle) :
    (symmetricPower k).starProjection (completePure k f) = symTensor k f := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (symTensor_mem k f)
  rw [symmetricPower,Submodule.orthogonal_closure]
  have hspan : Submodule.span ℂ (Set.range (symTensor k)) ≤
      (innerSL ℂ (completePure k f - symTensor k f)).ker := by
    apply Submodule.span_le.mpr
    rintro y ⟨g,rfl⟩
    change inner ℂ (completePure k f - symTensor k f) (symTensor k g) = 0
    rw [inner_sub_left,← sym_pure_inner]
    ring
  rw [Submodule.mem_orthogonal']
  intro y hy
  exact hspan hy

def prependLinear (k : ℕ) (h : OneParticle) : Power k →ₗ[ℂ] Power (k+1) :=
  TensorProduct.mk ℂ OneParticle (Power k) h
def prependContinuous (k : ℕ) (h : OneParticle) : Power k →L[ℂ] Power (k+1) :=
  (prependLinear k h).mkContinuous ‖h‖ (by
    intro z
    change ‖h ⊗ₜ[ℂ] z‖ ≤ ‖h‖*‖z‖
    exact (TensorProduct.norm_tmul h z).le)
def completePrepend (k : ℕ) (h : OneParticle) :
    UniformSpace.Completion (Power k) →L[ℂ] UniformSpace.Completion (Power (k+1)) :=
  (prependContinuous k h).completion

theorem complete_prepend_pure (k : ℕ) (h : OneParticle) (f : Fin k → OneParticle) :
    completePrepend k h (completePure k f) = completePure (k+1) (Fin.cons h f) := by
  rw [completePrepend,completePure,ContinuousLinearMap.completion_apply_coe]
  rfl

def liftPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+1)) :=
  ((finSuccEquiv k).trans (Equiv.optionCongr σ)).trans (finSuccEquiv k).symm

theorem cons_permuted (k : ℕ) (h : OneParticle) (f : Fin k → OneParticle)
    (σ : Equiv.Perm (Fin k)) :
    (Fin.cons h (fun i => f (σ i))) = fun i => (Fin.cons h f : Fin (k+1) → OneParticle) (liftPerm σ i) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp (config := {congrConsts := false}) [liftPerm]
  · intro i
    simp (config := {congrConsts := false}) [liftPerm]

theorem project_prepend_symTensor (k : ℕ) (h : OneParticle) (f : Fin k → OneParticle) :
    (symmetricPower (k+1)).starProjection (completePrepend k h (symTensor k f)) =
      symTensor (k+1) (Fin.cons h f) := by
  rw [symTensor,map_smul,map_sum,map_smul,map_sum]
  simp_rw [complete_prepend_pure,project_completePure,cons_permuted,symTensor_permuted]
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp (config := {congrConsts := false}) only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,one_div,inv_mul_cancel₀ hk,one_smul]

/-- Actual degree creation, on the entire symmetric k-particle Hilbert
sector. It is not defined by conjugating an occupation ladder. -/
def createDegree (k : ℕ) (h : OneParticle) : symmetricPower k →L[ℂ] symmetricPower (k+1) :=
  (Real.sqrt (k+1:ℝ):ℂ) •
    ((symmetricPower (k+1)).orthogonalProjection.comp
      ((completePrepend k h).comp (symmetricPower k).subtypeL))

/-- Actual degree annihilation is the Hilbert adjoint of degree creation;
the vacuum annihilator is zero on the graded finite-particle core. -/
def annihilateDegree (k : ℕ) (h : OneParticle) : symmetricPower (k+1) →L[ℂ] symmetricPower k :=
  (createDegree k h).adjoint

theorem create_degree_symTensor (k : ℕ) (h : OneParticle) (f : Fin k → OneParticle) :
    (createDegree k h ⟨symTensor k f,symTensor_mem k f⟩ :
      UniformSpace.Completion (Power (k+1))) =
      (Real.sqrt (k+1:ℝ):ℂ) • symTensor (k+1) (Fin.cons h f) := by
  change (Real.sqrt (k+1:ℝ):ℂ) •
    (symmetricPower (k+1)).starProjection (completePrepend k h (symTensor k f)) = _
  rw [project_prepend_symTensor]




def wordPerm {k : ℕ} (a b : Fin k → ι)
    (h : ∀ r,colorCount a r=colorCount b r) : Equiv.Perm (Fin k) :=
  Equiv.ofFiberEquiv (fun r => Fintype.equivOfCardEq
    ((color_count_eq_card b r).symm.trans ((h r).symm.trans (color_count_eq_card a r))))

theorem word_perm_map {k : ℕ} (a b : Fin k → ι)
    (h : ∀ r,colorCount a r=colorCount b r) (i : Fin k) : a (wordPerm a b h i)=b i :=
  Equiv.ofFiberEquiv_map _ i

theorem normalized_word_eq_of_counts (q : ι → OneParticle) (k : ℕ)
    (a b : Fin k → ι) (h : ∀ r,colorCount a r=colorCount b r) :
    normalizedWord q k a = normalizedWord q k b := by
  have hs : stabilizerCard a=stabilizerCard b := by
    simp (config := {congrConsts := false}) only [stabilizer_card_colors,h]
  have ht : symTensor k (fun i => q (a i)) = symTensor k (fun i => q (b i)) := by
    have he := symTensor_permuted k (fun i => q (a i)) (wordPerm a b h)
    simpa (config := {congrConsts := false}) only [word_perm_map] using he.symm
  simp (config := {congrConsts := false}) [normalizedWord,normalization,hs,ht]

theorem normalization_eq_of_counts {k : ℕ} (a b : Fin k → ι)
    (h : ∀ r,colorCount a r=colorCount b r) : normalization a = normalization b := by
  have hs : stabilizerCard a=stabilizerCard b := by
    simp (config := {congrConsts := false}) only [stabilizer_card_colors,h]
  simp (config := {congrConsts := false}) [normalization,hs]

theorem fock_word_eq_of_counts (q : ι → OneParticle) (k : ℕ)
    (a b : Fin k → ι) (h : ∀ r,colorCount a r=colorCount b r) :
    fockWord q k a = fockWord q k b := by
  unfold fockWord
  congr 1
  exact Subtype.ext (normalized_word_eq_of_counts q k a b h)

theorem color_count_cons {k : ℕ} (a : Fin k → ι) (r c : ι) :
    colorCount (Fin.cons r a) c = (if r=c then 1 else 0)+colorCount a c := by
  unfold colorCount
  rw [Fin.sum_univ_succ]
  simp (config := {congrConsts := false}) only [Fin.cons_zero,Fin.cons_succ]

theorem stabilizer_cons {k : ℕ} (a : Fin k → ι) (r : ι) :
    stabilizerCard (Fin.cons r a) = (colorCount a r+1)*stabilizerCard a := by
  classical
  rw [stabilizer_card_colors,stabilizer_card_colors]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  have he : (∏ c ∈ Finset.univ.erase r,(colorCount (Fin.cons r a) c).factorial) =
      ∏ c ∈ Finset.univ.erase r,(colorCount a c).factorial := by
    apply Finset.prod_congr rfl
    intro c hc
    have hn : r≠c := Ne.symm (Finset.ne_of_mem_erase hc)
    simp (config := {congrConsts := false}) only [color_count_cons,if_neg hn,zero_add]
  rw [he,color_count_cons,if_pos rfl,Nat.one_add,Nat.factorial_succ]
  ring

theorem normalization_real_sq {k : ℕ} (a : Fin k → ι) :
    normalization a ^ 2 = (k.factorial:ℝ)/(stabilizerCard a:ℝ) :=
  Real.sq_sqrt (by positivity)

theorem normalization_ladder {k : ℕ} (a : Fin k → ι) (r : ι) :
    Real.sqrt (k+1:ℝ)*normalization a =
      Real.sqrt (colorCount a r+1:ℝ)*normalization (Fin.cons r a) := by
  have ha : (stabilizerCard a:ℝ) ≠ 0 := by exact_mod_cast (stabilizer_card_positive a).ne'
  have hr : (colorCount a r+1:ℝ) ≠ 0 := by positivity
  apply (sq_eq_sq₀ (by unfold normalization; positivity) (by unfold normalization; positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    normalization_real_sq,normalization_real_sq,stabilizer_cons,Nat.factorial_succ]
  push_cast
  field_simp [ha,hr]
  <;> ring

theorem create_degree_normalized_word (q : ι → OneParticle) (k : ℕ)
    (a : Fin k → ι) (r : ι) :
    (createDegree k (q r) ⟨normalizedWord q k a,normalized_word_mem q k a⟩ :
      UniformSpace.Completion (Power (k+1))) =
      (Real.sqrt (colorCount a r+1:ℝ):ℂ) • normalizedWord q (k+1) (Fin.cons r a) := by
  have hv : (⟨normalizedWord q k a,normalized_word_mem q k a⟩ : symmetricPower k) =
      (normalization a:ℂ) • ⟨symTensor k (fun i => q (a i)),symTensor_mem k _⟩ := by
    apply Subtype.ext
    rfl
  rw [hv,map_smul]
  change (normalization a:ℂ) •
    (createDegree k (q r) ⟨symTensor k (fun i => q (a i)),symTensor_mem k _⟩ :
      UniformSpace.Completion (Power (k+1))) = _
  rw [create_degree_symTensor]
  have he : (Fin.cons (q r) (fun i => q (a i))) = fun i => q ((Fin.cons r a : Fin (k+1) → ι) i) := by
    funext i
    refine Fin.cases rfl (fun _ => rfl) i
  rw [he,normalizedWord,smul_smul,smul_smul]
  congr 1
  have hc := congrArg (fun z : ℝ => (z:ℂ)) (normalization_ladder a r)
  push_cast at hc
  simpa (config := {congrConsts := false}) [mul_comm] using hc



/- Source chunk: SourceModeSymmetricDeletion.lean -/

/-! Actual contraction/deletion in completed source tensors, before modal
specialization. SOURCE ONLY / UNCOMPILED. -/
def deleteEntry {E : Type*} {k : ℕ} (f : Fin (k+1) → E) (j : Fin (k+1)) : Fin k → E :=
  fun i => f (Equiv.swap 0 j i.succ)

theorem prepend_adjoint_pure (k : ℕ) (h : OneParticle) (f : Fin (k+1) → OneParticle) :
    (completePrepend k h).adjoint (completePure (k+1) f) =
      inner ℂ h (f 0) • completePure k (fun i => f i.succ) := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [completePrepend,ContinuousLinearMap.completion_apply_coe]
    change inner ℂ (↑(prependContinuous k h x) : UniformSpace.Completion (Power (k+1)))
      (↑(pure (k+1) f) : UniformSpace.Completion (Power (k+1))) = _
    rw [UniformSpace.Completion.inner_coe]
    change inner ℂ (h ⊗ₜ[ℂ] x) (f 0 ⊗ₜ[ℂ] pure k (fun i => f i.succ)) = _
    rw [TensorProduct.inner_tmul,inner_smul_right,completePure,UniformSpace.Completion.inner_coe]

theorem sum_completePure (k : ℕ) (f : Fin k → OneParticle) :
    (∑ σ : Equiv.Perm (Fin k), completePure k (fun i => f (σ i))) =
      (k.factorial:ℂ) • symTensor k f := by
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp (config := {congrConsts := false}) [symTensor,smul_smul,hk]

/-- Exact actual tensor contraction of the permutation average. This finite
deletion formula pays absence of leakage into orthogonal particle modes. -/
theorem prepend_adjoint_symTensor (k : ℕ) (h : OneParticle) (f : Fin (k+1) → OneParticle) :
    (completePrepend k h).adjoint (symTensor (k+1) f) =
      (1/(k+1:ℂ)) • ∑ j : Fin (k+1),
        inner ℂ h (f j) • symTensor k (deleteEntry f j) := by
  rw [symTensor,map_smul,map_sum]
  simp_rw [prepend_adjoint_pure]
  have he :
      (∑ p : Fin (k+1) × Equiv.Perm (Fin k),
        inner ℂ h (f p.1) • completePure k (fun i => deleteEntry f p.1 (p.2 i))) =
      ∑ σ : Equiv.Perm (Fin (k+1)),
        inner ℂ h (f (σ 0)) • completePure k (fun i => f (σ i.succ)) := by
    apply Fintype.sum_equiv Equiv.Perm.decomposeFin.symm _ _
    rintro ⟨j,τ⟩
    simp (config := {congrConsts := false}) [deleteEntry,
      Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.decomposeFin_symm_apply_succ]
  rw [← he,Fintype.sum_prod_type]
  simp_rw [← Finset.smul_sum,sum_completePure,smul_smul]
  simp (config := {congrConsts := false}) only [Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : (k+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hk,hk1]
  <;> ring

theorem prepend_adjoint_symTensor_mem (k : ℕ) (h : OneParticle)
    (f : Fin (k+1) → OneParticle) :
    (completePrepend k h).adjoint (symTensor (k+1) f) ∈ symmetricPower k := by
  rw [prepend_adjoint_symTensor]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  exact (symmetricPower k).smul_mem _ (symTensor_mem k _)

theorem annihilate_degree_as_contraction (k : ℕ) (h : OneParticle)
    (f : Fin (k+1) → OneParticle) :
    (annihilateDegree k h ⟨symTensor (k+1) f,symTensor_mem (k+1) f⟩ :
      UniformSpace.Completion (Power k)) =
      (Real.sqrt (k+1:ℝ):ℂ) • (completePrepend k h).adjoint (symTensor (k+1) f) := by
  have hv := prepend_adjoint_symTensor_mem k h f
  change ((createDegree k h).adjoint
      ⟨symTensor (k+1) f,symTensor_mem (k+1) f⟩ : UniformSpace.Completion (Power k)) = _
  simp (config := {congrConsts := false}) only [createDegree,map_smulₛₗ,
    ContinuousLinearMap.adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjection,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,starRingEnd_apply,Complex.conj_ofReal]
  have hs : star (Real.sqrt (k+1:ℝ):ℂ)=(Real.sqrt (k+1:ℝ):ℂ) :=
    Complex.conj_ofReal _
  change star (Real.sqrt (k+1:ℝ):ℂ) •
    ((symmetricPower k).orthogonalProjection
      ((completePrepend k h).adjoint (symTensor (k+1) f)) :
      UniformSpace.Completion (Power k)) = _
  rw [hs,Submodule.orthogonalProjection_mem_subspace_eq_self
    ⟨(completePrepend k h).adjoint (symTensor (k+1) f),hv⟩]

theorem color_count_delete {k : ℕ} (a : Fin (k+1) → ι) (j : Fin (k+1)) (r : ι) :
    colorCount a r = (if a j=r then 1 else 0)+colorCount (deleteEntry a j) r := by
  have hf : Fin.cons (a j) (deleteEntry a j) = fun i => a (Equiv.swap 0 j i) := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp (config := {congrConsts := false})
  have hc := color_count_permuted a r (Equiv.swap 0 j)
  rw [← hf,color_count_cons] at hc
  exact hc.symm

theorem deleted_words_same_counts {k : ℕ} (a : Fin (k+1) → ι)
    (i j : Fin (k+1)) (h : a i=a j) (r : ι) :
    colorCount (deleteEntry a i) r = colorCount (deleteEntry a j) r := by
  have hi := color_count_delete a i r
  have hj := color_count_delete a j r
  rw [h] at hi
  omega

theorem sym_word_eq_of_counts (q : ι → OneParticle) (k : ℕ)
    (a b : Fin k → ι) (h : ∀ r,colorCount a r=colorCount b r) :
    symTensor k (fun i => q (a i)) = symTensor k (fun i => q (b i)) := by
  have he := symTensor_permuted k (fun i => q (a i)) (wordPerm a b h)
  simpa (config := {congrConsts := false}) only [word_perm_map] using he.symm

/-- Exact no-leakage contraction on arbitrary binary words, before any
normalization. Every deleted term is the same actual symmetric tensor. -/
theorem mode_contraction_sym_word (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → ι) (r : ι)
    (j : Fin (k+1)) (hj : a j=r) :
    (completePrepend k (q r)).adjoint (symTensor (k+1) (fun i => q (a i))) =
      ((colorCount a r:ℂ)/(k+1:ℂ)) • symTensor k (fun i => q (deleteEntry a j i)) := by
  rw [prepend_adjoint_symTensor]
  have hs : (∑ i : Fin (k+1),
      inner ℂ (q r) (q (a i)) •
        symTensor k (deleteEntry (fun x => q (a x)) i)) =
      (colorCount a r:ℂ) • symTensor k (fun i => q (deleteEntry a j i)) := by
    calc
      _ = ∑ i : Fin (k+1), (if a i=r then (1:ℂ) else 0) •
          symTensor k (fun x => q (deleteEntry a j x)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : a i=r
        · have he := sym_word_eq_of_counts q k (deleteEntry a i) (deleteEntry a j)
            (deleted_words_same_counts a i j (hi.trans hj.symm))
          have hi' : inner ℂ (q r) (q (a i)) = 1 := by
            rw [orthonormal_iff_ite.mp hq,if_pos hi.symm]
          simp (config := {congrConsts := false}) only [hi',if_pos hi,one_smul]
          exact he
        · simp (config := {congrConsts := false}) [orthonormal_iff_ite.mp hq,hi,Ne.symm hi]
      _ = _ := by
        rw [← Finset.sum_smul]
        congr 1
        exact_mod_cast (show (∑ i : Fin (k+1), if a i=r then (1:ℕ) else 0)=colorCount a r from rfl)
  rw [hs,smul_smul]
  congr 1
  ring

theorem mode_contraction_zero (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → ι) (r : ι) (hz : colorCount a r=0) :
    (completePrepend k (q r)).adjoint (symTensor (k+1) (fun i => q (a i))) = 0 := by
  have hn : ∀ j,a j≠r := by
    intro j hj
    have hc := color_count_delete a j r
    rw [hz,if_pos hj] at hc
    omega
  rw [prepend_adjoint_symTensor]
  simp (config := {congrConsts := false}) [orthonormal_iff_ite.mp hq,hn,Ne.symm]

theorem normalization_delete {k : ℕ} (a : Fin (k+1) → ι) (r : ι)
    (j : Fin (k+1)) (hj : a j=r) :
    Real.sqrt (k+1:ℝ)*normalization (deleteEntry a j) =
      Real.sqrt (colorCount a r:ℝ)*normalization a := by
  have hc : colorCount (deleteEntry a j) r+1=colorCount a r := by
    have hd := color_count_delete a j r
    simp (config := {congrConsts := false}) [hj] at hd
    omega
  have heq : ∀ c,colorCount (Fin.cons r (deleteEntry a j)) c=colorCount a c := by
    intro c
    rw [color_count_cons,← hj,← color_count_delete a j c]
  have he := normalization_ladder (deleteEntry a j) r
  have hcr : (colorCount (deleteEntry a j) r:ℝ)+1=(colorCount a r:ℝ) := by
    exact_mod_cast hc
  rw [hcr,normalization_eq_of_counts _ _ heq] at he
  exact he

theorem annihilation_scalar {k : ℕ} (a : Fin (k+1) → ι) (r : ι)
    (j : Fin (k+1)) (hj : a j=r) :
    normalization a*Real.sqrt (k+1:ℝ)*((colorCount a r:ℝ)/(k+1:ℝ)) =
      Real.sqrt (colorCount a r:ℝ)*normalization (deleteEntry a j) := by
  have he := normalization_delete a r j hj
  have hk : (k+1:ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (k+1:ℝ)^2=(k+1:ℝ) := Real.sq_sqrt (by positivity)
  have hn : Real.sqrt (colorCount a r:ℝ)^2=(colorCount a r:ℝ) := Real.sq_sqrt (by positivity)
  rw [← mul_div_assoc]
  apply (div_eq_iff hk).mpr
  calc
    _ = (normalization a*Real.sqrt (k+1:ℝ))*Real.sqrt (colorCount a r:ℝ)^2 := by rw [hn]
    _ = (Real.sqrt (colorCount a r:ℝ)*normalization a)*
        (Real.sqrt (colorCount a r:ℝ)*Real.sqrt (k+1:ℝ)) := by ring
    _ = (Real.sqrt (k+1:ℝ)*normalization (deleteEntry a j))*
        (Real.sqrt (colorCount a r:ℝ)*Real.sqrt (k+1:ℝ)) := by rw [he]
    _ = Real.sqrt (colorCount a r:ℝ)*normalization (deleteEntry a j)*
        Real.sqrt (k+1:ℝ)^2 := by ring
    _ = _ := by rw [hs]

theorem annihilate_degree_normalized_word (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → ι) (r : ι) (j : Fin (k+1)) (hj : a j=r) :
    (annihilateDegree k (q r) ⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩ :
      UniformSpace.Completion (Power k)) =
      (Real.sqrt (colorCount a r:ℝ):ℂ) • normalizedWord q k (deleteEntry a j) := by
  have hv : (⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩ : symmetricPower (k+1)) =
      (normalization a:ℂ) •
        ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ := by
    apply Subtype.ext
    rfl
  rw [hv,map_smul]
  change (normalization a:ℂ) •
    (annihilateDegree k (q r) ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ :
      UniformSpace.Completion (Power k)) = _
  rw [annihilate_degree_as_contraction,mode_contraction_sym_word q hq k a r j hj,
    normalizedWord,smul_smul,smul_smul,smul_smul]
  congr 1
  have hh := congrArg (fun z : ℝ => (z:ℂ)) (annihilation_scalar a r j hj)
  push_cast at hh ⊢
  exact hh

theorem annihilate_degree_normalized_zero (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → ι) (r : ι) (hz : colorCount a r=0) :
    annihilateDegree k (q r) ⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩ = 0 := by
  apply Subtype.ext
  have hv : (⟨normalizedWord q (k+1) a,normalized_word_mem q (k+1) a⟩ : symmetricPower (k+1)) =
      (normalization a:ℂ) •
        ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ := by
    apply Subtype.ext
    rfl
  rw [hv,map_smul]
  change (normalization a:ℂ) •
    (annihilateDegree k (q r) ⟨symTensor (k+1) (fun i => q (a i)),symTensor_mem (k+1) _⟩ :
      UniformSpace.Completion (Power k)) = 0
  rw [annihilate_degree_as_contraction,mode_contraction_zero q hq k a r hz]
  simp (config := {congrConsts := false})



abbrev FiniteFock := Π₀ k : ℕ,symmetricPower k
instance finiteReal : Module ℝ FiniteFock :=
  DFinsupp.module (γ := ℝ) (β := fun k : ℕ => symmetricPower k)
def finiteEmbedding : FiniteFock →ₗ[ℂ] SymmetricFock :=
  DFinsupp.lsum ℂ (fun k => lp.lsingle (𝕜 := ℂ) (E := fun k : ℕ => symmetricPower k) 2 k)
def createFinite (h : OneParticle) : FiniteFock →ₗ[ℂ] FiniteFock :=
  DFinsupp.lsum ℂ (fun k => (DFinsupp.lsingle (k+1)).comp (createDegree k h).toLinearMap)
def lowerDegree (h : OneParticle) : (k : ℕ) → symmetricPower k →ₗ[ℂ] FiniteFock :=
  @Nat.rec (fun k => symmetricPower k →ₗ[ℂ] FiniteFock) 0
    (fun k _ => (DFinsupp.lsingle k).comp (annihilateDegree k h).toLinearMap)
def annihilateFinite (h : OneParticle) : FiniteFock →ₗ[ℂ] FiniteFock :=
  DFinsupp.lsum ℂ (lowerDegree h)

def finiteWord (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι) : FiniteFock :=
  DFinsupp.single k ⟨normalizedWord q k a,normalized_word_mem q k a⟩
theorem finite_word_cast (q : ι → OneParticle) {k l : ℕ} (h : k=l)
    (a : Fin k → ι) : finiteWord q l (castWord h a)=finiteWord q k a := by
  cases h
  rfl
theorem finite_word_eq_of_counts (q : ι → OneParticle) (k : ℕ)
    (a b : Fin k → ι) (h : ∀ r,colorCount a r=colorCount b r) :
    finiteWord q k a=finiteWord q k b := by
  unfold finiteWord
  congr 1
  exact Subtype.ext (normalized_word_eq_of_counts q k a b h)

theorem finite_word_embedding (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι) :
    finiteEmbedding (finiteWord q k a)=fockWord q k a := by
  simp (config := {congrConsts := false}) [finiteEmbedding,finiteWord,fockWord,DFinsupp.lsum_single]

theorem create_finite_word (q : ι → OneParticle) (k : ℕ)
    (a : Fin k → ι) (r : ι) :
    createFinite (q r) (finiteWord q k a)=
      (Real.sqrt (colorCount a r+1:ℝ):ℂ) • finiteWord q (k+1) (Fin.cons r a) := by
  simp (config := {congrConsts := false}) only [createFinite,finiteWord,
    DFinsupp.lsum_single,LinearMap.comp_apply,DFinsupp.lsingle_apply]
  rw [← DFinsupp.single_smul]
  congr 1
  exact Subtype.ext (create_degree_normalized_word q k a r)

theorem annihilate_finite_word (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → ι) (r : ι) (j : Fin (k+1)) (hj : a j=r) :
    annihilateFinite (q r) (finiteWord q (k+1) a)=
      (Real.sqrt (colorCount a r:ℝ):ℂ) • finiteWord q k (deleteEntry a j) := by
  simp (config := {congrConsts := false}) only [annihilateFinite,lowerDegree,finiteWord,
    DFinsupp.lsum_single,LinearMap.comp_apply,DFinsupp.lsingle_apply]
  rw [← DFinsupp.single_smul]
  congr 1
  exact Subtype.ext (annihilate_degree_normalized_word q hq k a r j hj)

theorem annihilate_finite_word_zero (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (k : ℕ) (a : Fin (k+1) → ι) (r : ι) (hz : colorCount a r=0) :
    annihilateFinite (q r) (finiteWord q (k+1) a)=0 := by
  simp (config := {congrConsts := false}) [annihilateFinite,lowerDegree,finiteWord,
    DFinsupp.lsum_single,annihilate_degree_normalized_zero q hq k a r hz]

theorem color_count_positive_exists {k : ℕ} (a : Fin k → ι) (r : ι)
    (h : 0 < colorCount a r) : ∃ j,a j=r := by
  by_contra hn
  have he : ∀ j,a j≠r := by simpa (config := {congrConsts := false}) using hn
  have hz : colorCount a r=0 := by simp (config := {congrConsts := false}) [colorCount,he]
  omega


open ActualGaussianCore

/-- An actual enumeration of labelled particle slots, not occupation kets. -/
def slotEquiv (p : Occ ι) : (Σ i : ι,Fin (p i)) ≃ Fin (weight ι p) :=
  Fintype.equivFinOfCardEq (by simp (config := {congrConsts := false}) only [Fintype.card_sigma,Fintype.card_fin,weight])
def occupationWord (p : Occ ι) : Fin (weight ι p) → ι :=
  fun x => ((slotEquiv p).symm x).1

theorem occupation_word_count (p : Occ ι) (i : ι) :
    colorCount (occupationWord p) i=p i := by
  calc
    _ = ∑ x : (Σ j : ι,Fin (p j)),if x.1=i then 1 else 0 := by
      unfold colorCount occupationWord
      exact Fintype.sum_equiv (slotEquiv p).symm _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp (config := {congrConsts := false}) only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp (config := {congrConsts := false}) [mul_ite,eq_comm]

def finiteOccupation (q : ι → OneParticle) (p : Occ ι) : FiniteFock :=
  finiteWord q (weight ι p) (occupationWord p)
def occupationFock (q : ι → OneParticle) (p : Occ ι) : SymmetricFock :=
  fockWord q (weight ι p) (occupationWord p)

theorem finite_occupation_embedding (q : ι → OneParticle) (p : Occ ι) :
    finiteEmbedding (finiteOccupation q p)=occupationFock q p :=
  finite_word_embedding q _ _

/-- Identification is earned by actual word multiplicities. -/
theorem finite_word_eq_occupation (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι)
    (p : Occ ι) (hd : k=weight ι p) (hc : ∀ i,colorCount a i=p i) :
    finiteWord q k a=finiteOccupation q p := by
  subst k
  apply finite_word_eq_of_counts
  intro i
  rw [occupation_word_count,hc]

private theorem canonical_unit_apply (i j : ι) :
    ActualGaussianCore.unit ι i j = if i=j then 1 else 0 := by
  change (Pi.single i (1 : ℕ) : ι → ℕ) j = _
  simp (config := {congrConsts := false}) [Pi.single_apply,eq_comm]

theorem create_finite_occupation (q : ι → OneParticle) (p : Occ ι) (i : ι) :
    createFinite (q i) (finiteOccupation q p)=
      root (p i+1) • finiteOccupation q (p+unit ι i) := by
  rw [finiteOccupation,create_finite_word,occupation_word_count]
  have hr : (Real.sqrt ((p i : ℝ)+1) : ℂ)=root (p i+1) := by
    change (Real.sqrt ((p i : ℝ)+1) : ℂ)=(Real.sqrt ((p i+1 : ℕ) : ℝ) : ℂ)
    rw [Nat.cast_add,Nat.cast_one]
  rw [hr]
  congr 1
  apply finite_word_eq_occupation
  · exact (weight_add_unit ι p i).symm
  · intro j
    simp (config := {congrConsts := false}) [color_count_cons,occupation_word_count,canonical_unit_apply,Pi.add_apply,eq_comm,Nat.add_comm]

private theorem sum_sub_unit (p : Occ ι) (i : ι) (hi : p i≠0) :
    weight ι (p-unit ι i)+1=weight ι p := by
  have he := weight_add_unit ι (p-unit ι i) i
  rw [sub_unit_add_unit ι p i hi] at he
  exact he.symm

private theorem sub_unit_coordinate (p : Occ ι) (i j : ι) :
    (p-unit ι i) j=p j-(if i=j then 1 else 0) := by
  simp (config := {congrConsts := false}) [canonical_unit_apply,Pi.sub_apply]

private theorem annihilate_finite_word_any_zero (q : ι → OneParticle)
    (hq : Orthonormal ℂ q) : ∀ (k : ℕ) (a : Fin k → ι) (i : ι),
    colorCount a i=0 → annihilateFinite (q i) (finiteWord q k a)=0 := by
  intro k
  cases k with
  | zero =>
    intro a i hz
    simp (config := {congrConsts := false}) only [finiteWord,annihilateFinite,lowerDegree,
      DFinsupp.lsum_single,LinearMap.zero_apply]
    rfl
  | succ k =>
    intro a i hz
    exact annihilate_finite_word_zero q hq k a i hz

theorem annihilate_finite_occupation (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (p : Occ ι) (i : ι) :
    annihilateFinite (q i) (finiteOccupation q p)=
      root (p i) • finiteOccupation q (p-unit ι i) := by
  by_cases hi : p i=0
  · have hz : root (p i)=0 := by change (Real.sqrt (p i:ℝ):ℂ)=0; simp (config := {congrConsts := false}) [hi]
    calc
      _ = 0 := annihilate_finite_word_any_zero q hq (weight ι p) (occupationWord p) i
        ((occupation_word_count p i).trans hi)
      _ = (0 : ℂ) • finiteOccupation q (p-unit ι i) := (zero_smul ℂ (finiteOccupation q (p-unit ι i))).symm
      _ = _ := congrArg (fun z : ℂ => z • finiteOccupation q (p-unit ι i)) hz.symm
  · have hw : weight ι p≠0 := by
      intro hw
      have hp := (weight_zero_iff ι p).mp hw
      exact hi (by rw [hp]; rfl)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hw
    have he : ∃ j : Fin (k+1),occupationWord p (Fin.cast hk.symm j)=i := by
      apply color_count_positive_exists
      have hc : colorCount (fun j : Fin (k+1) => occupationWord p (Fin.cast hk.symm j)) i=p i := by
        have hx := cast_word_count hk (occupationWord p) i
        simpa (config := {congrConsts := false}) only [castWord] using hx.trans (occupation_word_count p i)
      rw [hc]
      exact Nat.pos_of_ne_zero hi
    obtain ⟨j,hj⟩ := he
    let a : Fin (k+1) → ι := castWord hk (occupationWord p)
    have ha : finiteOccupation q p=finiteWord q (k+1) a :=
      (finite_word_cast q hk (occupationWord p)).symm
    have hc : ∀ r,colorCount a r=p r := by
      intro r
      exact (cast_word_count hk _ r).trans (occupation_word_count p r)
    rw [ha,annihilate_finite_word q hq k a i j hj,hc]
    congr 1
    apply finite_word_eq_occupation
    · have hs := sum_sub_unit p i hi
      omega
    · intro r
      have hd := color_count_delete a j r
      have haj : a j=i := hj
      rw [hc,haj] at hd
      rw [sub_unit_coordinate]
      omega

theorem occupation_fock_inner (q : ι → OneParticle) (hq : Orthonormal ℂ q)
    (p r : Occ ι) : inner ℂ (occupationFock q p) (occupationFock q r)=
      if p=r then 1 else 0 := by
  by_cases hp : p=r
  · subst r
    rw [if_pos rfl]
    exact (fock_word_same_inner q _ _ _).trans (normalized_word_self q hq _ _)
  · rw [if_neg hp]
    by_cases hd : weight ι p=weight ι r
    · have hj : ∃ j,p j≠r j := by simpa (config := {congrConsts := false}) only [funext_iff,not_forall] using hp
      obtain ⟨j,hj⟩ := hj
      unfold occupationFock
      rw [← fock_word_cast q hd.symm (occupationWord r),fock_word_same_inner]
      apply normalized_word_orthogonal_of_count_ne q hq _ _ _ j
      simpa (config := {congrConsts := false}) [cast_word_count,occupation_word_count] using hj
    · exact fock_word_different_degrees q _ _ _ _ hd

/-- Actual momentum symmetric monomial has the standard factorial normalization. -/
theorem occupation_factorial_formula (q : ι → OneParticle) (p : Occ ι) :
    occupationFock q p = lp.single 2 (weight ι p)
      ⟨(Real.sqrt (((weight ι p).factorial:ℝ)/(∏ i : ι,(p i).factorial:ℕ)):ℂ) •
        symTensor (weight ι p) (fun j => q (occupationWord p j)),
        (symmetricPower _).smul_mem _ (symTensor_mem _ _)⟩ := by
  simp (config := {congrConsts := false}) only [occupationFock,fockWord,normalizedWord,normalization,
    stabilizer_card_colors,occupation_word_count]

instance chargedTensorNormed : NormedSpace ℂ (SymmetricFock ⊗[ℂ] SymmetricFock) :=
  (TensorProduct.instInnerProductSpace (𝕜:=ℂ) (E:=SymmetricFock)
    (F:=SymmetricFock)).toNormedSpace
abbrev ChargedFock := UniformSpace.Completion (SymmetricFock ⊗[ℂ] SymmetricFock)
abbrev JointFinite := FiniteFock ⊗[ℂ] FiniteFock

/-- Both species are genuine symmetric tensor Fock spaces before occupation is used. -/
def jointEmbedding : JointFinite →ₗ[ℂ] ChargedFock :=
  (UniformSpace.Completion.toComplₗᵢ :
    (SymmetricFock ⊗[ℂ] SymmetricFock) →ₗᵢ[ℂ] ChargedFock).toLinearMap.comp
      (TensorProduct.map finiteEmbedding finiteEmbedding)
def jointOccupation (e h : ι → OneParticle) (p : Occ ι × Occ ι) : JointFinite :=
  finiteOccupation e p.1 ⊗ₜ[ℂ] finiteOccupation h p.2
def physicalBasis (e h : ι → OneParticle) (p : Occ ι × Occ ι) : ChargedFock :=
  (occupationFock e p.1 ⊗ₜ[ℂ] occupationFock h p.2 :
    SymmetricFock ⊗[ℂ] SymmetricFock)

theorem joint_occupation_embedding (e h : ι → OneParticle) (p : Occ ι × Occ ι) :
    jointEmbedding (jointOccupation e h p)=physicalBasis e h p := by
  simp (config := {congrConsts := false}) only [jointEmbedding,jointOccupation,physicalBasis,LinearMap.comp_apply,
    TensorProduct.map_tmul,finite_occupation_embedding]
  rfl

theorem physical_basis_inner (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (p r : Occ ι × Occ ι) :
    inner ℂ (physicalBasis e h p) (physicalBasis e h r)=if p=r then 1 else 0 := by
  calc
    _ = inner ℂ (occupationFock e p.1 ⊗ₜ[ℂ] occupationFock h p.2 : SymmetricFock ⊗[ℂ] SymmetricFock)
        (occupationFock e r.1 ⊗ₜ[ℂ] occupationFock h r.2) :=
      UniformSpace.Completion.inner_coe (𝕜 := ℂ)
        (E := SymmetricFock ⊗[ℂ] SymmetricFock)
        (occupationFock e p.1 ⊗ₜ[ℂ] occupationFock h p.2)
        (occupationFock e r.1 ⊗ₜ[ℂ] occupationFock h r.2)
    _ = inner ℂ (occupationFock e p.1) (occupationFock e r.1) *
        inner ℂ (occupationFock h p.2) (occupationFock h r.2) :=
      TensorProduct.inner_tmul ℂ (occupationFock e p.1) (occupationFock e r.1)
        (occupationFock h p.2) (occupationFock h r.2)
    _ = _ := by
      rw [occupation_fock_inner e he,occupation_fock_inner h hh]
      by_cases hp : p.1=r.1 <;> by_cases hr : p.2=r.2 <;>
        simp (config := {congrConsts := false}) [hp,hr,Prod.ext_iff]

theorem physical_basis_orthonormal (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) : Orthonormal ℂ (physicalBasis e h) := by
  rw [orthonormal_iff_ite]
  exact physical_basis_inner e h he hh

/-- Full occupation Hilbert -> genuine two-species momentum symmetric Fock.
No cap; a genuine isometry into the ambient physical Fock, onto its modal sector. -/
def W (e h : ι → OneParticle) (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) :
    Hilbert ι →ₗᵢ[ℂ] ChargedFock :=
  OrthogonalFamily.linearIsometry (𝕜 := ℂ) (E := ChargedFock)
    (G := fun _ : Occ ι × Occ ι => ℂ)
    (physical_basis_orthonormal e h he hh).orthogonalFamily

theorem W_single (e h : ι → OneParticle) (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h)
    (p : Occ ι × Occ ι) (z : ℂ) : W e h he hh (lp.single 2 p z)=z • physicalBasis e h p := by
  simp (config := {congrConsts := false}) [W,OrthogonalFamily.linearIsometry_apply_single,LinearIsometry.toSpanSingleton_apply]

def physicalCore (e h : ι → OneParticle) : JointCore ι →ₗ[ℂ] JointFinite :=
  Finsupp.linearCombination ℂ (jointOccupation e h)

theorem physical_core_single (e h : ι → OneParticle) (p : Occ ι × Occ ι) (z : ℂ) :
    physicalCore e h (Finsupp.single p z)=z • jointOccupation e h p := by
  simp (config := {congrConsts := false}) [physicalCore]

theorem W_core (e h : ι → OneParticle) (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h)
    (x : JointCore ι) : W e h he hh (inclusion ι x)=jointEmbedding (physicalCore e h x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp (config := {congrConsts := false})
  | add x y hx hy => simp (config := {congrConsts := false}) only [map_add,hx,hy]
  | single p z =>
    have hin : inclusion ι (Finsupp.single p z)=lp.single 2 p z := by
      apply lp.ext
      funext q
      simp (config := {congrConsts := false}) only [inclusion_apply,lp.single_apply,Finsupp.single_apply,Pi.single_apply,eq_comm]
    calc
      _ = W e h he hh (lp.single 2 p z) := congrArg (W e h he hh) hin
      _ = z • physicalBasis e h p := W_single e h he hh p z
      _ = jointEmbedding (z • jointOccupation e h p) := by
        exact ((map_smul jointEmbedding z (jointOccupation e h p)).trans
          (congrArg (fun v => z • v) (joint_occupation_embedding e h p))).symm
      _ = _ := congrArg jointEmbedding (physical_core_single e h p z).symm

/-- Joint finite-particle ladders are literal tensor maps of physical insertion/
adjoint contraction, independently of every occupation operator. -/
def createA (e : OneParticle) : JointFinite →ₗ[ℂ] JointFinite :=
  TensorProduct.map (createFinite e) LinearMap.id
def createB (h : OneParticle) : JointFinite →ₗ[ℂ] JointFinite :=
  TensorProduct.map LinearMap.id (createFinite h)
def annihilateA (e : OneParticle) : JointFinite →ₗ[ℂ] JointFinite :=
  TensorProduct.map (annihilateFinite e) LinearMap.id
def annihilateB (h : OneParticle) : JointFinite →ₗ[ℂ] JointFinite :=
  TensorProduct.map LinearMap.id (annihilateFinite h)

theorem createA_joint_occupation (e h : ι → OneParticle) (p : Occ ι × Occ ι) (i : ι) :
    createA (e i) (jointOccupation e h p)=
      root (p.1 i+1) • jointOccupation e h (p.1+unit ι i,p.2) := by
  simp (config := {congrConsts := false}) only [createA,jointOccupation,TensorProduct.map_tmul,LinearMap.id_apply,
    create_finite_occupation,TensorProduct.smul_tmul']
theorem createB_joint_occupation (e h : ι → OneParticle) (p : Occ ι × Occ ι) (i : ι) :
    createB (h i) (jointOccupation e h p)=
      root (p.2 i+1) • jointOccupation e h (p.1,p.2+unit ι i) := by
  simp (config := {congrConsts := false}) only [createB,jointOccupation,TensorProduct.map_tmul,LinearMap.id_apply,
    create_finite_occupation,TensorProduct.tmul_smul]
theorem annihilateA_joint_occupation (e h : ι → OneParticle) (he : Orthonormal ℂ e)
    (p : Occ ι × Occ ι) (i : ι) :
    annihilateA (e i) (jointOccupation e h p)=
      root (p.1 i) • jointOccupation e h (p.1-unit ι i,p.2) := by
  simp (config := {congrConsts := false}) only [annihilateA,jointOccupation,TensorProduct.map_tmul,LinearMap.id_apply,
    annihilate_finite_occupation e he,TensorProduct.smul_tmul']
theorem annihilateB_joint_occupation (e h : ι → OneParticle) (hh : Orthonormal ℂ h)
    (p : Occ ι × Occ ι) (i : ι) :
    annihilateB (h i) (jointOccupation e h p)=
      root (p.2 i) • jointOccupation e h (p.1,p.2-unit ι i) := by
  simp (config := {congrConsts := false}) only [annihilateB,jointOccupation,TensorProduct.map_tmul,LinearMap.id_apply,
    annihilate_finite_occupation h hh,TensorProduct.tmul_smul]

private theorem physical_core_scaled_single (e h : ι → OneParticle)
    (p : Occ ι × Occ ι) (z r : ℂ) :
    physicalCore e h (z • (r • Finsupp.single p 1)) = z • (r • jointOccupation e h p) := by
  exact (map_smul (physicalCore e h) z _).trans
    (congrArg (fun v => z • v) ((map_smul (physicalCore e h) r _).trans
      (congrArg (fun v => r • v)
        ((physical_core_single e h p 1).trans (one_smul ℂ _)))))

/-- Four all-core identities; all natural boundary terms were proved above. -/
theorem createA_core_intertwining (e h : ι → OneParticle) (i : ι) (x : JointCore ι) :
    physicalCore e h (ActualQuadraticCore.raising ι true i x)=
      createA (e i) (physicalCore e h x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp (config := {congrConsts := false})
  | add x y hx hy => simp (config := {congrConsts := false}) only [map_add,hx,hy]
  | single p z =>
    have hstep : ActualQuadraticCore.raising ι true i (Finsupp.single p z) =
        z • (root (p.1 i+1) • Finsupp.single (p.1+unit ι i,p.2) 1) := by
      simp (config := {congrConsts := false}) only [ActualQuadraticCore.raising,Finsupp.linearCombination_single,ActualQuadraticCore.entry,ActualQuadraticCore.up,Bool.false_eq_true,ite_true,ite_false]
    have hr : (createA (e i)) (physicalCore e h (Finsupp.single p z)) =
        z • (root (p.1 i+1) • jointOccupation e h (p.1+unit ι i,p.2)) :=
      (congrArg (createA (e i)) (physical_core_single e h p z)).trans
        ((map_smul (createA (e i)) z _).trans
          (congrArg (fun v => z • v) (createA_joint_occupation e h p i)))
    exact (congrArg (physicalCore e h) hstep).trans
      ((physical_core_scaled_single e h (p.1+unit ι i,p.2) z (root (p.1 i+1))).trans hr.symm)

theorem createB_core_intertwining (e h : ι → OneParticle) (i : ι) (x : JointCore ι) :
    physicalCore e h (ActualQuadraticCore.raising ι false i x)=
      createB (h i) (physicalCore e h x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp (config := {congrConsts := false})
  | add x y hx hy => simp (config := {congrConsts := false}) only [map_add,hx,hy]
  | single p z =>
    have hstep : ActualQuadraticCore.raising ι false i (Finsupp.single p z) =
        z • (root (p.2 i+1) • Finsupp.single (p.1,p.2+unit ι i) 1) := by
      simp (config := {congrConsts := false}) only [ActualQuadraticCore.raising,Finsupp.linearCombination_single,ActualQuadraticCore.entry,ActualQuadraticCore.up,Bool.false_eq_true,ite_true,ite_false]
    have hr : (createB (h i)) (physicalCore e h (Finsupp.single p z)) =
        z • (root (p.2 i+1) • jointOccupation e h (p.1,p.2+unit ι i)) :=
      (congrArg (createB (h i)) (physical_core_single e h p z)).trans
        ((map_smul (createB (h i)) z _).trans
          (congrArg (fun v => z • v) (createB_joint_occupation e h p i)))
    exact (congrArg (physicalCore e h) hstep).trans
      ((physical_core_scaled_single e h (p.1,p.2+unit ι i) z (root (p.2 i+1))).trans hr.symm)

theorem annihilateA_core_intertwining (e h : ι → OneParticle) (he : Orthonormal ℂ e)
    (i : ι) (x : JointCore ι) :
    physicalCore e h (ActualQuadraticCore.lowering ι true i x)=
      annihilateA (e i) (physicalCore e h x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp (config := {congrConsts := false})
  | add x y hx hy => simp (config := {congrConsts := false}) only [map_add,hx,hy]
  | single p z =>
    have hstep : ActualQuadraticCore.lowering ι true i (Finsupp.single p z) =
        z • (root (p.1 i) • Finsupp.single (p.1-unit ι i,p.2) 1) := by
      simp (config := {congrConsts := false}) only [ActualQuadraticCore.lowering,Finsupp.linearCombination_single,ActualQuadraticCore.entry,ActualQuadraticCore.down,Bool.false_eq_true,ite_true,ite_false]
    have hr : (annihilateA (e i)) (physicalCore e h (Finsupp.single p z)) =
        z • (root (p.1 i) • jointOccupation e h (p.1-unit ι i,p.2)) :=
      (congrArg (annihilateA (e i)) (physical_core_single e h p z)).trans
        ((map_smul (annihilateA (e i)) z _).trans
          (congrArg (fun v => z • v) (annihilateA_joint_occupation e h he p i)))
    exact (congrArg (physicalCore e h) hstep).trans
      ((physical_core_scaled_single e h (p.1-unit ι i,p.2) z (root (p.1 i))).trans hr.symm)

theorem annihilateB_core_intertwining (e h : ι → OneParticle) (hh : Orthonormal ℂ h)
    (i : ι) (x : JointCore ι) :
    physicalCore e h (ActualQuadraticCore.lowering ι false i x)=
      annihilateB (h i) (physicalCore e h x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp (config := {congrConsts := false})
  | add x y hx hy => simp (config := {congrConsts := false}) only [map_add,hx,hy]
  | single p z =>
    have hstep : ActualQuadraticCore.lowering ι false i (Finsupp.single p z) =
        z • (root (p.2 i) • Finsupp.single (p.1,p.2-unit ι i) 1) := by
      simp (config := {congrConsts := false}) only [ActualQuadraticCore.lowering,Finsupp.linearCombination_single,ActualQuadraticCore.entry,ActualQuadraticCore.down,Bool.false_eq_true,ite_true,ite_false]
    have hr : (annihilateB (h i)) (physicalCore e h (Finsupp.single p z)) =
        z • (root (p.2 i) • jointOccupation e h (p.1,p.2-unit ι i)) :=
      (congrArg (annihilateB (h i)) (physical_core_single e h p z)).trans
        ((map_smul (annihilateB (h i)) z _).trans
          (congrArg (fun v => z • v) (annihilateB_joint_occupation e h hh p i)))
    exact (congrArg (physicalCore e h) hstep).trans
      ((physical_core_scaled_single e h (p.1,p.2-unit ι i) z (root (p.2 i))).trans hr.symm)

/-- Independently specified finite physical normal-ordered quadratic. Its
four products use physical tensor insertion/contraction, never Hcore. -/
def physicalQuadratic (e h : ι → OneParticle) (A B C : ι → ι → ℂ) (nu : ℝ) :
    JointFinite →ₗ[ℂ] JointFinite :=
  (nu:ℂ) • LinearMap.id +
  (∑ i,∑ j,A i j • (createA (e i)).comp (annihilateA (e j))) +
  (∑ i,∑ j,B i j • (createB (h i)).comp (annihilateB (h j))) +
  (∑ i,∑ j,C i j • (createA (e i)).comp (createB (h j))) +
  (∑ i,∑ j,star (C i j) • (annihilateB (h j)).comp (annihilateA (e i)))

private theorem Hcore_expanded (A B C : ι → ι → ℂ) (nu : ℝ) :
    ActualQuadraticCore.Hcore ι A B C nu =
      (nu:ℂ) • LinearMap.id +
      (∑ i,∑ j,A i j • (ActualQuadraticCore.raising ι true i).comp
        (ActualQuadraticCore.lowering ι true j)) +
      (∑ i,∑ j,B i j • (ActualQuadraticCore.raising ι false i).comp
        (ActualQuadraticCore.lowering ι false j)) +
      (∑ i,∑ j,C i j • (ActualQuadraticCore.raising ι true i).comp
        (ActualQuadraticCore.raising ι false j)) +
      (∑ i,∑ j,star (C i j) • (ActualQuadraticCore.lowering ι false j).comp
        (ActualQuadraticCore.lowering ι true i)) := by
  have hn : ActualQuadraticCore.coefficient ι A B C nu none •
      ActualQuadraticCore.monomial ι none=(nu:ℂ) • LinearMap.id := rfl
  have hA : ∀ i j,ActualQuadraticCore.coefficient ι A B C nu (some (.numberA,i,j)) •
      ActualQuadraticCore.monomial ι (some (.numberA,i,j))=
      A i j • (ActualQuadraticCore.raising ι true i).comp
        (ActualQuadraticCore.lowering ι true j) := fun _ _ => rfl
  have hB : ∀ i j,ActualQuadraticCore.coefficient ι A B C nu (some (.numberB,i,j)) •
      ActualQuadraticCore.monomial ι (some (.numberB,i,j))=
      B i j • (ActualQuadraticCore.raising ι false i).comp
        (ActualQuadraticCore.lowering ι false j) := fun _ _ => rfl
  have hC : ∀ i j,ActualQuadraticCore.coefficient ι A B C nu (some (.pairCreate,i,j)) •
      ActualQuadraticCore.monomial ι (some (.pairCreate,i,j))=
      C i j • (ActualQuadraticCore.raising ι true i).comp
        (ActualQuadraticCore.raising ι false j) := fun _ _ => rfl
  have hD : ∀ i j,ActualQuadraticCore.coefficient ι A B C nu (some (.pairAnnihilate,i,j)) •
      ActualQuadraticCore.monomial ι (some (.pairAnnihilate,i,j))=
      star (C i j) • (ActualQuadraticCore.lowering ι false j).comp
        (ActualQuadraticCore.lowering ι true i) := fun _ _ => rfl
  unfold ActualQuadraticCore.Hcore
  rw [Fintype.sum_option]
  simp (config := {congrConsts := false}) only [Fintype.sum_prod_type]
  have hk : (Finset.univ : Finset ActualQuadraticCore.Kind)=
      {.numberA,.numberB,.pairCreate,.pairAnnihilate} := by decide
  rw [hk]
  simp (config := {congrConsts := false}) [hn,hA,hB,hC,hD,Finset.sum_insert,Finset.sum_singleton]
  <;> abel

/-- The literal physical finite polynomial returns to the SAME canonical core.
No physical coefficient equality is assumed; arrays are arbitrary here. -/
theorem physicalQuadratic_core_intertwining (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h)
    (A B C : ι → ι → ℂ) (nu : ℝ) (x : JointCore ι) :
    physicalCore e h (ActualQuadraticCore.Hcore ι A B C nu x)=
      physicalQuadratic e h A B C nu (physicalCore e h x) := by
  rw [Hcore_expanded]
  simp (config := {congrConsts := false}) only [physicalQuadratic,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.id_apply,map_add,map_smul,map_sum,
    createA_core_intertwining,createB_core_intertwining,
    annihilateA_core_intertwining e h he,annihilateB_core_intertwining e h hh]

/-- Exact W_E/core Hamiltonian return, ready for the independent integral
coefficient identities. This does not yet integrate the spatial density. -/
theorem W_Hcore (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h)
    (A B C : ι → ι → ℂ) (nu : ℝ) (x : JointCore ι) :
    W e h he hh (inclusion ι (ActualQuadraticCore.Hcore ι A B C nu x))=
      jointEmbedding (physicalQuadratic e h A B C nu (physicalCore e h x)) := by
  exact (W_core e h he hh _).trans
    (congrArg jointEmbedding (physicalQuadratic_core_intertwining e h he hh A B C nu x))

/-- The physical finite modal subspace is specified BEFORE using range W. -/
def modalSector (e h : ι → OneParticle) : Submodule ℂ ChargedFock :=
  (Submodule.span ℂ (Set.range (physicalBasis e h))).topologicalClosure

theorem range_W (e h : ι → OneParticle) (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) :
    LinearMap.range (W e h he hh).toLinearMap=modalSector e h := by
  have hr := (physical_basis_orthonormal e h he hh).orthogonalFamily.range_linearIsometry
  change LinearMap.range (W e h he hh).toLinearMap = _ at hr
  refine hr.trans ?_
  unfold modalSector
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro p
    rintro v ⟨z,rfl⟩
    change z • physicalBasis e h p ∈ Submodule.span ℂ (Set.range (physicalBasis e h))
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨p,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro v ⟨p,rfl⟩
    apply Submodule.mem_iSup_of_mem p
    refine ⟨1,?_⟩
    simp (config := {congrConsts := false}) [LinearIsometry.toSpanSingleton_apply]

/-- This makes the word 'identification' precise: W is onto the independently
specified modal symmetric-Fock sector, not all ambient continuum Fock. -/
def modalW (e h : ι → OneParticle) (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) :
    Hilbert ι →ₗᵢ[ℂ] modalSector e h where
  toLinearMap := (W e h he hh).toLinearMap.codRestrict _ (fun x => by
    exact (range_W e h he hh).le ⟨x,rfl⟩)
  norm_map' x := (W e h he hh).norm_map x

theorem modalW_surjective (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) : Function.Surjective (modalW e h he hh) := by
  intro v
  have hv : (v:ChargedFock) ∈ LinearMap.range (W e h he hh).toLinearMap := by
    exact (range_W e h he hh).symm.le v.property
  obtain ⟨x,hx⟩ := hv
  exact ⟨x,Subtype.ext hx⟩

def occupationPhysicalEquiv (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) :
    Hilbert ι ≃ₗᵢ[ℂ] modalSector e h :=
  LinearIsometryEquiv.ofSurjective (modalW e h he hh) (modalW_surjective e h he hh)

/-- Actual unnormalized ordered creation monomial, independently built by
physical insertion operators from the tensor vacuum. -/
def rawFiniteWord (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι) : FiniteFock :=
  DFinsupp.single k ⟨symTensor k (fun j => q (a j)),symTensor_mem k _⟩
def creationWord (q : ι → OneParticle) : (k : ℕ) → (Fin k → ι) → FiniteFock :=
  @Nat.rec (fun k => (Fin k → ι) → FiniteFock)
    (fun a => rawFiniteWord q 0 a)
    (fun k previous a => createFinite (q (a 0)) (previous (fun j => a j.succ)))

theorem create_raw_finite_word (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι) (i : ι) :
    createFinite (q i) (rawFiniteWord q k a)=
      (Real.sqrt (k+1:ℝ):ℂ) • rawFiniteWord q (k+1) (Fin.cons i a) := by
  simp (config := {congrConsts := false}) only [createFinite,rawFiniteWord,DFinsupp.lsum_single,LinearMap.comp_apply,
    DFinsupp.lsingle_apply]
  rw [← DFinsupp.single_smul]
  congr 1
  apply Subtype.ext
  have h := create_degree_symTensor k (q i) (fun j => q (a j))
  have he : Fin.cons (q i) (fun j => q (a j))=fun j => q ((Fin.cons i a : Fin (k+1) → ι) j) := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  simpa (config := {congrConsts := false}) only [he] using h

theorem creation_word_factorial (q : ι → OneParticle) (k : ℕ) (a : Fin k → ι) :
    creationWord q k a=(Real.sqrt (k.factorial:ℝ):ℂ) • rawFiniteWord q k a := by
  induction k with
  | zero => change rawFiniteWord q 0 a=_; simp (config := {congrConsts := false})
  | succ k ih =>
    change createFinite (q (a 0)) (creationWord q k (fun j => a j.succ))=_
    rw [ih,map_smul,create_raw_finite_word,smul_smul]
    have ha : Fin.cons (a 0) (fun j => a j.succ)=a := Fin.cons_self_tail a
    rw [ha]
    congr 1
    have hs : Real.sqrt (k.factorial:ℝ)*Real.sqrt (k+1:ℝ)=Real.sqrt ((k+1).factorial:ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _),Nat.factorial_succ,Nat.cast_mul]
      congr 1
      push_cast
      ring
    exact_mod_cast hs

/-- Normalized physical symmetric creation monomials are literally the
occupation vectors. Denominator is nonzero since all finite factorials are. -/
theorem normalized_creation_monomial (q : ι → OneParticle) (p : Occ ι) :
    finiteOccupation q p=
      ((Real.sqrt (((weight ι p).factorial:ℝ)/(∏ i : ι,(p i).factorial:ℕ)) /
        Real.sqrt ((weight ι p).factorial:ℝ):ℝ):ℂ) •
      creationWord q (weight ι p) (occupationWord p) := by
  rw [creation_word_factorial,smul_smul]
  have hf : (Real.sqrt ((weight ι p).factorial:ℝ):ℂ)≠0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos _)).ne'
  change DFinsupp.single _ _ = _
  simp (config := {congrConsts := false}) only [finiteOccupation,finiteWord,normalizedWord,normalization,
    stabilizer_card_colors,occupation_word_count,rawFiniteWord]
  rw [← DFinsupp.single_smul]
  congr 1
  apply Subtype.ext
  simp (config := {congrConsts := false}) only [Submodule.coe_smul,smul_smul]
  congr 1
  push_cast
  field_simp [hf]

/-- Completion-map endpoints of the four actual core ladder identities. -/
theorem W_createA (e h : ι → OneParticle) (he : Orthonormal ℂ e)
    (hh : Orthonormal ℂ h) (i : ι) (x : JointCore ι) :
    W e h he hh (inclusion ι (ActualQuadraticCore.raising ι true i x))=
      jointEmbedding (createA (e i) (physicalCore e h x)) := by
  exact (W_core e h he hh _).trans
    (congrArg jointEmbedding (createA_core_intertwining e h i x))

theorem W_createB (e h : ι → OneParticle) (he : Orthonormal ℂ e)
    (hh : Orthonormal ℂ h) (i : ι) (x : JointCore ι) :
    W e h he hh (inclusion ι (ActualQuadraticCore.raising ι false i x))=
      jointEmbedding (createB (h i) (physicalCore e h x)) := by
  exact (W_core e h he hh _).trans
    (congrArg jointEmbedding (createB_core_intertwining e h i x))

theorem W_annihilateA (e h : ι → OneParticle) (he : Orthonormal ℂ e)
    (hh : Orthonormal ℂ h) (i : ι) (x : JointCore ι) :
    W e h he hh (inclusion ι (ActualQuadraticCore.lowering ι true i x))=
      jointEmbedding (annihilateA (e i) (physicalCore e h x)) := by
  exact (W_core e h he hh _).trans
    (congrArg jointEmbedding (annihilateA_core_intertwining e h he i x))

theorem W_annihilateB (e h : ι → OneParticle) (he : Orthonormal ℂ e)
    (hh : Orthonormal ℂ h) (i : ι) (x : JointCore ι) :
    W e h he hh (inclusion ι (ActualQuadraticCore.lowering ι false i x))=
      jointEmbedding (annihilateB (h i) (physicalCore e h x)) := by
  exact (W_core e h he hh _).trans
    (congrArg jointEmbedding (annihilateB_core_intertwining e h hh i x))

/-- The physical finite-particle domain is genuinely embedded, so its ladder
values do not depend on a choice of algebraic representative. -/
theorem finiteEmbedding_coordinate (f : FiniteFock) (k : ℕ) : finiteEmbedding f k=f k := by
  classical
  refine DFinsupp.induction (p := fun f : FiniteFock => finiteEmbedding f k=f k) f ?_ ?_
  · simp (config := {congrConsts := false})
  · intro i b f hf hb ih
    rw [map_add]
    change (finiteEmbedding (DFinsupp.single i b)) k + (finiteEmbedding f) k =
      (DFinsupp.single i b : FiniteFock) k + f k
    rw [ih]
    have hs : finiteEmbedding (DFinsupp.single i b)=(lp.single 2 i b : SymmetricFock) := by
      simp (config := {congrConsts := false}) only [finiteEmbedding,DFinsupp.lsum_single,lp.lsingle_apply]
    rw [hs]
    by_cases hik : i=k
    · subst k
      simp (config := {congrConsts := false}) [lp.single_apply]
    · simp (config := {congrConsts := false}) [lp.single_apply,DFinsupp.single_apply,Pi.single_apply,hik,Ne.symm hik]

theorem finiteEmbedding_injective : Function.Injective finiteEmbedding := by
  intro f g hfg
  apply DFinsupp.ext
  intro k
  simpa (config := {congrConsts := false}) only [finiteEmbedding_coordinate] using congrArg (fun v : SymmetricFock => v k) hfg

theorem jointEmbedding_injective : Function.Injective jointEmbedding := by
  have hk : LinearMap.ker finiteEmbedding=⊥ :=
    LinearMap.ker_eq_bot.mpr finiteEmbedding_injective
  have hl : Function.LeftInverse
      (TensorProduct.map finiteEmbedding.leftInverse finiteEmbedding.leftInverse)
      (TensorProduct.map finiteEmbedding finiteEmbedding) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false})
    | tmul a b =>
      simp (config := {congrConsts := false}) only [TensorProduct.map_tmul,LinearMap.leftInverse_apply_of_inj hk]
    | add x y hx hy => simp (config := {congrConsts := false}) only [map_add,hx,hy]
  exact (UniformSpace.Completion.toComplₗᵢ :
    (SymmetricFock ⊗[ℂ] SymmetricFock) →ₗᵢ[ℂ] ChargedFock).injective.comp hl.injective

theorem normalized_creation_monomial_standard (q : ι → OneParticle) (p : Occ ι) :
    finiteOccupation q p=
      (Real.sqrt (∏ i : ι,(p i).factorial:ℕ):ℂ)⁻¹ •
        creationWord q (weight ι p) (occupationWord p) := by
  rw [normalized_creation_monomial]
  congr 1
  have hF : Real.sqrt ((weight ι p).factorial:ℝ)≠0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos _)).ne'
  have hprod : 0<(∏ i : ι,(p i).factorial:ℕ) :=
    Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
  have hP : Real.sqrt (∏ i : ι,(p i).factorial:ℕ)≠0 :=
    (Real.sqrt_pos.2 (by exact_mod_cast hprod)).ne'
  have hs : Real.sqrt (((weight ι p).factorial:ℝ)/(∏ i : ι,(p i).factorial:ℕ)) /
      Real.sqrt ((weight ι p).factorial:ℝ)=
      (Real.sqrt (∏ i : ι,(p i).factorial:ℕ))⁻¹ := by
    rw [Real.sqrt_div (Nat.cast_nonneg _) _]
    field_simp [hF,hP]
  exact_mod_cast hs

/-- W sends each actual canonical ket to the standard normalized TWO-SPECIES
physical creation monomial; both factorials are earned rather than fields. -/
theorem W_normalized_creation_monomial (e h : ι → OneParticle)
    (he : Orthonormal ℂ e) (hh : Orthonormal ℂ h) (p r : Occ ι) :
    W e h he hh (inclusion ι (Finsupp.single (p,r) 1))=
      jointEmbedding
        (((Real.sqrt (∏ i : ι,(p i).factorial:ℕ):ℂ)⁻¹ •
            creationWord e (weight ι p) (occupationWord p)) ⊗ₜ[ℂ]
          ((Real.sqrt (∏ i : ι,(r i).factorial:ℕ):ℂ)⁻¹ •
            creationWord h (weight ι r) (occupationWord r))) := by
  calc
    _ = jointEmbedding (physicalCore e h (Finsupp.single (p,r) 1)) := W_core e h he hh _
    _ = jointEmbedding (jointOccupation e h (p,r)) :=
      congrArg jointEmbedding ((physical_core_single e h (p,r) 1).trans (one_smul ℂ _))
    _ = _ := congrArg jointEmbedding
      (congrArg₂ (fun u v : FiniteFock => u ⊗ₜ[ℂ] v)
        (normalized_creation_monomial_standard e p) (normalized_creation_monomial_standard h r))

end SixBirdsQGGR.Literature.ActualFiniteModeFockIdentification
end
