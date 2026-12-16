import SixBirdsQGGR.Continuum.ActualNativeCutVolumeReturn
import SixBirdsQGGR.Continuum.ActualNativeEntropyReturn
import SixBirdsQGGR.Continuum.C2CompletedHilbertTensor
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.Normed.Operator.Extend

/-!
P6712 proposed source. ROOT alone owns compilation and qualification.
The scalar-to-vector extension below is constructed from a tensor norm law;
no native isometry, spectral preparation, or desired Gram is an input.
The original physical branch and its sharp fibers are retained below.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1000
open Set Filter MeasureTheory
open scoped Topology BigOperators TensorProduct InnerProductSpace ComplexOrder ContinuousFunctionalCalculus

namespace SixBirdsQGGR.Continuum.P6712
local instance localDecidableEq (α : Type*) : DecidableEq α := Classical.decEq α

section TensorCompletion
variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Same raw completed complex tensor. A semireducible private head keeps
typeclass search from independently reconstructing its completion structures. -/
private def completedTensorCarrier (H S : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] : Type _ :=
  UniformSpace.Completion (H ⊗[ℂ] S)

abbrev HTensor (H S : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] :=
  completedTensorCarrier H S

private instance completedTensorNormed : NormedAddCommGroup (HTensor H S) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (H ⊗[ℂ] S)))

private instance completedTensorInner : InnerProductSpace ℂ (HTensor H S) :=
  inferInstanceAs (InnerProductSpace ℂ (UniformSpace.Completion (H ⊗[ℂ] S)))

private instance completedTensorComplete : CompleteSpace (HTensor H S) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (H ⊗[ℂ] S)))


private instance completedTensorRealNormed : NormedSpace ℝ (HTensor H S) :=
  NormedSpace.restrictScalars ℝ ℂ (HTensor H S)

private instance (priority := 2000) completedTensorRealSMul : SMul ℝ (HTensor H S) :=
  (completedTensorRealNormed (H := H) (S := S)).toModule.toDistribMulAction.toMulAction.toSemigroupAction.toSMul

private instance completedTensorRealTower : IsScalarTower ℝ ℂ (HTensor H S) where
  smul_assoc r c x := by
    change ((r : ℂ)*c) • x = (r : ℂ) • (c • x)
    exact mul_smul (r : ℂ) c x

def tensor (u : H) (v : S) : HTensor H S :=
  (UniformSpace.Completion.toComplₗᵢ : H ⊗[ℂ] S →ₗᵢ[ℂ] HTensor H S) (u ⊗ₜ[ℂ] v)

@[simp] theorem tensor_norm (u : H) (v : S) : ‖tensor u v‖=‖u‖*‖v‖ := by
  change ‖((UniformSpace.Completion.toComplₗᵢ :
    H ⊗[ℂ] S →ₗᵢ[ℂ] UniformSpace.Completion (H ⊗[ℂ] S)) (u ⊗ₜ[ℂ] v))‖ = _
  rw [LinearIsometry.norm_map, TensorProduct.norm_tmul]

@[simp] theorem tensor_inner (u u' : H) (v v' : S) :
    inner ℂ (tensor u v) (tensor u' v')=inner ℂ u u'*inner ℂ v v' := by
  change inner ℂ
    ((UniformSpace.Completion.toComplₗᵢ : H ⊗[ℂ] S →ₗᵢ[ℂ]
      UniformSpace.Completion (H ⊗[ℂ] S)) (u ⊗ₜ[ℂ] v))
    ((UniformSpace.Completion.toComplₗᵢ : H ⊗[ℂ] S →ₗᵢ[ℂ]
      UniformSpace.Completion (H ⊗[ℂ] S)) (u' ⊗ₜ[ℂ] v')) = _
  rw [LinearIsometry.inner_map_map, TensorProduct.inner_tmul]

@[simp] theorem tensor_add_left (u u' : H) (v : S) :
    tensor (u+u') v=tensor u v+tensor u' v := by
  unfold tensor
  rw [TensorProduct.add_tmul,map_add]
@[simp] theorem tensor_add_right (u : H) (v v' : S) :
    tensor u (v+v')=tensor u v+tensor u v' := by
  unfold tensor
  rw [TensorProduct.tmul_add,map_add]
@[simp] theorem tensor_smul_left (c : ℂ) (u : H) (v : S) :
    tensor (c • u) v=c • tensor u v := by
  unfold tensor
  rw [← TensorProduct.smul_tmul',map_smul]
@[simp] theorem tensor_smul_right (c : ℂ) (u : H) (v : S) :
    tensor u (c • v)=c • tensor u v := by
  simp (config := {congrConsts := false}) [tensor,TensorProduct.tmul_smul]

def tensorCLM : H →L[ℂ] S →L[ℂ] HTensor H S :=
  ((TensorProduct.mk ℂ H S).compr₂
    ((UniformSpace.Completion.toComplₗᵢ : H ⊗[ℂ] S →ₗᵢ[ℂ] HTensor H S).toLinearMap)).mkContinuous₂ 1 (by
      intro u v
      simp (config := {congrConsts := false}) only [LinearMap.compr₂_apply,TensorProduct.mk_apply,
        LinearIsometry.coe_toLinearMap,LinearIsometry.norm_map,
        TensorProduct.norm_tmul,one_mul,le_refl])

def completionIso {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (F : H ≃ₗᵢ[ℂ] H') : UniformSpace.Completion H ≃ₗᵢ[ℂ] UniformSpace.Completion H' :=
  F.toLinearEquiv.extendOfIsometry
    (UniformSpace.Completion.toComplₗᵢ : H →ₗᵢ[ℂ] UniformSpace.Completion H).toLinearMap
    (UniformSpace.Completion.toComplₗᵢ : H' →ₗᵢ[ℂ] UniformSpace.Completion H').toLinearMap
    UniformSpace.Completion.denseRange_coe UniformSpace.Completion.denseRange_coe
    (fun x => by simpa (config := {congrConsts := false}) using F.norm_map x)

@[simp] theorem completionIso_coe {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] (F : H ≃ₗᵢ[ℂ] H') (x : H) :
    completionIso F (x : UniformSpace.Completion H)=(F x : UniformSpace.Completion H') := by
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ x

end TensorCompletion

section CfcFiniteSynthesis
variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S]
  [IsometricContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint]

def pairReadout (ψ : H) : (H →L[ℂ] H) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ ψ).comp
    (ContinuousLinearMap.apply ℂ H ψ)).restrictScalars ℝ)

theorem cfc_cross_inner (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (f g : C(spectrum ℝ A,ℝ)) (u v : H) :
    inner ℂ ((cfcHom hA f) u) ((cfcHom hA g) v)=
      inner ℂ u ((cfcHom hA (f*g)) v) := by
  have hf : IsSelfAdjoint (cfcHom hA f) := cfcHom_predicate hA f
  rw [← ContinuousLinearMap.adjoint_inner_right,hf.adjoint_eq]
  change inner ℂ u (((cfcHom hA f)*(cfcHom hA g)) v)=_
  rw [← map_mul]

theorem cfc_cross_self_real (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (f g : C(spectrum ℝ A,ℝ)) (ψ : H) :
    inner ℂ ((cfcHom hA f) ψ) ((cfcHom hA g) ψ)=
      ((pairReadout ψ (cfcHom hA (f*g)) : ℝ) : ℂ) := by
  have hc : star (inner ℂ ((cfcHom hA f) ψ) ((cfcHom hA g) ψ))=
      inner ℂ ((cfcHom hA f) ψ) ((cfcHom hA g) ψ) := by
    change (starRingEnd ℂ) _ = _
    rw [inner_conj_symm,cfc_cross_inner,cfc_cross_inner,mul_comm g f]
  have hr := Complex.conj_eq_iff_re.mp hc
  rw [cfc_cross_inner] at hr ⊢
  exact hr.symm

def finiteSymbol {X I : Type*} [TopologicalSpace X] [Fintype I]
    (f : I → C(X,ℝ)) (v : I → S) : C(X,S) :=
  ∑ i,f i • ContinuousMap.const X (v i)

def finiteEnergy {X I : Type*} [TopologicalSpace X] [Fintype I]
    (f : I → C(X,ℝ)) (v : I → S) : C(X,ℝ) :=
  ∑ i,∑ j,(inner ℂ (v i) (v j)).re • (f i*f j)

theorem finite_energy_apply {X I : Type*} [TopologicalSpace X] [Fintype I]
    (f : I → C(X,ℝ)) (v : I → S) (x : X) :
    finiteEnergy f v x=‖finiteSymbol f v x‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change finiteEnergy f v x =
    (inner ℂ (finiteSymbol f v x) (finiteSymbol f v x)).re
  simp (config := {congrConsts := false}) only [finiteEnergy,finiteSymbol,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply',ContinuousMap.const_apply,
    ContinuousMap.smul_apply,ContinuousMap.mul_apply]
  rw [sum_inner]
  simp_rw (config := {congrConsts := false}) [inner_sum,inner_smul_left_eq_smul,inner_smul_right_eq_smul,
    Complex.real_smul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  simp (config := {congrConsts := false}) only [mul_zero,zero_mul,sub_zero,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

def finitePreparation {I : Type*} [Fintype I]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (f : I → C(spectrum ℝ A,ℝ)) (v : I → S) (ψ : H) : HTensor H S :=
  ∑ i,tensor ((cfcHom hA (f i)) ψ) (v i)

/-- The full spatial Gram appears, including its offdiagonals. No spatial
orthogonality or supplied norm law is required. -/
theorem finite_preparation_energy {I : Type*} [Fintype I]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (f : I → C(spectrum ℝ A,ℝ)) (v : I → S) (ψ : H) :
    ‖finitePreparation A hA f v ψ‖^2=
      pairReadout ψ (cfcHom hA (finiteEnergy f v)) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (inner ℂ (finitePreparation A hA f v ψ)
    (finitePreparation A hA f v ψ)).re = _
  unfold finitePreparation
  rw [sum_inner]
  simp_rw (config := {congrConsts := false}) [inner_sum,tensor_inner,cfc_cross_self_real,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  simp (config := {congrConsts := false}) only [finiteEnergy,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem finite_preparation_bound {I : Type*} [Fintype I]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (f : I → C(spectrum ℝ A,ℝ)) (v : I → S) (ψ : H) (B : ℝ)
    (hB : 0 ≤ B) (hb : ∀ k,‖finiteSymbol f v k‖≤B) :
    ‖finitePreparation A hA f v ψ‖≤B*‖ψ‖ := by
  have he : ‖finiteEnergy f v‖≤B^2 := by
    apply (ContinuousMap.norm_le _ (sq_nonneg B)).mpr
    intro k
    rw [finite_energy_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb k) 2
  have hIso : Isometry (cfcHom hA (R := ℝ)) :=
    isometry_cfcHom (R := ℝ) (p := IsSelfAdjoint) A hA
  have hn : ‖cfcHom hA (finiteEnergy f v)‖=‖finiteEnergy f v‖ :=
    hIso.norm_map_of_map_zero (map_zero (cfcHom hA)) _
  have hp : pairReadout ψ (cfcHom hA (finiteEnergy f v))≤
      B^2*‖ψ‖^2 := by
    change (inner ℂ ψ ((cfcHom hA (finiteEnergy f v)) ψ)).re≤_
    calc
      _ ≤‖inner ℂ ψ ((cfcHom hA (finiteEnergy f v)) ψ)‖ := Complex.re_le_norm _
      _ ≤‖ψ‖*‖(cfcHom hA (finiteEnergy f v)) ψ‖ := norm_inner_le_norm _ _
      _ ≤‖ψ‖*(‖cfcHom hA (finiteEnergy f v)‖*‖ψ‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤‖ψ‖*(B^2*‖ψ‖) := by gcongr; exact hn.trans_le he
      _ = B^2*‖ψ‖^2 := by ring
  rw [← finite_preparation_energy] at hp
  nlinarith [norm_nonneg (finitePreparation A hA f v ψ),norm_nonneg ψ,
    mul_nonneg hB (norm_nonneg ψ)]

end CfcFiniteSynthesis

section DenseSymbols
variable {X S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S]

abbrev SymbolTensor := C(X,ℝ) ⊗[ℝ] S

def symbolBilinear : C(X,ℝ) →ₗ[ℝ] S →ₗ[ℝ] C(X,S) where
  toFun f :=
    { toFun := fun v => f • ContinuousMap.const X v
      map_add' := by intro u v; ext x; simp (config := {congrConsts := false}) [smul_add]
      map_smul' := by intro c v; ext x; simp (config := {congrConsts := false}) [smul_smul,mul_comm] }
  map_add' := by intro f g; ext v x; simp (config := {congrConsts := false}) [add_smul]
  map_smul' := by intro c f; ext v x; simp (config := {congrConsts := false}) [smul_smul,mul_comm]

def symbolMap : SymbolTensor (X := X) (S := S) →ₗ[ℝ] C(X,S) :=
  TensorProduct.lift symbolBilinear

@[simp] theorem symbolMap_tmul (f : C(X,ℝ)) (v : S) :
    symbolMap (f ⊗ₜ[ℝ] v)=f • ContinuousMap.const X v := rfl

theorem symbolMap_sum {I : Type*} [Fintype I]
    (f : I → C(X,ℝ)) (v : I → S) :
    symbolMap (∑ i,f i ⊗ₜ[ℝ] v i)=finiteSymbol f v := by
  simp (config := {congrConsts := false}) only [map_sum,symbolMap_tmul,finiteSymbol]

/-- Compactness and an ordinary finite partition of unity give the actual
uniformly dense domain for the CFC tensor construction. -/
theorem symbolMap_dense : DenseRange (symbolMap (X := X) (S := S)) := by
  apply Metric.denseRange_iff.mpr
  intro t ε hε
  let U : X → Set X := fun x => {y | dist (t y) (t x)<ε/2}
  have hU : ∀ x,IsOpen (U x) := by
    intro x
    exact isOpen_lt (t.continuous.dist continuous_const) continuous_const
  have hcover : (univ : Set X)⊆⋃ x,U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨x,by dsimp [U]; simpa (config := {congrConsts := false}) using half_pos hε⟩
  obtain ⟨d,hd⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let x : Fin d.card → X := fun i => (d.equivFin.symm i).val
  have hfincover : (univ : Set X)⊆⋃ i : Fin d.card,U (x i) := by
    intro y hy
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hd hy)
    refine mem_iUnion.mpr ⟨d.equivFin ⟨z,hz⟩,?_⟩
    simpa (config := {congrConsts := false}) [x] using hyz
  obtain ⟨φ,hφsupport,hφone,hφbounds,hφcompact⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact
      (fun i : Fin d.card => hU (x i)) isCompact_univ hfincover
  let q : SymbolTensor (X := X) (S := S) :=
    ∑ i : Fin d.card,φ i ⊗ₜ[ℝ] t (x i)
  refine ⟨q,?_⟩
  have hbound : ‖t-symbolMap q‖≤ε/2 := by
    apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
    intro y
    have hone : ∑ i : Fin d.card,φ i y=1 := by
      simpa (config := {congrConsts := false}) only [Finset.sum_apply,Pi.one_apply] using hφone (mem_univ y)
    have heq : t y-symbolMap q y=
        ∑ i : Fin d.card,φ i y • (t y-t (x i)) := by
      simp (config := {congrConsts := false}) only [q,map_sum,symbolMap_tmul,ContinuousMap.sum_apply,
        ContinuousMap.smul_apply',ContinuousMap.const_apply,smul_sub,
        Finset.sum_sub_distrib,← Finset.sum_smul,hone,one_smul]
    change ‖t y-symbolMap q y‖≤ε/2
    rw [heq]
    calc
      _ ≤∑ i : Fin d.card,‖φ i y • (t y-t (x i))‖ := norm_sum_le _ _
      _ ≤∑ i : Fin d.card,φ i y*(ε/2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hφbounds i y).1]
        by_cases hz : φ i y=0
        · simp (config := {congrConsts := false}) [hz]
        have hs : y∈tsupport (φ i) := subset_closure hz
        have hd' : dist (t y) (t (x i))<ε/2 := hφsupport i hs
        exact mul_le_mul_of_nonneg_left (by simpa (config := {congrConsts := false}) [dist_eq_norm] using hd'.le)
          (hφbounds i y).1
      _ = ε/2 := by rw [← Finset.sum_mul,hone,one_mul]
  rw [dist_eq_norm]
  exact hbound.trans_lt (by linarith)

def normSquare (t : C(X,S)) : C(X,ℝ) :=
  ⟨fun x => ‖t x‖^2,t.continuous.norm.pow 2⟩

theorem normSquare_continuous : Continuous (normSquare (X := X) (S := S)) := by
  exact ContinuousMap.continuous_postcomp (X := X) (⟨fun v : S => ‖v‖^2,by fun_prop⟩ : C(S,ℝ))

theorem finiteEnergy_eq_normSquare {I : Type*} [Fintype I]
    (f : I → C(X,ℝ)) (v : I → S) :
    finiteEnergy f v=normSquare (finiteSymbol f v) := by
  ext x
  exact finite_energy_apply f v x

end DenseSymbols

section SpectralCompletion
variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S]
  [IsometricContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint]

set_option diagnostics true in
def synthesisBilinear (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    C(spectrum ℝ A,ℝ) →ₗ[ℝ] S →ₗ[ℝ] HTensor H S := by
  let evaluate : C(spectrum ℝ A,ℝ) →ₗ[ℝ] H :=
    ((ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ).toLinearMap.comp
      (cfcHom hA).toAlgHom.toLinearMap
  let formTensor : H →ₗ[ℝ] (S →L[ℂ] HTensor H S) :=
    ((tensorCLM (H := H) (S := S)).restrictScalars ℝ).toLinearMap
  let realMaps : (S →L[ℂ] HTensor H S) →ₗ[ℝ] (S →L[ℝ] HTensor H S) :=
    ContinuousLinearMap.restrictScalarsₗ (A := ℂ) (M₁ := S)
      (M₂ := HTensor H S) (R := ℝ) (S := ℝ)
  let forget : (S →L[ℝ] HTensor H S) →ₗ[ℝ] (S →ₗ[ℝ] HTensor H S) :=
    ContinuousLinearMap.coeLM (R := ℝ) (S := ℝ) (M := S) (N₃ := HTensor H S)
  exact forget.comp (realMaps.comp (formTensor.comp evaluate))

def synthesisMap (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    SymbolTensor (X := spectrum ℝ A) (S := S) →ₗ[ℝ] HTensor H S :=
  TensorProduct.lift (synthesisBilinear A hA ψ)

@[simp] theorem synthesisMap_tmul (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (f : C(spectrum ℝ A,ℝ)) (v : S) :
    synthesisMap A hA ψ (f ⊗ₜ[ℝ] v)=tensor ((cfcHom hA f) ψ) v := rfl

theorem synthesisMap_bound (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H)
    (q : SymbolTensor (X := spectrum ℝ A) (S := S)) :
    ‖synthesisMap A hA ψ q‖≤‖ψ‖*‖symbolMap q‖ := by
  obtain ⟨k,f,v,rfl⟩ := TensorProduct.exists_sum_tmul_eq q
  rw [map_sum,symbolMap_sum]
  simpa (config := {congrConsts := false}) only [synthesisMap_tmul,finitePreparation,mul_comm] using
    finite_preparation_bound A hA f v ψ ‖finiteSymbol f v‖ (norm_nonneg _)
      (fun x => ContinuousMap.norm_coe_le_norm _ x)

def spectralVector (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    C(spectrum ℝ A,S) →L[ℝ] HTensor H S :=
  (synthesisMap A hA ψ).extendOfNorm symbolMap

theorem spectralVector_symbol (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (q : SymbolTensor (X := spectrum ℝ A) (S := S)) :
    spectralVector A hA ψ (symbolMap q)=synthesisMap A hA ψ q := by
  exact LinearMap.extendOfNorm_eq symbolMap_dense
    ⟨‖ψ‖,synthesisMap_bound A hA ψ⟩ q

theorem spectralVector_bound (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (t : C(spectrum ℝ A,S)) :
    ‖spectralVector A hA ψ t‖≤‖ψ‖*‖t‖ :=
  LinearMap.norm_extendOfNorm_apply_le symbolMap_dense ‖ψ‖
    (synthesisMap_bound A hA ψ) t

/-- Norm preservation is earned only after completion, from the literal
continuous unit-vector symbol. It is not a field of a native packet. -/
theorem spectralVector_energy (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (t : C(spectrum ℝ A,S)) :
    ‖spectralVector A hA ψ t‖^2=
      pairReadout ψ (cfcHom hA (normSquare t)) := by
  refine symbolMap_dense.induction ?_ ?_ t
  · intro z hz
    obtain ⟨q,rfl⟩ := hz
    obtain ⟨k,f,v,rfl⟩ := TensorProduct.exists_sum_tmul_eq q
    rw [spectralVector_symbol,map_sum,symbolMap_sum]
    simp (config := {congrConsts := false}) only [synthesisMap_tmul]
    rw [← finiteEnergy_eq_normSquare]
    exact finite_preparation_energy A hA f v ψ
  · apply isClosed_eq
    · exact (spectralVector A hA ψ).continuous.norm.pow 2
    · exact (pairReadout ψ).continuous.comp
        ((cfcL (R := ℝ) (a := A) hA).continuous.comp normSquare_continuous)

theorem spectralVector_unit_norm (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (t : C(spectrum ℝ A,S)) (ht : ∀ k,‖t k‖=1) :
    ‖spectralVector A hA ψ t‖=‖ψ‖ := by
  have he : normSquare t=(1 : C(spectrum ℝ A,ℝ)) := by
    ext k
    simp (config := {congrConsts := false}) only [normSquare,ContinuousMap.coe_mk,ht,one_pow,ContinuousMap.one_apply]
  have hn := spectralVector_energy A hA ψ t
  rw [he,map_one] at hn
  change ‖spectralVector A hA ψ t‖^2=(inner ℂ ψ ψ).re at hn
  have hi : (inner ℂ ψ ψ).re = ‖ψ‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) ψ).symm
  rw [hi] at hn
  nlinarith [norm_nonneg (spectralVector A hA ψ t),norm_nonneg ψ]

theorem synthesisMap_add_input (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (u v : H) (q : SymbolTensor (X := spectrum ℝ A) (S := S)) :
    synthesisMap A hA (u+v) q=synthesisMap A hA u q+synthesisMap A hA v q := by
  induction q using TensorProduct.induction_on with
  | zero => simp (config := {congrConsts := false})
  | tmul f w => simp (config := {congrConsts := false}) only [synthesisMap_tmul,map_add,tensor_add_left]
  | add q r hq hr => simp (config := {congrConsts := false}) only [map_add,hq,hr]; abel

theorem synthesisMap_smul_input (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (c : ℂ) (u : H) (q : SymbolTensor (X := spectrum ℝ A) (S := S)) :
    synthesisMap A hA (c • u) q=c • synthesisMap A hA u q := by
  induction q using TensorProduct.induction_on with
  | zero => simp (config := {congrConsts := false})
  | tmul f w => simp (config := {congrConsts := false}) only [synthesisMap_tmul,map_smul,tensor_smul_left]
  | add q r hq hr => simp (config := {congrConsts := false}) only [map_add,hq,hr,smul_add]

theorem spectralVector_add_input (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (u v : H) (t : C(spectrum ℝ A,S)) :
    spectralVector A hA (u+v) t=spectralVector A hA u t+spectralVector A hA v t := by
  refine symbolMap_dense.induction ?_ ?_ t
  · intro z hz
    obtain ⟨q,rfl⟩ := hz
    simp (config := {congrConsts := false}) only [spectralVector_symbol]
    exact synthesisMap_add_input A hA u v q
  · exact isClosed_eq (spectralVector (S := S) A hA (u+v)).continuous
      ((spectralVector (S := S) A hA u).continuous.add
        (spectralVector (S := S) A hA v).continuous)

theorem spectralVector_smul_input (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (c : ℂ) (u : H) (t : C(spectrum ℝ A,S)) :
    spectralVector A hA (c • u) t=c • spectralVector A hA u t := by
  refine symbolMap_dense.induction ?_ ?_ t
  · intro z hz
    obtain ⟨q,rfl⟩ := hz
    simp (config := {congrConsts := false}) only [spectralVector_symbol]
    exact synthesisMap_smul_input A hA c u q
  · exact isClosed_eq (spectralVector A hA (c • u)).continuous
      ((spectralVector A hA u).continuous.const_smul c)

def spectralIsometry (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (t : C(spectrum ℝ A,S)) (ht : ∀ k,‖t k‖=1) : H →ₗᵢ[ℂ] HTensor H S where
  toFun := fun ψ => spectralVector A hA ψ t
  map_add' := fun u v => spectralVector_add_input A hA u v t
  map_smul' := fun c u => spectralVector_smul_input A hA c u t
  norm_map' := fun ψ => spectralVector_unit_norm A hA ψ t ht

theorem spectralVector_scalar_naturality (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (ψ : H) (f : C(spectrum ℝ A,ℝ)) (t : C(spectrum ℝ A,S)) :
    spectralVector A hA ψ (f • t)=spectralVector A hA ((cfcHom hA f) ψ) t := by
  refine symbolMap_dense.induction ?_ ?_ t
  · intro z hz
    obtain ⟨q,rfl⟩ := hz
    induction q using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false})
    | tmul g v =>
      have he : f • symbolMap (g ⊗ₜ[ℝ] v)=symbolMap ((g*f) ⊗ₜ[ℝ] v) := by
        ext k
        simp (config := {congrConsts := false}) [smul_smul,mul_comm]
      rw [he,spectralVector_symbol,spectralVector_symbol]
      simp (config := {congrConsts := false}) only [synthesisMap_tmul,map_mul]
      rfl
    | add q r hq hr => simp (config := {congrConsts := false}) only [map_add,smul_add,hq,hr]
  · apply isClosed_eq
    · let L : C(spectrum ℝ A,S) →ₗ[ℝ] C(spectrum ℝ A,S) :=
        { toFun := fun z => f • z
          map_add' := by intro z w; ext k; simp (config := {congrConsts := false}) [smul_add]
          map_smul' := by intro c z; ext k; simp (config := {congrConsts := false}) [smul_smul,mul_comm] }
      have hL : ∀ z, ‖L z‖ ≤ ‖f‖*‖z‖ := by
        intro z
        apply (ContinuousMap.norm_le (L z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        intro k
        change ‖f k • z k‖ ≤ ‖f‖*‖z‖
        rw [norm_smul]
        exact mul_le_mul (f.norm_coe_le_norm k) (z.norm_coe_le_norm k)
          (norm_nonneg _) (norm_nonneg _)
      exact (spectralVector (S := S) A hA ψ).continuous.comp
        (L.mkContinuous ‖f‖ hL).continuous
    · exact (spectralVector A hA ((cfcHom hA f) ψ)).continuous

end SpectralCompletion

section ActualSharpSymbols
open P6710

abbrev Collar := Icc (-(1/40 : ℝ)) (1/40 : ℝ)
theorem collar_bound (y : Collar) : |(y : ℝ)|≤1/40 := abs_le.mpr y.property

theorem mass_continuous (side : Bool) :
    Continuous (fun y : Collar => massParameter side (y : ℝ)) := by
  cases side <;> simp (config := {congrConsts := false}) only [massParameter,Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem continuous_of_unit_inner {X S : Type*} [TopologicalSpace X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (f : X → S) (hf : ∀ x,‖f x‖=1)
    (hk : ∀ y,Continuous (fun x => (inner ℂ (f x) (f y)).re)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd : (fun x => dist (f x) (f y))=
      fun x => Real.sqrt (2-2*(inner ℂ (f x) (f y)).re) := by
    funext x
    have he : dist (f x) (f y)^2=2-2*(inner ℂ (f x) (f y)).re := by
      rw [dist_eq_norm,norm_sub_sq (𝕜 := ℂ),hf,hf]
      change (1 : ℝ)^2-2*(inner ℂ (f x) (f y)).re+1^2 = _
      ring
    rw [← he,Real.sqrt_sq (dist_nonneg)]
  rw [hd]
  have hcont : Continuous (fun x => Real.sqrt (2-2*(inner ℂ (f x) (f y)).re)) :=
    (continuous_const.sub (continuous_const.mul (hk y))).sqrt
  have hv : Real.sqrt (2-2*(inner ℂ (f y) (f y)).re)=0 := by
    rw [inner_self_eq_norm_sq_to_K,hf]
    norm_num
  rw [← hv]
  exact hcont.continuousAt.tendsto

variable (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
  (he : |e|≤P6639.sourceInterval s hbar GN)

abbrev NativeBulk := Lp ℂ 2 (actualNativeMeasure s hbar GN e v4)

def sharpFiber (side : Bool) (y : Collar) : NativeBulk s hbar GN e v4 :=
  actualProtocolFiber s hbar GN e v4 hv4 he side y (collar_bound y)

theorem sharpFiber_norm (side : Bool) (y : Collar) :
    ‖sharpFiber s hbar GN e v4 hv4 he side y‖=1 :=
  actual_protocol_fiber_norm s hbar GN e v4 hv4 he side y (collar_bound y)

theorem sharpFiber_continuous (side : Bool) :
    Continuous (sharpFiber s hbar GN e v4 hv4 he side) := by
  apply continuous_of_unit_inner _ (sharpFiber_norm s hbar GN e v4 hv4 he side)
  intro z
  have hp (y : Collar) : 0 < massParameter side (y : ℝ) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ)<3/20) (massParameter_margin side y (collar_bound y))
  change Continuous (fun y : Collar =>
    (inner ℂ (actualMode s hbar GN e v4 hv4 he (reservoirBox side v4 hv4)
      (massParameter side y) _) (actualMode s hbar GN e v4 hv4 he
      (reservoirBox side v4 hv4) (massParameter side z) _)).re)
  simp_rw (config := {congrConsts := false}) [actual_mode_overlap,Complex.ofReal_re]
  apply Continuous.div
  · exact (mass_continuous side).min continuous_const
  · exact (mass_continuous side).sqrt.mul continuous_const
  · intro y
    exact (mul_pos (Real.sqrt_pos.mpr (hp y)) (Real.sqrt_pos.mpr (hp z))).ne'

def sharpMarker (y : Collar) : NativeBulk s hbar GN e v4 :=
  actualProtocolMarker s hbar GN e v4 hv4 he y (collar_bound y)

theorem sharpMarker_norm (y : Collar) :
    ‖sharpMarker s hbar GN e v4 hv4 he y‖=1 :=
  actual_protocol_marker_norm s hbar GN e v4 hv4 he y (collar_bound y)

theorem sharpMarker_continuous :
    Continuous (sharpMarker s hbar GN e v4 hv4 he) := by
  apply continuous_of_unit_inner _ (sharpMarker_norm s hbar GN e v4 hv4 he)
  intro z
  change Continuous (fun y : Collar =>
    (inner ℂ (actualMarker s hbar GN e v4 hv4 he
      (massParameter false y) (massParameter true y) _ _)
      (actualMarker s hbar GN e v4 hv4 he
      (massParameter false z) (massParameter true z) _ _)).re)
  simp_rw (config := {congrConsts := false}) [actual_marker_overlap,Complex.ofReal_re,actual_protocol_volume]
  exact (((mass_continuous false).min continuous_const).add
    ((mass_continuous true).min continuous_const)).div_const _

variable (M : ℝ) (hM : 0 < M)

/-- Literal new native carrier, retaining the SAME original auxiliary labels. -/
abbrev NativeH := WithLp 2 (NativeBulk s hbar GN e v4 × C2NativeLocalizedQuantum.Aux M hM)

def nativeBulkEmbedding : NativeBulk s hbar GN e v4 →ₗᵢ[ℂ]
    NativeH s hbar GN e v4 M hM := by
  let L : NativeBulk s hbar GN e v4 →ₗ[ℂ] NativeH s hbar GN e v4 M hM :=
    { toFun := fun u => WithLp.toLp 2 (u,0)
      map_add' := by
        intro u v
        change WithLp.toLp 2 (u+v,(0 : C2NativeLocalizedQuantum.Aux M hM))=
          WithLp.toLp 2 (u+v,(0 : C2NativeLocalizedQuantum.Aux M hM)+0)
        rw [zero_add]
      map_smul' := by
        intro c u
        change WithLp.toLp 2 (c • u,(0 : C2NativeLocalizedQuantum.Aux M hM))=
          WithLp.toLp 2 (c • u,c • (0 : C2NativeLocalizedQuantum.Aux M hM))
        rw [smul_zero] }
  exact L.isometryOfInner (by intro u v; simp (config := {congrConsts := false}) [L,WithLp.prod_inner_apply])

abbrev OneSpatial := C2CompletedHilbertTensor.Completed (A := ℂ)
  (B := NativeH s hbar GN e v4 M hM) (C := NativeH s hbar GN e v4 M hM)
  (D := NativeH s hbar GN e v4 M hM)

/-- The explicit tensor-unit adapter to the literal three-factor native
spatial completion. The first complex unit carries no additional register. -/
def spatialUnitErase : OneSpatial s hbar GN e v4 M hM ≃ₗᵢ[ℂ]
    UniformSpace.Completion
      ((NativeH s hbar GN e v4 M hM ⊗[ℂ] NativeH s hbar GN e v4 M hM)
        ⊗[ℂ] NativeH s hbar GN e v4 M hM) :=
by
  let H0 := NativeH s hbar GN e v4 M hM
  let F : C2CompletedHilbertTensor.Algebraic ℂ H0 H0 H0 ≃ₗᵢ[ℂ]
      ((H0 ⊗[ℂ] H0) ⊗[ℂ] H0) :=
    TensorProduct.congrIsometry
      (TensorProduct.congrIsometry (TensorProduct.lidIsometry ℂ H0)
        (LinearIsometryEquiv.refl ℂ H0)) (LinearIsometryEquiv.refl ℂ H0)
  exact completionIso F

/-- Exactly the original three spatial factors: p-cut, 2q-cut, normalized SUM.
The harmless first complex unit is the fixed tensor unit convention. -/
def oneSpatial (y : Collar) : OneSpatial s hbar GN e v4 M hM :=
  C2CompletedHilbertTensor.pure (1 : ℂ)
    (nativeBulkEmbedding s hbar GN e v4 M hM (sharpFiber s hbar GN e v4 hv4 he false y))
    (nativeBulkEmbedding s hbar GN e v4 M hM (sharpFiber s hbar GN e v4 hv4 he true y))
    (nativeBulkEmbedding s hbar GN e v4 M hM (sharpMarker s hbar GN e v4 hv4 he y))

theorem oneSpatial_unit_erase (y : Collar) :
    spatialUnitErase s hbar GN e v4 M hM
      (oneSpatial s hbar GN e v4 hv4 he M hM y)=
      ((fun z : ((NativeH s hbar GN e v4 M hM ⊗[ℂ] NativeH s hbar GN e v4 M hM)
          ⊗[ℂ] NativeH s hbar GN e v4 M hM) => (z : UniformSpace.Completion ((NativeH s hbar GN e v4 M hM ⊗[ℂ] NativeH s hbar GN e v4 M hM)
          ⊗[ℂ] NativeH s hbar GN e v4 M hM)))
        (((nativeBulkEmbedding s hbar GN e v4 M hM
          (sharpFiber s hbar GN e v4 hv4 he false y)) ⊗ₜ[ℂ]
          (nativeBulkEmbedding s hbar GN e v4 M hM
          (sharpFiber s hbar GN e v4 hv4 he true y))) ⊗ₜ[ℂ]
          (nativeBulkEmbedding s hbar GN e v4 M hM
          (sharpMarker s hbar GN e v4 hv4 he y)))) := by
  simp (config := {congrConsts := false}) [spatialUnitErase,oneSpatial,C2CompletedHilbertTensor.pure,
    completionIso_coe,TensorProduct.congrIsometry_apply,TensorProduct.lidIsometry_apply]

theorem oneSpatial_norm (y : Collar) :
    ‖oneSpatial s hbar GN e v4 hv4 he M hM y‖=1 := by
  simp (config := {congrConsts := false}) only [oneSpatial,C2CompletedHilbertTensor.pure_norm,LinearIsometry.norm_map,
    sharpFiber_norm,sharpMarker_norm,norm_one,mul_one]

theorem oneSpatial_continuous :
    Continuous (oneSpatial s hbar GN e v4 hv4 he M hM) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  apply C2CompletedHilbertTensor.pure_tendsto tendsto_const_nhds
  · exact (nativeBulkEmbedding s hbar GN e v4 M hM).continuous.continuousAt.tendsto.comp
      (sharpFiber_continuous s hbar GN e v4 hv4 he false).continuousAt.tendsto
  · exact (nativeBulkEmbedding s hbar GN e v4 M hM).continuous.continuousAt.tendsto.comp
      (sharpFiber_continuous s hbar GN e v4 hv4 he true).continuousAt.tendsto
  · exact (nativeBulkEmbedding s hbar GN e v4 M hM).continuous.continuousAt.tendsto.comp
      (sharpMarker_continuous s hbar GN e v4 hv4 he).continuousAt.tendsto

end ActualSharpSymbols

/- The following bundle contains only Hilbert-space operations and their
ordinary laws. It carries no source, target density, or equality premise. -/
structure HilbertCarrier where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [innerSpace : InnerProductSpace ℂ carrier]
  [complete : CompleteSpace carrier]

attribute [instance] HilbertCarrier.normed HilbertCarrier.innerSpace HilbertCarrier.complete
instance : CoeSort HilbertCarrier Type := ⟨HilbertCarrier.carrier⟩
instance HilbertCarrier.realSpace (S : HilbertCarrier) : NormedSpace ℝ S :=
  NormedSpace.restrictScalars ℝ ℂ S
instance HilbertCarrier.realTower (S : HilbertCarrier) : IsScalarTower ℝ ℂ S :=
  RestrictScalars.isScalarTower ℝ ℂ S

def complexCarrier : HilbertCarrier where
  carrier := ℂ
  normed := inferInstance
  innerSpace := inferInstance
  complete := inferInstance

def tensorCarrier (S T : HilbertCarrier) : HilbertCarrier where
  carrier := HTensor S T
  normed := inferInstance
  innerSpace := inferInstance
  complete := inferInstance

def tensorPower (S : HilbertCarrier) : ℕ → HilbertCarrier :=
  Nat.rec complexCarrier (fun _ previous => tensorCarrier S previous)

def tensorPowerVector (S : HilbertCarrier) (v : S) : (n : ℕ) → tensorPower S n :=
  Nat.rec (motive := fun n => tensorPower S n) (1 : ℂ)
    (fun _ previous => tensor v previous)

theorem tensorPowerVector_norm (S : HilbertCarrier) (v : S) (hv : ‖v‖=1) :
    ∀ n,‖tensorPowerVector S v n‖=1 := by
  intro n
  induction n with
  | zero =>
    change ‖(1 : ℂ)‖ = 1
    exact norm_one
  | succ n hn =>
    change ‖tensor v (tensorPowerVector S v n)‖ = 1
    rw [tensor_norm,hv,hn,one_mul]

theorem tensorPowerVector_continuous {X : Type*} [TopologicalSpace X]
    (S : HilbertCarrier) (v : X → S) (hv : Continuous v) :
    ∀ n,Continuous (fun x => tensorPowerVector S (v x) n) := by
  intro n
  induction n with
  | zero => exact continuous_const
  | succ n hn =>
    exact (tensorCLM (H := S) (S := tensorPower S n)).continuous₂.comp (hv.prodMk hn)

section ActualPreparedParent
open P6703 D3CountingMatter
open SixBirdsQGGR.Literature
open ActualFiniteModeFockIdentification DimensionIndependentPhysicalSectors

private instance actualFockComplete : CompleteSpace Fock := by
  letI : ∀ k : ℕ,CompleteSpace (symmetricPower k) := fun k => symmetricComplete k
  change CompleteSpace (lp (fun k : ℕ => symmetricPower k) 2)
  exact lp.completeSpace

private abbrev actualObservableCStarAlgebra : CStarAlgebra Observable :=
  inferInstanceAs (CStarAlgebra (Fock →L[ℂ] Fock))
attribute [local instance] actualObservableCStarAlgebra
private instance actualObservableFunctionalCalculus :
    IsometricContinuousFunctionalCalculus ℝ Observable IsSelfAdjoint := inferInstance

/-- Expand the actual ORIGINAL sourceKet in its fixed boundary basis before
applying any spectral map or tracing any subsystem. -/
def sourceWordCoefficient (y : ℝ) :
    (n : ℕ) → Word (Q×Q) n → Word (Q×Q) n → ℂ :=
  Nat.rec (motive := fun n => Word (Q×Q) n → Word (Q×Q) n → ℂ)
    (fun _ _ => 1)
    (fun _ previous a b =>
      C2D3CompletedFieldReturn.sourceAmplitude (nativeParameter y)
        (originalBoundaryBasis.symm a.1,originalBoundaryBasis.symm b.1)*
          previous a.2 b.2)

theorem sourceWordCoefficient_eq (y : ℝ) : ∀ n a b,
    sourceWordCoefficient y n a b=originalTensorCoefficient y n a b := by
  intro n
  induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    intro a b
    change C2D3CompletedFieldReturn.sourceAmplitude (nativeParameter y)
      (originalBoundaryBasis.symm a.1,originalBoundaryBasis.symm b.1)*
        sourceWordCoefficient y n a.2 b.2 = _
    rw [ih]
    rfl

variable (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
  (he : |e|≤P6639.sourceInterval s hbar GN) (M : ℝ) (hM : 0 < M)

def actualSpatialCarrier : HilbertCarrier where
  carrier := OneSpatial s hbar GN e v4 M hM
  normed := inferInstance
  innerSpace := inferInstance
  complete := inferInstance

def actualSpatialWord (n : ℕ) (y : Collar) :
    tensorPower (actualSpatialCarrier s hbar GN e v4 M hM) n :=
  tensorPowerVector (actualSpatialCarrier s hbar GN e v4 M hM)
    (oneSpatial s hbar GN e v4 hv4 he M hM y) n

theorem actualSpatialWord_norm (n : ℕ) (y : Collar) :
    ‖actualSpatialWord s hbar GN e v4 hv4 he M hM n y‖=1 :=
  tensorPowerVector_norm _ _ (oneSpatial_norm s hbar GN e v4 hv4 he M hM y) n

theorem actualSpatialWord_continuous (n : ℕ) :
    Continuous (actualSpatialWord s hbar GN e v4 hv4 he M hM n) :=
  tensorPowerVector_continuous _ _
    (oneSpatial_continuous s hbar GN e v4 hv4 he M hM) n

def spectralCollar (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) : C(spectrum ℝ A,Collar) :=
  ⟨fun k => ⟨(k : ℝ)/(n : ℝ),abs_le.mp (actual_spectral_collar A n hn hscale k)⟩,
    Continuous.subtype_mk (continuous_subtype_val.div_const _) _⟩

/-- Literal original three-cut spatial word on the actual physical volume.
Only n varies; no spectral measure chosen from a prepared state is used. -/
def actualSpatialSymbol (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) :
    C(spectrum ℝ A,tensorPower (actualSpatialCarrier s hbar GN e v4 M hM) n) :=
  ⟨fun k => actualSpatialWord s hbar GN e v4 hv4 he M hM n
      (spectralCollar A n hn hscale k),
    (actualSpatialWord_continuous s hbar GN e v4 hv4 he M hM n).comp
      (spectralCollar A n hn hscale).continuous⟩

theorem actualSpatialSymbol_norm (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (k : spectrum ℝ A) :
    ‖actualSpatialSymbol s hbar GN e v4 hv4 he M hM A n hn hscale k‖=1 :=
  actualSpatialWord_norm s hbar GN e v4 hv4 he M hM n _

def actualSpatialIsometry (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    Fock →ₗᵢ[ℂ] HTensor Fock (tensorPower (actualSpatialCarrier s hbar GN e v4 M hM) n) :=
  spectralIsometry A hA (actualSpatialSymbol s hbar GN e v4 hv4 he M hM A n hn hscale)
    (actualSpatialSymbol_norm s hbar GN e v4 hv4 he M hM A n hn hscale)

/-- The original full conditional Schmidt coefficient, computed independently
by originalTensorCoefficient, multiplying all of the actual spatial factors.
The continuous representation is proved against that literal coefficient next. -/
def originalPreparedColumnSymbol (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ))
    (u : Word (Q×Q) n × Word (Q×Q) n) :
    C(spectrum ℝ A,tensorPower (actualSpatialCarrier s hbar GN e v4 M hM) n) :=
  (if u.1=u.2 then actualAmplitude A n hn hscale u.1 else 0) •
    actualSpatialSymbol s hbar GN e v4 hv4 he M hM A n hn hscale

/-- Actual original conditional-column equation. This earns the application
of the spectral extension to the specified P6609 preparation, instead of
supplying its desired material Gram as an assumption. -/
theorem original_prepared_column_symbol (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ))
    (u : Word (Q×Q) n × Word (Q×Q) n) (k : spectrum ℝ A) :
    originalPreparedColumnSymbol s hbar GN e v4 hv4 he M hM A n hn hscale u k=
      sourceWordCoefficient ((k : ℝ)/(n : ℝ)) n u.1 u.2 •
        actualSpatialWord s hbar GN e v4 hv4 he M hM n (spectralCollar A n hn hscale k) := by
  rw [sourceWordCoefficient_eq,original_tensor_coefficient]
  by_cases hu : u.1=u.2
  · delta originalPreparedColumnSymbol
    delta P6703.actualAmplitude
    simp (config := {congrConsts := false}) only [if_pos hu,ContinuousMap.smul_apply',
      actualSpatialSymbol,ContinuousMap.coe_mk,actualWord,
      wordFunction_apply,actualOneBlock]
    rfl
  · simp (config := {congrConsts := false}) [originalPreparedColumnSymbol,hu]

/-- The actual complete P6609 prepared parent in its fixed finite material
basis is defined by completion of its ORIGINAL conditional columns. Field and
ALL 3n spatial factors remain in each column; no dephasing occurs here. -/
def originalPreparedColumn (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ))
    (u : Word (Q×Q) n × Word (Q×Q) n) :
    HTensor Fock (tensorPower (actualSpatialCarrier s hbar GN e v4 M hM) n) :=
  spectralVector A hA (P6648.stateFock s e)
    (originalPreparedColumnSymbol s hbar GN e v4 hv4 he M hM A n hn hscale u)

theorem original_prepared_column_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ))
    (u : Word (Q×Q) n × Word (Q×Q) n) :
    originalPreparedColumn s hbar GN e v4 hv4 he M hM A hA n hn hscale u=
      actualSpatialIsometry s hbar GN e v4 hv4 he M hM A hA n hn hscale
        (actualParentColumn s A hA n hn hscale e u) := by
  by_cases hu : u.1=u.2
  · simp (config := {congrConsts := false}) only [originalPreparedColumn,originalPreparedColumnSymbol,if_pos hu,
      actualParentColumn,actualSpatialIsometry,spectralIsometry]
    exact spectralVector_scalar_naturality A hA _ _ _
  · simp (config := {congrConsts := false}) only [originalPreparedColumn,originalPreparedColumnSymbol,if_neg hu,
      zero_smul,map_zero,actualParentColumn]

def originalPreparedGram (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :=
  (Matrix.gram ℂ (originalPreparedColumn s hbar GN e v4 hv4 he M hM A hA n hn hscale)).transpose

/-- Full transpose-Gram equality at EACH e, before differentiating. In
particular the material offdiagonals are retained, not only probabilities. -/
theorem original_prepared_full_gram_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    originalPreparedGram s hbar GN e v4 hv4 he M hM A hA n hn hscale=
      actualParentGram s A hA n hn hscale e := by
  ext u v
  change inner ℂ (originalPreparedColumn s hbar GN e v4 hv4 he M hM A hA n hn hscale v)
    (originalPreparedColumn s hbar GN e v4 hv4 he M hM A hA n hn hscale u)=_
  rw [original_prepared_column_return,original_prepared_column_return]
  exact (actualSpatialIsometry s hbar GN e v4 hv4 he M hM A hA n hn hscale).inner_map_map _ _

def originalPreparedDensity (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    Density (Word (Q×Q) n × Word (Q×Q) n) where
  matrix := originalPreparedGram s hbar GN e v4 hv4 he M hM A hA n hn hscale
  positive := by rw [original_prepared_full_gram_return]; exact actual_parent_positive s A hA n hn hscale e
  trace_one := by rw [original_prepared_full_gram_return]; exact actual_parent_trace_one s A hA n hn hscale e

theorem original_prepared_density_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    originalPreparedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale=
      actualProbeDensity s A hA n hn hscale e := by
  have hm := original_prepared_full_gram_return s hbar GN e v4 hv4 he M hM A hA n hn hscale
  cases hρ : originalPreparedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale with
  | mk X hX htr =>
    cases hσ : actualProbeDensity s A hA n hn hscale e with
    | mk Y hY hty =>
      have hX : originalPreparedGram s hbar GN e v4 hv4 he M hM A hA n hn hscale=X :=
        congrArg Density.matrix hρ
      have hY' : actualParentGram s A hA n hn hscale e=Y :=
        congrArg Density.matrix hσ
      have hXY : X=Y := hX.symm.trans (hm.trans hY')
      cases hXY
      rfl

/-- Actual pure parent, in the fixed regrouping material / (field,3n spatial).
This is a vector in the completed tensor, rather than a density populated
with a target matrix. Both original material registers are retained. -/
def originalPreparedVector (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    HTensor (EuclideanSpace ℂ (Word (Q×Q) n × Word (Q×Q) n))
      (HTensor Fock (tensorPower (actualSpatialCarrier s hbar GN e v4 M hM) n)) :=
  ∑ u,tensor (EuclideanSpace.single u (1 : ℂ))
    (originalPreparedColumn s hbar GN e v4 hv4 he M hM A hA n hn hscale u)

/-- The constructed vectors ARE the environmental columns of the actual
retained pure parent: equality is tested against every environmental vector. -/
theorem original_prepared_vector_column (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ))
    (u : Word (Q×Q) n × Word (Q×Q) n)
    (ξ : HTensor Fock (tensorPower (actualSpatialCarrier s hbar GN e v4 M hM) n)) :
    inner ℂ (tensor (EuclideanSpace.single u (1 : ℂ)) ξ)
      (originalPreparedVector s hbar GN e v4 hv4 he M hM A hA n hn hscale)=
        inner ℂ ξ (originalPreparedColumn s hbar GN e v4 hv4 he M hM A hA n hn hscale u) := by
  simp (config := {congrConsts := false}) [originalPreparedVector,inner_sum,tensor_inner,
    EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]

theorem original_prepared_vector_norm (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    ‖originalPreparedVector s hbar GN e v4 hv4 he M hM A hA n hn hscale‖=1 := by
  have ht := (originalPreparedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale).trace_one
  have hr := congrArg Complex.re ht
  have hnrm : ‖originalPreparedVector s hbar GN e v4 hv4 he M hM A hA n hn hscale‖^2=1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    simpa (config := {congrConsts := false}) only [originalPreparedVector,sum_inner,inner_sum,tensor_inner,
      EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,
      apply_ite,map_one,map_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true,originalPreparedDensity,originalPreparedGram,
      Matrix.trace,Matrix.diag,Matrix.transpose_apply,Matrix.gram_apply] using hr
  nlinarith [norm_nonneg
    (originalPreparedVector s hbar GN e v4 hv4 he M hM A hA n hn hscale)]

end ActualPreparedParent

/- Reused from P6709: exact all-n internal word algebra, unchanged.
Its ACTUAL native applicability is supplied by the constructed parent above. -/
namespace MaterialRegroup
open P6703 D3CountingMatter

def splitWord : (n : ℕ) → Word (Q×Q) n → Word Q n × Word Q n :=
  Nat.rec (motive := fun n => Word (Q×Q) n → Word Q n × Word Q n)
    (fun _ => ((),()))
    (fun _ previous a => ((a.1.1,(previous a.2).1),(a.1.2,(previous a.2).2)))

def zipWord : (n : ℕ) → Word Q n × Word Q n → Word (Q×Q) n :=
  Nat.rec (motive := fun n => Word Q n × Word Q n → Word (Q×Q) n)
    (fun _ => ())
    (fun _ previous a => ((a.1.1,a.2.1),previous (a.1.2,a.2.2)))

theorem zip_split : ∀ n a,zipWord n (splitWord n a)=a := by
  intro n
  induction n with
  | zero => intro a; cases a; rfl
  | succ n ih =>
    intro a
    change (a.1,zipWord n (splitWord n a.2)) = a
    rw [ih]
    rfl

theorem split_zip : ∀ n a,splitWord n (zipWord n a)=a := by
  intro n
  induction n with
  | zero => rintro ⟨⟨⟩,⟨⟩⟩; rfl
  | succ n ih =>
    rintro ⟨⟨i,a⟩,⟨g,b⟩⟩
    change ((i,(splitWord n (zipWord n (a,b))).1),
      (g,(splitWord n (zipWord n (a,b))).2)) = ((i,a),(g,b))
    rw [ih]

def wordRegroup (n : ℕ) : Word (Q×Q) n ≃ Word Q n × Word Q n where
  toFun := splitWord n
  invFun := zipWord n
  left_inv := zip_split n
  right_inv := split_zip n

theorem original_word_probability_split (y : ℝ) : ∀ n a,
    wordProbability (originalProbability .boundary y) n (zipWord n a)=
      wordProbability (originalProbability .bulk y) n a.1*
        wordProbability (originalProbability .area y) n a.2 := by
  intro n
  induction n with
  | zero => intro a; simp (config := {congrConsts := false}) [zipWord,wordProbability]
  | succ n ih =>
    intro a
    change originalProbability .boundary y (a.1.1,a.2.1)*
      wordProbability (originalProbability .boundary y) n (zipWord n (a.1.2,a.2.2)) =
      (originalProbability .bulk y a.1.1*
        wordProbability (originalProbability .bulk y) n a.1.2)*
      (originalProbability .area y a.2.1*
        wordProbability (originalProbability .area y) n a.2.2)
    rw [ih]
    change (weight (nativeParameter y).2 a.1.1*weight (nativeParameter y).1 a.2.1)*
      (_*_) = _
    simp (config := {congrConsts := false}) only [originalProbability]
    ring

theorem actual_word_regroup (A : Observable) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (a : Word Q n × Word Q n) :
    actualWord .boundary A n hn hscale (zipWord n a)=
      actualWord .bulk A n hn hscale a.1*actualWord .area A n hn hscale a.2 := by
  ext k
  simp (config := {congrConsts := false}) only [actualWord,wordFunction_apply,actualOneBlock,ContinuousMap.mul_apply]
  exact original_word_probability_split _ n a

/-- Actual boundary density from the original coherent CFC/Gram parent.
This is an existing constructed density, not separately postulated marginals. -/
def actualRegroupedDensity (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) : Density (Word Q n × Word Q n) :=
  (actualProbeDensity s A hA n hn hscale e).marginalRight.reindex (wordRegroup n)

theorem actual_regrouped_matrix (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    (actualRegroupedDensity s A hA n hn hscale e).matrix=Matrix.diagonal
      (fun a => (actualExpectation s A hA e
        (actualWord .bulk A n hn hscale a.1*actualWord .area A n hn hscale a.2) : ℂ)) := by
  change (partialTraceRight (actualParentGram s A hA n hn hscale e)).submatrix
    (wordRegroup n).symm (wordRegroup n).symm=_
  rw [actual_parent_material_partial_trace]
  ext a b
  by_cases hab : a=b
  · subst b
    simp (config := {congrConsts := false}) only [mixtureMatrix,Matrix.submatrix_apply,Matrix.diagonal_apply_eq]
    change (actualExpectation s A hA e
      (actualWord .boundary A n hn hscale (zipWord n a)) : ℂ) = _
    rw [actual_word_regroup]
  · have hi : (wordRegroup n).symm a≠(wordRegroup n).symm b :=
      fun h => hab ((wordRegroup n).symm.injective h)
    simp (config := {congrConsts := false}) [mixtureMatrix,Matrix.submatrix_apply,Matrix.diagonal_apply,hab,hi]

theorem actual_bulk_partial_trace (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    (actualRegroupedDensity s A hA n hn hscale e).marginalRight.matrix=
      mixtureMatrix (actualExpectation s A hA e) (actualWord .bulk A n hn hscale) := by
  change partialTraceRight (actualRegroupedDensity s A hA n hn hscale e).matrix=_
  rw [actual_regrouped_matrix]
  ext i j
  by_cases hij : i=j
  · subst j
    simp (config := {congrConsts := false}) only [partialTraceRight,Matrix.diagonal_apply_eq,mixtureMatrix]
    rw [← Complex.ofReal_sum,← map_sum]
    congr 1
    rw [← Finset.mul_sum]
    have hnA : ∑ g,actualWord .area A n hn hscale g=1 := by
      apply wordFunction_normalized
      ext k
      exact original_probability_normalized .area _
    simpa (config := {congrConsts := false}) only [mul_one] using congrArg
      (fun z : C(spectrum ℝ A,ℝ) => actualExpectation s A hA e
        (actualWord .bulk A n hn hscale i*z)) hnA
  · simp (config := {congrConsts := false}) [partialTraceRight,Matrix.diagonal_apply,hij,mixtureMatrix]

theorem actual_area_partial_trace (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    ((actualRegroupedDensity s A hA n hn hscale e).reindex
      (Equiv.prodComm _ _)).marginalRight.matrix=
      mixtureMatrix (actualExpectation s A hA e) (actualWord .area A n hn hscale) := by
  change partialTraceRight ((actualRegroupedDensity s A hA n hn hscale e).matrix.submatrix
    (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm)=_
  rw [actual_regrouped_matrix]
  ext i j
  by_cases hij : i=j
  · subst j
    simp (config := {congrConsts := false}) only [partialTraceRight,Matrix.submatrix_apply,Equiv.prodComm_symm,
      Equiv.prodComm_apply,Matrix.diagonal_apply_eq,mixtureMatrix]
    rw [← Complex.ofReal_sum,← map_sum]
    congr 1
    change actualExpectation s A hA e
      (∑ x,actualWord .bulk A n hn hscale x*actualWord .area A n hn hscale i) = _
    rw [← Finset.sum_mul]
    have hnB : ∑ m,actualWord .bulk A n hn hscale m=1 := by
      apply wordFunction_normalized
      ext k
      exact original_probability_normalized .bulk _
    simpa (config := {congrConsts := false}) only [one_mul] using congrArg
      (fun z : C(spectrum ℝ A,ℝ) => actualExpectation s A hA e
        (z*actualWord .area A n hn hscale i)) hnB
  · simp (config := {congrConsts := false}) [partialTraceRight,Matrix.submatrix_apply,Matrix.diagonal_apply,hij,mixtureMatrix]

theorem actual_bulk_entropy (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    vonNeumannEntropy (actualRegroupedDensity s A hA n hn hscale e).marginalRight.matrix=
      actualMaterialEntropy .bulk s A hA n hn hscale e := by
  rw [actual_bulk_partial_trace]
  rfl

theorem actual_area_entropy (s : P6614.SpinTwoSource) (A : Observable)
    (hA : IsSelfAdjoint A) (n : ℕ) (hn : 0<n)
    (hscale : 40*‖A‖≤(n : ℝ)) (e : ℝ) :
    vonNeumannEntropy ((actualRegroupedDensity s A hA n hn hscale e).reindex
      (Equiv.prodComm _ _)).marginalRight.matrix=
      actualMaterialEntropy .area s A hA n hn hscale e := by
  rw [actual_area_partial_trace]
  rfl

end MaterialRegroup

section ActualRegroupedReturn
open P6703 D3CountingMatter MaterialRegroup
variable (s : P6614.SpinTwoSource) (hbar GN e v4 : ℝ) (hv4 : 0 < v4)
  (he : |e|≤P6639.sourceInterval s hbar GN) (M : ℝ) (hM : 0 < M)

def originalRegroupedDensity (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    Density (Word Q n × Word Q n) :=
  (originalPreparedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale).marginalRight.reindex
    (wordRegroup n)

theorem original_regrouped_density_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale=
      actualRegroupedDensity s A hA n hn hscale e := by
  unfold originalRegroupedDensity
  rw [original_prepared_density_return]
  rfl

/-- The actual correlated joint boundary state; the common k is never
replaced by independent averages E(Q_i)E(G_g). -/
theorem original_regrouped_boundary_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    (originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale).matrix=
      Matrix.diagonal (fun a => (actualExpectation s A hA e
        (actualWord .bulk A n hn hscale a.1*actualWord .area A n hn hscale a.2) : ℂ)) := by
  rw [original_regrouped_density_return]
  exact actual_regrouped_matrix s A hA n hn hscale e

theorem original_bulk_partial_trace_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    (originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale).marginalRight.matrix=
      mixtureMatrix (actualExpectation s A hA e) (actualWord .bulk A n hn hscale) := by
  rw [original_regrouped_density_return]
  exact actual_bulk_partial_trace s A hA n hn hscale e

theorem original_area_partial_trace_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    ((originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale).reindex
      (Equiv.prodComm _ _)).marginalRight.matrix=
      mixtureMatrix (actualExpectation s A hA e) (actualWord .area A n hn hscale) := by
  rw [original_regrouped_density_return]
  exact actual_area_partial_trace s A hA n hn hscale e

theorem original_bulk_entropy_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    vonNeumannEntropy
      (originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale).marginalRight.matrix=
      actualMaterialEntropy .bulk s A hA n hn hscale e := by
  rw [original_bulk_partial_trace_return]
  rfl

theorem original_area_entropy_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    vonNeumannEntropy
      ((originalRegroupedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale).reindex
        (Equiv.prodComm _ _)).marginalRight.matrix=
      actualMaterialEntropy .area s A hA n hn hscale e := by
  rw [original_area_partial_trace_return]
  rfl

theorem original_boundary_entropy_return (A : Observable) (hA : IsSelfAdjoint A)
    (n : ℕ) (hn : 0<n) (hscale : 40*‖A‖≤(n : ℝ)) :
    vonNeumannEntropy
      (originalPreparedDensity s hbar GN e v4 hv4 he M hM A hA n hn hscale).marginalRight.matrix=
      actualMaterialEntropy .boundary s A hA n hn hscale e := by
  rw [original_prepared_density_return]
  exact actual_probe_boundary_entropy s A hA n hn hscale e

end ActualRegroupedReturn

end SixBirdsQGGR.Continuum.P6712

end
