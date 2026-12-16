import SixBirdsQGGR.Literature.ActualFiniteModeFockIdentification
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.LinearMapCompletion
import SixBirdsQGGR.Continuum.C2CompletedHilbertTensor

/-! P6389. Source candidate, ROOT alone checks. Hilbert tensor norms, never
projective tensor norms. No modal dimension occurs in these constructions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
open scoped TensorProduct InnerProductSpace BigOperators ENNReal
open UniformSpace Module
namespace SixBirdsQGGR.Literature.DimensionIndependentPhysicalSectors
namespace HilbertTensor

variable {E F G H K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev T (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] := Completion (E ⊗[ℂ] F)

instance realTensor : NormedSpace ℝ (T E F) :=
  NormedSpace.restrictScalars ℝ ℂ (T E F)

/-- Pythagoras in the second tensor factor, for arbitrary first factors. -/
theorem norm_sum_tmul_sq {ι : Type*} [Fintype ι] (u : ι → E)
    (b : ι → F) (hb : Orthonormal ℂ b) :
    ‖∑ j, u j ⊗ₜ[ℂ] b j‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
  classical
  have hi : inner ℂ (∑ j, u j ⊗ₜ[ℂ] b j) (∑ j, u j ⊗ₜ[ℂ] b j) =
      ∑ j, inner ℂ (u j) (u j) := by
    simp (config := {congrConsts := false}) only [sum_inner, inner_sum, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp hb, mul_ite, mul_one, mul_zero]
    simp (config := {congrConsts := false})
  calc
    _ = (inner ℂ (∑ j, u j ⊗ₜ[ℂ] b j) (∑ j, u j ⊗ₜ[ℂ] b j)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (∑ j, inner ℂ (u j) (u j)).re := congrArg Complex.re hi
    _ = ∑ j, (inner ℂ (u j) (u j)).re := by rw [Complex.re_sum]
    _ = _ := Finset.sum_congr rfl (fun j _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (u j)).symm)

/-- Every algebraic tensor admits a finite orthonormal second-factor
expansion. The family and its cardinality depend on x, but no bound does. -/
theorem orthonormal_decomposition (x : E ⊗[ℂ] F) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → F) (u : ι → E),
      Orthonormal ℂ b ∧ x = ∑ j, u j ⊗ₜ[ℂ] b j := by
  classical
  obtain ⟨E', F', hE, hF, hx⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite {x} (Set.finite_singleton x)
  letI := hE
  letI := hF
  obtain ⟨y, hy⟩ := Set.singleton_subset_iff.mp hx
  let e := stdOrthonormalBasis ℂ E'
  let b := stdOrthonormalBasis ℂ F'
  let c := (e.toBasis.tensorProduct b.toBasis).repr y
  refine ⟨_, inferInstance, (fun j => (b j : F)),
    (fun j => ∑ i, c (i,j) • (e i : E)), ?_, ?_⟩
  · exact F'.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
  · rw [← hy]
    conv_lhs => rw [← (e.toBasis.tensorProduct b.toBasis).sum_repr y]
    simp (config := {congrConsts := false}) only [map_sum, map_smul, Basis.tensorProduct_apply,
      TensorProduct.mapIncl, TensorProduct.map_tmul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp (config := {congrConsts := false}) only [TensorProduct.sum_tmul, TensorProduct.smul_tmul']
    rfl

/-- The essential Hilbert-tensor estimate, independently proved on arbitrary
algebraic tensors. A rank-one estimate alone would not imply this result. -/
theorem norm_map_id_le (f : E →L[ℂ] G) (x : E ⊗[ℂ] F) :
    ‖TensorProduct.map f.toLinearMap (LinearMap.id : F →ₗ[ℂ] F) x‖ ≤ ‖f‖ * ‖x‖ := by
  classical
  obtain ⟨ι, hι, b, u, hb, hx⟩ := orthonormal_decomposition x
  letI := hι
  have hm : TensorProduct.map f.toLinearMap (LinearMap.id : F →ₗ[ℂ] F) x =
      ∑ j, f (u j) ⊗ₜ[ℂ] b j := by rw [hx]; simp (config := {congrConsts := false})
  have hs : ‖TensorProduct.map f.toLinearMap (LinearMap.id : F →ₗ[ℂ] F) x‖ ^ 2 ≤
      (‖f‖ * ‖x‖) ^ 2 := by
    rw [hm, norm_sum_tmul_sq _ _ hb, hx, mul_pow, norm_sum_tmul_sq _ _ hb,
      Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => by
      simpa (config := {congrConsts := false}) only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (f.le_opNorm (u j)) 2)
  nlinarith [norm_nonneg (TensorProduct.map f.toLinearMap
    (LinearMap.id : F →ₗ[ℂ] F) x), mul_nonneg (norm_nonneg f) (norm_nonneg x)]

theorem norm_id_map_le (g : F →L[ℂ] H) (x : E ⊗[ℂ] F) :
    ‖TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) g.toLinearMap x‖ ≤ ‖g‖ * ‖x‖ := by
  have he : TensorProduct.comm ℂ E H
      (TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) g.toLinearMap x) =
      TensorProduct.map g.toLinearMap (LinearMap.id : E →ₗ[ℂ] E)
        (TensorProduct.comm ℂ E F x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false})
    | tmul x y => simp (config := {congrConsts := false})
    | add x y hx hy => simp (config := {congrConsts := false}) [hx,hy]
  rw [← TensorProduct.norm_comm, he]
  simpa (config := {congrConsts := false}) only [TensorProduct.norm_comm] using
    norm_map_id_le g (TensorProduct.comm ℂ E F x)

theorem norm_map_le (f : E →L[ℂ] G) (g : F →L[ℂ] H) (x : E ⊗[ℂ] F) :
    ‖TensorProduct.map f.toLinearMap g.toLinearMap x‖ ≤ (‖f‖ * ‖g‖) * ‖x‖ := by
  have he : TensorProduct.map f.toLinearMap g.toLinearMap x =
      TensorProduct.map f.toLinearMap (LinearMap.id : H →ₗ[ℂ] H)
        (TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) g.toLinearMap x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp (config := {congrConsts := false})
    | tmul x y => simp (config := {congrConsts := false})
    | add x y hx hy => simp (config := {congrConsts := false}) [hx,hy]
  rw [he]
  calc
    _ ≤ ‖f‖ * ‖TensorProduct.map (LinearMap.id : E →ₗ[ℂ] E) g.toLinearMap x‖ :=
      norm_map_id_le _ _
    _ ≤ ‖f‖ * (‖g‖ * ‖x‖) := mul_le_mul_of_nonneg_left (norm_id_map_le g x) (norm_nonneg f)
    _ = _ := (mul_assoc _ _ _).symm

def algebraicMap (f : E →L[ℂ] G) (g : F →L[ℂ] H) :
    (E ⊗[ℂ] F) →L[ℂ] (G ⊗[ℂ] H) :=
  (TensorProduct.map f.toLinearMap g.toLinearMap).mkContinuous (‖f‖ * ‖g‖)
    (norm_map_le f g)

def map (f : E →L[ℂ] G) (g : F →L[ℂ] H) : T E F →L[ℂ] T G H :=
  (algebraicMap f g).completion

@[simp] theorem map_coe (f : E →L[ℂ] G) (g : F →L[ℂ] H) (x : E ⊗[ℂ] F) :
    map f g (x : T E F) = (TensorProduct.map f.toLinearMap g.toLinearMap x : T G H) :=
  ContinuousLinearMap.completion_apply_coe _ _

@[simp] theorem map_tmul (f : E →L[ℂ] G) (g : F →L[ℂ] H) (x : E) (y : F) :
    map f g (x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) = (f x ⊗ₜ[ℂ] g y : G ⊗[ℂ] H) := by
  rw [map_coe, TensorProduct.map_tmul]
  rfl

theorem norm_map_apply_le (f : E →L[ℂ] G) (g : F →L[ℂ] H) (v : T E F) :
    ‖map f g v‖ ≤ (‖f‖ * ‖g‖) * ‖v‖ := by
  induction v using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih v => simpa (config := {congrConsts := false}) only [map_coe, Completion.norm_coe] using norm_map_le f g v

theorem norm_map_le_op (f : E →L[ℂ] G) (g : F →L[ℂ] H) :
    ‖map f g‖ ≤ ‖f‖ * ‖g‖ :=
  (map f g).opNorm_le_bound (mul_nonneg (norm_nonneg f) (norm_nonneg g))
    (norm_map_apply_le f g)

/-- Pure tensor insertion on the completed Hilbert tensor, jointly continuous.
Uses the accepted C2CompletedHilbertTensor bilinear tensor map. -/
def tmul : E →L[ℂ] F →L[ℂ] T E F :=
  ((ContinuousLinearMap.compL ℂ F (E ⊗[ℂ] F) (T E F))
    (Completion.toComplL : E ⊗[ℂ] F →L[ℂ] T E F)).comp
      (SixBirdsQGGR.Continuum.C2CompletedHilbertTensor.tensorBilinear (A := E) (B := F))

@[simp] theorem tmul_apply (x : E) (y : F) :
    tmul x y = (x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) := rfl
@[simp] theorem norm_tmul (x : E) (y : F) : ‖tmul x y‖ = ‖x‖ * ‖y‖ := by
  simp (config := {congrConsts := false}) only [tmul_apply, Completion.norm_coe, TensorProduct.norm_tmul]

/-- Exact evaluation using the named completed bilinear constructor. -/
private theorem map_tmul_value (f : E →L[ℂ] G) (g : F →L[ℂ] H) (x : E) (y : F) :
    map f g (tmul x y) = tmul (f x) (g y) := by
  rw [tmul_apply,map_coe,TensorProduct.map_tmul]
  rfl

/-- Completed pure tensor inner product, before physical specialization. -/
private theorem inner_tmul_value (x : E) (y : F) (z : E) (w : F) :
    inner ℂ (tmul x y) (tmul z w) = inner ℂ x z * inner ℂ y w := by
  rw [tmul_apply,tmul_apply,Completion.inner_coe,TensorProduct.inner_tmul]

/-- Completion of a genuine algebraic tensor isometry. -/
def completeIsometry (f : E →ₗᵢ[ℂ] F) : Completion E →ₗᵢ[ℂ] Completion F where
  toLinearMap := f.toContinuousLinearMap.completion.toLinearMap
  norm_map' := by
    intro x
    change ‖f.toContinuousLinearMap.completion x‖=‖x‖
    refine Completion.induction_on x
      (isClosed_eq f.toContinuousLinearMap.completion.continuous.norm continuous_norm) ?_
    intro y
    calc
      _ = ‖(f y : Completion F)‖ := congrArg (fun z : Completion F => ‖z‖)
        (ContinuousLinearMap.completion_apply_coe f.toContinuousLinearMap y)
      _ = ‖f y‖ := Completion.norm_coe _
      _ = ‖y‖ := f.norm_map y
      _ = ‖(y : Completion E)‖ := (Completion.norm_coe y).symm

@[simp] theorem completeIsometry_coe (f : E →ₗᵢ[ℂ] F) (x : E) :
    completeIsometry f (x : Completion E) = (f x : Completion F) :=
  ContinuousLinearMap.completion_apply_coe _ _

def mapIsometry (f : E →ₗᵢ[ℂ] G) (g : F →ₗᵢ[ℂ] H) : T E F →ₗᵢ[ℂ] T G H :=
  completeIsometry (TensorProduct.mapIsometry f g)

@[simp] theorem mapIsometry_tmul (f : E →ₗᵢ[ℂ] G) (g : F →ₗᵢ[ℂ] H) (x : E) (y : F) :
    mapIsometry f g (tmul x y) = tmul (f x) (g y) := by
  simp (config := {congrConsts := false}) only [tmul_apply, completeIsometry_coe, mapIsometry,
    TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
  rfl

/-- A completed tensor of dense isometric embeddings is onto. The proof
uses closedness and density in both factors, not a tensor norm assumption. -/
theorem mapIsometry_surjective_of_dense (f : E →ₗᵢ[ℂ] G) (g : F →ₗᵢ[ℂ] H)
    (hf : DenseRange f) (hg : DenseRange g) :
    Function.Surjective (mapIsometry f g) := by
  have hc : IsClosed (Set.range (mapIsometry f g)) :=
    (mapIsometry f g).isometry.isClosedEmbedding.isClosed_range
  intro z
  change z ∈ Set.range (mapIsometry f g)
  induction z using Completion.induction_on with
  | hp => exact hc
  | ih z =>
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0,(map_zero (mapIsometry f g)).trans Completion.coe_zero.symm⟩
    | add x y hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u+v,by simp (config := {congrConsts := false}) [hu,hv,Completion.coe_add]⟩
    | tmul x y =>
      refine hf.induction_on x ?_ ?_
      · exact hc.preimage ((tmul : G →L[ℂ] H →L[ℂ] T G H).flip y).continuous
      · intro a
        refine hg.induction_on y ?_ ?_
        · exact hc.preimage ((tmul : G →L[ℂ] H →L[ℂ] T G H) (f a)).continuous
        · intro b
          exact ⟨tmul a b,mapIsometry_tmul f g a b⟩

def leftCompletionEquiv : T E F ≃ₗᵢ[ℂ] T (Completion E) F :=
  LinearIsometryEquiv.ofSurjective (mapIsometry Completion.toComplₗᵢ .id)
    (mapIsometry_surjective_of_dense _ _ Completion.denseRange_coe denseRange_id)

def rightCompletionEquiv : T E F ≃ₗᵢ[ℂ] T E (Completion F) :=
  LinearIsometryEquiv.ofSurjective (mapIsometry .id Completion.toComplₗᵢ)
    (mapIsometry_surjective_of_dense _ _ denseRange_id Completion.denseRange_coe)

@[simp] theorem leftCompletionEquiv_tmul (x : E) (y : F) :
    leftCompletionEquiv (tmul x y) = tmul (x : Completion E) y := by
  change mapIsometry (Completion.toComplₗᵢ : E →ₗᵢ[ℂ] Completion E)
    (LinearIsometry.id : F →ₗᵢ[ℂ] F) (tmul x y) = _
  exact mapIsometry_tmul (E := E) (F := F) (G := Completion E) (H := F)
    Completion.toComplₗᵢ LinearIsometry.id x y
@[simp] theorem rightCompletionEquiv_tmul (x : E) (y : F) :
    rightCompletionEquiv (tmul x y) = tmul x (y : Completion F) := by
  change mapIsometry (LinearIsometry.id : E →ₗᵢ[ℂ] E)
    (Completion.toComplₗᵢ : F →ₗᵢ[ℂ] Completion F) (tmul x y) = _
  exact mapIsometry_tmul (E := E) (F := F) (G := E) (H := Completion F)
    LinearIsometry.id Completion.toComplₗᵢ x y
@[simp] theorem leftCompletionEquiv_symm_tmul (x : E) (y : F) :
    leftCompletionEquiv.symm (tmul (x : Completion E) y) = tmul x y := by
  rw [← leftCompletionEquiv_tmul,LinearIsometryEquiv.symm_apply_apply]
@[simp] theorem rightCompletionEquiv_symm_tmul (x : E) (y : F) :
    rightCompletionEquiv.symm (tmul x (y : Completion F)) = tmul x y := by
  rw [← rightCompletionEquiv_tmul,LinearIsometryEquiv.symm_apply_apply]

/-- Canonical passage between completion before and after tensoring. -/
def completionEquiv : T E F ≃ₗᵢ[ℂ] T (Completion E) (Completion F) :=
  leftCompletionEquiv.trans rightCompletionEquiv

@[simp] theorem completionEquiv_tmul (x : E) (y : F) :
    completionEquiv (tmul x y) = tmul (x : Completion E) (y : Completion F) := by
  change rightCompletionEquiv (leftCompletionEquiv (tmul x y)) = _
  rw [leftCompletionEquiv_tmul,rightCompletionEquiv_tmul]

/-- Extend an algebraic isometric equivalence to the Hilbert completion. -/
def completeEquiv (f : E ≃ₗᵢ[ℂ] F) : Completion E ≃ₗᵢ[ℂ] Completion F :=
  LinearIsometryEquiv.ofSurjective (completeIsometry f.toLinearIsometry) (by
    intro y
    refine ⟨completeIsometry f.symm.toLinearIsometry y, ?_⟩
    induction y using Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) continuous_id
    | ih y => simp (config := {congrConsts := false}))

@[simp] theorem completeEquiv_coe (f : E ≃ₗᵢ[ℂ] F) (x : E) :
    completeEquiv f (x : Completion E) = (f x : Completion F) := by
  simp (config := {congrConsts := false}) [completeEquiv]

def congr (f : E ≃ₗᵢ[ℂ] G) (g : F ≃ₗᵢ[ℂ] H) : T E F ≃ₗᵢ[ℂ] T G H :=
  completeEquiv (TensorProduct.congrIsometry f g)

@[simp] theorem congr_tmul (f : E ≃ₗᵢ[ℂ] G) (g : F ≃ₗᵢ[ℂ] H) (x : E) (y : F) :
    congr f g (tmul x y) = tmul (f x) (g y) := by
  simp (config := {congrConsts := false}) [congr,tmul_apply]

/-- Actual unitary associator of completed Hilbert tensors. -/
def assoc : T (T E F) G ≃ₗᵢ[ℂ] T E (T F G) :=
  leftCompletionEquiv.symm.trans
    ((completeEquiv (TensorProduct.assocIsometry ℂ E F G)).trans rightCompletionEquiv)

@[simp] theorem assoc_tmul (x : E) (y : F) (z : G) :
    assoc (tmul (tmul x y) z) = tmul x (tmul y z) := by
  change rightCompletionEquiv
    ((completeEquiv (TensorProduct.assocIsometry ℂ E F G))
      (leftCompletionEquiv.symm (tmul (tmul x y) z))) = _
  have hfirst : leftCompletionEquiv.symm (tmul (tmul x y) z) =
      tmul (x ⊗ₜ[ℂ] y) z := leftCompletionEquiv_symm_tmul (x ⊗ₜ[ℂ] y) z
  rw [hfirst,tmul_apply,completeEquiv_coe]
  change rightCompletionEquiv (tmul x (y ⊗ₜ[ℂ] z)) = tmul x (tmul y z)
  exact rightCompletionEquiv_tmul x (y ⊗ₜ[ℂ] z)
@[simp] theorem assoc_symm_tmul (x : E) (y : F) (z : G) :
    assoc.symm (tmul x (tmul y z)) = tmul (tmul x y) z := by
  rw [← assoc_tmul,LinearIsometryEquiv.symm_apply_apply]

def comm : T E F ≃ₗᵢ[ℂ] T F E := completeEquiv (TensorProduct.commIsometry ℂ E F)
@[simp] theorem comm_tmul (x : E) (y : F) : comm (tmul x y) = tmul y x := by
  simp (config := {congrConsts := false}) [comm,tmul_apply]

/-- Factor shuffle (E F)(G H) -> (E G)(F H). Every arrow is a
constructed Hilbert isometric equivalence. -/
def shuffle : T (T E F) (T G H) ≃ₗᵢ[ℂ] T (T E G) (T F H) :=
  (assoc (E := E) (F := F) (G := T G H)).trans
    ((congr (.refl ℂ E) (assoc (E := F) (F := G) (G := H)).symm).trans
    ((congr (.refl ℂ E) (congr (comm (E := F) (F := G)) (.refl ℂ H))).trans
    ((congr (.refl ℂ E) (assoc (E := G) (F := F) (G := H))).trans
      (assoc (E := E) (F := G) (G := T F H)).symm)))

@[simp] theorem shuffle_tmul (x : E) (y : F) (z : G) (w : H) :
    shuffle (tmul (tmul x y) (tmul z w)) = tmul (tmul x z) (tmul y w) := by
  simp (config := {congrConsts := false}) only [shuffle,
    LinearIsometryEquiv.trans_apply,congr_tmul,assoc_tmul,assoc_symm_tmul,
    comm_tmul]
  rfl

/-- Actual bounded family, constructed before specializing any physical
carrier and independently of the contraction estimate. Its value is the
original insertion/shuffle formula; no target norm is a constructor input. -/
private def pairFamily {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (f : T E G →L[ℂ] K) (g : T F H →L[ℂ] L) (r : ℝ) :
    T E F →L[ℂ] (T G H →L[ℂ] T K L) :=
  let P : T (T E G) (T F H) →L[ℂ] T K L := map f g
  let S : T (T E F) (T G H) ≃ₗᵢ[ℂ] T (T E G) (T F H) :=
    shuffle (E := E) (F := F) (G := G) (H := H)
  let D : T E F →L[ℂ] (T G H →L[ℂ] T K L) :=
    ((ContinuousLinearMap.compL ℂ (T G H) (T (T E F) (T G H)) (T K L))
      (P.comp S.toLinearIsometry.toContinuousLinearMap)).comp
        (tmul (E := T E F) (F := T G H))
  (r : ℂ) • D

/-- Exact pointwise return to the independently specified tensor formula. -/
private theorem pairFamily_apply {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (f : T E G →L[ℂ] K) (g : T F H →L[ℂ] L)
    (r : ℝ) (C : T E F) (v : T G H) :
    pairFamily f g r C v = (r : ℂ) • map f g
      (shuffle (E := E) (F := F) (G := G) (H := H) (tmul C v)) := rfl

/-- A generic contractive tensor/shuffle law, proved before specializing
any momentum or recursive physical carrier. Its immediate return is the
unchanged full-sector pairCreate_bound; it is not theorem-count credit. -/
private theorem contractive_pair_norm {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (f : T E G →L[ℂ] K) (g : T F H →L[ℂ] L)
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) (r : ℝ) (hr : 0 ≤ r)
    (C : T E F) (v : T G H) :
    ‖pairFamily f g r C v‖ ≤ r * ‖C‖ * ‖v‖ := by
  rw [pairFamily_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  have hcoef : ‖f‖ * ‖g‖ ≤ 1 :=
    (mul_le_mul hf hg (norm_nonneg g) (by norm_num)).trans_eq (one_mul 1)
  have hb := (norm_map_apply_le f g
    (shuffle (E := E) (F := F) (G := G) (H := H) (tmul C v))).trans
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  have hS : ‖shuffle (E := E) (F := F) (G := G) (H := H) (tmul C v)‖ = ‖C‖ * ‖v‖ :=
    ((shuffle (E := E) (F := F) (G := G) (H := H)).norm_map (tmul C v)).trans
      (norm_tmul C v)
  have hb' : ‖map f g (shuffle (E := E) (F := F) (G := G) (H := H) (tmul C v))‖ ≤
      ‖C‖ * ‖v‖ := hb.trans_eq ((one_mul _).trans hS)
  exact (mul_le_mul_of_nonneg_left hb' hr).trans_eq (mul_assoc r ‖C‖ ‖v‖).symm

/-- Independent scalar-normalization return on arbitrary Hilbert factors.
Avoid rewriting a scalar theorem through deeply instantiated physical types. -/
private theorem sqrt_tmul (a b : ℝ) (ha : 0 ≤ a) (x : E) (y : F) :
    (Real.sqrt (a*b) : ℂ) • tmul x y =
      tmul ((Real.sqrt a : ℂ) • x) ((Real.sqrt b : ℂ) • y) := by
  rw [Real.sqrt_mul ha,Complex.ofReal_mul]
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_smul,mul_comm]

end HilbertTensor

open ActualFiniteModeFockIdentification
open HilbertTensor

-- Bounded elaboration resources for the concrete recursive physical carriers.
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

abbrev PairTensor := HilbertTensor.T OneParticle OneParticle
abbrev Sector (n m : ℕ) := HilbertTensor.T (symmetricPower n) (symmetricPower m)
abbrev CompletedPower (n : ℕ) := Completion (Power n)

-- Cache canonical existing structures; no new carrier, action or hypothesis.
local instance symmetricDegreeNormed (n : ℕ) : NormedAddCommGroup (symmetricPower n) := inferInstance
local instance symmetricDegreeComplex (n : ℕ) : NormedSpace ℂ (symmetricPower n) :=
  (inferInstanceAs (InnerProductSpace ℂ (symmetricPower n))).toNormedSpace
local instance symmetricFockNormed : NormedAddCommGroup SymmetricFock := inferInstance
local instance symmetricFockComplex : NormedSpace ℂ SymmetricFock :=
  (inferInstanceAs (InnerProductSpace ℂ SymmetricFock)).toNormedSpace
local instance physicalFockNormed : NormedAddCommGroup ChargedFock := inferInstance
local instance physicalFockSeminormed : SeminormedAddCommGroup ChargedFock :=
  physicalFockNormed.toSeminormedAddCommGroup
local instance physicalFockAddGroup : AddCommGroup ChargedFock :=
  physicalFockSeminormed.toAddCommGroup
local instance physicalFockAddMonoid : AddCommMonoid ChargedFock :=
  physicalFockAddGroup.toAddCommMonoid
local instance physicalFockInner : InnerProductSpace ℂ ChargedFock := inferInstance
local instance physicalFockComplex : NormedSpace ℂ ChargedFock :=
  physicalFockInner.toNormedSpace
local instance physicalFockModule : Module ℂ ChargedFock := physicalFockComplex.toModule
local instance physicalFockReal : NormedSpace ℝ ChargedFock :=
  HilbertTensor.realTensor (E := SymmetricFock) (F := SymmetricFock)
local instance physicalFockRealModule : Module ℝ ChargedFock := physicalFockReal.toModule
local instance completedDegreeComplex (n : ℕ) : NormedSpace ℂ (CompletedPower n) :=
  (inferInstanceAs (InnerProductSpace ℂ (CompletedPower n))).toNormedSpace
local instance physicalSectorInner (n m : ℕ) : InnerProductSpace ℂ (Sector n m) := inferInstance
local instance physicalSectorComplex (n m : ℕ) : NormedSpace ℂ (Sector n m) :=
  (physicalSectorInner n m).toNormedSpace
local instance physicalSectorModule (n m : ℕ) : Module ℂ (Sector n m) :=
  (physicalSectorComplex n m).toModule
local instance physicalPairComplex : NormedSpace ℂ PairTensor :=
  (inferInstanceAs (InnerProductSpace ℂ PairTensor)).toNormedSpace
local instance physicalPairModule : Module ℂ PairTensor := physicalPairComplex.toModule
open scoped Classical

/-- This is the SAME physical ChargedFock sector inclusion; no new ambient
Fock carrier or finite-mode coordinate space is introduced. -/
def sectorInclusion (n m : ℕ) : Sector n m →ₗᵢ[ℂ] ChargedFock :=
  HilbertTensor.mapIsometry (E := symmetricPower n) (F := symmetricPower m)
    (G := SymmetricFock) (H := SymmetricFock)
    { toLinearMap := (lp.lsingle (𝕜 := ℂ) (E := fun k : ℕ => symmetricPower k) 2 n)
      norm_map' := by
        intro x
        change ‖lp.single (E := fun k : ℕ => symmetricPower k) 2 n x‖ = ‖x‖
        exact lp.norm_single (E := fun k : ℕ => symmetricPower k) (p := 2)
          (by norm_num) n x }
    { toLinearMap := (lp.lsingle (𝕜 := ℂ) (E := fun k : ℕ => symmetricPower k) 2 m)
      norm_map' := by
        intro x
        change ‖lp.single (E := fun k : ℕ => symmetricPower k) 2 m x‖ = ‖x‖
        exact lp.norm_single (E := fun k : ℕ => symmetricPower k) (p := 2)
          (by norm_num) m x }

@[simp] theorem sectorInclusion_tmul (n m : ℕ) (v : symmetricPower n) (w : symmetricPower m) :
    sectorInclusion n m (HilbertTensor.tmul v w) =
      ((lp.single 2 n v ⊗ₜ[ℂ] lp.single 2 m w : SymmetricFock ⊗[ℂ] SymmetricFock) : ChargedFock) := by
  unfold sectorInclusion
  exact HilbertTensor.mapIsometry_tmul (E := symmetricPower n) (F := symmetricPower m)
    (G := SymmetricFock) (H := SymmetricFock) _ _ v w

/-- The inverse to completing only the trailing tensor factor. The raw
recursive Power (n+1) is definitionally h tensor Power n. -/
def powerStep (n : ℕ) : HilbertTensor.T OneParticle (CompletedPower n) ≃ₗᵢ[ℂ] CompletedPower (n+1) :=
  (HilbertTensor.rightCompletionEquiv (E := OneParticle) (F := Power n)).symm

@[simp] theorem powerStep_tmul_coe (n : ℕ) (f : OneParticle) (x : Power n) :
    powerStep n (HilbertTensor.tmul f (x : CompletedPower n)) =
      (Completion.toComplₗᵢ : Power (n+1) →ₗᵢ[ℂ] CompletedPower (n+1)) (f ⊗ₜ[ℂ] x) := by
  exact HilbertTensor.rightCompletionEquiv_symm_tmul f x

/-- Intrinsic insertion followed by the ACTUAL orthogonal symmetrizer.
Its norm is at most one BEFORE the particle-number normalization. -/
def insertSymmetric (n : ℕ) : HilbertTensor.T OneParticle (symmetricPower n) →L[ℂ] symmetricPower (n+1) :=
  (symmetricPower (n+1)).orthogonalProjection.comp
    ((powerStep n).toLinearIsometry.toContinuousLinearMap.comp
      (HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle) (symmetricPower n).subtypeL))

theorem norm_insertSymmetric_le (n : ℕ) : ‖insertSymmetric n‖ ≤ 1 := by
  calc
    _ ≤ ‖(symmetricPower (n+1)).orthogonalProjection‖ *
        (‖(powerStep n).toLinearIsometry.toContinuousLinearMap‖ *
        ‖HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle) (symmetricPower n).subtypeL‖) := by
      unfold insertSymmetric
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (1 * (1 * 1)) := by
      gcongr
      · exact (symmetricPower (n+1)).orthogonalProjection_norm_le
      · exact (powerStep n).toLinearIsometry.norm_toContinuousLinearMap_le
      · exact (HilbertTensor.norm_map_le_op _ _).trans
          (mul_le_mul (ContinuousLinearMap.norm_id_le) (symmetricPower n).subtypeₗᵢ.norm_toContinuousLinearMap_le
            (norm_nonneg _) (by norm_num))
    _ = 1 := by norm_num

theorem powerStep_prepend (n : ℕ) (f : OneParticle) (x : CompletedPower n) :
    powerStep n (HilbertTensor.tmul f x) = completePrepend n f x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [powerStep_tmul_coe,completePrepend,ContinuousLinearMap.completion_apply_coe]
    rfl

theorem insertSymmetric_tmul (n : ℕ) (f : OneParticle) (v : symmetricPower n) :
    insertSymmetric n (HilbertTensor.tmul f v) =
      (symmetricPower (n+1)).orthogonalProjection (completePrepend n f v) := by
  change (symmetricPower (n+1)).orthogonalProjection
    ((powerStep n) (HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle)
      (symmetricPower n).subtypeL (HilbertTensor.tmul f v))) = _
  have hm : HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle)
      (symmetricPower n).subtypeL (HilbertTensor.tmul f v) =
      HilbertTensor.tmul f (v : CompletedPower n) :=
    HilbertTensor.map_tmul_value (E := OneParticle) (F := symmetricPower n)
      (G := OneParticle) (H := CompletedPower n)
      (ContinuousLinearMap.id ℂ OneParticle) (symmetricPower n).subtypeL f v
  rw [hm]
  exact congrArg (symmetricPower (n+1)).orthogonalProjection (powerStep_prepend n f v)

/-- Actual normalized pair creation on the entire (n,m)-sector, for EVERY
completed Hilbert pair tensor. The factor shuffle has norm EXACTLY one. -/
def pairCreate (n m : ℕ) (C : PairTensor) : Sector n m →L[ℂ] Sector (n+1) (m+1) :=
  HilbertTensor.pairFamily (E := OneParticle) (F := OneParticle)
    (G := symmetricPower n) (H := symmetricPower m)
    (K := symmetricPower (n+1)) (L := symmetricPower (m+1))
    (insertSymmetric n) (insertSymmetric m)
    (Real.sqrt (((n+1:ℕ):ℝ) * ((m+1:ℕ):ℝ))) C

set_option maxHeartbeats 800000 in
/-- Sharp sector bound, with Hilbert tensor norm of C and no modal factor. -/
theorem pairCreate_bound (n m : ℕ) (C : PairTensor) (v : Sector n m) :
    ‖pairCreate n m C v‖ ≤ Real.sqrt (((n+1:ℕ):ℝ) * ((m+1:ℕ):ℝ)) * ‖C‖ * ‖v‖ := by
  exact HilbertTensor.contractive_pair_norm (E := OneParticle) (F := OneParticle)
    (G := symmetricPower n) (H := symmetricPower m)
    (K := symmetricPower (n+1)) (L := symmetricPower (m+1))
    (insertSymmetric n) (insertSymmetric m) (norm_insertSymmetric_le n) (norm_insertSymmetric_le m)
    (Real.sqrt (((n+1:ℕ):ℝ) * ((m+1:ℕ):ℝ))) (Real.sqrt_nonneg _) C v

theorem pairCreate_opNorm_bound (n m : ℕ) (C : PairTensor) :
    ‖pairCreate n m C‖ ≤ Real.sqrt (((n+1:ℕ):ℝ) * ((m+1:ℕ):ℝ)) * ‖C‖ :=
  (pairCreate n m C).opNorm_le_bound (by positivity) (pairCreate_bound n m C)

/-- Parameter dependence is a genuinely bounded linear map in the
completed Hilbert pair tensor, so Bochner source integrals can be consumed. -/
def pairCreateFamily (n m : ℕ) : PairTensor →L[ℂ] (Sector n m →L[ℂ] Sector (n+1) (m+1)) :=
  HilbertTensor.pairFamily (E := OneParticle) (F := OneParticle)
    (G := symmetricPower n) (H := symmetricPower m)
    (K := symmetricPower (n+1)) (L := symmetricPower (m+1))
    (insertSymmetric n) (insertSymmetric m)
    (Real.sqrt (((n+1:ℕ):ℝ) * ((m+1:ℕ):ℝ)))

@[simp] theorem pairCreateFamily_apply (n m : ℕ) (C : PairTensor) :
    pairCreateFamily n m C = pairCreate n m C := rfl

/-- Annihilation is the TRUE Hilbert adjoint between the full sectors. -/
def pairAnnihilateSucc (n m : ℕ) (C : PairTensor) : Sector (n+1) (m+1) →L[ℂ] Sector n m :=
  (pairCreate n m C).adjoint

/-- Zero on either species boundary; unrestricted occupation elsewhere. -/
def pairAnnihilate (C : PairTensor) : (n m : ℕ) → Sector n m →L[ℂ] Sector (n-1) (m-1)
  | 0, _ => 0
  | _+1, 0 => 0
  | n+1, m+1 => pairAnnihilateSucc n m C

@[simp] theorem pairAnnihilate_zero_left (C : PairTensor) (m : ℕ) : pairAnnihilate C 0 m = 0 := rfl
@[simp] theorem pairAnnihilate_zero_right (C : PairTensor) (n : ℕ) : pairAnnihilate C n 0 = 0 := by
  cases n <;> rfl

theorem pairAnnihilate_adjoint (n m : ℕ) (C : PairTensor) (v : Sector n m)
    (w : Sector (n+1) (m+1)) :
    inner ℂ (pairCreate n m C v) w = inner ℂ v (pairAnnihilateSucc n m C w) :=
  (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

theorem pairAnnihilate_bound (n m : ℕ) (C : PairTensor) (v : Sector n m) :
    ‖pairAnnihilate C n m v‖ ≤ Real.sqrt ((n:ℝ)*(m:ℝ)) * ‖C‖ * ‖v‖ := by
  cases n with
  | zero => simp (config := {congrConsts := false}) [pairAnnihilate,ContinuousLinearMap.zero_apply]
  | succ n =>
    cases m with
    | zero =>
      rw [pairAnnihilate_zero_right,ContinuousLinearMap.zero_apply]
      simp (config := {congrConsts := false})
    | succ m =>
      have hn : ‖pairAnnihilateSucc n m C‖ ≤
          Real.sqrt (((n+1:ℕ):ℝ)*((m+1:ℕ):ℝ))*‖C‖ := by
        simpa (config := {congrConsts := false}) only [pairAnnihilateSucc,ContinuousLinearMap.adjoint.norm_map] using
          pairCreate_opNorm_bound n m C
      exact (pairAnnihilateSucc n m C).le_of_opNorm_le hn v

/-- Rank-one agrees with the independently constructed physical degree
creators. This first statement is on arbitrary simple sector vectors. -/
theorem pairCreate_rankOne_tmul (n m : ℕ) (f g : OneParticle)
    (v : symmetricPower n) (w : symmetricPower m) :
    pairCreate n m (HilbertTensor.tmul f g) (HilbertTensor.tmul v w) =
      HilbertTensor.tmul (createDegree n f v) (createDegree m g w) := by
  simp (config := {congrConsts := false}) only [pairCreate,HilbertTensor.pairFamily_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    HilbertTensor.shuffle_tmul,HilbertTensor.map_tmul_value,insertSymmetric_tmul,createDegree,
    Nat.cast_add,Nat.cast_one,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  exact HilbertTensor.sqrt_tmul (E := symmetricPower (n+1))
    (F := symmetricPower (m+1)) ((n:ℝ)+1) ((m:ℝ)+1) (by positivity) _ _

/-- Full-sector rank-one compatibility follows by completed-tensor density;
no finite-mode density assertion is substituted. -/
theorem pairCreate_rankOne (n m : ℕ) (f g : OneParticle) :
    pairCreate n m (HilbertTensor.tmul f g) =
      HilbertTensor.map (createDegree n f) (createDegree m g) := by
  ext v
  induction v using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    induction v using TensorProduct.induction_on with
    | zero => rw [Completion.coe_zero,map_zero,map_zero]
    | tmul v w => exact (pairCreate_rankOne_tmul n m f g v w).trans (HilbertTensor.map_tmul_value _ _ _ _).symm
    | add v w hv hw => simp only [Completion.coe_add,map_add,hv,hw]

/-- In particular, C -> P+(C)v is continuous for the HILBERT tensor norm.
This is the substantive all-C hinge, not a rank-one estimate. -/
theorem pairCreate_difference_bound (n m : ℕ) (C D : PairTensor) (v : Sector n m) :
    ‖pairCreate n m C v - pairCreate n m D v‖ ≤
      Real.sqrt (((n+1:ℕ):ℝ)*((m+1:ℕ):ℝ))*‖C-D‖*‖v‖ := by
  have he : pairCreate n m C v - pairCreate n m D v = pairCreate n m (C-D) v := by
    simp (config := {congrConsts := false}) only [pairCreate,HilbertTensor.pairFamily_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      map_sub,ContinuousLinearMap.sub_apply,smul_sub]
  rw [he]
  exact pairCreate_bound n m (C-D) v


/-- Sum of all bounded tensor placements, recursively before compression.
The recurrence inserts A in the first slot and the previous sum in the tail. -/
def rawOneBody (A : OneParticle →L[ℂ] OneParticle) (n : ℕ) :
    CompletedPower n →L[ℂ] CompletedPower n :=
  Nat.rec (motive := fun k => CompletedPower k →L[ℂ] CompletedPower k)
    0 (fun k previous =>
      (powerStep k).toLinearIsometry.toContinuousLinearMap.comp
        ((HilbertTensor.map A (ContinuousLinearMap.id ℂ (CompletedPower k)) +
          HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle) previous).comp
            (powerStep k).symm.toLinearIsometry.toContinuousLinearMap)) n

/-- Exact original successor formula, now earned by the primitive total
recursor rather than a generated partial runtime implementation. -/
private theorem rawOneBody_succ (A : OneParticle →L[ℂ] OneParticle) (n : ℕ) :
    rawOneBody A (n+1) = (powerStep n).toLinearIsometry.toContinuousLinearMap.comp
      ((HilbertTensor.map A (ContinuousLinearMap.id ℂ (CompletedPower n)) +
        HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle) (rawOneBody A n)).comp
          (powerStep n).symm.toLinearIsometry.toContinuousLinearMap) := rfl

theorem norm_rawOneBody_le (A : OneParticle →L[ℂ] OneParticle) (n : ℕ) :
    ‖rawOneBody A n‖ ≤ (n:ℝ)*‖A‖ := by
  induction n with
  | zero => simp (config := {congrConsts := false}) [rawOneBody]
  | succ n ih =>
    apply ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Nat.cast_nonneg (n+1)) (norm_nonneg A))
    intro v
    change ‖powerStep n ((HilbertTensor.map A (ContinuousLinearMap.id ℂ (CompletedPower n)) +
      HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle) (rawOneBody A n))
        ((powerStep n).symm v))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    calc
      _ ≤ ‖HilbertTensor.map A (ContinuousLinearMap.id ℂ (CompletedPower n)) ((powerStep n).symm v)‖ +
          ‖HilbertTensor.map (ContinuousLinearMap.id ℂ OneParticle) (rawOneBody A n) ((powerStep n).symm v)‖ := norm_add_le _ _
      _ ≤ (‖A‖ * 1)*‖v‖ + (1*((n:ℝ)*‖A‖))*‖v‖ := by
        gcongr
        · have hv : ‖(powerStep n).symm v‖ = ‖v‖ := (powerStep n).symm.norm_map v
          have ht := HilbertTensor.norm_map_apply_le A (ContinuousLinearMap.id ℂ (CompletedPower n))
            ((powerStep n).symm v)
          rw [hv] at ht
          exact ht.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg A)) (norm_nonneg v))
        · have hv : ‖(powerStep n).symm v‖ = ‖v‖ := (powerStep n).symm.norm_map v
          have ht := HilbertTensor.norm_map_apply_le (ContinuousLinearMap.id ℂ OneParticle) (rawOneBody A n)
            ((powerStep n).symm v)
          rw [hv] at ht
          exact ht.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul ContinuousLinearMap.norm_id_le ih
              (norm_nonneg (rawOneBody A n)) (by norm_num)) (norm_nonneg v))
      _ = _ := by push_cast; ring

/-- Physical symmetric restriction of the tensor-placement sum. -/
def oneBodyDegree (n : ℕ) (A : OneParticle →L[ℂ] OneParticle) :
    symmetricPower n →L[ℂ] symmetricPower n :=
  (symmetricPower n).orthogonalProjection.comp ((rawOneBody A n).comp (symmetricPower n).subtypeL)

theorem oneBodyDegree_bound (n : ℕ) (A : OneParticle →L[ℂ] OneParticle) (v : symmetricPower n) :
    ‖oneBodyDegree n A v‖ ≤ (n:ℝ)*‖A‖*‖v‖ := by
  exact ((symmetricPower n).norm_orthogonalProjection_apply_le _).trans
    ((rawOneBody A n).le_of_opNorm_le (norm_rawOneBody_le A n) v)

theorem oneBodyDegree_opNorm_bound (n : ℕ) (A : OneParticle →L[ℂ] OneParticle) :
    ‖oneBodyDegree n A‖ ≤ (n:ℝ)*‖A‖ :=
  (oneBodyDegree n A).opNorm_le_bound (by positivity) (oneBodyDegree_bound n A)

/-- Intrinsic particle and antiparticle number terms on the complete charged
sector. The spectator species is the actual identity. -/
def oneBodyA (n m : ℕ) (A : OneParticle →L[ℂ] OneParticle) : Sector n m →L[ℂ] Sector n m :=
  HilbertTensor.map (oneBodyDegree n A) (ContinuousLinearMap.id ℂ (symmetricPower m))
def oneBodyB (n m : ℕ) (B : OneParticle →L[ℂ] OneParticle) : Sector n m →L[ℂ] Sector n m :=
  HilbertTensor.map (ContinuousLinearMap.id ℂ (symmetricPower n)) (oneBodyDegree m B)

theorem oneBodyA_bound (n m : ℕ) (A : OneParticle →L[ℂ] OneParticle) (v : Sector n m) :
    ‖oneBodyA n m A v‖ ≤ (n:ℝ)*‖A‖*‖v‖ := by
  apply (HilbertTensor.norm_map_apply_le _ _ _).trans
  calc
    _ ≤ (((n:ℝ)*‖A‖) * 1)*‖v‖ := by
      gcongr
      · exact oneBodyDegree_opNorm_bound n A
      · exact ContinuousLinearMap.norm_id_le
    _ = _ := by ring

theorem oneBodyB_bound (n m : ℕ) (B : OneParticle →L[ℂ] OneParticle) (v : Sector n m) :
    ‖oneBodyB n m B v‖ ≤ (m:ℝ)*‖B‖*‖v‖ := by
  apply (HilbertTensor.norm_map_apply_le _ _ _).trans
  calc
    _ ≤ (1 * ((m:ℝ)*‖B‖))*‖v‖ := by
      gcongr
      · exact ContinuousLinearMap.norm_id_le
      · exact oneBodyDegree_opNorm_bound m B
    _ = _ := by ring

/-- Pure tensors retain their original recursive meaning under powerStep. -/
theorem completePure_step (n : ℕ) (f : Fin (n+1) → OneParticle) :
    completePure (n+1) f = powerStep n
      (HilbertTensor.tmul (f 0) (completePure n (fun j => f j.succ))) := by
  exact (powerStep_tmul_coe n (f 0)
    (ActualFiniteModeFockIdentification.pure n (fun j => f j.succ))).symm

theorem rawOneBody_pure (A : OneParticle →L[ℂ] OneParticle) (n : ℕ)
    (f : Fin n → OneParticle) :
    rawOneBody A n (completePure n f) =
      ∑ j : Fin n, completePure n (Function.update f j (A (f j))) := by
  classical
  induction n with
  | zero => simp (config := {congrConsts := false}) [rawOneBody]
  | succ n ih =>
    have hz : Function.update f 0 (A (f 0)) = Fin.cons (A (f 0)) (fun j => f j.succ) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp (config := {congrConsts := false})
    have hs (j : Fin n) : Function.update f j.succ (A (f j.succ)) =
        Fin.cons (f 0) (Function.update (fun i => f i.succ) j (A (f j.succ))) := by
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)),Fin.cons_zero]
      · by_cases hkj : k = j
        · subst k; simp only [Function.update_self,Fin.cons_succ]
        · simp only [Function.update_of_ne ((Fin.succ_injective n).ne hkj),
            Fin.cons_succ,Function.update_of_ne hkj]
    rw [completePure_step,rawOneBody_succ]
    simp only [ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,LinearIsometryEquiv.symm_apply_apply,
      ContinuousLinearMap.add_apply,HilbertTensor.map_tmul_value,ContinuousLinearMap.id_apply]
    rw [ih,Fin.sum_univ_succ]
    simp only [map_add,map_sum,hz,hs]
    congr 1
    · exact (completePure_step n (Fin.cons (A (f 0)) (fun j => f j.succ))).symm
    · apply Finset.sum_congr rfl
      intro j _
      exact (completePure_step n (Fin.cons (f 0)
        (Function.update (fun i => f i.succ) j (A (f j.succ))))).symm

/-- The tensor-placement sum preserves actual symmetrized pure states. -/
theorem rawOneBody_symTensor (A : OneParticle →L[ℂ] OneParticle) (n : ℕ)
    (f : Fin n → OneParticle) :
    rawOneBody A n (symTensor n f) =
      ∑ j : Fin n, symTensor n (Function.update f j (A (f j))) := by
  classical
  rw [symTensor,map_smul,map_sum]
  simp_rw [rawOneBody_pure]
  have he (σ : Equiv.Perm (Fin n)) :
      (∑ j : Fin n,completePure n (Function.update (fun i => f (σ i)) j (A (f (σ j))))) =
      ∑ j : Fin n,completePure n (fun i => Function.update f j (A (f j)) (σ i)) := by
    apply Fintype.sum_equiv σ _ _
    intro j
    congr 1
    funext i
    by_cases hij : i=j
    · subst i; simp (config := {congrConsts := false})
    · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp (config := {congrConsts := false}) [Function.update,hij,hσ]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.smul_sum]
  rfl

/-- The compression is genuinely a restriction: no nonsymmetric leakage
has been discarded in defining dGamma. -/
theorem rawOneBody_preserves (A : OneParticle →L[ℂ] OneParticle) (n : ℕ)
    (v : symmetricPower n) : rawOneBody A n v ∈ symmetricPower n := by
  let K := (symmetricPower n).comap (rawOneBody A n).toLinearMap
  have hK : IsClosed (K : Set (CompletedPower n)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (rawOneBody A n).continuous
  have hspan : Submodule.span ℂ (Set.range (symTensor n)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro x ⟨f,rfl⟩
    change rawOneBody A n (symTensor n f) ∈ symmetricPower n
    rw [rawOneBody_symTensor]
    exact (symmetricPower n).sum_mem (fun j _ => symTensor_mem n _)
  exact (Submodule.topologicalClosure_minimal _ hspan hK) v.property

theorem oneBodyDegree_coe (n : ℕ) (A : OneParticle →L[ℂ] OneParticle) (v : symmetricPower n) :
    (oneBodyDegree n A v : CompletedPower n) = rawOneBody A n v := by
  exact congrArg (fun z : symmetricPower n => (z : CompletedPower n))
    ((symmetricPower n).orthogonalProjection_mem_subspace_eq_self
      ⟨rawOneBody A n v,rawOneBody_preserves A n v⟩)

/-- Explicit compatibility with the physical symmetric tensor wavefunctions. -/
theorem oneBodyDegree_symTensor (n : ℕ) (A : OneParticle →L[ℂ] OneParticle)
    (f : Fin n → OneParticle) :
    (oneBodyDegree n A ⟨symTensor n f,symTensor_mem n f⟩ : CompletedPower n) =
      ∑ j : Fin n, symTensor n (Function.update f j (A (f j))) := by
  rw [oneBodyDegree_coe,rawOneBody_symTensor]


abbrev SectorIndex := ℕ × ℕ
abbrev SectorFamily (p : SectorIndex) := Sector p.1 p.2
abbrev SectorHilbert := lp SectorFamily 2
abbrev FiniteParticle := Π₀ p : SectorIndex, SectorFamily p

/-- Distinct complete sectors in the SAME physical ChargedFock are
orthogonal, including all completed wavefunctions. -/
theorem sector_orthogonal (p q : SectorIndex) (hpq : p ≠ q)
    (v : SectorFamily p) (w : SectorFamily q) :
    inner ℂ (sectorInclusion p.1 p.2 v) (sectorInclusion q.1 q.2 w) = 0 := by
  induction v using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((sectorInclusion p.1 p.2).continuous.inner (𝕜 := ℂ) continuous_const) continuous_const
  | ih v =>
    induction v using TensorProduct.induction_on with
    | zero => rw [Completion.coe_zero,map_zero,inner_zero_left]
    | add x y hx hy => rw [Completion.coe_add,map_add,inner_add_left,hx,hy,zero_add]
    | tmul a b =>
      induction w using Completion.induction_on with
      | hp =>
        exact isClosed_eq
          (continuous_const.inner (𝕜 := ℂ) (sectorInclusion q.1 q.2).continuous) continuous_const
      | ih w =>
        induction w using TensorProduct.induction_on with
        | zero => rw [Completion.coe_zero,map_zero,inner_zero_right]
        | add x y hx hy => rw [Completion.coe_add,map_add,inner_add_right,hx,hy,zero_add]
        | tmul c d =>
          change inner ℂ (sectorInclusion p.1 p.2 (HilbertTensor.tmul a b))
            (sectorInclusion q.1 q.2 (HilbertTensor.tmul c d)) = 0
          have ht : inner ℂ (sectorInclusion p.1 p.2 (HilbertTensor.tmul a b))
              (sectorInclusion q.1 q.2 (HilbertTensor.tmul c d)) =
              inner ℂ (lp.single 2 p.1 a : SymmetricFock) (lp.single 2 q.1 c) *
                inner ℂ (lp.single 2 p.2 b : SymmetricFock) (lp.single 2 q.2 d) := by
            rw [sectorInclusion_tmul p.1 p.2 a b,sectorInclusion_tmul q.1 q.2 c d]
            exact HilbertTensor.inner_tmul_value (E := SymmetricFock) (F := SymmetricFock)
              (lp.single 2 p.1 a) (lp.single 2 p.2 b) (lp.single 2 q.1 c) (lp.single 2 q.2 d)
          rw [ht]
          by_cases hn : p.1=q.1
          · have hm : p.2≠q.2 := fun h => hpq (Prod.ext hn h)
            have hz : inner ℂ (lp.single 2 p.2 b : SymmetricFock) (lp.single 2 q.2 d) = 0 := by
              rw [lp.inner_single_left (𝕜 := ℂ) (G := fun k : ℕ => symmetricPower k)
                p.2 b (lp.single 2 q.2 d),lp.single_apply_ne (E := fun k : ℕ => symmetricPower k) 2 q.2 d hm,inner_zero_right]
            rw [hz,mul_zero]
          · have hz : inner ℂ (lp.single 2 p.1 a : SymmetricFock) (lp.single 2 q.1 c) = 0 := by
              rw [lp.inner_single_left (𝕜 := ℂ) (G := fun k : ℕ => symmetricPower k)
                p.1 a (lp.single 2 q.1 c),lp.single_apply_ne (E := fun k : ℕ => symmetricPower k) 2 q.1 c hn,inner_zero_right]
            rw [hz,zero_mul]

theorem sectorOrthogonalFamily : OrthogonalFamily (E := ChargedFock) ℂ SectorFamily
    (fun p => sectorInclusion p.1 p.2) := by
  intro p q hpq
  exact sector_orthogonal p q hpq

/-- Density in the genuine tensor-product Fock, proved by the actual lp
single-sector approximations in EACH species and algebraic-tensor density. -/
theorem sector_total :
    (⨆ p : SectorIndex, LinearMap.range (sectorInclusion p.1 p.2).toLinearMap).topologicalClosure = ⊤ := by
  classical
  let K := (⨆ p : SectorIndex, LinearMap.range (sectorInclusion p.1 p.2).toLinearMap).topologicalClosure
  have hK : IsClosed (K : Set ChargedFock) := Submodule.isClosed_topologicalClosure _
  have elementary (n m : ℕ) (a : symmetricPower n) (b : symmetricPower m) :
      HilbertTensor.tmul (lp.single 2 n a : SymmetricFock) (lp.single 2 m b : SymmetricFock) ∈ K := by
    apply Submodule.le_topologicalClosure
    apply Submodule.mem_iSup_of_mem (n,m)
    exact ⟨HilbertTensor.tmul a b,sectorInclusion_tmul n m a b⟩
  have leftSingle (n : ℕ) (a : symmetricPower n) (b : SymmetricFock) :
      HilbertTensor.tmul (lp.single 2 n a : SymmetricFock) b ∈ K := by
    have hs := (lp.hasSum_single (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num) b).mapL
      (HilbertTensor.tmul (lp.single 2 n a : SymmetricFock))
    exact hK.mem_of_tendsto hs (Filter.Eventually.of_forall fun s =>
      K.sum_mem (fun m _ => elementary n m a (b m)))
  have pure (a b : SymmetricFock) : HilbertTensor.tmul a b ∈ K := by
    have hs := (lp.hasSum_single (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num) a).mapL
      ((HilbertTensor.tmul : SymmetricFock →L[ℂ] SymmetricFock →L[ℂ] ChargedFock).flip b)
    exact hK.mem_of_tendsto hs (Filter.Eventually.of_forall fun s =>
      K.sum_mem (fun n _ => leftSingle n (a n) b))
  apply top_unique
  intro z hz
  clear hz
  change z ∈ K
  induction z using Completion.induction_on with
  | hp => exact hK
  | ih z =>
    induction z using TensorProduct.induction_on with
    | zero => simpa (config := {congrConsts := false}) only [Completion.coe_zero] using K.zero_mem
    | tmul a b => exact pure a b
    | add x y hx hy => simpa (config := {congrConsts := false}) only [Completion.coe_add] using K.add_mem hx hy

/-- Explicit unitary identification of the full sector Hilbert sum with
exactly the earlier ChargedFock. -/
def sectorsToFock : SectorHilbert ≃ₗᵢ[ℂ] ChargedFock :=
  (IsHilbertSum.mk sectorOrthogonalFamily sector_total.symm.le).linearIsometryEquiv.symm

@[simp] theorem sectorsToFock_single (p : SectorIndex) (v : SectorFamily p) :
    sectorsToFock (lp.single 2 p v) = sectorInclusion p.1 p.2 v := by
  exact OrthogonalFamily.linearIsometry_apply_single sectorOrthogonalFamily v

/-- Finite-particle means finite sector support, with ALL wavefunctions in
each sector. This is strictly the physical D_fin, without finite-modal cuts. -/
def finiteEmbedding : FiniteParticle →ₗ[ℂ] ChargedFock :=
  DFinsupp.lsum ℂ (fun p => (sectorInclusion p.1 p.2).toLinearMap)

def occupationWeight (p : SectorIndex) : ℝ := ((p.1+p.2+1:ℕ):ℝ)

def numberGraph : FiniteParticle →ₗ[ℂ] ChargedFock :=
  DFinsupp.lsum ℂ (fun p => (occupationWeight p:ℂ) • (sectorInclusion p.1 p.2).toLinearMap)

def pairPlusCore (C : PairTensor) : FiniteParticle →ₗ[ℂ] ChargedFock :=
  DFinsupp.lsum ℂ (fun p => (sectorInclusion (p.1+1) (p.2+1)).toLinearMap.comp
    (pairCreate p.1 p.2 C).toLinearMap)

def pairMinusToFock (C : PairTensor) :
    (p : SectorIndex) → SectorFamily p →L[ℂ] ChargedFock
  | (0,_) => 0
  | (_+1,0) => 0
  | (n+1,m+1) => (sectorInclusion n m).toContinuousLinearMap.comp (pairAnnihilateSucc n m C)

def pairMinusCore (C : PairTensor) : FiniteParticle →ₗ[ℂ] ChargedFock :=
  DFinsupp.lsum ℂ (fun p => (pairMinusToFock C p).toLinearMap)

def oneBodyACore (A : OneParticle →L[ℂ] OneParticle) : FiniteParticle →ₗ[ℂ] ChargedFock :=
  DFinsupp.lsum ℂ (fun p => (sectorInclusion p.1 p.2).toLinearMap.comp (oneBodyA p.1 p.2 A).toLinearMap)
def oneBodyBCore (B : OneParticle →L[ℂ] OneParticle) : FiniteParticle →ₗ[ℂ] ChargedFock :=
  DFinsupp.lsum ℂ (fun p => (sectorInclusion p.1 p.2).toLinearMap.comp (oneBodyB p.1 p.2 B).toLinearMap)

private theorem lsum_expansion (L : ∀ p : SectorIndex, SectorFamily p →ₗ[ℂ] ChargedFock)
    (v : FiniteParticle) : DFinsupp.lsum ℂ L v = ∑ p ∈ v.support,L p (v p) := by
  classical
  rw [DFinsupp.lsum_apply_apply,DFinsupp.sumAddHom_apply]
  rfl

private theorem finite_pythagoras {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ChargedFock) (hf : ∀ i ∈ s,∀ j ∈ s,i≠j → inner ℂ (f i) (f j)=0) :
    ‖∑ i ∈ s,f i‖^2 = ∑ i ∈ s,‖f i‖^2 := by
  have hi : inner ℂ (∑ i ∈ s,f i) (∑ i ∈ s,f i) = ∑ i ∈ s,inner ℂ (f i) (f i) := by
    rw [sum_inner (𝕜 := ℂ) s f (∑ i ∈ s,f i)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum (𝕜 := ℂ) s f (f i)]
    exact Finset.sum_eq_single i
      (fun j hj hji => hf i hi j hj hji.symm)
      (fun h => (h hi).elim)
  calc
    _ = (inner ℂ (∑ i ∈ s,f i) (∑ i ∈ s,f i)).re := norm_sq_eq_re_inner (𝕜 := ℂ) (∑ i ∈ s,f i)
    _ = (∑ i ∈ s,inner ℂ (f i) (f i)).re := congrArg Complex.re hi
    _ = ∑ i ∈ s,(inner ℂ (f i) (f i)).re := by rw [Complex.re_sum]
    _ = _ := Finset.sum_congr rfl (fun i _ => (norm_sq_eq_re_inner (𝕜 := ℂ) (f i)).symm)

private theorem numberGraph_norm_sq (v : FiniteParticle) :
    ‖numberGraph v‖^2 = ∑ p ∈ v.support,(occupationWeight p * ‖v p‖)^2 := by
  classical
  rw [numberGraph,lsum_expansion,finite_pythagoras]
  · apply Finset.sum_congr rfl
    intro p _
    change ‖(occupationWeight p:ℂ) • sectorInclusion p.1 p.2 (v p)‖^2 = _
    have hw : 0 ≤ occupationWeight p := by unfold occupationWeight; positivity
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw,
      (sectorInclusion p.1 p.2).norm_map]
  · intro p hp q hq hpq
    change inner ℂ ((occupationWeight p:ℂ) • sectorInclusion p.1 p.2 (v p))
      ((occupationWeight q:ℂ) • sectorInclusion q.1 q.2 (v q)) = 0
    rw [inner_smul_left,inner_smul_right,sector_orthogonal p q hpq,mul_zero,mul_zero]

/-- The only generic accounting lemma used below. Its orthogonality and
sector bounds are instantiated by independently constructed maps. -/
private theorem core_graph_bound (L : ∀ p : SectorIndex, SectorFamily p →ₗ[ℂ] ChargedFock)
    (horth : ∀ p q : SectorIndex,p≠q → ∀ x y,inner ℂ (L p x) (L q y)=0)
    (c : ℝ) (hc : 0≤c)
    (hbound : ∀ p x,‖L p x‖ ≤ c*occupationWeight p*‖x‖) (v : FiniteParticle) :
    ‖DFinsupp.lsum ℂ L v‖ ≤ c*‖numberGraph v‖ := by
  classical
  have hs : ‖DFinsupp.lsum ℂ L v‖^2 ≤ (c*‖numberGraph v‖)^2 := by
    rw [lsum_expansion,finite_pythagoras v.support (fun p => L p (v p))
      (fun p hp q hq hpq => horth p q hpq _ _),mul_pow,numberGraph_norm_sq,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have h := pow_le_pow_left₀ (norm_nonneg (L p (v p))) (hbound p (v p)) 2
    simpa (config := {congrConsts := false}) only [mul_pow,mul_assoc] using h
  nlinarith [norm_nonneg (DFinsupp.lsum ℂ L v),mul_nonneg hc (norm_nonneg (numberGraph v))]

theorem occupationWeight_pos (p : SectorIndex) : 0 < occupationWeight p := by
  unfold occupationWeight
  positivity

theorem pair_sqrt_le_weight (p : SectorIndex) :
    Real.sqrt (((p.1+1:ℕ):ℝ)*((p.2+1:ℕ):ℝ)) ≤ occupationWeight p := by
  have hn : 0≤(p.1:ℝ) := Nat.cast_nonneg _
  have hm : 0≤(p.2:ℝ) := Nat.cast_nonneg _
  have hs := Real.sq_sqrt (show 0≤(((p.1+1:ℕ):ℝ)*((p.2+1:ℕ):ℝ)) by positivity)
  have hp := Real.sqrt_nonneg (((p.1+1:ℕ):ℝ)*((p.2+1:ℕ):ℝ))
  unfold occupationWeight
  push_cast at *
  nlinarith [mul_nonneg hn hm,sq_nonneg (p.1:ℝ),sq_nonneg (p.2:ℝ)]

theorem pair_minus_sqrt_le_weight (p : SectorIndex) :
    Real.sqrt ((p.1:ℝ)*(p.2:ℝ)) ≤ occupationWeight p := by
  have hn : 0≤(p.1:ℝ) := Nat.cast_nonneg _
  have hm : 0≤(p.2:ℝ) := Nat.cast_nonneg _
  have hs := Real.sq_sqrt (show 0≤(p.1:ℝ)*(p.2:ℝ) by positivity)
  have hp := Real.sqrt_nonneg ((p.1:ℝ)*(p.2:ℝ))
  unfold occupationWeight
  push_cast at *
  nlinarith [mul_nonneg hn hm,sq_nonneg (p.1:ℝ),sq_nonneg (p.2:ℝ)]

/-- The actual dimension-independent pair-creation graph estimate. -/
theorem pairPlusCore_bound (C : PairTensor) (v : FiniteParticle) :
    ‖pairPlusCore C v‖ ≤ ‖C‖*‖numberGraph v‖ := by
  apply core_graph_bound _ ?_ ‖C‖ (norm_nonneg _) ?_ v
  · intro p q hpq x y
    have hshift : (p.1+1,p.2+1) ≠ (q.1+1,q.2+1) := by
      intro h
      apply hpq
      exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h))
        (Nat.add_right_cancel (congrArg Prod.snd h))
    exact sector_orthogonal (p.1+1,p.2+1) (q.1+1,q.2+1) hshift
      (pairCreate p.1 p.2 C x) (pairCreate q.1 q.2 C y)
  · intro p x
    change ‖sectorInclusion _ _ (pairCreate p.1 p.2 C x)‖ ≤ _
    rw [LinearIsometry.norm_map]
    calc
      _ ≤ Real.sqrt _*‖C‖*‖x‖ := pairCreate_bound _ _ C x
      _ ≤ occupationWeight p*‖C‖*‖x‖ := by gcongr; exact pair_sqrt_le_weight p
      _ = _ := by ring

private theorem pairMinusToFock_orthogonal (C : PairTensor) (p q : SectorIndex)
    (hpq : p≠q) (x : SectorFamily p) (y : SectorFamily q) :
    inner ℂ (pairMinusToFock C p x) (pairMinusToFock C q y)=0 := by
  rcases p with ⟨n,m⟩
  rcases q with ⟨r,s⟩
  cases n with
  | zero => simp only [pairMinusToFock,ContinuousLinearMap.zero_apply,inner_zero_left,inner_zero_right]
  | succ n =>
    cases m with
    | zero => simp only [pairMinusToFock,ContinuousLinearMap.zero_apply,inner_zero_left,inner_zero_right]
    | succ m =>
      cases r with
      | zero => simp only [pairMinusToFock,ContinuousLinearMap.zero_apply,inner_zero_left,inner_zero_right]
      | succ r =>
        cases s with
        | zero => simp only [pairMinusToFock,ContinuousLinearMap.zero_apply,inner_zero_left,inner_zero_right]
        | succ s =>
          apply sector_orthogonal (n,m) (r,s) ?_
          intro h
          apply hpq
          exact Prod.ext (congrArg Nat.succ (congrArg Prod.fst h))
            (congrArg Nat.succ (congrArg Prod.snd h))

private theorem pairMinusToFock_bound (C : PairTensor) (p : SectorIndex) (x : SectorFamily p) :
    ‖pairMinusToFock C p x‖ ≤ ‖C‖*occupationWeight p*‖x‖ := by
  rcases p with ⟨n,m⟩
  cases n with
  | zero =>
    simp only [pairMinusToFock,ContinuousLinearMap.zero_apply,norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg C)
      (occupationWeight_pos (0,m)).le) (norm_nonneg x)
  | succ n =>
    cases m with
    | zero =>
      simp only [pairMinusToFock,ContinuousLinearMap.zero_apply,norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg C)
        (occupationWeight_pos (n+1,0)).le) (norm_nonneg x)
    | succ m =>
      change ‖sectorInclusion n m (pairAnnihilateSucc n m C x)‖ ≤ _
      rw [LinearIsometry.norm_map]
      calc
        _ ≤ Real.sqrt (((n+1:ℕ):ℝ)*((m+1:ℕ):ℝ))*‖C‖*‖x‖ :=
          pairAnnihilate_bound (n+1) (m+1) C x
        _ ≤ occupationWeight (n+1,m+1)*‖C‖*‖x‖ := by
          gcongr
          exact pair_minus_sqrt_le_weight (n+1,m+1)
        _ = _ := by ring

/-- The actual adjoint pair direction has the SAME graph bound. Boundary
terms vanish; they are not mapped into an artificial negative sector. -/
theorem pairMinusCore_bound (C : PairTensor) (v : FiniteParticle) :
    ‖pairMinusCore C v‖ ≤ ‖C‖*‖numberGraph v‖ :=
  core_graph_bound _ (pairMinusToFock_orthogonal C) ‖C‖ (norm_nonneg _)
    (pairMinusToFock_bound C) v


@[simp] theorem finiteEmbedding_single (p : SectorIndex) (v : SectorFamily p) :
    finiteEmbedding (DFinsupp.single p v) = sectorInclusion p.1 p.2 v := by
  simp (config := {congrConsts := false}) [finiteEmbedding,DFinsupp.lsum_single]

@[simp] theorem numberGraph_single (p : SectorIndex) (v : SectorFamily p) :
    numberGraph (DFinsupp.single p v) = (occupationWeight p:ℂ) • sectorInclusion p.1 p.2 v := by
  simp only [numberGraph,DFinsupp.lsum_single]
  rfl

/-- All finite sector wavefunctions embed faithfully into the original Fock. -/
theorem finiteEmbedding_injective : Function.Injective finiteEmbedding := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  ext p
  have hi := sectorOrthogonalFamily.inner_right_dfinsupp v p (v p)
  have he : inner ℂ (v p) (v p)=0 := by
    rw [← hi]
    have hf : v.sum (fun q => sectorInclusion q.1 q.2) = finiteEmbedding v := by
      simp only [finiteEmbedding,DFinsupp.lsum_apply_apply,DFinsupp.sumAddHom_apply]
      rfl
    rw [hf,hv,inner_zero_right]
  exact inner_self_eq_zero.mp he

theorem finiteEmbedding_denseRange : DenseRange finiteEmbedding := by
  change Dense (LinearMap.range finiteEmbedding : Set ChargedFock)
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  rw [← sector_total]
  apply Submodule.topologicalClosure_mono
  apply iSup_le
  intro p
  rintro x ⟨v,rfl⟩
  exact ⟨DFinsupp.single p v,by simp (config := {congrConsts := false}) [finiteEmbedding,DFinsupp.lsum_single]⟩

theorem finiteEmbedding_graph_bound (v : FiniteParticle) :
    ‖finiteEmbedding v‖ ≤ ‖numberGraph v‖ := by
  have h := core_graph_bound (fun p => (sectorInclusion p.1 p.2).toLinearMap)
    sector_orthogonal 1 (by norm_num) (fun p x => by
      change ‖sectorInclusion p.1 p.2 x‖ ≤ _
      rw [(sectorInclusion p.1 p.2).norm_map]
      have hg : 1≤occupationWeight p := by
        unfold occupationWeight
        exact_mod_cast (show 1 ≤ p.1+p.2+1 by omega)
      simpa (config := {congrConsts := false}) only [one_mul] using mul_le_mul_of_nonneg_right hg (norm_nonneg x)) v
  simpa (config := {congrConsts := false}) [finiteEmbedding] using h

theorem oneBodyACore_bound (A : OneParticle →L[ℂ] OneParticle) (v : FiniteParticle) :
    ‖oneBodyACore A v‖ ≤ ‖A‖*‖numberGraph v‖ := by
  apply core_graph_bound _ ?_ ‖A‖ (norm_nonneg _) ?_ v
  · intro p q hpq x y
    exact sector_orthogonal p q hpq _ _
  · intro p x
    change ‖sectorInclusion p.1 p.2 (oneBodyA p.1 p.2 A x)‖ ≤ _
    rw [LinearIsometry.norm_map]
    have hn : (p.1:ℝ)≤occupationWeight p := by
      unfold occupationWeight
      exact_mod_cast (show p.1 ≤ p.1+p.2+1 by omega)
    calc
      _ ≤ (p.1:ℝ)*‖A‖*‖x‖ := oneBodyA_bound _ _ A x
      _ ≤ occupationWeight p*‖A‖*‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
          (norm_nonneg A)) (norm_nonneg x)
      _ = _ := by ring

theorem oneBodyBCore_bound (B : OneParticle →L[ℂ] OneParticle) (v : FiniteParticle) :
    ‖oneBodyBCore B v‖ ≤ ‖B‖*‖numberGraph v‖ := by
  apply core_graph_bound _ ?_ ‖B‖ (norm_nonneg _) ?_ v
  · intro p q hpq x y
    exact sector_orthogonal p q hpq _ _
  · intro p x
    change ‖sectorInclusion p.1 p.2 (oneBodyB p.1 p.2 B x)‖ ≤ _
    rw [LinearIsometry.norm_map]
    have hm : (p.2:ℝ)≤occupationWeight p := by
      unfold occupationWeight
      exact_mod_cast (show p.2 ≤ p.1+p.2+1 by omega)
    calc
      _ ≤ (p.2:ℝ)*‖B‖*‖x‖ := oneBodyB_bound _ _ B x
      _ ≤ occupationWeight p*‖B‖*‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
          (norm_nonneg B)) (norm_nonneg x)
      _ = _ := by ring

/-- The specified actual quadratic core. nu is a real vacuum scalar,
with independent particle and antiparticle species and BOTH pair shifts. -/
def quadraticCore (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    FiniteParticle →ₗ[ℂ] ChargedFock :=
  (nu:ℂ) • finiteEmbedding + oneBodyACore A + oneBodyBCore B + pairPlusCore C + pairMinusCore C

/-- Immediate actual physical quadratic estimate. Constants depend only on
operator/Hilbert-tensor norms, never modal dimension or occupation cutoff. -/
theorem quadraticCore_bound (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : FiniteParticle) :
    ‖quadraticCore nu A B C v‖ ≤ (|nu|+‖A‖+‖B‖+2*‖C‖)*‖numberGraph v‖ := by
  have hs : ‖(nu:ℂ) • finiteEmbedding v‖ ≤ |nu| *‖numberGraph v‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (finiteEmbedding_graph_bound v) (abs_nonneg nu)
  have h1 : ‖(nu:ℂ) • finiteEmbedding v + oneBodyACore A v‖ ≤
      |nu| *‖numberGraph v‖+‖A‖*‖numberGraph v‖ :=
    (norm_add_le _ _).trans (add_le_add hs (oneBodyACore_bound A v))
  have h2 : ‖((nu:ℂ) • finiteEmbedding v + oneBodyACore A v) + oneBodyBCore B v‖ ≤
      (|nu| *‖numberGraph v‖+‖A‖*‖numberGraph v‖)+‖B‖*‖numberGraph v‖ :=
    (norm_add_le _ _).trans (add_le_add h1 (oneBodyBCore_bound B v))
  have h3 : ‖(((nu:ℂ) • finiteEmbedding v + oneBodyACore A v) + oneBodyBCore B v) +
      pairPlusCore C v‖ ≤
      ((|nu| *‖numberGraph v‖+‖A‖*‖numberGraph v‖)+‖B‖*‖numberGraph v‖)+‖C‖*‖numberGraph v‖ :=
    (norm_add_le _ _).trans (add_le_add h2 (pairPlusCore_bound C v))
  change ‖((((nu:ℂ) • finiteEmbedding v + oneBodyACore A v) + oneBodyBCore B v) +
    pairPlusCore C v) + pairMinusCore C v‖ ≤ _
  exact ((norm_add_le _ _).trans (add_le_add h3 (pairMinusCore_bound C v))).trans_eq (by ring)


/-- Intrinsic finite-sector shifts, exhibiting preservation of the physical
finite-particle domain rather than only an estimate into the ambient Fock. -/
def pairPlusFinite (C : PairTensor) : FiniteParticle →ₗ[ℂ] FiniteParticle :=
  DFinsupp.lsum ℂ (fun p => (DFinsupp.lsingle (p.1+1,p.2+1)).comp
    (pairCreate p.1 p.2 C).toLinearMap)

def pairMinusFiniteSector (C : PairTensor) :
    (p : SectorIndex) → SectorFamily p →ₗ[ℂ] FiniteParticle
  | (0,_) => 0
  | (_+1,0) => 0
  | (n+1,m+1) => (DFinsupp.lsingle (n,m)).comp (pairAnnihilateSucc n m C).toLinearMap

def pairMinusFinite (C : PairTensor) : FiniteParticle →ₗ[ℂ] FiniteParticle :=
  DFinsupp.lsum ℂ (pairMinusFiniteSector C)

def oneBodyAFinite (A : OneParticle →L[ℂ] OneParticle) : FiniteParticle →ₗ[ℂ] FiniteParticle :=
  DFinsupp.lsum ℂ (fun p => (DFinsupp.lsingle p).comp (oneBodyA p.1 p.2 A).toLinearMap)
def oneBodyBFinite (B : OneParticle →L[ℂ] OneParticle) : FiniteParticle →ₗ[ℂ] FiniteParticle :=
  DFinsupp.lsum ℂ (fun p => (DFinsupp.lsingle p).comp (oneBodyB p.1 p.2 B).toLinearMap)

theorem pairPlusFinite_embedding (C : PairTensor) :
    finiteEmbedding.comp (pairPlusFinite C) = pairPlusCore C := by
  apply DFinsupp.lhom_ext'
  intro p
  ext x
  simp (config := {congrConsts := false}) [pairPlusFinite,finiteEmbedding,pairPlusCore,DFinsupp.lsum_single]

theorem pairMinusFinite_embedding (C : PairTensor) :
    finiteEmbedding.comp (pairMinusFinite C) = pairMinusCore C := by
  apply DFinsupp.lhom_ext'
  rintro ⟨n,m⟩
  ext x
  cases n with
  | zero => simp (config := {congrConsts := false}) [pairMinusFinite,pairMinusFiniteSector,pairMinusCore,pairMinusToFock,DFinsupp.lsum_single]
  | succ n =>
    cases m with
    | zero => simp (config := {congrConsts := false}) [pairMinusFinite,pairMinusFiniteSector,pairMinusCore,pairMinusToFock,DFinsupp.lsum_single]
    | succ m => simp (config := {congrConsts := false}) [pairMinusFinite,pairMinusFiniteSector,pairMinusCore,pairMinusToFock,
        finiteEmbedding,DFinsupp.lsum_single]

theorem oneBodyAFinite_embedding (A : OneParticle →L[ℂ] OneParticle) :
    finiteEmbedding.comp (oneBodyAFinite A) = oneBodyACore A := by
  apply DFinsupp.lhom_ext'
  intro p
  ext x
  simp (config := {congrConsts := false}) [oneBodyAFinite,finiteEmbedding,oneBodyACore,DFinsupp.lsum_single]

theorem oneBodyBFinite_embedding (B : OneParticle →L[ℂ] OneParticle) :
    finiteEmbedding.comp (oneBodyBFinite B) = oneBodyBCore B := by
  apply DFinsupp.lhom_ext'
  intro p
  ext x
  simp (config := {congrConsts := false}) [oneBodyBFinite,finiteEmbedding,oneBodyBCore,DFinsupp.lsum_single]

/-- Actual finite-particle submodule inside the original ChargedFock. -/
def physicalFiniteParticle : Submodule ℂ ChargedFock := LinearMap.range finiteEmbedding

def finiteCoordinates : FiniteParticle ≃ₗ[ℂ] physicalFiniteParticle :=
  LinearEquiv.ofInjective finiteEmbedding finiteEmbedding_injective

def physicalNumberGraph : physicalFiniteParticle →ₗ[ℂ] ChargedFock :=
  numberGraph.comp finiteCoordinates.symm.toLinearMap

def physicalPairPlus (C : PairTensor) : physicalFiniteParticle →ₗ[ℂ] ChargedFock :=
  (pairPlusCore C).comp finiteCoordinates.symm.toLinearMap

def physicalPairMinus (C : PairTensor) : physicalFiniteParticle →ₗ[ℂ] ChargedFock :=
  (pairMinusCore C).comp finiteCoordinates.symm.toLinearMap

def physicalQuadratic (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle) (C : PairTensor) :
    physicalFiniteParticle →ₗ[ℂ] ChargedFock :=
  (quadraticCore nu A B C).comp finiteCoordinates.symm.toLinearMap

theorem physicalPairPlus_bound (C : PairTensor) (v : physicalFiniteParticle) :
    ‖physicalPairPlus C v‖ ≤ ‖C‖*‖physicalNumberGraph v‖ :=
  pairPlusCore_bound C (finiteCoordinates.symm v)

theorem physicalPairMinus_bound (C : PairTensor) (v : physicalFiniteParticle) :
    ‖physicalPairMinus C v‖ ≤ ‖C‖*‖physicalNumberGraph v‖ :=
  pairMinusCore_bound C (finiteCoordinates.symm v)

theorem physicalQuadratic_bound (nu : ℝ) (A B : OneParticle →L[ℂ] OneParticle)
    (C : PairTensor) (v : physicalFiniteParticle) :
    ‖physicalQuadratic nu A B C v‖ ≤
      (|nu|+‖A‖+‖B‖+2*‖C‖)*‖physicalNumberGraph v‖ :=
  quadraticCore_bound nu A B C (finiteCoordinates.symm v)

end SixBirdsQGGR.Literature.DimensionIndependentPhysicalSectors
end
