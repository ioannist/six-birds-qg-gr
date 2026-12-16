import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import SixBirdsQGGR.Continuum.CommonHilbert

/-! V2.C2.JOINT. SOURCE ONLY / UNCOMPILED.
The Hilbert completion of the algebraic fourfold tensor with its actual
positive definite product inner product. No product-space surrogate is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1000
noncomputable section
open scoped TensorProduct InnerProductSpace BigOperators ComplexConjugate Topology
open Filter

namespace SixBirdsQGGR.Continuum.C2CompletedHilbertTensor

variable {A B C D A' B' C' D' : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup A'] [InnerProductSpace ℂ A']
  [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
  [NormedAddCommGroup C'] [InnerProductSpace ℂ C']
  [NormedAddCommGroup D'] [InnerProductSpace ℂ D']

abbrev Algebraic (A B C D : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] := ((A ⊗[ℂ] B) ⊗[ℂ] C) ⊗[ℂ] D

noncomputable instance instAlgebraicNormed : NormedAddCommGroup (Algebraic A B C D) := by
  letI := TensorProduct.instNormedAddCommGroup (𝕜 := ℂ) (E := A) (F := B)
  letI := TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := A) (F := B)
  letI := TensorProduct.instNormedAddCommGroup (𝕜 := ℂ) (E := A ⊗[ℂ] B) (F := C)
  letI := TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := A ⊗[ℂ] B) (F := C)
  exact TensorProduct.instNormedAddCommGroup (𝕜 := ℂ) (E := (A ⊗[ℂ] B) ⊗[ℂ] C) (F := D)

noncomputable instance instAlgebraicInner : InnerProductSpace ℂ (Algebraic A B C D) := by
  letI := TensorProduct.instNormedAddCommGroup (𝕜 := ℂ) (E := A) (F := B)
  letI := TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := A) (F := B)
  letI := TensorProduct.instNormedAddCommGroup (𝕜 := ℂ) (E := A ⊗[ℂ] B) (F := C)
  letI := TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := A ⊗[ℂ] B) (F := C)
  exact TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := (A ⊗[ℂ] B) ⊗[ℂ] C) (F := D)

abbrev Completed := UniformSpace.Completion (Algebraic A B C D)

def pure (a : A) (b : B) (c : C) (d : D) : Completed (A := A) (B := B) (C := C) (D := D) :=
  (UniformSpace.Completion.toComplₗᵢ :
    Algebraic A B C D →ₗᵢ[ℂ] Completed (A := A) (B := B) (C := C) (D := D))
      (((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] d)

@[simp] theorem pure_norm (a : A) (b : B) (c : C) (d : D) :
    ‖pure a b c d‖ = ‖a‖ * ‖b‖ * ‖c‖ * ‖d‖ := by
  letI := TensorProduct.instNormedAddCommGroup (𝕜 := ℂ) (E := A) (F := B)
  letI := TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := A) (F := B)
  letI := TensorProduct.instNormedAddCommGroup (𝕜 := ℂ) (E := A ⊗[ℂ] B) (F := C)
  letI := TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := A ⊗[ℂ] B) (F := C)
  simp [pure, TensorProduct.norm_tmul, TensorProduct.inner_tmul]

@[simp] theorem pure_inner (a a' : A) (b b' : B) (c c' : C) (d d' : D) :
    inner ℂ (pure a b c d) (pure a' b' c' d') =
      inner ℂ a a' * inner ℂ b b' * inner ℂ c c' * inner ℂ d d' := by
  letI := TensorProduct.instNormedAddCommGroup (𝕜 := ℂ) (E := A) (F := B)
  letI := TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := A) (F := B)
  letI := TensorProduct.instNormedAddCommGroup (𝕜 := ℂ) (E := A ⊗[ℂ] B) (F := C)
  letI := TensorProduct.instInnerProductSpace (𝕜 := ℂ) (E := A ⊗[ℂ] B) (F := C)
  simp [pure, TensorProduct.norm_tmul, TensorProduct.inner_tmul]

/-- The tensor map is bounded because its norm is exactly the product norm. -/
def tensorBilinear : A →L[ℂ] B →L[ℂ] A ⊗[ℂ] B :=
  (TensorProduct.mk ℂ A B).mkContinuous₂ 1 (by
    intro a b
    simp only [TensorProduct.mk_apply, TensorProduct.norm_tmul, one_mul, le_refl])

theorem tendsto_tmul {X : Type*} {l : Filter X} {a : X → A} {b : X → B}
    {a₀ : A} {b₀ : B} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun x => a x ⊗ₜ[ℂ] b x) l (𝓝 (a₀ ⊗ₜ[ℂ] b₀)) := by
  exact (tensorBilinear (A := A) (B := B)).continuous₂.tendsto
    (a₀, b₀) |>.comp (ha.prodMk_nhds hb)

theorem pure_tendsto {X : Type*} {l : Filter X}
    {a : X → A} {b : X → B} {c : X → C} {d : X → D}
    {a₀ : A} {b₀ : B} {c₀ : C} {d₀ : D}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) (hd : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun x => pure (a x) (b x) (c x) (d x)) l (𝓝 (pure a₀ b₀ c₀ d₀)) := by
  exact (UniformSpace.Completion.toComplL :
      Algebraic A B C D →L[ℂ] Completed).continuous.tendsto _ |>.comp
    (tendsto_tmul (tendsto_tmul (tendsto_tmul ha hb) hc) hd)

/-- Exact algebraic tensor lift of four isometries. -/
def algebraicMap (f : A →ₗᵢ[ℂ] A') (g : B →ₗᵢ[ℂ] B')
    (h : C →ₗᵢ[ℂ] C') (k : D →ₗᵢ[ℂ] D') :
    Algebraic A B C D →ₗᵢ[ℂ] Algebraic A' B' C' D' :=
  TensorProduct.mapIsometry (TensorProduct.mapIsometry (TensorProduct.mapIsometry f g) h) k

/-- The unique continuous extension of the algebraic isometry. -/
def completedLinearMap (f : A →ₗᵢ[ℂ] A') (g : B →ₗᵢ[ℂ] B')
    (h : C →ₗᵢ[ℂ] C') (k : D →ₗᵢ[ℂ] D') :
    Completed (A := A) (B := B) (C := C) (D := D) →L[ℂ]
      Completed (A := A') (B := B') (C := C') (D := D') :=
  ((UniformSpace.Completion.toComplL : Algebraic A' B' C' D' →L[ℂ] _).comp
    (algebraicMap f g h k).toContinuousLinearMap).extend
      UniformSpace.Completion.toComplL

@[simp] theorem completedLinearMap_coe (f : A →ₗᵢ[ℂ] A') (g : B →ₗᵢ[ℂ] B')
    (h : C →ₗᵢ[ℂ] C') (k : D →ₗᵢ[ℂ] D') (x : Algebraic A B C D) :
    completedLinearMap f g h k (x : Completed) =
      (algebraicMap f g h k x : Completed) := by
  exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) x

theorem completedLinearMap_norm (f : A →ₗᵢ[ℂ] A') (g : B →ₗᵢ[ℂ] B')
    (h : C →ₗᵢ[ℂ] C') (k : D →ₗᵢ[ℂ] D') (x : Completed) :
    ‖completedLinearMap f g h k x‖ = ‖x‖ := by
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq ((completedLinearMap f g h k).continuous.norm) continuous_norm) ?_
  intro y
  simp only [completedLinearMap_coe, UniformSpace.Completion.norm_coe,
    LinearIsometry.norm_map]

def completedMap (f : A →ₗᵢ[ℂ] A') (g : B →ₗᵢ[ℂ] B')
    (h : C →ₗᵢ[ℂ] C') (k : D →ₗᵢ[ℂ] D') :
    Completed (A := A) (B := B) (C := C) (D := D) →ₗᵢ[ℂ]
      Completed (A := A') (B := B') (C := C') (D := D') where
  __ := (completedLinearMap f g h k).toLinearMap
  norm_map' := completedLinearMap_norm f g h k

@[simp] theorem completedMap_pure (f : A →ₗᵢ[ℂ] A') (g : B →ₗᵢ[ℂ] B')
    (h : C →ₗᵢ[ℂ] C') (k : D →ₗᵢ[ℂ] D') (a : A) (b : B) (c : C) (d : D) :
    completedMap f g h k (pure a b c d) = pure (f a) (g b) (h c) (k d) := by
  change completedLinearMap f g h k
    ((((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) ⊗ₜ[ℂ] d : Algebraic A B C D) : Completed) = _
  rw [completedLinearMap_coe]
  simp [algebraicMap, pure]

theorem completedLinearMap_unique (f : A →ₗᵢ[ℂ] A') (g : B →ₗᵢ[ℂ] B')
    (h : C →ₗᵢ[ℂ] C') (k : D →ₗᵢ[ℂ] D')
    (L : Completed (A := A) (B := B) (C := C) (D := D) →L[ℂ]
      Completed (A := A') (B := B') (C := C') (D := D'))
    (hL : ∀ x : Algebraic A B C D, L ↑x = ↑(algebraicMap f g h k x)) :
    L = completedLinearMap f g h k := by
  ext x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq L.continuous (completedLinearMap f g h k).continuous) ?_
  intro y
  rw [hL, completedLinearMap_coe]

section FiniteSynthesis
variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Label := I × (E × (E × E))

def codeBasis (J : EuclideanSpace ℂ E →ₗᵢ[ℂ] H) (r : Label (I := I) (E := E)) :
    Completed (A := EuclideanSpace ℂ I) (B := H) (C := H) (D := H) :=
  pure (EuclideanSpace.single r.1 1) (J (EuclideanSpace.single r.2.1 1))
    (J (EuclideanSpace.single r.2.2.1 1)) (J (EuclideanSpace.single r.2.2.2 1))

theorem codeBasis_orthonormal (J : EuclideanSpace ℂ E →ₗᵢ[ℂ] H) :
    Orthonormal ℂ (codeBasis (I := I) J) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i,e,f,g⟩ ⟨j,h,k,l⟩
  simp [codeBasis, pure_inner, J.inner_map_map, EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply, ← ite_and, Prod.mk.injEq, and_comm, and_left_comm, and_assoc]

def codeIsometry (J : EuclideanSpace ℂ E →ₗᵢ[ℂ] H) :
    EuclideanSpace ℂ (Label (I := I) (E := E)) →ₗᵢ[ℂ]
      Completed (A := EuclideanSpace ℂ I) (B := H) (C := H) (D := H) :=
  C2CommonHilbert.synthesisIsometry (codeBasis J) (codeBasis_orthonormal J)

theorem code_coefficient (J : EuclideanSpace ℂ E →ₗᵢ[ℂ] H)
    (v : EuclideanSpace ℂ (Label (I := I) (E := E))) (r : Label) :
    inner ℂ (codeBasis J r) (codeIsometry J v) = v r := by
  change inner ℂ (codeBasis J r) (∑ s, v s • codeBasis J s) = _
  simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp (codeBasis_orthonormal J)]

private theorem single_expansion (a : EuclideanSpace ℂ I) :
    a = ∑ i, a i • EuclideanSpace.single i (1 : ℂ) := by
  ext j
  simp [EuclideanSpace.single_apply, Pi.single_apply]

/-- Full complex coefficient identification, not merely equality of norms. -/
theorem code_product (J : EuclideanSpace ℂ E →ₗᵢ[ℂ] H)
    (a : EuclideanSpace ℂ I) (u v w : EuclideanSpace ℂ E) :
    codeIsometry J (WithLp.toLp 2 (fun r : Label =>
      a r.1 * u r.2.1 * v r.2.2.1 * w r.2.2.2)) = pure a (J u) (J v) (J w) := by
  change (∑ r : Label, (a r.1 * u r.2.1 * v r.2.2.1 * w r.2.2.2) • codeBasis J r) = _
  conv_rhs => rw [single_expansion a, single_expansion u, single_expansion v,
    single_expansion w]
  simp only [codeBasis, pure, map_sum, map_smul, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul, mul_assoc, Fintype.sum_prod_type]
  simp_rw [Finset.smul_sum, smul_smul]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext f
    rw [Finset.sum_comm]
    arg 2
    ext e
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext e
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm, mul_assoc]

end FiniteSynthesis
end SixBirdsQGGR.Continuum.C2CompletedHilbertTensor
end
