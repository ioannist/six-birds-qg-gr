import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIComplete

/-! Strict B2 kernel and comparison transport under admitted output frames. -/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinal

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IIFinish HeadlineShadowGQuantumB2NativeR2IIComplete
open HeadlineShadowGQuantumB2R3

private abbrev Matter := CMatrix Path Path
private abbrev Label (B : Type) := Qubit × B
private abbrev Mediator (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem commute_label_diagonal (L : Gate B)
    (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0) (d : Label B → ℂ) :
    Commute L (Matrix.diagonal (d ∘ Prod.snd)) := by
  show L * Matrix.diagonal (d ∘ Prod.snd) = Matrix.diagonal (d ∘ Prod.snd) * L
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i.2 = j.2
  · simp only [Function.comp_apply, h, mul_comm]
  · rw [hL i j h, zero_mul, mul_zero]

omit [Fintype B] [Nonempty B] in
private theorem population_projector_eq_diagonal (k : Label B) :
    (1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ) =
      (Matrix.diagonal ((fun j : Label B => if j = k then (1 : ℂ) else 0) ∘ Prod.snd) :
        Gate B) := by
  ext ⟨p,i⟩ ⟨q,j⟩
  by_cases hp : p = q <;> by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp_all [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.diagonal_apply, eq_comm]

omit [Nonempty B] in
private theorem strip_conjugate (L T E : Gate B) (hU : L * Lᴴ = 1)
    (hComm : Commute L E) :
    (Lᴴ * T)ᴴ * E * (Lᴴ * T) = Tᴴ * E * T := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have he : L * E * Lᴴ = E := by
    rw [hComm.eq, Matrix.mul_assoc, hU, Matrix.mul_one]
  calc
    _ = Tᴴ * (L * E * Lᴴ) * T := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [he]

omit [Nonempty B] in
private theorem strip_compressedEffect (ω : Matter) (L T : Gate B) (hU : L * Lᴴ = 1)
    (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0) (k : Label B) :
    compressedEffect ω (Lᴴ * T) k = compressedEffect ω T k := by
  have h := strip_conjugate L T ((1 : Matter) ⊗ₖ Matrix.single k k (1 : ℂ)) hU
    (by rw [population_projector_eq_diagonal]; exact commute_label_diagonal L hL _)
  unfold compressedEffect
  simp only [h]

/-- Replacing the distinguished terminal by `L†T` preserves the full signed
annihilation law when `L` is admitted and block diagonal in mediator labels.
The local word and clock determine the same group in both contexts. -/
def stripOutputFrame (ctx : QuantumContext B) (L : Gate B) (hLmem : L ∈ ctx.G)
    (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0) : QuantumContext B where
  __ := ctx
  T := Lᴴ * ctx.T
  hT_mem := ctx.hG_mul _ (ctx.hG_adj _ hLmem) _ ctx.hT_mem
  hAnn W hW X hX := ctx.hAnn W hW X (by
    simpa only [InQuantumShadowKernel,
      strip_compressedEffect ctx.ω.matrix L ctx.T (ctx.hG_unit _ hLmem).2 hL] using hX)

/-- The kernel equality holds for all complex probes, with the original
input order effects and the original distinguished population readout. -/
theorem stripOutputFrame_kernel (ctx : QuantumContext B) (L : Gate B)
    (hLmem : L ∈ ctx.G) (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0) (X : Mediator B) :
    InQuantumShadowKernel (stripOutputFrame ctx L hLmem hL).ω.matrix
        (stripOutputFrame ctx L hLmem hL).T X ↔
      InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
  simp only [stripOutputFrame, InQuantumShadowKernel,
    strip_compressedEffect ctx.ω.matrix L ctx.T (ctx.hG_unit _ hLmem).2 hL]

/-- The exact reached comparison is invariant under the same change of frame. -/
theorem stripOutputFrame_comparison (ctx : QuantumContext B) (L : Gate B)
    (hLmem : L ∈ ctx.G) (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0) :
    reachedOrderReflection (stripOutputFrame ctx L hLmem hL) = reachedOrderReflection ctx := by
  change (Lᴴ * ctx.T)ᴴ * outputOrderSign Prod.fst * (Lᴴ * ctx.T) =
    ctx.Tᴴ * outputOrderSign Prod.fst * ctx.T
  exact strip_conjugate L ctx.T _ (ctx.hG_unit _ hLmem).2
    (commute_label_diagonal L hL (fun j => if j.1 = 0 then 1 else -1))

/-- The scalar support contradiction survives any admitted label-dependent
output dressing, at every finite nonempty bus size. -/
theorem strict_b2_false_of_single_sign_stripped_support (ctx : QuantumContext B)
    (L : Gate B) (hLmem : L ∈ ctx.G) (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0)
    (H : Mediator B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hf : ∀ i, f i = 1 ∨ f i = -1)
    (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hSign : K * ctx.ω.matrix = ε • ctx.ω.matrix)
    (P V : Matter) (hP : P.IsHermitian) (hPω : P * ctx.ω.matrix = ctx.ω.matrix)
    (hV : Vᴴ * V = 1) (hVP : Commute V P)
    (U : Mediator B) (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1)
    (hAct : (Lᴴ * ctx.T) * (P ⊗ₖ (1 : Mediator B)) = (V * P) ⊗ₖ U) : False := by
  let S := stripOutputFrame ctx L hLmem hL
  have hKernel X := (stripOutputFrame_kernel ctx L hLmem hL X).trans (hKer X)
  have hComparison : reachedOrderReflection S * (S.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * S.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    change reachedOrderReflection (stripOutputFrame ctx L hLmem hL) *
      (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) = _
    rwa [stripOutputFrame_comparison]
  exact strict_b2_false_of_single_sign_support_factor S H hH hDiag hNe hKernel
    K f hf hOpp hComparison ε hε hSign P V hP hPω hV hVP U hU hAct

/-- The two-bus split inverse contradiction allows a different admitted
frame at every output label. The stripped action can still mix the two rays. -/
theorem strict_b2_false_of_split_stripped_support (ctx : QuantumContext B)
    (L : Gate B) (hLmem : L ∈ ctx.G) (hL : ∀ i j, i.2 ≠ j.2 → L i j = 0)
    (H : Mediator B) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : Matter) (f : Label B → ℂ) (hK : K.IsHermitian)
    (hComm : Commute K ctx.ω.matrix) (hSq : K * K * ctx.ω.matrix = ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (hCard : Fintype.card B = 2)
    (P : Qubit → Matter) (hP : ∀ a, (P a).IsHermitian)
    (hPP : ∀ a b, P a * P b = if a = b then P a else 0)
    (hTr : ∀ a, (P a).trace = 1) (w : Qubit → ℂ) (hw : ∀ a, w a ≠ 0)
    (hPiece : ∀ a, reachedMatterPiece ctx.ω.matrix K (orderSign a) = w a • P a)
    (V : Matter) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) (hVP : Commute V (∑ a, P a))
    (U : Qubit → Mediator B) (hU : ∀ a, (U a)ᴴ * U a = 1 ∧ U a * (U a)ᴴ = 1)
    (hAct : ∀ a, (Lᴴ * ctx.T) * (P a ⊗ₖ (1 : Mediator B)) = (V * P a) ⊗ₖ U a) : False := by
  let S := stripOutputFrame ctx L hLmem hL
  have hKernel X := (stripOutputFrame_kernel ctx L hLmem hL X).trans (hKer X)
  have hComparison : reachedOrderReflection S * (S.ω.matrix ⊗ₖ (1 : Mediator B)) =
      (K * S.ω.matrix) ⊗ₖ Matrix.diagonal f := by
    change reachedOrderReflection (stripOutputFrame ctx L hLmem hL) *
      (ctx.ω.matrix ⊗ₖ (1 : Mediator B)) = _
    rwa [stripOutputFrame_comparison]
  exact strict_b2_false_of_split_support_frame S H hDiag hNe hKernel K f hK hComm
    hSq hComparison hf hOpp hCard P hP hPP hTr w hw hPiece V hV hVP U hU hAct

omit [Fintype B] [Nonempty B] in
/-- The embedding of a mediator input with one fixed matter vector. -/
def matterRayEmbedding (u : Path → ℂ) : Matrix (Whole (Label B)) (Label B) ℂ :=
  fun x i => u x.1 * (1 : Mediator B) x.2 i

omit [Nonempty B] in
private theorem matterRayEmbedding_conjugate (u : Path → ℂ) (ρ : Mediator B) :
    matterRayEmbedding (B := B) u * ρ * (matterRayEmbedding (B := B) u)ᴴ =
      Matrix.vecMulVec u (star u) ⊗ₖ ρ := by
  have hMul (p : Path) (i j : Label B) :
      (matterRayEmbedding (B := B) u * ρ) (p,i) j = u p * ρ i j := by
    simp [Matrix.mul_apply, matterRayEmbedding, Matrix.one_apply, ite_mul]
  ext ⟨p,i⟩ ⟨q,j⟩
  simp only [Matrix.mul_apply, hMul,
    Matrix.conjTranspose_apply, matterRayEmbedding, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm, mul_left_comm, mul_assoc]
  · intro l _ hl
    simp [Matrix.one_apply_ne hl.symm]
  · simp

omit [DecidableEq B] [Nonempty B] in
private theorem productRay_row_sep (ρ : Mediator B) (hρ : ρ.PosSemidef)
    (u v : Qubit → ℂ) (d : Label B → ℂ) :
    let M : Matrix Path (Label B) ℂ :=
      Matrix.vecMulVec (fun p : Path => u p.1 * v p.2) d
    IsPSDProductSum (M * ρ * Mᴴ) := by
  let w (p : Path) := u p.1 * v p.2
  let R : Matrix Unit (Label B) ℂ := fun _ i => d i
  let z := (R * ρ * Rᴴ) () ()
  have hz : 0 ≤ z := (hρ.mul_mul_conjTranspose_same R).diag_nonneg
  have hM : (Matrix.vecMulVec w d : Matrix Path (Label B) ℂ) * ρ *
      (Matrix.vecMulVec w d)ᴴ =
      (z • Matrix.vecMulVec u (star u)) ⊗ₖ Matrix.vecMulVec v (star v) := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply, star_mul,
      z, R, w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  intro M
  change IsPSDProductSum ((Matrix.vecMulVec w d : Matrix Path (Label B) ℂ) * ρ *
    (Matrix.vecMulVec w d)ᴴ)
  rw [hM]
  exact isPSDProductSum_single ((Matrix.posSemidef_vecMulVec_self_star u).smul hz)
    (Matrix.posSemidef_vecMulVec_self_star v)

/-- Each occupied source vector can have its own product ray at each
output label. A shared frame, orthogonality of the rays, and fixed mediator
weights are unnecessary for this all-bus separability return. -/
theorem terminal_sep_of_labelwise_product_rays {ι : Type*} [Fintype ι]
    (ctx : QuantumContext B) (ψ : ι → Path → ℂ)
    (hω : ctx.ω.matrix = ∑ a, Matrix.vecMulVec (ψ a) (star (ψ a)))
    (hAct : ∀ a k, ∃ (u v : Qubit → ℂ) (d : Label B → ℂ),
      (ctx.T * matterRayEmbedding (ψ a)).submatrix (fun p : Path => (p,k)) id =
        Matrix.vecMulVec (fun p : Path => u p.1 * v p.2) d)
    (ρ : Mediator B) (hρ : ρ.PosSemidef) : IsPSDProductSum (terminalMatter ctx ρ) := by
  let W (a : ι) : Matrix (Whole (Label B)) (Label B) ℂ :=
    ctx.T * matterRayEmbedding (B := B) (ψ a)
  let Row (a : ι) (k : Label B) : Matrix Path (Label B) ℂ :=
    (W a).submatrix (fun p : Path => (p,k)) id
  have hOut : terminalMatter ctx ρ = ∑ a, ∑ k, Row a k * ρ * (Row a k)ᴴ := by
    unfold terminalMatter
    rw [hω]
    have hTensor : (∑ a, Matrix.vecMulVec (ψ a) (star (ψ a))) ⊗ₖ ρ =
        ∑ a, (matterRayEmbedding (B := B) (ψ a) * ρ * (matterRayEmbedding (B := B) (ψ a))ᴴ) := by
      simp only [matterRayEmbedding_conjugate]
      ext ⟨p,i⟩ ⟨q,j⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
    rw [hTensor]
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    have hEach (a : ι) : ctx.T *
        (matterRayEmbedding (B := B) (ψ a) * ρ * (matterRayEmbedding (B := B) (ψ a))ᴴ) * ctx.Tᴴ =
        W a * ρ * (W a)ᴴ := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [hEach]
    ext p q
    simp only [partialTraceRight, Matrix.sum_apply]
    rw [Finset.sum_comm]
    rfl
  rw [hOut]
  refine Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero fun a _ => ?_
  refine Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero fun k _ => ?_
  obtain ⟨u,v,d,h⟩ := hAct a k
  change Row a k = _ at h
  rw [h]
  exact productRay_row_sep ρ hρ u v d

/-- Literal threshold exclusion in the labelwise product-ray subcase. -/
theorem quantum_strict_b2_r2_ii_not_gie_of_labelwise_product_rays {ι : Type*} [Fintype ι]
    (m : Model) (ctx : QuantumContext B) (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) (ψ : ι → Path → ℂ)
    (hω : ctx.ω.matrix = ∑ a, Matrix.vecMulVec (ψ a) (star (ψ a)))
    (hAct : ∀ a k, ∃ (u v : Qubit → ℂ) (d : Label B → ℂ),
      (ctx.T * matterRayEmbedding (ψ a)).submatrix (fun p : Path => (p,k)) id =
        Matrix.vecMulVec (fun p : Path => u p.1 * v p.2) d) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact isPSDProductSum_ppt (terminal_sep_of_labelwise_product_rays ctx ψ hω hAct _ ρ.positive)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2IIFinal
