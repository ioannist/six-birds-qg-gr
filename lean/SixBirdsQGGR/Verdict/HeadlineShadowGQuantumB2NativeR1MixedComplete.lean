import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3EqMatchFinish

/-! The strict-B2 matter readout on zero-diagonal probes and two uniform
exclusions obtained by evaluating opposite matrix units on an admitted word. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedComplete

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2NativeComponents
open HeadlineShadowGQuantumB2NativeComponentsClose HeadlineShadowGQuantumB2R3EqMatchFinish

open private nativeMatterReadoutLinear sharedTemporalOp_entry matterBlock sign_card
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents
open private nativeMatterReadout_single inQuantumShadowKernel_swap_iff
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close
open private product_spectator_nonscalar
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose

private abbrev Label (B : Type) := Qubit × B
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The complex subspace of probes with all diagonal entries zero. -/
def zeroDiagonal (M : Type) : Submodule ℂ (CMatrix M M) where
  carrier := {X | ∀ i, X i i = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun hX hY i => by simp [Matrix.add_apply, hX i, hY i]
  smul_mem' := fun c X hX i => by simp [Matrix.smul_apply, hX i]

/-- The matter readout of a signed continuation, as a complex-linear map. -/
def matterReadout (ctx : QuantumContext B) (W : Gate B) :
    CMatrix (Label B) (Label B) →ₗ[ℂ] CMatrix Path Path :=
  nativeMatterReadoutLinear W ctx.ω.matrix

omit [Fintype B] [Nonempty B] in
private theorem unit_mem_zeroDiagonal {i j : Label B} (hij : i ≠ j) :
    matUnit i j ∈ zeroDiagonal (Label B) := by
  intro k
  exact if_neg (fun e => hij (e.1.symm.trans e.2))


private theorem strictB2_readout_factor {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ctx : QuantumContext B) (F : CMatrix (Label B) (Label B) →ₗ[ℂ] V)
    (hAnn : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → F X = 0)
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ Y : V, ∀ X ∈ zeroDiagonal (Label B), F X = (H * X).trace • Y := by
  obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! h
    exact hNe (Matrix.ext h)
  let X₀ := (H i j)⁻¹ • matUnit j i
  have h₀ : X₀ ∈ zeroDiagonal (Label B) :=
    (zeroDiagonal (Label B)).smul_mem _ (unit_mem_zeroDiagonal (fun e => hij (e ▸ hDiag j)))
  have hTrace : (H * X₀).trace = 1 := by
    simp [X₀, Matrix.trace_smul, trace_mul_matUnit, hij]
  refine ⟨F X₀, fun X hX => ?_⟩
  have hDiff : X - (H * X).trace • X₀ ∈ zeroDiagonal (Label B) :=
    (zeroDiagonal (Label B)).sub_mem hX ((zeroDiagonal (Label B)).smul_mem _ h₀)
  have hIn : InQuantumShadowKernel ctx.ω.matrix ctx.T (X - (H * X).trace • X₀) := by
    refine (hKer _).mpr ⟨hDiff, ?_⟩
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, hTrace, smul_eq_mul,
      mul_one, sub_self]
  have hZero := hAnn _ hIn
  rwa [map_sub, map_smul, sub_eq_zero] at hZero

private theorem strictB2_readout_rank {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ctx : QuantumContext B) (F : CMatrix (Label B) (Label B) →ₗ[ℂ] V)
    (hAnn : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X → F X = 0)
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    Module.finrank ℂ ((zeroDiagonal (Label B)).map F) ≤ 1 := by
  obtain ⟨Y,hY⟩ := strictB2_readout_factor ctx F hAnn H hDiag hNe hKer
  have hLe : (zeroDiagonal (Label B)).map F ≤ ℂ ∙ Y := by
    rintro Z ⟨X, hX, rfl⟩
    rw [hY X hX]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Y)
  have h := Submodule.finrank_mono hLe
  by_cases hy : Y = 0
  · rw [hy, Submodule.span_zero_singleton, finrank_bot] at h
    omega
  · rwa [finrank_span_singleton hy] at h

/-- Every admitted signed word has complex matter-readout rank at most one
on the zero-diagonal probe space of a strict B2 context. -/
theorem strictB2_matter_readout_rank_le_one (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    Module.finrank ℂ ((zeroDiagonal (Label B)).map (matterReadout ctx W)) ≤ 1 :=
  strictB2_readout_rank ctx _ (fun X hX => (ctx.hAnn W hW X hX).1) H hDiag hNe hKer

/-- The actual population readouts of the signed continuation. -/
def populationReadout (ctx : QuantumContext B) (W : Gate B) :
    CMatrix (Label B) (Label B) →ₗ[ℂ] (Label B → ℂ) where
  toFun X k := (compressedEffect ctx.ω.matrix W k * X).trace
  map_add' X Y := by ext k; simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' z X := by ext k; simp [Matrix.trace_smul]

/-- The matter and population readouts share one phase direction. -/
theorem strictB2_joint_readout_rank_le_one (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    Module.finrank ℂ
      ((zeroDiagonal (Label B)).map ((matterReadout ctx W).prod (populationReadout ctx W))) ≤ 1 := by
  refine strictB2_readout_rank ctx _ (fun X hX => ?_) H hDiag hNe hKer
  exact Prod.ext (ctx.hAnn W hW X hX).1 (funext (ctx.hAnn W hW X hX).2)

private theorem matter_unit_minor_zero (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i j : Label B) (hij : i ≠ j) (r s u v : Path) :
    matterReadout ctx W (matUnit i j) r s * matterReadout ctx W (matUnit j i) u v =
      matterReadout ctx W (matUnit j i) r s * matterReadout ctx W (matUnit i j) u v := by
  obtain ⟨V,hV⟩ := strictB2_readout_factor ctx (matterReadout ctx W)
    (fun X hX => (ctx.hAnn W hW X hX).1) H hDiag hNe hKer
  rw [hV _ (unit_mem_zeroDiagonal hij), hV _ (unit_mem_zeroDiagonal hij.symm)]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

private theorem matter_unit_entry (ctx : QuantumContext B) (W : Gate B) (i j : Label B)
    (r s : Path) :
    matterReadout ctx W (matUnit i j) r s =
      ∑ k : Label B, ∑ v : Path, (∑ u : Path, W (r,k) (u,i) * ctx.ω.matrix u v) *
        star (W (s,k) (v,j)) := by
  change nativeMatterReadout W ctx.ω.matrix (matUnit i j) r s = _
  have he : matUnit i j = Matrix.single i j 1 := by
    ext a b
    simp only [matUnit, Matrix.single_apply, eq_comm]
  rw [he, nativeMatterReadout_single]
  simp only [Matrix.sum_apply, Matrix.mul_apply, matterBlock, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply]


private theorem unit_entry_monomial (ctx : QuantumContext B) (W : Gate B) (i j : Label B)
    (L R : Path → Whole (Label B))
    (hL : ∀ p x, W x (p,i) = if x = L p then 1 else 0)
    (hR : ∀ p x, W x (p,j) = if x = R p then 1 else 0)
    (r s : Path) :
    matterReadout ctx W (matUnit i j) r s =
      ∑ v : Path, ∑ u : Path,
        if r = (L u).1 ∧ s = (R v).1 ∧ (L u).2 = (R v).2 then ctx.ω.matrix u v else 0 := by
  rw [matter_unit_entry]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (L u).2]
  · by_cases hr : r = (L u).1 <;> by_cases hs : s = (R v).1 <;>
      by_cases h : (L u).2 = (R v).2 <;>
      simp [hL, hR, Prod.ext_iff, hr, hs, h]
  · intro k _ hk
    rw [hL, if_neg (fun e => hk (congrArg Prod.snd e)), zero_mul, zero_mul]
  · simp

private theorem exchangeA_readout (ctx : QuantumContext B) (W : Gate B)
    (label : Qubit → Label B) (hl : Function.Injective label)
    (hRoute : ∀ (a : Qubit) (p : Path) (x : Whole (Label B)),
      W x (p,label a) = if x = ((a,p.2),label p.1) then 1 else 0)
    (σ τ : QMat) (hω : ctx.ω.matrix = σ ⊗ₖ τ) (a b : Qubit) :
    matterReadout ctx W (matUnit (label a) (label b)) =
      σ.trace • ((matUnit a b) ⊗ₖ τ) := by
  ext ⟨r₀,r₁⟩ ⟨s₀,s₁⟩
  rw [unit_entry_monomial ctx W (label a) (label b) (fun p => ((a,p.2),label p.1))
    (fun p => ((b,p.2),label p.1)) (hRoute a) (hRoute b), hω]
  by_cases hr : r₀ = a <;> by_cases hs : s₀ = b
  all_goals
    simp [Prod.mk.injEq, hl.eq_iff, hr, hs, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      matUnit, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, mul_comm]
  all_goals
    fin_cases r₁ <;> fin_cases s₁ <;> simp <;> ring

private theorem exchangeB_readout (ctx : QuantumContext B) (W : Gate B)
    (label : Qubit → Label B) (hl : Function.Injective label)
    (hRoute : ∀ (b : Qubit) (p : Path) (x : Whole (Label B)),
      W x (p,label b) = if x = ((p.1,b),label p.2) then 1 else 0)
    (σ τ : QMat) (hω : ctx.ω.matrix = σ ⊗ₖ τ) (a b : Qubit) :
    matterReadout ctx W (matUnit (label a) (label b)) =
      τ.trace • (σ ⊗ₖ matUnit a b) := by
  ext ⟨r₀,r₁⟩ ⟨s₀,s₁⟩
  rw [unit_entry_monomial ctx W (label a) (label b) (fun p => ((p.1,a),label p.2))
    (fun p => ((p.1,b),label p.2)) (hRoute a) (hRoute b), hω]
  by_cases hr : r₁ = a <;> by_cases hs : s₁ = b
  all_goals
    simp [Prod.mk.injEq, hl.eq_iff, hr, hs, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      matUnit, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, mul_comm]
  all_goals
    fin_cases r₀ <;> fin_cases s₀ <;> simp <;> ring

/-- A signed word cannot exactly exchange Alice with a qubit encoded in
two mediator labels, with Bob a spectator. The column condition includes
all output rows and so expresses isolation on the chosen pair. -/
theorem strictB2_exact_exchangeA_excluded (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (σ τ : Density Qubit) (hω : ctx.ω.matrix = σ.matrix ⊗ₖ τ.matrix)
    (hτ : τ.matrix.PosDef) (label : Qubit → Label B) (hl : Function.Injective label)
    (hRoute : ∀ (a : Qubit) (p : Path) (x : Whole (Label B)),
      W x (p,label a) = if x = ((a,p.2),label p.1) then 1 else 0) : False := by
  have hm := matter_unit_minor_zero ctx W hW H hDiag hNe hKer (label 0) (label 1)
    (fun e => (by decide : (0 : Qubit) ≠ 1) (hl e)) (0,0) (1,0) (1,0) (0,0)
  rw [exchangeA_readout ctx W label hl hRoute σ.matrix τ.matrix hω 0 1,
    exchangeA_readout ctx W label hl hRoute σ.matrix τ.matrix hω 1 0] at hm
  have hn := ne_of_gt (hτ.diag_pos (i := (0 : Qubit)))
  exact (mul_ne_zero hn hn) (by
    simpa [σ.trace_one, Matrix.smul_apply, Matrix.kroneckerMap_apply, matUnit,
      smul_eq_mul] using hm)

/-- A signed word cannot exactly exchange Bob with a qubit encoded in
two mediator labels, with Alice a spectator. -/
theorem strictB2_exact_exchangeB_excluded (ctx : QuantumContext B) (W : Gate B) (hW : W ∈ ctx.G)
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (σ τ : Density Qubit) (hω : ctx.ω.matrix = σ.matrix ⊗ₖ τ.matrix)
    (hσ : σ.matrix.PosDef) (label : Qubit → Label B) (hl : Function.Injective label)
    (hRoute : ∀ (b : Qubit) (p : Path) (x : Whole (Label B)),
      W x (p,label b) = if x = ((p.1,b),label p.2) then 1 else 0) : False := by
  have hm := matter_unit_minor_zero ctx W hW H hDiag hNe hKer (label 0) (label 1)
    (fun e => (by decide : (0 : Qubit) ≠ 1) (hl e)) (0,0) (0,1) (0,1) (0,0)
  rw [exchangeB_readout ctx W label hl hRoute σ.matrix τ.matrix hω 0 1,
    exchangeB_readout ctx W label hl hRoute σ.matrix τ.matrix hω 1 0] at hm
  have hn := ne_of_gt (hσ.diag_pos (i := (0 : Qubit)))
  exact (mul_ne_zero hn hn) (by
    simpa [τ.trace_one, Matrix.smul_apply, Matrix.kroneckerMap_apply, matUnit,
      smul_eq_mul] using hm)

section Shuffle

open HeadlineShadowGQuantumB2R3 (pauliX pauliZ)

private def flipTag (p : Path) : Path := (1 - p.1, 1 - p.2)

private theorem flipTag_involutive : Function.Involutive flipTag := by
  rintro ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

private def zPhase (p : Path) : ℂ :=
  (if p.1 = 0 then 1 else -1) * (if p.2 = 0 then 1 else -1)

private theorem zPhase_unit (p : Path) : zPhase p * star (zPhase p) = 1 := by
  unfold zPhase
  split <;> split <;> simp

private theorem zz_entry (p q : Path) :
    (pauliZ ⊗ₖ pauliZ) p q = if p = q then zPhase q else 0 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauliZ, zPhase, Matrix.kroneckerMap_apply]

private theorem xx_entry (p q : Path) :
    (pauliX ⊗ₖ pauliX) p q = if p = flipTag q then 1 else 0 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [pauliX, flipTag, Matrix.kroneckerMap_apply, show (1 - 1 : Qubit) = 0 by decide]

omit [Nonempty B] in
private theorem clocked_column (D g : Gate B) (x y z : Whole (Label B)) (c : ℂ)
    (hD : ∀ u, D u y = if u = z then c else 0) :
    (g * D) x y = g x z * c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · rw [hD, if_pos rfl]
  · intro a _ ha
    rw [hD, if_neg ha, mul_zero]
  · simp

private theorem diagonal_unit_readout (ctx : QuantumContext B) (W : Gate B)
    (i j : Label B) (k : Path → Label B) (u v : Path → ℂ) (w : Path → ℝ)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hL : ∀ p x, W x (p,i) = if x = (p,k p) then u p else 0)
    (hR : ∀ p x, W x (p,j) = if x = (flipTag p,k p) then v p else 0)
    (p : Path) :
    matterReadout ctx W (matUnit i j) p (flipTag p) =
      u p * (w p : ℂ) * star (v p) := by
  rw [matter_unit_entry, hω, Finset.sum_eq_single (k p)]
  · have hSum (m : Label B) (q : Path) :
        (∑ a : Path, W (p,m) (a,i) * Matrix.diagonal (fun t => (w t : ℂ)) a q) =
          W (p,m) (q,i) * (w q : ℂ) := by
      rw [Finset.sum_eq_single q]
      · rw [Matrix.diagonal_apply_eq]
      · intro a _ ha
        rw [Matrix.diagonal_apply_ne _ ha, mul_zero]
      · simp
    simp only [hSum]
    rw [Finset.sum_eq_single p]
    · simp [hL, hR]
    · intro q _ hq
      rw [hL, if_neg (fun he => hq (congrArg Prod.fst he).symm), zero_mul, zero_mul]
    · simp
  · intro m _ hm
    apply Finset.sum_eq_zero
    intro q _
    rw [show (∑ a : Path, W (p,m) (a,i) * Matrix.diagonal (fun t => (w t : ℂ)) a q) = 0 by
      apply Finset.sum_eq_zero
      intro a _
      rw [hL, if_neg (fun he => hm ((congrArg Prod.snd he).trans
        (congrArg k (congrArg Prod.fst he)).symm)), zero_mul], zero_mul]
  · simp

private theorem opposite_unit_adjoint (ctx : QuantumContext B) (W : Gate B)
    (i j : Label B) (p q : Path) :
    matterReadout ctx W (matUnit j i) q p = star (matterReadout ctx W (matUnit i j) p q) := by
  have hUnit : (matUnit i j)ᴴ = matUnit j i := by
    ext a b
    by_cases h₁ : b = i <;> by_cases h₂ : a = j <;>
      simp [matUnit, Matrix.conjTranspose_apply, h₁, h₂]
  have he : (W * (ctx.ω.matrix ⊗ₖ matUnit i j) * Wᴴ)ᴴ =
      W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hUnit, Matrix.mul_assoc]
  change partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ) q p =
    star (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit i j) * Wᴴ) p q)
  rw [← he]
  simp only [partialTraceRight, Matrix.conjTranspose_apply]
  exact (map_sum (starRingEnd ℂ) _ _).symm

private theorem readout_norm_sq (u v : ℂ) (w : ℝ)
    (hu : u * star u = 1) (hv : v * star v = 1) :
    let z := u * (w : ℂ) * star v
    z * star z = (w : ℂ) ^ 2 := by
  dsimp only
  have hw : star (w : ℂ) = (w : ℂ) := by simp
  rw [star_mul', star_mul', star_star, hw]
  calc
    _ = (u * star u) * (v * star v) * (w : ℂ) ^ 2 := by ring
    _ = _ := by rw [hu, hv, one_mul, one_mul]

/-- A Bob-controlled fix/swap on a cross-order label pair is forbidden in
strict B2 with diagonal faithful product weights and the displayed Pauli
clocks. The four phases need only have unit modulus. -/
theorem strictB2_clocked_conditional_shuffleB_excluded
    (ctx : QuantumContext B) (g : Gate B) (hg : g ∈ ctx.G)
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (s t : Qubit → ℝ) (hs : ∀ a, 0 < s a) (ht : ∀ b, 0 < t b)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun a => (s a : ℂ)) ⊗ₖ
      Matrix.diagonal (fun b => (t b : ℂ)))
    (hA₀ : ctx.LA 0 = pauliZ) (hA₁ : ctx.LA 1 = pauliX)
    (hB₀ : ctx.LB 0 = pauliZ) (hB₁ : ctx.LB 1 = pauliX)
    (i j : Label B) (hi : i.1 = 0) (hj : j.1 = 1)
    (u v : Qubit → ℂ) (hu : ∀ b, u b * star (u b) = 1) (hv : ∀ b, v b * star (v b) = 1)
    (hFix : ∀ p x, g x (p,i) = if x = (p,if p.2 = 0 then i else j) then u p.2 else 0)
    (hSwap : ∀ p x, g x (p,j) = if x = (p,if p.2 = 0 then j else i) then v p.2 else 0) :
    False := by
  let D := sharedTemporalOp (B := B) ctx.LA ctx.LB
  let W := g * D
  let k (p : Path) := if p.2 = 0 then i else j
  let U (p : Path) := u p.2 * zPhase p
  let V (p : Path) := v (flipTag p).2
  let w (p : Path) := s p.1 * t p.2
  have hW : W ∈ ctx.G := ctx.hG_mul _ hg _ ctx.hD_mem
  have hij : i ≠ j := fun h => (by decide : (0 : Qubit) ≠ 1) (hi.symm.trans (h ▸ hj))
  have hD₀ (p : Path) (x : Whole (Label B)) :
      D x (p,i) = if x = (p,i) then zPhase p else 0 := by
    obtain ⟨q,l⟩ := x
    change sharedTemporalOp ctx.LA ctx.LB (q,l) (p,i) = _
    rw [sharedTemporalOp_entry]
    by_cases hl : l = i
    · subst l
      rw [if_pos rfl, hi, hA₀, hB₀, zz_entry]
      simp
    · simp [hl]
  have hD₁ (p : Path) (x : Whole (Label B)) :
      D x (p,j) = if x = (flipTag p,j) then 1 else 0 := by
    obtain ⟨q,l⟩ := x
    change sharedTemporalOp ctx.LA ctx.LB (q,l) (p,j) = _
    rw [sharedTemporalOp_entry]
    by_cases hl : l = j
    · subst l
      rw [if_pos rfl, hj, hA₁, hB₁, xx_entry]
      simp
    · simp [hl]
  have hL (p : Path) (x : Whole (Label B)) :
      W x (p,i) = if x = (p,k p) then U p else 0 := by
    change (g * D) x (p,i) = _
    rw [clocked_column D g x (p,i) (p,i) (zPhase p) (hD₀ p), hFix]
    simp [k, U, ite_mul]
  have hR (p : Path) (x : Whole (Label B)) :
      W x (p,j) = if x = (flipTag p,k p) then V p else 0 := by
    change (g * D) x (p,j) = _
    rw [clocked_column D g x (p,j) (flipTag p,j) 1 (hD₁ p), mul_one, hSwap]
    have hk : (if (flipTag p).2 = 0 then j else i) = k p := by
      rcases p with ⟨a,b⟩
      fin_cases b <;> simp [flipTag, k]
    rw [hk]
  have hw : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)) := by
    rw [hω, Matrix.diagonal_kronecker_diagonal]
    simp [w]
  have hNorm (p : Path) :
      matterReadout ctx W (matUnit i j) p (flipTag p) *
        star (matterReadout ctx W (matUnit i j) p (flipTag p)) = (w p : ℂ) ^ 2 := by
    rw [diagonal_unit_readout ctx W i j k U V w hw hL hR]
    refine readout_norm_sq _ _ _ ?_ (hv _)
    dsimp only [U]
    calc
      _ = (u p.2 * star (u p.2)) * (zPhase p * star (zPhase p)) := by
        simp only [star_mul']
        ring
      _ = _ := by rw [hu, zPhase_unit, one_mul]
  have hEqual (p : Path) : w p = w (flipTag p) := by
    have hm := matter_unit_minor_zero ctx W hW H hDiag hNe hKer i j hij
      p (flipTag p) (flipTag p) p
    rw [opposite_unit_adjoint ctx W i j p (flipTag p),
      opposite_unit_adjoint ctx W i j (flipTag p) p] at hm
    rw [hNorm p, mul_comm (star (matterReadout ctx W (matUnit i j) (flipTag p) p))] at hm
    have hn := hNorm (flipTag p)
    rw [flipTag_involutive p] at hn
    rw [hn] at hm
    have hr : (w p)^2 = (w (flipTag p))^2 := by exact_mod_cast hm
    have hp : 0 < w p := mul_pos (hs _) (ht _)
    have hq : 0 < w (flipTag p) := mul_pos (hs _) (ht _)
    nlinarith
  have h₀ := hEqual (0,0)
  have h₁ := hEqual (0,1)
  change s 0 * t 0 = s 1 * t 1 at h₀
  change s 0 * t 1 = s 1 * t 0 at h₁
  have hFlat : t 0 = t 1 := by
    have hz : (s 0 + s 1) * (t 0 - t 1) = 0 := by linear_combination h₀ - h₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt (add_pos (hs 0) (hs 1))))
  let σ : QMat := Matrix.diagonal (fun a => (s a : ℂ))
  let τ : QMat := Matrix.diagonal (fun b => (t b : ℂ))
  have hσ : σ.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun a => by exact_mod_cast (hs a).le)
  have hτ : τ.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun b => by exact_mod_cast (ht b).le)
  apply product_spectator_nonscalar ctx σ τ hσ hτ hω (t 0 : ℂ)
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [τ, hFlat, Matrix.smul_apply, smul_eq_mul]

/-- The same cross-order shuffle exclusion for Alice-controlled columns. -/
theorem strictB2_clocked_conditional_shuffleA_excluded
    (ctx : QuantumContext B) (g : Gate B) (hg : g ∈ ctx.G)
    (H : CMatrix (Label B) (Label B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (s t : Qubit → ℝ) (hs : ∀ a, 0 < s a) (ht : ∀ b, 0 < t b)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun a => (s a : ℂ)) ⊗ₖ
      Matrix.diagonal (fun b => (t b : ℂ)))
    (hA₀ : ctx.LA 0 = pauliZ) (hA₁ : ctx.LA 1 = pauliX)
    (hB₀ : ctx.LB 0 = pauliZ) (hB₁ : ctx.LB 1 = pauliX)
    (i j : Label B) (hi : i.1 = 0) (hj : j.1 = 1)
    (u v : Qubit → ℂ) (hu : ∀ a, u a * star (u a) = 1) (hv : ∀ a, v a * star (v a) = 1)
    (hFix : ∀ p x, g x (p,i) = if x = (p,if p.1 = 0 then i else j) then u p.1 else 0)
    (hSwap : ∀ p x, g x (p,j) = if x = (p,if p.1 = 0 then j else i) then v p.1 else 0) :
    False := by
  refine strictB2_clocked_conditional_shuffleB_excluded ctx.swap (swapWholeMatrix g) ?_
    H hDiag hNe (fun X => (inQuantumShadowKernel_swap_iff ctx X).trans (hKer X))
    t s ht hs ?_ hB₀ hB₁ hA₀ hA₁ i j hi hj u v hu hv ?_ ?_
  · change swapWholeMatrix (swapWholeMatrix g) ∈ ctx.G
    rwa [swapWholeMatrix_involutive]
  · change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  · intro p x
    let E := swapWholeEquiv (Label B)
    have h := hFix p.swap (E x)
    change swapWholeMatrix g x (p,i) =
      (if E x = E (p,if p.2 = 0 then i else j) then u p.2 else 0) at h
    simpa only [E.injective.eq_iff] using h
  · intro p x
    let E := swapWholeEquiv (Label B)
    have h := hSwap p.swap (E x)
    change swapWholeMatrix g x (p,j) =
      (if E x = E (p,if p.2 = 0 then j else i) then v p.2 else 0) at h
    simpa only [E.injective.eq_iff] using h

end Shuffle

section ReachedComparison

/-- A scalar weighted comparison confines both the terminal population
effects and the strict phase edges to the corresponding sign sectors. -/
theorem strictB2_single_matter_sign_confinement (ctx : QuantumContext B)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : CMatrix Path Path) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hKω : K * ctx.ω.matrix = ε • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    (∀ k, compressedEffect ctx.ω.matrix ctx.T k * Matrix.diagonal f =
      (ε * (if k.1 = 0 then (1 : ℂ) else -1)) • compressedEffect ctx.ω.matrix ctx.T k) ∧
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ i j, H i j ≠ 0 → f i = s ∧ f j = s := by
  refine ⟨reached_population_single_matter_sign ctx K f ε hε hKω hCompare, ?_⟩
  have hUniform : K * ctx.ω.matrix = ctx.ω.matrix ∨ K * ctx.ω.matrix = -ctx.ω.matrix := by
    rcases hε with rfl | rfl
    · exact Or.inl (by simpa only [one_smul] using hKω)
    · exact Or.inr (by simpa only [neg_one_smul] using hKω)
  obtain ⟨s, hs, hEdges, _, _⟩ :=
    ctx_uniform_comparison_single_sign_edges ctx H hH hDiag hNe hKer K f hf hOpp
      hCompare hUniform
  exact ⟨s, hs, hEdges⟩

/-- With two buses a nonzero strict phase and a scalar reached comparison
have exactly one undirected edge. No rank-three matching context is needed. -/
theorem strictB2_two_bus_single_matter_sign_one_edge (ctx : QuantumContext B)
    (hCard : Fintype.card B = 2)
    (H : CMatrix (Label B) (Label B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (K : CMatrix Path Path) (f : Label B → ℂ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) (hOpp : ∀ b, f (0,b) = -f (1,b))
    (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hKω : K * ctx.ω.matrix = ε • ctx.ω.matrix)
    (hCompare : reachedOrderReflection ctx *
      (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Label B) (Label B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    ∃ i j, i ≠ j ∧ ∀ k l, H k l ≠ 0 ↔ (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  obtain ⟨_,s,hs,hEdge⟩ :=
    strictB2_single_matter_sign_confinement ctx H hH hDiag hNe hKer K f hf hOpp ε hε hKω hCompare
  obtain ⟨i,j,he⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! hz
    exact hNe (Matrix.ext hz)
  have hij : i ≠ j := fun h => he (h ▸ hDiag j)
  let S := {k : Label B // f k = s}
  let a : S := ⟨i, (hEdge i j he).1⟩
  let b : S := ⟨j, (hEdge i j he).2⟩
  have hab : a ≠ b := fun h => hij (congrArg Subtype.val h)
  have hS : Fintype.card S = 2 := (sign_card f hf hOpp s hs).trans hCard
  have huniv : ({a,b} : Finset S) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair hab, Finset.card_univ, hS]
  have hCases (k : Label B) (hk : f k = s) : k = i ∨ k = j := by
    have hm : (⟨k,hk⟩ : S) ∈ ({a,b} : Finset S) := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hm with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h))
  have hRev : H j i ≠ 0 := by
    intro hz
    have h := congrFun (congrFun hH.eq i) j
    exact he (by simpa [Matrix.conjTranspose_apply, hz] using h.symm)
  refine ⟨i,j,hij,fun k l => ⟨?_,?_⟩⟩
  · intro hkl
    obtain ⟨hk,hl⟩ := hEdge k l hkl
    rcases hCases k hk with hki | hkj <;> rcases hCases l hl with hli | hlj
    · exact (hkl (by rw [hki,hli]; exact hDiag i)).elim
    · exact Or.inl ⟨hki,hlj⟩
    · exact Or.inr ⟨hkj,hli⟩
    · exact (hkl (by rw [hkj,hlj]; exact hDiag j)).elim
  · rintro (⟨hk,hl⟩ | ⟨hk,hl⟩)
    · simpa only [hk,hl] using he
    · simpa only [hk,hl] using hRev

end ReachedComparison

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedComplete
