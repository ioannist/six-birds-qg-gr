import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsMixed
import Mathlib.LinearAlgebra.Lagrange

/-!
# Invariant quantum shadow observables

On the whole carrier `Path × (Qubit × B)`, take the complex linear spans of
the signed-group orbits of invisible inputs and of the matter and population
observables. The pairing is the bilinear trace. Its compression returns to
the actual mediator kernel of the reached word, for every complex tangent in
that kernel and every word in the signed native alphabet.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsInvariant

open ConcreteSemantics Mediation Process
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativePairsMixed
open FixedMediatorWords hiding Qubit

open private traceMatter effect_eq_traceMatter
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs
open private trace_mul_partialTraceRight
  from SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

abbrev Labels (B : Type) := Qubit × B
abbrev Total (B : Type) := CMatrix (Whole (Labels B)) (Whole (Labels B))

/-- Heisenberg conjugation as a complex linear endomorphism. -/
def heisenberg {ι : Type*} [Fintype ι] (W : CMatrix ι ι) :
    Module.End ℂ (CMatrix ι ι) where
  toFun A := Wᴴ * A * W
  map_add' A Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' z A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The orbit span of the two actual output readouts. -/
def observableSubspace (ctx : QuantumContext B) : Submodule ℂ (Total B) :=
  Submodule.span ℂ
    ({A | ∃ W ∈ ctx.G, ∃ O : CMatrix Path Path,
        A = Wᴴ * (O ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) * W} ∪
      {A | ∃ W ∈ ctx.G, ∃ d : Labels B → ℂ,
        A = Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) * W})

/-- The orbit span of the actual complex shadow kernel, initialized with `ω`. -/
def kernelOrbit (ctx : QuantumContext B) : Submodule ℂ (Total B) :=
  Submodule.span ℂ {Y | ∃ W ∈ ctx.G, ∃ X : CMatrix (Labels B) (Labels B),
    InQuantumShadowKernel ctx.ω.matrix ctx.T X ∧
      Y = W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ}

theorem orbitSubspaces_finite (ctx : QuantumContext B) :
    Module.Finite ℂ (observableSubspace ctx) ∧ Module.Finite ℂ (kernelOrbit ctx) :=
  ⟨inferInstance, inferInstance⟩

theorem matterObservable_mem (ctx : QuantumContext B) {W : Total B} (hW : W ∈ ctx.G)
    (O : CMatrix Path Path) :
    heisenberg W (O ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) ∈ observableSubspace ctx :=
  Submodule.subset_span (Or.inl ⟨W, hW, O, rfl⟩)

theorem diagonalObservable_mem (ctx : QuantumContext B) {W : Total B} (hW : W ∈ ctx.G)
    (d : Labels B → ℂ) :
    heisenberg W ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) ∈ observableSubspace ctx :=
  Submodule.subset_span (Or.inr ⟨W, hW, d, rfl⟩)

private theorem kernelOrbit_generator_mem (ctx : QuantumContext B)
    {W : Total B} (hW : W ∈ ctx.G) {X : CMatrix (Labels B) (Labels B)}
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ ∈ kernelOrbit ctx :=
  Submodule.subset_span ⟨W, hW, X, hX, rfl⟩

private theorem heisenberg_apply {ι : Type*} [Fintype ι] (W A : CMatrix ι ι) :
    heisenberg W A = Wᴴ * A * W := rfl

private theorem heisenberg_mul_apply {ι : Type*} [Fintype ι] (V W A : CMatrix ι ι) :
    heisenberg W (heisenberg V A) = heisenberg (V * W) A := by
  simp only [heisenberg_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem observableSubspace_stable (ctx : QuantumContext B)
    {W : Total B} (hW : W ∈ ctx.G) {A : Total B} (hA : A ∈ observableSubspace ctx) :
    heisenberg W A ∈ observableSubspace ctx := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hA
  · rintro A (⟨V, hV, O, rfl⟩ | ⟨V, hV, d, rfl⟩)
    · change heisenberg W (heisenberg V _) ∈ _
      rw [heisenberg_mul_apply]
      exact matterObservable_mem ctx (ctx.hG_mul V hV W hW) O
    · change heisenberg W (heisenberg V _) ∈ _
      rw [heisenberg_mul_apply]
      exact diagonalObservable_mem ctx (ctx.hG_mul V hV W hW) d
  · intro A Y _ _ hA hY
    exact (map_add (heisenberg W) A Y).symm ▸ (observableSubspace ctx).add_mem hA hY
  · intro z A _ hA
    rw [map_smul]
    exact (observableSubspace ctx).smul_mem z hA

private theorem kernelOrbit_stable (ctx : QuantumContext B)
    {W : Total B} (hW : W ∈ ctx.G) {Y : Total B} (hY : Y ∈ kernelOrbit ctx) :
    heisenberg W Y ∈ kernelOrbit ctx := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hY
  · rintro Y ⟨V, hV, X, hX, rfl⟩
    have hh := kernelOrbit_generator_mem ctx (ctx.hG_mul Wᴴ (ctx.hG_adj W hW) V hV) hX
    simpa only [heisenberg_apply, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hh
  · intro A Y _ _ hA hY
    rw [map_add]
    exact (kernelOrbit ctx).add_mem hA hY
  · intro z A _ hA
    rw [map_smul]
    exact (kernelOrbit ctx).smul_mem z hA

private theorem map_heisenberg_eq (ctx : QuantumContext B) {W : Total B} (hW : W ∈ ctx.G)
    (S : Submodule ℂ (Total B))
    (hS : ∀ V ∈ ctx.G, ∀ A ∈ S, heisenberg V A ∈ S) :
    S.map (heisenberg W) = S := by
  apply le_antisymm
  · rintro _ ⟨A, hA, rfl⟩
    exact hS W hW A hA
  · intro A hA
    refine ⟨heisenberg Wᴴ A, hS Wᴴ (ctx.hG_adj W hW) A hA, ?_⟩
    rw [heisenberg_mul_apply, (ctx.hG_unit W hW).1]
    simp [heisenberg_apply]

theorem observableSubspace_invariant (ctx : QuantumContext B) {W : Total B} (hW : W ∈ ctx.G) :
    (observableSubspace ctx).map (heisenberg W) = observableSubspace ctx :=
  map_heisenberg_eq ctx hW _ fun _ hV _ hA => observableSubspace_stable ctx hV hA

theorem kernelOrbit_invariant (ctx : QuantumContext B) {W : Total B} (hW : W ∈ ctx.G) :
    (kernelOrbit ctx).map (heisenberg W) = kernelOrbit ctx :=
  map_heisenberg_eq ctx hW _ fun _ hV _ hA => kernelOrbit_stable ctx hV hA

theorem observableSubspace_adjoint (ctx : QuantumContext B)
    {A : Total B} (hA : A ∈ observableSubspace ctx) :
    Aᴴ ∈ observableSubspace ctx := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hA
  · rintro A (⟨W, hW, O, rfl⟩ | ⟨W, hW, d, rfl⟩)
    · simpa only [heisenberg_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        using matterObservable_mem ctx hW Oᴴ
    · simpa only [heisenberg_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
        using diagonalObservable_mem ctx hW (star d)
  · intro A Y _ _ hA hY
    rw [Matrix.conjTranspose_add]
    exact (observableSubspace ctx).add_mem hA hY
  · intro z A _ hA
    rw [Matrix.conjTranspose_smul]
    exact (observableSubspace ctx).smul_mem (star z) hA

private theorem shadowKernel_adjoint (ctx : QuantumContext B)
    {X : CMatrix (Labels B) (Labels B)} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T Xᴴ := by
  refine ⟨fun k => ?_, fun c => ?_⟩
  · rw [trace_hermitian_mul_conjTranspose _ _
      (compressedEffect_isHermitian _ ctx.ω.positive.isHermitian _ _), hX.1 k, star_zero]
  · have hh : (orderProj (B := B) c).IsHermitian := by
      rw [Matrix.IsHermitian, orderProj, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      by_cases hc : i.1 = c <;> simp [hc]
    rw [trace_hermitian_mul_conjTranspose _ _ hh, hX.2 c, star_zero]

theorem kernelOrbit_adjoint (ctx : QuantumContext B) {Y : Total B} (hY : Y ∈ kernelOrbit ctx) :
    Yᴴ ∈ kernelOrbit ctx := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hY
  · rintro Y ⟨W, hW, X, hX, rfl⟩
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, ctx.ω.positive.isHermitian.eq, Matrix.mul_assoc]
      using kernelOrbit_generator_mem ctx hW (shadowKernel_adjoint ctx hX)
  · intro A Y _ _ hA hY
    rw [Matrix.conjTranspose_add]
    exact (kernelOrbit ctx).add_mem hA hY
  · intro z A _ hA
    rw [Matrix.conjTranspose_smul]
    exact (kernelOrbit ctx).smul_mem (star z) hA


private theorem trace_conjugation_pair {ι : Type*} [Fintype ι]
    (W A Y : CMatrix ι ι) :
    (heisenberg W A * Y).trace = (A * (W * Y * Wᴴ)).trace := by
  simp only [heisenberg_apply, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Wᴴ, Matrix.mul_assoc, Matrix.mul_assoc]

omit [Nonempty B] in
private theorem trace_diagonalObservable (d : Labels B → ℂ) (Y : Total B) :
    (((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) * Y).trace =
      ∑ k : Labels B, d k * ∑ a : Path, Y (a,k) (a,k) := by
  have he : (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d =
      Matrix.diagonal (fun i : Whole (Labels B) => d i.2) := by
    ext ⟨p,i⟩ ⟨q,j⟩
    by_cases hp : p = q <;> by_cases hi : i = j <;>
      simp [Matrix.kroneckerMap_apply, hp, hi]
  rw [he, Matrix.trace]
  rw [Fintype.sum_prod_type (f := fun i : Whole (Labels B) =>
    (Matrix.diagonal (fun j : Whole (Labels B) => d j.2) * Y).diag i)]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

private theorem seed_trace_zero (ctx : QuantumContext B) {W : Total B} (hW : W ∈ ctx.G)
    {X : CMatrix (Labels B) (Labels B)} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X)
    {A : Total B} (hA :
      (∃ O : CMatrix Path Path, A = O ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) ∨
      ∃ d : Labels B → ℂ, A = (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) :
    (A * (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)).trace = 0 := by
  obtain ⟨hm, hp⟩ := ctx.hAnn W hW X hX
  rcases hA with ⟨O,rfl⟩ | ⟨d,rfl⟩
  · rw [← trace_mul_partialTraceRight, hm, Matrix.mul_zero, Matrix.trace_zero]
  · rw [trace_diagonalObservable]
    apply Finset.sum_eq_zero
    intro k _
    rw [← compressedEffect_trace_eq_diag_sum, hp k, mul_zero]

/-- Each observable annihilates the entire invariant kernel orbit. -/
theorem observable_kernel_trace_zero (ctx : QuantumContext B)
    {A Y : Total B} (hA : A ∈ observableSubspace ctx) (hY : Y ∈ kernelOrbit ctx) :
    (A * Y).trace = 0 := by
  revert hY
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · intro A hA hY
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hY
    · rintro Y ⟨W,hW,X,hX,rfl⟩
      rcases hA with ⟨V,hV,O,rfl⟩ | ⟨V,hV,d,rfl⟩
      · change (heisenberg V _ * _).trace = 0
        rw [trace_conjugation_pair]
        simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
          seed_trace_zero ctx (ctx.hG_mul V hV W hW) hX (Or.inl ⟨O,rfl⟩)
      · change (heisenberg V _ * _).trace = 0
        rw [trace_conjugation_pair]
        simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using
          seed_trace_zero ctx (ctx.hG_mul V hV W hW) hX (Or.inr ⟨d,rfl⟩)
    · intro Y Z _ _ hY hZ
      rw [Matrix.mul_add, Matrix.trace_add, hY, hZ, add_zero]
    · intro z Y _ hY
      rw [Matrix.mul_smul, Matrix.trace_smul, hY, smul_zero]
  · intro _
    simp
  · intro A C _ _ hA hC hY
    rw [Matrix.add_mul, Matrix.trace_add, hA hY, hC hY, add_zero]
  · intro z A _ hA hY
    rw [Matrix.smul_mul, Matrix.trace_smul, hA hY, smul_zero]

/-- Maternal-state compression of a whole-space observable to the mediator. -/
def shadowCompression (ctx : QuantumContext B) :
    Total B →ₗ[ℂ] CMatrix (Labels B) (Labels B) where
  toFun A := traceMatter (A * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B))))
  map_add' A C := by
    ext i j
    simp [traceMatter, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z A := by
    ext i j
    simp [traceMatter, ← Finset.mul_sum]

omit [DecidableEq B] [Nonempty B] in
private theorem traceMatter_mul_right (C : Total B) (X : CMatrix (Labels B) (Labels B)) :
    (traceMatter C * X).trace = (C * ((1 : CMatrix Path Path) ⊗ₖ X)).trace := by
  have he (p : Path) (i : Labels B) :
      (C * ((1 : CMatrix Path Path) ⊗ₖ X)) (p,i) (p,i) =
        ∑ j : Labels B, C (p,i) (p,j) * X j i := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_irrel]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      simp [hqp]
    · simp
  rw [Matrix.trace, Matrix.trace]
  rw [Fintype.sum_prod_type (f := fun i : Whole (Labels B) =>
    (C * ((1 : CMatrix Path Path) ⊗ₖ X)).diag i)]
  simp only [Matrix.diag_apply, he, Matrix.mul_apply, traceMatter, Finset.sum_mul]
  calc
    _ = ∑ i : Labels B, ∑ p : Path, ∑ j : Labels B, C (p,i) (p,j) * X j i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem shadowCompression_trace (ctx : QuantumContext B) (A : Total B)
    (X : CMatrix (Labels B) (Labels B)) :
    (shadowCompression ctx A * X).trace = (A * (ctx.ω.matrix ⊗ₖ X)).trace := by
  change (traceMatter (A * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) * X).trace = _
  rw [traceMatter_mul_right, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Exact return to the actual complex kernel, including the diagonal-B1 case. -/
theorem shadowCompression_annihilates (ctx : QuantumContext B)
    {A : Total B} (hA : A ∈ observableSubspace ctx)
    {X : CMatrix (Labels B) (Labels B)} (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (shadowCompression ctx A * X).trace = 0 := by
  rw [shadowCompression_trace]
  have hh := kernelOrbit_generator_mem ctx ctx.hG_one hX
  rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at hh
  exact observable_kernel_trace_zero ctx hA hh

open private trace_mul_unit
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

/-- In the strict-B2 presentation the compressed observable has exactly a
diagonal contribution plus one complex multiple of the visible direction. -/
theorem shadowCompression_diagonal_add (ctx : QuantumContext B)
    (H : CMatrix (Labels B) (Labels B)) (hDiag : ∀ i, H i i = 0) (hH : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {A : Total B} (hA : A ∈ observableSubspace ctx) :
    ∃ (d : Labels B → ℂ) (z : ℂ), shadowCompression ctx A = Matrix.diagonal d + z • H := by
  classical
  obtain ⟨a,b,hab,hEdge⟩ : ∃ a b : Labels B, a ≠ b ∧ H b a ≠ 0 := by
    by_contra! hn
    apply hH
    ext b a
    exact (eq_or_ne a b).elim (fun h => h ▸ hDiag a) (hn a b)
  let P : CMatrix (Labels B) (Labels B) →ₗ[ℂ] ℂ :=
    { toFun := fun X => (shadowCompression ctx A * X).trace
      map_add' := by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := by simp [Matrix.trace_smul] }
  obtain ⟨z,hz⟩ := (shadow_kernel_linear_readout_iff ctx H hKern hab hEdge P).mp
    (fun _ hX => shadowCompression_annihilates ctx hA hX)
  refine ⟨fun i => shadowCompression ctx A i i, z, ?_⟩
  ext i j
  by_cases h : i = j
  · subst j
    simp [hDiag]
  · have hEq := hz j i (Ne.symm h)
    change (shadowCompression ctx A * matUnit j i).trace = H i j • z at hEq
    rw [trace_mul_unit, smul_eq_mul, mul_comm] at hEq
    simpa [Matrix.diagonal_apply_ne _ h] using hEq


section Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Ad_W` preserves the Hilbert–Schmidt inner product when `W` is unitary. -/
theorem heisenberg_trace_inner (W : CMatrix ι ι)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (A C : CMatrix ι ι) :
    ((heisenberg W A)ᴴ * heisenberg W C).trace = (Aᴴ * C).trace := by
  calc
    _ = (Wᴴ * Aᴴ * ((W * Wᴴ) * (C * W))).trace := by
      simp only [heisenberg_apply, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = (Aᴴ * C).trace := by
      rw [hW.2, Matrix.one_mul, Matrix.mul_assoc Wᴴ, Matrix.trace_mul_comm Wᴴ]
      rw [Matrix.mul_assoc Aᴴ, Matrix.mul_assoc C, hW.2, Matrix.mul_one]

private theorem heisenberg_shift_square (W : CMatrix ι ι)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (μ : ℂ) (A : CMatrix ι ι)
    (hA : (heisenberg W - μ • 1) ((heisenberg W - μ • 1) A) = 0) :
    (heisenberg W - μ • 1) A = 0 := by
  let T := heisenberg W
  let C := (T - μ • 1) A
  by_contra hC
  have hEig : T C = μ • C := sub_eq_zero.mp hA
  have hNe : (Cᴴ * C).trace ≠ 0 :=
    fun hz => hC (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz)
  have hu := heisenberg_trace_inner W hW C C
  change ((T C)ᴴ * T C).trace = _ at hu
  simp only [hEig, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul] at hu
  have hμ : star μ * μ = 1 := by
    apply mul_right_cancel₀ hNe
    rw [one_mul, mul_comm (star μ) μ, mul_assoc, hu]
  have hm := heisenberg_trace_inner W hW C A
  change ((T C)ᴴ * T A).trace = _ at hm
  simp only [hEig, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul] at hm
  have hzero : star μ * (Cᴴ * C).trace = 0 := by
    calc
      _ = star μ * (Cᴴ * T A).trace - (star μ * μ) * (Cᴴ * A).trace := by
        conv_lhs => arg 2; arg 1; arg 2; change T A - μ • A
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        ring
      _ = 0 := by rw [hm, hμ, one_mul, sub_self]
  exact hNe ((mul_eq_zero.mp hzero).resolve_left (left_ne_zero_of_mul (hμ.trans_ne one_ne_zero)))

private theorem heisenberg_iSup_eigenspace (W : CMatrix ι ι)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) :
    (⨆ μ : ℂ, (heisenberg W).eigenspace μ) = ⊤ := by
  have hs (μ : ℂ) : (heisenberg W).maxGenEigenspace μ = (heisenberg W).eigenspace μ := by
    apply le_antisymm _ Module.End.eigenspace_le_maxGenEigenspace
    intro A hA
    obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hA
    clear hA
    apply Module.End.mem_eigenspace_iff.mpr
    apply sub_eq_zero.mp
    revert A
    induction k with
    | zero =>
      intro A hA
      have hz : A = 0 := by simpa only [pow_zero, Module.End.one_apply] using hA
      simp [hz]
    | succ k ih =>
      intro A hA
      rw [pow_succ, Module.End.mul_apply] at hA
      exact heisenberg_shift_square W hW μ A (ih hA)
  simp only [← hs, Module.End.iSup_maxGenEigenspace_eq_top]

/-- Lagrange interpolation on the distinct eigenvalues. A frequency outside
the spectrum has the zero projection. -/
def heisenbergSpectralProjection (W : CMatrix ι ι) (lam : ℂ) :
    Module.End ℂ (CMatrix ι ι) := by
  classical
  let T := heisenberg W
  exact if lam ∈ spectrum ℂ T then
    Polynomial.aeval T (Lagrange.basis T.finite_spectrum.toFinset id lam)
  else 0

omit [DecidableEq ι] in
/-- The interpolated operator is identity at its frequency and zero at all
other eigenfrequencies, including when a frequency has multiplicity. -/
theorem heisenbergSpectralProjection_apply_eigen (W : CMatrix ι ι)
    (lam μ : ℂ) {A : CMatrix ι ι} (hA : A ∈ (heisenberg W).eigenspace μ) :
    heisenbergSpectralProjection W lam A = if lam = μ then A else 0 := by
  classical
  by_cases hz : A = 0
  · subst A
    simp
  let T := heisenberg W
  let s := T.finite_spectrum.toFinset
  have hEigen : T.HasEigenvector μ A := ⟨hA,hz⟩
  have hSpec := (Module.End.hasEigenvalue_of_hasEigenvector hEigen).mem_spectrum
  have hμ : μ ∈ s := (T.finite_spectrum.mem_toFinset).mpr hSpec
  by_cases hlam : lam ∈ spectrum ℂ T
  · have hh : lam ∈ s := (T.finite_spectrum.mem_toFinset).mpr hlam
    rw [heisenbergSpectralProjection, if_pos hlam, Module.End.aeval_apply_of_hasEigenvector hEigen]
    by_cases he : lam = μ
    · subst μ
      rw [if_pos rfl]
      simpa using congrArg (fun a : ℂ => a • A)
        (Lagrange.eval_basis_self (v := id) (fun _ _ _ _ h => h) hh)
    · rw [if_neg he]
      simpa using congrArg (fun a : ℂ => a • A) (Lagrange.eval_basis_of_ne (v := id) he hμ)
  · rw [heisenbergSpectralProjection, if_neg hlam, LinearMap.zero_apply,
      if_neg (show lam ≠ μ from fun he => hlam (he.symm ▸ hSpec))]

/-- The range of the Lagrange operator is the entire indicated eigenspace. -/
theorem heisenbergSpectralProjection_range (W : CMatrix ι ι)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (lam : ℂ) :
    (heisenbergSpectralProjection W lam).range = (heisenberg W).eigenspace lam := by
  classical
  let P := heisenbergSpectralProjection W lam
  let T := heisenberg W
  apply le_antisymm
  · have h : (⨆ μ : ℂ, T.eigenspace μ) ≤ (T.eigenspace lam).comap P := by
      apply iSup_le
      intro μ A hA
      change P A ∈ T.eigenspace lam
      rw [show P A = _ from heisenbergSpectralProjection_apply_eigen W lam μ hA]
      by_cases he : lam = μ
      · subst μ
        simpa only [if_pos rfl] using hA
      · simp [he, (T.eigenspace lam).zero_mem]
    rw [heisenberg_iSup_eigenspace W hW] at h
    rintro _ ⟨A,rfl⟩
    exact h Submodule.mem_top
  · intro A hA
    exact ⟨A, by simpa using heisenbergSpectralProjection_apply_eigen W lam lam hA⟩

private theorem aeval_preserves_submodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (S : Submodule ℂ V) (hT : ∀ x ∈ S, T x ∈ S)
    (p : Polynomial ℂ) {x : V} (hx : x ∈ S) :
    Polynomial.aeval T p x ∈ S := by
  classical
  have hp (n : ℕ) : (T ^ n) x ∈ S := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hT _ ih
  rw [Polynomial.aeval_eq_sum_range]
  simp only [LinearMap.sum_apply]
  exact Submodule.sum_mem S fun n _ => S.smul_mem _ (hp n)

omit [DecidableEq ι] in
private theorem heisenbergSpectralProjection_preserves (W : CMatrix ι ι)
    (lam : ℂ) (S : Submodule ℂ (CMatrix ι ι)) (hS : ∀ A ∈ S, heisenberg W A ∈ S)
    {A : CMatrix ι ι} (hA : A ∈ S) :
    heisenbergSpectralProjection W lam A ∈ S := by
  classical
  by_cases h : lam ∈ spectrum ℂ (heisenberg W)
  · rw [heisenbergSpectralProjection, if_pos h]
    exact aeval_preserves_submodule _ S hS _ hA
  · simp [heisenbergSpectralProjection, h]

end Spectral

theorem observableSubspace_spectralProjection (ctx : QuantumContext B)
    {W : Total B} (hW : W ∈ ctx.G) (lam : ℂ) {A : Total B}
    (hA : A ∈ observableSubspace ctx) :
    heisenbergSpectralProjection W lam A ∈ observableSubspace ctx :=
  heisenbergSpectralProjection_preserves W lam _ (fun _ => observableSubspace_stable ctx hW) hA

theorem kernelOrbit_spectralProjection (ctx : QuantumContext B)
    {W : Total B} (hW : W ∈ ctx.G) (lam : ℂ) {Y : Total B}
    (hY : Y ∈ kernelOrbit ctx) :
    heisenbergSpectralProjection W lam Y ∈ kernelOrbit ctx :=
  heisenbergSpectralProjection_preserves W lam _ (fun _ => kernelOrbit_stable ctx hW) hY


theorem matterTensorIdentity_mem (ctx : QuantumContext B) (O : CMatrix Path Path) :
    O ⊗ₖ (1 : CMatrix (Labels B) (Labels B)) ∈ observableSubspace ctx := by
  simpa [heisenberg_apply] using matterObservable_mem ctx ctx.hG_one O

theorem identityTensorDiagonal_mem (ctx : QuantumContext B) (d : Labels B → ℂ) :
    (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d ∈ observableSubspace ctx := by
  simpa [heisenberg_apply] using diagonalObservable_mem ctx ctx.hG_one d

private abbrev clockBranch (ctx : QuantumContext B) (c : Qubit) : CMatrix Path Path :=
  ctx.LA c ⊗ₖ ctx.LB c

private theorem clockMatter_eq (ctx : QuantumContext B) (O : CMatrix Path Path) :
    heisenberg (sharedTemporalOp (B := B) ctx.LA ctx.LB)
        (O ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) =
      ((clockBranch ctx 0)ᴴ * O * clockBranch ctx 0) ⊗ₖ orderProj 0 +
      ((clockBranch ctx 1)ᴴ * O * clockBranch ctx 1) ⊗ₖ orderProj 1 := by
  classical
  simp only [heisenberg_apply, sharedTemporalOp, Fin.sum_univ_two, Matrix.conjTranspose_add,
    Matrix.conjTranspose_kronecker, (orderProj_herm _).eq,
    Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    orderProj_mul, if_true, clockBranch, if_neg (show (0 : Qubit) ≠ 1 by decide),
    if_neg (show (1 : Qubit) ≠ 0 by decide), Matrix.kronecker_zero, zero_add, add_zero]

/-- An exact order-isolation law. The two branch conjugates contribute through
their difference, which can be placed on either order projector. -/
theorem temporalBranchDifference_mem (ctx : QuantumContext B) (O : CMatrix Path Path)
    (c : Qubit) :
    (((ctx.LA 0 ⊗ₖ ctx.LB 0)ᴴ * O * (ctx.LA 0 ⊗ₖ ctx.LB 0)) -
      ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * O * (ctx.LA 1 ⊗ₖ ctx.LB 1))) ⊗ₖ orderProj c ∈
      observableSubspace ctx := by
  let A := (clockBranch ctx 0)ᴴ * O * clockBranch ctx 0
  let C := (clockBranch ctx 1)ᴴ * O * clockBranch ctx 1
  have h := matterObservable_mem ctx ctx.hD_mem O
  rw [clockMatter_eq] at h
  change A ⊗ₖ orderProj 0 + C ⊗ₖ orderProj 1 ∈ observableSubspace ctx at h
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> decide
  have hSub (c : Qubit) : (A - C) ⊗ₖ orderProj (B := B) c =
      A ⊗ₖ orderProj c - C ⊗ₖ orderProj c := by
    ext i j
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
  rcases hc with rfl | rfl
  · have he : (A - C) ⊗ₖ orderProj (B := B) 0 =
        (A ⊗ₖ orderProj 0 + C ⊗ₖ orderProj 1) -
        C ⊗ₖ (1 : CMatrix (Labels B) (Labels B)) := by
      rw [← orderProj_add_sum, Matrix.kronecker_add, hSub]
      abel
    rw [he]
    exact (observableSubspace ctx).sub_mem h (matterTensorIdentity_mem ctx C)
  · have he : (A - C) ⊗ₖ orderProj (B := B) 1 =
        A ⊗ₖ (1 : CMatrix (Labels B) (Labels B)) -
        (A ⊗ₖ orderProj 0 + C ⊗ₖ orderProj 1) := by
      rw [← orderProj_add_sum, Matrix.kronecker_add, hSub]
      abel
    rw [he]
    exact (observableSubspace ctx).sub_mem (matterTensorIdentity_mem ctx A) h

/-- The pulled output-order comparison (J) in the same whole-space frame
as the reached circuit. -/
def reachedOrderObservable (ctx : QuantumContext B) : Total B :=
  heisenberg ctx.T ((1 : CMatrix Path Path) ⊗ₖ (orderProj 0 - orderProj 1))

theorem reachedOrderObservable_mem (ctx : QuantumContext B) :
    reachedOrderObservable ctx ∈ observableSubspace ctx := by
  let d : Labels B → ℂ := fun i => (if i.1 = 0 then 1 else 0) - (if i.1 = 1 then 1 else 0)
  have he : Matrix.diagonal d = orderProj (B := B) 0 - orderProj 1 := by
    simp only [orderProj, d, ← Matrix.diagonal_sub]
  rw [reachedOrderObservable, ← he]
  exact diagonalObservable_mem ctx ctx.hT_mem d

theorem reachedOrderObservable_compression (ctx : QuantumContext B)
    (K : CMatrix Path Path) (f : Labels B → ℂ)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    shadowCompression ctx (reachedOrderObservable ctx) = (K * ctx.ω.matrix).trace • Matrix.diagonal f := by
  change traceMatter (reachedOrderObservable ctx *
    (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) = _
  rw [hJ]
  ext i j
  simp only [traceMatter, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

private theorem terminalEffect_eq_shadowCompression (ctx : QuantumContext B) (k : Labels B) :
    compressedEffect ctx.ω.matrix ctx.T k =
      shadowCompression ctx (heisenberg ctx.T ((1 : CMatrix Path Path) ⊗ₖ
        Matrix.diagonal (fun l : Labels B => if l = k then (1 : ℂ) else 0))) := by
  have he : Matrix.diagonal (fun l : Labels B => if l = k then (1 : ℂ) else 0) =
      Matrix.single k k 1 := by
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases ha : a = k <;> simp [Matrix.single_apply, ha, eq_comm]
    · have hPair : ¬ (k = a ∧ k = b) := fun ⟨ha,hb⟩ => hab (ha.symm.trans hb)
      simp [Matrix.diagonal_apply_ne _ hab, hPair]
  rw [he, effect_eq_traceMatter]
  rfl

theorem diagonalB1_iff_all_observables_compress_diagonal (ctx : QuantumContext B) :
    IsDiagonalB1 ctx ↔ ∀ A ∈ observableSubspace ctx, ∀ i j : Labels B, i ≠ j →
      shadowCompression ctx A i j = 0 := by
  constructor
  · intro h A hA i j hij
    have hh := shadowCompression_annihilates ctx hA (h j i (Ne.symm hij))
    rwa [trace_mul_unit] at hh
  · intro h
    apply (isDiagonalB1_iff_effects_diag ctx).mpr
    intro k i j hij
    rw [terminalEffect_eq_shadowCompression]
    exact h _ (diagonalObservable_mem ctx ctx.hT_mem _) i j hij

private theorem clockBranch_unitary (ctx : QuantumContext B) (c : Qubit) :
    (clockBranch ctx c)ᴴ * clockBranch ctx c = 1 ∧
      clockBranch ctx c * (clockBranch ctx c)ᴴ = 1 := by
  constructor <;> simp [clockBranch, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    (ctx.hLA_unit c).1, (ctx.hLA_unit c).2, (ctx.hLB_unit c).1, (ctx.hLB_unit c).2]

/-- A nonfixed eigenmatrix of the relative matter conjugation can be
isolated on either order. The condition is on the eigenmatrix itself. -/
theorem temporalRelativeEigenmatrix_mem (ctx : QuantumContext B) (A : CMatrix Path Path)
    (μ : ℂ) (hμ : μ ≠ 1)
    (hEig : heisenberg ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0)) A = μ • A)
    (c : Qubit) :
    A ⊗ₖ orderProj c ∈ observableSubspace ctx := by
  let O := clockBranch ctx 1 * A * (clockBranch ctx 1)ᴴ
  have h1 : (clockBranch ctx 1)ᴴ * O * clockBranch ctx 1 = A := by
    dsimp only [O]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (clockBranch ctx 1)ᴴ,
      (clockBranch_unitary ctx 1).1, Matrix.one_mul,
      Matrix.mul_assoc, (clockBranch_unitary ctx 1).1, Matrix.mul_one]
  have h0 : (clockBranch ctx 0)ᴴ * O * clockBranch ctx 0 = μ • A := by
    convert hEig using 1
    simp only [O, heisenberg_apply, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h := temporalBranchDifference_mem ctx O c
  rw [h0, h1, show μ • A - A = (μ - 1) • A by simp [sub_smul], Matrix.smul_kronecker] at h
  have hn : μ - 1 ≠ 0 := sub_ne_zero.mpr hμ
  have hh := (observableSubspace ctx).smul_mem (μ - 1)⁻¹ h
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hh


/-- For arbitrary matter observables, the whole component outside the
fixed eigenspace of the relative branch conjugation can be isolated. -/
theorem temporalRelativeNonfixed_mem (ctx : QuantumContext B) (A : CMatrix Path Path) (c : Qubit) :
    (A - heisenbergSpectralProjection ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ *
        (ctx.LA 0 ⊗ₖ ctx.LB 0)) 1 A) ⊗ₖ orderProj c ∈ observableSubspace ctx := by
  classical
  let R := (clockBranch ctx 1)ᴴ * clockBranch ctx 0
  let P := heisenbergSpectralProjection R 1
  let liftOrder : CMatrix Path Path →ₗ[ℂ] Total B :=
    { toFun := fun C => C ⊗ₖ orderProj c
      map_add' := fun C E => Matrix.add_kronecker C E _
      map_smul' := fun z C => Matrix.smul_kronecker z C _ }
  have hR : Rᴴ * R = 1 ∧ R * Rᴴ = 1 := by
    constructor
    · change ((clockBranch ctx 1)ᴴ * clockBranch ctx 0)ᴴ *
        ((clockBranch ctx 1)ᴴ * clockBranch ctx 0) = 1
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc, Matrix.mul_assoc (clockBranch ctx 0)ᴴ,
        (clockBranch_unitary ctx 1).2, Matrix.mul_one, (clockBranch_unitary ctx 0).1]
    · change ((clockBranch ctx 1)ᴴ * clockBranch ctx 0) *
        ((clockBranch ctx 1)ᴴ * clockBranch ctx 0)ᴴ = 1
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc, Matrix.mul_assoc (clockBranch ctx 1)ᴴ,
        (clockBranch_unitary ctx 0).2, Matrix.mul_one, (clockBranch_unitary ctx 1).1]
  have h : (⨆ μ : ℂ, (heisenberg R).eigenspace μ) ≤
      (observableSubspace ctx).comap (liftOrder.comp (1 - P)) := by
    apply iSup_le
    intro μ C hC
    change (C - P C) ⊗ₖ orderProj c ∈ observableSubspace ctx
    rw [show P C = _ from heisenbergSpectralProjection_apply_eigen R 1 μ hC]
    by_cases hμ : 1 = μ
    · simp [hμ]
    · rw [if_neg hμ, sub_zero]
      exact temporalRelativeEigenmatrix_mem ctx C μ (Ne.symm hμ) (Module.End.mem_eigenspace_iff.mp hC) c
  rw [heisenberg_iSup_eigenspace R hR] at h
  exact h (Submodule.mem_top (x := A))

open private unit_diag_zero
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

private theorem quantumShadowKernel_has_nonzero (ctx : QuantumContext B) :
    ∃ X : CMatrix (Labels B) (Labels B), X ≠ 0 ∧
      InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
  classical
  let b := Classical.choice ‹Nonempty B›
  let i : Labels B := (0,b)
  let j : Labels B := (1,b)
  have hij : i ≠ j := fun h => (by decide : (0 : Qubit) ≠ 1) (congrArg Prod.fst h)
  have hne : matUnit i j ≠ 0 := by
    intro he
    have hh := congrFun (congrFun he i) j
    simp [matUnit] at hh
  rcases quantum_shadow_dichotomy ctx with h | ⟨H,_,_,_,_,hKern,_⟩
  · exact ⟨matUnit i j, hne, h i j hij⟩
  by_cases h : H j i = 0
  · refine ⟨matUnit i j, hne, (hKern _).mpr ⟨unit_diag_zero hij, ?_⟩⟩
    rwa [trace_mul_unit]
  let X := H j i • matUnit j i - H i j • matUnit i j
  refine ⟨X, ?_, (hKern X).mpr ⟨fun k => ?_, ?_⟩⟩
  · intro hh
    apply h
    simpa [X, matUnit, hij, Ne.symm hij] using congrFun (congrFun hh j) i
  · simp only [X, Matrix.sub_apply, Matrix.smul_apply, unit_diag_zero hij,
      unit_diag_zero (Ne.symm hij), smul_zero, sub_zero]
  · simp only [X, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
      trace_mul_unit, smul_eq_mul]
    ring

/-- A full observable orbit is incompatible with every native quantum
shadow, for any finite nonempty bus. This tests the full orbit of a
concrete alphabet without relying on a prescribed word depth. -/
theorem observableSubspace_ne_top (ctx : QuantumContext B) : observableSubspace ctx ≠ ⊤ := by
  intro h
  obtain ⟨X,hNe,hX⟩ := quantumShadowKernel_has_nonzero ctx
  let Y := ctx.ω.matrix ⊗ₖ X
  have hY : Y ∈ kernelOrbit ctx := by
    simpa using kernelOrbit_generator_mem ctx ctx.hG_one hX
  have hA : Yᴴ ∈ observableSubspace ctx := h.symm ▸ Submodule.mem_top
  have hZero : Y = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (observable_kernel_trace_zero ctx hA hY)
  have hDiag : ∃ p : Path, ctx.ω.matrix p p ≠ 0 := by
    by_contra! hn
    have ht : ctx.ω.matrix.trace = 0 := by simp [Matrix.trace, hn]
    exact zero_ne_one (ht.symm.trans ctx.ω.trace_one)
  obtain ⟨p,hp⟩ := hDiag
  apply hNe
  ext i j
  have hh := congrFun (congrFun hZero (p,i)) (p,j)
  exact (mul_eq_zero.mp hh).resolve_left hp

private theorem partialTranspose_pairing (Q R : CMatrix Path Path) :
    (Classification.partialTranspose Q * R).trace = (Q * Classification.partialTranspose R).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Classification.partialTranspose]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ c : Qubit, ∑ b : Qubit, ∑ d : Qubit, Q (a,d) (c,b) * R (c,d) (a,b) :=
      Finset.sum_comm
    _ = ∑ c : Qubit, ∑ d : Qubit, ∑ b : Qubit, Q (a,d) (c,b) * R (c,d) (a,b) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The compressed partially transposed witness gives the exact expectation
on the reached matter output for every complex mediator matrix. -/
theorem reachedPartialTransposeWitness_trace (ctx : QuantumContext B)
    (Q : CMatrix Path Path) (X : CMatrix (Labels B) (Labels B)) :
    (shadowCompression ctx (heisenberg ctx.T (Classification.partialTranspose Q ⊗ₖ
      (1 : CMatrix (Labels B) (Labels B)))) * X).trace =
    (Q * Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ))).trace := by
  rw [shadowCompression_trace, trace_conjugation_pair, ← trace_mul_partialTraceRight,
    partialTranspose_pairing]

/-- Exact dual PPT test on the reached matter marginal. Confinement of its
witnesses in the compressed observable space is available via
`matterObservable_mem` and `shadowCompression_annihilates`. -/
theorem reachedPPT_iff_dual_nonneg (ctx : QuantumContext B)
    (X : CMatrix (Labels B) (Labels B)) (hX : X.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ))).PosSemidef ↔
    ∀ q : Path → ℂ,
      0 ≤ (shadowCompression ctx (heisenberg ctx.T
        (Classification.partialTranspose (Matrix.vecMulVec q (star q)) ⊗ₖ
          (1 : CMatrix (Labels B) (Labels B)))) * X).trace := by
  let R := partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)
  have hR : R.IsHermitian :=
    (partialTraceRight_posSemidef ((ctx.ω.positive.kronecker hX).mul_mul_conjTranspose_same _)).isHermitian
  have hpt : (Classification.partialTranspose R).IsHermitian := by
    ext ⟨a,b⟩ ⟨c,d⟩
    exact congrFun (congrFun hR.eq (a,d)) (c,b)
  have hw (q : Path → ℂ) :
      (Matrix.vecMulVec q (star q) * Classification.partialTranspose R).trace =
        star q ⬝ᵥ (Classification.partialTranspose R).mulVec q := by
    rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  simp_rw [reachedPartialTransposeWitness_trace]
  change (Classification.partialTranspose R).PosSemidef ↔
    ∀ q : Path → ℂ, 0 ≤ (Matrix.vecMulVec q (star q) * Classification.partialTranspose R).trace
  simp_rw [hw]
  exact ⟨fun h => h.dotProduct_mulVec_nonneg, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hpt⟩


/-- Confinement at the input is equivalent to annihilation of the full orbit,
with the quantified invariant observable space held fixed. -/
theorem trace_annihilation_iff_compression (ctx : QuantumContext B) :
    (∀ A ∈ observableSubspace ctx, ∀ Y ∈ kernelOrbit ctx, (A * Y).trace = 0) ↔
    (∀ A ∈ observableSubspace ctx, ∀ X : CMatrix (Labels B) (Labels B),
      InQuantumShadowKernel ctx.ω.matrix ctx.T X → (shadowCompression ctx A * X).trace = 0) := by
  constructor
  · intro h A hA X hX
    rw [shadowCompression_trace]
    apply h A hA
    simpa using kernelOrbit_generator_mem ctx ctx.hG_one hX
  · intro h A hA Y hY
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hY
    · rintro Y ⟨W,hW,X,hX,rfl⟩
      have hh := h _ (observableSubspace_stable ctx hW hA) X hX
      rwa [shadowCompression_trace, trace_conjugation_pair] at hh
    · intro A₁ A₂ _ _ h₁ h₂
      rw [Matrix.mul_add, Matrix.trace_add, h₁, h₂, add_zero]
    · intro z C _ hC
      rw [Matrix.mul_smul, Matrix.trace_smul, hC, smul_zero]

/-- With invertible matter, the reached weighted comparison determines (J)
on the entire whole-space carrier. -/
theorem reachedOrderObservable_factor_of_rightInverse (ctx : QuantumContext B)
    (K Q : CMatrix Path Path) (f : Labels B → ℂ) (hQ : ctx.ω.matrix * Q = 1)
    (hJ : reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) =
      (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f) :
    reachedOrderObservable ctx = K ⊗ₖ Matrix.diagonal f := by
  let V := Q ⊗ₖ (1 : CMatrix (Labels B) (Labels B))
  calc
    reachedOrderObservable ctx =
        (reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) * V := by
      rw [Matrix.mul_assoc]
      dsimp only [V]
      rw [← Matrix.mul_kronecker_mul, hQ, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
    _ = K ⊗ₖ Matrix.diagonal f := by
      rw [hJ]
      dsimp only [V]
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc K, hQ, Matrix.mul_one, Matrix.mul_one]

open HeadlineShadowGQuantumB2NativePairs (native_reached_comparison_sign)
open private native_extract_context_with_layout
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairs

/-- Literal model applicability, in the reached order frame, of the
proper observable subspace and the compressed comparison identity. -/
theorem quantum_model_invariant_observable_comparison (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum) :
    ∃ (rest : ℕ) (hrest : 0 < rest) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∃ ctx : QuantumContext (Fin rest),
        m.core.order = .shared rest e ∧ ctx.ω = m.point.matter ∧
        ctx.T = reindexedCircuit m e m.core.word ∧ observableSubspace ctx ≠ ⊤ ∧
        partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ (m.point.mediator.reindex e).matrix) * ctx.Tᴴ) =
          (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix ∧
        ∃ (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ),
          K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix ∧
          (∀ i, f i = 1 ∨ f i = -1) ∧ (∀ b, f (0,b) = -f (1,b)) ∧
          reachedOrderObservable ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels (Fin rest)) (Labels (Fin rest)))) =
            (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
          shadowCompression ctx (reachedOrderObservable ctx) = (K * ctx.ω.matrix).trace • Matrix.diagonal f := by
  obtain ⟨rest, hrest, e, ctx, _, hOrder, hMatter, _, _, hT, hOutput⟩ :=
    native_extract_context_with_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨f, _, rfl, hf, hOpp, _, _, _, _, _, K, hCmp, _, hK, hComm, hSq⟩ :=
    native_reached_comparison_sign kappa m hB hG hBg e hOrder ctx hMatter hT 0 (Submodule.zero_mem _)
  refine ⟨rest,hrest,e,ctx,hOrder,hMatter,hT,observableSubspace_ne_top ctx,hOutput,
    K,f,hK,hComm,hSq,hf,hOpp,hCmp,?_⟩
  exact reachedOrderObservable_compression ctx K f hCmp


theorem shadowCompression_identityTensorDiagonal (ctx : QuantumContext B) (d : Labels B → ℂ) :
    shadowCompression ctx ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) = Matrix.diagonal d := by
  change traceMatter (((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d) *
    (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [traceMatter, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
  change ctx.ω.matrix.trace * Matrix.diagonal d i j = _
  rw [ctx.ω.trace_one, one_mul]

/-- The strict shadow is exactly the image of the invariant observable
space. In particular its visible direction is already attained by a
linear combination of a terminal population and identity-word seeds. -/
theorem shadowCompression_image_iff (ctx : QuantumContext B) (hStrict : ¬ IsDiagonalB1 ctx)
    (H : CMatrix (Labels B) (Labels B)) (hDiag : ∀ i, H i i = 0) (hH : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (C : CMatrix (Labels B) (Labels B)) :
    C ∈ (observableSubspace ctx).map (shadowCompression ctx) ↔
      ∃ (d : Labels B → ℂ) (z : ℂ), C = Matrix.diagonal d + z • H := by
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact shadowCompression_diagonal_add ctx H hDiag hH hKern hA
  · rintro ⟨d,z,rfl⟩
    obtain ⟨k,i,j,hij,hk⟩ : ∃ k i j : Labels B, i ≠ j ∧
        compressedEffect ctx.ω.matrix ctx.T k i j ≠ 0 := by
      by_contra! h
      exact hStrict ((isDiagonalB1_iff_effects_diag ctx).mpr h)
    let e : Labels B → ℂ := fun l => if l = k then 1 else 0
    let A := heisenberg ctx.T ((1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal e)
    have hA : A ∈ observableSubspace ctx := diagonalObservable_mem ctx ctx.hT_mem e
    have hne : shadowCompression ctx A i j ≠ 0 := by
      rw [terminalEffect_eq_shadowCompression] at hk
      exact hk
    obtain ⟨d₀,z₀,hA₀⟩ := shadowCompression_diagonal_add ctx H hDiag hH hKern hA
    have hz₀ : z₀ ≠ 0 := by
      intro he
      apply hne
      simp [hA₀, he, Matrix.diagonal_apply_ne _ hij]
    let c := z / z₀
    let d₁ : Labels B → ℂ := fun k => d k - c * d₀ k
    have hc : c * z₀ = z := div_mul_cancel₀ z hz₀
    refine ⟨c • A + (1 : CMatrix Path Path) ⊗ₖ Matrix.diagonal d₁,
      (observableSubspace ctx).add_mem ((observableSubspace ctx).smul_mem c hA)
        (identityTensorDiagonal_mem ctx d₁), ?_⟩
    have hd : c • Matrix.diagonal d₀ + Matrix.diagonal d₁ = Matrix.diagonal d := by
      ext k l
      by_cases h : k = l
      · subst l
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, d₁]
        ring
      · simp [Matrix.diagonal_apply_ne _ h]
    rw [map_add, map_smul, shadowCompression_identityTensorDiagonal,
      hA₀, smul_add, smul_smul, hc, add_right_comm, hd]

/-!
## Exact four-label controls

The frozen parent's Type I `(Dh)^2`, `BAB`, `ABA` and orthogonal Type II
`AB` controls give respective pairs of orbit and compression dimensions
`(72,6), (128,8), (87,8), (124,8)`. Exact Gaussian-rational elimination
verified an invariant basis in each case. The phase clock's projected ranks,
in frequency order `1,-1,i,-i`, are `(24,8,20,20)`, `(48,16,32,32)`,
and `(31,12,22,22)` in the orbit, and `(6,4,5,5)`, `(8,8,8,8)`, and
`(8,6,8,8)` after compression. The Type II clock has projected ranks
`(63,61)` and compressed ranks `(8,0)` at `1,-1`.

For the phase clock, each of the four order block types has frequency
multiplicities `(24,8,16,16)` in the whole matrix space. In the orbit
generated by the clock alone, the difference of the `00` and `10` matter
diagonal entries is equal at the two orders for any fixed bus label. For
`O = Z ⊗ I + E₀₁` the relative commutator is nonzero, but `O ⊗ P₀`
violates this orbit identity with residual two. The fixed component of
`O` therefore matters in the proposed order separation.

For a second test, use parity `F = Z ⊗ Z`, the bus-to-order CNOT `C`,
and a Hadamard `R₀` on the label pair `00,11`, extended by identity.
With `R₁` the identity or a Hadamard on `01,10`, the terminal
`P₊ ⊗ C R₀ + P₋ ⊗ X_order C R₁` has `J = K ⊗ F` for
`P± = (I ± K)/2` and `K² = I`. For rank-two nonorthogonal inputs,
choose the matter sign on the support as `(2ω - S)/sqrt(2 trace(ω²) - 1)`,
where `S` projects onto the two input rays' span. A split sign on its
orthogonal complement gives two eigenvectors per sign on the full matter
space. A two-qubit basis change for this sign can be implemented by
swapping a matter qubit into the bus, applying the other site's gate,
and swapping back. Direct exact compression gives one or two visible
edges and rank five for the indicated one-edge and unequal-sign test cases.
The balanced orthogonal two-edge control with unequal matter signs instead
has shadow rank four and zero comparison bias.

For the non-Clifford extensions, take two independent `4 × 4` Cayley
blocks on each site's fixed-order subspaces. Use `(4I-S)⁻¹(4I+S)` for
skew-Hermitian `S = A - Aᴴ` with Gaussian-integer `A`. The sampled
alphabets containing the phase clock and `C` have orbit dimension 256,
certified by full modular rank at 73, and compression dimension 16 for
the Type I, orthogonal and nonorthogonal Type II, and invertible product
sources tested. This rules out native kernel annihilation for those
alphabets even when the exact terminal comparison is imposed.

The direct dual sign has a separate enlarged-domain control. For
`T = CZ ⊗ I`, both the phase clock and the terminal preserve mediator
labels, so all mediator off-diagonal matrices are invisible for their
entire group and `J = I ⊗ Z_order`. Yet the Type I state and the
orthogonal Type II state with weight `3/4` return negativity `1/4`.
Two `(I + X/2)/2` factors return `1/16`. The terminal in this control
is a two-site matter operation. A proof on the native alphabet still
needs its locality hypothesis to obtain the sign or the required bound.
-/


section LocalObservables

abbrev SiteMatrix (B : Type) := CMatrix (Qubit × Labels B) (Qubit × Labels B)

private def siteALiftLinear : SiteMatrix B →ₗ[ℂ] Total B where
  toFun := localLiftA
  map_add' X Y := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    simp only [localLiftA_apply, Matrix.add_apply, mul_add]
  map_smul' z X := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    simp only [localLiftA_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private def siteBLiftLinear : SiteMatrix B →ₗ[ℂ] Total B where
  toFun := localLiftB
  map_add' X Y := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    simp only [localLiftB_apply, Matrix.add_apply, mul_add]
  map_smul' z X := by
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    simp only [localLiftB_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The site-A/mediator observables whose spectator-identity lift belongs to the full orbit. -/
def siteAObservableSlice (ctx : QuantumContext B) : Submodule ℂ (SiteMatrix B) :=
  (observableSubspace ctx).comap siteALiftLinear

/-- The site-B/mediator observables whose spectator-identity lift belongs to the full orbit. -/
def siteBObservableSlice (ctx : QuantumContext B) : Submodule ℂ (SiteMatrix B) :=
  (observableSubspace ctx).comap siteBLiftLinear

private theorem siteAObservableSlice_stable (ctx : QuantumContext B)
    {g : SiteMatrix B} (hg : localLiftA g ∈ ctx.G)
    {A : SiteMatrix B} (hA : A ∈ siteAObservableSlice ctx) :
    heisenberg g A ∈ siteAObservableSlice ctx := by
  change localLiftA (heisenberg g A) ∈ observableSubspace ctx
  rw [heisenberg_apply, ← localLiftA_mul, ← localLiftA_mul, ← localLiftA_conjTranspose]
  exact observableSubspace_stable ctx hg hA

private theorem siteBObservableSlice_stable (ctx : QuantumContext B)
    {g : SiteMatrix B} (hg : localLiftB g ∈ ctx.G)
    {A : SiteMatrix B} (hA : A ∈ siteBObservableSlice ctx) :
    heisenberg g A ∈ siteBObservableSlice ctx := by
  change localLiftB (heisenberg g A) ∈ observableSubspace ctx
  rw [heisenberg_apply, ← localLiftB_mul, ← localLiftB_mul, ← localLiftB_conjTranspose]
  exact observableSubspace_stable ctx hg hA

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem localLiftA_injective :
    Function.Injective (localLiftA (M := Labels B)) := by
  intro X Y h
  ext ⟨a,i⟩ ⟨b,j⟩
  simpa using congrFun (congrFun h ((a,0),i)) ((b,0),j)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem localLiftB_injective :
    Function.Injective (localLiftB (M := Labels B)) := by
  intro X Y h
  ext ⟨a,i⟩ ⟨b,j⟩
  simpa using congrFun (congrFun h ((0,a),i)) ((0,b),j)

theorem siteAObservableSlice_invariant (ctx : QuantumContext B)
    {g : SiteMatrix B} (hg : localLiftA g ∈ ctx.G) :
    (siteAObservableSlice ctx).map (heisenberg g) = siteAObservableSlice ctx := by
  apply le_antisymm
  · rintro _ ⟨A,hA,rfl⟩
    exact siteAObservableSlice_stable ctx hg hA
  · intro A hA
    have hg' : localLiftA gᴴ ∈ ctx.G := by
      rw [← localLiftA_conjTranspose]
      exact ctx.hG_adj _ hg
    have hU : gᴴ * g = 1 := localLiftA_injective (B := B) (by
      rw [← localLiftA_mul, ← localLiftA_conjTranspose, (ctx.hG_unit _ hg).1, localLiftA_one])
    refine ⟨heisenberg gᴴ A, siteAObservableSlice_stable ctx hg' hA, ?_⟩
    rw [heisenberg_mul_apply, hU]
    simp [heisenberg_apply]

theorem siteBObservableSlice_invariant (ctx : QuantumContext B)
    {g : SiteMatrix B} (hg : localLiftB g ∈ ctx.G) :
    (siteBObservableSlice ctx).map (heisenberg g) = siteBObservableSlice ctx := by
  apply le_antisymm
  · rintro _ ⟨A,hA,rfl⟩
    exact siteBObservableSlice_stable ctx hg hA
  · intro A hA
    have hg' : localLiftB gᴴ ∈ ctx.G := by
      rw [← localLiftB_conjTranspose]
      exact ctx.hG_adj _ hg
    have hU : gᴴ * g = 1 := localLiftB_injective (B := B) (by
      rw [← localLiftB_mul, ← localLiftB_conjTranspose, (ctx.hG_unit _ hg).1, localLiftB_one])
    refine ⟨heisenberg gᴴ A, siteBObservableSlice_stable ctx hg' hA, ?_⟩
    rw [heisenberg_mul_apply, hU]
    simp [heisenberg_apply]

theorem siteAObservableSlice_spectralProjection (ctx : QuantumContext B)
    {g : SiteMatrix B} (hg : localLiftA g ∈ ctx.G) (lam : ℂ)
    {A : SiteMatrix B} (hA : A ∈ siteAObservableSlice ctx) :
    heisenbergSpectralProjection g lam A ∈ siteAObservableSlice ctx :=
  heisenbergSpectralProjection_preserves g lam _ (fun _ => siteAObservableSlice_stable ctx hg) hA

theorem siteBObservableSlice_spectralProjection (ctx : QuantumContext B)
    {g : SiteMatrix B} (hg : localLiftB g ∈ ctx.G) (lam : ℂ)
    {A : SiteMatrix B} (hA : A ∈ siteBObservableSlice ctx) :
    heisenbergSpectralProjection g lam A ∈ siteBObservableSlice ctx :=
  heisenbergSpectralProjection_preserves g lam _ (fun _ => siteBObservableSlice_stable ctx hg) hA

theorem siteAObservableSlice_matter_mem (ctx : QuantumContext B) (A : CMatrix Qubit Qubit) :
    A ⊗ₖ (1 : CMatrix (Labels B) (Labels B)) ∈ siteAObservableSlice ctx := by
  change localLiftA (A ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) ∈ observableSubspace ctx
  rw [localLiftA_kronecker]
  exact matterTensorIdentity_mem ctx _

theorem siteBObservableSlice_matter_mem (ctx : QuantumContext B) (A : CMatrix Qubit Qubit) :
    A ⊗ₖ (1 : CMatrix (Labels B) (Labels B)) ∈ siteBObservableSlice ctx := by
  change localLiftB (A ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) ∈ observableSubspace ctx
  rw [localLiftB_kronecker]
  exact matterTensorIdentity_mem ctx _

theorem siteAObservableSlice_diagonal_mem (ctx : QuantumContext B) (d : Labels B → ℂ) :
    (1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal d ∈ siteAObservableSlice ctx := by
  change localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal d) ∈ observableSubspace ctx
  rw [localLiftA_kronecker, Matrix.one_kronecker_one]
  exact identityTensorDiagonal_mem ctx d

theorem siteBObservableSlice_diagonal_mem (ctx : QuantumContext B) (d : Labels B → ℂ) :
    (1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal d ∈ siteBObservableSlice ctx := by
  change localLiftB ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal d) ∈ observableSubspace ctx
  rw [localLiftB_kronecker, Matrix.one_kronecker_one]
  exact identityTensorDiagonal_mem ctx d

private theorem relative_unitary (U V : CMatrix Qubit Qubit)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (Vᴴ * U)ᴴ * (Vᴴ * U) = 1 ∧ (Vᴴ * U) * (Vᴴ * U)ᴴ = 1 := by
  have hl : (Vᴴ * U)ᴴ * (Vᴴ * U) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ, hV.2, Matrix.mul_one, hU.1]
  exact ⟨hl, mul_eq_one_comm.mp hl⟩

private def matterTensorA : CMatrix Qubit Qubit →ₗ[ℂ] CMatrix Path Path where
  toFun A := A ⊗ₖ (1 : CMatrix Qubit Qubit)
  map_add' A C := Matrix.add_kronecker A C _
  map_smul' z A := Matrix.smul_kronecker z A _

private def matterTensorB : CMatrix Qubit Qubit →ₗ[ℂ] CMatrix Path Path where
  toFun A := (1 : CMatrix Qubit Qubit) ⊗ₖ A
  map_add' A C := Matrix.kronecker_add _ A C
  map_smul' z A := Matrix.kronecker_smul z _ A

private theorem relativeProjection_intertwine (R : CMatrix Qubit Qubit)
    (S : CMatrix Path Path) (hR : Rᴴ * R = 1 ∧ R * Rᴴ = 1)
    (f : CMatrix Qubit Qubit →ₗ[ℂ] CMatrix Path Path)
    (hf : ∀ A, heisenberg S (f A) = f (heisenberg R A))
    (lam : ℂ) (A : CMatrix Qubit Qubit) :
    heisenbergSpectralProjection S lam (f A) = f (heisenbergSpectralProjection R lam A) := by
  classical
  let P := heisenbergSpectralProjection S lam
  let Q := heisenbergSpectralProjection R lam
  have h : (⨆ μ : ℂ, (heisenberg R).eigenspace μ) ≤ LinearMap.ker (P.comp f - f.comp Q) := by
    apply iSup_le
    intro μ X hX
    have hFX : f X ∈ (heisenberg S).eigenspace μ := by
      apply Module.End.mem_eigenspace_iff.mpr
      rw [hf, Module.End.mem_eigenspace_iff.mp hX, map_smul]
    change P (f X) - f (Q X) = 0
    rw [show P (f X) = _ from heisenbergSpectralProjection_apply_eigen S lam μ hFX,
      show Q X = _ from heisenbergSpectralProjection_apply_eigen R lam μ hX]
    split <;> simp
  rw [heisenberg_iSup_eigenspace R hR] at h
  exact sub_eq_zero.mp (h (Submodule.mem_top (x := A)))

theorem siteAObservableSlice_temporalNonfixed_mem (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (c : Qubit) :
    (A - heisenbergSpectralProjection ((ctx.LA 1)ᴴ * ctx.LA 0) 1 A) ⊗ₖ orderProj c ∈
      siteAObservableSlice ctx := by
  let R := (ctx.LA 1)ᴴ * ctx.LA 0
  let V := (ctx.LB 1)ᴴ * ctx.LB 0
  have hV := relative_unitary (ctx.LB 0) (ctx.LB 1) (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have hR := relative_unitary (ctx.LA 0) (ctx.LA 1) (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have h := temporalRelativeNonfixed_mem ctx (matterTensorA A) c
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] at h
  change (matterTensorA A - heisenbergSpectralProjection (R ⊗ₖ V) 1 (matterTensorA A)) ⊗ₖ
    orderProj c ∈ observableSubspace ctx at h
  rw [relativeProjection_intertwine R _ hR matterTensorA (fun X => by
    change (R ⊗ₖ V)ᴴ * (X ⊗ₖ (1 : CMatrix Qubit Qubit)) * (R ⊗ₖ V) =
      (Rᴴ * X * R) ⊗ₖ (1 : CMatrix Qubit Qubit)
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV.1]) 1 A, ← map_sub] at h
  change localLiftA ((A - heisenbergSpectralProjection R 1 A) ⊗ₖ orderProj c) ∈ observableSubspace ctx
  rwa [localLiftA_kronecker]

theorem siteBObservableSlice_temporalNonfixed_mem (ctx : QuantumContext B)
    (A : CMatrix Qubit Qubit) (c : Qubit) :
    (A - heisenbergSpectralProjection ((ctx.LB 1)ᴴ * ctx.LB 0) 1 A) ⊗ₖ orderProj c ∈
      siteBObservableSlice ctx := by
  let R := (ctx.LB 1)ᴴ * ctx.LB 0
  let V := (ctx.LA 1)ᴴ * ctx.LA 0
  have hV := relative_unitary (ctx.LA 0) (ctx.LA 1) (ctx.hLA_unit 0) (ctx.hLA_unit 1)
  have hR := relative_unitary (ctx.LB 0) (ctx.LB 1) (ctx.hLB_unit 0) (ctx.hLB_unit 1)
  have h := temporalRelativeNonfixed_mem ctx (matterTensorB A) c
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] at h
  change (matterTensorB A - heisenbergSpectralProjection (V ⊗ₖ R) 1 (matterTensorB A)) ⊗ₖ
    orderProj c ∈ observableSubspace ctx at h
  rw [relativeProjection_intertwine R _ hR matterTensorB (fun X => by
    change (V ⊗ₖ R)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ X) * (V ⊗ₖ R) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ (Rᴴ * X * R)
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV.1]) 1 A, ← map_sub] at h
  change localLiftB ((A - heisenbergSpectralProjection R 1 A) ⊗ₖ orderProj c) ∈ observableSubspace ctx
  rwa [localLiftB_kronecker]

/-- Each relative clock is nonscalar. -/
theorem relativeClocks_nonscalar (ctx : QuantumContext B) (z : ℂ) :
    ((ctx.LA 1)ᴴ * ctx.LA 0 ≠ z • 1) ∧ ((ctx.LB 1)ᴴ * ctx.LB 0 ≠ z • 1) := by
  refine ⟨?_,?_⟩
  · intro h
    apply ctx.hTO_not_prop.1 z
    have hh := congrArg (ctx.LA 1 * ·) h
    dsimp only at hh
    rwa [← Matrix.mul_assoc, (ctx.hLA_unit 1).2, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hh
  · intro h
    apply ctx.hTO_not_prop.2 z
    have hh := congrArg (ctx.LB 1 * ·) h
    dsimp only at hh
    rwa [← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at hh

end LocalObservables


section LocalCompression

/-- Partial trace over site B, weighted by a site-B observable. -/
def siteAConditionedInput (ω : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    CMatrix Qubit Qubit :=
  fun a c => ∑ b : Qubit, ∑ d : Qubit, ω (a,b) (c,d) * S d b

/-- Partial trace over site A, weighted by a site-A observable. -/
def siteBConditionedInput (ω : CMatrix Path Path) (S : CMatrix Qubit Qubit) :
    CMatrix Qubit Qubit :=
  siteAConditionedInput (swapPathMatrix ω) S

/-- Compression of a site/mediator observable against an active matter input. -/
def siteCompression (σ : CMatrix Qubit Qubit) (A : SiteMatrix B) :
    CMatrix (Labels B) (Labels B) :=
  fun i j => ∑ a : Qubit, ∑ c : Qubit, A (a,i) (c,j) * σ c a

theorem siteAConditionedInput_one (ω : CMatrix Path Path) :
    siteAConditionedInput ω 1 = partialTraceRight ω := by
  ext a c
  simp only [siteAConditionedInput, partialTraceRight, Fin.sum_univ_two]
  norm_num [Matrix.one_apply]

theorem siteBConditionedInput_one (ω : CMatrix Path Path) :
    siteBConditionedInput ω 1 = partialTraceRight (swapPathMatrix ω) :=
  siteAConditionedInput_one _

/-- Conditioning across a product source only scales the active input. -/
theorem siteAConditionedInput_kronecker (σ τ S : CMatrix Qubit Qubit) :
    siteAConditionedInput (σ ⊗ₖ τ) S = (S * τ).trace • σ := by
  ext a c
  simp only [siteAConditionedInput, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem siteBConditionedInput_kronecker (σ τ S : CMatrix Qubit Qubit) :
    siteBConditionedInput (σ ⊗ₖ τ) S = (S * σ).trace • τ := by
  rw [siteBConditionedInput, swapPathMatrix_kronecker, siteAConditionedInput_kronecker]

private theorem shadowCompression_entry (ctx : QuantumContext B) (A : Total B) (i j : Labels B) :
    shadowCompression ctx A i j =
      ∑ p : Path, ∑ q : Path, A (p,i) (q,j) * ctx.ω.matrix q p := by
  change (∑ p : Path, (A * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) (p,i) (p,j)) = _
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [Matrix.kroneckerMap_apply]
  · intro k _ hk
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
  · simp

omit [Nonempty B] in
private theorem localLiftA_spectator_entry (A : SiteMatrix B) (S : CMatrix Qubit Qubit)
    (a b c d : Qubit) (i j : Labels B) :
    (localLiftA A * (matterTensorB S ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) ((a,b),i) ((c,d),j) =
      A (a,i) (c,j) * S b d := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (c,b) ?_ |>.trans ?_
  · intro r hr
    obtain ⟨e,f⟩ := r
    have hh : e ≠ c ∨ f ≠ b := by
      by_cases he : e = c
      · exact Or.inr (fun hf => hr (Prod.ext he hf))
      · exact Or.inl he
    rcases hh with he | hf
    · simp [localLiftA_apply, matterTensorB, Matrix.kroneckerMap_apply, Matrix.one_apply_ne he]
    · simp [localLiftA_apply, Ne.symm hf]
  · rw [Finset.sum_eq_single j]
    · simp [localLiftA_apply, matterTensorB, Matrix.kroneckerMap_apply]
    · intro k _ hk
      simp [matterTensorB, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
    · simp

omit [Nonempty B] in
private theorem localLiftB_spectator_entry (A : SiteMatrix B) (S : CMatrix Qubit Qubit)
    (a b c d : Qubit) (i j : Labels B) :
    (localLiftB A * (matterTensorA S ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) ((a,b),i) ((c,d),j) =
      A (b,i) (d,j) * S a c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (a,d) ?_ |>.trans ?_
  · intro r hr
    obtain ⟨e,f⟩ := r
    have hh : e ≠ a ∨ f ≠ d := by
      by_cases he : e = a
      · exact Or.inr (fun hf => hr (Prod.ext he hf))
      · exact Or.inl he
    rcases hh with he | hf
    · simp [localLiftB_apply, Ne.symm he]
    · simp [localLiftB_apply, matterTensorA, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hf]
  · rw [Finset.sum_eq_single j]
    · simp [localLiftB_apply, matterTensorA, Matrix.kroneckerMap_apply]
    · intro k _ hk
      simp [matterTensorA, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hk]
    · simp

theorem shadowCompression_siteA_spectator (ctx : QuantumContext B) (A : SiteMatrix B)
    (S : CMatrix Qubit Qubit) :
    shadowCompression ctx (localLiftA A * (((1 : CMatrix Qubit Qubit) ⊗ₖ S) ⊗ₖ
        (1 : CMatrix (Labels B) (Labels B)))) =
      siteCompression (siteAConditionedInput ctx.ω.matrix S) A := by
  ext i j
  rw [shadowCompression_entry]
  simp only [Fintype.sum_prod_type]
  change (∑ a : Qubit, ∑ b : Qubit, ∑ c : Qubit, ∑ d : Qubit,
    (localLiftA A * (matterTensorB S ⊗ₖ (1 : CMatrix (Labels B) (Labels B))))
      ((a,b),i) ((c,d),j) * ctx.ω.matrix (c,d) (a,b)) = _
  simp only [localLiftA_spectator_entry, siteCompression, siteAConditionedInput, Fin.sum_univ_two]
  ring

theorem shadowCompression_siteB_spectator (ctx : QuantumContext B) (A : SiteMatrix B)
    (S : CMatrix Qubit Qubit) :
    shadowCompression ctx (localLiftB A * ((S ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ
        (1 : CMatrix (Labels B) (Labels B)))) =
      siteCompression (siteBConditionedInput ctx.ω.matrix S) A := by
  ext i j
  rw [shadowCompression_entry]
  simp only [Fintype.sum_prod_type]
  change (∑ a : Qubit, ∑ b : Qubit, ∑ c : Qubit, ∑ d : Qubit,
    (localLiftB A * (matterTensorA S ⊗ₖ (1 : CMatrix (Labels B) (Labels B))))
      ((a,b),i) ((c,d),j) * ctx.ω.matrix (c,d) (a,b)) = _
  simp only [localLiftB_spectator_entry, siteCompression, siteBConditionedInput, siteAConditionedInput,
    swapPathMatrix, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.sum_univ_two]
  ring

/-- The exact site-A compression tested against every tangent in the reached shadow kernel. -/
theorem siteAObservableSlice_annihilates (ctx : QuantumContext B) {A : SiteMatrix B}
    (hA : A ∈ siteAObservableSlice ctx) {X : CMatrix (Labels B) (Labels B)}
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (siteCompression (partialTraceRight ctx.ω.matrix) A * X).trace = 0 := by
  have h := shadowCompression_siteA_spectator ctx A 1
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
    siteAConditionedInput_one] at h
  rw [← h]
  exact shadowCompression_annihilates ctx hA hX

/-- The exact site-B compression tested against every tangent in the reached shadow kernel. -/
theorem siteBObservableSlice_annihilates (ctx : QuantumContext B) {A : SiteMatrix B}
    (hA : A ∈ siteBObservableSlice ctx) {X : CMatrix (Labels B) (Labels B)}
    (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    (siteCompression (partialTraceRight (swapPathMatrix ctx.ω.matrix)) A * X).trace = 0 := by
  have h := shadowCompression_siteB_spectator ctx A 1
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
    siteBConditionedInput_one] at h
  rw [← h]
  exact shadowCompression_annihilates ctx hA hX

theorem siteAObservableSlice_diagonal_add (ctx : QuantumContext B)
    (H : CMatrix (Labels B) (Labels B)) (hDiag : ∀ i, H i i = 0) (hH : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {A : SiteMatrix B} (hA : A ∈ siteAObservableSlice ctx) :
    ∃ (d : Labels B → ℂ) (z : ℂ),
      siteCompression (partialTraceRight ctx.ω.matrix) A = Matrix.diagonal d + z • H := by
  have h := shadowCompression_siteA_spectator ctx A 1
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
    siteAConditionedInput_one] at h
  rw [← h]
  exact shadowCompression_diagonal_add ctx H hDiag hH hKern hA

theorem siteBObservableSlice_diagonal_add (ctx : QuantumContext B)
    (H : CMatrix (Labels B) (Labels B)) (hDiag : ∀ i, H i i = 0) (hH : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {A : SiteMatrix B} (hA : A ∈ siteBObservableSlice ctx) :
    ∃ (d : Labels B → ℂ) (z : ℂ),
      siteCompression (partialTraceRight (swapPathMatrix ctx.ω.matrix)) A =
        Matrix.diagonal d + z • H := by
  have h := shadowCompression_siteB_spectator ctx A 1
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one,
    siteBConditionedInput_one] at h
  rw [← h]
  exact shadowCompression_diagonal_add ctx H hDiag hH hKern hA

theorem siteA_order_spectator_mem (ctx : QuantumContext B)
    (g : SiteMatrix B) (hg : localLiftA g ∈ ctx.G) (C : CMatrix Qubit Qubit) (c : Qubit) :
    let S := C - heisenbergSpectralProjection ((ctx.LB 1)ᴴ * ctx.LB 0) 1 C
    localLiftA (heisenberg g ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c)) *
      (((1 : CMatrix Qubit Qubit) ⊗ₖ S) ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) ∈
        observableSubspace ctx := by
  intro S
  have h := siteBObservableSlice_temporalNonfixed_mem ctx C c
  change localLiftB (S ⊗ₖ orderProj c) ∈ observableSubspace ctx at h
  rw [localLiftB_kronecker] at h
  have hh := observableSubspace_stable ctx hg h
  rw [heisenberg_apply, localLiftA_conjTranspose] at hh
  change localLiftA gᴴ * (((1 : CMatrix Qubit Qubit) ⊗ₖ S) ⊗ₖ orderProj c) *
    localLiftA g ∈ observableSubspace ctx at hh
  rw [heisenberg_apply, ← localLiftA_mul, ← localLiftA_mul, localLiftA_kronecker,
    Matrix.one_kronecker_one]
  rw [Matrix.mul_assoc _ (localLiftA g), localLiftA_comm_siteB g S,
    ← Matrix.mul_assoc, Matrix.mul_assoc (localLiftA gᴴ), ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  exact hh

theorem siteB_order_spectator_mem (ctx : QuantumContext B)
    (g : SiteMatrix B) (hg : localLiftB g ∈ ctx.G) (C : CMatrix Qubit Qubit) (c : Qubit) :
    let S := C - heisenbergSpectralProjection ((ctx.LA 1)ᴴ * ctx.LA 0) 1 C
    localLiftB (heisenberg g ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c)) *
      ((S ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) ∈
        observableSubspace ctx := by
  intro S
  have h := siteAObservableSlice_temporalNonfixed_mem ctx C c
  change localLiftA (S ⊗ₖ orderProj c) ∈ observableSubspace ctx at h
  rw [localLiftA_kronecker] at h
  have hh := observableSubspace_stable ctx hg h
  rw [heisenberg_apply, localLiftB_conjTranspose] at hh
  change localLiftB gᴴ * ((S ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ orderProj c) *
    localLiftB g ∈ observableSubspace ctx at hh
  rw [heisenberg_apply, ← localLiftB_mul, ← localLiftB_mul, localLiftB_kronecker,
    Matrix.one_kronecker_one]
  rw [Matrix.mul_assoc _ (localLiftB g), ← localLiftB_comm_siteA g S,
    ← Matrix.mul_assoc, Matrix.mul_assoc (localLiftB gᴴ), ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  exact hh

theorem siteA_order_spectator_compression (ctx : QuantumContext B)
    (H : CMatrix (Labels B) (Labels B)) (hDiag : ∀ i, H i i = 0) (hH : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteMatrix B) (hg : localLiftA g ∈ ctx.G) (C : CMatrix Qubit Qubit) (c : Qubit) :
    let S := C - heisenbergSpectralProjection ((ctx.LB 1)ᴴ * ctx.LB 0) 1 C
    ∃ (d : Labels B → ℂ) (z : ℂ), siteCompression (siteAConditionedInput ctx.ω.matrix S)
      (heisenberg g ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c)) = Matrix.diagonal d + z • H := by
  intro S
  rw [← shadowCompression_siteA_spectator]
  exact shadowCompression_diagonal_add ctx H hDiag hH hKern (siteA_order_spectator_mem ctx g hg C c)

theorem siteB_order_spectator_compression (ctx : QuantumContext B)
    (H : CMatrix (Labels B) (Labels B)) (hDiag : ∀ i, H i i = 0) (hH : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteMatrix B) (hg : localLiftB g ∈ ctx.G) (C : CMatrix Qubit Qubit) (c : Qubit) :
    let S := C - heisenbergSpectralProjection ((ctx.LA 1)ᴴ * ctx.LA 0) 1 C
    ∃ (d : Labels B → ℂ) (z : ℂ), siteCompression (siteBConditionedInput ctx.ω.matrix S)
      (heisenberg g ((1 : CMatrix Qubit Qubit) ⊗ₖ orderProj c)) = Matrix.diagonal d + z • H := by
  intro S
  rw [← shadowCompression_siteB_spectator]
  exact shadowCompression_diagonal_add ctx H hDiag hH hKern (siteB_order_spectator_mem ctx g hg C c)

end LocalCompression


section StabilizingTransports

/-- A reachable product transport whose matter action fixes the input
descends to conjugation on the compressed observable space. -/
theorem shadowCompression_stabilizing_transport (ctx : QuantumContext B)
    (U : CMatrix Path Path) (V : CMatrix (Labels B) (Labels B))
    (hU : U * ctx.ω.matrix * Uᴴ = ctx.ω.matrix) (A : Total B) :
    shadowCompression ctx (heisenberg (U ⊗ₖ V) A) =
      heisenberg V (shadowCompression ctx A) := by
  have hp (X : CMatrix (Labels B) (Labels B)) :
      (shadowCompression ctx (heisenberg (U ⊗ₖ V) A) * X).trace =
        (heisenberg V (shadowCompression ctx A) * X).trace := by
    rw [shadowCompression_trace, trace_conjugation_pair, trace_conjugation_pair,
      shadowCompression_trace, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hU]
  ext i j
  simpa only [trace_mul_unit] using hp (matUnit j i)

private theorem strict_shadow_impossible_of_phase (ctx : QuantumContext B)
    (H : CMatrix (Labels B) (Labels B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hStrict : ¬ IsDiagonalB1 ctx)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    {i j : Labels B} (hij : i ≠ j) (hEdge : H i j ≠ 0)
    (U : CMatrix Path Path) (u : Labels B → ℂ)
    (hU : U * ctx.ω.matrix * Uᴴ = ctx.ω.matrix)
    (hMem : U ⊗ₖ Matrix.diagonal u ∈ ctx.G)
    (hPhase : star (u i) * u j ≠ star (u j) * u i) : False := by
  have hHmem : H ∈ (observableSubspace ctx).map (shadowCompression ctx) :=
    (shadowCompression_image_iff ctx hStrict H hDiag hNe hKern H).mpr
      ⟨0,1,by simp⟩
  obtain ⟨A,hA,hComp⟩ := hHmem
  have hConj := observableSubspace_stable ctx hMem hA
  obtain ⟨d,z,hz⟩ := shadowCompression_diagonal_add ctx H hDiag hNe hKern hConj
  rw [shadowCompression_stabilizing_transport ctx _ _ hU, hComp, heisenberg_apply] at hz
  have hEdge' : H j i ≠ 0 := by
    intro hz
    have he := congrFun (congrFun hH.eq i) j
    simp [Matrix.conjTranspose_apply, hz] at he
    exact hEdge he.symm
  have hEntry (p q : Labels B) (hpq : p ≠ q) (he : H p q ≠ 0) :
      star (u p) * u q = z := by
    have h := congrFun (congrFun hz p) q
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Pi.star_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq, zero_add,
      Matrix.smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ he (by linear_combination h)
  exact hPhase ((hEntry i j hij hEdge).trans (hEntry j i (Ne.symm hij) hEdge').symm)

/-- Any alphabet admitting a matter-stabilizing phase transport for each
distinct pair of labels has diagonal B1 at arbitrary depth. Transports
may be signed words and may depend on the label pair. -/
theorem diagonalB1_of_stabilizing_phases (ctx : QuantumContext B)
    (hReach : ∀ i j : Labels B, i ≠ j →
      ∃ (U : CMatrix Path Path) (u : Labels B → ℂ),
        U * ctx.ω.matrix * Uᴴ = ctx.ω.matrix ∧ U ⊗ₖ Matrix.diagonal u ∈ ctx.G ∧
        star (u i) * u j ≠ star (u j) * u i) : IsDiagonalB1 ctx := by
  classical
  rcases quantum_shadow_dichotomy ctx with hd | ⟨H,hH,hDiag,hNe,_,hKern,_⟩
  · exact hd
  by_contra hStrict
  obtain ⟨i,j,hij,he⟩ : ∃ i j : Labels B, i ≠ j ∧ H i j ≠ 0 := by
    by_contra! h
    apply hNe
    ext i j
    exact (eq_or_ne i j).elim (fun e => e ▸ hDiag i) (h i j)
  obtain ⟨U,u,hU,hMem,hPhase⟩ := hReach i j hij
  exact strict_shadow_impossible_of_phase ctx H hH hDiag hNe hStrict hKern hij he U u hU hMem hPhase

end StabilizingTransports


section FactorizedTerminal

private theorem shadowCompression_identityTensor (ctx : QuantumContext B)
    (Q : CMatrix (Labels B) (Labels B)) :
    shadowCompression ctx ((1 : CMatrix Path Path) ⊗ₖ Q) = Q := by
  change traceMatter (((1 : CMatrix Path Path) ⊗ₖ Q) *
    (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [traceMatter, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
  change ctx.ω.matrix.trace * Q i j = _
  rw [ctx.ω.trace_one, one_mul]

omit [DecidableEq B] [Nonempty B] in
private theorem heisenberg_product_identity (U : CMatrix Path Path)
    (hU : Uᴴ * U = 1) (V Q : CMatrix (Labels B) (Labels B)) :
    heisenberg (U ⊗ₖ V) ((1 : CMatrix Path Path) ⊗ₖ Q) =
      (1 : CMatrix Path Path) ⊗ₖ heisenberg V Q := by
  simp only [heisenberg_apply, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hU]

private theorem product_pullback_in_shadow (ctx : QuantumContext B)
    (H : CMatrix (Labels B) (Labels B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1) (V : CMatrix (Labels B) (Labels B))
    (hMem : U ⊗ₖ V ∈ ctx.G) (d : Labels B → ℂ) :
    ∃ (e : Labels B → ℂ) (z : ℂ), heisenberg V (Matrix.diagonal d) = Matrix.diagonal e + z • H := by
  have h := shadowCompression_diagonal_add ctx H hDiag hNe hKern (diagonalObservable_mem ctx hMem d)
  rwa [heisenberg_product_identity U hU, shadowCompression_identityTensor] at h

omit [Nonempty B] in
private theorem heisenberg_diagonal_entry (V : CMatrix (Labels B) (Labels B))
    (d : Labels B → ℂ) (i j : Labels B) :
    heisenberg V (Matrix.diagonal d) i j =
      ∑ k : Labels B, star (V k i) * d k * V k j := by
  rw [heisenberg_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

omit [Nonempty B] in
private theorem heisenberg_label_entry (V : CMatrix (Labels B) (Labels B))
    (k i j : Labels B) :
    heisenberg V (Matrix.diagonal (fun r : Labels B => if r = k then (1 : ℂ) else 0)) i j =
      star (V k i) * V k j := by
  rw [heisenberg_diagonal_entry]
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

/-- Two confined edges with a missing link between them force every
reached factorized mediator to have at most one nonzero entry per row.
The return uses independent readout of every output label. -/
theorem factorized_reached_two_edges_row_support (ctx : QuantumContext B)
    (H : CMatrix (Labels B) (Labels B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ i₁ j₁ : Labels B) (h₀ : H i₀ j₀ ≠ 0) (h₁ : H i₁ j₁ ≠ 0)
    (hCross : i₀ ≠ i₁) (hMissing : H i₀ i₁ = 0)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1) (V : CMatrix (Labels B) (Labels B))
    (hMem : U ⊗ₖ V ∈ ctx.G) :
    ∀ k i j : Labels B, i ≠ j → star (V k i) * V k j = 0 := by
  intro k i j hij
  obtain ⟨d,z,h⟩ := product_pullback_in_shadow ctx H hDiag hNe hKern U hU V hMem
    (fun r => if r = k then 1 else 0)
  have entry (a b : Labels B) (hab : a ≠ b) : star (V k a) * V k b = z * H a b := by
    have he := congrFun (congrFun h a) b
    rwa [heisenberg_label_entry, Matrix.add_apply, Matrix.diagonal_apply_ne _ hab,
      zero_add, Matrix.smul_apply, smul_eq_mul] at he
  have hz : z = 0 := by
    by_contra hn
    have e₀ : i₀ ≠ j₀ := fun he => h₀ (he ▸ hDiag i₀)
    have e₁ : i₁ ≠ j₁ := fun he => h₁ (he ▸ hDiag i₁)
    have hp₀ : star (V k i₀) * V k j₀ ≠ 0 := by
      rw [entry i₀ j₀ e₀]
      exact mul_ne_zero hn h₀
    have hp₁ : star (V k i₁) * V k j₁ ≠ 0 := by
      rw [entry i₁ j₁ e₁]
      exact mul_ne_zero hn h₁
    have hv₀ := (mul_ne_zero_iff.mp hp₀).1
    have hv₁ := star_ne_zero.mp (mul_ne_zero_iff.mp hp₁).1
    exact (mul_ne_zero hv₀ hv₁) (by rw [entry i₀ i₁ hCross, hMissing, mul_zero])
  rw [entry i j hij, hz, zero_mul]

/-- A factorized terminal with diagonal order pullback has diagonal B1
when each possible visible edge crosses order and each label has at most
one visible neighbor. The circuit realizing the terminal can have any
depth. The same confinement is used for the inverse terminal. -/
theorem factorizedTerminal_isDiagonalB1_of_matching (ctx : QuantumContext B)
    (H : CMatrix (Labels B) (Labels B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hMatching : ∀ i j k, H i j ≠ 0 → H i k ≠ 0 → j = k)
    (hCross : ∀ i j, H i j ≠ 0 → i.1 ≠ j.1)
    (U : CMatrix Path Path) (hU : Uᴴ * U = 1)
    (V : CMatrix (Labels B) (Labels B)) (hV : Vᴴ * V = 1) (hT : ctx.T = U ⊗ₖ V)
    (hOrder : ∀ i j : Labels B, i ≠ j → heisenberg V (orderProj (B := B) 0) i j = 0) :
    IsDiagonalB1 ctx := by
  classical
  let δ (k r : Labels B) : ℂ := if r = k then 1 else 0
  have hForward k := product_pullback_in_shadow ctx H hDiag hNe hKern U hU V
    (hT ▸ ctx.hT_mem) (δ k)
  have hInv : Uᴴ ⊗ₖ Vᴴ ∈ ctx.G := by
    have h := ctx.hG_adj _ ctx.hT_mem
    rwa [hT, Matrix.conjTranspose_kronecker] at h
  have hInverse k := product_pullback_in_shadow ctx H hDiag hNe hKern Uᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hU) Vᴴ hInv (δ k)
  have hOff (k i j : Labels B) (hij : i ≠ j) :
      ∃ z : ℂ, star (V k i) * V k j = z * H i j := by
    obtain ⟨e,z,h⟩ := hForward k
    refine ⟨z,?_⟩
    have hp := congrFun (congrFun h i) j
    rwa [heisenberg_label_entry, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
      zero_add, Matrix.smul_apply, smul_eq_mul] at hp
  have hRev (i r t : Labels B) (hrt : r ≠ t) (hr : V r i ≠ 0) (ht : V t i ≠ 0) : H r t ≠ 0 := by
    obtain ⟨e,z,h⟩ := hInverse i
    intro h0
    have hp := congrFun (congrFun h r) t
    rw [heisenberg_label_entry, Matrix.add_apply, Matrix.diagonal_apply_ne _ hrt,
      zero_add, Matrix.smul_apply, smul_eq_mul, h0, mul_zero] at hp
    simp only [Matrix.conjTranspose_apply, star_star] at hp
    exact (mul_ne_zero hr (star_ne_zero.mpr ht)) hp
  apply (isDiagonalB1_iff_effects_diag ctx).mpr
  intro k i j hij
  rw [terminalEffect_eq_shadowCompression, hT, heisenberg_product_identity U hU,
    shadowCompression_identityTensor, heisenberg_label_entry]
  by_contra hp
  obtain ⟨z,hz⟩ := hOff k i j hij
  have hz' : z ≠ 0 := fun h0 => hp (hz.trans (by rw [h0,zero_mul]))
  have he₀ : H i j ≠ 0 := fun h0 => hp (hz.trans (by rw [h0,mul_zero]))
  have hk : V k i ≠ 0 := star_ne_zero.mp (mul_ne_zero_iff.mp hp).1
  have hrow (r : Labels B) (hi : r ≠ i) (hj : r ≠ j) : V k r = 0 := by
    obtain ⟨w,hw⟩ := hOff k i r (Ne.symm hi)
    have hh : H i r = 0 := by
      by_contra h
      exact hj (hMatching i j r he₀ h).symm
    rw [hh,mul_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_left (star_ne_zero.mpr hk)
  have hEdgeOnly (r t : Labels B) (hrt : r ≠ t) (he : H r t ≠ 0) :
      (r = i ∨ r = j) ∧ (t = i ∨ t = j) := by
    obtain ⟨e,w,hw⟩ := hForward k
    have hwz : w = z := by
      apply mul_right_cancel₀ he₀
      have h := congrFun (congrFun hw i) j
      rw [heisenberg_label_entry, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij,
        zero_add, Matrix.smul_apply, smul_eq_mul, hz] at h
      exact h.symm
    have h := congrFun (congrFun hw r) t
    rw [heisenberg_label_entry, Matrix.add_apply, Matrix.diagonal_apply_ne _ hrt,
      zero_add, Matrix.smul_apply, smul_eq_mul, hwz] at h
    constructor
    · by_contra! hh
      rw [hrow r hh.1 hh.2, star_zero, zero_mul] at h
      exact (mul_ne_zero hz' he) h.symm
    · by_contra! hh
      rw [hrow t hh.1 hh.2, mul_zero] at h
      exact (mul_ne_zero hz' he) h.symm
  have hSum : (∑ r : Labels B, star (V r i) * V r j) = 0 := by
    have h := congrFun (congrFun hV i) j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne hij] using h
  obtain ⟨l,hl,hp'⟩ : ∃ l : Labels B, l ≠ k ∧ star (V l i) * V l j ≠ 0 := by
    by_contra! hn
    rw [Finset.sum_eq_single k] at hSum
    · exact hp hSum
    · exact fun r _ hr => hn r hr
    · simp
  have hl' : V l i ≠ 0 := star_ne_zero.mp (mul_ne_zero_iff.mp hp').1
  have hkl := hRev i k l (Ne.symm hl) hk hl'
  have hs (r : Labels B) (hrk : r ≠ k) (hrl : r ≠ l) : V r i = 0 := by
    by_contra hne
    have h1 := hEdgeOnly k l (Ne.symm hl) hkl
    have h2 := (hEdgeOnly k r (Ne.symm hrk) (hRev i k r (Ne.symm hrk) hk hne)).2
    rcases h1.1 with hk' | hk' <;> rcases h1.2 with hl'' | hl'' <;>
      rcases h2 with hr' | hr' <;>
      (first | exact hl (hl''.trans hk'.symm) | exact hrk (hr'.trans hk'.symm) |
        exact hrl (hr'.trans hl''.symm))
  have ht := hOrder i j hij
  rw [show (orderProj (B := B) 0) = Matrix.diagonal (fun r : Labels B => if r.1 = 0 then 1 else 0)
    from rfl, heisenberg_diagonal_entry] at ht
  have elim (a b : Labels B) (ha : a.1 = 0) (hb : b.1 ≠ 0)
      (hab : ∀ r, r ≠ a → r ≠ b → V r i = 0) : star (V a i) * V a j = 0 := by
    rw [Finset.sum_eq_single a] at ht
    · simpa only [ha, if_true, mul_one] using ht
    · intro r _ hra
      by_cases hrb : r = b
      · subst r
        simp [hb]
      · simp [hab r hra hrb]
    · simp
  by_cases hk0 : k.1 = 0
  · exact hp (elim k l hk0 (fun h => hCross k l hkl (hk0.trans h.symm)) hs)
  · have hl0 : l.1 = 0 := by
      have casesQ (c : Qubit) : c = 0 ∨ c = 1 := by fin_cases c <;> decide
      have hko : k.1 = 1 := (casesQ _).resolve_left hk0
      have hlo := casesQ l.1
      exact hlo.resolve_right (fun h => hCross k l hkl (hko.trans h.symm))
    exact hp' (elim l k hl0 hk0 (fun r hrl hrk => hs r hrk hrl))

open HeadlineShadowGQuantumB2NativePairs
  (native_reached_parity_commutation ctx_four_label_edges_cross_both_coordinates)

/-- Literal four-label local alphabets with a factorized reached unitary
have diagonal B1, with no purity, rank or word-length condition. -/
theorem quantum_model_factorizedTerminal_four_label_isDiagonalB1 (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hCard : m.core.mediatorSize = 4)
    (hFactor : ∀ e : Fin m.core.mediatorSize ≃ Labels Qubit, m.core.order = .shared 2 e →
      ∃ (U : CMatrix Path Path) (V : CMatrix (Labels Qubit) (Labels Qubit)),
        Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ reindexedCircuit m e m.core.word = U ⊗ₖ V) :
    ∃ (e : Fin m.core.mediatorSize ≃ Labels Qubit) (ctx : QuantumContext Qubit),
      m.core.order = .shared 2 e ∧ ctx.ω = m.point.matter ∧
        ctx.T = reindexedCircuit m e m.core.word ∧ IsDiagonalB1 ctx := by
  obtain ⟨rest,hrest,e,ctx,_,hOrder,hω,_,_,hT,_⟩ :=
    native_extract_context_with_layout kappa m hB hG hBg
  have hSize := Fintype.card_congr e
  simp only [Fintype.card_fin,Fintype.card_prod,hCard] at hSize
  have hTwo : rest = 2 := by
    change 4 = 2 * rest at hSize
    omega
  subst rest
  refine ⟨e,ctx,hOrder,hω,hT,?_⟩
  by_cases hd : IsDiagonalB1 ctx
  · exact hd
  rcases quantum_shadow_dichotomy ctx with h | ⟨H,_,hDiag,hNe,_,hKern,_⟩
  · exact h
  have hCross := ctx_four_label_edges_cross_both_coordinates ctx H hDiag hKern
    (native_reached_parity_commutation kappa m hB hG hBg e hOrder ctx hω hT hd)
  obtain ⟨U,V,hU,hV,hProd⟩ := hFactor e hOrder
  have hTV := hT.trans hProd
  apply factorizedTerminal_isDiagonalB1_of_matching ctx H hDiag hNe hKern _
    (fun i j h => (hCross i j h).1) U hU V hV hTV
  · obtain ⟨f,_,rfl,_,_,_,_,_,_,_,K,hCmp,_,_,_,_⟩ :=
      native_reached_comparison_sign kappa m hB hG hBg e hOrder ctx hω hT 0 (Submodule.zero_mem _)
    have hJ := reachedOrderObservable_compression ctx K f hCmp
    rw [reachedOrderObservable,hTV,heisenberg_product_identity U hU,
      shadowCompression_identityTensor] at hJ
    have hSum : heisenberg V (orderProj (B := Qubit) 0 + orderProj 1) = 1 := by
      rw [orderProj_add_sum, heisenberg_apply, Matrix.mul_one, hV]
    intro i j hij
    have hn := congrFun (congrFun hJ i) j
    have hp := congrFun (congrFun hSum i) j
    simp only [map_sub, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
      smul_zero] at hn
    simp only [map_add, Matrix.add_apply, Matrix.one_apply_ne hij] at hp
    linear_combination (hn + hp) / 2
  · rintro ⟨i₁,i₂⟩ ⟨j₁,j₂⟩ ⟨k₁,k₂⟩ hj hk
    obtain ⟨hj1,hj2⟩ := hCross _ _ hj
    obtain ⟨hk1,hk2⟩ := hCross _ _ hk
    change i₁ ≠ j₁ at hj1
    change i₂ ≠ j₂ at hj2
    change i₁ ≠ k₁ at hk1
    change i₂ ≠ k₂ at hk2
    have uniqueOther : ∀ a b c : Qubit, a ≠ b → a ≠ c → b = c := by decide
    exact Prod.ext (uniqueOther _ _ _ hj1 hk1) (uniqueOther _ _ _ hj2 hk2)

end FactorizedTerminal

open HeadlineShadowGQuantumB2NativePairs
  (native_reached_parity_commutation ctx_four_label_edges_cross_both_coordinates) in
/-- In a literal four-label layout, a single reachable factorized phase
that fixes the matter input and separates the two orders eliminates the
entire strict shadow. The phase need only be reached by a signed word. -/
theorem native_fourLabel_isDiagonalB1_of_order_phase (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Labels Qubit) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext Qubit) (hω : ctx.ω = m.point.matter)
    (hT : ctx.T = reindexedCircuit m e m.core.word)
    (U : CMatrix Path Path) (u : Labels Qubit → ℂ)
    (hU : U * ctx.ω.matrix * Uᴴ = ctx.ω.matrix)
    (hMem : U ⊗ₖ Matrix.diagonal u ∈ ctx.G)
    (hPhase : ∀ i j, i.1 ≠ j.1 → star (u i) * u j ≠ star (u j) * u i) :
    IsDiagonalB1 ctx := by
  classical
  by_contra hd
  rcases quantum_shadow_dichotomy ctx with h | ⟨H,hH,hDiag,hNe,_,hKern,_⟩
  · exact hd h
  have hCross := ctx_four_label_edges_cross_both_coordinates ctx H hDiag hKern
    (native_reached_parity_commutation kappa m hB hG hBg e hOrder ctx hω hT hd)
  obtain ⟨i,j,he⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! h
    apply hNe
    ext i j
    exact h i j
  have hOrd := (hCross i j he).1
  exact strict_shadow_impossible_of_phase ctx H hH hDiag hNe hd hKern
    (fun h => hOrd (congrArg Prod.fst h)) he U u hU hMem (hPhase i j hOrd)

/-- Exact matter return for any reached product of a whole-matter unitary
and a mediator unitary, at any finite bus size. -/
theorem factorizedTerminal_matter_return (ctx : QuantumContext B)
    (U : CMatrix Path Path) (V : CMatrix (Labels B) (Labels B))
    (hV : Vᴴ * V = 1) (hT : ctx.T = U ⊗ₖ V) (ρ : Density (Labels B)) :
    partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ) =
      U * ctx.ω.matrix * Uᴴ := by
  have ht : (V * ρ.matrix * Vᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, ρ.trace_one]
  rw [hT, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  ext i j
  simp only [partialTraceRight, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  change (U * ctx.ω.matrix * Uᴴ) i j * (V * ρ.matrix * Vᴴ).trace = _
  rw [ht,mul_one]

/-- A literal native word whose reached operator has separate matter-site
factors and a mediator factor gives PPT for every input matter rank and
every finite bus. The local factors are required only at the terminal. -/
theorem quantum_model_productTerminal_ppt (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hFactor : ∀ (rest : ℕ) (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      ∃ (U_A U_B : CMatrix Qubit Qubit) (V : CMatrix (Labels (Fin rest)) (Labels (Fin rest))),
        Vᴴ * V = 1 ∧ reindexedCircuit m e m.core.word = (U_A ⊗ₖ U_B) ⊗ₖ V) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
  obtain ⟨rest,hrest,e,ctx,_,hOrder,_,_,_,hT,hOut⟩ :=
    native_extract_context_with_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  obtain ⟨U_A,U_B,V,hV,hProd⟩ := hFactor rest e hOrder
  rw [← hOut, factorizedTerminal_matter_return ctx _ V hV (hT.trans hProd)]
  exact isPSDProductSum_ppt (isPSDProductSum_conj_local U_A U_B (isPSDProductSum_of_separable ctx.hSep))

section LabelMonomial

/-- Each input mediator label is sent to one output label, with a product
operation on the matter sites that may depend on the input label. -/
def LabelMonomialProduct (W : Total B) : Prop :=
  ∃ (π : Equiv.Perm (Labels B)) (U V : Labels B → CMatrix Qubit Qubit),
    ∀ (p q : Path) (i j : Labels B),
      W (p,i) (q,j) = if i = π j then (U j ⊗ₖ V j) p q else 0

omit [Fintype B] [Nonempty B] in
theorem localLiftA_labelMonomialProduct (g : SiteMatrix B)
    (π : Equiv.Perm (Labels B)) (U : Labels B → CMatrix Qubit Qubit)
    (hg : ∀ (a c : Qubit) (i j : Labels B),
      g (a,i) (c,j) = if i = π j then U j a c else 0) :
    LabelMonomialProduct (localLiftA g) := by
  refine ⟨π,U,fun _ => 1,?_⟩
  intro ⟨a,b⟩ ⟨c,d⟩ i j
  by_cases h : i = π j <;>
    simp [localLiftA_apply, hg, h, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

omit [Fintype B] [Nonempty B] in
theorem localLiftB_labelMonomialProduct (g : SiteMatrix B)
    (π : Equiv.Perm (Labels B)) (V : Labels B → CMatrix Qubit Qubit)
    (hg : ∀ (a c : Qubit) (i j : Labels B),
      g (a,i) (c,j) = if i = π j then V j a c else 0) :
    LabelMonomialProduct (localLiftB g) := by
  refine ⟨π,fun _ => 1,V,?_⟩
  intro ⟨a,b⟩ ⟨c,d⟩ i j
  by_cases h : i = π j <;>
    simp [localLiftB_apply, hg, h, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [Fintype B] [Nonempty B] in
theorem labelMonomialProduct_one : LabelMonomialProduct (1 : Total B) := by
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => 1, ?_⟩
  intro p q i j
  rw [Matrix.one_kronecker_one]
  by_cases h : i = j <;> simp [Matrix.one_apply, Prod.mk.injEq, h]

omit [Nonempty B] in
theorem labelMonomialProduct_mul {W T : Total B}
    (hW : LabelMonomialProduct W) (hT : LabelMonomialProduct T) :
    LabelMonomialProduct (W * T) := by
  obtain ⟨π,U,V,hW⟩ := hW
  obtain ⟨σ,A,C,hT⟩ := hT
  refine ⟨σ.trans π, fun j => U (σ j) * A j, fun j => V (σ j) * C j, ?_⟩
  intro p q i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single (σ j)]
  · simp only [hW, hT, if_true, Equiv.trans_apply]
    by_cases h : i = π (σ j)
    · simp only [h, if_true]
      rw [← Matrix.mul_apply, Matrix.mul_kronecker_mul]
    · simp [h]
  · intro s _ hs
    simp [hT, hs]
  · simp

omit [Nonempty B] in
private theorem labelBlock_diagonal_return (W : Total B)
    (π : Equiv.Perm (Labels B)) (M : Labels B → CMatrix Path Path)
    (hW : ∀ (p q : Path) (i j : Labels B),
      W (p,i) (q,j) = if i = π j then M j p q else 0)
    (ω : CMatrix Path Path) (ρ : CMatrix (Labels B) (Labels B)) (k : Labels B) :
    (fun p q : Path => (W * (ω ⊗ₖ ρ) * Wᴴ) (p,π k) (q,π k)) =
      ρ k k • (M k * ω * (M k)ᴴ) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k]
  · simp only [hW, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k]
    · simp only [if_true, ← mul_assoc, ← Finset.sum_mul]
      ring
    · intro j _ hj
      simp [show π k ≠ π j from fun h => hj (π.injective h).symm]
    · simp
  · intro j _ hj
    simp [hW, show π k ≠ π j from fun h => hj (π.injective h).symm]
  · simp

/-- A terminal that sends each mediator label to one label has diagonal
population readout, even when its matter blocks are arbitrary. -/
theorem labelMonomialTerminal_isDiagonalB1 (ctx : QuantumContext B)
    (π : Equiv.Perm (Labels B)) (M : Labels B → CMatrix Path Path)
    (hT : ∀ (p q : Path) (i j : Labels B),
      ctx.T (p,i) (q,j) = if i = π j then M j p q else 0) :
    IsDiagonalB1 ctx := by
  intro i j hij
  constructor
  · intro r
    obtain ⟨k,rfl⟩ := π.surjective r
    rw [compressedEffect_trace_eq_diag_sum]
    apply Finset.sum_eq_zero
    intro p _
    have h := congrFun (congrFun
      (labelBlock_diagonal_return ctx.T π M hT ctx.ω.matrix (matUnit i j) k) p) p
    have hz : matUnit i j k k = 0 := by
      simp only [matUnit]
      split
      · rename_i hEq
        exact (hij (hEq.1.symm.trans hEq.2)).elim
      · rfl
    simpa only [hz, zero_smul, Matrix.zero_apply] using h
  · intro c
    rw [trace_mul_unit]
    simp only [orderProj, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

omit [Nonempty B] in
/-- The output matter state of a label-monomial product word is a mixture
of local conjugations with weights equal to the input label populations. -/
theorem labelMonomialProduct_matter_return (W : Total B)
    (π : Equiv.Perm (Labels B)) (U V : Labels B → CMatrix Qubit Qubit)
    (hW : ∀ (p q : Path) (i j : Labels B),
      W (p,i) (q,j) = if i = π j then (U j ⊗ₖ V j) p q else 0)
    (ω : CMatrix Path Path) (ρ : CMatrix (Labels B) (Labels B)) :
    partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ) =
      ∑ k : Labels B, ρ k k • ((U k ⊗ₖ V k) * ω * (U k ⊗ₖ V k)ᴴ) := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply]
  rw [← Equiv.sum_comp π (fun r => (W * (ω ⊗ₖ ρ) * Wᴴ) (p,r) (q,r))]
  exact Finset.sum_congr rfl fun k _ =>
    congrFun (congrFun (labelBlock_diagonal_return W π _ hW ω ρ k) p) q

omit [Nonempty B] in
/-- A label-monomial product terminal has PPT for every PSD mediator
input and every separable matter input, including all three mixed roots. -/
theorem labelMonomialProduct_ppt (W : Total B) (hW : LabelMonomialProduct W)
    (ω : CMatrix Path Path) (hω : Classification.SeparableMatrix ω)
    (ρ : CMatrix (Labels B) (Labels B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ))).PosSemidef := by
  obtain ⟨π,U,V,h⟩ := hW
  rw [labelMonomialProduct_matter_return W π U V h ω ρ]
  apply isPSDProductSum_ppt
  refine Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero ?_
  intro k _
  have hk := Complex.nonneg_iff.mp (hρ.diag_nonneg (i := k))
  have hReal : ρ k k = ((ρ k k).re : ℂ) :=
    Complex.ext (by simp) (by simpa using hk.2.symm)
  rw [hReal]
  exact isPSDProductSum_smul hk.1
    (isPSDProductSum_conj_local (U k) (V k) (isPSDProductSum_of_separable hω))

private theorem reindexedCircuit_labelMonomialProduct (m : Model) {rest : ℕ}
    (e : Fin m.core.mediatorSize ≃ Labels (Fin rest))
    (word : List (Fin m.core.primitiveCount))
    (hLetters : ∀ c ∈ word, LabelMonomialProduct (reindexedCircuit m e [c])) :
    LabelMonomialProduct (reindexedCircuit m e word) := by
  induction word with
  | nil => rw [reindexedCircuit_nil]; exact labelMonomialProduct_one
  | cons c w ih =>
    rw [show c :: w = [c] ++ w from rfl, reindexedCircuit_append]
    exact labelMonomialProduct_mul (ih fun k hk => hLetters k (List.mem_cons_of_mem c hk))
      (hLetters c List.mem_cons_self)

/-- The label-monomial product alphabet also gives diagonal B1 in the
literal reached layout, including for non-diagonal mediator inputs. -/
theorem native_labelMonomialAlphabet_isDiagonalB1 (m : Model) {rest : ℕ} [Nonempty (Fin rest)]
    (e : Fin m.core.mediatorSize ≃ Labels (Fin rest))
    (ctx : QuantumContext (Fin rest)) (hT : ctx.T = reindexedCircuit m e m.core.word)
    (hLetters : ∀ c ∈ m.core.word, LabelMonomialProduct (reindexedCircuit m e [c])) :
    IsDiagonalB1 ctx := by
  obtain ⟨π,U,V,hW⟩ := reindexedCircuit_labelMonomialProduct m e _ hLetters
  exact labelMonomialTerminal_isDiagonalB1 ctx π (fun j => U j ⊗ₖ V j)
    (fun p q i j => by rw [hT, hW])

/-- A literal native alphabet of label-monomial product letters yields PPT
at arbitrary depth. The permutations and the local matrices can change at
each letter and there is no common qubit-frame hypothesis. -/
theorem quantum_model_labelMonomialAlphabet_ppt (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hLetters : ∀ (rest : ℕ) (e : Fin m.core.mediatorSize ≃ Labels (Fin rest)),
      m.core.order = .shared rest e → ∀ c ∈ m.core.word,
      LabelMonomialProduct (reindexedCircuit m e [c])) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
  obtain ⟨rest,hrest,e,ctx,_,hOrder,_,_,_,hT,hOut⟩ :=
    native_extract_context_with_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  rw [← hOut]
  apply labelMonomialProduct_ppt ctx.T _ _ ctx.hSep _ (m.point.mediator.reindex e).positive
  rw [hT]
  exact reindexedCircuit_labelMonomialProduct m e _ (hLetters rest e hOrder)

/-- The same arbitrary-depth alphabet gives exactly the native exclusion
at the headline threshold. -/
theorem quantum_model_labelMonomialAlphabet_not_gie (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hLetters : ∀ (rest : ℕ) (e : Fin m.core.mediatorSize ≃ Labels (Fin rest)),
      m.core.order = .shared rest e → ∀ c ∈ m.core.word,
      LabelMonomialProduct (reindexedCircuit m e [c])) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_ppt m (quantum_model_labelMonomialAlphabet_ppt kappa m hB hG hBg hLetters)

end LabelMonomial

/-!
## Single-site and joint four-label controls

The basis order is `(A, B, order, bus)`. Write `r = order`, `b = bus` and
`P± = (I ± X)/2`. The inputs were the Type I state
`P+ ⊗ (I + X/2)/2`, the orthogonal Type II states
`p(P+ ⊗ P+) + (1-p)(P- ⊗ P-)` at `p = 1/2, 3/4`, the nonorthogonal
Type II state at `p = 3/4` with second product vector `(3,4)/5 ⊗ (4,3)/5`,
and the product `(I + X/2)/2 ⊗ (I + X/3)/2`. The two clocks had each
site's branch matrices `(Z, X)` and `(diag(1,i), diag(i,1))`, respectively.

For the phase clock, the balanced orthogonal Type II input, and
`g = CNOT(A→r) CNOT(A→b)`, `h = CZ(B,r)`, exact Gaussian-rational
elimination gave the following dimensions.

| Generators | Whole orbit | Compressed orbit | A slice and its compression | B slice and its compression |
| --- | ---: | ---: | ---: | ---: |
| `D, g` | 41 | 5 | 15, 4 | 9, 4 |
| `D, h` | 31 | 4 | 9, 4 | 9, 4 |
| `D, g, h` | 49 | 6 | 15, 4 | 9, 4 |

The orbit bases contain the seeds and are invariant under the indicated
conjugations. Each slice is computed as the kernel of subtraction of
the normalized partial trace followed by reinsertion of the spectator.
These two local letters synthesize `g h g h = CZ(A,B) ⊗ I`.
That word has `J = I ⊗ Z_order`. Both one-site slices compress
diagonally and the joint orbit exceeds the allowed rank.
The additional local letter `P = CNOT(bus→order)` gives the reached
word `P g h g h` with parity comparison `J = I ⊗ Z_order Z_bus`.
For the original Type I control the compressed rank is 16 and the
terminal partial-transpose spectrum is `(-1/4, 1/4, 1/2, 1/2)`.
The rank excludes this NPT word with its indicated alphabet from strict B2.

A non-Clifford block-monomial control uses Site A's matter `X`
and Site B's label permutation `[0,3,2,1]` (order changes when `bus = 1`).
The four Site B blocks in input-label order are `I`, the real rotation
with rows `(3,-4)/5, (4,3)/5`, `(3I + 4iX)/5`, and `Z`. For the phase
clock and all five inputs the exact dimensions are `(61,4)`, with
single-site slice dimensions and compressed dimensions `(13,4)` and
`(16,4)`. Its Site B letter has `J = I ⊗ Z_order Z_bus`. The identity
block excludes a uniform interchange of a common matter frame. The
two rotations do not commute, which excludes common diagonalization.
The label-monomial PPT theorem applies to this alphabet.

For each of the two clocks, six isolated real Site B rotations with
entries `3/5, ±4/5`, on coordinate pairs
`(0,1), (0,3), (1,3), (4,7), (1,6), (0,7)` in the `(B,order,bus)` basis,
give compressed rank at least six for all five inputs. This is a modular
lower bound at the Gaussian-rational reduction `i ↦ 27` modulo 73.

A confined nonmonomial one-site example uses the phase clock and a
real 3/5–4/5 rotation of just the mediator labels `00,11`, with
identity on site B's matter. Take the Type I and two orthogonal
Type II sources above with `Z` in place of `X`, and the mixed
product `(I + Z/3)/2 ⊗ (I + Z/2)/2`. Exact Gaussian-rational elimination
gives orbit rank 62, compressed rank 5, and both slice and compressed
slice ranks `(18,5)`. This example mixes the two orders and the two
bus labels, under single-site confinement before imposing the
literal terminal comparison.

The remaining implication requires control of jointly generated
off-diagonal observables for arbitrary local blocks subject to the
same literal reached comparison.
-/

section OneSiteProduct

open ProcessEmbedding (NativeAlphabet)

/-- Product across the matter–mediator cut of a native local letter.
The factorization is in the original mediator basis. -/
def SiteMediatorProduct {M : Type*} (W : CMatrix (Qubit × M) (Qubit × M)) : Prop :=
  ∃ (U : CMatrix Qubit Qubit) (V : CMatrix M M), W = U ⊗ₖ V

/-- Each used letter at the specified site is a product. -/
def UsedSiteProduct (m : Model) (site : ProcessEmbedding.Lab) : Prop :=
  ∀ c ∈ m.core.word, m.core.alphabet.lab c = site →
    SiteMediatorProduct (m.core.alphabet.operation c)

private def siteCutLayout (M : Type*) : ProcessEmbedding.Lab → Whole M ≃ Qubit × (Qubit × M)
  | .a => bgLayout
  | .b => agLayout

def siteCutTensor {M : Type*} (site : ProcessEmbedding.Lab) (U : CMatrix Qubit Qubit)
    (V : CMatrix (Qubit × M) (Qubit × M)) : CMatrix (Whole M) (Whole M) :=
  (U ⊗ₖ V).submatrix (siteCutLayout M site) (siteCutLayout M site)

private theorem siteCutTensor_one {M : Type*} [DecidableEq M] (site : ProcessEmbedding.Lab) :
    siteCutTensor site 1 (1 : CMatrix (Qubit × M) (Qubit × M)) = 1 := by
  rw [siteCutTensor, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

private theorem siteCutTensor_mul {M : Type*} [Fintype M]
    (site : ProcessEmbedding.Lab) (U U' : CMatrix Qubit Qubit) (V V' : CMatrix (Qubit × M) (Qubit × M)) :
    siteCutTensor site U V * siteCutTensor site U' V' = siteCutTensor site (U * U') (V * V') := by
  simp only [siteCutTensor, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

private theorem siteCutTensor_adj {M : Type*} (site : ProcessEmbedding.Lab) (U : CMatrix Qubit Qubit)
    (V : CMatrix (Qubit × M) (Qubit × M)) :
    (siteCutTensor site U V)ᴴ = siteCutTensor site Uᴴ Vᴴ := by
  rw [siteCutTensor, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker]
  rfl

private theorem nativeLetter_siteCut {Code M : Type*} [Fintype M] [DecidableEq M]
    (A : NativeAlphabet Code M) (c : Code) (site : ProcessEmbedding.Lab)
    (h : A.lab c = site → SiteMediatorProduct (A.operation c)) :
    ∃ (U : CMatrix Qubit Qubit) (V : CMatrix (Qubit × M) (Qubit × M)),
      ProcessEmbedding.globalOperation A c = siteCutTensor site U V := by
  cases site <;> cases hLab : A.lab c
  · obtain ⟨U,V,hUV⟩ := h hLab
    refine ⟨U,(1 : CMatrix Qubit Qubit) ⊗ₖ V,?_⟩
    rw [ProcessEmbedding.globalOperation, hLab, hUV]
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
    simp only [siteCutTensor, siteCutLayout, agLayout, bgLayout, Matrix.submatrix_apply, Equiv.coe_fn_mk,
      Matrix.kroneckerMap_apply]
    ring
  · exact ⟨1,A.operation c,by rw [ProcessEmbedding.globalOperation,hLab]; rfl⟩
  · exact ⟨1,A.operation c,by rw [ProcessEmbedding.globalOperation,hLab]; rfl⟩
  · obtain ⟨U,V,hUV⟩ := h hLab
    refine ⟨U,(1 : CMatrix Qubit Qubit) ⊗ₖ V,?_⟩
    rw [ProcessEmbedding.globalOperation, hLab, hUV]
    ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩
    simp only [siteCutTensor, siteCutLayout, agLayout, bgLayout, Matrix.submatrix_apply, Equiv.coe_fn_mk,
      Matrix.kroneckerMap_apply]
    ring

private theorem nativeCircuit_siteCut {Code M : Type*} [Fintype M] [DecidableEq M]
    (A : NativeAlphabet Code M) (word : List Code) (site : ProcessEmbedding.Lab)
    (h : ∀ c ∈ word, A.lab c = site → SiteMediatorProduct (A.operation c)) :
    ∃ (U : CMatrix Qubit Qubit) (V : CMatrix (Qubit × M) (Qubit × M)),
      ProcessEmbedding.circuit A word = siteCutTensor site U V := by
  induction word with
  | nil => exact ⟨1,1,(siteCutTensor_one site).symm⟩
  | cons c rest ih =>
    obtain ⟨U,V,hRest⟩ := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
    obtain ⟨U',V',hStep⟩ := nativeLetter_siteCut A c site (h c List.mem_cons_self)
    exact ⟨U * U',V * V',by rw [ProcessEmbedding.circuit,hRest,hStep,siteCutTensor_mul]⟩

private theorem siteCutTensor_input {M : Type*} (site : ProcessEmbedding.Lab) (L R : CMatrix Qubit Qubit)
    (ρ : CMatrix M M) :
    (L ⊗ₖ R) ⊗ₖ ρ =
      match site with
      | .a => siteCutTensor .a L (R ⊗ₖ ρ)
      | .b => siteCutTensor .b R (L ⊗ₖ ρ) := by
  cases site <;> ext ⟨⟨a,b⟩,i⟩ ⟨⟨a',b'⟩,j⟩ <;>
    simp only [siteCutTensor, siteCutLayout, agLayout, bgLayout, Matrix.submatrix_apply, Equiv.coe_fn_mk,
      Matrix.kroneckerMap_apply] <;> ring

private theorem partialTraceRight_siteCutTensor {M : Type*} [Fintype M]
    (site : ProcessEmbedding.Lab) (L : CMatrix Qubit Qubit) (R : CMatrix (Qubit × M) (Qubit × M)) :
    partialTraceRight (siteCutTensor site L R) = match site with
      | .a => L ⊗ₖ partialTraceRight R
      | .b => partialTraceRight R ⊗ₖ L := by
  cases site <;> ext ⟨a,b⟩ ⟨a',b'⟩ <;>
    simp only [partialTraceRight, siteCutTensor, siteCutLayout, agLayout, bgLayout,
      Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.kroneckerMap_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem siteCut_product_output {M : Type*} [Fintype M]
    (site : ProcessEmbedding.Lab) (U : CMatrix Qubit Qubit) (V : CMatrix (Qubit × M) (Qubit × M))
    (L R : CMatrix Qubit Qubit) (hL : L.PosSemidef) (hR : R.PosSemidef)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight
      (siteCutTensor site U V * ((L ⊗ₖ R) ⊗ₖ ρ) * (siteCutTensor site U V)ᴴ)) := by
  rw [siteCutTensor_adj, siteCutTensor_input site L R ρ]
  cases site
  · rw [siteCutTensor_mul, siteCutTensor_mul, partialTraceRight_siteCutTensor]
    exact isPSDProductSum_single (hL.mul_mul_conjTranspose_same U)
      (partialTraceRight_positive _ ((hR.kronecker hρ).mul_mul_conjTranspose_same V))
  · rw [siteCutTensor_mul, siteCutTensor_mul, partialTraceRight_siteCutTensor]
    exact isPSDProductSum_single
      (partialTraceRight_positive _ ((hL.kronecker hρ).mul_mul_conjTranspose_same V))
      (hR.mul_mul_conjTranspose_same U)

/-- All letters on the product site factor across one fixed cut. Arbitrary
letters on the opposite site act on the other factor of the same cut. -/
theorem nativeWord_siteProduct_psdProductSum {Code M : Type*} [Fintype M] [DecidableEq M]
    (A : NativeAlphabet Code M) (word : List Code) (site : ProcessEmbedding.Lab)
    (h : ∀ c ∈ word, A.lab c = site → SiteMediatorProduct (A.operation c))
    (ω : CMatrix Path Path) (hω : Classification.SeparableMatrix ω)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    IsPSDProductSum (partialTraceRight
      (ProcessEmbedding.circuit A word * (ω ⊗ₖ ρ) * (ProcessEmbedding.circuit A word)ᴴ)) := by
  obtain ⟨U,V,hWord⟩ := nativeCircuit_siteCut A word site h
  obtain ⟨ι,_,L,R,hL,hR,hSum⟩ := isPSDProductSum_of_separable hω
  let W := siteCutTensor site U V
  let conj : CMatrix Path Path →ₗ[ℂ] CMatrix (Whole M) (Whole M) :=
    { toFun := fun X => W * (X ⊗ₖ ρ) * Wᴴ
      map_add' := by intros; simp only [Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intros
        simp only [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let f : CMatrix Path Path →ₗ[ℂ] CMatrix Path Path := (partialTraceRightLinear M).comp conj
  have hOutput : f ω = ∑ i, f (L i ⊗ₖ R i) := by rw [hSum,map_sum]
  rw [hWord]
  change IsPSDProductSum (f ω)
  rw [hOutput]
  exact Finset.sum_induction _ IsPSDProductSum (fun _ _ => isPSDProductSum_add)
    isPSDProductSum_zero (fun i _ => siteCut_product_output site U V _ _ (hL i) (hR i) ρ hρ)

private theorem nativeOutput_siteProduct_psdProductSum (m : Model) (site : ProcessEmbedding.Lab)
    (hDirect : m.core.direct = none) (hSep : Classification.SeparableMatrix m.point.matter.matrix)
    (h : UsedSiteProduct m site) :
    IsPSDProductSum (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix := by
  simpa only [FrozenCarrier.nativeOutput, FrozenCarrier.directInput, hDirect, FrozenCarrier.initial,
    ProcessEmbedding.nativeState, Density.encode, Density.marginalRight, Density.tensor] using
      nativeWord_siteProduct_psdProductSum m.core.alphabet m.core.word site h
        m.point.matter.matrix hSep m.point.mediator.matrix m.point.mediator.positive

private def normalizeQubitPSD (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) : Density Qubit :=
  if h : A.trace = 0 then Density.basis 0
  else
    let t := A.trace.re
    have hNonneg := Complex.nonneg_iff.mp hA.trace_nonneg
    have hReal : A.trace = (t : ℂ) := Complex.ext (by simp [t]) (by simpa using hNonneg.2.symm)
    have ht : t ≠ 0 := fun hz => h (by rw [hReal,hz,Complex.ofReal_zero])
    { matrix := t⁻¹ • A
      positive := hA.smul (inv_nonneg.mpr hNonneg.1)
      trace_one := by rw [Matrix.trace_smul, hReal, Complex.real_smul]; exact_mod_cast inv_mul_cancel₀ ht }

private theorem normalizeQubitPSD_scale (A : CMatrix Qubit Qubit) (hA : A.PosSemidef) :
    A.trace.re • (normalizeQubitPSD A hA).matrix = A := by
  have hNonneg := Complex.nonneg_iff.mp hA.trace_nonneg
  have hReal : A.trace = (A.trace.re : ℂ) :=
    Complex.ext (by simp) (by simpa using hNonneg.2.symm)
  by_cases h : A.trace = 0
  · have hA0 := hA.trace_eq_zero_iff.mp h
    rw [h, Complex.zero_re, zero_smul, hA0]
  · have ht : A.trace.re ≠ 0 := fun hz => h (by rw [hReal,hz,Complex.ofReal_zero])
    simp only [normalizeQubitPSD, dif_neg h]
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- A finite PSD product sum of trace one is a finite convex sum of
normalized product densities, including when some summands vanish. -/
theorem separable_of_psdProductSum_trace_one {R : CMatrix Path Path}
    (hR : IsPSDProductSum R) (hTrace : R.trace = 1) : Classification.SeparableMatrix R := by
  obtain ⟨ι,_,L,R',hL,hR',rfl⟩ := hR
  let e := Fintype.equivFin ι
  let A (i : Fin (Fintype.card ι)) := L (e.symm i)
  let C (i : Fin (Fintype.card ι)) := R' (e.symm i)
  have hA i := hL (e.symm i)
  have hC i := hR' (e.symm i)
  let w (i : Fin (Fintype.card ι)) := (A i).trace.re * (C i).trace.re
  have hReindex : (∑ i, L i ⊗ₖ R' i) = ∑ i, A i ⊗ₖ C i :=
    (Equiv.sum_comp e.symm (fun i => L i ⊗ₖ R' i)).symm
  refine ⟨Fintype.card ι,w,fun i => normalizeQubitPSD (A i) (hA i),
    fun i => normalizeQubitPSD (C i) (hC i),fun i => mul_nonneg
      (Complex.nonneg_iff.mp (hA i).trace_nonneg).1
      (Complex.nonneg_iff.mp (hC i).trace_nonneg).1,?_,?_⟩
  · rw [hReindex, Matrix.trace_sum] at hTrace
    have him (i) : (A i).trace.im = 0 := (Complex.nonneg_iff.mp (hA i).trace_nonneg).2.symm
    have h := congrArg Complex.re hTrace
    simpa only [w, Complex.one_re, Complex.re_sum, Matrix.trace_kronecker, Complex.mul_re,
      him, zero_mul, sub_zero] using h
  · rw [hReindex]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = ((A i).trace.re • (normalizeQubitPSD (A i) (hA i)).matrix) ⊗ₖ
          ((C i).trace.re • (normalizeQubitPSD (C i) (hC i)).matrix) := by
        rw [normalizeQubitPSD_scale, normalizeQubitPSD_scale]
      _ = _ := by
        ext p q
        simp only [w, Matrix.kroneckerMap_apply, Matrix.smul_apply, Complex.real_smul,
          Complex.ofReal_mul]
        ring

/-- The literal output is separable under a one-site product hypothesis.
This uses the native alphabet before any shared-layout relabeling. -/
theorem nativeOutput_siteProduct_separable (m : Model) (site : ProcessEmbedding.Lab)
    (hDirect : m.core.direct = none) (hSep : Classification.SeparableMatrix m.point.matter.matrix)
    (h : UsedSiteProduct m site) :
    Classification.SeparableMatrix
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix :=
  separable_of_psdProductSum_trace_one (nativeOutput_siteProduct_psdProductSum m site hDirect hSep h)
    (FrozenCarrier.nativeOutput m.core m.point).marginalRight.trace_one

private theorem quantum_model_siteProduct_ppt (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (site : ProcessEmbedding.Lab) (h : UsedSiteProduct m site) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef := by
  have hd := headline_shadowG_data kappa m hB hG
  exact isPSDProductSum_ppt (nativeOutput_siteProduct_psdProductSum m site
    hd.direct_none hd.matter_separable h)

theorem quantum_model_siteA_productAlphabet_ppt (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (h : UsedSiteProduct m .a) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef :=
  quantum_model_siteProduct_ppt kappa m hB hG .a h

theorem quantum_model_siteB_productAlphabet_ppt (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (h : UsedSiteProduct m .b) :
    (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef :=
  quantum_model_siteProduct_ppt kappa m hB hG .b h

theorem quantum_model_siteA_productAlphabet_not_gie (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (h : UsedSiteProduct m .a) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_ppt m (quantum_model_siteA_productAlphabet_ppt kappa m hB hG h)

theorem quantum_model_siteB_productAlphabet_not_gie (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (h : UsedSiteProduct m .b) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  not_gie_of_ppt m (quantum_model_siteB_productAlphabet_ppt kappa m hB hG h)

/-- Non-PPT at the literal native output requires a used non-product
primitive at each site. -/
theorem quantum_model_nonPPT_has_both_nonproduct_letters (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hNPT : ¬ (Classification.partialTranspose
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix).PosSemidef) :
    (∃ c ∈ m.core.word, m.core.alphabet.lab c = .a ∧
      ¬ SiteMediatorProduct (m.core.alphabet.operation c)) ∧
    (∃ c ∈ m.core.word, m.core.alphabet.lab c = .b ∧
      ¬ SiteMediatorProduct (m.core.alphabet.operation c)) := by
  classical
  have h site : ¬ UsedSiteProduct m site := fun hg =>
    hNPT (quantum_model_siteProduct_ppt kappa m hB hG site hg)
  simpa only [UsedSiteProduct, not_forall, Classical.not_imp, exists_prop] using And.intro (h .a) (h .b)

/-- The positive headline observation itself requires a used non-product
letter at both sites. -/
theorem quantum_model_has_both_nonproduct_letters (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) :
    (∃ c ∈ m.core.word, m.core.alphabet.lab c = .a ∧
      ¬ SiteMediatorProduct (m.core.alphabet.operation c)) ∧
    (∃ c ∈ m.core.word, m.core.alphabet.lab c = .b ∧
      ¬ SiteMediatorProduct (m.core.alphabet.operation c)) :=
  quantum_model_nonPPT_has_both_nonproduct_letters kappa m hB hG
    (fun hPPT => not_gie_of_ppt m hPPT (headline_shadowG_data kappa m hB hG).gie_pos)

end OneSiteProduct

section JointObservables

/-- Local conjugation acts inside the spectator cut and leaves the
explicit spectator matrix in the tensor untouched. -/
private theorem heisenberg_siteCutTensor {M : Type*} [Fintype M] [DecidableEq M]
    (site : ProcessEmbedding.Lab) (g A : CMatrix (Qubit × M) (Qubit × M)) (S : CMatrix Qubit Qubit) :
    heisenberg (siteCutTensor site 1 g) (siteCutTensor site S A) =
      siteCutTensor site S (heisenberg g A) := by
  rw [heisenberg_apply, siteCutTensor_adj, Matrix.conjTranspose_one,
    siteCutTensor_mul, siteCutTensor_mul, Matrix.one_mul, Matrix.mul_one, heisenberg_apply]

/-- Site B sends a factorized observable seed to a dressed observable
carrying the identical Site A factor. The next conjugation can therefore
act on the mediator matrix entries created by Site B. -/
theorem jointSiteAB_mem (ctx : QuantumContext B) (g h : SiteMatrix B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (A C : CMatrix Qubit Qubit) (M : CMatrix (Labels B) (Labels B))
    (hSeed : (A ⊗ₖ C) ⊗ₖ M ∈ observableSubspace ctx) :
    heisenberg (localLiftA g) (siteCutTensor .a A (heisenberg h (C ⊗ₖ M))) ∈
      observableSubspace ctx := by
  apply observableSubspace_stable ctx hg
  have hv := observableSubspace_stable ctx hh hSeed
  rw [siteCutTensor_input .a] at hv
  change heisenberg (siteCutTensor .a 1 h) (siteCutTensor .a A (C ⊗ₖ M)) ∈ _ at hv
  rwa [heisenberg_siteCutTensor] at hv

theorem jointSiteBA_mem (ctx : QuantumContext B) (g h : SiteMatrix B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (A C : CMatrix Qubit Qubit) (M : CMatrix (Labels B) (Labels B))
    (hSeed : (A ⊗ₖ C) ⊗ₖ M ∈ observableSubspace ctx) :
    heisenberg (localLiftB h) (siteCutTensor .b C (heisenberg g (A ⊗ₖ M))) ∈
      observableSubspace ctx := by
  apply observableSubspace_stable ctx hh
  have hv := observableSubspace_stable ctx hg hSeed
  rw [siteCutTensor_input .b] at hv
  change heisenberg (siteCutTensor .b 1 g) (siteCutTensor .b C (A ⊗ₖ M)) ∈ _ at hv
  rwa [heisenberg_siteCutTensor] at hv

theorem jointSiteAB_matter_mem (ctx : QuantumContext B) (g h : SiteMatrix B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G) (A C : CMatrix Qubit Qubit) :
    heisenberg (localLiftA g) (siteCutTensor .a A
      (heisenberg h (C ⊗ₖ (1 : CMatrix (Labels B) (Labels B))))) ∈ observableSubspace ctx :=
  jointSiteAB_mem ctx g h hg hh A C 1 (matterTensorIdentity_mem ctx _)

theorem jointSiteBA_matter_mem (ctx : QuantumContext B) (g h : SiteMatrix B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G) (A C : CMatrix Qubit Qubit) :
    heisenberg (localLiftB h) (siteCutTensor .b C
      (heisenberg g (A ⊗ₖ (1 : CMatrix (Labels B) (Labels B))))) ∈ observableSubspace ctx :=
  jointSiteBA_mem ctx g h hg hh A C 1 (matterTensorIdentity_mem ctx _)

theorem jointSiteAB_population_mem (ctx : QuantumContext B) (g h : SiteMatrix B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G) (d : Labels B → ℂ) :
    heisenberg (localLiftA g) (siteCutTensor .a 1
      (heisenberg h ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal d))) ∈ observableSubspace ctx :=
  jointSiteAB_mem ctx g h hg hh 1 1 _ (by
    rw [Matrix.one_kronecker_one]
    exact identityTensorDiagonal_mem ctx d)

theorem jointSiteBA_population_mem (ctx : QuantumContext B) (g h : SiteMatrix B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G) (d : Labels B → ℂ) :
    heisenberg (localLiftB h) (siteCutTensor .b 1
      (heisenberg g ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal d))) ∈ observableSubspace ctx :=
  jointSiteBA_mem ctx g h hg hh 1 1 _ (by
    rw [Matrix.one_kronecker_one]
    exact identityTensorDiagonal_mem ctx d)

/-- The clocked factorized seed is available whenever the fixed spectral
component of the matter observable vanishes. -/
theorem jointSiteAB_order_mem (ctx : QuantumContext B) (g h : SiteMatrix B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G) (A C : CMatrix Qubit Qubit)
    (c : Qubit)
    (hProj : heisenbergSpectralProjection
      ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0)) 1 (A ⊗ₖ C) = 0) :
    heisenberg (localLiftA g) (siteCutTensor .a A
      (heisenberg h (C ⊗ₖ orderProj c))) ∈ observableSubspace ctx :=
  jointSiteAB_mem ctx g h hg hh A C _ (by
    simpa only [hProj,sub_zero] using temporalRelativeNonfixed_mem ctx (A ⊗ₖ C) c)

theorem jointSiteBA_order_mem (ctx : QuantumContext B) (g h : SiteMatrix B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G) (A C : CMatrix Qubit Qubit)
    (c : Qubit)
    (hProj : heisenbergSpectralProjection
      ((ctx.LA 1 ⊗ₖ ctx.LB 1)ᴴ * (ctx.LA 0 ⊗ₖ ctx.LB 0)) 1 (A ⊗ₖ C) = 0) :
    heisenberg (localLiftB h) (siteCutTensor .b C
      (heisenberg g (A ⊗ₖ orderProj c))) ∈ observableSubspace ctx :=
  jointSiteBA_mem ctx g h hg hh A C _ (by
    simpa only [hProj,sub_zero] using temporalRelativeNonfixed_mem ctx (A ⊗ₖ C) c)

/-- The coefficient of the matter matrix unit at `(a,c)` in a
site–mediator operator. It is a whole mediator matrix. -/
def siteMediatorBlock (Y : SiteMatrix B) (a c : Qubit) :
    CMatrix (Labels B) (Labels B) := fun i j => Y (a,i) (c,j)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem jointSite_blocks {M : Type*} (site : ProcessEmbedding.Lab) (S : CMatrix Qubit Qubit)
    (Y : CMatrix (Qubit × M) (Qubit × M)) :
    siteCutTensor site S Y =
      ∑ a : Qubit, ∑ c : Qubit,
        siteCutTensor (match site with | .a => .b | .b => .a) (matUnit a c)
          (S ⊗ₖ (fun i j => Y (a,i) (c,j) : CMatrix M M)) := by
  cases site
  · ext ⟨⟨x,y⟩,i⟩ ⟨⟨z,t⟩,j⟩
    fin_cases y <;> fin_cases t <;>
      norm_num [siteCutTensor,siteCutLayout,agLayout,bgLayout,Matrix.submatrix_apply,Equiv.coe_fn_mk,
        Matrix.kroneckerMap_apply,Matrix.sum_apply,Fin.sum_univ_two,matUnit]
  · ext ⟨⟨x,y⟩,i⟩ ⟨⟨z,t⟩,j⟩
    fin_cases x <;> fin_cases z <;>
      norm_num [siteCutTensor,siteCutLayout,agLayout,bgLayout,Matrix.submatrix_apply,Equiv.coe_fn_mk,
        Matrix.kroneckerMap_apply,Matrix.sum_apply,Fin.sum_univ_two,matUnit]

omit [Nonempty B] in
/-- Each mediator coefficient generated at Site B is transformed by the
Site A letter in the joint probe. -/
theorem jointSiteAB_blocks (g : SiteMatrix B) (A : CMatrix Qubit Qubit) (Y : SiteMatrix B) :
    heisenberg (localLiftA g) (siteCutTensor .a A Y) = ∑ b : Qubit, ∑ d : Qubit,
      siteCutTensor .b (matUnit b d) (heisenberg g (A ⊗ₖ siteMediatorBlock Y b d)) := by
  rw [jointSite_blocks .a]
  simp only [map_sum, show localLiftA g = siteCutTensor .b 1 g from rfl, heisenberg_siteCutTensor]
  rfl

omit [Nonempty B] in
theorem jointSiteBA_blocks (h : SiteMatrix B) (C : CMatrix Qubit Qubit) (X : SiteMatrix B) :
    heisenberg (localLiftB h) (siteCutTensor .b C X) = ∑ a : Qubit, ∑ c : Qubit,
      siteCutTensor .a (matUnit a c) (heisenberg h (C ⊗ₖ siteMediatorBlock X a c)) := by
  rw [jointSite_blocks .b]
  simp only [map_sum, show localLiftB h = siteCutTensor .a 1 h from rfl, heisenberg_siteCutTensor]
  rfl

private theorem shadowCompression_siteCutTensor_B (ctx : QuantumContext B)
    (S : CMatrix Qubit Qubit) (A : SiteMatrix B) :
    shadowCompression ctx (siteCutTensor .b S A) =
      siteCompression (siteAConditionedInput ctx.ω.matrix S) A := by
  have h : (((1 : CMatrix Qubit Qubit) ⊗ₖ S) ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) =
      siteCutTensor .b S (1 : SiteMatrix B) := by
    simpa only [Matrix.one_kronecker_one] using
      siteCutTensor_input .b (1 : CMatrix Qubit Qubit) S (1 : CMatrix (Labels B) (Labels B))
  rw [← shadowCompression_siteA_spectator, h]
  change _ = shadowCompression ctx (siteCutTensor .b 1 A * siteCutTensor .b S 1)
  rw [siteCutTensor_mul,Matrix.one_mul,Matrix.mul_one]

private theorem shadowCompression_siteCutTensor_A (ctx : QuantumContext B)
    (S : CMatrix Qubit Qubit) (A : SiteMatrix B) :
    shadowCompression ctx (siteCutTensor .a S A) =
      siteCompression (siteBConditionedInput ctx.ω.matrix S) A := by
  have h : ((S ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) =
      siteCutTensor .a S (1 : SiteMatrix B) := by
    simpa only [Matrix.one_kronecker_one] using
      siteCutTensor_input .a S (1 : CMatrix Qubit Qubit) (1 : CMatrix (Labels B) (Labels B))
  rw [← shadowCompression_siteB_spectator, h]
  change _ = shadowCompression ctx (siteCutTensor .a 1 A * siteCutTensor .a S 1)
  rw [siteCutTensor_mul,Matrix.one_mul,Matrix.mul_one]

/-- Exact compressed readout of the two-site probe. The matter blocks of
the first dressing supply the mediator matrices for the second dressing. -/
theorem jointSiteAB_compression (ctx : QuantumContext B)
    (g : SiteMatrix B) (A : CMatrix Qubit Qubit) (Y : SiteMatrix B) :
    shadowCompression ctx (heisenberg (localLiftA g) (siteCutTensor .a A Y)) =
      ∑ b : Qubit, ∑ d : Qubit,
        siteCompression (siteAConditionedInput ctx.ω.matrix (matUnit b d))
          (heisenberg g (A ⊗ₖ siteMediatorBlock Y b d)) := by
  simp only [jointSiteAB_blocks,map_sum,shadowCompression_siteCutTensor_B]

theorem jointSiteBA_compression (ctx : QuantumContext B)
    (h : SiteMatrix B) (C : CMatrix Qubit Qubit) (X : SiteMatrix B) :
    shadowCompression ctx (heisenberg (localLiftB h) (siteCutTensor .b C X)) =
      ∑ a : Qubit, ∑ c : Qubit,
        siteCompression (siteBConditionedInput ctx.ω.matrix (matUnit a c))
          (heisenberg h (C ⊗ₖ siteMediatorBlock X a c)) := by
  simp only [jointSiteBA_blocks,map_sum,shadowCompression_siteCutTensor_A]

/-- Exact confinement criterion for a family of compressed matrices.
One nonzero minor certifies two independent off-diagonal directions.
When every minor vanishes a single observed off-diagonal part can be
chosen as the common generator. -/
theorem offdiagMinors_iff_diagonal_add {M : Type*} [DecidableEq M]
    (S : Set (CMatrix M M)) :
    (∀ A ∈ S, ∀ C ∈ S, ∀ i j k l : M, i ≠ j → k ≠ l →
      A i j * C k l = A k l * C i j) ↔
    ∃ H : CMatrix M M, (∀ i, H i i = 0) ∧
      ∀ A ∈ S, ∃ (d : M → ℂ) (z : ℂ), A = Matrix.diagonal d + z • H := by
  classical
  constructor
  · intro h
    by_cases hNonzero : ∃ A ∈ S, ∃ i j : M, i ≠ j ∧ A i j ≠ 0
    · obtain ⟨K,hK,i,j,hij,hk⟩ := hNonzero
      let H : CMatrix M M := fun a b => if a = b then 0 else K a b
      refine ⟨H,fun a => if_pos rfl,?_⟩
      intro A hA
      refine ⟨fun a => A a a, A i j / K i j, ?_⟩
      ext a b
      by_cases hab : a = b
      · subst b
        simp [H]
      · simp only [Matrix.add_apply,Matrix.diagonal_apply_ne _ hab,Matrix.smul_apply,
          smul_eq_mul,zero_add,H,if_neg hab,div_mul_eq_mul_div]
        exact (eq_div_iff hk).mpr (h A hA K hK a b i j hab hij)
    · refine ⟨0,by simp,?_⟩
      intro A hA
      refine ⟨fun a => A a a,0,?_⟩
      ext a b
      by_cases hab : a = b
      · subst b
        simp
      · simp only [zero_smul,add_zero,Matrix.diagonal_apply_ne _ hab]
        by_contra hz
        exact hNonzero ⟨A,hA,a,b,hab,hz⟩
  · rintro ⟨H,_,h⟩ A hA C hC i j k l hij hkl
    obtain ⟨d,z,rfl⟩ := h A hA
    obtain ⟨e,w,rfl⟩ := h C hC
    simp only [Matrix.add_apply,Matrix.diagonal_apply_ne _ hij,Matrix.diagonal_apply_ne _ hkl,
      Matrix.smul_apply,smul_eq_mul,zero_add]
    ring

private theorem shadowCompression_offdiag_minor_of_annihilates (ctx : QuantumContext B)
    (A C : Total B)
    (hA : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      (shadowCompression ctx A * X).trace = 0)
    (hC : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      (shadowCompression ctx C * X).trace = 0)
    {i j k l : Labels B} (hij : i ≠ j) (hkl : k ≠ l) :
    shadowCompression ctx A i j * shadowCompression ctx C k l =
      shadowCompression ctx A k l * shadowCompression ctx C i j := by
  rcases quantum_shadow_dichotomy ctx with hd | ⟨H,_,hDiag,hNe,_,hKern,_⟩
  · have h₁ := hA _ (hd j i hij.symm)
    have h₂ := hA _ (hd l k hkl.symm)
    rw [trace_mul_unit] at h₁ h₂
    rw [h₁,h₂,zero_mul,zero_mul]
  · obtain ⟨a,b,hab,he⟩ : ∃ a b : Labels B, a ≠ b ∧ H b a ≠ 0 := by
      by_contra! hn
      apply hNe
      ext b a
      exact (eq_or_ne a b).elim (fun h => h ▸ hDiag a) (hn a b)
    have scalar (Y : Total B) (hY : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
        (shadowCompression ctx Y * X).trace = 0) :
        ∃ z : ℂ, ∀ i j : Labels B, i ≠ j → shadowCompression ctx Y i j = H i j * z := by
      let P : CMatrix (Labels B) (Labels B) →ₗ[ℂ] ℂ :=
        { toFun := fun X => (shadowCompression ctx Y * X).trace
          map_add' := by simp [Matrix.mul_add, Matrix.trace_add]
          map_smul' := by simp [Matrix.trace_smul] }
      obtain ⟨z,hz⟩ := (shadow_kernel_linear_readout_iff ctx H hKern hab he P).mp hY
      refine ⟨z,fun i j hij => ?_⟩
      have h := hz j i hij.symm
      change (shadowCompression ctx Y * matUnit j i).trace = H i j • z at h
      rwa [trace_mul_unit,smul_eq_mul] at h
    obtain ⟨z,h₁⟩ := scalar A hA
    obtain ⟨w,h₂⟩ := scalar C hC
    rw [h₁ i j hij,h₁ k l hkl,h₂ i j hij,h₂ k l hkl]
    ring

/-- Every two-by-two minor on two off-diagonal coordinates and two
reachable observable compressions vanishes. This includes either order
of the two-site probes, and their further signed conjugates or spectral
projections. -/
theorem shadowCompression_offdiag_minor_zero (ctx : QuantumContext B)
    {A C : Total B} (hA : A ∈ observableSubspace ctx) (hC : C ∈ observableSubspace ctx)
    {i j k l : Labels B} (hij : i ≠ j) (hkl : k ≠ l) :
    shadowCompression ctx A i j * shadowCompression ctx C k l =
      shadowCompression ctx A k l * shadowCompression ctx C i j :=
  shadowCompression_offdiag_minor_of_annihilates ctx A C
    (fun _ => shadowCompression_annihilates ctx hA) (fun _ => shadowCompression_annihilates ctx hC)
    hij hkl

/-- A joint probe and any second reached observable must have proportional
off-diagonal parts. A nonzero minor excludes their simultaneous reachability. -/
theorem jointSiteAB_minor_zero (ctx : QuantumContext B) (g h : SiteMatrix B)
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (A C : CMatrix Qubit Qubit) (M : CMatrix (Labels B) (Labels B))
    (hSeed : (A ⊗ₖ C) ⊗ₖ M ∈ observableSubspace ctx)
    {Y : Total B} (hY : Y ∈ observableSubspace ctx)
    {i j k l : Labels B} (hij : i ≠ j) (hkl : k ≠ l) :
    let X := heisenberg (localLiftA g) (siteCutTensor .a A (heisenberg h (C ⊗ₖ M)))
    shadowCompression ctx X i j * shadowCompression ctx Y k l =
      shadowCompression ctx X k l * shadowCompression ctx Y i j :=
  shadowCompression_offdiag_minor_zero ctx (jointSiteAB_mem ctx g h hg hh A C M hSeed)
    hY hij hkl

end JointObservables

section ControlledFlipPhase

private def flipQubit (c : Qubit) : Qubit := if c = 0 then 1 else 0
private def orderSign (c : Qubit) : ℂ := if c = 0 then 1 else -1
private def flipPath (p : Path) : Path := (flipQubit p.1, flipQubit p.2)

private def controlledLabel (π : Equiv.Perm (Labels B)) (a : Qubit) (i : Labels B) : Labels B :=
  if a = 0 then i else π i

/-- Site A conditionally routes mediator labels and preserves its matter bit. -/
def siteAControlledLabel (π : Equiv.Perm (Labels B)) : SiteMatrix B :=
  fun p q => if p = (q.1, controlledLabel π q.1 q.2) then 1 else 0

/-- The controlled sign between Site B and mediator order. -/
def siteBControlledOrderSign : SiteMatrix B :=
  Matrix.diagonal (fun q => if q.1 = 0 then 1 else orderSign q.2.1)

/-- Simultaneous matter bit flips, whose expectation supplies the two
independent compressed probes for the controlled pair. -/
def jointMatterFlip : CMatrix Path Path := fun p q => if q = flipPath p then 1 else 0

private def jointSignedMatterFlip : CMatrix Path Path :=
  fun p q => if q = flipPath p then orderSign p.1 else 0

private def mediatorLabelFlip (π : Equiv.Perm (Labels B)) : CMatrix (Labels B) (Labels B) :=
  fun i j => if j = π i then 1 else 0

private def mediatorSignedLabelFlip (π : Equiv.Perm (Labels B)) :
    CMatrix (Labels B) (Labels B) :=
  fun i j => if j = π i then orderSign i.1 else 0

private def wholeControlledLabel (π : Equiv.Perm (Labels B))
    (p : Whole (Labels B)) : Whole (Labels B) :=
  (p.1, controlledLabel π p.1.1 p.2)

omit [Fintype B] [Nonempty B] in
private theorem localLiftA_controlledLabel_apply (π : Equiv.Perm (Labels B))
    (p q : Whole (Labels B)) :
    localLiftA (siteAControlledLabel π) p q = if p = wholeControlledLabel π q then 1 else 0 := by
  rcases p with ⟨⟨a,b⟩,i⟩
  rcases q with ⟨⟨c,d⟩,j⟩
  simp only [localLiftA_apply, siteAControlledLabel, wholeControlledLabel, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : b = d <;>
    by_cases h₃ : i = controlledLabel π c j <;> simp [h₁,h₂,h₃]

omit [Nonempty B] in
private theorem heisenberg_controlledLabel_apply (π : Equiv.Perm (Labels B))
    (A : Total B) (p q : Whole (Labels B)) :
    heisenberg (localLiftA (siteAControlledLabel π)) A p q =
      A (wholeControlledLabel π p) (wholeControlledLabel π q) := by
  let W := localLiftA (siteAControlledLabel π)
  have hp (r : Whole (Labels B)) : W r p = if r = wholeControlledLabel π p then 1 else 0 :=
    localLiftA_controlledLabel_apply π r p
  have hq (r : Whole (Labels B)) : W r q = if r = wholeControlledLabel π q then 1 else 0 :=
    localLiftA_controlledLabel_apply π r q
  change (Wᴴ * A * W) p q = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (wholeControlledLabel π q)]
  · rw [hq, if_pos rfl, mul_one, Matrix.mul_apply,
      Finset.sum_eq_single (wholeControlledLabel π p)]
    · simp [Matrix.conjTranspose_apply,hp]
    · intro r _ hr
      simp only [Matrix.conjTranspose_apply,hp,if_neg hr,star_zero,zero_mul]
    · simp
  · intro r _ hr
    simp only [hq,if_neg hr,mul_zero]
  · simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem controlledLabel_eq_of_flip (π : Equiv.Perm (Labels B))
    (hInv : Function.Involutive π) (a : Qubit) (i j : Labels B) :
    controlledLabel π a i = controlledLabel π (flipQubit a) j ↔ j = π i := by
  fin_cases a
  · simp only [controlledLabel,flipQubit,Fin.zero_eta,if_true]
    have h10 : (1 : Qubit) ≠ 0 := by decide
    simp only [h10,if_false]
    exact ⟨fun h => (hInv j).symm.trans (congrArg π h).symm,
      fun h => by rw [h,hInv]⟩
  · have h10 : (1 : Qubit) ≠ 0 := by decide
    simp [show (⟨1, by decide⟩ : Qubit) = 1 from rfl,controlledLabel,flipQubit,h10,eq_comm]

omit [Fintype B] [Nonempty B] in
private theorem localLiftB_orderSign :
    localLiftB (siteBControlledOrderSign (B := B)) =
      Matrix.diagonal (fun p : Whole (Labels B) => if p.1.2 = 0 then 1 else orderSign p.2.1) := by
  ext ⟨⟨a,b⟩, i⟩ ⟨⟨c,d⟩, j⟩
  simp only [localLiftB_apply,siteBControlledOrderSign,Matrix.diagonal_apply,Prod.mk.injEq]
  by_cases ha : a = c <;> by_cases hb : b = d <;> by_cases hi : i = j <;> simp [ha,hb,hi]

omit [Nonempty B] in
private theorem heisenberg_orderSign_jointSignedFlip :
    heisenberg (localLiftB (siteBControlledOrderSign (B := B)))
      (jointSignedMatterFlip ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) =
        jointSignedMatterFlip ⊗ₖ Matrix.diagonal (fun i : Labels B => orderSign i.1) := by
  rw [localLiftB_orderSign,heisenberg_apply,Matrix.diagonal_conjTranspose]
  ext ⟨p,i⟩ ⟨q,j⟩
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Matrix.diagonal_apply,jointSignedMatterFlip,Pi.star_apply]
  by_cases hp : q = flipPath p
  · subst q
    by_cases hi : i = j
    · subst j
      rcases p with ⟨a,b⟩
      by_cases ha : a = 0 <;> by_cases hc : i.1 = 0 <;>
        fin_cases b <;> norm_num [flipPath,flipQubit,orderSign,ha,hc]
    · simp [hi]
  · simp [hp]

omit [Nonempty B] in
private theorem controlledLabel_probe_one (π : Equiv.Perm (Labels B))
    (hInv : Function.Involutive π) :
    heisenberg (localLiftA (siteAControlledLabel π))
      (jointMatterFlip ⊗ₖ (1 : CMatrix (Labels B) (Labels B))) =
      jointMatterFlip ⊗ₖ mediatorLabelFlip π := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [heisenberg_controlledLabel_apply]
  simp only [wholeControlledLabel,Matrix.kroneckerMap_apply,Matrix.one_apply,jointMatterFlip,
    mediatorLabelFlip]
  by_cases hp : q = flipPath p
  · subst q
    simp only [flipPath, if_true, one_mul, controlledLabel_eq_of_flip π hInv]
  · simp [hp]

omit [Nonempty B] in
private theorem controlledLabel_probe_two (π : Equiv.Perm (Labels B))
    (hInv : Function.Involutive π) (hOrder : ∀ i, (π i).1 = flipQubit i.1) :
    heisenberg (localLiftA (siteAControlledLabel π))
      (heisenberg (localLiftB siteBControlledOrderSign)
        (jointSignedMatterFlip ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) =
      jointMatterFlip ⊗ₖ mediatorSignedLabelFlip π := by
  rw [heisenberg_orderSign_jointSignedFlip]
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [heisenberg_controlledLabel_apply]
  simp only [wholeControlledLabel,Matrix.kroneckerMap_apply,Matrix.diagonal_apply,
    jointSignedMatterFlip,jointMatterFlip,mediatorSignedLabelFlip]
  by_cases hp : q = flipPath p
  · subst q
    simp only [flipPath,if_true,one_mul,controlledLabel_eq_of_flip π hInv]
    by_cases hj : j = π i
    · simp only [if_pos hj]
      have hs (a c : Qubit) :
          orderSign a * orderSign (if a = 0 then c else flipQubit c) = orderSign c := by
        fin_cases a <;> fin_cases c <;> norm_num [orderSign,flipQubit]
      simpa only [controlledLabel,apply_ite Prod.fst,hOrder] using hs p.1 i.1
    · simp [hj]
  · simp [hp]

private theorem shadowCompression_kronecker (ctx : QuantumContext B) (A : CMatrix Path Path)
    (M : CMatrix (Labels B) (Labels B)) :
    shadowCompression ctx (A ⊗ₖ M) = (A * ctx.ω.matrix).trace • M := by
  change traceMatter ((A ⊗ₖ M) *
    (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) = _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  ext i j
  simp only [traceMatter, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, Finset.sum_mul]

private theorem no_controlledLabel_probes_of_annihilates (ctx : QuantumContext B)
    (π : Equiv.Perm (Labels B)) (hInv : Function.Involutive π)
    (hOrder : ∀ i, (π i).1 ≠ i.1)
    (hX : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      (shadowCompression ctx
        (heisenberg (localLiftA (siteAControlledLabel π))
          (jointMatterFlip ⊗ₖ (1 : CMatrix (Labels B) (Labels B)))) * X).trace = 0)
    (hY : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      (shadowCompression ctx
        (heisenberg (localLiftA (siteAControlledLabel π))
          (heisenberg (localLiftB siteBControlledOrderSign)
            (jointSignedMatterFlip ⊗ₖ (1 : CMatrix (Labels B) (Labels B))))) * X).trace = 0)
    (hMatter : (jointMatterFlip * ctx.ω.matrix).trace ≠ 0) : False := by
  have hFlip (i : Labels B) : (π i).1 = flipQubit i.1 := by
    have h := hOrder i
    generalize i.1 = a at h ⊢
    generalize (π i).1 = c at h ⊢
    fin_cases a <;> fin_cases c <;> simp_all [flipQubit]
  rw [controlledLabel_probe_one π hInv] at hX
  rw [controlledLabel_probe_two π hInv hFlip] at hY
  obtain ⟨b⟩ := ‹Nonempty B›
  let i : Labels B := (0,b)
  let j := π i
  have hj : j.1 = 1 := hFlip i
  have hij : i ≠ j := by
    intro h
    exact hOrder i (congrArg Prod.fst h).symm
  have hh := shadowCompression_offdiag_minor_of_annihilates ctx _ _ hX hY hij hij.symm
  have hj' : i = π j := (hInv i).symm
  have h₁ : mediatorLabelFlip π i j = 1 := if_pos rfl
  have h₂ : mediatorLabelFlip π j i = 1 := if_pos hj'
  have h₃ : mediatorSignedLabelFlip π i j = 1 := if_pos rfl
  have h₄ : mediatorSignedLabelFlip π j i = -1 := by
    rw [mediatorSignedLabelFlip, if_pos hj', hj]
    rfl
  rw [shadowCompression_kronecker, shadowCompression_kronecker] at hh
  simp only [Matrix.smul_apply,smul_eq_mul,h₁,h₂,h₃,h₄,mul_one] at hh
  have hc : (2 : ℂ) * (jointMatterFlip * ctx.ω.matrix).trace *
      (jointMatterFlip * ctx.ω.matrix).trace = 0 := by
    linear_combination -hh
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hMatter) hMatter) hc

/-- A controlled order-reversing involution at Site A and an order phase at
Site B produce two independent compressed directions whenever the source
has a nonzero joint bit-flip expectation. This excludes their simultaneous
reachability at arbitrary depth without a condition on the comparison
operator. The bus permutation inside the label involution is arbitrary. -/
theorem no_controlledLabel_orderSign_pair (ctx : QuantumContext B)
    (π : Equiv.Perm (Labels B)) (hInv : Function.Involutive π)
    (hOrder : ∀ i, (π i).1 ≠ i.1)
    (hA : localLiftA (siteAControlledLabel π) ∈ ctx.G)
    (hB : localLiftB (siteBControlledOrderSign (B := B)) ∈ ctx.G)
    (hMatter : (jointMatterFlip * ctx.ω.matrix).trace ≠ 0) : False :=
  no_controlledLabel_probes_of_annihilates ctx π hInv hOrder
    (fun _ => shadowCompression_annihilates ctx (matterObservable_mem ctx hA jointMatterFlip))
    (fun _ => shadowCompression_annihilates ctx
      (observableSubspace_stable ctx hA (matterObservable_mem ctx hB jointSignedMatterFlip)))
    hMatter

/-- The sign and flip obstruction applies to actual signed words of a
literal quantum model in its shared layout. Each witness can itself be
an arbitrarily long signed word. -/
theorem quantum_model_no_controlledLabel_orderSign_pair (kappa : Comparator) (m : Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hMatter : (jointMatterFlip * m.point.matter.matrix).trace ≠ 0)
    (hPair : ∀ (rest : ℕ) (e : Fin m.core.mediatorSize ≃ Labels (Fin rest)),
      m.core.order = .shared rest e →
      ∃ (π : Equiv.Perm (Labels (Fin rest))) (a b : List (Fin m.core.primitiveCount × Bool)),
        Function.Involutive π ∧ (∀ i, (π i).1 ≠ i.1) ∧
        signedCircuit m e a = localLiftA (siteAControlledLabel π) ∧
        signedCircuit m e b = localLiftB (siteBControlledOrderSign (B := Fin rest))) : False := by
  obtain ⟨rest,hr,e,ctx,_,hOrder,hω,_,_,hT,_⟩ :=
    native_extract_context_with_layout kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hr
  obtain ⟨π,a,b,hInv,hFlip,hA,hBS⟩ := hPair rest e hOrder
  have hData := headline_shadowG_data kappa m hB hG
  have hMatterSel : selected m.domain.matter m.point.matter := hB.1.2.1.1
  have hTargetSel : selected m.domain.target ⟨m.point.target, m.point.target_normalized⟩ :=
    hB.1.2.1.2.1
  have hAnn (s : List (Fin m.core.primitiveCount × Bool)) (O : CMatrix Path Path)
      (X : CMatrix (Labels (Fin rest)) (Labels (Fin rest)))
      (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
      (shadowCompression ctx (heisenberg (signedCircuit m e s)
        (O ⊗ₖ (1 : CMatrix (Labels (Fin rest)) (Labels (Fin rest))))) * X).trace = 0 := by
    rw [hω,hT] at hX
    have hz := (quantum_signed_word_annihilation m e hData.direct_none hBg hData.mediator_free
      hOrder hMatterSel hTargetSel hData.dynamics_through_G s X hX).1
    rw [shadowCompression_trace, trace_conjugation_pair, hω,
      ← trace_mul_partialTraceRight, hz, Matrix.mul_zero, Matrix.trace_zero]
  apply no_controlledLabel_probes_of_annihilates ctx π hInv hFlip
  · intro X hX
    simpa only [hA] using hAnn a jointMatterFlip X hX
  · intro X hX
    have hz := hAnn (a ++ b) jointSignedMatterFlip X hX
    rwa [signedCircuit_append, hA, hBS, ← heisenberg_mul_apply] at hz
  · simpa only [hω] using hMatter

end ControlledFlipPhase
/-!
## Joint probes on four labels

The exact experiments used the five input matrices and the phase clock
from the preceding four-label controls. The seeds are the sixteen Pauli
matter observables and the four diagonal mediator Pauli observables.
The exact orbit bases contain the seeds and span an invariant space
under every tested conjugation, as verified by Gaussian-rational
elimination. Modular tests below use 73 and the residue 27 for the
imaginary unit. They give rigorous lower bounds by minor reduction.

For the double CNOT and the controlled order phase, the real signed
matter flip gives a joint probe with the same source coefficient as the
single-letter flip. In the order of the five source matrices, the
coefficient is `1/2, 1, 1, 2451/2500, 1/6`. The two compressed matrices
are `α X_order X_bus` and `α (Z_order X_order) X_bus`. The opposite
orientations of a single label edge give a determinant of magnitude
`2 |α|²`. Keeping both single-letter and joint probes gives exact compressed
rank six for all five inputs. The Lean obstruction above proves this
calculation for any order-reversing label involution on a finite bus.

The table records ranks after adjoining the four diagonal seeds.
The first dressed column uses both one-letter images of the seeds
and the clock image. The two joint columns use both orders of the
two-letter matter probes, and then add their clock images.

| Alphabet and source | Seeds | One letter | Both joint orders | Joint and clock | Full closure |
| --- | ---: | ---: | ---: | ---: | ---: |
| Double CNOT and CZ, balanced Type II | 4 | 5 | 5 | 5 | 6 |
| Double CNOT and CZ, other four inputs | 4 | 5 | 6 | 6 | 6 |
| Double CNOT and mediator-only real rotation, balanced Type II | 4 | ≥6 | ≥6 | ≥6 | ≥7 |
| Double CNOT and mediator-only real rotation, other four inputs | 4 | ≥6 | ≥6 | ≥8 | ≥8 |
| Two non-product label-monomial letters, all five inputs | 4 | 4 | 4 | 4 | 4 |
| Two conditional letters with clock-aligned input, four inputs | 4 | 5 | 4 | 4 | 5 |

For the non-product monomial pair, Site A uses the four matter blocks
`I, U, V, Z` with identity label routing and Site B uses blocks
`I, V, U, Z` with label routing `[0,3,2,1]`. Here `U` and `V` are
the two noncommuting rotations from the preceding control. The two
operator Schmidt ranks exceed one. The reached word with A first and
B second has `J = I ⊗ Z_order Z_bus`, and is covered by the
label-monomial separability argument.

For the clock-aligned pair, Site A uses blocks `Z,I,I,I` with
identity label routing. Site B uses the real `00,11` rotation on one
matter value and identity on the other. Its dressed `X_B` has zero
diagonal matter blocks and off-diagonal mediator blocks given by the
rotation and its transpose. Both letters are non-product. The full
orbit has exact dimension 73 and compressed dimension 5 for the four
clock-aligned sources. The Site A terminal has `J = I ⊗ Z_order`
and diagonal population readout. Adding the local parity permutation
gives the reached parity identity and a compressed rank of at least
seven. The aligned source tests orbit confinement prior to the
literal temporal distinction and strict terminal requirements.

Nine additional pairs of rational rotations on the local coordinate
planes `(0,3),(0,7),(1,6)` at A and `(0,3),(1,6),(4,7)` at B
have full compressed rank at least six for every one of the five
inputs. The rotation coefficients are `(3/5,4/5)` at A and
`(5/13,12/13)` at B. Some joint seed ranks are five and the closed
orbit still detects a second direction. This sampling does not
classify arbitrary non-product pairs or establish general PPT.
-/

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativePairsInvariant
