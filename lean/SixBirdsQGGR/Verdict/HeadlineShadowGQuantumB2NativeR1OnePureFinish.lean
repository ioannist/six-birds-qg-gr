import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureClose
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12ActiveClose

/-! A signed clock power can exchange the two prepared product slices even
when its mediator factor is not itself an admitted letter. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureFinish

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeR12Master
open HeadlineShadowGQuantumB2NativeR12ActiveClose HeadlineShadowGQuantumB2R3

open private temporal_power_mem from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev WholeMat (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev Matter := CMatrix Path Path
private abbrev productSlice (u v : Qubit → ℂ) : Matter :=
  Matrix.vecMulVec (fun q : Path => u q.1 * v q.2) (star (fun q : Path => u q.1 * v q.2))

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem diagonalSigns_involution (s : Label B → ℂ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (Matrix.diagonal s)ᴴ = Matrix.diagonal s ∧ Matrix.diagonal s * Matrix.diagonal s = 1 := by
  constructor
  · rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    rcases hs i with hi | hi <;> simp [hi]
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rcases hs i with hi | hi <;> simp [hi]

private theorem diagonalSigns_kernel (ctx : QuantumContext B) (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (s : Label B → ℂ) (z : ℂ)
    (hPhase : Matrix.diagonal s * H * Matrix.diagonal s = z • H)
    (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.diagonal s * X * Matrix.diagonal s) := by
  let R := Matrix.diagonal s
  obtain ⟨hDiag,hTrace⟩ := (hKer X).mp hX
  refine (hKer _).mpr ⟨fun i => ?_,?_⟩
  · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hDiag]
  · change (H * (R * X * R)).trace = 0
    calc
      _ = (R * H * R * X).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle' H (R * X) R
      _ = 0 := by
        rw [show R * H * R = z • H from hPhase, Matrix.smul_mul, Matrix.trace_smul, hTrace,
          smul_zero]

/-- The displayed admitted operation exchanges the two source slices after
untwisting the original kernel probe. This produces both pure slices in
the signed orbit for every original kernel input. -/
theorem onePure_slices_mem_signed_kernel_orbit_of_exchange (ctx : QuantumContext B)
    (u v : Qubit → Qubit → ℂ) (p : ℝ) (hp : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • productSlice (u 0) (v 0) + (1-p) • productSlice (u 1) (v 1))
    (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : Matter) (s : Label B → ℂ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hWord : U ⊗ₖ Matrix.diagonal s ∈ ctx.G)
    (hSwap : U * ctx.ω.matrix * Uᴴ =
      (1-p) • productSlice (u 0) (v 0) + p • productSlice (u 1) (v 1))
    (z : ℂ) (hPhase : Matrix.diagonal s * H * Matrix.diagonal s = z • H)
    (b : Qubit) (X : BusMat B) (hX : InQuantumShadowKernel ctx.ω.matrix ctx.T X) :
    productSlice (u b) (v b) ⊗ₖ X ∈ kernelOrbitG ctx := by
  let R := Matrix.diagonal s
  let M₀ := productSlice (u 0) (v 0)
  let M₁ := productSlice (u 1) (v 1)
  let Y₀ := M₀ ⊗ₖ X
  let Y₁ := M₁ ⊗ₖ X
  let S := kernelOrbitG ctx
  have hR := diagonalSigns_involution s hs
  have hXX : R * (R * X * R) * R = X := by
    calc
      _ = (R * R) * X * (R * R) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [show R * R = 1 from hR.2, Matrix.one_mul, Matrix.mul_one]
  have hOriginal : ctx.ω.matrix ⊗ₖ X ∈ S :=
    Submodule.subset_span ⟨1,ctx.hG_one,X,hX,by simp⟩
  have hExchanged : (U * ctx.ω.matrix * Uᴴ) ⊗ₖ X ∈ S := by
    apply Submodule.subset_span
    refine ⟨U ⊗ₖ R,hWord,R * X * R,diagonalSigns_kernel ctx H hKer s z hPhase X hX,?_⟩
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      show Rᴴ = R from hR.1, hXX]
  let a : ℂ := p
  let d : ℂ := 1 - p
  have hCast (r : ℝ) (Z : WholeMat B) : r • Z = (r : ℂ) • Z := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  have horig : a • Y₀ + d • Y₁ ∈ S := by
    rw [hω, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker] at hOriginal
    simpa only [Y₀,Y₁,M₀,M₁,a,d,hCast,Complex.ofReal_sub,Complex.ofReal_one]
      using hOriginal
  have hswap : d • Y₀ + a • Y₁ ∈ S := by
    rw [hSwap, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker] at hExchanged
    simpa only [Y₀,Y₁,M₀,M₁,a,d,hCast,Complex.ofReal_sub,Complex.ofReal_one]
      using hExchanged
  let Δ := a * a - d * d
  have hΔ : Δ ≠ 0 := by
    have he : Δ = 2 * (p : ℂ) - 1 := by dsimp [Δ,a,d]; ring
    rw [he]
    intro hz
    apply hp
    have hr := congrArg Complex.re hz
    simp [Complex.mul_re] at hr
    linarith
  have h0 : Δ • Y₀ = a • (a • Y₀ + d • Y₁) - d • (d • Y₀ + a • Y₁) := by
    dsimp only [Δ]
    module
  have h1 : Δ • Y₁ = a • (d • Y₀ + a • Y₁) - d • (a • Y₀ + d • Y₁) := by
    dsimp only [Δ]
    module
  have hY₀ : Y₀ ∈ S := by
    have h := S.smul_mem Δ⁻¹ (h0 ▸ S.sub_mem (S.smul_mem a horig) (S.smul_mem d hswap))
    simpa only [inv_smul_smul₀ hΔ] using h
  have hY₁ : Y₁ ∈ S := by
    have h := S.smul_mem Δ⁻¹ (h1 ▸ S.sub_mem (S.smul_mem a hswap) (S.smul_mem d horig))
    simpa only [inv_smul_smul₀ hΔ] using h
  fin_cases b
  · exact hY₀
  · exact hY₁

/-- A phase-preserving diagonal twist in an admitted clock power suffices
for PPT at every finite bus size and arbitrary local word length. The two
product eigenrays can have their common pure factor at either site. -/
theorem onePure_clock_power_exchange_ppt (ctx : QuantumContext B)
    (u v : Qubit → Qubit → ℂ)
    (hKet : ∀ b, (fun q : Path => u b q.1 * v b q.2) ≠ 0)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (hne : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • productSlice (u 0) (v 0) + (1-p) • productSlice (u 1) (v 1))
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (n : ℕ) (U : Matter) (s : Label B → ℂ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hPower : sharedTemporalOp ctx.LA ctx.LB ^ n = U ⊗ₖ Matrix.diagonal s)
    (hSwap : U * ctx.ω.matrix * Uᴴ =
      (1-p) • productSlice (u 0) (v 0) + p • productSlice (u 1) (v 1))
    (z : ℂ) (hPhase : Matrix.diagonal s * H * Matrix.diagonal s = z • H)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  let w (b : Qubit) : ℝ := if b = 0 then p else 1-p
  have hw (b : Qubit) : 0 ≤ w b := by
    change 0 ≤ if b = 0 then p else 1-p
    split
    · exact hp.le
    · exact sub_nonneg.mpr hp'.le
  have hPowerMem : U ⊗ₖ Matrix.diagonal s ∈ ctx.G :=
    hPower ▸ temporal_power_mem ctx n
  refine ctx_native_product_sum_ppt_of_kernelOrbitG ctx u v hKet w hw ?_ H hH hDiag hKer
    (onePure_slices_mem_signed_kernel_orbit_of_exchange ctx u v p hne hω H hKer
      U s hs hPowerMem hSwap z hPhase) word hWord hT ρ
  have h10 : (1 : Qubit) ≠ 0 := by decide
  simpa only [Fin.sum_univ_two,w,if_pos rfl,if_neg h10] using hω

/-- The phase-preserving exchange excludes the native threshold at any
finite bus size once the native output is identified with the terminal. -/
theorem quantum_model_onePure_clock_power_exchange_not_gie (m : Model)
    (ctx : QuantumContext B) (u v : Qubit → Qubit → ℂ)
    (hKet : ∀ b, (fun q : Path => u b q.1 * v b q.2) ≠ 0)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (hne : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • productSlice (u 0) (v 0) + (1-p) • productSlice (u 1) (v 1))
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (n : ℕ) (U : Matter) (s : Label B → ℂ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hPower : sharedTemporalOp ctx.LA ctx.LB ^ n = U ⊗ₖ Matrix.diagonal s)
    (hSwap : U * ctx.ω.matrix * Uᴴ =
      (1-p) • productSlice (u 0) (v 0) + p • productSlice (u 1) (v 1))
    (z : ℂ) (hPhase : Matrix.diagonal s * H * Matrix.diagonal s = z • H)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact onePure_clock_power_exchange_ppt ctx u v hKet p hp hp' hne hω H hH hDiag hKer
    n U s hs hPower hSwap z hPhase word hWord hT ρ

/-- The physical order sign can be used as the clock's mediator twist
whenever every phase edge crosses the two orders. -/
theorem onePure_order_twisted_clock_power_ppt (ctx : QuantumContext B)
    (u v : Qubit → Qubit → ℂ)
    (hKet : ∀ b, (fun q : Path => u b q.1 * v b q.2) ≠ 0)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (hne : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • productSlice (u 0) (v 0) + (1-p) • productSlice (u 1) (v 1))
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCross : ∀ i j, H i j ≠ 0 → i.1 ≠ j.1)
    (n : ℕ) (U : Matter)
    (hPower : sharedTemporalOp ctx.LA ctx.LB ^ n =
      U ⊗ₖ Matrix.diagonal (fun i : Label B => if i.1 = 0 then 1 else -1))
    (hSwap : U * ctx.ω.matrix * Uᴴ =
      (1-p) • productSlice (u 0) (v 0) + p • productSlice (u 1) (v 1))
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  refine onePure_clock_power_exchange_ppt ctx u v hKet p hp hp' hne hω H hH hDiag hKer
    n U (fun i => if i.1 = 0 then 1 else -1)
    (fun i => by by_cases hi : i.1 = 0 <;> simp [hi])
    hPower hSwap (-1) ?_ word hWord hT ρ
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hz : H i j = 0
  · simp [hz]
  · have ht := hCross i j hz
    obtain ⟨c,b⟩ := i
    obtain ⟨d,e⟩ := j
    fin_cases c <;> fin_cases d <;> simp_all

/-- In the literal two-bus case the required phase parity follows from
the reached comparison. The admitted clock-power exchange then excludes
the native GIE threshold for either one-pure product source. -/
theorem quantum_model_onePure_two_bus_order_twisted_clock_not_gie
    (kappa : Comparator) (m : Model)
    (hBase : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hShadow : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (e : Fin m.core.mediatorSize ≃ Label (Fin 2)) (hOrder : m.core.order = .shared 2 e)
    (ctx : QuantumContext (Fin 2)) (hSource : ctx.ω = m.point.matter)
    (hTerminal : ctx.T = reindexedCircuit m e m.core.word)
    (u v : Qubit → Qubit → ℂ)
    (hKet : ∀ b, (fun q : Path => u b q.1 * v b q.2) ≠ 0)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (hne : p ≠ 1 / 2)
    (hω : ctx.ω.matrix = p • productSlice (u 0) (v 0) + (1-p) • productSlice (u 1) (v 1))
    (H : BusMat (Fin 2)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (n : ℕ) (U : Matter)
    (hPower : sharedTemporalOp ctx.LA ctx.LB ^ n =
      U ⊗ₖ Matrix.diagonal (fun i : Label (Fin 2) => if i.1 = 0 then 1 else -1))
    (hSwap : U * ctx.ω.matrix * Uᴴ =
      (1-p) • productSlice (u 0) (v 0) + p • productSlice (u 1) (v 1))
    (word : List (LocalLetter (Fin 2))) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hT : localCircuit word = ctx.T) (ρ : Density (Label (Fin 2)))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  have hCross := quantum_model_strict_two_bus_only_cross_order_edges kappa m hBase hShadow hBg
    e hOrder ctx hSource hTerminal H hDiag hNe hKer
  exact onePure_order_twisted_clock_power_ppt ctx u v hKet p hp hp' hne hω H hH hDiag hKer
    hCross n U hPower hSwap word hWord hT ρ

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureFinish
