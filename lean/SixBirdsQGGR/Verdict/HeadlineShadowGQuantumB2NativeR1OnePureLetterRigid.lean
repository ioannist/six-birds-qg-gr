import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureTwoSite
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureSignBlock

/-! # Letter-admission rigidity for strict `r = 1` `(1b)` one-pure contexts

Mechanizes Laws L1, L2, L3, L3-Cross, and genuine two-site (`AB` and `BA`)
separability/PPT/threshold-exclusion returns uniformly across every finite
nonempty bus `B`, directly from letter-level admission `l.toMatrix ∈ ctx.G`. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR12Master HeadlineShadowGQuantumB2NativeR1MixedClose
open HeadlineShadowGQuantumB2NativeR1CloseAll
open HeadlineShadowGQuantumB2NativeR1OnePureClose HeadlineShadowGQuantumB2NativeR1OnePureSignBlock
open HeadlineShadowGQuantumB2NativeR1OnePureTwoSite HeadlineShadowGQuantumB2R3

open private siteA_product_readout siteB_product_readout
  eq_zero_of_kronecker_left eq_zero_of_kronecker_right qubit_nonscalar_unitary_eigenbasis
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponentsClose
open private temporalInput temporalInput_unit clockedMatter_product
  spectator_summands_zero
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1MixedClose
open private localCircuit_siteA_map localCircuit_siteB_map
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closing
open private inQuantumShadowKernel_swap_iff swapWholeMatrix_localLiftA
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR12Close

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-! ## §1. Law L1: Pure-spectator orthogonality at every clock power `n` -/

/-- Output amplitudes of a local Alice gate `g` on input `x ⊗ e_i`, indexed by
Alice output bit `a` and bus label `k`. -/
def letterACol (g : LocalGate B) (x : Qubit → ℂ) (i : Label B) (a : Qubit) (k : Label B) : ℂ :=
  (localLetterBlock g k i *ᵥ x) a

/-- Full-bus Alice Gram readout for `g` between inputs `x ⊗ e_i` and `y ⊗ e_j`. -/
def letterAGram (g : LocalGate B) (x y : Qubit → ℂ) (i j : Label B) : QMat :=
  activeMatterReadout g (Matrix.vecMulVec x (star y)) (matUnit i j)

/-- Bus-support subspace spanned by the two Alice-indexed rows of `g(x ⊗ e_i)`. -/
def letterASubspace (g : LocalGate B) (x : Qubit → ℂ) (i : Label B) :
    Submodule ℂ (Label B → ℂ) :=
  Submodule.span ℂ {letterACol g x i 0, letterACol g x i 1}

/-- Standard sesquilinear inner product on `Label B → ℂ` (linear in left,
conjugate-linear in right). -/
def busInner (v w : Label B → ℂ) : ℂ :=
  ∑ k : Label B, v k * star (w k)

omit [DecidableEq B] [Nonempty B] in
private theorem busInner_zero_left (w : Label B → ℂ) : busInner 0 w = 0 := by
  simp [busInner]

omit [DecidableEq B] [Nonempty B] in
private theorem busInner_zero_right (v : Label B → ℂ) : busInner v 0 = 0 := by
  simp [busInner]

omit [DecidableEq B] [Nonempty B] in
private theorem busInner_add_left (v₁ v₂ w : Label B → ℂ) :
    busInner (v₁ + v₂) w = busInner v₁ w + busInner v₂ w := by
  simp [busInner, add_mul, Finset.sum_add_distrib]

omit [DecidableEq B] [Nonempty B] in
private theorem busInner_add_right (v w₁ w₂ : Label B → ℂ) :
    busInner v (w₁ + w₂) = busInner v w₁ + busInner v w₂ := by
  simp [busInner, star_add, mul_add, Finset.sum_add_distrib]

omit [DecidableEq B] [Nonempty B] in
private theorem busInner_smul_left (c : ℂ) (v w : Label B → ℂ) :
    busInner (c • v) w = c * busInner v w := by
  simp only [busInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [DecidableEq B] [Nonempty B] in
private theorem busInner_smul_right (c : ℂ) (v w : Label B → ℂ) :
    busInner v (c • w) = star c * busInner v w := by
  simp only [busInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [DecidableEq B] [Nonempty B] in
private theorem busInner_conj_symm (v w : Label B → ℂ) :
    star (busInner v w) = busInner w v := by
  simp only [busInner, star_sum, star_mul, star_star]

omit [DecidableEq B] [Nonempty B] in
private theorem busInner_self_eq_zero_iff (v : Label B → ℂ) :
    busInner v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hre : (∑ k : Label B, (v k * star (v k)).re) = 0 := by
      simpa [busInner, Complex.re_sum] using congrArg Complex.re h
    have hnn : ∀ k ∈ (Finset.univ : Finset (Label B)), 0 ≤ (v k * star (v k)).re := by
      intro k _
      change 0 ≤ (v k * starRingEnd ℂ (v k)).re
      rw [Complex.mul_conj]
      simpa using Complex.normSq_nonneg (v k)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre
    funext k
    have hk := h0 k (Finset.mem_univ k)
    change (v k * starRingEnd ℂ (v k)).re = 0 at hk
    rw [Complex.mul_conj] at hk
    exact Complex.normSq_eq_zero.mp (by simpa using hk)
  · rintro rfl
    exact busInner_zero_left 0

omit [Fintype B] [Nonempty B] in
private theorem matUnit_eq_single (i j : Label B) :
    matUnit i j = Matrix.single i j (1 : ℂ) := by
  ext p q
  simp [matUnit, Matrix.single_apply, eq_comm]

omit [Nonempty B] in
private theorem letterAGram_apply (g : LocalGate B) (x y : Qubit → ℂ) (i j : Label B)
    (a b : Qubit) :
    letterAGram g x y i j a b = busInner (letterACol g x i a) (letterACol g y j b) := by
  simp only [letterAGram, activeMatterReadout, partialTraceRight, busInner, letterACol]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, matUnit, localLetterBlock,
    Matrix.submatrix_apply, Matrix.mulVec, dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ p1 : Qubit,
      ∑ p2 : Label B,
        (∑ q : Qubit × Label B,
          g (a, k) q * (x q.1 * star (y p1) * if q.2 = i ∧ p2 = j then (1 : ℂ) else 0)) *
        star (g (b, k) (p1, p2)) =
      (∑ q1 : Qubit, g (a, k) (q1, i) * x q1) * (star (y p1) * star (g (b, k) (p1, j))) := by
    intro p1
    rw [Finset.sum_eq_single j]
    · rw [Fintype.sum_prod_type]
      have hq : ∀ q1 : Qubit,
          ∑ q2 : Label B,
            g (a, k) (q1, q2) * (x q1 * star (y p1) * if q2 = i ∧ j = j then (1 : ℂ) else 0) =
          (g (a, k) (q1, i) * x q1) * star (y p1) := by
        intro q1
        rw [Finset.sum_eq_single i]
        · simp [mul_assoc]
        · intro q2 _ hq2
          simp [hq2]
        · intro h
          exact (h (Finset.mem_univ i)).elim
      calc
        (∑ q1 : Qubit, ∑ q2 : Label B,
            g (a, k) (q1, q2) * (x q1 * star (y p1) * if q2 = i ∧ j = j then (1 : ℂ) else 0)) *
            star (g (b, k) (p1, j)) =
          (∑ q1 : Qubit, (g (a, k) (q1, i) * x q1) * star (y p1)) * star (g (b, k) (p1, j)) := by
            congr 1
            exact Finset.sum_congr rfl fun q1 _ => hq q1
        _ = (∑ q1 : Qubit, g (a, k) (q1, i) * x q1) * (star (y p1) * star (g (b, k) (p1, j))) := by
            rw [← Finset.sum_mul, mul_assoc]
    · intro p2 _ hp2
      have hsum : (∑ q : Qubit × Label B,
          g (a, k) q * (x q.1 * star (y p1) * if q.2 = i ∧ p2 = j then (1 : ℂ) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro q _
        simp [hp2]
      rw [hsum, zero_mul]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  calc
    ∑ p1 : Qubit, ∑ p2 : Label B,
        (∑ q : Qubit × Label B,
          g (a, k) q * (x q.1 * star (y p1) * if q.2 = i ∧ p2 = j then (1 : ℂ) else 0)) *
        star (g (b, k) (p1, p2)) =
      ∑ p1 : Qubit, (∑ q1 : Qubit, g (a, k) (q1, i) * x q1) *
        (star (y p1) * star (g (b, k) (p1, j))) :=
      Finset.sum_congr rfl fun p1 _ => h1 p1
    _ = (∑ q1 : Qubit, g (a, k) (q1, i) * x q1) *
        star (∑ p1 : Qubit, g (b, k) (p1, j) * y p1) := by
      rw [← Finset.mul_sum, star_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p1 _
      rw [star_mul]

omit [Nonempty B] in
/-- Vanishing of `letterAGram` is equivalent to orthogonality of the bus-support subspaces. -/
theorem letterAGram_eq_zero_iff_subspace_orth (g : LocalGate B) (x y : Qubit → ℂ)
    (i j : Label B) :
    letterAGram g x y i j = 0 ↔
      ∀ v ∈ letterASubspace g x i, ∀ w ∈ letterASubspace g y j, busInner v w = 0 := by
  constructor
  · intro h v hv w hw
    have hgen (a b : Qubit) : busInner (letterACol g x i a) (letterACol g y j b) = 0 := by
      rw [← letterAGram_apply, h]
      rfl
    have hright (a : Qubit) : ∀ w ∈ letterASubspace g y j,
        busInner (letterACol g x i a) w = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro z hz
        rcases hz with rfl | rfl
        · exact hgen a 0
        · exact hgen a 1
      · exact busInner_zero_right _
      · intro z₁ z₂ _ _ h₁ h₂
        rw [busInner_add_right, h₁, h₂, add_zero]
      · intro c z _ hz
        rw [busInner_smul_right, hz, mul_zero]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro z hz
      rcases hz with rfl | rfl
      · exact hright 0 w hw
      · exact hright 1 w hw
    · exact busInner_zero_left _
    · intro z₁ z₂ _ _ h₁ h₂
      rw [busInner_add_left, h₁, h₂, add_zero]
    · intro c z _ hz
      rw [busInner_smul_left, hz, mul_zero]
  · intro h
    ext a b
    rw [letterAGram_apply, Matrix.zero_apply]
    have ha : letterACol g x i a ∈ letterASubspace g x i := by
      fin_cases a <;> exact Submodule.subset_span (by simp)
    have hb : letterACol g y j b ∈ letterASubspace g y j := by
      fin_cases b <;> exact Submodule.subset_span (by simp)
    exact h _ ha _ hb

private theorem unitary_pow_left_conj (U : QMat) (hU : Uᴴ * U = 1) (n : ℕ) :
    (U ^ n)ᴴ * U ^ n = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ k)ᴴ,
      ih, Matrix.one_mul, hU]

private theorem unitary_mul_ne_zero_of_ne_zero {M : QMat} (hM : M ≠ 0)
    (U V : QMat) (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) :
    U * M * V ≠ 0 := by
  intro h
  apply hM
  calc
    M = (Uᴴ * U) * M * (V * Vᴴ) := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    _ = Uᴴ * (U * M * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

private theorem unitary_mulVec_ne_zero {x : Qubit → ℂ} (hx : x ≠ 0)
    (U : QMat) (hU : Uᴴ * U = 1) : U *ᵥ x ≠ 0 := by
  intro h
  apply hx
  calc
    x = (Uᴴ * U) *ᵥ x := by rw [hU, Matrix.one_mulVec]
    _ = Uᴴ *ᵥ (U *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h, Matrix.mulVec_zero]

private theorem vecMulVec_ne_zero {x y : Qubit → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Matrix.vecMulVec x (star y) ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  intro h
  have hab : x a * star (y b) = 0 := congrFun (congrFun h a) b
  exact mul_ne_zero ha (star_ne_zero.mpr hb) hab

private theorem temporal_power_mem (ctx : QuantumContext B) (n : ℕ) :
    sharedTemporalOp ctx.LA ctx.LB ^ n ∈ ctx.G := by
  induction n with
  | zero =>
    simpa only [pow_zero] using ctx.hG_one
  | succ k ih =>
    rw [pow_succ]
    exact ctx.hG_mul _ ih _ ctx.hD_mem

private theorem clocked_matUnit_readout (ctx : QuantumContext B)
    (W : Gate B) (n : ℕ) (i j : Label B) :
    nativeMatterReadout (W * sharedTemporalOp ctx.LA ctx.LB ^ n) ctx.ω.matrix (matUnit i j) =
      nativeMatterReadout W (clockedMatter ctx i.1 j.1 n) (matUnit i j) := by
  have h1 :
      (W * sharedTemporalOp ctx.LA ctx.LB ^ n) * (ctx.ω.matrix ⊗ₖ matUnit i j) *
          (W * sharedTemporalOp ctx.LA ctx.LB ^ n)ᴴ =
        W * temporalInput ctx n (matUnit i j) * Wᴴ := by
    simp only [temporalInput, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change partialTraceRight _ = partialTraceRight _
  rw [h1, matUnit_eq_single, temporalInput_unit]

/-- **Law L1 (Alice, arbitrary clock power `n`, arbitrary `B`, arbitrary `H`):**
For every admitted Alice letter `g`, every `n : ℕ`, and every non-edge `(i, j)`,
cancelling the nonzero Bob spectator `LB(i.1)^n τ (LB(j.1)^n)ᴴ` forces
`letterAGram g (LA(i.1)^n u) (LA(j.1)^n u) i j = 0`. -/
theorem onePure_letterA_nonedge_gram_zero (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G)
    (n : ℕ) (i j : Label B) (hij : i ≠ j) (hzero : H j i = 0) :
    letterAGram g (ctx.LA i.1 ^ n *ᵥ u) (ctx.LA j.1 ^ n *ᵥ u) i j = 0 := by
  have hProbe : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    rw [matUnit_eq_single]
    exact offdiag_unit_kernel ctx H hKer i j hij hzero
  have hMem : localLiftA g * sharedTemporalOp ctx.LA ctx.LB ^ n ∈ ctx.G :=
    ctx.hG_mul _ hg _ (temporal_power_mem ctx n)
  have hAnn : nativeMatterReadout (localLiftA g * sharedTemporalOp ctx.LA ctx.LB ^ n)
      ctx.ω.matrix (matUnit i j) = 0 :=
    (ctx.hAnn _ hMem _ hProbe).1
  rw [clocked_matUnit_readout, clockedMatter_product ctx _ τ hω, siteA_product_readout] at hAnn
  have hSpec : ctx.LB i.1 ^ n * τ * (ctx.LB j.1 ^ n)ᴴ ≠ 0 := by
    apply unitary_mul_ne_zero_of_ne_zero hτne
    · exact unitary_pow_left_conj (ctx.LB i.1) (ctx.hLB_unit i.1).1 n
    · rw [Matrix.conjTranspose_conjTranspose]
      exact unitary_pow_left_conj (ctx.LB j.1) (ctx.hLB_unit j.1).1 n
  have hZero := eq_zero_of_kronecker_left hSpec hAnn
  have hRay : ctx.LA i.1 ^ n * Matrix.vecMulVec u (star u) * (ctx.LA j.1 ^ n)ᴴ =
      Matrix.vecMulVec (ctx.LA i.1 ^ n *ᵥ u) (star (ctx.LA j.1 ^ n *ᵥ u)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  simpa only [letterAGram, hRay] using hZero

/-- **Law L1 (Alice subspaces):** non-edge bus-support subspaces are orthogonal at every `n`. -/
theorem onePure_letterA_nonedge_subspace_orth (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G)
    (n : ℕ) (i j : Label B) (hij : i ≠ j) (hzero : H j i = 0) :
    ∀ v ∈ letterASubspace g (ctx.LA i.1 ^ n *ᵥ u) i,
      ∀ w ∈ letterASubspace g (ctx.LA j.1 ^ n *ᵥ u) j, busInner v w = 0 :=
  (letterAGram_eq_zero_iff_subspace_orth g _ _ i j).mp
    (onePure_letterA_nonedge_gram_zero ctx u τ hτne hω H hKer g hg n i j hij hzero)

/-- **Law L1 (Bob, arbitrary clock power `n`, arbitrary `B`, arbitrary `H`):**
Cancelling the nonzero Alice spectator `|LA(i.1)^n u⟩⟨LA(j.1)^n u|` forces
zero Bob active readout on every non-edge `(i, j)`. -/
theorem onePure_letterB_nonedge_readout_zero (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (h : LocalGate B) (hh : localLiftB h ∈ ctx.G)
    (n : ℕ) (i j : Label B) (hij : i ≠ j) (hzero : H j i = 0) :
    activeMatterReadout h (ctx.LB i.1 ^ n * τ * (ctx.LB j.1 ^ n)ᴴ) (matUnit i j) = 0 := by
  have hProbe : InQuantumShadowKernel ctx.ω.matrix ctx.T (matUnit i j) := by
    rw [matUnit_eq_single]
    exact offdiag_unit_kernel ctx H hKer i j hij hzero
  have hMem : localLiftB h * sharedTemporalOp ctx.LA ctx.LB ^ n ∈ ctx.G :=
    ctx.hG_mul _ hh _ (temporal_power_mem ctx n)
  have hAnn : nativeMatterReadout (localLiftB h * sharedTemporalOp ctx.LA ctx.LB ^ n)
      ctx.ω.matrix (matUnit i j) = 0 :=
    (ctx.hAnn _ hMem _ hProbe).1
  rw [clocked_matUnit_readout, clockedMatter_product ctx _ τ hω, siteB_product_readout] at hAnn
  have hRay : ctx.LA i.1 ^ n * Matrix.vecMulVec u (star u) * (ctx.LA j.1 ^ n)ᴴ =
      Matrix.vecMulVec (ctx.LA i.1 ^ n *ᵥ u) (star (ctx.LA j.1 ^ n *ᵥ u)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
  rw [hRay] at hAnn
  have hSpec : Matrix.vecMulVec (ctx.LA i.1 ^ n *ᵥ u) (star (ctx.LA j.1 ^ n *ᵥ u)) ≠ 0 :=
    vecMulVec_ne_zero
      (unitary_mulVec_ne_zero hu _ (unitary_pow_left_conj (ctx.LA i.1) (ctx.hLA_unit i.1).1 n))
      (unitary_mulVec_ne_zero hu _ (unitary_pow_left_conj (ctx.LA j.1) (ctx.hLA_unit j.1).1 n))
  exact eq_zero_of_kronecker_right hSpec hAnn

/-! ## §2. Law L2: Subspace dimension counting `≤ 2|B|` (uniform in `B`) -/

private theorem localLiftA_unitary_of_mem (ctx : QuantumContext B)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G) :
    gᴴ * g = 1 ∧ g * gᴴ = 1 := by
  obtain ⟨hL, hR⟩ := ctx.hG_unit _ hg
  have hAdj : (localLiftA g)ᴴ = localLiftA gᴴ := by
    ext ⟨a, k⟩ ⟨b, l⟩
    by_cases h : a.2 = b.2 <;>
      simp [localLiftA, agLayout, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        h, eq_comm]
  rw [hAdj, localLiftA_mul] at hL hR
  constructor
  · ext ⟨a, k⟩ ⟨b, l⟩
    have h := congrFun (congrFun hL ((a, 0), k)) ((b, 0), l)
    simpa [localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq] using h
  · ext ⟨a, k⟩ ⟨b, l⟩
    have h := congrFun (congrFun hR ((a, 0), k)) ((b, 0), l)
    simpa [localLiftA, agLayout, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq] using h

omit [Nonempty B] in
private theorem letterACol_inner_unitary (g : LocalGate B) (hgU : gᴴ * g = 1)
    (x y : Qubit → ℂ) (i j : Label B) :
    ∑ a : Qubit, busInner (letterACol g x i a) (letterACol g y j a) =
      if i = j then ∑ a : Qubit, x a * star (y a) else 0 := by
  have h1 :
      ∑ a : Qubit, busInner (letterACol g x i a) (letterACol g y j a) =
        ∑ p : Qubit × Label B,
          (∑ a1 : Qubit, g p (a1, i) * x a1) * star (∑ a2 : Qubit, g p (a2, j) * y a2) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rfl
  rw [h1]
  calc
    ∑ p : Qubit × Label B,
        (∑ a1 : Qubit, g p (a1, i) * x a1) * star (∑ a2 : Qubit, g p (a2, j) * y a2) =
      ∑ a1 : Qubit, ∑ a2 : Qubit,
        (∑ p : Qubit × Label B, star (g p (a2, j)) * g p (a1, i)) * (x a1 * star (y a2)) := by
          simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a1 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a2 _
          apply Finset.sum_congr rfl
          intro p _
          ring
    _ = ∑ a1 : Qubit, ∑ a2 : Qubit,
          (1 : LocalGate B) (a2, j) (a1, i) * (x a1 * star (y a2)) := by
          apply Finset.sum_congr rfl
          intro a1 _
          apply Finset.sum_congr rfl
          intro a2 _
          have hu := congrFun (congrFun hgU (a2, j)) (a1, i)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
            congrArg (· * (x a1 * star (y a2))) hu
    _ = if i = j then ∑ a : Qubit, x a * star (y a) else 0 := by
          by_cases hij : i = j
          · subst hij
            rw [if_pos rfl]
            apply Finset.sum_congr rfl
            intro a1 _
            rw [Finset.sum_eq_single a1]
            · simp
            · intro a2 _ ha2
              simp [ha2]
            · intro hm
              exact (hm (Finset.mem_univ a1)).elim
          · rw [if_neg hij]
            apply Finset.sum_eq_zero
            intro a1 _
            apply Finset.sum_eq_zero
            intro a2 _
            have hne : (a2, j) ≠ (a1, i) := fun h => hij (congrArg Prod.snd h).symm
            simp [hne]

omit [Nonempty B] in
/-- Every unitary Alice letter column on a nonzero ket has bus-support dimension
between `1` and `2`. -/
theorem letterASubspace_finrank_bounds (g : LocalGate B) (hgU : gᴴ * g = 1)
    (x : Qubit → ℂ) (hx : x ≠ 0) (i : Label B) :
    1 ≤ Module.finrank ℂ (letterASubspace g x i) ∧
      Module.finrank ℂ (letterASubspace g x i) ≤ 2 := by
  constructor
  · have hPos : ∃ a : Qubit, letterACol g x i a ≠ 0 := by
      by_contra! h0
      have hSum := letterACol_inner_unitary g hgU x x i i
      simp only [h0, busInner, Pi.zero_apply, zero_mul, Finset.sum_const_zero, if_true] at hSum
      have hre : (∑ a : Qubit, (x a * star (x a)).re) = 0 := by
        simpa [Complex.re_sum] using congrArg Complex.re hSum.symm
      have hnn : ∀ a ∈ (Finset.univ : Finset Qubit), 0 ≤ (x a * star (x a)).re := by
        intro a _
        change 0 ≤ (x a * starRingEnd ℂ (x a)).re
        rw [Complex.mul_conj]
        simpa using Complex.normSq_nonneg (x a)
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre
      apply hx
      funext a
      have ha := ha0 a (Finset.mem_univ a)
      change (x a * starRingEnd ℂ (x a)).re = 0 at ha
      rw [Complex.mul_conj] at ha
      exact Complex.normSq_eq_zero.mp (by simpa using ha)
    obtain ⟨a, ha⟩ := hPos
    have hmem : letterACol g x i a ∈ letterASubspace g x i := by
      fin_cases a <;> exact Submodule.subset_span (by simp)
    have hpos : 0 < Module.finrank ℂ (letterASubspace g x i) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨letterACol g x i a, hmem⟩, by
        intro hz
        exact ha (congrArg Subtype.val hz)⟩
    exact Nat.succ_le_of_lt hpos
  · have hle : Module.finrank ℂ (Submodule.span ℂ ({letterACol g x i 0, letterACol g x i 1} :
        Set (Label B → ℂ))) ≤
        ({letterACol g x i 0, letterACol g x i 1} : Set (Label B → ℂ)).toFinset.card :=
      finrank_span_le_card ({letterACol g x i 0, letterACol g x i 1} : Set (Label B → ℂ))
    have hsub : ({letterACol g x i 0, letterACol g x i 1} : Set (Label B → ℂ)).toFinset ⊆
        {letterACol g x i 0, letterACol g x i 1} := by
      intro v hv
      simpa using hv
    exact hle.trans ((Finset.card_le_card hsub).trans Finset.card_le_two)

omit [DecidableEq B] [Nonempty B] in
/-- A rank-1 bus-support subspace yields a pure product factorization `α ⊗ m`
with a unit bus vector `m`. -/
theorem letterACol_product_of_finrank_eq_one (g : LocalGate B) (x : Qubit → ℂ) (i : Label B)
    (h1 : Module.finrank ℂ (letterASubspace g x i) = 1) :
    ∃ (α : Qubit → ℂ) (m : Label B → ℂ),
      busInner m m = 1 ∧ m ∈ letterASubspace g x i ∧
      ∀ a k, letterACol g x i a k = α a * m k := by
  have hne : letterASubspace g x i ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at h1
    omega
  obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hInnerPos : 0 < (busInner v v).re := by
    have hnn : 0 ≤ (busInner v v).re := by
      rw [busInner, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      change 0 ≤ (v k * starRingEnd ℂ (v k)).re
      rw [Complex.mul_conj]
      simpa using Complex.normSq_nonneg (v k)
    have hne0 : (busInner v v).re ≠ 0 := by
      intro hre
      apply hvNe
      apply (busInner_self_eq_zero_iff v).mp
      apply Complex.ext
      · simpa using hre
      · rw [busInner, Complex.im_sum]
        simp only [Complex.zero_im]
        refine Finset.sum_eq_zero fun k _ => ?_
        change (v k * starRingEnd ℂ (v k)).im = 0
        rw [Complex.mul_conj]
        simp
    exact lt_of_le_of_ne hnn hne0.symm
  let r : ℝ := Real.sqrt (busInner v v).re
  have hrPos : 0 < r := Real.sqrt_pos.mpr hInnerPos
  have hrNe : (r : ℂ) ≠ 0 := by exact_mod_cast hrPos.ne'
  let m : Label B → ℂ := ((r : ℂ)⁻¹) • v
  have hmMem : m ∈ letterASubspace g x i := (letterASubspace g x i).smul_mem _ hvMem
  have hmNe : m ≠ 0 := smul_ne_zero (inv_ne_zero hrNe) hvNe
  have hmNorm : busInner m m = 1 := by
    have hvIm : (busInner v v).im = 0 := by
      rw [busInner, Complex.im_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      change (v k * starRingEnd ℂ (v k)).im = 0
      rw [Complex.mul_conj]
      simp
    have hvEq : busInner v v = ((busInner v v).re : ℂ) := Complex.ext rfl (by simp [hvIm])
    have hrSq : (r : ℂ) * (r : ℂ) = busInner v v := by
      rw [hvEq]
      exact_mod_cast Real.mul_self_sqrt hInnerPos.le
    calc
      busInner m m = ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) * busInner v v := by
        have hst : star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by
          simp [Complex.conj_ofReal]
        simp only [busInner, m, Pi.smul_apply, smul_eq_mul, star_mul, hst, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 1 := by
        rw [← hrSq]
        field_simp [hrNe]
  have hSpan : Submodule.span ℂ ({m} : Set (Label B → ℂ)) = letterASubspace g x i := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmMem)
    · rw [finrank_span_singleton hmNe, h1]
  have hEx : ∀ a : Qubit, ∃ c : ℂ, c • m = letterACol g x i a := by
    intro a
    have ha : letterACol g x i a ∈ Submodule.span ℂ ({m} : Set (Label B → ℂ)) := by
      rw [hSpan]
      fin_cases a <;> exact Submodule.subset_span (by simp)
    exact Submodule.mem_span_singleton.mp ha
  choose α hα using hEx
  refine ⟨α, m, hmNorm, hmMem, fun a k => ?_⟩
  simpa [Pi.smul_apply, smul_eq_mul] using (congrFun (hα a) k).symm

omit [DecidableEq B] [Nonempty B] in
private theorem orth_finset_sup_finrank {ι : Type*} [DecidableEq ι]
    (S : ι → Submodule ℂ (Label B → ℂ))
    (hOrth : ∀ r s, r ≠ s → ∀ v ∈ S r, ∀ w ∈ S s, busInner v w = 0)
    (t : Finset ι) :
    Module.finrank ℂ (t.sup S : Submodule ℂ (Label B → ℂ)) =
      ∑ r ∈ t, Module.finrank ℂ (S r) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hDisj : Disjoint (S a) (s.sup S) := by
      rw [Submodule.disjoint_def]
      intro v hva hvs
      have hPerp : ∀ u : Finset ι, (∀ r ∈ u, r ≠ a) → ∀ w ∈ u.sup S, busInner v w = 0 := by
        intro u
        induction u using Finset.induction_on with
        | empty =>
          intro _ w hw
          simp only [Finset.sup_empty, Submodule.mem_bot] at hw
          rw [hw, busInner_zero_right]
        | @insert b u' hb ihu =>
          intro hne w hw
          rw [Finset.sup_insert, Submodule.mem_sup] at hw
          rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
          rw [busInner_add_right,
            hOrth a b (hne b (Finset.mem_insert_self b u')).symm v hva w₁ hw₁,
            ihu (fun r hr => hne r (Finset.mem_insert_of_mem hr)) w₂ hw₂, add_zero]
      have hv0 : busInner v v = 0 :=
        hPerp s (fun r hr hEq => ha (hEq ▸ hr)) v hvs
      exact (busInner_self_eq_zero_iff v).mp hv0
    have hInf : (S a ⊓ s.sup S : Submodule ℂ (Label B → ℂ)) = ⊥ := hDisj.eq_bot
    have hAdd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (s.sup S)
    rw [hInf, finrank_bot, add_zero] at hAdd
    omega

omit [DecidableEq B] [Nonempty B] in
/-- Pairwise `busInner`-orthogonal submodules of `Label B → ℂ` have sum of
dimensions at most `Fintype.card (Label B) = 2 * Fintype.card B`. -/
theorem orth_submodules_finrank_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Submodule ℂ (Label B → ℂ))
    (hOrth : ∀ r s, r ≠ s → ∀ v ∈ S r, ∀ w ∈ S s, busInner v w = 0) :
    ∑ r : ι, Module.finrank ℂ (S r) ≤ Fintype.card (Label B) := by
  calc
    ∑ r : ι, Module.finrank ℂ (S r) =
        Module.finrank ℂ ((Finset.univ : Finset ι).sup S : Submodule ℂ (Label B → ℂ)) :=
      (orth_finset_sup_finrank S hOrth Finset.univ).symm
    _ ≤ Module.finrank ℂ (Label B → ℂ) := Submodule.finrank_le _
    _ = Fintype.card (Label B) := Module.finrank_pi ℂ

/-- **Law L2 (Subspace dimension counting `≤ 2|B|`, uniform across every finite nonempty `B`):**
For any single-edge `H` on `{i₀, j₀}` and any admitted Alice letter `g`, the pairwise
orthogonal bus-support subspaces `{S_i : i ∉ {i₀, j₀}}` together with `S_{i₀} ⊔ S_{j₀}`
satisfy `∑_{i ∉ e} dim S_i + dim(S_{i₀} ⊔ S_{j₀}) ≤ 2|B|`, yielding the exact 2-case dichotomy:
either every off-edge label has `dim S_i = 1` (pure product) and `dim(S_{i₀} ⊔ S_{j₀}) ≤ 2`,
or `dim(S_{i₀} ⊔ S_{j₀}) = 1` (shared edge ray). -/
theorem onePure_letterA_single_edge_counting_dichotomy (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hEdgeNe : i₀ ≠ j₀)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G) :
    ((∀ i, i ≠ i₀ → i ≠ j₀ → Module.finrank ℂ (letterASubspace g u i) = 1) ∧
        Module.finrank ℂ
          (letterASubspace g u i₀ ⊔ letterASubspace g u j₀ : Submodule ℂ (Label B → ℂ)) ≤ 2) ∨
      Module.finrank ℂ
        (letterASubspace g u i₀ ⊔ letterASubspace g u j₀ : Submodule ℂ (Label B → ℂ)) = 1 := by
  have hgU : gᴴ * g = 1 := (localLiftA_unitary_of_mem ctx g hg).1
  have hNonEdge (i j : Label B) (hij : i ≠ j)
      (hnot : ¬ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))) :
      ∀ v ∈ letterASubspace g u i, ∀ w ∈ letterASubspace g u j, busInner v w = 0 := by
    have hzero : H j i = 0 := by
      by_contra hnz
      exact hnot (hSingle i j hij hnz)
    simpa only [pow_zero, Matrix.one_mulVec] using
      onePure_letterA_nonedge_subspace_orth ctx u τ hτne hω H hKer g hg 0 i j hij hzero
  let Off := {i : Label B // i ≠ i₀ ∧ i ≠ j₀}
  let S : Option Off → Submodule ℂ (Label B → ℂ)
    | none => letterASubspace g u i₀ ⊔ letterASubspace g u j₀
    | some x => letterASubspace g u x.1
  have hOrth : ∀ r s, r ≠ s → ∀ v ∈ S r, ∀ w ∈ S s, busInner v w = 0 := by
    intro r s hrs v hv w hw
    cases r with
    | none =>
      cases s with
      | none => exact (hrs rfl).elim
      | some y =>
        rw [Submodule.mem_sup] at hv
        rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        have h1 : busInner v₁ w = 0 := hNonEdge i₀ y.1 y.2.1.symm
          (by intro h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact y.2.2 h2; exact hEdgeNe h1)
          v₁ hv₁ w hw
        have h2 : busInner v₂ w = 0 := hNonEdge j₀ y.1 y.2.2.symm
          (by intro h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩; exact hEdgeNe h1.symm; exact y.2.1 h2)
          v₂ hv₂ w hw
        rw [busInner_add_left, h1, h2, add_zero]
    | some x =>
      cases s with
      | none =>
        rw [Submodule.mem_sup] at hw
        rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        have h1 : busInner v w₁ = 0 := hNonEdge x.1 i₀ x.2.1
          (by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact x.2.1 h1; exact x.2.2 h1)
          v hv w₁ hw₁
        have h2 : busInner v w₂ = 0 := hNonEdge x.1 j₀ x.2.2
          (by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact x.2.1 h1; exact x.2.2 h1)
          v hv w₂ hw₂
        rw [busInner_add_right, h1, h2, add_zero]
      | some y =>
        have hxy : x.1 ≠ y.1 := fun h => hrs (congrArg some (Subtype.ext h))
        exact hNonEdge x.1 y.1 hxy
          (by intro h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exact x.2.1 h1; exact x.2.2 h1)
          v hv w hw
  have hSumLe : ∑ r : Option Off, Module.finrank ℂ (S r) ≤ Fintype.card (Label B) :=
    orth_submodules_finrank_sum_le S hOrth
  rw [Fintype.sum_option] at hSumLe
  have hCardOff : Fintype.card Off + 2 = Fintype.card (Label B) := by
    have h1 : Fintype.card Off = (Finset.univ.filter (fun i : Label B => i ≠ i₀ ∧ i ≠ j₀)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun i : Label B => i ≠ i₀ ∧ i ≠ j₀) =
        (Finset.univ : Finset (Label B)) \ {i₀, j₀} := by
      ext i
      simp
    rw [h1, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_pair hEdgeNe]
    have hle2 : 2 ≤ Fintype.card (Label B) := by
      calc
        2 = ({i₀, j₀} : Finset (Label B)).card := (Finset.card_pair hEdgeNe).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card (Label B) := Finset.card_univ
    omega
  have hGe1 : ∀ x : Off, 1 ≤ Module.finrank ℂ (S (some x)) := fun x =>
    (letterASubspace_finrank_bounds g hgU u hu x.1).1
  have hEdgeGe1 : 1 ≤ Module.finrank ℂ (S none) := by
    have h1 := (letterASubspace_finrank_bounds g hgU u hu i₀).1
    exact h1.trans (Submodule.finrank_mono le_sup_left)
  have hSumOffGe : Fintype.card Off ≤ ∑ x : Off, Module.finrank ℂ (S (some x)) := by
    calc
      Fintype.card Off = ∑ _x : Off, (1 : ℕ) := by simp
      _ ≤ ∑ x : Off, Module.finrank ℂ (S (some x)) := Finset.sum_le_sum fun x _ => hGe1 x
  by_cases hCase2 : Module.finrank ℂ (S none) = 1
  · exact Or.inr hCase2
  · left
    have hEdgeGe2 : 2 ≤ Module.finrank ℂ (S none) := by omega
    have hEdgeLe2 : Module.finrank ℂ (S none) ≤ 2 := by omega
    have hSumOffEq : ∑ x : Off, Module.finrank ℂ (S (some x)) = Fintype.card Off := by omega
    refine ⟨?_, hEdgeLe2⟩
    intro i hi₀ hj₀
    let x : Off := ⟨i, hi₀, hj₀⟩
    have hEq1 : ∀ y ∈ (Finset.univ : Finset Off), Module.finrank ℂ (S (some y)) = 1 := by
      by_contra hNot
      push_neg at hNot
      obtain ⟨y, _, hyNe⟩ := hNot
      have hyGe2 : 2 ≤ Module.finrank ℂ (S (some y)) := by
        have := hGe1 y; omega
      have hStrict : Fintype.card Off < ∑ z : Off, Module.finrank ℂ (S (some z)) := by
        calc
          Fintype.card Off = ∑ _z : Off, (1 : ℕ) := by simp
          _ < ∑ z : Off, Module.finrank ℂ (S (some z)) :=
            Finset.sum_lt_sum (fun z _ => hGe1 z) ⟨y, Finset.mem_univ y, by omega⟩
      omega
    exact hEq1 x (Finset.mem_univ x)

/-! ## §3. Law L3 (Edge Hermiticity, Case-2 Kill, One-Sided Collapse) & Law L3-Cross -/

/-- Single-edge antisymmetric probe `H_{j₀ i₀} E_{j₀ i₀} - H_{i₀ j₀} E_{i₀ j₀}`.
Lies in `InQuantumShadowKernel` for every individual pair `(i₀, j₀)` (`i₀ ≠ j₀`)
of ANY (possibly multi-edge) `H`. -/
def singleEdgeAntisymProbe (H : BusMat B) (i₀ j₀ : Label B) : BusMat B :=
  H j₀ i₀ • matUnit j₀ i₀ - H i₀ j₀ • matUnit i₀ j₀

omit [Nonempty B] in
private theorem trace_mul_matUnit' (A : BusMat B) (i j : Label B) :
    (A * matUnit i j).trace = A j i := by
  rw [matUnit_eq_single, Matrix.trace_mul_single]
  simp

/-- The single-edge antisymmetric probe always belongs to the strict shadow kernel. -/
theorem singleEdgeAntisymProbe_mem_kernel (ctx : QuantumContext B)
    (H : BusMat B)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hNe : i₀ ≠ j₀) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (singleEdgeAntisymProbe H i₀ j₀) := by
  apply (hKer _).mpr
  constructor
  · intro k
    have h1 : matUnit j₀ i₀ k k = 0 := by
      by_cases h : k = j₀
      · subst h
        simp [matUnit, hNe.symm]
      · simp [matUnit, h]
    have h2 : matUnit i₀ j₀ k k = 0 := by
      by_cases h : k = i₀
      · subst h
        simp [matUnit, hNe]
      · simp [matUnit, h]
    simp [singleEdgeAntisymProbe, h1, h2]
  · simp only [singleEdgeAntisymProbe, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, trace_mul_matUnit']
    ring

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem kronecker_sub_right (Ω : Matter) (X Y : BusMat B) :
    Ω ⊗ₖ (X - Y) = Ω ⊗ₖ X - Ω ⊗ₖ Y := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

private theorem sub_kronecker_left (A C D : QMat) :
    (A - C) ⊗ₖ D = A ⊗ₖ D - C ⊗ₖ D := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply]
  ring

omit [DecidableEq B] [Nonempty B] in
private theorem nativeMatterReadout_sub (W : Gate B) (Ω : Matter) (X Y : BusMat B) :
    nativeMatterReadout W Ω (X - Y) =
      nativeMatterReadout W Ω X - nativeMatterReadout W Ω Y := by
  ext p q
  simp only [nativeMatterReadout, partialTraceRight, kronecker_sub_right, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.sub_apply, Finset.sum_sub_distrib]

omit [DecidableEq B] [Nonempty B] in
private theorem nativeMatterReadout_smul (W : Gate B) (Ω : Matter) (c : ℂ) (X : BusMat B) :
    nativeMatterReadout W Ω (c • X) = c • nativeMatterReadout W Ω X := by
  ext p q
  simp only [nativeMatterReadout, partialTraceRight, Matrix.kronecker_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

omit [DecidableEq B] [Nonempty B] in
private theorem nativeMatterReadout_conjTranspose (W : Gate B) (Ω : Matter) (hΩ : Ωᴴ = Ω)
    (X : BusMat B) :
    (nativeMatterReadout W Ω X)ᴴ = nativeMatterReadout W Ω Xᴴ := by
  ext p q
  simp only [nativeMatterReadout, partialTraceRight, Matrix.conjTranspose_apply, star_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hM : (W * (Ω ⊗ₖ X) * Wᴴ)ᴴ = W * (Ω ⊗ₖ Xᴴ) * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_kronecker, hΩ, Matrix.mul_assoc]
  exact congrFun (congrFun hM (p, k)) (q, k)

omit [Fintype B] [Nonempty B] in
private theorem matUnit_conjTranspose (i j : Label B) :
    (matUnit i j)ᴴ = matUnit j i := by
  ext p q
  by_cases h : p = j ∧ q = i
  · rcases h with ⟨rfl, rfl⟩
    simp [matUnit, Matrix.conjTranspose_apply]
  · simp [matUnit, Matrix.conjTranspose_apply, h, and_comm]

/-- **Law L3 (Edge Hermiticity, uniform in `B`, arbitrary multi-edge Hermitian `H`):**
For every `W ∈ ctx.G` and every distinct pair `(i₀, j₀)`, the weighted edge readout
`H i₀ j₀ • nativeMatterReadout W ctx.ω.matrix (matUnit i₀ j₀)` is Hermitian. -/
theorem onePure_edge_readout_hermitian (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (i₀ j₀ : Label B) (hNe : i₀ ≠ j₀) :
    (H i₀ j₀ • nativeMatterReadout W ctx.ω.matrix (matUnit i₀ j₀))ᴴ =
      H i₀ j₀ • nativeMatterReadout W ctx.ω.matrix (matUnit i₀ j₀) := by
  have hAnn := (ctx.hAnn W hW _ (singleEdgeAntisymProbe_mem_kernel ctx H hKer i₀ j₀ hNe)).1
  change nativeMatterReadout W ctx.ω.matrix (singleEdgeAntisymProbe H i₀ j₀) = 0 at hAnn
  rw [singleEdgeAntisymProbe, nativeMatterReadout_sub, nativeMatterReadout_smul,
    nativeMatterReadout_smul, sub_eq_zero] at hAnn
  rw [Matrix.conjTranspose_smul, nativeMatterReadout_conjTranspose W ctx.ω.matrix
    ctx.ω.positive.isHermitian.eq, matUnit_conjTranspose]
  have hHji : star (H i₀ j₀) = H j₀ i₀ := by
    have h := congrFun (congrFun hH.eq j₀) i₀
    simpa [Matrix.conjTranspose_apply] using h
  rw [hHji, hAnn]

/-- **Law L3 (Normalized phase readout Hermiticity, Module #80):**
For every Hermitian `H ≠ 0` and every `W ∈ ctx.G`, the normalized phase readout
`Y^W := nativeMatterReadout W ctx.ω.matrix ((H * Hᴴ).trace⁻¹ • Hᴴ)` is Hermitian. -/
theorem onePure_phase_readout_hermitian (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (W : Gate B) :
    (nativeMatterReadout W ctx.ω.matrix ((H * Hᴴ).trace⁻¹ • Hᴴ))ᴴ =
      nativeMatterReadout W ctx.ω.matrix ((H * Hᴴ).trace⁻¹ • Hᴴ) := by
  have hTrReal : star (H * Hᴴ).trace = (H * Hᴴ).trace := by
    have h1 : (H * Hᴴ)ᴴ = H * Hᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.trace_conjTranspose, h1]
  rw [nativeMatterReadout_smul, Matrix.conjTranspose_smul, star_inv₀, hTrReal,
    nativeMatterReadout_conjTranspose W ctx.ω.matrix ctx.ω.positive.isHermitian.eq,
    Matrix.conjTranspose_conjTranspose, hH.eq]

private theorem qubit_vec_inner_self_ne_zero {v : Qubit → ℂ} (hv : v ≠ 0) :
    ∑ a : Qubit, star (v a) * v a ≠ 0 := by
  intro h
  have hre : (∑ a : Qubit, (star (v a) * v a).re) = 0 := by
    simpa [Complex.re_sum] using congrArg Complex.re h
  have hnn : ∀ a ∈ (Finset.univ : Finset Qubit), 0 ≤ (star (v a) * v a).re := by
    intro a _
    change 0 ≤ (starRingEnd ℂ (v a) * v a).re
    rw [mul_comm, Complex.mul_conj]
    simpa using Complex.normSq_nonneg (v a)
  have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre
  apply hv
  funext a
  have ha := ha0 a (Finset.mem_univ a)
  change (starRingEnd ℂ (v a) * v a).re = 0 at ha
  rw [mul_comm, Complex.mul_conj] at ha
  exact Complex.normSq_eq_zero.mp (by simpa using ha)

private theorem herm_rank1_orth_zero {c : ℂ} (hc : c ≠ 0) (α β : Qubit → ℂ)
    (hα : α ≠ 0) (hOrth : ∑ a : Qubit, α a * star (β a) = 0)
    (hHerm : (c • Matrix.vecMulVec α (star β))ᴴ = c • Matrix.vecMulVec α (star β)) :
    β = 0 := by
  have hVec : (c • Matrix.vecMulVec α (star β)) *ᵥ β =
      (c • Matrix.vecMulVec α (star β))ᴴ *ᵥ β := by
    rw [hHerm]
  have hL : (c • Matrix.vecMulVec α (star β)) *ᵥ β =
      (c * ∑ a : Qubit, star (β a) * β a) • α := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hR : (c • Matrix.vecMulVec α (star β))ᴴ *ᵥ β = 0 := by
    funext p
    have h0 : ∑ a : Qubit, star (α a) * β a = 0 := by
      have hs := congrArg star hOrth
      simp only [star_sum, star_mul, star_star, star_zero] at hs
      simpa only [mul_comm] using hs
    have hsum :
        ((c • Matrix.vecMulVec α (star β))ᴴ *ᵥ β) p =
          (star c * β p) * ∑ a : Qubit, star (α a) * β a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, star_mul, star_star, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hsum, h0, mul_zero]
    rfl
  rw [hL, hR] at hVec
  have hScal : c * ∑ a : Qubit, star (β a) * β a = 0 := by
    by_contra hnz
    exact hα ((smul_eq_zero.mp hVec).resolve_left hnz)
  have hNorm : ∑ a : Qubit, star (β a) * β a = 0 := (mul_eq_zero.mp hScal).resolve_left hc
  by_contra hβ
  exact qubit_vec_inner_self_ne_zero hβ hNorm

/-- **L3 One-Sided Product Collapse (uniform in `B`, arbitrary multi-edge Hermitian `H`):**
If an edge endpoint `i₀` has `finrank (letterASubspace g u i₀) = 1`, then L3 Hermiticity
and unitarity force `letterAGram g u u i₀ j₀ = 0` (`S_{i₀} ⊥ S_{j₀}`). -/
theorem onePure_letterA_edge_orth_of_one_sided_product (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτHerm : τ.IsHermitian) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G)
    (i₀ j₀ : Label B) (hNe : i₀ ≠ j₀) (hEdge : H i₀ j₀ ≠ 0)
    (hDim1 : Module.finrank ℂ (letterASubspace g u i₀) = 1) :
    letterAGram g u u i₀ j₀ = 0 := by
  have hgU : gᴴ * g = 1 := (localLiftA_unitary_of_mem ctx g hg).1
  obtain ⟨α, m, hmNorm, _, hαm⟩ := letterACol_product_of_finrank_eq_one g u i₀ hDim1
  have hαNe : α ≠ 0 := by
    intro h0
    have h1 := (letterASubspace_finrank_bounds g hgU u hu i₀).1
    have hcol0 : ∀ a, letterACol g u i₀ a = 0 := by
      intro a
      funext k
      simp [hαm a k, h0]
    have hbot : letterASubspace g u i₀ = ⊥ := by
      rw [letterASubspace, hcol0 0, hcol0 1]
      simp
    rw [hbot, finrank_bot] at h1
    omega
  let β : Qubit → ℂ := fun b => busInner (letterACol g u j₀ b) m
  have hGram : letterAGram g u u i₀ j₀ = Matrix.vecMulVec α (star β) := by
    ext a b
    rw [letterAGram_apply, Matrix.vecMulVec_apply]
    have hrow : letterACol g u i₀ a = α a • m := by
      funext k
      simp [hαm a k]
    rw [hrow, busInner_smul_left, ← busInner_conj_symm]
    rfl
  have hOrth : ∑ a : Qubit, α a * star (β a) = 0 := by
    have hu0 := letterACol_inner_unitary g hgU u u i₀ j₀
    rw [if_neg hNe] at hu0
    rw [← hu0]
    apply Finset.sum_congr rfl
    intro a _
    have hrow : letterACol g u i₀ a = α a • m := by
      funext k
      simp [hαm a k]
    rw [hrow, busInner_smul_left, ← busInner_conj_symm]
  have hL3 := onePure_edge_readout_hermitian ctx H hH hKer (localLiftA g) hg i₀ j₀ hNe
  rw [hω, siteA_product_readout] at hL3
  change (H i₀ j₀ • (letterAGram g u u i₀ j₀ ⊗ₖ τ))ᴴ =
    H i₀ j₀ • (letterAGram g u u i₀ j₀ ⊗ₖ τ) at hL3
  rw [← Matrix.smul_kronecker, Matrix.conjTranspose_kronecker, hτHerm.eq] at hL3
  have hSub : ((H i₀ j₀ • letterAGram g u u i₀ j₀)ᴴ - H i₀ j₀ • letterAGram g u u i₀ j₀) ⊗ₖ τ = 0 := by
    rw [sub_kronecker_left, hL3, sub_self]
  have hHermA : (H i₀ j₀ • Matrix.vecMulVec α (star β))ᴴ =
      H i₀ j₀ • Matrix.vecMulVec α (star β) := by
    rw [← hGram]
    exact sub_eq_zero.mp (eq_zero_of_kronecker_left hτne hSub)
  have hβ0 : β = 0 := herm_rank1_orth_zero hEdge α β hαNe hOrth hHermA
  rw [hGram, hβ0]
  ext a b
  simp [Matrix.vecMulVec_apply]

/-- **Unconditional Kill of L2-Case 2 (uniform across every finite nonempty `B`):**
No admitted Alice letter `g` can collapse both endpoints of an edge `H i₀ j₀ ≠ 0`
into a single 1-dimensional bus ray `finrank (S_{i₀} ⊔ S_{j₀}) = 1`. -/
theorem onePure_letterA_case2_false (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτHerm : τ.IsHermitian) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G)
    (i₀ j₀ : Label B) (hNe : i₀ ≠ j₀) (hEdge : H i₀ j₀ ≠ 0)
    (hCase2 : Module.finrank ℂ
      (letterASubspace g u i₀ ⊔ letterASubspace g u j₀ : Submodule ℂ (Label B → ℂ)) = 1) :
    False := by
  have hgU : gᴴ * g = 1 := (localLiftA_unitary_of_mem ctx g hg).1
  have h1i : Module.finrank ℂ (letterASubspace g u i₀) = 1 := by
    have hge := (letterASubspace_finrank_bounds g hgU u hu i₀).1
    have hle : Module.finrank ℂ (letterASubspace g u i₀) ≤ 1 := by
      rw [← hCase2]
      exact Submodule.finrank_mono le_sup_left
    omega
  have hEq : letterASubspace g u i₀ =
      (letterASubspace g u i₀ ⊔ letterASubspace g u j₀ : Submodule ℂ (Label B → ℂ)) :=
    Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
  have hSub : letterASubspace g u j₀ ≤ letterASubspace g u i₀ := by
    rw [hEq]
    exact le_sup_right
  have hOrth := (letterAGram_eq_zero_iff_subspace_orth g u u i₀ j₀).mp
    (onePure_letterA_edge_orth_of_one_sided_product ctx u hu τ hτHerm hτne hω H hH hKer g hg
      i₀ j₀ hNe hEdge h1i)
  have hjPos := (letterASubspace_finrank_bounds g hgU u hu j₀).1
  have hjNe : letterASubspace g u j₀ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hjPos
    omega
  obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hjNe
  exact hvNe ((busInner_self_eq_zero_iff v).mp (hOrth v (hSub hvMem) v hvMem))

/-- **Combined L1 + L2 + L3 Structure Theorem (uniform across every finite nonempty `B`):**
Under any single-edge Hermitian `H` with `H i₀ j₀ ≠ 0`, EVERY admitted Alice letter `g`
has pure-product form (`finrank = 1`) on EVERY off-edge label `i ∉ {i₀, j₀}`, and
exact rank `2` on the edge span `S_{i₀} ⊔ S_{j₀}`. -/
theorem onePure_letterA_single_edge_offedge_product (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτHerm : τ.IsHermitian) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hEdgeNe : i₀ ≠ j₀) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G) :
    (∀ i, i ≠ i₀ → i ≠ j₀ → Module.finrank ℂ (letterASubspace g u i) = 1) ∧
      Module.finrank ℂ
        (letterASubspace g u i₀ ⊔ letterASubspace g u j₀ : Submodule ℂ (Label B → ℂ)) = 2 := by
  have hgU : gᴴ * g = 1 := (localLiftA_unitary_of_mem ctx g hg).1
  have hDich := onePure_letterA_single_edge_counting_dichotomy ctx u hu τ hτne hω H hKer
    i₀ j₀ hEdgeNe hSingle g hg
  have hNotCase2 : Module.finrank ℂ
      (letterASubspace g u i₀ ⊔ letterASubspace g u j₀ : Submodule ℂ (Label B → ℂ)) ≠ 1 :=
    fun h1 => onePure_letterA_case2_false ctx u hu τ hτHerm hτne hω H hH hKer g hg
      i₀ j₀ hEdgeNe hEdge h1
  rcases hDich with ⟨hOff, hLe2⟩ | h1
  · have hGe1 : 1 ≤ Module.finrank ℂ
        (letterASubspace g u i₀ ⊔ letterASubspace g u j₀ : Submodule ℂ (Label B → ℂ)) :=
      (letterASubspace_finrank_bounds g hgU u hu i₀).1.trans (Submodule.finrank_mono le_sup_left)
    exact ⟨hOff, by omega⟩
  · exact (hNotCase2 h1).elim

/-- **Alice Cross-Clock Linear Independence (from `onePure_clock_same_ray_false`):**
The cross-order Alice spectator `A₁ = |LA(0) u⟩⟨LA(1) u|` and `A₁ᴴ` are linearly independent. -/
theorem onePure_alice_cross_clock_linIndep (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ) :
    LinearIndependent ℂ
      ![Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u)),
        (Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u)))ᴴ] := by
  let v₀ := ctx.LA 0 *ᵥ u
  let v₁ := ctx.LA 1 *ᵥ u
  have hv₀ : v₀ ≠ 0 := unitary_mulVec_ne_zero hu (ctx.LA 0) (ctx.hLA_unit 0).1
  have hv₁ : v₁ ≠ 0 := unitary_mulVec_ne_zero hu (ctx.LA 1) (ctx.hLA_unit 1).1
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  change c 0 • Matrix.vecMulVec v₀ (star v₁) + c 1 • (Matrix.vecMulVec v₀ (star v₁))ᴴ = 0 at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have hEq := congrArg (fun M : QMat => M *ᵥ v₁) hc
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec] at hEq
    have hL : Matrix.vecMulVec v₀ (star v₁) *ᵥ v₁ = (∑ a : Qubit, star (v₁ a) * v₁ a) • v₀ := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have hR : (Matrix.vecMulVec v₀ (star v₁))ᴴ *ᵥ v₁ = (∑ a : Qubit, star (v₀ a) * v₁ a) • v₁ := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul, star_star, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hL, hR, smul_smul, smul_smul] at hEq
    have hNorm : ∑ a : Qubit, star (v₁ a) * v₁ a ≠ 0 := qubit_vec_inner_self_ne_zero hv₁
    have hDen : c 0 * ∑ a : Qubit, star (v₁ a) * v₁ a ≠ 0 := mul_ne_zero h0 hNorm
    have hSame : v₀ = (-(c 1 * ∑ a : Qubit, star (v₀ a) * v₁ a) /
        (c 0 * ∑ a : Qubit, star (v₁ a) * v₁ a)) • v₁ := by
      have h1 : (c 0 * ∑ a : Qubit, star (v₁ a) * v₁ a) • v₀ =
          (-(c 1 * ∑ a : Qubit, star (v₀ a) * v₁ a)) • v₁ := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hEq
      calc
        v₀ = (c 0 * ∑ a : Qubit, star (v₁ a) * v₁ a)⁻¹ •
              ((c 0 * ∑ a : Qubit, star (v₁ a) * v₁ a) • v₀) := by
          rw [smul_smul, inv_mul_cancel₀ hDen, one_smul]
        _ = _ := by
          rw [h1, smul_smul, div_eq_inv_mul]
    exact onePure_clock_same_ray_false ctx u τ hτ hω _ hSame
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hc
    have hA1H : (Matrix.vecMulVec v₀ (star v₁))ᴴ ≠ 0 := by
      intro hz
      have := congrArg Matrix.conjTranspose hz
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
      exact vecMulVec_ne_zero hv₀ hv₁ this
    exact (smul_eq_zero.mp hc).resolve_right hA1H
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

private theorem unitary_dotProduct_preserved (R : QMat) (hRU : Rᴴ * R = 1) (x y : Qubit → ℂ) :
    dotProduct (star (R *ᵥ x)) (R *ᵥ y) = dotProduct (star x) y := by
  calc
    dotProduct (star (R *ᵥ x)) (R *ᵥ y) =
        ∑ p : Qubit, ∑ q : Qubit, (∑ r : Qubit, star (R r p) * R r q) * (star (x p) * y q) := by
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul]
      ring
    _ = ∑ p : Qubit, ∑ q : Qubit, (1 : QMat) p q * (star (x p) * y q) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      have h := congrFun (congrFun hRU p) q
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg (· * (star (x p) * y q)) h
    _ = dotProduct (star x) y := by
      simp only [dotProduct, Pi.star_apply]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hq
        simp [hq.symm]
      · intro hm
        exact (hm (Finset.mem_univ p)).elim

private theorem trace_mul_conjTranspose_self_ne_zero_of_ne_zero {M : QMat} (hM : M ≠ 0) :
    (M * Mᴴ).trace ≠ 0 :=
  fun h => hM (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp h)

/-- **Bob Cross-Clock Linear Independence (from `ctx.hTO_not_same_ray_B` + `ctx.hTO_not_prop.2`):**
For any nonzero PSD `τ` in `ω = |u⟩⟨u| ⊗ τ`, the cross-order Bob spectator
`B₁ = LB(0) τ LB(1)ᴴ` and `B₁ᴴ` are linearly independent over `ℂ`. -/
theorem onePure_bob_cross_clock_linIndep (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ) :
    LinearIndependent ℂ
      ![ctx.LB 0 * τ * (ctx.LB 1)ᴴ, (ctx.LB 0 * τ * (ctx.LB 1)ᴴ)ᴴ] := by
  let B₁ := ctx.LB 0 * τ * (ctx.LB 1)ᴴ
  have hB₁ne : B₁ ≠ 0 := by
    apply unitary_mul_ne_zero_of_ne_zero hτne (ctx.LB 0) (ctx.LB 1)ᴴ (ctx.hLB_unit 0).1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (ctx.hLB_unit 1).1
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  change c 0 • B₁ + c 1 • B₁ᴴ = 0 at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    let lam : ℂ := -(c 0 / c 1)
    have hEq : B₁ᴴ = lam • B₁ := by
      have hsub : c 1 • B₁ᴴ = (-c 0) • B₁ := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hc
      calc
        B₁ᴴ = (c 1)⁻¹ • (c 1 • B₁ᴴ) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
        _ = ((c 1)⁻¹ * (-c 0)) • B₁ := by rw [hsub, smul_smul]
        _ = lam • B₁ := by
          dsimp only [lam]
          congr 1
          ring
    have hB1Sq : B₁ * B₁ᴴ = ctx.LB 0 * (τ * τ) * (ctx.LB 0)ᴴ := by
      dsimp only [B₁]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hτ.isHermitian.eq]
      calc
        ctx.LB 0 * τ * (ctx.LB 1)ᴴ * (ctx.LB 1 * (τ * (ctx.LB 0)ᴴ)) =
            ctx.LB 0 * τ * ((ctx.LB 1)ᴴ * ctx.LB 1) * τ * (ctx.LB 0)ᴴ := by
          simp only [Matrix.mul_assoc]
        _ = ctx.LB 0 * (τ * τ) * (ctx.LB 0)ᴴ := by
          rw [(ctx.hLB_unit 1).1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    have hB1HSq : B₁ᴴ * B₁ = ctx.LB 1 * (τ * τ) * (ctx.LB 1)ᴴ := by
      dsimp only [B₁]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hτ.isHermitian.eq]
      calc
        ctx.LB 1 * (τ * (ctx.LB 0)ᴴ) * (ctx.LB 0 * τ * (ctx.LB 1)ᴴ) =
            ctx.LB 1 * τ * ((ctx.LB 0)ᴴ * ctx.LB 0) * τ * (ctx.LB 1)ᴴ := by
          simp only [Matrix.mul_assoc]
        _ = ctx.LB 1 * (τ * τ) * (ctx.LB 1)ᴴ := by
          rw [(ctx.hLB_unit 0).1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    have hNormEq : B₁ᴴ * B₁ = (lam * star lam) • (B₁ * B₁ᴴ) := by
      calc
        B₁ᴴ * B₁ = B₁ᴴ * (B₁ᴴ)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
        _ = (lam • B₁) * (lam • B₁)ᴴ := by rw [hEq]
        _ = (lam * star lam) • (B₁ * B₁ᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hTrEq : (τ * τ).trace = (lam * star lam) * (τ * τ).trace := by
      have ht := congrArg Matrix.trace hNormEq
      rw [hB1HSq, hB1Sq, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_mul_cycle, (ctx.hLB_unit 1).1, Matrix.one_mul,
        Matrix.trace_mul_cycle, (ctx.hLB_unit 0).1, Matrix.one_mul] at ht
      exact ht
    have hTrSqNe : (τ * τ).trace ≠ 0 := by
      have h := trace_mul_conjTranspose_self_ne_zero_of_ne_zero hτne
      rwa [hτ.isHermitian.eq] at h
    have hLam1 : lam * star lam = 1 :=
      mul_right_cancel₀ hTrSqNe (by rw [one_mul, ← hTrEq])
    rw [hLam1, one_smul, hB1HSq, hB1Sq] at hNormEq
    -- Define `R = (LB 1)ᴴ * LB 0`; unitary and nonscalar by `ctx.hTO_not_prop.2`
    let R : QMat := (ctx.LB 1)ᴴ * ctx.LB 0
    have hRU : Rᴴ * R = 1 := by
      dsimp only [R]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc (ctx.LB 0)ᴴ, ← Matrix.mul_assoc (ctx.LB 1),
        (ctx.hLB_unit 1).2, Matrix.one_mul, (ctx.hLB_unit 0).1]
    have hRNon : ∀ s : ℂ, R ≠ s • (1 : QMat) := by
      intro s hs
      apply ctx.hTO_not_prop.2 s
      have he := congrArg (fun V : QMat => ctx.LB 1 * V) hs
      dsimp only [R] at he
      rwa [← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul, Matrix.mul_smul,
        Matrix.mul_one] at he
    have hCommSq : (τ * τ) * R = R * (τ * τ) := by
      have h := congrArg (fun M : QMat => (ctx.LB 1)ᴴ * M * ctx.LB 0) hNormEq
      dsimp only [R]
      calc
        τ * τ * ((ctx.LB 1)ᴴ * ctx.LB 0) =
            ((ctx.LB 1)ᴴ * ctx.LB 1) * (τ * τ) * ((ctx.LB 1)ᴴ * ctx.LB 0) := by
          rw [(ctx.hLB_unit 1).1, Matrix.one_mul]
        _ = (ctx.LB 1)ᴴ * (ctx.LB 1 * (τ * τ) * (ctx.LB 1)ᴴ) * ctx.LB 0 := by
          simp only [Matrix.mul_assoc]
        _ = (ctx.LB 1)ᴴ * (ctx.LB 0 * (τ * τ) * (ctx.LB 0)ᴴ) * ctx.LB 0 := h
        _ = ((ctx.LB 1)ᴴ * ctx.LB 0) * (τ * τ) * ((ctx.LB 0)ᴴ * ctx.LB 0) := by
          simp only [Matrix.mul_assoc]
        _ = (ctx.LB 1)ᴴ * ctx.LB 0 * (τ * τ) := by rw [(ctx.hLB_unit 0).1, Matrix.mul_one]
    obtain ⟨w, μ, hSumW, hEigW⟩ := qubit_nonscalar_unitary_eigenbasis R hRU hRNon
    -- Distinct eigenvalues `μ 0 ≠ μ 1` since `R` is nonscalar
    have hμNe : μ 0 ≠ μ 1 := by
      intro hEqμ
      apply hRNon (μ 0)
      calc
        R = R * 1 := (Matrix.mul_one R).symm
        _ = R * (∑ i : Qubit, Matrix.vecMulVec (w i) (star (w i))) := by rw [hSumW]
        _ = ∑ i : Qubit, Matrix.vecMulVec (R *ᵥ w i) (star (w i)) := by
          rw [Matrix.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Matrix.mul_vecMulVec]
        _ = ∑ i : Qubit, μ 0 • Matrix.vecMulVec (w i) (star (w i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hEigW i]
          have hmi : μ i = μ 0 := by
            fin_cases i
            · rfl
            · exact hEqμ.symm
          rw [hmi]
          ext p q
          simp [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
        _ = μ 0 • 1 := by rw [← Finset.smul_sum, hSumW]
    -- Show `w 0` and `w 1` are orthogonal (`w 0 ⊥ w 1`) and unit-norm, or use `hSumW` directly!
    -- From `R * τ² = τ² * R` and `R *ᵥ w i = μ i • w i`, get `dotProduct (star (w 0)) (τ * τ *ᵥ w 1) = 0`:
    have hSqOff : dotProduct (star (w 0)) ((τ * τ) *ᵥ w 1) = 0 := by
      have h1 : dotProduct (star (R *ᵥ w 0)) (R *ᵥ ((τ * τ) *ᵥ w 1)) =
          dotProduct (star (w 0)) ((τ * τ) *ᵥ w 1) :=
        unitary_dotProduct_preserved R hRU (w 0) ((τ * τ) *ᵥ w 1)
      have h2 : R *ᵥ ((τ * τ) *ᵥ w 1) = μ 1 • ((τ * τ) *ᵥ w 1) := by
        rw [Matrix.mulVec_mulVec, ← hCommSq, ← Matrix.mulVec_mulVec, hEigW 1,
          Matrix.mulVec_smul]
      rw [hEigW 0, h2] at h1
      have h3 : (star (μ 0) * μ 1) * dotProduct (star (w 0)) ((τ * τ) *ᵥ w 1) =
          dotProduct (star (w 0)) ((τ * τ) *ᵥ w 1) := by
        have hst : star (μ 0 • w 0) = star (μ 0) • star (w 0) := by
          funext p
          simp
        rw [hst, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
        linear_combination h1
      have hμ0Norm : star (μ 0) * μ 0 = 1 := by
        have hw0Ne : w 0 ≠ 0 := by
          intro hz
          have h1' : (1 : QMat) = Matrix.vecMulVec (w 1) (star (w 1)) := by
            rw [← hSumW, Fin.sum_univ_two, hz]
            simp
          have hdet : (1 : QMat).det = (Matrix.vecMulVec (w 1) (star (w 1))).det :=
            congrArg Matrix.det h1'
          rw [Matrix.det_one, Matrix.det_fin_two] at hdet
          simp only [Matrix.vecMulVec_apply] at hdet
          have hz0 : (1 : ℂ) = 0 := by linear_combination hdet
          exact one_ne_zero hz0
        have hn : dotProduct (star (R *ᵥ w 0)) (R *ᵥ w 0) = dotProduct (star (w 0)) (w 0) :=
          unitary_dotProduct_preserved R hRU (w 0) (w 0)
        rw [hEigW 0] at hn
        have hn' : (star (μ 0) * μ 0) * dotProduct (star (w 0)) (w 0) =
            dotProduct (star (w 0)) (w 0) := by
          have hst : star (μ 0 • w 0) = star (μ 0) • star (w 0) := by
            funext p
            simp
          rw [hst, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hn
          linear_combination hn
        exact mul_right_cancel₀ (qubit_vec_inner_self_ne_zero hw0Ne) (by rwa [one_mul])
      have hProdNe1 : star (μ 0) * μ 1 ≠ 1 := by
        intro heq
        apply hμNe
        calc
          μ 0 = μ 0 * (star (μ 0) * μ 1) := by rw [heq, mul_one]
          _ = (star (μ 0) * μ 0) * μ 1 := by ring
          _ = μ 1 := by rw [hμ0Norm, one_mul]
      exact (mul_eq_zero.mp (show (star (μ 0) * μ 1 - 1) *
        dotProduct (star (w 0)) ((τ * τ) *ᵥ w 1) = 0 by linear_combination h3)).resolve_left
        (sub_ne_zero.mpr hProdNe1)
    let a0 : ℂ := dotProduct (star (w 0)) (τ *ᵥ w 0)
    let a1 : ℂ := dotProduct (star (w 1)) (τ *ᵥ w 1)
    let off : ℂ := dotProduct (star (w 0)) (τ *ᵥ w 1)
    have hExpand : dotProduct (star (w 0)) ((τ * τ) *ᵥ w 1) = (a0 + a1) * off := by
      have h1 : (τ * τ) *ᵥ w 1 = (τ * (1 : QMat) * τ) *ᵥ w 1 := by rw [Matrix.mul_one]
      rw [h1, ← hSumW, Fin.sum_univ_two, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec,
        dotProduct_add]
      have hterm (k : Qubit) :
          dotProduct (star (w 0)) ((τ * Matrix.vecMulVec (w k) (star (w k)) * τ) *ᵥ w 1) =
            dotProduct (star (w 0)) (τ *ᵥ w k) * dotProduct (star (w k)) (τ *ᵥ w 1) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hv : Matrix.vecMulVec (w k) (star (w k)) *ᵥ (τ *ᵥ w 1) =
            dotProduct (star (w k)) (τ *ᵥ w 1) • w k := by
          funext p
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro q _
          ring
        rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
      rw [hterm 0, hterm 1]
      dsimp only [a0, a1, off]
      ring
    have hTrTauNe : τ.trace ≠ 0 := by
      have h1 : (Matrix.vecMulVec u (star u) ⊗ₖ τ).trace = 1 := by
        rw [← hω]
        exact ctx.ω.trace_one
      rw [Matrix.trace_kronecker] at h1
      exact right_ne_zero_of_mul_eq_one h1
    have hSumDiag : a0 + a1 = τ.trace := by
      have htk (k : Qubit) :
          (τ * Matrix.vecMulVec (w k) (star (w k))).trace = dotProduct (star (w k)) (τ *ᵥ w k) := by
        rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
        simp only [dotProduct]
        apply Finset.sum_congr rfl
        intro p _
        ring
      calc
        a0 + a1 = (τ * Matrix.vecMulVec (w 0) (star (w 0))).trace +
            (τ * Matrix.vecMulVec (w 1) (star (w 1))).trace := by
          rw [htk 0, htk 1]
        _ = (τ * (∑ k : Qubit, Matrix.vecMulVec (w k) (star (w k)))).trace := by
          rw [Fin.sum_univ_two, Matrix.mul_add, Matrix.trace_add]
        _ = τ.trace := by rw [hSumW, Matrix.mul_one]
    rw [hExpand, hSumDiag] at hSqOff
    have hOff0 : dotProduct (star (w 0)) (τ *ᵥ w 1) = 0 :=
      (mul_eq_zero.mp hSqOff).resolve_left hTrTauNe
    have hOff10 : dotProduct (star (w 1)) (τ *ᵥ w 0) = 0 := by
      have hsym : star (dotProduct (star (w 0)) (τ *ᵥ w 1)) =
          dotProduct (star (w 1)) (τ *ᵥ w 0) := by
        simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        have hqp : star (τ q p) = τ p q := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hτ.isHermitian.eq p) q
        rw [hqp]
        ring
      rw [← hsym, hOff0, star_zero]
    have hTauDecomp : τ = a0 • Matrix.vecMulVec (w 0) (star (w 0)) +
        a1 • Matrix.vecMulVec (w 1) (star (w 1)) := by
      have hTerm2 (i j : Qubit) :
          Matrix.vecMulVec (w i) (star (w i)) * τ * Matrix.vecMulVec (w j) (star (w j)) =
            dotProduct (star (w i)) (τ *ᵥ w j) • Matrix.vecMulVec (w i) (star (w j)) := by
        ext p q
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        ring
      calc
        τ = (1 : QMat) * τ * (1 : QMat) := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (∑ i : Qubit, Matrix.vecMulVec (w i) (star (w i))) * τ *
              (∑ j : Qubit, Matrix.vecMulVec (w j) (star (w j))) := by rw [hSumW]
        _ = ∑ i : Qubit, ∑ j : Qubit,
              Matrix.vecMulVec (w i) (star (w i)) * τ * Matrix.vecMulVec (w j) (star (w j)) := by
          simp only [Matrix.sum_mul, Matrix.mul_sum]
          rw [Finset.sum_comm]
        _ = ∑ i : Qubit, ∑ j : Qubit,
              dotProduct (star (w i)) (τ *ᵥ w j) • Matrix.vecMulVec (w i) (star (w j)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hTerm2 i j
        _ = a0 • Matrix.vecMulVec (w 0) (star (w 0)) +
            a1 • Matrix.vecMulVec (w 1) (star (w 1)) := by
          simp only [Fin.sum_univ_two, hOff0, hOff10, zero_smul, add_zero, zero_add]
          rfl
    let A : Qubit → QMat := fun i => (dotProduct (star (w i)) (τ *ᵥ w i)) • Matrix.vecMulVec u (star u)
    have hAPsd : ∀ i : Qubit, (A i).PosSemidef := by
      intro i
      have hnn : 0 ≤ dotProduct (star (w i)) (τ *ᵥ w i) := hτ.dotProduct_mulVec_nonneg (w i)
      have hre : 0 ≤ (dotProduct (star (w i)) (τ *ᵥ w i)).re :=
        (Complex.nonneg_iff.mp hnn).1
      have him : (dotProduct (star (w i)) (τ *ᵥ w i)).im = 0 :=
        (Complex.nonneg_iff.mp hnn).2.symm
      have hEqR : dotProduct (star (w i)) (τ *ᵥ w i) =
          ((dotProduct (star (w i)) (τ *ᵥ w i)).re : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im]; exact him)
      dsimp only [A]
      rw [hEqR]
      exact (Matrix.posSemidef_vecMulVec_self_star u).smul (by exact_mod_cast hre)
    apply ctx.hTO_not_same_ray_B A w hAPsd
    · rw [hω, hTauDecomp, Fin.sum_univ_two, Matrix.kronecker_add]
      simp only [A, Matrix.smul_kronecker, Matrix.kronecker_smul]
      rfl
    · intro i
      refine ⟨μ i, ?_⟩
      have he := congrArg (fun v => ctx.LB 1 *ᵥ v) (hEigW i)
      dsimp only [R] at he
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (ctx.hLB_unit 1).2, Matrix.one_mul,
        Matrix.mulVec_smul] at he
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hB₁ne
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

private theorem kronecker_linIndep_two_left {X Y S T : QMat}
    (hInd : LinearIndependent ℂ ![S, T])
    (h : X ⊗ₖ S + Y ⊗ₖ T = (0 : Matter)) : X = 0 ∧ Y = 0 := by
  let A : Qubit → QMat := ![X, Y]
  let Bmat : Qubit → QMat := ![S, T]
  have hSum : (∑ r : Qubit, A r ⊗ₖ Bmat r : Matter) = 0 := by
    simpa [A, Bmat, Fin.sum_univ_two] using h
  exact ⟨spectator_summands_zero A Bmat hInd hSum 0,
    spectator_summands_zero A Bmat hInd hSum 1⟩

private theorem kronecker_linIndep_two_right {S T X Y : QMat}
    (hInd : LinearIndependent ℂ ![S, T])
    (h : S ⊗ₖ X + T ⊗ₖ Y = (0 : Matter)) : X = 0 ∧ Y = 0 := by
  have hCoord (c d : Qubit) : X c d = 0 ∧ Y c d = 0 := by
    have he : ∑ r : Qubit, (![X c d, Y c d] : Qubit → ℂ) r • (![S, T] : Qubit → QMat) r = 0 := by
      ext a b
      have hh := congrFun (congrFun h (a, c)) (b, d)
      simpa [Fin.sum_univ_two, Matrix.kroneckerMap_apply, mul_comm] using hh
    have hz := Fintype.linearIndependent_iff.mp hInd _ he
    exact ⟨hz 0, hz 1⟩
  exact ⟨Matrix.ext fun c d => (hCoord c d).1, Matrix.ext fun c d => (hCoord c d).2⟩

private theorem linearIndependent_swap_pair {M : Type*} [AddCommGroup M] [Module ℂ M]
    {x y : M} (h : LinearIndependent ℂ ![x, y]) : LinearIndependent ℂ ![y, x] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hc' : ∑ i : Qubit, (![c 1, c 0] : Qubit → ℂ) i • (![x, y] : Qubit → M) i = 0 := by
    rw [Fin.sum_univ_two]
    simpa [add_comm] using hc
  have h0 := h ![c 1, c 0] hc'
  intro i
  fin_cases i
  · exact h0 1
  · exact h0 0

/-- **Law L3-Cross (Alice, uniform in `B`, arbitrary multi-edge Hermitian `H`):**
For EVERY admitted Alice letter `g` and EVERY cross-order pair `(i, j)` (`i.1 ≠ j.1`,
EDGE OR NON-EDGE!), `letterAGram g (ctx.LA i.1 *ᵥ u) (ctx.LA j.1 *ᵥ u) i j = 0`. -/
theorem onePure_letterA_cross_order_n1_orth (ctx : QuantumContext B)
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : Label B) (hCross : i.1 ≠ j.1) :
    letterAGram g (ctx.LA i.1 *ᵥ u) (ctx.LA j.1 *ᵥ u) i j = 0 := by
  have hij : i ≠ j := fun h => hCross (congrArg Prod.fst h)
  by_cases hEdge : H j i = 0
  · simpa only [pow_one] using
      onePure_letterA_nonedge_gram_zero ctx u τ hτne hω H hKer g hg 1 i j hij hEdge
  · have hHij : H i j ≠ 0 := by
      have hs : star (H j i) = H i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
      rw [← hs]
      exact star_ne_zero.mpr hEdge
    have hMem : localLiftA g * sharedTemporalOp ctx.LA ctx.LB ^ 1 ∈ ctx.G :=
      ctx.hG_mul _ hg _ (temporal_power_mem ctx 1)
    have hAnn := (ctx.hAnn _ hMem _ (singleEdgeAntisymProbe_mem_kernel ctx H hKer i j hij)).1
    change nativeMatterReadout (localLiftA g * sharedTemporalOp ctx.LA ctx.LB ^ 1)
      ctx.ω.matrix (singleEdgeAntisymProbe H i j) = 0 at hAnn
    rw [singleEdgeAntisymProbe, nativeMatterReadout_sub, nativeMatterReadout_smul,
      nativeMatterReadout_smul, clocked_matUnit_readout, clocked_matUnit_readout,
      clockedMatter_product ctx _ τ hω, clockedMatter_product ctx _ τ hω,
      siteA_product_readout, siteA_product_readout] at hAnn
    simp only [pow_one] at hAnn
    have hRay (a b : Qubit) : ctx.LA a * Matrix.vecMulVec u (star u) * (ctx.LA b)ᴴ =
        Matrix.vecMulVec (ctx.LA a *ᵥ u) (star (ctx.LA b *ᵥ u)) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    rw [hRay j.1 i.1, hRay i.1 j.1] at hAnn
    change H j i • (letterAGram g (ctx.LA j.1 *ᵥ u) (ctx.LA i.1 *ᵥ u) j i ⊗ₖ
        (ctx.LB j.1 * τ * (ctx.LB i.1)ᴴ)) -
      H i j • (letterAGram g (ctx.LA i.1 *ᵥ u) (ctx.LA j.1 *ᵥ u) i j ⊗ₖ
        (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ)) = 0 at hAnn
    have hSum : (H j i • letterAGram g (ctx.LA j.1 *ᵥ u) (ctx.LA i.1 *ᵥ u) j i) ⊗ₖ
        (ctx.LB j.1 * τ * (ctx.LB i.1)ᴴ) +
      ((-H i j) • letterAGram g (ctx.LA i.1 *ᵥ u) (ctx.LA j.1 *ᵥ u) i j) ⊗ₖ
        (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) = 0 := by
      rw [sub_eq_add_neg, ← neg_smul, ← Matrix.smul_kronecker, ← Matrix.smul_kronecker] at hAnn
      exact hAnn
    have hInd01 := onePure_bob_cross_clock_linIndep ctx u τ hτ hτne hω
    have hB1Adj : (ctx.LB 0 * τ * (ctx.LB 1)ᴴ)ᴴ = ctx.LB 1 * τ * (ctx.LB 0)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hτ.isHermitian.eq, Matrix.mul_assoc]
    have hInd : LinearIndependent ℂ
        ![ctx.LB j.1 * τ * (ctx.LB i.1)ᴴ, ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ] := by
      rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
      dsimp only at hCross ⊢
      fin_cases i1 <;> fin_cases j1
      · exact (hCross rfl).elim
      · change LinearIndependent ℂ ![ctx.LB 1 * τ * (ctx.LB 0)ᴴ, ctx.LB 0 * τ * (ctx.LB 1)ᴴ]
        rw [← hB1Adj]
        exact linearIndependent_swap_pair hInd01
      · change LinearIndependent ℂ ![ctx.LB 0 * τ * (ctx.LB 1)ᴴ, ctx.LB 1 * τ * (ctx.LB 0)ᴴ]
        rw [← hB1Adj]
        exact hInd01
      · exact (hCross rfl).elim
    have hZ := (kronecker_linIndep_two_left hInd hSum).2
    exact (smul_eq_zero.mp hZ).resolve_left (neg_ne_zero.mpr hHij)

/-- **Law L3-Cross (Bob, uniform in `B`, arbitrary multi-edge Hermitian `H`):**
For EVERY admitted Bob letter `h` and EVERY cross-order pair `(i, j)` (`i.1 ≠ j.1`,
EDGE OR NON-EDGE!), `activeMatterReadout h (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) (matUnit i j) = 0`. -/
theorem onePure_letterB_cross_order_n1_zero (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (h : LocalGate B) (hh : localLiftB h ∈ ctx.G)
    (i j : Label B) (hCross : i.1 ≠ j.1) :
    activeMatterReadout h (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) (matUnit i j) = 0 := by
  have hij : i ≠ j := fun he => hCross (congrArg Prod.fst he)
  by_cases hEdge : H j i = 0
  · simpa only [pow_one] using
      onePure_letterB_nonedge_readout_zero ctx u hu τ hω H hKer h hh 1 i j hij hEdge
  · have hHij : H i j ≠ 0 := by
      have hs : star (H j i) = H i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j
      rw [← hs]
      exact star_ne_zero.mpr hEdge
    have hMem : localLiftB h * sharedTemporalOp ctx.LA ctx.LB ^ 1 ∈ ctx.G :=
      ctx.hG_mul _ hh _ (temporal_power_mem ctx 1)
    have hAnn := (ctx.hAnn _ hMem _ (singleEdgeAntisymProbe_mem_kernel ctx H hKer i j hij)).1
    change nativeMatterReadout (localLiftB h * sharedTemporalOp ctx.LA ctx.LB ^ 1)
      ctx.ω.matrix (singleEdgeAntisymProbe H i j) = 0 at hAnn
    rw [singleEdgeAntisymProbe, nativeMatterReadout_sub, nativeMatterReadout_smul,
      nativeMatterReadout_smul, clocked_matUnit_readout, clocked_matUnit_readout,
      clockedMatter_product ctx _ τ hω, clockedMatter_product ctx _ τ hω,
      siteB_product_readout, siteB_product_readout] at hAnn
    simp only [pow_one] at hAnn
    have hRay (a b : Qubit) : ctx.LA a * Matrix.vecMulVec u (star u) * (ctx.LA b)ᴴ =
        Matrix.vecMulVec (ctx.LA a *ᵥ u) (star (ctx.LA b *ᵥ u)) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    rw [hRay j.1 i.1, hRay i.1 j.1] at hAnn
    have hSum : Matrix.vecMulVec (ctx.LA j.1 *ᵥ u) (star (ctx.LA i.1 *ᵥ u)) ⊗ₖ
        (H j i • activeMatterReadout h (ctx.LB j.1 * τ * (ctx.LB i.1)ᴴ) (matUnit j i)) +
      Matrix.vecMulVec (ctx.LA i.1 *ᵥ u) (star (ctx.LA j.1 *ᵥ u)) ⊗ₖ
        ((-H i j) • activeMatterReadout h (ctx.LB i.1 * τ * (ctx.LB j.1)ᴴ) (matUnit i j)) = 0 := by
      rw [sub_eq_add_neg, ← neg_smul, ← Matrix.kronecker_smul, ← Matrix.kronecker_smul] at hAnn
      exact hAnn
    have hInd01 := onePure_alice_cross_clock_linIndep ctx u hu τ hτ hω
    have hA1Adj : (Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u)))ᴴ =
        Matrix.vecMulVec (ctx.LA 1 *ᵥ u) (star (ctx.LA 0 *ᵥ u)) := by
      ext p q
      simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have hInd : LinearIndependent ℂ
        ![Matrix.vecMulVec (ctx.LA j.1 *ᵥ u) (star (ctx.LA i.1 *ᵥ u)),
          Matrix.vecMulVec (ctx.LA i.1 *ᵥ u) (star (ctx.LA j.1 *ᵥ u))] := by
      rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
      dsimp only at hCross ⊢
      fin_cases i1 <;> fin_cases j1
      · exact (hCross rfl).elim
      · change LinearIndependent ℂ
          ![Matrix.vecMulVec (ctx.LA 1 *ᵥ u) (star (ctx.LA 0 *ᵥ u)),
            Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u))]
        rw [← hA1Adj]
        exact linearIndependent_swap_pair hInd01
      · change LinearIndependent ℂ
          ![Matrix.vecMulVec (ctx.LA 0 *ᵥ u) (star (ctx.LA 1 *ᵥ u)),
            Matrix.vecMulVec (ctx.LA 1 *ᵥ u) (star (ctx.LA 0 *ᵥ u))]
        rw [← hA1Adj]
        exact hInd01
      · exact (hCross rfl).elim
    have hZ := (kronecker_linIndep_two_right hInd hSum).2
    exact (smul_eq_zero.mp hZ).resolve_left (neg_ne_zero.mpr hHij)

/-- **Full `n = 1` Product Collapse (uniform in `B`, arbitrary purely cross-order multi-edge `H`):**
Whenever every edge of Hermitian `H` is cross-order (`i.1 = j.1 → H i j = 0` — automatic at
`|B| = 2` by `quantum_model_strict_two_bus_only_cross_order_edges`), ALL `2|B|` bus-support
subspaces `letterASubspace g (ctx.LA i.1 *ᵥ u) i` are pairwise orthogonal and 1-dimensional! -/
theorem onePure_letterA_purely_cross_order_n1_all_product (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hCrossOnly : ∀ i j, i.1 = j.1 → H i j = 0)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G) :
    ∀ i : Label B, Module.finrank ℂ (letterASubspace g (ctx.LA i.1 *ᵥ u) i) = 1 := by
  have hgU : gᴴ * g = 1 := (localLiftA_unitary_of_mem ctx g hg).1
  let S : Label B → Submodule ℂ (Label B → ℂ) :=
    fun i => letterASubspace g (ctx.LA i.1 *ᵥ u) i
  have hOrth : ∀ i j, i ≠ j → ∀ v ∈ S i, ∀ w ∈ S j, busInner v w = 0 := by
    intro i j hij
    rw [← letterAGram_eq_zero_iff_subspace_orth]
    by_cases hord : i.1 = j.1
    · simpa only [pow_one] using
        onePure_letterA_nonedge_gram_zero ctx u τ hτne hω H hKer g hg 1 i j hij
          (hCrossOnly j i hord.symm)
    · exact onePure_letterA_cross_order_n1_orth ctx u τ hτ hτne hω H hH hKer g hg i j hord
  have hSumLe : ∑ i : Label B, Module.finrank ℂ (S i) ≤ Fintype.card (Label B) :=
    orth_submodules_finrank_sum_le S hOrth
  have hGe1 : ∀ i : Label B, 1 ≤ Module.finrank ℂ (S i) := fun i =>
    (letterASubspace_finrank_bounds g hgU _
      (unitary_mulVec_ne_zero hu (ctx.LA i.1) (ctx.hLA_unit i.1).1) i).1
  intro i
  by_contra hne1
  have hge2 : 1 < Module.finrank ℂ (S i) := Nat.lt_of_le_of_ne (hGe1 i) (Ne.symm hne1)
  have hStrict : Fintype.card (Label B) < ∑ j : Label B, Module.finrank ℂ (S j) := by
    calc
      Fintype.card (Label B) = ∑ _j : Label B, (1 : ℕ) := by simp
      _ < ∑ j : Label B, Module.finrank ℂ (S j) :=
        Finset.sum_lt_sum (fun j _ => hGe1 j) ⟨i, Finset.mem_univ i, hge2⟩
  exact (not_le_of_gt hStrict) hSumLe

/-! ## §4. Genuine Two-Site Word Closures (`AB` and `BA`, Uniform in `B`) -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem letterASubspace_smul (g : LocalGate B) (x : Qubit → ℂ) (z : ℂ) (hz : z ≠ 0)
    (i : Label B) :
    letterASubspace g (z • x) i = letterASubspace g x i := by
  have hcol (a : Qubit) : letterACol g (z • x) i a = z • letterACol g x i a := by
    funext k
    simp [letterACol, Matrix.mulVec_smul]
  apply le_antisymm
  · rw [letterASubspace, Submodule.span_le]
    intro v hv
    rcases hv with rfl | rfl
    · rw [hcol 0]
      exact (letterASubspace g x i).smul_mem z (Submodule.subset_span (by simp))
    · rw [hcol 1]
      exact (letterASubspace g x i).smul_mem z (Submodule.subset_span (by simp))
  · rw [letterASubspace, Submodule.span_le]
    intro v hv
    rcases hv with rfl | rfl
    · have h0 : letterACol g x i 0 = z⁻¹ • letterACol g (z • x) i 0 := by
        rw [hcol 0, smul_smul, inv_mul_cancel₀ hz, one_smul]
      rw [h0]
      exact (letterASubspace g (z • x) i).smul_mem z⁻¹ (Submodule.subset_span (by simp))
    · have h1 : letterACol g x i 1 = z⁻¹ • letterACol g (z • x) i 1 := by
        rw [hcol 1, smul_smul, inv_mul_cancel₀ hz, one_smul]
      rw [h1]
      exact (letterASubspace g (z • x) i).smul_mem z⁻¹ (Submodule.subset_span (by simp))

/-- **Full `n = 0` All-Label Orthogonality Collapse (uniform in `B`):**
Under any single cross-order edge Hermitian `H` (`i₀.1 ≠ j₀.1`, `H i₀ j₀ ≠ 0`) when either
clock order `c` fixes `u`'s ray (`ctx.LA c *ᵥ u = z • u`), EVERY admitted Alice letter `g`
has `letterAGram g u u i j = 0` for ALL `i ≠ j` (including the edge `(i₀, j₀)`!). -/
theorem onePure_letterA_all_orth_of_fixed_clock_cross_edge (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (c : Qubit) (z : ℂ) (hFixed : ctx.LA c *ᵥ u = z • u)
    (g : LocalGate B) (hg : localLiftA g ∈ ctx.G) :
    ∀ i j : Label B, i ≠ j → letterAGram g u u i j = 0 := by
  have hNe : i₀ ≠ j₀ := fun h => hCross (congrArg Prod.fst h)
  have hEdgeJI : H j₀ i₀ ≠ 0 := by
    have hs : star (H i₀ j₀) = H j₀ i₀ := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq j₀) i₀
    rw [← hs]
    exact star_ne_zero.mpr hEdge
  have hCrossOnly : ∀ a b : Label B, a.1 = b.1 → H a b = 0 := by
    intro a b hab
    by_cases heq : a = b
    · subst heq; exact hDiag a
    · by_contra hnz
      rcases hSingle b a (Ne.symm heq) hnz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hCross hab.symm
      · exact hCross hab
  have hAll1 := onePure_letterA_purely_cross_order_n1_all_product ctx u hu τ hτ hτne hω H hH hKer
    hCrossOnly g hg
  have hzNe : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_smul] at hFixed
    exact unitary_mulVec_ne_zero hu (ctx.LA c) (ctx.hLA_unit c).1 hFixed
  have hGramAdj (a b : Label B) : (letterAGram g u u a b)ᴴ = letterAGram g u u b a := by
    ext p q
    simp only [Matrix.conjTranspose_apply, letterAGram_apply, busInner_conj_symm]
  have hEdgeZero : letterAGram g u u i₀ j₀ = 0 := by
    have hOrd : i₀.1 = c ∨ j₀.1 = c := by
      rcases i₀ with ⟨a1, a2⟩; rcases j₀ with ⟨b1, b2⟩
      dsimp only at hCross ⊢
      fin_cases a1 <;> fin_cases b1 <;> fin_cases c <;> simp_all
    rcases hOrd with hi | hj
    · have hDim : Module.finrank ℂ (letterASubspace g u i₀) = 1 := by
        have h1 := hAll1 i₀
        rw [hi, hFixed, letterASubspace_smul g u z hzNe i₀] at h1
        exact h1
      exact onePure_letterA_edge_orth_of_one_sided_product ctx u hu τ hτ.isHermitian hτne hω
        H hH hKer g hg i₀ j₀ hNe hEdge hDim
    · have hDim : Module.finrank ℂ (letterASubspace g u j₀) = 1 := by
        have h1 := hAll1 j₀
        rw [hj, hFixed, letterASubspace_smul g u z hzNe j₀] at h1
        exact h1
      have hji := onePure_letterA_edge_orth_of_one_sided_product ctx u hu τ hτ.isHermitian hτne hω
        H hH hKer g hg j₀ i₀ hNe.symm hEdgeJI hDim
      rw [← hGramAdj j₀ i₀, hji, Matrix.conjTranspose_zero]
  intro i j hij
  by_cases hHji : H j i = 0
  · simpa only [pow_zero, Matrix.one_mulVec] using
      onePure_letterA_nonedge_gram_zero ctx u τ hτne hω H hKer g hg 0 i j hij hHji
  · rcases hSingle i j hij hHji with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hi, hj]; exact hEdgeZero
    · rw [hi, hj, ← hGramAdj i₀ j₀, hEdgeZero, Matrix.conjTranspose_zero]

omit [Nonempty B] in
private theorem localLiftB_conj_decomp (gB : LocalGate B) (A τ : QMat) (X : BusMat B) :
    let Smat : LocalGate B := gB * (τ ⊗ₖ X) * gBᴴ
    let Sblk : Label B → Label B → QMat := fun i j b₁ b₂ => Smat (b₁, i) (b₂, j)
    localLiftB gB * ((A ⊗ₖ τ) ⊗ₖ X) * (localLiftB gB)ᴴ =
      ∑ i : Label B, ∑ j : Label B, (A ⊗ₖ Sblk i j) ⊗ₖ matUnit i j := by
  intro Smat Sblk
  ext ⟨⟨a₁, b₁⟩, i⟩ ⟨⟨a₂, b₂⟩, j⟩
  have hRHS :
      (∑ i' : Label B, ∑ j' : Label B, (A ⊗ₖ Sblk i' j') ⊗ₖ matUnit i' j')
          ((a₁, b₁), i) ((a₂, b₂), j) =
        A a₁ a₂ * Smat (b₁, i) (b₂, j) := by
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, matUnit]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [Sblk]
      · intro j' _ hj'
        simp [hj'.symm]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro j' _
      simp [hi'.symm]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  rw [hRHS]
  have hLiftB (p q : Whole (Label B)) :
      localLiftB gB p q = if p.1.1 = q.1.1 then gB (p.1.2, p.2) (q.1.2, q.2) else 0 := by
    rcases p with ⟨⟨pa, pb⟩, pk⟩; rcases q with ⟨⟨qa, qb⟩, ql⟩
    by_cases h : pa = qa <;> simp [localLiftB, bgLayout, Matrix.kroneckerMap_apply, h]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hLiftB, Smat]
  have h1 :
      ∑ x : Whole (Label B),
        (∑ y : Whole (Label B),
          (if a₁ = y.1.1 then gB (b₁, i) (y.1.2, y.2) else 0) *
            (((A ⊗ₖ τ) ⊗ₖ X) y x)) *
          star (if a₂ = x.1.1 then gB (b₂, j) (x.1.2, x.2) else 0) =
      A a₁ a₂ *
        ∑ p : Qubit × Label B,
          (∑ q : Qubit × Label B, gB (b₁, i) q * ((τ ⊗ₖ X) q p)) * star (gB (b₂, j) p) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₂]
    · simp only [if_true]
      have hinner : ∀ xb : Qubit, ∀ xk : Label B,
          ∑ y : Whole (Label B),
            (if a₁ = y.1.1 then gB (b₁, i) (y.1.2, y.2) else 0) *
              (((A ⊗ₖ τ) ⊗ₖ X) y ((a₂, xb), xk)) =
          A a₁ a₂ * ∑ q : Qubit × Label B, gB (b₁, i) q * ((τ ⊗ₖ X) q (xb, xk)) := by
        intro xb xk
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a₁]
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro yb _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro yk _
          simp only [if_true, Matrix.kroneckerMap_apply]
          ring
        · intro ya _ hya
          apply Finset.sum_eq_zero; intro yb _
          apply Finset.sum_eq_zero; intro yk _
          simp [hya.symm]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro xb _
      apply Finset.sum_congr rfl
      intro xk _
      rw [hinner xb xk]
      ring
    · intro xa _ hxa
      apply Finset.sum_eq_zero; intro xb _
      apply Finset.sum_eq_zero; intro xk _
      simp [hxa.symm]
    · intro hm; exact (hm (Finset.mem_univ a₂)).elim
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1

omit [Nonempty B] in
private theorem matUnit_diag_posSemidef (i : Label B) :
    (matUnit i i : BusMat B).PosSemidef := by
  have heq : (matUnit i i : BusMat B) =
      Matrix.vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single i (1 : ℂ))) := by
    ext p q
    by_cases hp : p = i <;> by_cases hq : q = i <;>
      simp [matUnit, Matrix.vecMulVec_apply, hp, hq]
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star _

omit [Nonempty B] in
/-- **Exact Two-Site `AB` Separability Law (uniform in `B`, ZERO assumptions on Bob `gB`!):**
Whenever `letterAGram gA u u i j = 0` for all `i ≠ j`, the two-site terminal
`localLiftA gA * localLiftB gB` outputs an exact sum of PSD product matrices
for EVERY positive mediator input `X` and EVERY Bob gate `gB`! -/
theorem onePure_two_site_AB_isPSDProductSum
    (u : Qubit → ℂ) (τ : QMat) (hτ : τ.PosSemidef)
    (gA gB : LocalGate B)
    (hAllOrth : ∀ i j : Label B, i ≠ j → letterAGram gA u u i j = 0)
    (X : BusMat B) (hX : X.PosSemidef) :
    IsPSDProductSum
      (nativeMatterReadout (localLiftA gA * localLiftB gB) (Matrix.vecMulVec u (star u) ⊗ₖ τ) X) := by
  let Smat : LocalGate B := gB * (τ ⊗ₖ X) * gBᴴ
  have hSmat : Smat.PosSemidef := (hτ.kronecker hX).mul_mul_conjTranspose_same gB
  let Sblk : Label B → Label B → QMat := fun i j b₁ b₂ => Smat (b₁, i) (b₂, j)
  have hExpand :
      nativeMatterReadout (localLiftA gA * localLiftB gB) (Matrix.vecMulVec u (star u) ⊗ₖ τ) X =
        ∑ i : Label B, letterAGram gA u u i i ⊗ₖ Sblk i i := by
    have h1 :
        (localLiftA gA * localLiftB gB) * ((Matrix.vecMulVec u (star u) ⊗ₖ τ) ⊗ₖ X) *
            (localLiftA gA * localLiftB gB)ᴴ =
          ∑ i : Label B, ∑ j : Label B,
            localLiftA gA * ((Matrix.vecMulVec u (star u) ⊗ₖ Sblk i j) ⊗ₖ matUnit i j) *
              (localLiftA gA)ᴴ := by
      calc
        (localLiftA gA * localLiftB gB) * ((Matrix.vecMulVec u (star u) ⊗ₖ τ) ⊗ₖ X) *
            (localLiftA gA * localLiftB gB)ᴴ =
          localLiftA gA * (localLiftB gB * ((Matrix.vecMulVec u (star u) ⊗ₖ τ) ⊗ₖ X) *
            (localLiftB gB)ᴴ) * (localLiftA gA)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = localLiftA gA * (∑ i : Label B, ∑ j : Label B,
              (Matrix.vecMulVec u (star u) ⊗ₖ Sblk i j) ⊗ₖ matUnit i j) * (localLiftA gA)ᴴ := by
          rw [localLiftB_conj_decomp gB (Matrix.vecMulVec u (star u)) τ X]
        _ = _ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul]
    have hPT :
        partialTraceRight (∑ i : Label B, ∑ j : Label B,
            localLiftA gA * ((Matrix.vecMulVec u (star u) ⊗ₖ Sblk i j) ⊗ₖ matUnit i j) *
              (localLiftA gA)ᴴ) =
          ∑ i : Label B, ∑ j : Label B, letterAGram gA u u i j ⊗ₖ Sblk i j := by
      ext p q
      simp only [partialTraceRight, Matrix.sum_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have hs := siteA_product_readout gA (Matrix.vecMulVec u (star u)) (Sblk i j) (matUnit i j)
      exact congrFun (congrFun hs p) q
    change partialTraceRight _ = _
    rw [h1, hPT]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hAllOrth i j hji.symm, Matrix.zero_kronecker]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  rw [hExpand]
  refine ⟨Label B, inferInstance, fun i => letterAGram gA u u i i, fun i => Sblk i i, ?_, ?_, rfl⟩
  · intro i
    exact partialTraceRight_posSemidef
      (((Matrix.posSemidef_vecMulVec_self_star u).kronecker
        (matUnit_diag_posSemidef i)).mul_mul_conjTranspose_same gA)
  · intro i
    exact hSmat.submatrix (fun b => (b, i))

private theorem list_siteA_prod_mem (ctx : QuantumContext B)
    (as : List (LocalGate B)) (hMem : ∀ g ∈ as, localLiftA g ∈ ctx.G) :
    localCircuit (as.map LocalLetter.siteA) ∈ ctx.G := by
  induction as with
  | nil =>
    simpa [localCircuit] using ctx.hG_one
  | cons g rest ih =>
    have hrest : localCircuit (rest.map LocalLetter.siteA) ∈ ctx.G :=
      ih fun x hx => hMem x (List.mem_cons_of_mem g hx)
    have hg : localLiftA g ∈ ctx.G := hMem g (List.mem_cons_self ..)
    change localCircuit (rest.map LocalLetter.siteA) * localLiftA g ∈ ctx.G
    exact ctx.hG_mul _ hrest _ hg

/-- **Genuine Two-Site `AB` Word PPT Closure (uniform in EVERY finite nonempty `B`):**
For any `word = bs.map siteB ++ as.map siteA` (note: `localCircuit (w₁ ++ w₂) = localCircuit w₂ * localCircuit w₁`,
so `localCircuit word = localLiftA gA * localLiftB gB` — Alice acts after Bob!), with arbitrary
Bob letters `bs`, single cross-order edge Hermitian `H`, and one clock order fixing `u`'s ray,
`terminalMatter ctx X` is PPT for every positive mediator input `X`. -/
theorem onePure_two_site_AB_word_ppt (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (c : Qubit) (z : ℂ) (hFixed : ctx.LA c *ᵥ u = z • u)
    (as bs : List (LocalGate B))
    (hT : ctx.T = localCircuit (bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA))
    (hLetters : ∀ l ∈ bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA, l.toMatrix ∈ ctx.G)
    (X : BusMat B) (hX : X.PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx X)).PosSemidef := by
  have hAMem : localCircuit (as.map LocalLetter.siteA) ∈ ctx.G :=
    list_siteA_prod_mem ctx as fun g hg =>
      hLetters (LocalLetter.siteA g) (List.mem_append_right _ (List.mem_map_of_mem hg))
  rw [localCircuit_append, localCircuit_siteA_map, localCircuit_siteB_map] at hT
  rw [localCircuit_siteA_map] at hAMem
  have hAllOrth := onePure_letterA_all_orth_of_fixed_clock_cross_edge ctx u hu τ hτ hτne hω
    H hH hDiag hKer i₀ j₀ hCross hEdge hSingle c z hFixed _ hAMem
  apply isPSDProductSum_ppt
  change IsPSDProductSum (nativeMatterReadout ctx.T ctx.ω.matrix X)
  rw [hT, hω]
  exact onePure_two_site_AB_isPSDProductSum u τ hτ _ _ hAllOrth X hX

/-- **Native Threshold Exclusion for Genuine Two-Site `AB` Words (uniform in `B`):** -/
theorem quantum_strict_b2_r1_1b_AB_not_gie (m : Model) (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (c : Qubit) (z : ℂ) (hFixed : ctx.LA c *ᵥ u = z • u)
    (as bs : List (LocalGate B))
    (hT : ctx.T = localCircuit (bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA))
    (hLetters : ∀ l ∈ bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA, l.toMatrix ∈ ctx.G)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact onePure_two_site_AB_word_ppt ctx u hu τ hτ hτne hω H hH hDiag hKer
    i₀ j₀ hCross hEdge hSingle c z hFixed as bs hT hLetters ρ.matrix ρ.positive

omit [Nonempty B] in
private theorem localLiftA_product_conj_unit (gA : LocalGate B) (u : Qubit → ℂ) (τ : QMat)
    (i j : Label B) (αi αj : Qubit → ℂ) (mi mj : Label B → ℂ)
    (hi : ∀ a k, letterACol gA u i a k = αi a * mi k)
    (hj : ∀ a k, letterACol gA u j a k = αj a * mj k) :
    localLiftA gA * ((Matrix.vecMulVec u (star u) ⊗ₖ τ) ⊗ₖ matUnit i j) * (localLiftA gA)ᴴ =
      (Matrix.vecMulVec αi (star αj) ⊗ₖ τ) ⊗ₖ Matrix.vecMulVec mi (star mj) := by
  ext ⟨⟨a₁, b₁⟩, k⟩ ⟨⟨a₂, b₂⟩, l⟩
  have hLiftA (p q : Whole (Label B)) :
      localLiftA gA p q = if p.1.2 = q.1.2 then gA (p.1.1, p.2) (q.1.1, q.2) else 0 := by
    rcases p with ⟨⟨pa, pb⟩, pk⟩; rcases q with ⟨⟨qa, qb⟩, ql⟩
    by_cases h : pb = qb <;> simp [localLiftA, agLayout, Matrix.kroneckerMap_apply, h]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hLiftA, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hSum :
      ∑ xa : Qubit, ∑ xb : Qubit, ∑ xk : Label B,
        (∑ ya : Qubit, ∑ yb : Qubit, ∑ yk : Label B,
          (if b₁ = yb then gA (a₁, k) (ya, yk) else 0) *
            (u ya * star (u xa) * τ yb xb * matUnit i j yk xk)) *
          star (if b₂ = xb then gA (a₂, l) (xa, xk) else 0) =
      (∑ ya : Qubit, gA (a₁, k) (ya, i) * u ya) *
        star (∑ xa : Qubit, gA (a₂, l) (xa, j) * u xa) * τ b₁ b₂ := by
    have hX : ∀ xa : Qubit,
        ∑ xb : Qubit, ∑ xk : Label B,
          (∑ ya : Qubit, ∑ yb : Qubit, ∑ yk : Label B,
            (if b₁ = yb then gA (a₁, k) (ya, yk) else 0) *
              (u ya * star (u xa) * τ yb xb * matUnit i j yk xk)) *
            star (if b₂ = xb then gA (a₂, l) (xa, xk) else 0) =
        (∑ ya : Qubit, gA (a₁, k) (ya, i) * u ya) *
          (star (u xa) * star (gA (a₂, l) (xa, j))) * τ b₁ b₂ := by
      intro xa
      rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single j]
        · simp only [if_true]
          have hY : ∀ ya : Qubit,
              ∑ yb : Qubit, ∑ yk : Label B,
                (if b₁ = yb then gA (a₁, k) (ya, yk) else 0) *
                  (u ya * star (u xa) * τ yb b₂ * matUnit i j yk j) =
              (gA (a₁, k) (ya, i) * u ya) * (star (u xa) * τ b₁ b₂) := by
            intro ya
            rw [Finset.sum_eq_single b₁]
            · rw [Finset.sum_eq_single i]
              · simp [matUnit]; ring
              · intro yk _ hyk; simp [matUnit, hyk]
              · intro hm; exact (hm (Finset.mem_univ i)).elim
            · intro yb _ hyb
              apply Finset.sum_eq_zero; intro yk _; simp [hyb.symm]
            · intro hm; exact (hm (Finset.mem_univ b₁)).elim
          simp only [hY, ← Finset.sum_mul]
          ring
        · intro xk _ hxk
          have hz : (∑ ya : Qubit, ∑ yb : Qubit, ∑ yk : Label B,
              (if b₁ = yb then gA (a₁, k) (ya, yk) else 0) *
                (u ya * star (u xa) * τ yb b₂ * matUnit i j yk xk)) = 0 := by
            apply Finset.sum_eq_zero; intro ya _
            apply Finset.sum_eq_zero; intro yb _
            apply Finset.sum_eq_zero; intro yk _
            simp [matUnit, hxk]
          rw [hz, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      · intro xb _ hxb
        apply Finset.sum_eq_zero; intro xk _
        simp [hxb.symm]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    simp only [hX]
    rw [← Finset.sum_mul, ← Finset.mul_sum, star_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro xa _
    rw [star_mul]
  have hL : (∑ ya : Qubit, gA (a₁, k) (ya, i) * u ya) = αi a₁ * mi k := by
    simpa [letterACol, localLetterBlock, Matrix.mulVec, dotProduct] using hi a₁ k
  have hR : (∑ xa : Qubit, gA (a₂, l) (xa, j) * u xa) = αj a₂ * mj l := by
    simpa [letterACol, localLetterBlock, Matrix.mulVec, dotProduct] using hj a₂ l
  have hMain :
      (∑ xa : Qubit, ∑ xb : Qubit, ∑ xk : Label B,
        (∑ y : Whole (Label B),
          (if b₁ = y.1.2 then gA (a₁, k) (y.1.1, y.2) else 0) *
            (u y.1.1 * star (u xa) * τ y.1.2 xb * matUnit i j y.2 xk)) *
          star (if b₂ = xb then gA (a₂, l) (xa, xk) else 0)) =
      (αi a₁ * star (αj a₂) * τ b₁ b₂) * (mi k * star (mj l)) := by
    have hYrew : ∀ xa xb xk,
        (∑ y : Whole (Label B),
          (if b₁ = y.1.2 then gA (a₁, k) (y.1.1, y.2) else 0) *
            (u y.1.1 * star (u xa) * τ y.1.2 xb * matUnit i j y.2 xk)) =
        ∑ ya : Qubit, ∑ yb : Qubit, ∑ yk : Label B,
          (if b₁ = yb then gA (a₁, k) (ya, yk) else 0) *
            (u ya * star (u xa) * τ yb xb * matUnit i j yk xk) := by
      intro xa xb xk
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [hYrew]
    rw [hSum, hL, hR, star_mul]
    ring
  simpa only [Fintype.sum_prod_type] using hMain

private theorem rank1_noncollinear_linIndep (α β : Qubit → ℂ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hNonCol : ¬ ∃ c : ℂ, β = c • α) :
    LinearIndependent ℂ ![Matrix.vecMulVec α (star β), Matrix.vecMulVec β (star α)] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  change c 0 • Matrix.vecMulVec α (star β) + c 1 • Matrix.vecMulVec β (star α) = 0 at hc
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hEq := congrArg (fun M : QMat => M *ᵥ α) hc
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec] at hEq
    have hL : Matrix.vecMulVec α (star β) *ᵥ α = (∑ a : Qubit, star (β a) * α a) • α := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _; ring
    have hR : Matrix.vecMulVec β (star α) *ᵥ α = (∑ a : Qubit, star (α a) * α a) • β := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [hL, hR, smul_smul, smul_smul] at hEq
    have hDen : c 1 * ∑ a : Qubit, star (α a) * α a ≠ 0 :=
      mul_ne_zero h1 (qubit_vec_inner_self_ne_zero hα)
    apply hNonCol
    refine ⟨-(c 0 * ∑ a : Qubit, star (β a) * α a) / (c 1 * ∑ a : Qubit, star (α a) * α a), ?_⟩
    have h2 : (c 1 * ∑ a : Qubit, star (α a) * α a) • β =
        (-(c 0 * ∑ a : Qubit, star (β a) * α a)) • α := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right hEq
    calc
      β = (c 1 * ∑ a : Qubit, star (α a) * α a)⁻¹ •
            ((c 1 * ∑ a : Qubit, star (α a) * α a) • β) := by
        rw [smul_smul, inv_mul_cancel₀ hDen, one_smul]
      _ = _ := by rw [h2, smul_smul, div_eq_inv_mul]
  have hc0 : c 0 = 0 := by
    rw [hc1, zero_smul, add_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right (vecMulVec_ne_zero hα hβ)
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

omit [DecidableEq B] [Nonempty B] in
private theorem activeMatterReadout_add (g : LocalGate B) (σ : QMat) (X Y : BusMat B) :
    activeMatterReadout g σ (X + Y) =
      activeMatterReadout g σ X + activeMatterReadout g σ Y := by
  ext p q
  simp only [activeMatterReadout, partialTraceRight, Matrix.kronecker_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.add_apply, Finset.sum_add_distrib]

omit [DecidableEq B] [Nonempty B] in
private theorem activeMatterReadout_smul (g : LocalGate B) (σ : QMat) (c : ℂ) (X : BusMat B) :
    activeMatterReadout g σ (c • X) = c • activeMatterReadout g σ X := by
  ext p q
  simp only [activeMatterReadout, partialTraceRight, Matrix.kronecker_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- **Exact Two-Site `BA` Separability Law (uniform in `B`, ZERO assumptions on Bob `gB`!):**
For `ctx.T = localLiftB gB * localLiftA gA` under any single-edge Hermitian `H`, whenever
`∀ i ≠ j, letterAGram gA u u i j = 0`, Law L3 on `ctx.T` forces either vanishing of the edge
readout (non-collinear Alice rays) or exact Alice-ray factorization of the 2×2 edge block
(collinear Alice rays), yielding `IsPSDProductSum` for EVERY positive mediator input `X`! -/
theorem onePure_two_site_BA_isPSDProductSum (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hEdgeNe : i₀ ≠ j₀) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (gA gB : LocalGate B) (hAMem : localLiftA gA ∈ ctx.G)
    (hT : ctx.T = localLiftB gB * localLiftA gA)
    (hAllOrth : ∀ i j : Label B, i ≠ j → letterAGram gA u u i j = 0)
    (X : BusMat B) (hX : X.PosSemidef) :
    IsPSDProductSum (terminalMatter ctx X) := by
  have hgAU : gAᴴ * gA = 1 := (localLiftA_unitary_of_mem ctx gA hAMem).1
  -- All `2|B|` subspaces have `finrank = 1`
  have hAllDim1 : ∀ i : Label B, Module.finrank ℂ (letterASubspace gA u i) = 1 := by
    have hOrth : ∀ i j, i ≠ j → ∀ v ∈ letterASubspace gA u i, ∀ w ∈ letterASubspace gA u j,
        busInner v w = 0 := fun i j hij =>
      (letterAGram_eq_zero_iff_subspace_orth gA u u i j).mp (hAllOrth i j hij)
    have hSumLe := orth_submodules_finrank_sum_le (fun i => letterASubspace gA u i) hOrth
    have hGe1 : ∀ i : Label B, 1 ≤ Module.finrank ℂ (letterASubspace gA u i) := fun i =>
      (letterASubspace_finrank_bounds gA hgAU u hu i).1
    intro i
    by_contra hne1
    have hge2 : 2 ≤ Module.finrank ℂ (letterASubspace gA u i) := by
      have := hGe1 i; omega
    have hStrict : Fintype.card (Label B) < ∑ j : Label B, Module.finrank ℂ (letterASubspace gA u j) := by
      calc
        Fintype.card (Label B) = ∑ _j : Label B, (1 : ℕ) := by simp
        _ < ∑ j : Label B, Module.finrank ℂ (letterASubspace gA u j) :=
          Finset.sum_lt_sum (fun j _ => hGe1 j) ⟨i, Finset.mem_univ i, by omega⟩
    exact (not_le_of_gt hStrict) hSumLe
  have hProd (i : Label B) := letterACol_product_of_finrank_eq_one gA u i (hAllDim1 i)
  choose α m hmNorm _ hαm using hProd
  have hαNe (i : Label B) : α i ≠ 0 := by
    intro h0
    have h1 := (letterASubspace_finrank_bounds gA hgAU u hu i).1
    have hcol0 : ∀ a, letterACol gA u i a = 0 := by
      intro a; funext k; simp [hαm i a k, h0]
    have hbot : letterASubspace gA u i = ⊥ := by
      rw [letterASubspace, hcol0 0, hcol0 1]; simp
    rw [hbot, finrank_bot] at h1
    omega
  -- Exact readout of `ctx.T = localLiftB gB * localLiftA gA` on every matrix unit `matUnit i j`:
  have hUnitReadout (i j : Label B) :
      nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i j) =
        Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ
          activeMatterReadout gB τ (Matrix.vecMulVec (m i) (star (m j))) := by
    change partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ matUnit i j) * ctx.Tᴴ) = _
    rw [hT, hω]
    have hConj :
        (localLiftB gB * localLiftA gA) * ((Matrix.vecMulVec u (star u) ⊗ₖ τ) ⊗ₖ matUnit i j) *
            (localLiftB gB * localLiftA gA)ᴴ =
          localLiftB gB * ((Matrix.vecMulVec (α i) (star (α j)) ⊗ₖ τ) ⊗ₖ
            Matrix.vecMulVec (m i) (star (m j))) * (localLiftB gB)ᴴ := by
      calc
        _ = localLiftB gB * (localLiftA gA * ((Matrix.vecMulVec u (star u) ⊗ₖ τ) ⊗ₖ matUnit i j) *
              (localLiftA gA)ᴴ) * (localLiftB gB)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [localLiftA_product_conj_unit gA u τ i j (α i) (α j) (m i) (m j) (hαm i) (hαm j)]
    rw [hConj]
    exact siteB_product_readout gB (Matrix.vecMulVec (α i) (star (α j))) τ
      (Matrix.vecMulVec (m i) (star (m j)))
  -- Decompose `terminalMatter ctx X` into diagonal terms + `{i₀, j₀}` off-diagonal terms
  have hDecomp :
      terminalMatter ctx X =
        (∑ i : Label B, X i i • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i i)) +
        X i₀ j₀ • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i₀ j₀) +
        X j₀ i₀ • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit j₀ i₀) := by
    let Y : BusMat B :=
      (∑ i : Label B, X i i • matUnit i i) +
        X i₀ j₀ • matUnit i₀ j₀ + X j₀ i₀ • matUnit j₀ i₀
    have hDiffKer : InQuantumShadowKernel ctx.ω.matrix ctx.T (X - Y) := by
      apply (hKer _).mpr
      constructor
      · intro k
        have hDiagY : Y k k = X k k := by
          simp only [Y, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            matUnit]
          have h1 : (∑ i : Label B, X i i * if k = i ∧ k = i then (1 : ℂ) else 0) = X k k := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro i _ hi; simp [hi.symm]
            · intro hm; exact (hm (Finset.mem_univ k)).elim
          have h2 : (if k = i₀ ∧ k = j₀ then (1 : ℂ) else 0) = 0 := by
            by_cases hk : k = i₀
            · subst hk; simp [hEdgeNe]
            · simp [hk]
          have h3 : (if k = j₀ ∧ k = i₀ then (1 : ℂ) else 0) = 0 := by
            by_cases hk : k = j₀
            · subst hk; simp [hEdgeNe.symm]
            · simp [hk]
          rw [h1, h2, h3]
          ring
        simp [hDiagY]
      · have hTr : (H * (X - Y)).trace = 0 := by
          rw [Matrix.trace, Finset.sum_eq_zero]
          intro r _
          rw [Matrix.diag_apply, Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro s _
          by_cases hrs : r = s
          · subst hrs; rw [hDiag r, zero_mul]
          · by_cases hHrs : H r s = 0
            · rw [hHrs, zero_mul]
            · have hXY : (X - Y) s r = 0 := by
                rcases hSingle s r (Ne.symm hrs) hHrs with ⟨hs, hr⟩ | ⟨hs, hr⟩
                · rw [hs, hr]
                  simp only [Y, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
                    Matrix.smul_apply, smul_eq_mul, matUnit]
                  have hd0 : (∑ i : Label B, X i i * if i₀ = i ∧ j₀ = i then (1 : ℂ) else 0) = 0 := by
                    apply Finset.sum_eq_zero; intro i _
                    by_cases hi : i₀ = i
                    · subst hi; simp [hEdgeNe.symm]
                    · simp [hi]
                  rw [hd0]
                  simp [hEdgeNe, hEdgeNe.symm]
                · rw [hs, hr]
                  simp only [Y, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
                    Matrix.smul_apply, smul_eq_mul, matUnit]
                  have hd0 : (∑ i : Label B, X i i * if j₀ = i ∧ i₀ = i then (1 : ℂ) else 0) = 0 := by
                    apply Finset.sum_eq_zero; intro i _
                    by_cases hi : j₀ = i
                    · subst hi; simp [hEdgeNe]
                    · simp [hi]
                  rw [hd0]
                  simp [hEdgeNe, hEdgeNe.symm]
              rw [hXY, mul_zero]
        exact hTr
    have hAnn := (ctx.hAnn ctx.T ctx.hT_mem _ hDiffKer).1
    change nativeMatterReadout ctx.T ctx.ω.matrix (X - Y) = 0 at hAnn
    rw [nativeMatterReadout_sub, sub_eq_zero] at hAnn
    have hReadAdd (A C : BusMat B) :
        nativeMatterReadout ctx.T ctx.ω.matrix (A + C) =
          nativeMatterReadout ctx.T ctx.ω.matrix A + nativeMatterReadout ctx.T ctx.ω.matrix C := by
      ext p q
      simp only [nativeMatterReadout, partialTraceRight, Matrix.kronecker_add, Matrix.mul_add,
        Matrix.add_mul, Matrix.add_apply, Finset.sum_add_distrib]
    have hReadSum :
        nativeMatterReadout ctx.T ctx.ω.matrix (∑ i : Label B, X i i • matUnit i i) =
          ∑ i : Label B, X i i • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i i) := by
      have hGen (s : Finset (Label B)) :
          nativeMatterReadout ctx.T ctx.ω.matrix (∑ i ∈ s, X i i • matUnit i i) =
            ∑ i ∈ s, X i i • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i i) := by
        induction s using Finset.induction_on with
        | empty =>
          ext p q; simp [nativeMatterReadout, partialTraceRight]
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hReadAdd, nativeMatterReadout_smul, ih]
      exact hGen Finset.univ
    change nativeMatterReadout ctx.T ctx.ω.matrix X = _
    rw [hAnn]
    dsimp only [Y]
    rw [hReadAdd, hReadAdd, hReadSum, nativeMatterReadout_smul, nativeMatterReadout_smul]
  have hDiagNonneg (i : Label B) : 0 ≤ (X i i).re ∧ (X i i).im = 0 := by
    have hv := hX.dotProduct_mulVec_nonneg (Pi.single i (1 : ℂ))
    have hEq : dotProduct (star (Pi.single i (1 : ℂ))) (X *ᵥ Pi.single i (1 : ℂ)) = X i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hEq] at hv
    exact ⟨(Complex.nonneg_iff.mp hv).1, (Complex.nonneg_iff.mp hv).2.symm⟩
  have hDiagPsd (i : Label B) :
      (X i i • activeMatterReadout gB τ (Matrix.vecMulVec (m i) (star (m i)))).PosSemidef := by
    have hEq : X i i = ((X i i).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact (hDiagNonneg i).2)
    rw [hEq]
    exact (partialTraceRight_posSemidef
      ((hτ.kronecker (Matrix.posSemidef_vecMulVec_self_star (m i))).mul_mul_conjTranspose_same gB)).smul
        (by exact_mod_cast (hDiagNonneg i).1)
  -- Split on collinearity of `α i₀` and `α j₀`!
  by_cases hCol : ∃ c : ℂ, α j₀ = c • α i₀
  · -- Case A (Collinear): `α j₀ = c • α i₀` ⇒ `|α i₀⟩⟨α i₀|` factors outside the ENTIRE 2×2 edge block!
    rcases hCol with ⟨c, hc⟩
    let Off := {i : Label B // i ≠ i₀ ∧ i ≠ j₀}
    -- Build the 2-column matrix `V : Label B → Label B → ℂ` mapping `i₀ ↦ m i₀`, `j₀ ↦ c • m j₀`, others `0`
    let V : BusMat B := fun k r => if r = i₀ then m i₀ k else if r = j₀ then c * m j₀ k else 0
    let EdgeBus : BusMat B := V * X * Vᴴ
    have hEdgeBusPsd : EdgeBus.PosSemidef := hX.mul_mul_conjTranspose_same V
    have hEdgeBusEq :
        EdgeBus =
          X i₀ i₀ • Matrix.vecMulVec (m i₀) (star (m i₀)) +
          (c * star c * X j₀ j₀) • Matrix.vecMulVec (m j₀) (star (m j₀)) +
          (star c * X i₀ j₀) • Matrix.vecMulVec (m i₀) (star (m j₀)) +
          (c * X j₀ i₀) • Matrix.vecMulVec (m j₀) (star (m i₀)) := by
      ext k l
      simp only [EdgeBus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, V]
      have hSumR (q : Label B) :
          ∑ r : Label B, (if r = i₀ then m i₀ k else if r = j₀ then c * m j₀ k else 0) * X r q =
            m i₀ k * X i₀ q + (c * m j₀ k) * X j₀ q := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hEdgeNe.symm, Finset.mem_univ j₀⟩)]
        have hRest : ∑ r ∈ (Finset.univ.erase i₀).erase j₀,
            (if r = i₀ then m i₀ k else if r = j₀ then c * m j₀ k else 0) * X r q = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          have hrj : r ≠ j₀ := (Finset.mem_erase.mp hr).1
          have hri : r ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [hri, hrj]
        rw [hRest, add_zero]
        simp [hEdgeNe.symm]
      simp_rw [hSumR]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hEdgeNe.symm, Finset.mem_univ j₀⟩)]
      have hRest2 : ∑ q ∈ (Finset.univ.erase i₀).erase j₀,
          (m i₀ k * X i₀ q + c * m j₀ k * X j₀ q) *
            star (if q = i₀ then m i₀ l else if q = j₀ then c * m j₀ l else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hqj : q ≠ j₀ := (Finset.mem_erase.mp hq).1
        have hqi : q ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
        simp [hqi, hqj]
      rw [hRest2, add_zero]
      simp only [if_true, if_neg hEdgeNe.symm, star_mul]
      ring
    have hEdgeBlockEq :
        X i₀ i₀ • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i₀ i₀) +
        X j₀ j₀ • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit j₀ j₀) +
        X i₀ j₀ • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i₀ j₀) +
        X j₀ i₀ • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit j₀ i₀) =
          Matrix.vecMulVec (α i₀) (star (α i₀)) ⊗ₖ activeMatterReadout gB τ EdgeBus := by
      rw [hUnitReadout i₀ i₀, hUnitReadout j₀ j₀, hUnitReadout i₀ j₀, hUnitReadout j₀ i₀,
        hc, hEdgeBusEq, activeMatterReadout_add, activeMatterReadout_add, activeMatterReadout_add,
        activeMatterReadout_smul, activeMatterReadout_smul, activeMatterReadout_smul,
        activeMatterReadout_smul, Matrix.kronecker_add, Matrix.kronecker_add, Matrix.kronecker_add]
      have h1 : Matrix.vecMulVec (c • α i₀) (star (c • α i₀)) =
          (c * star c) • Matrix.vecMulVec (α i₀) (star (α i₀)) := by
        ext p q
        simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
          smul_eq_mul, star_mul]
        ring
      have h2 : Matrix.vecMulVec (α i₀) (star (c • α i₀)) =
          star c • Matrix.vecMulVec (α i₀) (star (α i₀)) := by
        ext p q
        simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
          smul_eq_mul, star_mul]
        ring
      have h3 : Matrix.vecMulVec (c • α i₀) (star (α i₀)) =
          c • Matrix.vecMulVec (α i₀) (star (α i₀)) := by
        ext p q
        simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, Pi.star_apply,
          smul_eq_mul]
        ring
      rw [h1, h2, h3]
      simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      have hc1 : X j₀ j₀ * (c * star c) = c * star c * X j₀ j₀ := by ring
      have hc2 : X i₀ j₀ * star c = star c * X i₀ j₀ := by ring
      have hc3 : X j₀ i₀ * c = c * X j₀ i₀ := by ring
      rw [hc1, hc2, hc3]
    have hSumSplit :
        (∑ i : Label B, X i i • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i i)) =
          X i₀ i₀ • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i₀ i₀) +
          X j₀ j₀ • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit j₀ j₀) +
          ∑ x : Off, X x.1 x.1 • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit x.1 x.1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hEdgeNe.symm, Finset.mem_univ j₀⟩)]
      rw [← add_assoc]
      congr 1
      symm
      refine Finset.sum_nbij (fun x : Off => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩
      · intro x _ y _ hxy; exact Subtype.ext hxy
      · intro i hi
        have hj : i ≠ j₀ := (Finset.mem_erase.mp hi).1
        have hi' : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        exact ⟨⟨i, hi', hj⟩, Finset.mem_univ _, rfl⟩
      · intro x _; rfl
    let A : Option Off → QMat
      | none => Matrix.vecMulVec (α i₀) (star (α i₀))
      | some x => Matrix.vecMulVec (α x.1) (star (α x.1))
    let C : Option Off → QMat
      | none => activeMatterReadout gB τ EdgeBus
      | some x => X x.1 x.1 • activeMatterReadout gB τ (Matrix.vecMulVec (m x.1) (star (m x.1)))
    refine ⟨Option Off, inferInstance, A, C, ?_, ?_, ?_⟩
    · intro r; cases r <;> exact Matrix.posSemidef_vecMulVec_self_star _
    · intro r
      cases r with
      | none => exact partialTraceRight_posSemidef ((hτ.kronecker hEdgeBusPsd).mul_mul_conjTranspose_same gB)
      | some x => exact hDiagPsd x.1
    · rw [hDecomp, hSumSplit, Fintype.sum_option]
      have hOffEq :
          ∑ x : Off, X x.1 x.1 • nativeMatterReadout ctx.T ctx.ω.matrix (matUnit x.1 x.1) =
            ∑ x : Off, A (some x) ⊗ₖ C (some x) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hUnitReadout x.1 x.1, ← Matrix.kronecker_smul]
      rw [hOffEq, ← hEdgeBlockEq]
      abel
  · -- Case B (Non-collinear): L3 on `ctx.T` forces the edge off-diagonal readout to vanish!
    have hInd := rank1_noncollinear_linIndep (α i₀) (α j₀) (hαNe i₀) (hαNe j₀) hCol
    have hL3 := onePure_edge_readout_hermitian ctx H hH hKer ctx.T ctx.hT_mem i₀ j₀ hEdgeNe
    rw [hUnitReadout i₀ j₀] at hL3
    let Q := activeMatterReadout gB τ (Matrix.vecMulVec (m i₀) (star (m j₀)))
    have hAdjRay : (Matrix.vecMulVec (α i₀) (star (α j₀)))ᴴ =
        Matrix.vecMulVec (α j₀) (star (α i₀)) := by
      ext p q; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    have hSum0 :
        Matrix.vecMulVec (α i₀) (star (α j₀)) ⊗ₖ ((-H i₀ j₀) • Q) +
        Matrix.vecMulVec (α j₀) (star (α i₀)) ⊗ₖ (star (H i₀ j₀) • Qᴴ) = 0 := by
      have h1 : (H i₀ j₀ • (Matrix.vecMulVec (α i₀) (star (α j₀)) ⊗ₖ Q))ᴴ -
          H i₀ j₀ • (Matrix.vecMulVec (α i₀) (star (α j₀)) ⊗ₖ Q) = 0 := sub_eq_zero.mpr hL3
      have hNegK (A C : QMat) : -(A ⊗ₖ C) = A ⊗ₖ (-C) := by
        ext ⟨p, r⟩ ⟨q, s⟩; simp [Matrix.kroneckerMap_apply]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, hAdjRay,
        ← Matrix.kronecker_smul, ← Matrix.kronecker_smul, sub_eq_add_neg, hNegK,
        ← neg_smul, add_comm] at h1
      exact h1
    have hQ0 : Q = 0 :=
      (smul_eq_zero.mp (kronecker_linIndep_two_right hInd hSum0).1).resolve_left (neg_ne_zero.mpr hEdge)
    have hZeroIJ : nativeMatterReadout ctx.T ctx.ω.matrix (matUnit i₀ j₀) = 0 := by
      rw [hUnitReadout i₀ j₀]
      change Matrix.vecMulVec (α i₀) (star (α j₀)) ⊗ₖ Q = 0
      rw [hQ0, Matrix.kronecker_zero]
    have hZeroJI : nativeMatterReadout ctx.T ctx.ω.matrix (matUnit j₀ i₀) = 0 := by
      rw [← matUnit_conjTranspose i₀ j₀,
        ← nativeMatterReadout_conjTranspose ctx.T ctx.ω.matrix ctx.ω.positive.isHermitian.eq,
        hZeroIJ, Matrix.conjTranspose_zero]
    rw [hDecomp, hZeroIJ, hZeroJI, smul_zero, smul_zero, add_zero, add_zero]
    refine ⟨Label B, inferInstance,
      fun i => Matrix.vecMulVec (α i) (star (α i)),
      fun i => X i i • activeMatterReadout gB τ (Matrix.vecMulVec (m i) (star (m i))),
      fun i => Matrix.posSemidef_vecMulVec_self_star (α i), hDiagPsd, ?_⟩
    apply Finset.sum_congr rfl
    intro i _
    rw [hUnitReadout i i, ← Matrix.kronecker_smul]

/-- **Genuine Two-Site `BA` Word PPT Closure (uniform in EVERY finite nonempty `B`):**
For any `word = as.map siteA ++ bs.map siteB` (so `localCircuit word = localLiftB gB * localLiftA gA`
— Bob acts after Alice!), with arbitrary Bob letters `bs`, single cross-order edge Hermitian `H`,
and one clock order fixing `u`'s ray, `terminalMatter ctx X` is PPT for every positive input `X`. -/
theorem onePure_two_site_BA_word_ppt (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (c : Qubit) (z : ℂ) (hFixed : ctx.LA c *ᵥ u = z • u)
    (as bs : List (LocalGate B))
    (hT : ctx.T = localCircuit (as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB))
    (hLetters : ∀ l ∈ as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB, l.toMatrix ∈ ctx.G)
    (X : BusMat B) (hX : X.PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx X)).PosSemidef := by
  have hAMem : localCircuit (as.map LocalLetter.siteA) ∈ ctx.G :=
    list_siteA_prod_mem ctx as fun g hg =>
      hLetters (LocalLetter.siteA g) (List.mem_append_left _ (List.mem_map_of_mem hg))
  rw [localCircuit_append, localCircuit_siteA_map, localCircuit_siteB_map] at hT
  rw [localCircuit_siteA_map] at hAMem
  have hAllOrth := onePure_letterA_all_orth_of_fixed_clock_cross_edge ctx u hu τ hτ hτne hω
    H hH hDiag hKer i₀ j₀ hCross hEdge hSingle c z hFixed _ hAMem
  exact isPSDProductSum_ppt
    (onePure_two_site_BA_isPSDProductSum ctx u hu τ hτ hω H hH hDiag hKer
      i₀ j₀ (fun h => hCross (congrArg Prod.fst h)) hEdge hSingle _ _ hAMem hT hAllOrth X hX)

/-- **Native Threshold Exclusion for Genuine Two-Site `BA` Words (uniform in `B`):** -/
theorem quantum_strict_b2_r1_1b_BA_not_gie (m : Model) (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (c : Qubit) (z : ℂ) (hFixed : ctx.LA c *ᵥ u = z • u)
    (as bs : List (LocalGate B))
    (hT : ctx.T = localCircuit (as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB))
    (hLetters : ∀ l ∈ as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB, l.toMatrix ∈ ctx.G)
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [hOut]
  exact onePure_two_site_BA_word_ppt ctx u hu τ hτ hτne hω H hH hDiag hKer
    i₀ j₀ hCross hEdge hSingle c z hFixed as bs hT hLetters ρ.matrix ρ.positive

/-- **Unified 2-Block Two-Site Word Closure (`AB` OR `BA`, uniform in `B`):**
Closes every two-site word with at most one site switch (`as ++ bs` OR `bs ++ as`),
including all single-site words when either list is empty! -/
theorem quantum_strict_b2_r1_1b_two_block_not_gie (m : Model) (ctx : QuantumContext B)
    (u : Qubit → ℂ) (hu : u ≠ 0) (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0)
    (hω : ctx.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ)
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (c : Qubit) (z : ℂ) (hFixed : ctx.LA c *ᵥ u = z • u)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hLetters : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTwoBlock :
      (∃ as bs : List (LocalGate B),
        word = bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA) ∨
      (∃ as bs : List (LocalGate B),
        word = as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB))
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  rcases hTwoBlock with ⟨as, bs, rfl⟩ | ⟨as, bs, rfl⟩
  · exact quantum_strict_b2_r1_1b_AB_not_gie m ctx u hu τ hτ hτne hω H hH hDiag hKer
      i₀ j₀ hCross hEdge hSingle c z hFixed as bs hT hLetters ρ hOut
  · exact quantum_strict_b2_r1_1b_BA_not_gie m ctx u hu τ hτ hτne hω H hH hDiag hKer
      i₀ j₀ hCross hEdge hSingle c z hFixed as bs hT hLetters ρ hOut

omit [Nonempty B] in
private theorem swapWholeMatrix_localLiftB' (h : LocalGate B) :
    swapWholeMatrix (localLiftB h) = localLiftA h := by
  have h1 := congrArg swapWholeMatrix (swapWholeMatrix_localLiftA h)
  simpa only [swapWholeMatrix_involutive] using h1.symm

private theorem isPSDProductSum_of_swap {R : Matter}
    (hSwap : IsPSDProductSum (swapPathMatrix R)) : IsPSDProductSum R := by
  rcases hSwap with ⟨ι, hFin, A, C, hA, hC, hEq⟩
  refine ⟨ι, hFin, C, A, hC, hA, ?_⟩
  have h := congrArg swapPathMatrix hEq
  rw [swapPathMatrix_involutive] at h
  rw [h]
  ext ⟨a, b⟩ ⟨p, q⟩
  simp [swapPathMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm]

private theorem swap_terminalMatter (ctx : QuantumContext B) (X : BusMat B) :
    swapPathMatrix (terminalMatter ctx X) = terminalMatter ctx.swap X := by
  have h1 : swapWholeMatrix (ctx.ω.matrix ⊗ₖ X) = ctx.swap.ω.matrix ⊗ₖ X := rfl
  have h2 (Y : Gate B) : swapPathMatrix (partialTraceRight Y) = partialTraceRight (swapWholeMatrix Y) := rfl
  change swapPathMatrix (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ)) =
    partialTraceRight (swapWholeMatrix ctx.T * (ctx.swap.ω.matrix ⊗ₖ X) * (swapWholeMatrix ctx.T)ᴴ)
  rw [h2, swapWholeMatrix_mul, swapWholeMatrix_mul, swapWholeMatrix_conjTranspose, h1]

omit [Nonempty B] in
private theorem localCircuit_swap_siteA (as : List (LocalGate B)) :
    swapWholeMatrix (localCircuit (as.map LocalLetter.siteA)) =
      localCircuit (as.map LocalLetter.siteB) := by
  induction as with
  | nil =>
    ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
    simp [localCircuit, swapWholeMatrix, swapWholeEquiv, Matrix.one_apply, Prod.mk.injEq, and_comm]
  | cons g rest ih =>
    change swapWholeMatrix (localCircuit (rest.map LocalLetter.siteA) * localLiftA g) =
      localCircuit (rest.map LocalLetter.siteB) * localLiftB g
    rw [swapWholeMatrix_mul, ih, swapWholeMatrix_localLiftA]

omit [Nonempty B] in
private theorem localCircuit_swap_siteB (bs : List (LocalGate B)) :
    swapWholeMatrix (localCircuit (bs.map LocalLetter.siteB)) =
      localCircuit (bs.map LocalLetter.siteA) := by
  induction bs with
  | nil =>
    ext ⟨⟨a, b⟩, i⟩ ⟨⟨c, d⟩, j⟩
    simp [localCircuit, swapWholeMatrix, swapWholeEquiv, Matrix.one_apply, Prod.mk.injEq, and_comm]
  | cons h rest ih =>
    change swapWholeMatrix (localCircuit (rest.map LocalLetter.siteB) * localLiftB h) =
      localCircuit (rest.map LocalLetter.siteA) * localLiftA h
    rw [swapWholeMatrix_mul, ih, swapWholeMatrix_localLiftB']

/-- **Mixed–Pure Orientation Mirror (`τ ⊗ |u⟩⟨u|`, uniform in `B`):**
Closes every 2-block two-site word (`AB` or `BA`) in the mixed–pure orientation via
`QuantumContext.swap` transport. -/
theorem quantum_strict_b2_r1_1b_mixedPure_two_block_not_gie (m : Model) (ctx : QuantumContext B)
    (τ : QMat) (hτ : τ.PosSemidef) (hτne : τ ≠ 0) (u : Qubit → ℂ) (hu : u ≠ 0)
    (hω : ctx.ω.matrix = τ ⊗ₖ Matrix.vecMulVec u (star u))
    (H : BusMat B) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKer : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (i₀ j₀ : Label B) (hCross : i₀.1 ≠ j₀.1) (hEdge : H i₀ j₀ ≠ 0)
    (hSingle : ∀ i j, i ≠ j → H j i ≠ 0 → (i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀))
    (c : Qubit) (z : ℂ) (hFixed : ctx.LB c *ᵥ u = z • u)
    (word : List (LocalLetter B)) (hT : ctx.T = localCircuit word)
    (hLetters : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hTwoBlock :
      (∃ as bs : List (LocalGate B),
        word = bs.map LocalLetter.siteB ++ as.map LocalLetter.siteA) ∨
      (∃ as bs : List (LocalGate B),
        word = as.map LocalLetter.siteA ++ bs.map LocalLetter.siteB))
    (ρ : Density (Label B))
    (hOut : (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
      terminalMatter ctx ρ.matrix) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  have hωSwap : ctx.swap.ω.matrix = Matrix.vecMulVec u (star u) ⊗ₖ τ := by
    change swapPathMatrix ctx.ω.matrix = _
    rw [hω, swapPathMatrix_kronecker]
  have hKerSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := by
    intro X
    rw [inQuantumShadowKernel_swap_iff ctx X, hKer X]
  apply not_gie_of_ppt_return m
  rw [hOut]
  apply isPSDProductSum_ppt
  apply isPSDProductSum_of_swap
  rw [swap_terminalMatter]
  rcases hTwoBlock with ⟨as, bs, rfl⟩ | ⟨as, bs, rfl⟩
  · have hTSwap : ctx.swap.T =
        localCircuit (bs.map LocalLetter.siteA ++ as.map LocalLetter.siteB) := by
      change swapWholeMatrix ctx.T = _
      rw [hT, localCircuit_append, swapWholeMatrix_mul, localCircuit_swap_siteA,
        localCircuit_swap_siteB, ← localCircuit_append]
    have hBMemSwap : localCircuit (bs.map LocalLetter.siteA) ∈ ctx.swap.G := by
      apply list_siteA_prod_mem ctx.swap bs
      intro h hh
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      rw [swapWholeMatrix_localLiftA]
      exact hLetters (LocalLetter.siteB h) (List.mem_append_left _ (List.mem_map_of_mem hh))
    rw [localCircuit_append, localCircuit_siteA_map, localCircuit_siteB_map] at hTSwap
    rw [localCircuit_siteA_map] at hBMemSwap
    have hAllOrth := onePure_letterA_all_orth_of_fixed_clock_cross_edge ctx.swap u hu τ hτ hτne
      hωSwap H hH hDiag hKerSwap i₀ j₀ hCross hEdge hSingle c z hFixed _ hBMemSwap
    exact onePure_two_site_BA_isPSDProductSum ctx.swap u hu τ hτ hωSwap H hH hDiag hKerSwap
      i₀ j₀ (fun h => hCross (congrArg Prod.fst h)) hEdge hSingle _ _ hBMemSwap hTSwap
      hAllOrth ρ.matrix ρ.positive
  · have hTSwap : ctx.swap.T =
        localCircuit (as.map LocalLetter.siteB ++ bs.map LocalLetter.siteA) := by
      change swapWholeMatrix ctx.T = _
      rw [hT, localCircuit_append, swapWholeMatrix_mul, localCircuit_swap_siteA,
        localCircuit_swap_siteB, ← localCircuit_append]
    have hBMemSwap : localCircuit (bs.map LocalLetter.siteA) ∈ ctx.swap.G := by
      apply list_siteA_prod_mem ctx.swap bs
      intro h hh
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      rw [swapWholeMatrix_localLiftA]
      exact hLetters (LocalLetter.siteB h) (List.mem_append_right _ (List.mem_map_of_mem hh))
    rw [localCircuit_append, localCircuit_siteA_map, localCircuit_siteB_map] at hTSwap
    rw [localCircuit_siteA_map] at hBMemSwap
    have hAllOrth := onePure_letterA_all_orth_of_fixed_clock_cross_edge ctx.swap u hu τ hτ hτne
      hωSwap H hH hDiag hKerSwap i₀ j₀ hCross hEdge hSingle c z hFixed _ hBMemSwap
    change IsPSDProductSum (nativeMatterReadout ctx.swap.T ctx.swap.ω.matrix ρ.matrix)
    rw [hTSwap, hωSwap]
    exact onePure_two_site_AB_isPSDProductSum u τ hτ _ _ hAllOrth ρ.matrix ρ.positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR1OnePureLetterRigid
