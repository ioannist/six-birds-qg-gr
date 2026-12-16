import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4
import SixBirdsQGGR.Foundation.Negativity

/-!
# Literal-Circuit Structural Laws, 2-Round Gauge-Real PPT Closure, `r_op = 4` Clique-Support
Rigidity, and Exact `ℚ(i)` `⟨T, Tᴴ, D⟩` `FS13` Obstruction for `V2.V.ROWS.Q.2.IGGI_NOCROSS` Cell `C1`

Strictly additive child module importing frozen
`HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4.lean` and
`SixBirdsQGGR.Foundation.Negativity`, with ZERO edits to any frozen upstream file and ZERO extra
axioms.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open HeadlineShadowGQuantumB2NativeR2NoCrossPhaseDet
open HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast
open HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose
open HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4

private abbrev Label (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (Label B) (Label B)
private abbrev Gate (B : Type) := CMatrix (Whole (Label B)) (Whole (Label B))
private abbrev LocalGate (B : Type) := CMatrix (Qubit × Label B) (Qubit × Label B)
private abbrev Matter := CMatrix Path Path
private abbrev QMat := CMatrix Qubit Qubit

/-! ## Section 1: Universal 2-Round (1-Crossing) Gauge-Real Local-Circuit Unconditional PPT Closure -/

section TwoRoundGaugeRealPPT

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A bus matrix `H` is *gauge-real* if there exists a diagonal unitary phase vector `φ`
(`|φ i| = 1`) such that `D_φᴴ * H * D_φ = Hᵀ`, i.e. `star (φ i) * H i j * φ j = H j i`.
Equivalently, `H` is diagonally unitarily conjugate to a complex symmetric matrix (this holds for
every real-symmetric `H`, every single-edge Hermitian `H`, and every tree/forest Hermitian `H`). -/
def IsGaugeReal (H : BusMat B) : Prop :=
  ∃ φ : Label B → ℂ, (∀ i, star (φ i) * φ i = 1) ∧
    ∀ i j, star (φ i) * H i j * φ j = H j i

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every symmetric bus matrix (`Hᵀ = H`) is gauge-real with `φ ≡ 1`. -/
theorem isGaugeReal_of_transpose_eq (H : BusMat B) (hSym : ∀ i j, H i j = H j i) :
    IsGaugeReal H :=
  ⟨fun _ => 1, fun _ => by simp, fun i j => by simp [hSym i j]⟩

omit [Fintype B] [Nonempty B] in
/-- Every single-edge Hermitian bus matrix (`H i j = 0` outside `{(u, v), (v, u)}`) is gauge-real. -/
theorem isGaugeReal_of_singleEdge (H : BusMat B) (hH : H.IsHermitian)
    (u v : Label B) (huv : u ≠ v)
    (hOnly : ∀ i j, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u)) :
    IsGaugeReal H := by
  have hHji : ∀ x y, H y x = star (H x y) := fun x y => by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) x).symm
  by_cases hHuv : H u v = 0
  · refine ⟨fun _ => 1, fun _ => by simp, fun i j => ?_⟩
    have h0 : ∀ x y, H x y = 0 := by
      intro x y
      by_contra hne
      rcases hOnly x y hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne hHuv
      · exact hne (by rw [hHji y x, hHuv, star_zero])
    simp [h0]
  · have hHvuNe : H v u ≠ 0 := by
      rw [hHji u v]; exact star_ne_zero.mpr hHuv
    let α : ℂ := H u v / H v u
    have hαStar : star α = H v u / H u v := by
      have h1 : star (H u v) = H v u := (hHji u v).symm
      have h2 : star (H v u) = H u v := (hHji v u).symm
      simp only [α, star_div₀, h1, h2]
    have hαUnit : star α * α = 1 := by
      rw [hαStar]; dsimp only [α]; field_simp [hHuv, hHvuNe]
    let φ : Label B → ℂ := fun i => if i = u then α else 1
    refine ⟨φ, fun i => ?_, fun i j => ?_⟩
    · by_cases hi : i = u
      · simpa only [φ, hi, ↓reduceIte] using hαUnit
      · simp [φ, hi]
    · by_cases h1 : H i j = 0
      · have h2 : H j i = 0 := by rw [hHji i j, h1, star_zero]
        simp [h1, h2]
      · rcases hOnly i j h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [φ, ↓reduceIte, huv.symm, mul_one, hαStar]
          field_simp [hHuv]
        · simp only [φ, ↓reduceIte, huv.symm, star_one, one_mul, α]
          field_simp [hHvuNe]

/-- Gauge-twisted bus transpose `Γ_M^{(φ)}(X)_{i,j} := φ i * X j i * star (φ j)`. -/
def gaugeTranspose (φ : Label B → ℂ) (X : BusMat B) : BusMat B :=
  fun i j => φ i * X j i * star (φ j)

/-- For any gauge-real `H` (`φ`) and EVERY bus matrix `X`, `X - gaugeTranspose φ X` lies in
`InQuantumShadowKernel ctx.ω.matrix ctx.T`! -/
theorem sub_gaugeTranspose_mem_kernel (ctx : QuantumContext B)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (φ : Label B → ℂ) (hφUnit : ∀ i, star (φ i) * φ i = 1)
    (hφH : ∀ i j, star (φ i) * H i j * φ j = H j i)
    (X : BusMat B) :
    InQuantumShadowKernel ctx.ω.matrix ctx.T (X - gaugeTranspose φ X) := by
  rw [hKern]
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Matrix.sub_apply, gaugeTranspose]
    have h1 : φ i * star (φ i) = 1 := by rw [mul_comm]; exact hφUnit i
    calc X i i - φ i * X i i * star (φ i)
        = X i i - (φ i * star (φ i)) * X i i := by ring
      _ = 0 := by rw [h1, one_mul, sub_self]
  · rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gaugeTranspose]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    calc H i j * X j i
        = (star (φ j) * H j i * φ i) * X j i := by rw [hφH j i]
      _ = H j i * (φ i * X j i * star (φ j)) := by ring

omit [DecidableEq B] [Nonempty B] in
/-- Entrywise expansion of `partialTraceRight (localLiftB V * (ω ⊗ₖ X) * (localLiftB V)ᴴ)`. -/
private theorem partialTraceRight_localLiftB_apply (V : LocalGate B) (ω : Matter) (X : BusMat B)
    (a₁ b₁ a₂ b₂ : Qubit) :
    partialTraceRight (localLiftB V * (ω ⊗ₖ X) * (localLiftB V)ᴴ) (a₁, b₁) (a₂, b₂) =
      ∑ r : Label B, (V * (siteBSlice ω a₁ a₂ ⊗ₖ X) * Vᴴ) (b₁, r) (b₂, r) := by
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, siteBSlice]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
    HeadlineShadowGQFTExclusion.localLiftB_apply]
  have hLeft (p_a p_b : Qubit) (m : Label B) :
      (∑ x_a : Qubit, ∑ x_b : Qubit, ∑ i : Label B,
        ((if a₁ = x_a then (1 : ℂ) else 0) * V (b₁, r) (x_b, i)) *
          (ω (x_a, x_b) (p_a, p_b) * X i m)) =
      ∑ x_b : Qubit, ∑ i : Label B,
        V (b₁, r) (x_b, i) * (ω (a₁, x_b) (p_a, p_b) * X i m) := by
    rw [Finset.sum_eq_single a₁]
    · refine Finset.sum_congr rfl fun x_b _ => Finset.sum_congr rfl fun i _ => by simp
    · intro x_a _ hxa; refine Finset.sum_eq_zero fun x_b _ =>
        Finset.sum_eq_zero fun i _ => by simp [Ne.symm hxa]
    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
  simp_rw [hLeft]
  rw [Finset.sum_eq_single a₂]
  · simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
    refine Finset.sum_congr rfl fun p_b _ => Finset.sum_congr rfl fun m _ => by simp
  · intro p_a _ hpa
    refine Finset.sum_eq_zero fun p_b _ => Finset.sum_eq_zero fun m _ => by
      simp [Ne.symm hpa]
  · intro hm; exact (hm (Finset.mem_univ a₂)).elim

/-- On every `.siteB` letter `localLiftB V ∈ ctx.G` and gauge-real `H` (`φ`), the Bob-slice
readout `X ↦ ∑ r, (V * (siteBSlice ω a₁ a₂ ⊗ₖ X) * Vᴴ) (b₁, r) (b₂, r)` is invariant under
`gaugeTranspose φ`! -/
private theorem localLiftB_slice_gaugeTranspose_eq (ctx : QuantumContext B)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (φ : Label B → ℂ) (hφUnit : ∀ i, star (φ i) * φ i = 1)
    (hφH : ∀ i j, star (φ i) * H i j * φ j = H j i)
    (V : LocalGate B) (hV : localLiftB V ∈ ctx.G)
    (a₁ b₁ a₂ b₂ : Qubit) (X : BusMat B) :
    ∑ r : Label B, (V * (siteBSlice ctx.ω.matrix a₁ a₂ ⊗ₖ X) * Vᴴ) (b₁, r) (b₂, r) =
      ∑ r : Label B, (V * (siteBSlice ctx.ω.matrix a₁ a₂ ⊗ₖ gaugeTranspose φ X) * Vᴴ)
        (b₁, r) (b₂, r) := by
  have hAnn := (ctx.hAnn (localLiftB V) hV (X - gaugeTranspose φ X)
    (sub_gaugeTranspose_mem_kernel ctx H hKern φ hφUnit hφH X)).1
  have hEntry := congrFun (congrFun hAnn (a₁, b₁)) (a₂, b₂)
  rw [partialTraceRight_localLiftB_apply] at hEntry
  simp only [Matrix.zero_apply] at hEntry
  have hSub : ∀ r : Label B,
      (V * (siteBSlice ctx.ω.matrix a₁ a₂ ⊗ₖ (X - gaugeTranspose φ X)) * Vᴴ) (b₁, r) (b₂, r) =
      (V * (siteBSlice ctx.ω.matrix a₁ a₂ ⊗ₖ X) * Vᴴ) (b₁, r) (b₂, r) -
      (V * (siteBSlice ctx.ω.matrix a₁ a₂ ⊗ₖ gaugeTranspose φ X) * Vᴴ) (b₁, r) (b₂, r) := by
    intro r
    have hK : siteBSlice ctx.ω.matrix a₁ a₂ ⊗ₖ (X - gaugeTranspose φ X) =
        siteBSlice ctx.ω.matrix a₁ a₂ ⊗ₖ X -
        siteBSlice ctx.ω.matrix a₁ a₂ ⊗ₖ gaugeTranspose φ X := by
      ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩; simp [Matrix.kroneckerMap_apply, mul_sub]
    rw [hK, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  simp_rw [hSub, Finset.sum_sub_distrib] at hEntry
  exact sub_eq_zero.mp hEntry

/-- Helper: entrywise transpose of a PSD matrix is PSD. -/
private theorem posSemidef_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : CMatrix ι ι} (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    have h := congrFun (congrFun hM.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  · have hNN := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (star v)
    have hEq : star v ⬝ᵥ Mᵀ *ᵥ v = star (star v) ⬝ᵥ M *ᵥ (star v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply,
        star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hEq]
    exact hNN

/-- Helper: finite sum of PSD matrices is PSD. -/
private theorem posSemidef_finset_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → CMatrix ι ι) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  induction s using Finset.cons_induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

/-- Partial transpose on site `A` (`Γ_A`): `(a₁, b₁), (a₂, b₂) ↦ M (a₂, b₁) (a₁, b₂)`. -/
private def partialTransposeA (M : Matter) : Matter :=
  fun i j => M (j.1, i.2) (i.1, j.2)

private theorem partialTransposeA_eq_transpose_partialTranspose (M : Matter) :
    partialTransposeA M = (Classification.partialTranspose M)ᵀ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rfl

/-- For any separable two-qubit density matrix `ω`, `partialTransposeA ω` is PSD. -/
private theorem partialTransposeA_posSemidef_of_separable (ω : Matter)
    (hSep : Classification.SeparableMatrix ω) :
    (partialTransposeA ω).PosSemidef := by
  obtain ⟨n, p, α, β, hp, _, hω⟩ := hSep
  rw [hω]
  have hEq : partialTransposeA (∑ k : Fin n, p k • ((α k).matrix ⊗ₖ (β k).matrix)) =
      ∑ k : Fin n, p k • (((α k).matrix)ᵀ ⊗ₖ (β k).matrix) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [partialTransposeA, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.transpose_apply]
  rw [hEq]
  have hTerm : ∀ k : Fin n, (p k • (((α k).matrix)ᵀ ⊗ₖ (β k).matrix)).PosSemidef := fun k =>
    ((posSemidef_transpose (α k).positive).kronecker (β k).positive).smul (hp k)
  exact posSemidef_finset_sum Finset.univ _ fun k _ => hTerm k

omit [DecidableEq B] [Nonempty B] in
/-- Exact entrywise factorization of `localLiftB V * localLiftA U * (ω ⊗ₖ ρ) * (localLiftA U)ᴴ * (localLiftB V)ᴴ`
after tracing out the bus `M`. -/
private theorem partialTraceRight_twoRound_AB_apply (U V : LocalGate B) (ω : Matter) (ρ : BusMat B)
    (a₁ b₁ a₂ b₂ : Qubit) :
    partialTraceRight ((localLiftB V * localLiftA U) * (ω ⊗ₖ ρ) * (localLiftB V * localLiftA U)ᴴ)
        (a₁, b₁) (a₂, b₂) =
      ∑ c₁ : Qubit, ∑ c₂ : Qubit, ∑ r : Label B,
        (V * (siteBSlice ω c₁ c₂ ⊗ₖ
          (Matrix.of fun m₁ m₂ : Label B =>
            ∑ i : Label B, ∑ j : Label B,
              U (a₁, m₁) (c₁, i) * ρ i j * star (U (a₂, m₂) (c₂, j)))) * Vᴴ)
          (b₁, r) (b₂, r) := by
  have hAssoc : (localLiftB V * localLiftA U) * (ω ⊗ₖ ρ) * (localLiftB V * localLiftA U)ᴴ =
      localLiftB V * (localLiftA U * (ω ⊗ₖ ρ) * (localLiftA U)ᴴ) * (localLiftB V)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hAssoc]
  -- Compute the intermediate matrix `S := localLiftA U * (ω ⊗ₖ ρ) * (localLiftA U)ᴴ`:
  let S : Gate B := localLiftA U * (ω ⊗ₖ ρ) * (localLiftA U)ᴴ
  have hS (x₁ y₁ x₂ y₂ : Qubit) (m₁ m₂ : Label B) :
      S ((x₁, y₁), m₁) ((x₂, y₂), m₂) =
        ∑ c₁ : Qubit, ∑ c₂ : Qubit,
          ω (c₁, y₁) (c₂, y₂) *
            (∑ i : Label B, ∑ j : Label B,
              U (x₁, m₁) (c₁, i) * ρ i j * star (U (x₂, m₂) (c₂, j))) := by
    simp only [S, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    simp_rw [Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      HeadlineShadowGQFTExclusion.localLiftA_apply]
    have hL (c₂ y₂' : Qubit) (j : Label B) :
        (∑ c₁ : Qubit, ∑ y₁' : Qubit, ∑ i : Label B,
          ((if y₁ = y₁' then (1 : ℂ) else 0) * U (x₁, m₁) (c₁, i)) *
            (ω (c₁, y₁') (c₂, y₂') * ρ i j)) =
        ∑ c₁ : Qubit, ∑ i : Label B,
          U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂') * ρ i j) := by
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.sum_eq_single y₁]
      · refine Finset.sum_congr rfl fun i _ => by simp
      · intro y₁' _ hy; refine Finset.sum_eq_zero fun i _ => by simp [Ne.symm hy]
      · intro hm; exact (hm (Finset.mem_univ y₁)).elim
    simp_rw [hL]
    have hR : ∀ c₂ : Qubit,
        (∑ y₂' : Qubit, ∑ j : Label B,
          (∑ c₁ : Qubit, ∑ i : Label B,
            U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂') * ρ i j)) *
            star ((if y₂ = y₂' then (1 : ℂ) else 0) * U (x₂, m₂) (c₂, j))) =
        ∑ j : Label B,
          (∑ c₁ : Qubit, ∑ i : Label B,
            U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j)) *
            star (U (x₂, m₂) (c₂, j)) := by
      intro c₂
      rw [Finset.sum_eq_single y₂]
      · refine Finset.sum_congr rfl fun j _ => by simp
      · intro y₂' _ hy; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hy]
      · intro hm; exact (hm (Finset.mem_univ y₂)).elim
    simp_rw [hR]
    -- Now rearrange sums over `c₂, j, c₁, i` to `c₁, c₂, i, j`:
    have hSwap :
        (∑ c₂ : Qubit, ∑ j : Label B,
          (∑ c₁ : Qubit, ∑ i : Label B,
            U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j)) *
            star (U (x₂, m₂) (c₂, j))) =
        ∑ c₁ : Qubit, ∑ c₂ : Qubit,
          ω (c₁, y₁) (c₂, y₂) *
            (∑ i : Label B, ∑ j : Label B,
              U (x₁, m₁) (c₁, i) * ρ i j * star (U (x₂, m₂) (c₂, j))) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        ∑ j : Label B, ∑ c₂ : Qubit, ∑ c₁ : Qubit, ∑ i : Label B,
            U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j) * star (U (x₂, m₂) (c₂, j))
            = ∑ j : Label B, ∑ c₁ : Qubit, ∑ c₂ : Qubit, ∑ i : Label B,
                U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j) * star (U (x₂, m₂) (c₂, j)) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ c₁ : Qubit, ∑ j : Label B, ∑ c₂ : Qubit, ∑ i : Label B,
              U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j) * star (U (x₂, m₂) (c₂, j)) :=
              Finset.sum_comm
        _ = ∑ c₁ : Qubit, ∑ c₂ : Qubit, ∑ j : Label B, ∑ i : Label B,
              U (x₁, m₁) (c₁, i) * (ω (c₁, y₁) (c₂, y₂) * ρ i j) * star (U (x₂, m₂) (c₂, j)) := by
              refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
        _ = ∑ c₁ : Qubit, ∑ c₂ : Qubit, ∑ i : Label B, ∑ j : Label B,
              ω (c₁, y₁) (c₂, y₂) * (U (x₁, m₁) (c₁, i) * ρ i j * star (U (x₂, m₂) (c₂, j))) := by
              refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    exact hSwap
  -- Now expand `partialTraceRight (localLiftB V * S * (localLiftB V)ᴴ)`:
  change partialTraceRight (localLiftB V * S * (localLiftB V)ᴴ) (a₁, b₁) (a₂, b₂) = _
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hEachR (r : Label B) :
      (∑ x : Whole (Label B),
        (∑ y : Whole (Label B), localLiftB V ((a₁, b₁), r) y * S y x) *
          star (localLiftB V ((a₂, b₂), r) x)) =
      ∑ c₁ : Qubit, ∑ c₂ : Qubit,
        (V * (siteBSlice ω c₁ c₂ ⊗ₖ
          (Matrix.of fun m₁ m₂ : Label B =>
            ∑ i : Label B, ∑ j : Label B,
              U (a₁, m₁) (c₁, i) * ρ i j * star (U (a₂, m₂) (c₂, j)))) * Vᴴ)
          (b₁, r) (b₂, r) := by
    simp_rw [Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      HeadlineShadowGQFTExclusion.localLiftB_apply]
    have hL2 (x₂ y₂ : Qubit) (m₂ : Label B) :
        (∑ x₁ : Qubit, ∑ y₁ : Qubit, ∑ m₁ : Label B,
          ((if a₁ = x₁ then (1 : ℂ) else 0) * V (b₁, r) (y₁, m₁)) * S ((x₁, y₁), m₁) ((x₂, y₂), m₂)) =
        ∑ y₁ : Qubit, ∑ m₁ : Label B, V (b₁, r) (y₁, m₁) * S ((a₁, y₁), m₁) ((x₂, y₂), m₂) := by
      rw [Finset.sum_eq_single a₁]
      · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun m₁ _ => by simp
      · intro x₁ _ hx; refine Finset.sum_eq_zero fun y₁ _ =>
          Finset.sum_eq_zero fun m₁ _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    simp_rw [hL2]
    rw [Finset.sum_eq_single a₂]
    · let Kmat : Qubit → Qubit → BusMat B := fun c₁ c₂ =>
        Matrix.of fun m₁ m₂ : Label B =>
          ∑ i : Label B, ∑ j : Label B,
            U (a₁, m₁) (c₁, i) * ρ i j * star (U (a₂, m₂) (c₂, j))
      have hRHS_rw : ∀ c₁ c₂ : Qubit,
          (V * (siteBSlice ω c₁ c₂ ⊗ₖ Kmat c₁ c₂) * Vᴴ) (b₁, r) (b₂, r) =
          ∑ y₂ : Qubit, ∑ m₂ : Label B, ∑ y₁ : Qubit, ∑ m₁ : Label B,
            V (b₁, r) (y₁, m₁) * (ω (c₁, y₁) (c₂, y₂) * Kmat c₁ c₂ m₁ m₂) *
              star (V (b₂, r) (y₂, m₂)) := by
        intro c₁ c₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          siteBSlice, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), Finset.sum_mul]
      simp only [↓reduceIte, one_mul]
      change (∑ y₂ : Qubit, ∑ m₂ : Label B,
          (∑ y₁ : Qubit, ∑ m₁ : Label B, V (b₁, r) (y₁, m₁) * S ((a₁, y₁), m₁) ((a₂, y₂), m₂)) *
            star (V (b₂, r) (y₂, m₂))) =
        ∑ c₁ : Qubit, ∑ c₂ : Qubit, (V * (siteBSlice ω c₁ c₂ ⊗ₖ Kmat c₁ c₂) * Vᴴ) (b₁, r) (b₂, r)
      simp_rw [hRHS_rw]
      have hLHS_rw :
          (∑ y₂ : Qubit, ∑ m₂ : Label B,
            (∑ y₁ : Qubit, ∑ m₁ : Label B, V (b₁, r) (y₁, m₁) * S ((a₁, y₁), m₁) ((a₂, y₂), m₂)) *
              star (V (b₂, r) (y₂, m₂))) =
          ∑ y₂ : Qubit, ∑ m₂ : Label B, ∑ y₁ : Qubit, ∑ m₁ : Label B,
            ∑ c₁ : Qubit, ∑ c₂ : Qubit,
              V (b₁, r) (y₁, m₁) * (ω (c₁, y₁) (c₂, y₂) * Kmat c₁ c₂ m₁ m₂) *
                star (V (b₂, r) (y₂, m₂)) := by
        refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun m₁ _ => ?_
        rw [hS a₁ y₁ a₂ y₂ m₁ m₂]
        simp only [Kmat, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      rw [hLHS_rw]
      have hSwap6 : ∀ f : Qubit → Label B → Qubit → Label B → Qubit → Qubit → ℂ,
          (∑ y₂, ∑ m₂, ∑ y₁, ∑ m₁, ∑ c₁, ∑ c₂, f y₂ m₂ y₁ m₁ c₁ c₂) =
          ∑ c₁, ∑ c₂, ∑ y₂, ∑ m₂, ∑ y₁, ∑ m₁, f y₂ m₂ y₁ m₁ c₁ c₂ := by
        intro f
        calc
          ∑ y₂, ∑ m₂, ∑ y₁, ∑ m₁, ∑ c₁, ∑ c₂, f y₂ m₂ y₁ m₁ c₁ c₂
              = ∑ y₂, ∑ m₂, ∑ y₁, ∑ c₁, ∑ m₁, ∑ c₂, f y₂ m₂ y₁ m₁ c₁ c₂ := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y₂, ∑ m₂, ∑ c₁, ∑ y₁, ∑ m₁, ∑ c₂, f y₂ m₂ y₁ m₁ c₁ c₂ := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ y₂, ∑ c₁, ∑ m₂, ∑ y₁, ∑ m₁, ∑ c₂, f y₂ m₂ y₁ m₁ c₁ c₂ := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c₁, ∑ y₂, ∑ m₂, ∑ y₁, ∑ m₁, ∑ c₂, f y₂ m₂ y₁ m₁ c₁ c₂ := Finset.sum_comm
          _ = ∑ c₁, ∑ y₂, ∑ m₂, ∑ y₁, ∑ c₂, ∑ m₁, f y₂ m₂ y₁ m₁ c₁ c₂ := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c₁, ∑ y₂, ∑ m₂, ∑ c₂, ∑ y₁, ∑ m₁, f y₂ m₂ y₁ m₁ c₁ c₂ := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c₁, ∑ y₂, ∑ c₂, ∑ m₂, ∑ y₁, ∑ m₁, f y₂ m₂ y₁ m₁ c₁ c₂ := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c₁, ∑ c₂, ∑ y₂, ∑ m₂, ∑ y₁, ∑ m₁, f y₂ m₂ y₁ m₁ c₁ c₂ := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact hSwap6 _
    · intro x₂ _ hx
      refine Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun m₂ _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ a₂)).elim
  simp_rw [hEachR]
  -- Swap `r` inward past `c₁, c₂`:
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm

/-- **UNIVERSAL THEOREM 1A (`ctx_twoRound_AB_gaugeReal_ppt`):**
For EVERY finite nonempty bus `B`, EVERY `QuantumContext B` (ALL ranks `rk(ω) ∈ {1, 2, 3, 4}`,
ZERO clocks, ZERO reached comparison, ZERO no-cross/one-sign required!), EVERY gauge-real
strict-B2 kernel generator `H`, EVERY bus density `ρ`, and EVERY 2-round local circuit
`ctx.T = localLiftB V * localLiftA U` with `localLiftB V ∈ ctx.G`, the terminal matter state is
**UNCONDITIONALLY PPT**: `(Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef`! -/
theorem ctx_twoRound_AB_gaugeReal_ppt (ctx : QuantumContext B)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hGR : IsGaugeReal H)
    (U V : LocalGate B) (hT : ctx.T = localLiftB V * localLiftA U)
    (hV : localLiftB V ∈ ctx.G) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  obtain ⟨φ, hφUnit, hφH⟩ := hGR
  -- Build the gauge-twisted complex-conjugate Alice gate `U' (a, m) (c, i) := φ m * star (U (a, m) (c, i))`:
  let U' : LocalGate B := fun x y => φ x.2 * star (U x y)
  have hIdentity :
      partialTransposeA (terminalMatter ctx ρ.matrix) =
        partialTraceRight ((localLiftB V * localLiftA U') *
          (partialTransposeA ctx.ω.matrix ⊗ₖ ρ.matrixᵀ) *
          (localLiftB V * localLiftA U')ᴴ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [partialTransposeA, terminalMatter, hT,
      partialTraceRight_twoRound_AB_apply U V ctx.ω.matrix ρ.matrix a₂ b₁ a₁ b₂,
      partialTraceRight_twoRound_AB_apply U' V (partialTransposeA ctx.ω.matrix) ρ.matrixᵀ a₁ b₁ a₂ b₂]
    -- Apply `localLiftB_slice_gaugeTranspose_eq` to every `(c₁, c₂)` term on the LHS:
    have hStep (c₁ c₂ : Qubit) :
        (∑ r : Label B,
          (V * (siteBSlice ctx.ω.matrix c₁ c₂ ⊗ₖ
            (Matrix.of fun m₁ m₂ : Label B =>
              ∑ i : Label B, ∑ j : Label B,
                U (a₂, m₁) (c₁, i) * ρ.matrix i j * star (U (a₁, m₂) (c₂, j)))) * Vᴴ)
            (b₁, r) (b₂, r)) =
        ∑ r : Label B,
          (V * (siteBSlice (partialTransposeA ctx.ω.matrix) c₂ c₁ ⊗ₖ
            (Matrix.of fun m₁ m₂ : Label B =>
              ∑ i : Label B, ∑ j : Label B,
                U' (a₁, m₁) (c₂, i) * (ρ.matrixᵀ) i j * star (U' (a₂, m₂) (c₁, j)))) * Vᴴ)
            (b₁, r) (b₂, r) := by
      rw [localLiftB_slice_gaugeTranspose_eq ctx H hKern φ hφUnit hφH V hV c₁ b₁ c₂ b₂]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hSliceEq : siteBSlice ctx.ω.matrix c₁ c₂ = siteBSlice (partialTransposeA ctx.ω.matrix) c₂ c₁ := by
        ext x y; rfl
      have hBusEq :
          gaugeTranspose φ (Matrix.of fun m₁ m₂ : Label B =>
            ∑ i : Label B, ∑ j : Label B,
              U (a₂, m₁) (c₁, i) * ρ.matrix i j * star (U (a₁, m₂) (c₂, j))) =
          Matrix.of fun m₁ m₂ : Label B =>
            ∑ i : Label B, ∑ j : Label B,
              U' (a₁, m₁) (c₂, i) * (ρ.matrixᵀ) i j * star (U' (a₂, m₂) (c₁, j)) := by
        ext m₁ m₂
        simp only [gaugeTranspose, Matrix.of_apply, Matrix.transpose_apply, U', star_mul', star_star,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hSliceEq, hBusEq]
    simp_rw [hStep]
    exact Finset.sum_comm
  -- RHS is manifestly PSD (`partialTransposeA ω ⪰ 0`, `ρᵀ ⪰ 0`, conjugated by `localLiftB V * localLiftA U'`, then `partialTraceRight`)!
  have hPTA_PSD : (partialTransposeA (terminalMatter ctx ρ.matrix)).PosSemidef := by
    rw [hIdentity]
    exact partialTraceRight_posSemidef
      (((partialTransposeA_posSemidef_of_separable ctx.ω.matrix ctx.hSep).kronecker
        (posSemidef_transpose ρ.positive)).mul_mul_conjTranspose_same (localLiftB V * localLiftA U'))
  have hPT_eq : Classification.partialTranspose (terminalMatter ctx ρ.matrix) =
      (partialTransposeA (terminalMatter ctx ρ.matrix))ᵀ := by
    rw [partialTransposeA_eq_transpose_partialTranspose, Matrix.transpose_transpose]
  rw [hPT_eq]
  exact posSemidef_transpose hPTA_PSD

/-- **UNIVERSAL THEOREM 1B (`ctx_twoRound_BA_gaugeReal_ppt`, mirror via `ctx.swap`):**
For EVERY 2-round local circuit `ctx.T = localLiftA U * localLiftB V` with `localLiftA U ∈ ctx.G`
and gauge-real strict-B2 `H`, the terminal matter state is **UNCONDITIONALLY PPT**! -/
theorem ctx_twoRound_BA_gaugeReal_ppt (ctx : QuantumContext B)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hGR : IsGaugeReal H)
    (U V : LocalGate B) (hT : ctx.T = localLiftA U * localLiftB V)
    (hU : localLiftA U ∈ ctx.G) (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  have hSwapLiftA : ∀ g : LocalGate B, swapWholeMatrix (localLiftA g) = localLiftB g := fun g => by
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp [swapWholeMatrix, swapWholeEquiv, HeadlineShadowGQFTExclusion.localLiftA_apply,
      HeadlineShadowGQFTExclusion.localLiftB_apply]
  have hSwapLiftB : ∀ g : LocalGate B, swapWholeMatrix (localLiftB g) = localLiftA g := fun g => by
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp [swapWholeMatrix, swapWholeEquiv, HeadlineShadowGQFTExclusion.localLiftA_apply,
      HeadlineShadowGQFTExclusion.localLiftB_apply]
  have hTSwap : ctx.swap.T = localLiftB U * localLiftA V := by
    change swapWholeMatrix ctx.T = _
    rw [hT, swapWholeMatrix_mul, hSwapLiftA, hSwapLiftB]
  have hUSwap : localLiftB U ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB U) ∈ ctx.G
    rwa [hSwapLiftB]
  have hKernSwap : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := by
    intro X
    have hTrEq (j : Label B) :
        (compressedEffect ctx.swap.ω.matrix ctx.swap.T j * X).trace =
          (compressedEffect ctx.ω.matrix ctx.T j * X).trace := by
      rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
      have hKSwap : swapPathMatrix ctx.ω.matrix ⊗ₖ X = swapWholeMatrix (ctx.ω.matrix ⊗ₖ X) := by
        ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
      have hConj : ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ X) * ctx.swap.Tᴴ =
          swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
        change swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix ctx.T)ᴴ = _
        rw [hKSwap, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
      rw [hConj]
      exact (Equiv.prodComm Qubit Qubit).sum_comp
        (fun q : Path => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (q, j) (q, j))
    have hIff : InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
        InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun j => ?_, h2⟩
      · rw [← hTrEq j]; exact h1 j
      · rw [hTrEq j]; exact h1 j
    exact hIff.trans (hKern X)
  have hSwPPT := ctx_twoRound_AB_gaugeReal_ppt ctx.swap H hKernSwap hGR V U hTSwap hUSwap ρ
  -- Transport `PT(terminalMatter ctx.swap ρ) ⪰ 0` back to `PT(terminalMatter ctx ρ) ⪰ 0`:
  have hTM_swap : terminalMatter ctx.swap ρ.matrix = swapPathMatrix (terminalMatter ctx ρ.matrix) := by
    have hKSwap : swapPathMatrix ctx.ω.matrix ⊗ₖ ρ.matrix = swapWholeMatrix (ctx.ω.matrix ⊗ₖ ρ.matrix) := by
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
    have hConj : ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ ρ.matrix) * ctx.swap.Tᴴ =
        swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ) := by
      change swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ ρ.matrix) *
        (swapWholeMatrix ctx.T)ᴴ = _
      rw [hKSwap, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [terminalMatter, partialTraceRight, swapPathMatrix, Matrix.submatrix_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [hConj]
    rfl
  rw [hTM_swap] at hSwPPT
  have hPT_swap : Classification.partialTranspose (terminalMatter ctx ρ.matrix) =
      swapPathMatrix ((Classification.partialTranspose (swapPathMatrix (terminalMatter ctx ρ.matrix)))ᵀ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [Classification.partialTranspose, swapPathMatrix, Matrix.submatrix_apply,
      Matrix.transpose_apply]
  rw [hPT_swap]
  exact (posSemidef_transpose hSwPPT).submatrix (Equiv.prodComm Qubit Qubit)

/-- Arbitrary-length all-`.siteA` word collapses to a single `localLiftA U` in `ctx.G`. -/
theorem localCircuit_allSiteA_mem (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hA : ∀ l ∈ w, ∃ U, l = .siteA U) :
    ∃ U : LocalGate B, localCircuit w = localLiftA U ∧ localLiftA U ∈ ctx.G := by
  induction w with
  | nil =>
    have h1 : localLiftA (1 : LocalGate B) = 1 := by
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hm : m₁ = m₂ <;>
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.one_apply, ha, hb, hm]
    exact ⟨1, by simp [localCircuit, h1], by rw [h1]; exact ctx.hG_one⟩
  | cons l w ih =>
    obtain ⟨U₁, hU₁, hU₁G⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem l hx))
      (fun x hx => hA x (List.mem_cons_of_mem l hx))
    obtain ⟨U₀, rfl⟩ := hA l (List.mem_cons_self ..)
    refine ⟨U₁ * U₀, ?_, ?_⟩
    · simp only [localCircuit, hU₁, LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_mul]
    · rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
      exact ctx.hG_mul _ hU₁G _ (hw _ (List.mem_cons_self ..))

/-- Arbitrary-length all-`.siteB` word collapses to a single `localLiftB V` in `ctx.G`. -/
theorem localCircuit_allSiteB_mem (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hw : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hB : ∀ l ∈ w, ∃ V, l = .siteB V) :
    ∃ V : LocalGate B, localCircuit w = localLiftB V ∧ localLiftB V ∈ ctx.G := by
  induction w with
  | nil =>
    have h1 : localLiftB (1 : LocalGate B) = 1 := by
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> by_cases hm : m₁ = m₂ <;>
        simp [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.one_apply, ha, hb, hm]
    exact ⟨1, by simp [localCircuit, h1], by rw [h1]; exact ctx.hG_one⟩
  | cons l w ih =>
    obtain ⟨V₁, hV₁, hV₁G⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem l hx))
      (fun x hx => hB x (List.mem_cons_of_mem l hx))
    obtain ⟨V₀, rfl⟩ := hB l (List.mem_cons_self ..)
    refine ⟨V₁ * V₀, ?_, ?_⟩
    · simp only [localCircuit, hV₁, LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_mul]
    · rw [← HeadlineShadowGQFTExclusion.localLiftB_mul]
      exact ctx.hG_mul _ hV₁G _ (hw _ (List.mem_cons_self ..))

/-- **UNIVERSAL 2-ROUND ARBITRARY-LENGTH WORD PPT CLOSURE:**
Any word `wordLetters = w₁ ++ w₂` where `w₁` is all-`.siteA` and `w₂` is all-`.siteB` (or vice
versa) with all letters in `ctx.G` and gauge-real strict-B2 `H` yields unconditional PPT! -/
theorem ctx_twoRound_word_gaugeReal_ppt (ctx : QuantumContext B)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hGR : IsGaugeReal H)
    (w₁ w₂ : List (LocalLetter B))
    (hw₁ : ∀ l ∈ w₁, l.toMatrix ∈ ctx.G) (hw₂ : ∀ l ∈ w₂, l.toMatrix ∈ ctx.G)
    (hT : localCircuit (w₁ ++ w₂) = ctx.T)
    (hSplit : ((∀ l ∈ w₁, ∃ U, l = .siteA U) ∧ (∀ l ∈ w₂, ∃ V, l = .siteB V)) ∨
              ((∀ l ∈ w₁, ∃ V, l = .siteB V) ∧ (∀ l ∈ w₂, ∃ U, l = .siteA U)))
    (ρ : Density (Label B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  rcases hSplit with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · obtain ⟨U, hU, _⟩ := localCircuit_allSiteA_mem ctx w₁ hw₁ hA
    obtain ⟨V, hV, hVG⟩ := localCircuit_allSiteB_mem ctx w₂ hw₂ hB
    have hEq : ctx.T = localLiftB V * localLiftA U := by
      rw [← hT, localCircuit_append, hU, hV]
    exact ctx_twoRound_AB_gaugeReal_ppt ctx H hKern hGR U V hEq hVG ρ
  · obtain ⟨V, hV, _⟩ := localCircuit_allSiteB_mem ctx w₁ hw₁ hB
    obtain ⟨U, hU, hUG⟩ := localCircuit_allSiteA_mem ctx w₂ hw₂ hA
    have hEq : ctx.T = localLiftA U * localLiftB V := by
      rw [← hT, localCircuit_append, hU, hV]
    exact ctx_twoRound_BA_gaugeReal_ppt ctx H hKern hGR U V hEq hUG ρ

end TwoRoundGaugeRealPPT

/-! ## Section 2: Universal Full-Slice-Span (`r_op = 4`) Inactive-Label Product-Unitary & `H`-Clique Rigidity -/

section FullSliceInactiveClique

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Full Alice conditional slice span (`r_op(ω) = 4`): `{siteASlice ω b₁ b₂}` spans all of `M₂(ℂ)`. -/
def HasFullAliceSliceSpan (ω : Matter) : Prop :=
  ∀ M : QMat, ∃ c : Qubit × Qubit → ℂ, M = ∑ p : Qubit × Qubit, c p • siteASlice ω p.1 p.2

/-- Full Bob conditional slice span (`r_op(ω) = 4`): `{siteBSlice ω a₁ a₂}` spans all of `M₂(ℂ)`. -/
def HasFullBobSliceSpan (ω : Matter) : Prop :=
  ∀ M : QMat, ∃ c : Qubit × Qubit → ℂ, M = ∑ p : Qubit × Qubit, c p • siteBSlice ω p.1 p.2

omit [Nonempty B] in
/-- Entrywise expansion of `partialTraceRight (localLiftA U * (ω ⊗ₖ Matrix.single a b 1) * (localLiftA U)ᴴ)`. -/
private theorem partialTraceRight_localLiftA_single_apply (U : LocalGate B) (ω : Matter)
    (a b : Label B) (p₁ b₁ p₂ b₂ : Qubit) :
    partialTraceRight (localLiftA U * (ω ⊗ₖ Matrix.single a b (1 : ℂ)) * (localLiftA U)ᴴ)
        (p₁, b₁) (p₂, b₂) =
      ∑ r : Label B, ∑ q₁ : Qubit, ∑ q₂ : Qubit,
        U (p₁, r) (q₁, a) * siteASlice ω b₁ b₂ q₁ q₂ * star (U (p₂, r) (q₂, b)) := by
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, siteASlice]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
    HeadlineShadowGQFTExclusion.localLiftA_apply]
  have hL (q₂ b₂' : Qubit) (j : Label B) :
      (∑ q₁ : Qubit, ∑ b₁' : Qubit, ∑ i : Label B,
        ((if b₁ = b₁' then (1 : ℂ) else 0) * U (p₁, r) (q₁, i)) *
          (ω (q₁, b₁') (q₂, b₂') * (if a = i ∧ b = j then 1 else 0))) =
      if j = b then ∑ q₁ : Qubit, U (p₁, r) (q₁, a) * ω (q₁, b₁) (q₂, b₂') else 0 := by
    by_cases hjb : j = b
    · subst hjb
      simp only [↓reduceIte, and_true]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hia; simp [Ne.symm hia]
        · intro hm; exact (hm (Finset.mem_univ a)).elim
      · intro b₁' _ hb; refine Finset.sum_eq_zero fun i _ => by simp [Ne.symm hb]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    · simp only [hjb, Ne.symm hjb, and_false, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => rfl
  simp_rw [hL]
  have hR (q₂ : Qubit) :
      (∑ b₂' : Qubit, ∑ j : Label B,
        (if j = b then ∑ q₁ : Qubit, U (p₁, r) (q₁, a) * ω (q₁, b₁) (q₂, b₂') else 0) *
          star ((if b₂ = b₂' then (1 : ℂ) else 0) * U (p₂, r) (q₂, j))) =
      (∑ q₁ : Qubit, U (p₁, r) (q₁, a) * ω (q₁, b₁) (q₂, b₂)) * star (U (p₂, r) (q₂, b)) := by
    rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro hm; exact (hm (Finset.mem_univ b)).elim
    · intro b₂' _ hb; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hb]
    · intro hm; exact (hm (Finset.mem_univ b₂)).elim
  simp_rw [hR, Finset.sum_mul]
  exact Finset.sum_comm

/-- Under `HasFullAliceSliceSpan`, `hAnn` on `localLiftA U ∈ ctx.G` forces full column-subspace
orthogonality `V_a ⊥ V_b` for every `a ≠ b` with `H b a = 0`! -/
theorem fullSliceA_column_orth (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : LocalGate B) (hU : localLiftA U ∈ ctx.G)
    (a b : Label B) (hab : a ≠ b) (hHba : H b a = 0)
    (p₁ q₁ p₂ q₂ : Qubit) :
    ∑ r : Label B, U (p₁, r) (q₁, a) * star (U (p₂, r) (q₂, b)) = 0 := by
  have hInK : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single a b (1 : ℂ)) := by
    rw [hKern]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      have h : ¬ (a = i ∧ b = i) := fun ⟨ha, hb⟩ => hab (ha.trans hb.symm)
      simp [h]
    · rw [Matrix.trace_mul_single]; simp [hHba]
  have hAnn := (ctx.hAnn (localLiftA U) hU _ hInK).1
  obtain ⟨c, hc⟩ := hFull (Matrix.single q₁ q₂ (1 : ℂ))
  have hEach (b₁ b₂ : Qubit) :
      ∑ r : Label B, ∑ x₁ : Qubit, ∑ x₂ : Qubit,
        U (p₁, r) (x₁, a) * siteASlice ctx.ω.matrix b₁ b₂ x₁ x₂ * star (U (p₂, r) (x₂, b)) = 0 := by
    have hE := congrFun (congrFun hAnn (p₁, b₁)) (p₂, b₂)
    rwa [partialTraceRight_localLiftA_single_apply, Matrix.zero_apply] at hE
  have hComb :
      ∑ r : Label B, ∑ x₁ : Qubit, ∑ x₂ : Qubit,
        U (p₁, r) (x₁, a) * (Matrix.single q₁ q₂ (1 : ℂ) x₁ x₂) * star (U (p₂, r) (x₂, b)) = 0 := by
    rw [hc]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    have hSwap :
        (∑ r : Label B, ∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ p : Qubit × Qubit,
          U (p₁, r) (x₁, a) * (c p * siteASlice ctx.ω.matrix p.1 p.2 x₁ x₂) *
            star (U (p₂, r) (x₂, b))) =
        ∑ p : Qubit × Qubit, c p *
          (∑ r : Label B, ∑ x₁ : Qubit, ∑ x₂ : Qubit,
            U (p₁, r) (x₁, a) * siteASlice ctx.ω.matrix p.1 p.2 x₁ x₂ *
              star (U (p₂, r) (x₂, b))) := by
      simp_rw [Finset.mul_sum]
      calc
        ∑ r, ∑ x₁, ∑ x₂, ∑ p, U (p₁, r) (x₁, a) * (c p * siteASlice ctx.ω.matrix p.1 p.2 x₁ x₂) *
            star (U (p₂, r) (x₂, b))
            = ∑ r, ∑ x₁, ∑ p, ∑ x₂, U (p₁, r) (x₁, a) * (c p * siteASlice ctx.ω.matrix p.1 p.2 x₁ x₂) *
                star (U (p₂, r) (x₂, b)) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r, ∑ p, ∑ x₁, ∑ x₂, U (p₁, r) (x₁, a) * (c p * siteASlice ctx.ω.matrix p.1 p.2 x₁ x₂) *
              star (U (p₂, r) (x₂, b)) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ p, ∑ r, ∑ x₁, ∑ x₂, U (p₁, r) (x₁, a) * (c p * siteASlice ctx.ω.matrix p.1 p.2 x₁ x₂) *
              star (U (p₂, r) (x₂, b)) := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hSwap]
    exact Finset.sum_eq_zero fun p _ => by rw [hEach p.1 p.2, mul_zero]
  rw [← hComb]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single q₁]
  · rw [Finset.sum_eq_single q₂]
    · simp
    · intro x₂ _ hx; simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ q₂)).elim
  · intro x₁ _ hx; refine Finset.sum_eq_zero fun x₂ _ => by simp [Ne.symm hx]
  · intro hm; exact (hm (Finset.mem_univ q₁)).elim

/-- Column-block Gram subspace `V_a` of a `.siteA` gate `U` at bus label `a`. -/
private def colBusSpace (U : LocalGate B) (a : Label B) : Submodule ℂ (Label B → ℂ) :=
  Submodule.span ℂ (Set.range fun pq : Qubit × Qubit => fun r : Label B => U (pq.1, r) (pq.2, a))

/-- Helper: every unitary `localLiftA U ∈ ctx.G` has `Uᴴ * U = 1`. -/
private theorem localLiftA_unitary_inner (ctx : QuantumContext B) (U : LocalGate B)
    (hU : localLiftA U ∈ ctx.G) : Uᴴ * U = 1 := by
  have hUnit := (ctx.hG_unit (localLiftA U) hU).1
  ext ⟨p₁, m₁⟩ ⟨p₂, m₂⟩
  have hE := congrFun (congrFun hUnit ((p₁, 0), m₁)) ((p₂, 0), m₂)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hE ⊢
  simp_rw [Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
    HeadlineShadowGQFTExclusion.localLiftA_apply] at hE
  have hSum :
      (∑ x_a : Qubit, ∑ x_b : Qubit, ∑ r : Label B,
        star ((if x_b = 0 then (1 : ℂ) else 0) * U (x_a, r) (p₁, m₁)) *
          ((if x_b = 0 then (1 : ℂ) else 0) * U (x_a, r) (p₂, m₂))) =
      ∑ x : Qubit × Label B, star (U x (p₁, m₁)) * U x (p₂, m₂) := by
    simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
    refine Finset.sum_congr rfl fun x_a _ => ?_
    rw [Finset.sum_eq_single (0 : Qubit)]
    · refine Finset.sum_congr rfl fun r _ => by simp
    · intro x_b _ hx; refine Finset.sum_eq_zero fun r _ => by simp [hx]
    · intro hm; exact (hm (Finset.mem_univ 0)).elim
  rw [hSum] at hE
  simpa only [Prod.mk.injEq, and_true] using hE

/-- Helper: orthogonality against a finite `iSup` of submodules. -/
private theorem orth_iSup_finset {ι M : Type*} [DecidableEq ι] [Fintype M]
    (t : Finset ι) (V : ι → Submodule ℂ (M → ℂ)) (x : M → ℂ)
    (hEach : ∀ i ∈ t, ∀ w ∈ V i, star x ⬝ᵥ w = 0) :
    ∀ y ∈ (⨆ i ∈ t, V i : Submodule ℂ (M → ℂ)), star x ⬝ᵥ y = 0 := by
  induction t using Finset.cons_induction with
  | empty =>
    intro y hy
    have hBot : (⨆ i ∈ (∅ : Finset ι), V i : Submodule ℂ (M → ℂ)) = ⊥ := by simp
    rw [hBot, Submodule.mem_bot] at hy
    rw [hy, dotProduct_zero]
  | cons a t ha ih =>
    have hSupCons : (⨆ i ∈ Finset.cons a t ha, V i : Submodule ℂ (M → ℂ)) =
        V a ⊔ (⨆ i ∈ t, V i) := by
      simp only [Finset.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hSupCons]
    intro y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    rw [dotProduct_add, hEach a (Finset.mem_cons_self a t) u hu,
      ih (fun i hi => hEach i (Finset.mem_cons_of_mem hi)) v hv, add_zero]

/-- Helper: finite-dimensional orthogonal family of submodules has `∑ finrank ≤ finrank ambient`. -/
private theorem finrank_sum_le_of_pairwise_orth {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype M] [DecidableEq M]
    (s : Finset ι) (V : ι → Submodule ℂ (M → ℂ))
    (hOrth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j, star u ⬝ᵥ v = 0) :
    (∑ i ∈ s, Module.finrank ℂ (V i)) ≤ Module.finrank ℂ (M → ℂ) := by
  have hSupEq : ∀ t : Finset ι, (t ⊆ s) →
      Module.finrank ℂ (⨆ i ∈ t, V i : Submodule ℂ (M → ℂ)) = ∑ i ∈ t, Module.finrank ℂ (V i) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => intro _; simp
    | cons a t ha ih =>
      intro hsub
      have haS : a ∈ s := hsub (Finset.mem_cons_self a t)
      have htS : t ⊆ s := Finset.Subset.trans (Finset.subset_cons ha) hsub
      rw [Finset.sum_cons]
      have hSupCons : (⨆ i ∈ Finset.cons a t ha, V i : Submodule ℂ (M → ℂ)) =
          V a ⊔ (⨆ i ∈ t, V i) := by
        simp only [Finset.mem_cons, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [hSupCons]
      have hDisj : Disjoint (V a) (⨆ i ∈ t, V i) := by
        rw [Submodule.disjoint_def]
        intro x hxA hxT
        have hZero := orth_iSup_finset t V x
          (fun i hi w hw => hOrth a haS i (htS hi) (fun h => ha (h ▸ hi)) x hxA w hw) x hxT
        have hRe0 : ∑ m : M, Complex.normSq (x m) = 0 := by
          have h1 := congrArg Complex.re hZero
          have hEq : (star x ⬝ᵥ x).re = ∑ m : M, Complex.normSq (x m) := by
            simp only [dotProduct, Pi.star_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hc := Complex.mul_conj (x m)
            rw [mul_comm] at hc
            simpa [Complex.star_def] using congrArg Complex.re hc
          rwa [← hEq]
        ext m
        have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp
          hRe0 m (Finset.mem_univ m)
        exact Complex.normSq_eq_zero.mp hm
      have hAdd := Submodule.finrank_sup_add_finrank_inf_eq (V a) (⨆ i ∈ t, V i)
      rw [hDisj.eq_bot, finrank_bot, add_zero] at hAdd
      rw [hAdd, ih htS]
  calc ∑ i ∈ s, Module.finrank ℂ (V i)
      = Module.finrank ℂ (⨆ i ∈ s, V i : Submodule ℂ (M → ℂ)) := (hSupEq s (Finset.Subset.refl s)).symm
    _ ≤ Module.finrank ℂ (M → ℂ) := Submodule.finrank_le _

/-- **UNIVERSAL THEOREM 2 (`ctx_fullSliceA_inactive_product_and_clique`):**
For EVERY finite nonempty bus `B`, EVERY `QuantumContext B` with `HasFullAliceSliceSpan ctx.ω.matrix`,
EVERY strict-B2 Hermitian `H`, EVERY `.siteA` gate `U` with `localLiftA U ∈ ctx.G ∧ (localLiftA U)ᴴ ∈ ctx.G`,
and EVERY inactive label `a` (`∀ b, H a b = 0`):
1. The `a`-th bus column of `U` factors as a **pure product unitary column**:
   `∃ (v : Label B → ℂ) (W : QMat), (star v ⬝ᵥ v = 1) ∧ Wᴴ * W = 1 ∧ ∀ p q r, U (p, r) (q, a) = v r * W p q`, AND
2. **`supp(v)` is an `H`-clique:**
   `∀ r s : Label B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0`! -/
theorem ctx_fullSliceA_inactive_product_and_clique (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (U : LocalGate B) (hU : localLiftA U ∈ ctx.G) (hUadj : (localLiftA U)ᴴ ∈ ctx.G)
    (a : Label B) (haInact : ∀ b : Label B, H a b = 0) :
    ∃ (v : Label B → ℂ) (W : QMat),
      (star v ⬝ᵥ v = 1) ∧ Wᴴ * W = 1 ∧
      (∀ p q : Qubit, ∀ r : Label B, U (p, r) (q, a) = v r * W p q) ∧
      (∀ r s : Label B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0) := by
  have hUnit : Uᴴ * U = 1 := localLiftA_unitary_inner ctx U hU
  -- Define inactive set `I₀` and active set `A_H`:
  let I₀ : Finset (Label B) := Finset.univ.filter fun x => ∀ y : Label B, H x y = 0
  let A_H : Finset (Label B) := Finset.univ.filter fun x => ∃ y : Label B, H x y ≠ 0
  have hCardPart : I₀.card + A_H.card = Fintype.card (Label B) := by
    have hDisj : Disjoint I₀ A_H := by
      rw [Finset.disjoint_filter]
      intro x _ h1 ⟨y, hy⟩; exact hy (h1 y)
    have hUnion : I₀ ∪ A_H = Finset.univ := by
      ext x; simp only [I₀, A_H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∀ y, H x y = 0
      · exact Or.inl h
      · push_neg at h; exact Or.inr h
    rw [← Finset.card_union_of_disjoint hDisj, hUnion, Finset.card_univ]
  -- Pairwise orthogonality of `colBusSpace U x` (`x ∈ I₀`) against every `colBusSpace U y` (`y ≠ x`):
  have hOrthXY : ∀ x ∈ I₀, ∀ y : Label B, x ≠ y →
      ∀ u ∈ colBusSpace U x, ∀ v ∈ colBusSpace U y, star u ⬝ᵥ v = 0 := by
    intro x hx y hxy u hu v hv
    have hHyx : H y x = 0 := by
      have hHxy : H x y = 0 := (Finset.mem_filter.mp hx).2 y
      have hSym : H y x = star (H x y) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) x).symm
      rw [hSym, hHxy, star_zero]
    -- Show orthogonality on generators first, then lift to spans:
    have hGen : ∀ (p₁ q₁ p₂ q₂ : Qubit),
        star (fun r : Label B => U (p₁, r) (q₁, x)) ⬝ᵥ (fun r : Label B => U (p₂, r) (q₂, y)) = 0 := by
      intro p₁ q₁ p₂ q₂
      have hC := fullSliceA_column_orth ctx hFull H hKern U hU y x hxy.symm
        ((Finset.mem_filter.mp hx).2 y) p₂ q₂ p₁ q₁
      simpa [dotProduct, Pi.star_apply, mul_comm] using hC
    refine Submodule.span_induction (p := fun u _ => star u ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨⟨p₁, q₁⟩, rfl⟩
      refine Submodule.span_induction (p := fun v _ => star (fun r => U (p₁, r) (q₁, x)) ⬝ᵥ v = 0)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨p₂, q₂⟩, rfl⟩; exact hGen p₁ q₁ p₂ q₂
      · simp
      · intro w₁ w₂ _ _ h₁ h₂; rw [dotProduct_add, h₁, h₂, add_zero]
      · intro c w _ hw; rw [dotProduct_smul, hw, smul_zero]
    · simp
    · intro w₁ w₂ _ _ h₁ h₂; rw [star_add, add_dotProduct, h₁, h₂, add_zero]
    · intro c w _ hw; rw [star_smul, smul_dotProduct, hw, smul_zero]
  -- Lower bound 1: for every `x ∈ I₀`, `1 ≤ finrank (colBusSpace U x)`:
  have hGe1 : ∀ x ∈ I₀, 1 ≤ Module.finrank ℂ (colBusSpace U x) := by
    intro x _
    have hUnit0 := congrFun (congrFun hUnit (0, x)) (0, x)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hUnit0
    have hNe0 : ∃ p : Qubit, ∃ r : Label B, U (p, r) (0, x) ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : (∑ y : Qubit × Label B, star (U y (0, x)) * U y (0, x)) = 0 := by
        refine Finset.sum_eq_zero fun ⟨p, r⟩ _ => by rw [hall p r, mul_zero]
      rw [h0] at hUnit0; exact zero_ne_one hUnit0
    obtain ⟨p₀, r₀, hp₀⟩ := hNe0
    have hMem : (fun r : Label B => U (p₀, r) (0, x)) ∈ colBusSpace U x :=
      Submodule.subset_span ⟨(p₀, 0), rfl⟩
    have hVecNe : (⟨fun r => U (p₀, r) (0, x), hMem⟩ : colBusSpace U x) ≠ 0 := by
      intro h0; exact hp₀ (congrFun (congrArg Subtype.val h0) r₀)
    have hNontriv : Nontrivial (colBusSpace U x) := ⟨⟨_, 0, hVecNe⟩⟩
    exact Module.finrank_pos.nat_succ_le
  -- Lower bound 2: for `E_act := ⨆ y ∈ A_H, colBusSpace U y`, `A_H.card ≤ finrank E_act`:
  let E_act : Submodule ℂ (Label B → ℂ) := ⨆ y ∈ A_H, colBusSpace U y
  have hActGe : A_H.card ≤ Module.finrank ℂ E_act := by
    -- The `2 * A_H.card` columns `{ U · (q, y) | q : Qubit, y ∈ A_H }` are orthonormal in `Qubit → E_act`!
    let cols : Qubit × A_H → (Qubit → E_act) := fun ⟨q, y⟩ p =>
      ⟨fun r => U (p, r) (q, y.1),
        Submodule.mem_iSup_of_mem y.1 (Submodule.mem_iSup_of_mem y.2
          (Submodule.subset_span ⟨(p, q), rfl⟩))⟩
    have hLI : LinearIndependent ℂ cols := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨q₀, y₀⟩
      -- Inner product with column `(q₀, y₀)`:
      have hDot : ∑ p : Qubit, ∑ r : Label B,
          star (U (p, r) (q₀, y₀.1)) * (∑ idx : Qubit × A_H, g idx * U (p, r) (idx.1, idx.2.1)) = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
        have hp := congrFun (congrArg Subtype.val (congrFun hg p)) r
        simp only [Finset.sum_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, cols] at hp
        rw [hp, mul_zero]
      have hSwap :
          (∑ p : Qubit, ∑ r : Label B,
            star (U (p, r) (q₀, y₀.1)) * (∑ idx : Qubit × A_H, g idx * U (p, r) (idx.1, idx.2.1))) =
          ∑ idx : Qubit × A_H, g idx *
            (∑ x : Qubit × Label B, star (U x (q₀, y₀.1)) * U x (idx.1, idx.2.1)) := by
        simp_rw [Finset.mul_sum, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B)]
        calc
          ∑ p, ∑ r, ∑ idx, star (U (p, r) (q₀, y₀.1)) * (g idx * U (p, r) (idx.1, idx.2.1))
              = ∑ p, ∑ idx, ∑ r, star (U (p, r) (q₀, y₀.1)) * (g idx * U (p, r) (idx.1, idx.2.1)) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ idx, ∑ p, ∑ r, star (U (p, r) (q₀, y₀.1)) * (g idx * U (p, r) (idx.1, idx.2.1)) :=
                Finset.sum_comm
          _ = _ := by
                refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun p _ =>
                  Finset.sum_congr rfl fun r _ => by ring
      rw [hSwap] at hDot
      have hEval : ∀ idx : Qubit × A_H,
          (∑ x : Qubit × Label B, star (U x (q₀, y₀.1)) * U x (idx.1, idx.2.1)) =
          if idx = (q₀, y₀) then 1 else 0 := by
        intro ⟨q, y⟩
        have hE := congrFun (congrFun hUnit (q₀, y₀.1)) (q, y.1)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hE
        rw [hE]
        by_cases hEq : (q, y) = (q₀, y₀)
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
        · have hNe : (q₀, y₀.1) ≠ (q, y.1) := by
            intro h; apply hEq
            exact Prod.ext (congrArg Prod.fst h).symm (Subtype.ext (congrArg Prod.snd h).symm)
          simp [hEq, hNe]
      simp_rw [hEval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at hDot
      simpa only [Finset.mem_univ, ↓reduceIte] using hDot
    have hLe := hLI.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_coe, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul] at hLe
    have hCardQ : Fintype.card Qubit = 2 := by decide
    rw [hCardQ] at hLe
    omega
  -- Combine into a single orthogonal family `Option (Label B)` indexed by `I₀.image some ∪ {none}`:
  let Vfam : Option (Label B) → Submodule ℂ (Label B → ℂ) := fun o =>
    match o with
    | some x => colBusSpace U x
    | none => E_act
  let sfam : Finset (Option (Label B)) := insert none (I₀.image some)
  have hOrthFam : ∀ i ∈ sfam, ∀ j ∈ sfam, i ≠ j →
      ∀ u ∈ Vfam i, ∀ v ∈ Vfam j, star u ⬝ᵥ v = 0 := by
    intro i hi j hj hij u hu v hv
    have hDotSymm : ∀ x y : Label B → ℂ, star y ⬝ᵥ x = 0 → star x ⬝ᵥ y = 0 := by
      intro x y h0
      have hs := congrArg star h0
      rw [star_zero] at hs
      have hEq : star (star y ⬝ᵥ x) = star x ⬝ᵥ y := by
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
        refine Finset.sum_congr rfl fun r _ => mul_comm _ _
      rwa [hEq] at hs
    have hOrthAct : ∀ x ∈ I₀, ∀ u ∈ colBusSpace U x, ∀ w ∈ E_act, star u ⬝ᵥ w = 0 := by
      intro x hx u hu w hw
      exact orth_iSup_finset A_H (colBusSpace U) u (fun y hy z hz => by
        have hxy : x ≠ y := by
          rintro rfl
          obtain ⟨z₀, hz₀⟩ := (Finset.mem_filter.mp hy).2
          exact hz₀ ((Finset.mem_filter.mp hx).2 z₀)
        exact hOrthXY x hx y hxy u hu z hz) w hw
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some y =>
        have hy : y ∈ I₀ := by
          simp only [sfam, Finset.mem_insert, Finset.mem_image, Option.some.injEq,
            reduceCtorEq, false_or] at hj
          obtain ⟨y', hy', rfl⟩ := hj; exact hy'
        exact hDotSymm u v (hOrthAct y hy v hv u hu)
    | some x =>
      have hx : x ∈ I₀ := by
        simp only [sfam, Finset.mem_insert, Finset.mem_image, Option.some.injEq,
          reduceCtorEq, false_or] at hi
        obtain ⟨x', hx', rfl⟩ := hi; exact hx'
      cases j with
      | none => exact hOrthAct x hx u hu v hv
      | some y =>
        have hxy : x ≠ y := fun h => hij (congrArg some h)
        exact hOrthXY x hx y hxy u hu v hv
  have hSumLe := finrank_sum_le_of_pairwise_orth sfam Vfam hOrthFam
  have hNoneNotMem : (none : Option (Label B)) ∉ I₀.image some := by simp
  rw [Finset.sum_insert hNoneNotMem, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at hSumLe
  simp only [Vfam, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one] at hSumLe
  -- Therefore `finrank (colBusSpace U a) = 1`!
  have haMem : a ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haInact⟩
  have hFinrankA : Module.finrank ℂ (colBusSpace U a) = 1 := by
    have hGeSum : I₀.card ≤ ∑ x ∈ I₀, Module.finrank ℂ (colBusSpace U x) := by
      calc I₀.card = ∑ _x ∈ I₀, 1 := by simp
        _ ≤ ∑ x ∈ I₀, Module.finrank ℂ (colBusSpace U x) := Finset.sum_le_sum hGe1
    have hEqSum : ∑ x ∈ I₀, Module.finrank ℂ (colBusSpace U x) = I₀.card := by omega
    have hSplitA : ∑ x ∈ I₀, Module.finrank ℂ (colBusSpace U x) =
        Module.finrank ℂ (colBusSpace U a) + ∑ x ∈ I₀.erase a, Module.finrank ℂ (colBusSpace U x) :=
      (Finset.add_sum_erase I₀ _ haMem).symm
    have hEraseGe : (I₀.erase a).card ≤ ∑ x ∈ I₀.erase a, Module.finrank ℂ (colBusSpace U x) := by
      calc (I₀.erase a).card = ∑ _x ∈ I₀.erase a, 1 := by simp
        _ ≤ ∑ x ∈ I₀.erase a, Module.finrank ℂ (colBusSpace U x) :=
            Finset.sum_le_sum fun x hx => hGe1 x (Finset.mem_of_mem_erase hx)
    have hCardErase : (I₀.erase a).card + 1 = I₀.card := by
      rw [Finset.card_erase_of_mem haMem]
      have hPos : 0 < I₀.card := Finset.card_pos.mpr ⟨a, haMem⟩
      omega
    have hA1 : 1 ≤ Module.finrank ℂ (colBusSpace U a) := hGe1 a haMem
    omega
  -- Pick a unit generator `v ∈ colBusSpace U a`:
  have hPosDim : 0 < Module.finrank ℂ (colBusSpace U a) := by omega
  haveI : Nontrivial (colBusSpace U a) := Module.nontrivial_of_finrank_pos hPosDim
  obtain ⟨⟨v₀, hv₀Mem⟩, hv₀Ne⟩ := exists_ne (0 : colBusSpace U a)
  have hv₀VecNe : v₀ ≠ 0 := fun h => hv₀Ne (Subtype.ext h)
  have hNormSqPos : 0 < ∑ r : Label B, Complex.normSq (v₀ r) := by
    have ⟨r₀, hr₀⟩ : ∃ r₀, v₀ r₀ ≠ 0 := by
      by_contra h; push_neg at h; exact hv₀VecNe (funext h)
    exact Finset.sum_pos' (fun r _ => Complex.normSq_nonneg _) ⟨r₀, Finset.mem_univ r₀, Complex.normSq_pos.mpr hr₀⟩
  let nrm : ℝ := Real.sqrt (∑ r : Label B, Complex.normSq (v₀ r))
  have hnrmPos : 0 < nrm := Real.sqrt_pos.mpr hNormSqPos
  let v : Label B → ℂ := ((nrm⁻¹ : ℝ) : ℂ) • v₀
  have hvMem : v ∈ colBusSpace U a := Submodule.smul_mem _ _ hv₀Mem
  have hvUnit : star v ⬝ᵥ v = 1 := by
    have hSumEq : star v₀ ⬝ᵥ v₀ = ((∑ r : Label B, Complex.normSq (v₀ r) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hSq : nrm ^ 2 = ∑ r : Label B, Complex.normSq (v₀ r) := Real.sq_sqrt hNormSqPos.le
    calc star v ⬝ᵥ v
        = ((nrm⁻¹ : ℝ) : ℂ) * ((nrm⁻¹ : ℝ) : ℂ) * (star v₀ ⬝ᵥ v₀) := by
          simp only [v, star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def,
            Complex.conj_ofReal, smul_eq_mul]; ring
      _ = ((nrm⁻¹ * nrm⁻¹ * nrm ^ 2 : ℝ) : ℂ) := by
          rw [hSumEq, ← hSq]; push_cast; ring
      _ = 1 := by
          have hn : nrm ≠ 0 := hnrmPos.ne'
          rw [show nrm⁻¹ * nrm⁻¹ * nrm ^ 2 = 1 by field_simp [hn], Complex.ofReal_one]
  -- Every element of `colBusSpace U a` is a scalar multiple of `v` (since `finrank = 1`)!
  have hSpanV : ∀ u ∈ colBusSpace U a, u = (star v ⬝ᵥ u) • v := by
    intro u hu
    have hSpanTop : Submodule.span ℂ ({⟨v, hvMem⟩} : Set (colBusSpace U a)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hvSubNe : (⟨v, hvMem⟩ : colBusSpace U a) ≠ 0 := by
        intro h0
        have h1 : v = 0 := congrArg Subtype.val h0
        rw [h1, star_zero, zero_dotProduct] at hvUnit
        exact zero_ne_one hvUnit
      rw [finrank_span_singleton hvSubNe, hFinrankA]
    have hMemS : (⟨u, hu⟩ : colBusSpace U a) ∈ Submodule.span ℂ ({⟨v, hvMem⟩} : Set (colBusSpace U a)) := by
      rw [hSpanTop]; trivial
    rw [Submodule.mem_span_singleton] at hMemS
    obtain ⟨c, hc⟩ := hMemS
    have huEq : u = c • v := (congrArg Subtype.val hc).symm
    have hcEq : star v ⬝ᵥ u = c := by
      rw [huEq, dotProduct_smul, hvUnit, smul_eq_mul, mul_one]
    rw [hcEq]; exact huEq
  -- Define `W p q := star v ⬝ᵥ (fun r => U (p, r) (q, a))`:
  let W : QMat := fun p q => star v ⬝ᵥ (fun r : Label B => U (p, r) (q, a))
  have hFact : ∀ p q : Qubit, ∀ r : Label B, U (p, r) (q, a) = v r * W p q := by
    intro p q r
    have hEq := congrFun (hSpanV (fun r => U (p, r) (q, a)) (Submodule.subset_span ⟨(p, q), rfl⟩)) r
    simpa [W, Pi.smul_apply, smul_eq_mul, mul_comm] using hEq
  -- Prove `Wᴴ * W = 1` from `Uᴴ * U = 1`:
  have hWUnit : Wᴴ * W = 1 := by
    ext q₁ q₂
    have hE := congrFun (congrFun hUnit (q₁, a)) (q₂, a)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hE ⊢
    simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Label B), hFact, star_mul'] at hE
    have hPull :
        (∑ p : Qubit, ∑ r : Label B, star (v r) * star (W p q₁) * (v r * W p q₂)) =
        (star v ⬝ᵥ v) * ∑ p : Qubit, star (W p q₁) * W p q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hPull, hvUnit, one_mul] at hE
    simpa only [Prod.mk.injEq, and_true] using hE
  -- Finally, prove `supp(v)` is an `H`-clique using `hAnn` on `(localLiftA U)ᴴ` at row `a`!
  have hClique : ∀ r s : Label B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0 := by
    intro r s hrs hHrs
    have hInK : InQuantumShadowKernel ctx.ω.matrix ctx.T (Matrix.single s r (1 : ℂ)) := by
      rw [hKern]
      refine ⟨fun i => ?_, ?_⟩
      · simp only [Matrix.single_apply]
        have h : ¬ (s = i ∧ r = i) := fun ⟨hs, hr⟩ => hrs (hr.trans hs.symm)
        simp [h]
      · rw [Matrix.trace_mul_single]; simp [hHrs]
    have hPop := (ctx.hAnn (localLiftA U)ᴴ hUadj _ hInK).2 a
    rw [compressedEffect_trace_eq_diag_sum] at hPop
    have hLiftAdj : (localLiftA U)ᴴ = localLiftA Uᴴ := by
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
      by_cases hb : b₁ = b₂
      · subst hb; simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply]
      · simp [Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply, hb, Ne.symm hb]
    have hWRight : W * Wᴴ = 1 := mul_eq_one_comm.mp hWUnit
    have hDiagVal :
        (∑ q : Path, ((localLiftA U)ᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single s r (1 : ℂ)) *
            ((localLiftA U)ᴴ)ᴴ) (q, a) (q, a)) =
          star (v s) * v r := by
      rw [Matrix.conjTranspose_conjTranspose, hLiftAdj]
      have hBack : localLiftA U = (localLiftA Uᴴ)ᴴ := by rw [← hLiftAdj, Matrix.conjTranspose_conjTranspose]
      rw [hBack]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.single_apply, Fintype.sum_prod_type (α₁ := Path),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), HeadlineShadowGQFTExclusion.localLiftA_apply]
      have hTerm (q_a q_b : Qubit) :
          (∑ r_a : Qubit, ∑ r_b : Qubit, ∑ j : Label B,
            (∑ p_a : Qubit, ∑ p_b : Qubit, ∑ i : Label B,
              ((if q_b = p_b then (1 : ℂ) else 0) * star (U (p_a, i) (q_a, a))) *
                (ctx.ω.matrix (p_a, p_b) (r_a, r_b) * (if s = i ∧ r = j then 1 else 0))) *
            star ((if q_b = r_b then (1 : ℂ) else 0) * star (U (r_a, j) (q_a, a)))) =
          star (v s) * v r *
            ∑ p_a : Qubit, ∑ r_a : Qubit,
              (W r_a q_a * star (W p_a q_a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) := by
        have hInner (r_a r_b : Qubit) (j : Label B) :
            (∑ p_a : Qubit, ∑ p_b : Qubit, ∑ i : Label B,
              ((if q_b = p_b then (1 : ℂ) else 0) * star (U (p_a, i) (q_a, a))) *
                (ctx.ω.matrix (p_a, p_b) (r_a, r_b) * (if s = i ∧ r = j then 1 else 0))) =
            if j = r then ∑ p_a : Qubit, star (U (p_a, s) (q_a, a)) * ctx.ω.matrix (p_a, q_b) (r_a, r_b)
            else 0 := by
          by_cases hjr : j = r
          · subst hjr; simp only [↓reduceIte, and_true]
            refine Finset.sum_congr rfl fun p_a _ => ?_
            rw [Finset.sum_eq_single q_b]
            · rw [Finset.sum_eq_single s]
              · simp
              · intro i _ his; simp [Ne.symm his]
              · intro hm; exact (hm (Finset.mem_univ s)).elim
            · intro p_b _ hpb; refine Finset.sum_eq_zero fun i _ => by simp [Ne.symm hpb]
            · intro hm; exact (hm (Finset.mem_univ q_b)).elim
          · simp only [hjr, Ne.symm hjr, and_false, ↓reduceIte, mul_zero]
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => rfl
        simp_rw [hInner]
        have hOuter (r_a : Qubit) :
            (∑ r_b : Qubit, ∑ j : Label B,
              (if j = r then ∑ p_a : Qubit, star (U (p_a, s) (q_a, a)) * ctx.ω.matrix (p_a, q_b) (r_a, r_b)
                else 0) *
              star ((if q_b = r_b then (1 : ℂ) else 0) * star (U (r_a, j) (q_a, a)))) =
            (∑ p_a : Qubit, star (U (p_a, s) (q_a, a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b)) *
              U (r_a, r) (q_a, a) := by
          rw [Finset.sum_eq_single q_b]
          · rw [Finset.sum_eq_single r]
            · simp
            · intro j _ hjr; simp [hjr]
            · intro hm; exact (hm (Finset.mem_univ r)).elim
          · intro r_b _ hrb; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hrb]
          · intro hm; exact (hm (Finset.mem_univ q_b)).elim
        simp_rw [hOuter, hFact, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p_a _ => Finset.sum_congr rfl fun r_a _ => by ring
      simp_rw [hTerm, ← Finset.mul_sum]
      have hTrSum :
          (∑ q_a : Qubit, ∑ q_b : Qubit, ∑ p_a : Qubit, ∑ r_a : Qubit,
            (W r_a q_a * star (W p_a q_a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b)) = 1 := by
        have hSwap :
            (∑ q_a : Qubit, ∑ q_b : Qubit, ∑ p_a : Qubit, ∑ r_a : Qubit,
              (W r_a q_a * star (W p_a q_a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b)) =
            ∑ q_b : Qubit, ∑ p_a : Qubit, ∑ r_a : Qubit,
              (∑ q_a : Qubit, W r_a q_a * star (W p_a q_a)) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) := by
          simp_rw [Finset.sum_mul]
          calc
            ∑ q_a, ∑ q_b, ∑ p_a, ∑ r_a, W r_a q_a * star (W p_a q_a) * ctx.ω.matrix (p_a, q_b) (r_a, q_b)
                = ∑ q_b, ∑ q_a, ∑ p_a, ∑ r_a, W r_a q_a * star (W p_a q_a) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) :=
                  Finset.sum_comm
            _ = ∑ q_b, ∑ p_a, ∑ q_a, ∑ r_a, W r_a q_a * star (W p_a q_a) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) := by
                  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ q_b, ∑ p_a, ∑ r_a, ∑ q_a, W r_a q_a * star (W p_a q_a) * ctx.ω.matrix (p_a, q_b) (r_a, q_b) := by
                  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hSwap]
        have hWId (p_a r_a : Qubit) :
            (∑ q_a : Qubit, W r_a q_a * star (W p_a q_a)) = if r_a = p_a then 1 else 0 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
            congrFun (congrFun hWRight r_a) p_a
        simp_rw [hWId]
        have hCollapse :
            (∑ q_b : Qubit, ∑ p_a : Qubit, ∑ r_a : Qubit,
              (if r_a = p_a then (1 : ℂ) else 0) * ctx.ω.matrix (p_a, q_b) (r_a, q_b)) =
            ctx.ω.matrix.trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q_b _ => Finset.sum_congr rfl fun p_a _ => ?_
          rw [Finset.sum_eq_single p_a]
          · simp
          · intro r_a _ hr; simp [hr]
          · intro hm; exact (hm (Finset.mem_univ p_a)).elim
        rw [hCollapse, ctx.ω.trace_one]
      rw [hTrSum, mul_one]
    rw [hDiagVal] at hPop
    rcases mul_eq_zero.mp hPop with hvs | hvr
    · exact Or.inr (star_eq_zero.mp hvs)
    · exact Or.inl hvr
  exact ⟨v, W, hvUnit, hWUnit, hFact, hClique⟩

/-- Mirror of Theorem 2 for `.siteB` letters (`HasFullBobSliceSpan` via `ctx.swap`). -/
theorem ctx_fullSliceB_inactive_product_and_clique (ctx : QuantumContext B)
    (hFull : HasFullBobSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (V : LocalGate B) (hV : localLiftB V ∈ ctx.G) (hVadj : (localLiftB V)ᴴ ∈ ctx.G)
    (a : Label B) (haInact : ∀ b : Label B, H a b = 0) :
    ∃ (v : Label B → ℂ) (W : QMat),
      (star v ⬝ᵥ v = 1) ∧ Wᴴ * W = 1 ∧
      (∀ p q : Qubit, ∀ r : Label B, V (p, r) (q, a) = v r * W p q) ∧
      (∀ r s : Label B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0) := by
  have hFullSw : HasFullAliceSliceSpan ctx.swap.ω.matrix := by
    intro M
    obtain ⟨c, hc⟩ := hFull M
    refine ⟨c, ?_⟩
    rw [hc]
    ext b₁ b₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rfl
  have hSwapLiftA : ∀ g : LocalGate B, swapWholeMatrix (localLiftA g) = localLiftB g := fun g => by
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp [swapWholeMatrix, swapWholeEquiv, HeadlineShadowGQFTExclusion.localLiftA_apply,
      HeadlineShadowGQFTExclusion.localLiftB_apply]
  have hVSw : localLiftA V ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA V) ∈ ctx.G; rwa [hSwapLiftA]
  have hVadjSw : (localLiftA V)ᴴ ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA V)ᴴ ∈ ctx.G
    rw [swapWholeMatrix_conjTranspose, hSwapLiftA]; exact hVadj
  have hKernSw : ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := by
    intro X
    have hTrEq (j : Label B) :
        (compressedEffect ctx.swap.ω.matrix ctx.swap.T j * X).trace =
          (compressedEffect ctx.ω.matrix ctx.T j * X).trace := by
      rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
      have hKSwap : swapPathMatrix ctx.ω.matrix ⊗ₖ X = swapWholeMatrix (ctx.ω.matrix ⊗ₖ X) := by
        ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
      have hConj : ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ X) * ctx.swap.Tᴴ =
          swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) := by
        change swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ X) * (swapWholeMatrix ctx.T)ᴴ = _
        rw [hKSwap, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
      rw [hConj]
      exact (Equiv.prodComm Qubit Qubit).sum_comp
        (fun q : Path => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (q, j) (q, j))
    exact (⟨fun ⟨h1, h2⟩ => ⟨fun j => by rw [← hTrEq j]; exact h1 j, h2⟩,
      fun ⟨h1, h2⟩ => ⟨fun j => by rw [hTrEq j]; exact h1 j, h2⟩⟩ :
      InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
        InQuantumShadowKernel ctx.ω.matrix ctx.T X).trans (hKern X)
  exact ctx_fullSliceA_inactive_product_and_clique ctx.swap hFullSw H hH hKernSw V hVSw hVadjSw a haInact

omit [Fintype B] [Nonempty B] in
/-- Corollary on no-cross same-sign `H`: the clique-support vector `v` of every inactive label
has constant order (`r.1 = s.1`) and constant `f`-sign (`f r = f s`) on its support! -/
theorem inactive_clique_const_order_and_sign {f : Label B → ℂ} {H : BusMat B}
    (hNoCross : ∀ i j, i.1 ≠ j.1 → H i j = 0)
    (hSameSign : ∀ i j, f i ≠ f j → H i j = 0)
    {v : Label B → ℂ} (hClique : ∀ r s : Label B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0)
    {r s : Label B} (hr : v r ≠ 0) (hs : v s ≠ 0) :
    r.1 = s.1 ∧ f r = f s := by
  by_cases hrs : r = s
  · subst hrs; exact ⟨rfl, rfl⟩
  · have hHrs : H r s ≠ 0 := by
      intro h0; rcases hClique r s hrs h0 with h | h
      · exact hr h
      · exact hs h
    exact ⟨by_contra fun hne => hHrs (hNoCross r s hne),
      by_contra fun hne => hHrs (hSameSign r s hne)⟩

end FullSliceInactiveClique

/-! ## Section 3: Exact `ℚ(i)` Full-Group Strongly-NPT Abstract `⟨T, Tᴴ, D⟩` Countermodel
(`M_BELL_NPT_NOCROSS_C1_Q`) on `B = Fin 3` (`FS13` Obstruction) -/

section AbstractTDCountermodel

private abbrev Bus3 := Label (Fin 3)
private abbrev BusMat3 := BusMat (Fin 3)
private abbrev Gate3 := Gate (Fin 3)

/-- Explicit `ℚ(i)` Pauli matrices `X₂`, `Y₂`, and phase gate `S₂` (`S₂ X₂ S₂ᴴ = Y₂`). -/
private def pauliX : QMat := Matrix.of fun i j : Qubit => if i ≠ j then 1 else 0
private def pauliY : QMat := Matrix.of fun i j : Qubit =>
  if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0
private def phaseS : QMat := Matrix.of fun i j : Qubit =>
  if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then Complex.I else 0

private def c1LA : Qubit → QMat := fun c => if c = 0 then pauliX else pauliY

/-- Exact `ℚ(i)` four Bell projectors `bellP 0 = |Φ⁺⟩⟨Φ⁺|`, `bellP 1 = |Φ⁻⟩⟨Φ⁻|`,
`bellP 2 = |Ψ⁺⟩⟨Ψ⁺|`, `bellP 3 = |Ψ⁻⟩⟨Ψ⁻|`. -/
private def bellP : Fin 4 → Matter
  | 0 => Matrix.of fun p q : Path =>
      if (p = (0, 0) ∨ p = (1, 1)) ∧ (q = (0, 0) ∨ q = (1, 1)) then (1 / 2 : ℂ) else 0
  | 1 => Matrix.of fun p q : Path =>
      if p = (0, 0) ∧ q = (0, 0) then (1 / 2 : ℂ)
      else if p = (1, 1) ∧ q = (1, 1) then (1 / 2 : ℂ)
      else if p = (0, 0) ∧ q = (1, 1) then (-1 / 2 : ℂ)
      else if p = (1, 1) ∧ q = (0, 0) then (-1 / 2 : ℂ)
      else 0
  | 2 => Matrix.of fun p q : Path =>
      if (p = (0, 1) ∨ p = (1, 0)) ∧ (q = (0, 1) ∨ q = (1, 0)) then (1 / 2 : ℂ) else 0
  | 3 => Matrix.of fun p q : Path =>
      if p = (0, 1) ∧ q = (0, 1) then (1 / 2 : ℂ)
      else if p = (1, 0) ∧ q = (1, 0) then (1 / 2 : ℂ)
      else if p = (0, 1) ∧ q = (1, 0) then (-1 / 2 : ℂ)
      else if p = (1, 0) ∧ q = (0, 1) then (-1 / 2 : ℂ)
      else 0

private lemma bellP_herm (k : Fin 4) : (bellP k)ᴴ = bellP k := by
  fin_cases k <;> ext ⟨a1, b1⟩ ⟨a2, b2⟩ <;>
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [bellP, Matrix.conjTranspose_apply]

private lemma bellP_mul (j k : Fin 4) : bellP j * bellP k = if j = k then bellP j else 0 := by
  fin_cases j <;> fin_cases k <;> ext ⟨a1, b1⟩ ⟨a2, b2⟩ <;>
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [bellP, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

private lemma bellP_sum : bellP 0 + bellP 1 + bellP 2 + bellP 3 = 1 := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [bellP] <;> norm_num

/-- Exact `ℚ(i)` rank-4 separable matter state `ω` of `M_BELL_NPT_NOCROSS_C1_Q`:
`diag(1/10, 7/10, 1/10, 1/10) + (7/80)(|01⟩⟨10| + |10⟩⟨01|)`. -/
private def c1OmegaMat : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then (1 / 10 : ℂ)
  else if p = (0, 1) ∧ q = (0, 1) then (7 / 10 : ℂ)
  else if p = (1, 0) ∧ q = (1, 0) then (1 / 10 : ℂ)
  else if p = (1, 1) ∧ q = (1, 1) then (1 / 10 : ℂ)
  else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then (7 / 80 : ℂ)
  else 0

private def c1OmegaPhi : Matter := (1 / 10 : ℂ) • (bellP 0 + bellP 1)
private def c1OmegaPsi : Matter := Matrix.of fun p q : Path =>
  if p = (0, 1) ∧ q = (0, 1) then (7 / 10 : ℂ)
  else if p = (1, 0) ∧ q = (1, 0) then (1 / 10 : ℂ)
  else if (p = (0, 1) ∧ q = (1, 0)) ∨ (p = (1, 0) ∧ q = (0, 1)) then (7 / 80 : ℂ)
  else 0

private lemma c1Omega_split : c1OmegaMat = c1OmegaPhi + c1OmegaPsi := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [c1OmegaMat, c1OmegaPhi, c1OmegaPsi, bellP] <;> norm_num

private lemma bellP_orth_omegaPsi (k : Fin 4) (hk : k = 0 ∨ k = 1) :
    bellP k * c1OmegaPsi = 0 ∧ c1OmegaPsi * bellP k = 0 := by
  rcases hk with rfl | rfl <;>
  · constructor <;>
    · ext ⟨a1, b1⟩ ⟨a2, b2⟩
      fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
        simp [bellP, c1OmegaPsi, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma bellP_orth_omegaPhi (k : Fin 4) (hk : k = 2 ∨ k = 3) :
    bellP k * c1OmegaPhi = 0 ∧ c1OmegaPhi * bellP k = 0 := by
  rcases hk with rfl | rfl <;>
    simp [c1OmegaPhi, Matrix.mul_add, Matrix.add_mul, bellP_mul]

/-- Helper for pure qubit density matrices `|v⟩⟨v|`. -/
private def sepPureQ (v : Qubit → ℂ) (hv : star v ⬝ᵥ v = 1) : Density Qubit where
  matrix := Matrix.vecMulVec v (star v)
  positive := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · rw [Matrix.IsHermitian]; ext a b; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    · have hEq : star w ⬝ᵥ (Matrix.vecMulVec v (star v)) *ᵥ w = star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hEq, mul_comm, Complex.star_def, Complex.mul_conj]
      exact Complex.le_def.mpr ⟨Complex.normSq_nonneg _, rfl⟩
  trace_one := by
    have hEq : (Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ v := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [hEq, hv]

private def sepBasisQ (b : Qubit) : Density Qubit :=
  sepPureQ (fun q => if q = b then 1 else 0) (by fin_cases b <;> simp [dotProduct])

private lemma c_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private def sepPhaseQ (k : Fin 4) : Density Qubit :=
  sepPureQ (fun q => (2 : ℂ)⁻¹ * (if q = 0 then 1 else
      match k with | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I) *
      (Real.sqrt 2 : ℂ)) (by
    fin_cases k <;>
    · simp [dotProduct, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal]
      ring_nf
      simp [c_sqrt2_sq]
      try norm_num)

private lemma c1OmegaMat_separable : Classification.SeparableMatrix c1OmegaMat := by
  let p : Fin 8 → ℝ := fun k =>
    match k with
    | 0 | 1 | 2 | 3 => 7 / 80
    | 4 => 1 / 80
    | 5 => 49 / 80
    | 6 => 1 / 80
    | 7 => 1 / 80
  let α : Fin 8 → Density Qubit := fun k =>
    match k with
    | 0 => sepPhaseQ 0 | 1 => sepPhaseQ 1 | 2 => sepPhaseQ 2 | 3 => sepPhaseQ 3
    | 4 => sepBasisQ 0 | 5 => sepBasisQ 0 | 6 => sepBasisQ 1 | 7 => sepBasisQ 1
  let β : Fin 8 → Density Qubit := fun k =>
    match k with
    | 0 => sepPhaseQ 0 | 1 => sepPhaseQ 1 | 2 => sepPhaseQ 2 | 3 => sepPhaseQ 3
    | 4 => sepBasisQ 0 | 5 => sepBasisQ 1 | 6 => sepBasisQ 0 | 7 => sepBasisQ 1
  have hsq4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    calc ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [c_sqrt2_sq]
      _ = 4 := by norm_num
  refine ⟨8, p, α, β, fun k => by fin_cases k <;> norm_num [p], ?_, ?_⟩
  · simp [Fin.sum_univ_eight, p]; norm_num
  · ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    · simp [c1OmegaMat, Fin.sum_univ_eight, p, α, β, sepPhaseQ, sepBasisQ, sepPureQ,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply,
        Complex.real_smul, Complex.conj_ofReal]
      try (ring_nf; simp [hsq4]; try norm_num)

private def c1Omega : Density Path where
  matrix := c1OmegaMat
  positive := by
    obtain ⟨n, p, α, β, hp, _, hω⟩ := c1OmegaMat_separable
    rw [hω]
    exact posSemidef_finset_sum Finset.univ _ fun k _ =>
      ((α k).positive.kronecker (β k).positive).smul (hp k)
  trace_one := by
    simp [c1OmegaMat, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

/-- Bus unitary `V0` (real symmetric involution on `{(0,0), (0,1)}` with `(3/5, 4/5)` and swap `(0,2) ↔ (1,2)`). -/
private def c1V0 : BusMat3 := Matrix.of fun r i : Bus3 =>
  if r = (0, 0) ∧ i = (0, 0) then (3 / 5 : ℂ)
  else if r = (0, 0) ∧ i = (0, 1) then (4 / 5 : ℂ)
  else if r = (0, 1) ∧ i = (0, 0) then (4 / 5 : ℂ)
  else if r = (0, 1) ∧ i = (0, 1) then (-3 / 5 : ℂ)
  else if r = (0, 2) ∧ i = (1, 2) then 1
  else if r = (1, 2) ∧ i = (0, 2) then 1
  else if r = (1, 0) ∧ i = (1, 0) then 1
  else if r = (1, 1) ∧ i = (1, 1) then 1
  else 0

/-- 5-cycle bus permutation `σ_V2`: fixes `(0,0)` and cycles `(0,1) → (0,2) → (1,0) → (1,1) → (1,2) → (0,1)`. -/
private def c1PermV2 : Equiv.Perm Bus3 where
  toFun
    | (0, 0) => (0, 0)
    | (0, 1) => (0, 2)
    | (0, 2) => (1, 0)
    | (1, 0) => (1, 1)
    | (1, 1) => (1, 2)
    | (1, 2) => (0, 1)
  invFun
    | (0, 0) => (0, 0)
    | (0, 2) => (0, 1)
    | (1, 0) => (0, 2)
    | (1, 1) => (1, 0)
    | (1, 2) => (1, 1)
    | (0, 1) => (1, 2)
  left_inv := by rintro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl
  right_inv := by rintro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> rfl

/-- Permutation matrix of `σ` with unit-modulus phases `α`. -/
private def monomialBus (σ : Equiv.Perm Bus3) (α : Bus3 → ℂ) : BusMat3 :=
  Matrix.of fun r i : Bus3 => if r = σ i then α i else 0

private def c1V2 : BusMat3 := monomialBus c1PermV2 (fun _ => 1)

/-- Closed subgroup of real block-diagonal (`{(0,0), (0,1)}` orthogonal, rest monomial) bus unitaries. -/
private def IsPhiBusUnit (U : BusMat3) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
  (∀ r i, star (U r i) = U r i) ∧
  (∀ r i, ((r = (0, 0) ∨ r = (0, 1)) ↔ ¬ (i = (0, 0) ∨ i = (0, 1))) → U r i = 0) ∧
  (∀ r, r ≠ (0, 0) → r ≠ (0, 1) → ∀ i j, i ≠ j → U r i = 0 ∨ U r j = 0) ∧
  (∀ i, i ≠ (0, 0) → i ≠ (0, 1) → ∀ r s, r ≠ s → U r i = 0 ∨ U s i = 0)

/-- Closed subgroup of monomial (phase-permutation) bus unitaries. -/
private def IsMonomialBusUnit (U : BusMat3) : Prop :=
  ∃ (σ : Equiv.Perm Bus3) (α : Bus3 → ℂ), (∀ i, star (α i) * α i = 1) ∧ U = monomialBus σ α

/-- Closed Bell-diagonal subgroup `NoCrossC1BellGroup` containing `T`, `Tᴴ`, and `D`. -/
private def NoCrossC1BellGroup : Set Gate3 :=
  { W | ∃ (c : Fin 4 → ℂ) (UΦ UΨ : BusMat3),
      (∀ k, star (c k) * c k = 1) ∧ IsPhiBusUnit UΦ ∧ IsMonomialBusUnit UΨ ∧
      W = (c 0 • bellP 0 + c 1 • bellP 1) ⊗ₖ UΦ + (c 2 • bellP 2 + c 3 • bellP 3) ⊗ₖ UΨ }

private def c1T : Gate3 :=
  (bellP 0 + bellP 1) ⊗ₖ c1V0 + (bellP 2 + Complex.I • bellP 3) ⊗ₖ c1V2

private def c1ZOrd : BusMat3 := Matrix.diagonal fun r : Bus3 => if r.1 = 0 then (1 : ℂ) else -1

private def c1f : Bus3 → ℂ
  | (0, 0) => 1
  | (0, 1) => 1
  | (0, 2) => -1
  | (1, 0) => -1
  | (1, 1) => -1
  | (1, 2) => 1

private def c1H : BusMat3 := Matrix.of fun r i : Bus3 =>
  if (r = (0, 0) ∧ i = (0, 1)) ∨ (r = (0, 1) ∧ i = (0, 0)) then 1 else 0

private lemma monomialBus_unit (σ : Equiv.Perm Bus3) (α : Bus3 → ℂ) (hα : ∀ i, star (α i) * α i = 1) :
    (monomialBus σ α)ᴴ * monomialBus σ α = 1 ∧ monomialBus σ α * (monomialBus σ α)ᴴ = 1 := by
  have hL : (monomialBus σ α)ᴴ * monomialBus σ α = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, monomialBus, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact hα i
      · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        simp [hij, hne]
    · intro r _ hr; simp [hr]
    · intro hm; exact (hm (Finset.mem_univ (σ i))).elim
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

private lemma isMonomialBusUnit_one : IsMonomialBusUnit 1 :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => by simp, by
    ext r i; by_cases h : r = i <;> simp [monomialBus, Matrix.one_apply, h]⟩

private lemma isMonomialBusUnit_mul {U V : BusMat3} (hU : IsMonomialBusUnit U) (hV : IsMonomialBusUnit V) :
    IsMonomialBusUnit (U * V) := by
  obtain ⟨σ₁, α₁, hα₁, rfl⟩ := hU
  obtain ⟨σ₂, α₂, hα₂, rfl⟩ := hV
  refine ⟨σ₂.trans σ₁, fun i => α₁ (σ₂ i) * α₂ i, fun i => ?_, ?_⟩
  · calc star (α₁ (σ₂ i) * α₂ i) * (α₁ (σ₂ i) * α₂ i)
        = (star (α₁ (σ₂ i)) * α₁ (σ₂ i)) * (star (α₂ i) * α₂ i) := by rw [star_mul']; ring
      _ = 1 := by rw [hα₁, hα₂, mul_one]
  · ext r i
    simp only [Matrix.mul_apply, monomialBus, Matrix.of_apply, Equiv.trans_apply]
    rw [Finset.sum_eq_single (σ₂ i)]
    · by_cases h : r = σ₁ (σ₂ i) <;> simp [h]
    · intro k _ hk; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ (σ₂ i))).elim

private lemma isMonomialBusUnit_adj {U : BusMat3} (hU : IsMonomialBusUnit U) :
    IsMonomialBusUnit Uᴴ := by
  obtain ⟨σ, α, hα, rfl⟩ := hU
  refine ⟨σ.symm, fun i => star (α (σ.symm i)), fun i => ?_, ?_⟩
  · rw [star_star, mul_comm]; exact hα (σ.symm i)
  · ext r i
    simp only [Matrix.conjTranspose_apply, monomialBus, Matrix.of_apply]
    by_cases h : r = σ.symm i
    · subst h; simp
    · have h' : i ≠ σ r := fun he => h (by rw [he, σ.symm_apply_apply])
      simp [h, h']

private lemma isPhiBusUnit_one : IsPhiBusUnit 1 := by
  refine ⟨by simp, by simp, fun r i => ?_, fun r i h => ?_, fun r _ _ i j hij => ?_, fun i _ _ r s hrs => ?_⟩
  · by_cases h : r = i <;> simp [Matrix.one_apply, h]
  · have hne : r ≠ i := by rintro rfl; exact (h.mp (by tauto)) (by tauto)
    simp [hne]
  · by_cases h : r = i
    · subst h; exact Or.inr (by simp [hij])
    · exact Or.inl (by simp [h])
  · by_cases h : r = i
    · subst h; exact Or.inr (by simp [hrs.symm])
    · exact Or.inl (by simp [h])

private lemma isPhiBusUnit_adj {U : BusMat3} (hU : IsPhiBusUnit U) : IsPhiBusUnit Uᴴ := by
  obtain ⟨hL, hR, hReal, hBlk, hRow, hCol⟩ := hU
  refine ⟨by simpa using hR, by simpa using hL, fun r i => ?_, fun r i h => ?_,
    fun r hr0 hr1 i j hij => ?_, fun i hi0 hi1 r s hrs => ?_⟩
  · simp [Matrix.conjTranspose_apply, hReal i r]
  · simp only [Matrix.conjTranspose_apply]
    rw [hBlk i r (by tauto), star_zero]
  · simp only [Matrix.conjTranspose_apply]
    rcases hCol r hr0 hr1 i j hij with h1 | h2
    · exact Or.inl (by rw [h1, star_zero])
    · exact Or.inr (by rw [h2, star_zero])
  · simp only [Matrix.conjTranspose_apply]
    rcases hRow i hi0 hi1 r s hrs with h1 | h2
    · exact Or.inl (by rw [h1, star_zero])
    · exact Or.inr (by rw [h2, star_zero])

private lemma isPhiBusUnit_mul {U V : BusMat3} (hU : IsPhiBusUnit U) (hV : IsPhiBusUnit V) :
    IsPhiBusUnit (U * V) := by
  obtain ⟨hUL, hUR, hUReal, hUBlk, hURow, hUCol⟩ := hU
  obtain ⟨hVL, hVR, hVReal, hVBlk, hVRow, hVCol⟩ := hV
  refine ⟨?_, ?_, fun r i => ?_, fun r i h => ?_, fun r hr0 hr1 i j hij => ?_, fun i hi0 hi1 r s hrs => ?_⟩
  · calc (U * V)ᴴ * (U * V) = Vᴴ * (Uᴴ * U) * V := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUL, Matrix.mul_one, hVL]
  · calc (U * V) * (U * V)ᴴ = U * (V * Vᴴ) * Uᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hVR, Matrix.mul_one, hUR]
  · simp only [Matrix.mul_apply, star_sum, star_mul', hUReal, hVReal]
  · simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = (0, 0) ∨ k = (0, 1)
    · by_cases hr : r = (0, 0) ∨ r = (0, 1)
      · rw [hVBlk k i (by tauto), mul_zero]
      · rw [hUBlk r k (by tauto), zero_mul]
    · by_cases hr : r = (0, 0) ∨ r = (0, 1)
      · rw [hUBlk r k (by tauto), zero_mul]
      · rw [hVBlk k i (by tauto), mul_zero]
  · by_cases hAll0 : ∀ k, U r k = 0
    · exact Or.inl (by simp [Matrix.mul_apply, hAll0])
    · push_neg at hAll0
      obtain ⟨k₀, hk₀⟩ := hAll0
      have hk₀Out : k₀ ≠ (0, 0) ∧ k₀ ≠ (0, 1) := by
        constructor <;> intro hk
        · exact hk₀ (hUBlk r k₀ (by simp [hr0, hr1, hk]))
        · exact hk₀ (hUBlk r k₀ (by simp [hr0, hr1, hk]))
      have hEval (x : Bus3) : (U * V) r x = U r k₀ * V k₀ x := by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single k₀]
        · intro k _ hkk; rw [(hURow r hr0 hr1 k k₀ hkk).resolve_right hk₀, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ k₀)).elim
      rw [hEval i, hEval j]
      rcases hVRow k₀ hk₀Out.1 hk₀Out.2 i j hij with h1 | h2
      · exact Or.inl (by rw [h1, mul_zero])
      · exact Or.inr (by rw [h2, mul_zero])
  · by_cases hAll0 : ∀ k, V k i = 0
    · exact Or.inl (by simp [Matrix.mul_apply, hAll0])
    · push_neg at hAll0
      obtain ⟨k₀, hk₀⟩ := hAll0
      have hk₀Out : k₀ ≠ (0, 0) ∧ k₀ ≠ (0, 1) := by
        constructor <;> intro hk
        · exact hk₀ (hVBlk k₀ i (by simp [hi0, hi1, hk]))
        · exact hk₀ (hVBlk k₀ i (by simp [hi0, hi1, hk]))
      have hEval (x : Bus3) : (U * V) x i = U x k₀ * V k₀ i := by
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_single k₀]
        · intro k _ hkk; rw [(hVCol i hi0 hi1 k k₀ hkk).resolve_right hk₀, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ k₀)).elim
      rw [hEval r, hEval s]
      rcases hUCol k₀ hk₀Out.1 hk₀Out.2 r s hrs with h1 | h2
      · exact Or.inl (by rw [h1, zero_mul])
      · exact Or.inr (by rw [h2, zero_mul])

private lemma c1V0_isPhiBusUnit : IsPhiBusUnit c1V0 := by
  have hSym : c1V0ᴴ = c1V0 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1V0, Matrix.conjTranspose_apply]
  have hSq : c1V0 * c1V0 = 1 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1V0, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_num
  have hMonoRow : ∀ r i : Bus3, r ≠ (0, 0) → r ≠ (0, 1) → c1V0 r i ≠ 0 →
      i = if r = (0, 2) then (1, 2) else if r = (1, 2) then (0, 2) else r := by
    rintro ⟨q1, b1⟩ ⟨q2, b2⟩ h0 h1 hne
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1V0] at h0 h1 hne ⊢
  refine ⟨by rw [hSym, hSq], by rw [hSym, hSq], ?_, ?_, ?_, ?_⟩
  · rintro ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;> simp [c1V0]
  · rintro ⟨q1, b1⟩ ⟨q2, b2⟩ h
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1V0] at h ⊢
  · intro r h0 h1 i j hij
    by_contra h; push_neg at h
    exact hij ((hMonoRow r i h0 h1 h.1).trans (hMonoRow r j h0 h1 h.2).symm)
  · intro i h0 h1 r s hrs
    have hSymEntry : ∀ x y : Bus3, c1V0 x y = c1V0 y x := fun x y => by
      have h1' := congrFun (congrFun hSym y) x
      have hReal : ∀ a b : Bus3, star (c1V0 a b) = c1V0 a b := by
        rintro ⟨q1, b1⟩ ⟨q2, b2⟩
        fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;> simp [c1V0]
      simpa [Matrix.conjTranspose_apply, hReal] using h1'
    by_contra h; push_neg at h
    rw [hSymEntry r i] at h
    rw [hSymEntry s i] at h
    exact hrs ((hMonoRow i r h0 h1 h.1).trans (hMonoRow i s h0 h1 h.2).symm)

private lemma c1ZOrd_isPhiBusUnit : IsPhiBusUnit c1ZOrd := by
  have hSq : c1ZOrd * c1ZOrd = 1 := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1ZOrd, Matrix.mul_apply, Matrix.diagonal_apply]
  have hHerm : c1ZOrdᴴ = c1ZOrd := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1ZOrd, Matrix.conjTranspose_apply]
  refine ⟨by rw [hHerm, hSq], by rw [hHerm, hSq], ?_, ?_, ?_, ?_⟩
  · rintro ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1ZOrd]
  · rintro ⟨q1, b1⟩ ⟨q2, b2⟩ h
    have hne : (q1, b1) ≠ (q2, b2) := by rintro he; cases he; exact (h.mp (by tauto)) (by tauto)
    simp [c1ZOrd, hne]
  · rintro r _ _ i j hij
    by_cases h : r = i
    · subst h; exact Or.inr (by simp [c1ZOrd, hij])
    · exact Or.inl (by simp [c1ZOrd, h])
  · rintro i _ _ r s hrs
    by_cases h : r = i
    · subst h; exact Or.inr (by simp [c1ZOrd, hrs.symm])
    · exact Or.inl (by simp [c1ZOrd, h])

/-- Algebra helper for multiplying two Bell-block-diagonal operators in `NoCrossC1BellGroup`. -/
private lemma bellGroup_block_mul (a0 a1 a2 a3 b0 b1 b2 b3 : ℂ) (U₁ V₁ U₂ V₂ : BusMat3) :
    ((a0 • bellP 0 + a1 • bellP 1) ⊗ₖ U₁ + (a2 • bellP 2 + a3 • bellP 3) ⊗ₖ V₁) *
    ((b0 • bellP 0 + b1 • bellP 1) ⊗ₖ U₂ + (b2 • bellP 2 + b3 • bellP 3) ⊗ₖ V₂) =
      ((a0 * b0) • bellP 0 + (a1 * b1) • bellP 1) ⊗ₖ (U₁ * U₂) +
      ((a2 * b2) • bellP 2 + (a3 * b3) • bellP 3) ⊗ₖ (V₁ * V₂) := by
  have h01 : (a0 • bellP 0 + a1 • bellP 1) * (b0 • bellP 0 + b1 • bellP 1) =
      (a0 * b0) • bellP 0 + (a1 * b1) • bellP 1 := by
    simp [Matrix.add_mul, Matrix.mul_add, bellP_mul, smul_smul, mul_comm]
  have h23 : (a2 • bellP 2 + a3 • bellP 3) * (b2 • bellP 2 + b3 • bellP 3) =
      (a2 * b2) • bellP 2 + (a3 * b3) • bellP 3 := by
    simp [Matrix.add_mul, Matrix.mul_add, bellP_mul, smul_smul, mul_comm]
  have h01_23 : (a0 • bellP 0 + a1 • bellP 1) * (b2 • bellP 2 + b3 • bellP 3) = 0 := by
    simp [Matrix.add_mul, Matrix.mul_add, bellP_mul]
  have h23_01 : (a2 • bellP 2 + a3 • bellP 3) * (b0 • bellP 0 + b1 • bellP 1) = 0 := by
    simp [Matrix.add_mul, Matrix.mul_add, bellP_mul]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    h01, h23, h01_23, h23_01]
  simp

private lemma bellGroup_block_adj (a0 a1 a2 a3 : ℂ) (U V : BusMat3) :
    ((a0 • bellP 0 + a1 • bellP 1) ⊗ₖ U + (a2 • bellP 2 + a3 • bellP 3) ⊗ₖ V)ᴴ =
      (star a0 • bellP 0 + star a1 • bellP 1) ⊗ₖ Uᴴ +
      (star a2 • bellP 2 + star a3 • bellP 3) ⊗ₖ Vᴴ := by
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_smul, bellP_herm]

private lemma c1D_eq_bellBlock :
    sharedTemporalOp (B := Fin 3) c1LA c1LA =
      ((1 : ℂ) • bellP 0 + (-1 : ℂ) • bellP 1) ⊗ₖ c1ZOrd +
      ((1 : ℂ) • bellP 2 + (-1 : ℂ) • bellP 3) ⊗ₖ (1 : BusMat3) := by
  have hXX : pauliX ⊗ₖ pauliX = bellP 0 - bellP 1 + bellP 2 - bellP 3 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [pauliX, bellP, Matrix.kroneckerMap_apply] <;> norm_num
  have hYY : pauliY ⊗ₖ pauliY = -bellP 0 + bellP 1 + bellP 2 - bellP 3 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [pauliY, bellP, Matrix.kroneckerMap_apply] <;> norm_num
  have h10 : ((1 : Qubit) ≠ 0) := by decide
  ext ⟨p, r⟩ ⟨q, i⟩
  simp only [sharedTemporalOp, Fin.sum_univ_two, c1LA, ↓reduceIte, h10,
    Matrix.add_apply, Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply,
    c1ZOrd, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hXX, hYY, Matrix.sub_apply,
    Matrix.neg_apply]
  by_cases hri : r = i
  · subst hri
    rcases r with ⟨rq, rb⟩
    fin_cases rq <;> simp <;> ring
  · simp [hri]

private lemma c1D_mem_group : sharedTemporalOp (B := Fin 3) c1LA c1LA ∈ NoCrossC1BellGroup := by
  refine ⟨![1, -1, 1, -1], c1ZOrd, 1, ?_, c1ZOrd_isPhiBusUnit, isMonomialBusUnit_one, c1D_eq_bellBlock⟩
  intro k; fin_cases k <;> simp

private lemma c1T_mem_group : c1T ∈ NoCrossC1BellGroup := by
  refine ⟨![1, 1, 1, Complex.I], c1V0, c1V2, ?_, c1V0_isPhiBusUnit,
    ⟨c1PermV2, fun _ => 1, fun _ => by simp, rfl⟩, ?_⟩
  · intro k; fin_cases k <;> simp
  · simp [c1T]

private lemma c1Group_one : (1 : Gate3) ∈ NoCrossC1BellGroup := by
  refine ⟨fun _ => 1, 1, 1, fun _ => by simp, isPhiBusUnit_one, isMonomialBusUnit_one, ?_⟩
  ext ⟨p, r⟩ ⟨q, i⟩
  have hSum := congrFun (congrFun bellP_sum p) q
  simp only [Matrix.add_apply, Matrix.one_apply] at hSum
  by_cases hri : r = i
  · subst hri
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      one_mul, Matrix.one_apply, ↓reduceIte, mul_one, Prod.mk.injEq, and_true]
    linear_combination -hSum
  · simp [Matrix.add_apply, Matrix.kroneckerMap_apply, hri]

private lemma c1Group_mul {W₁ W₂ : Gate3} (h₁ : W₁ ∈ NoCrossC1BellGroup) (h₂ : W₂ ∈ NoCrossC1BellGroup) :
    W₁ * W₂ ∈ NoCrossC1BellGroup := by
  obtain ⟨a, U₁, V₁, ha, hU₁, hV₁, rfl⟩ := h₁
  obtain ⟨b, U₂, V₂, hb, hU₂, hV₂, rfl⟩ := h₂
  refine ⟨fun k => a k * b k, U₁ * U₂, V₁ * V₂, fun k => ?_,
    isPhiBusUnit_mul hU₁ hU₂, isMonomialBusUnit_mul hV₁ hV₂,
    bellGroup_block_mul (a 0) (a 1) (a 2) (a 3) (b 0) (b 1) (b 2) (b 3) U₁ V₁ U₂ V₂⟩
  calc star (a k * b k) * (a k * b k)
      = (star (a k) * a k) * (star (b k) * b k) := by rw [star_mul']; ring
    _ = 1 := by rw [ha k, hb k, mul_one]

private lemma c1Group_adj {W : Gate3} (hW : W ∈ NoCrossC1BellGroup) : Wᴴ ∈ NoCrossC1BellGroup := by
  obtain ⟨a, U, V, ha, hU, hV, rfl⟩ := hW
  refine ⟨fun k => star (a k), Uᴴ, Vᴴ, fun k => by rw [star_star, mul_comm]; exact ha k,
    isPhiBusUnit_adj hU, isMonomialBusUnit_adj hV, bellGroup_block_adj (a 0) (a 1) (a 2) (a 3) U V⟩

private lemma c1Group_unit {W : Gate3} (hW : W ∈ NoCrossC1BellGroup) : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  obtain ⟨a, U, V, ha, hU, hV, rfl⟩ := hW
  obtain ⟨σ, α, hα, rfl⟩ := hV
  have hM := monomialBus_unit σ α hα
  have hL : ((a 0 • bellP 0 + a 1 • bellP 1) ⊗ₖ U + (a 2 • bellP 2 + a 3 • bellP 3) ⊗ₖ monomialBus σ α)ᴴ *
      ((a 0 • bellP 0 + a 1 • bellP 1) ⊗ₖ U + (a 2 • bellP 2 + a 3 • bellP 3) ⊗ₖ monomialBus σ α) = 1 := by
    rw [bellGroup_block_adj, bellGroup_block_mul, hU.1, hM.1]
    simp only [ha 0, ha 1, ha 2, ha 3, one_smul]
    ext ⟨p, r⟩ ⟨q, i⟩
    have hSum := congrFun (congrFun bellP_sum p) q
    simp only [Matrix.add_apply, Matrix.one_apply] at hSum
    by_cases hri : r = i
    · subst hri
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte,
        mul_one, Prod.mk.injEq, and_true]
      linear_combination hSum
    · simp [Matrix.add_apply, Matrix.kroneckerMap_apply, hri]
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

/-- Exact `6×6` reached-comparison identities for `c1V0` and `c1V2`: BOTH map `Z_ord` to `diag(c1f)`. -/
private lemma c1T_reached_comparison :
    c1Tᴴ * ((1 : Matter) ⊗ₖ c1ZOrd) * c1T = (1 : Matter) ⊗ₖ Matrix.diagonal c1f := by
  have hV0Z : c1V0ᴴ * c1ZOrd * c1V0 = Matrix.diagonal c1f := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1V0, c1ZOrd, c1f, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, map_ofNat] <;> norm_num
  have hV2Z : c1V2ᴴ * c1ZOrd * c1V2 = Matrix.diagonal c1f := by
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1V2, monomialBus, c1PermV2, c1ZOrd, c1f, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply]
  have hT_eq : c1T = ((1 : ℂ) • bellP 0 + (1 : ℂ) • bellP 1) ⊗ₖ c1V0 +
      ((1 : ℂ) • bellP 2 + Complex.I • bellP 3) ⊗ₖ c1V2 := by simp [c1T]
  have hZ_eq : (1 : Matter) ⊗ₖ c1ZOrd = ((1 : ℂ) • bellP 0 + (1 : ℂ) • bellP 1) ⊗ₖ c1ZOrd +
      ((1 : ℂ) • bellP 2 + (1 : ℂ) • bellP 3) ⊗ₖ c1ZOrd := by
    ext ⟨p, r⟩ ⟨q, i⟩
    have hSum := congrFun (congrFun bellP_sum p) q
    simp only [Matrix.add_apply, Matrix.one_apply] at hSum
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      one_mul, Matrix.one_apply]
    linear_combination -hSum * c1ZOrd r i
  rw [hT_eq, bellGroup_block_adj, hZ_eq, bellGroup_block_mul, bellGroup_block_mul]
  simp only [star_one, mul_one, Complex.star_def, Complex.conj_I, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul]
  rw [hV0Z, hV2Z]
  ext ⟨p, r⟩ ⟨q, i⟩
  have hSum := congrFun (congrFun bellP_sum p) q
  simp only [Matrix.add_apply, Matrix.one_apply] at hSum
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  linear_combination hSum * Matrix.diagonal c1f r i

/-- Exact block-diagonal conjugation identity for any `W ∈ NoCrossC1BellGroup` on `c1OmegaMat ⊗ₖ X`. -/
private lemma bellGroup_conj_omega (c : Fin 4 → ℂ) (UΦ UΨ : BusMat3) (X : BusMat3) :
    let W : Gate3 := (c 0 • bellP 0 + c 1 • bellP 1) ⊗ₖ UΦ + (c 2 • bellP 2 + c 3 • bellP 3) ⊗ₖ UΨ
    let MΦ : Matter := (c 0 • bellP 0 + c 1 • bellP 1) * c1OmegaPhi * (star (c 0) • bellP 0 + star (c 1) • bellP 1)
    let MΨ : Matter := (c 2 • bellP 2 + c 3 • bellP 3) * c1OmegaPsi * (star (c 2) • bellP 2 + star (c 3) • bellP 3)
    W * (c1OmegaMat ⊗ₖ X) * Wᴴ = MΦ ⊗ₖ (UΦ * X * UΦᴴ) + MΨ ⊗ₖ (UΨ * X * UΨᴴ) := by
  dsimp only
  rw [bellGroup_block_adj]
  set PΦ : Matter := c 0 • bellP 0 + c 1 • bellP 1
  set PΨ : Matter := c 2 • bellP 2 + c 3 • bellP 3
  set QΦ : Matter := star (c 0) • bellP 0 + star (c 1) • bellP 1
  set QΨ : Matter := star (c 2) • bellP 2 + star (c 3) • bellP 3
  rw [c1Omega_split, Matrix.add_kronecker c1OmegaPhi c1OmegaPsi X]
  have hL1 : PΦ * c1OmegaPsi = 0 := by
    simp only [PΦ, Matrix.add_mul, Matrix.smul_mul,
      (bellP_orth_omegaPsi 0 (Or.inl rfl)).1, (bellP_orth_omegaPsi 1 (Or.inr rfl)).1, smul_zero, add_zero]
  have hL2 : PΨ * c1OmegaPhi = 0 := by
    simp only [PΨ, Matrix.add_mul, Matrix.smul_mul,
      (bellP_orth_omegaPhi 2 (Or.inl rfl)).1, (bellP_orth_omegaPhi 3 (Or.inr rfl)).1, smul_zero, add_zero]
  have hR1 : c1OmegaPhi * QΨ = 0 := by
    simp only [QΨ, Matrix.mul_add, Matrix.mul_smul,
      (bellP_orth_omegaPhi 2 (Or.inl rfl)).2, (bellP_orth_omegaPhi 3 (Or.inr rfl)).2, smul_zero, add_zero]
  have hR2 : c1OmegaPsi * QΦ = 0 := by
    simp only [QΦ, Matrix.mul_add, Matrix.mul_smul,
      (bellP_orth_omegaPsi 0 (Or.inl rfl)).2, (bellP_orth_omegaPsi 1 (Or.inr rfl)).2, smul_zero, add_zero]
  have hFirst : (PΦ ⊗ₖ UΦ + PΨ ⊗ₖ UΨ) * (c1OmegaPhi ⊗ₖ X + c1OmegaPsi ⊗ₖ X) =
      (PΦ * c1OmegaPhi) ⊗ₖ (UΦ * X) + (PΨ * c1OmegaPsi) ⊗ₖ (UΨ * X) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hL1, hL2]
    simp
  rw [hFirst, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc, hR1, hR2, Matrix.mul_zero, Matrix.zero_kronecker, add_zero, zero_add]

/-- Core algebraic kernel-annihilation proof across ALL of `NoCrossC1BellGroup`! -/
private lemma bellGroup_ann_of_H (W : Gate3) (hW : W ∈ NoCrossC1BellGroup) (X : BusMat3)
    (hDiag : ∀ i, X i i = 0) (hHTr : (c1H * X).trace = 0) :
    partialTraceRight (W * (c1OmegaMat ⊗ₖ X) * Wᴴ) = 0 ∧
    (∀ r : Bus3, (compressedEffect c1OmegaMat W r * X).trace = 0) := by
  obtain ⟨c, UΦ, UΨ, _, hUΦ, hUΨ, rfl⟩ := hW
  obtain ⟨σ, α, hα, rfl⟩ := hUΨ
  have hM := monomialBus_unit σ α hα
  have hTr0 : X.trace = 0 := Finset.sum_eq_zero fun i _ => hDiag i
  have hTrΦ : (UΦ * X * UΦᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hUΦ.1, Matrix.one_mul, hTr0]
  have hTrΨ : (monomialBus σ α * X * (monomialBus σ α)ᴴ).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hM.1, Matrix.one_mul, hTr0]
  have hConj := bellGroup_conj_omega c UΦ (monomialBus σ α) X
  dsimp only at hConj
  -- 1. Matter annihilation: `partialTraceRight (A ⊗ₖ B) = B.trace • A`!
  let W0 : Gate3 := (c 0 • bellP 0 + c 1 • bellP 1) ⊗ₖ UΦ + (c 2 • bellP 2 + c 3 • bellP 3) ⊗ₖ monomialBus σ α
  have hPT : partialTraceRight (W0 * (c1OmegaMat ⊗ₖ X) * W0ᴴ) = 0 := by
    rw [show W0 * (c1OmegaMat ⊗ₖ X) * W0ᴴ = _ from hConj]
    ext p q
    simp only [partialTraceRight, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.zero_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ * (UΦ * X * UΦᴴ).trace + _ * (monomialBus σ α * X * (monomialBus σ α)ᴴ).trace = 0
    rw [hTrΦ, hTrΨ, mul_zero, mul_zero, add_zero]
  -- 2. Population annihilation: diagonal entries of `UΦ * X * UΦᴴ` and `UΨ * X * UΨᴴ` vanish!
  have hDiagΨ (r : Bus3) : (monomialBus σ α * X * (monomialBus σ α)ᴴ) r r = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, monomialBus, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm r)]
    · rw [Finset.sum_eq_single (σ.symm r)]
      · simp [hDiag (σ.symm r)]
      · intro k _ hk
        have hne : r ≠ σ k := fun h => hk (by rw [h, σ.symm_apply_apply])
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hk
      have hne : r ≠ σ k := fun h => hk (by rw [h, σ.symm_apply_apply])
      simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hAnti : X (0, 0) (0, 1) + X (0, 1) (0, 0) = 0 := by
    have hEq : (c1H * X).trace = X (0, 0) (0, 1) + X (0, 1) (0, 0) := by
      simp [c1H, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
    rwa [hEq] at hHTr
  have hDiagΦ (r : Bus3) : (UΦ * X * UΦᴴ) r r = 0 := by
    obtain ⟨_, _, hReal, hBlk, hRow, _⟩ := hUΦ
    by_cases hr : r = (0, 0) ∨ r = (0, 1)
    · -- Block-diagonal: only `i, j ∈ {(0,0), (0,1)}` survive, and `UΦ` is real!
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hReal]
      have hTerm (j : Bus3) :
          (∑ i : Bus3, UΦ r i * X i j) * UΦ r j =
          if j = (0, 0) ∨ j = (0, 1) then
            (UΦ r (0, 0) * X (0, 0) j + UΦ r (0, 1) * X (0, 1) j) * UΦ r j
          else 0 := by
        by_cases hj : j = (0, 0) ∨ j = (0, 1)
        · simp only [hj, ↓reduceIte]
          congr 1
          have hSum : ∑ i : Bus3, UΦ r i * X i j =
              ∑ i ∈ ({(0, 0), (0, 1)} : Finset Bus3), UΦ r i * X i j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
            rw [hBlk r i (by simp [hr, hi.1, hi.2]), zero_mul]
          rw [hSum, Finset.sum_pair (by decide : ((0, 0) : Bus3) ≠ (0, 1))]
        · simp only [hj, ↓reduceIte]
          rw [hBlk r j (by simp [hr, hj]), mul_zero]
      simp_rw [hTerm]
      have hOuter : (∑ j : Bus3,
          if j = (0, 0) ∨ j = (0, 1) then
            (UΦ r (0, 0) * X (0, 0) j + UΦ r (0, 1) * X (0, 1) j) * UΦ r j
          else 0) =
          ((UΦ r (0, 0) * X (0, 0) (0, 0) + UΦ r (0, 1) * X (0, 1) (0, 0)) * UΦ r (0, 0)) +
          ((UΦ r (0, 0) * X (0, 0) (0, 1) + UΦ r (0, 1) * X (0, 1) (0, 1)) * UΦ r (0, 1)) := by
        have hSub : ∑ j : Bus3, (if j = (0, 0) ∨ j = (0, 1) then
            (UΦ r (0, 0) * X (0, 0) j + UΦ r (0, 1) * X (0, 1) j) * UΦ r j else 0) =
          ∑ j ∈ ({(0, 0), (0, 1)} : Finset Bus3),
            (if j = (0, 0) ∨ j = (0, 1) then
              (UΦ r (0, 0) * X (0, 0) j + UΦ r (0, 1) * X (0, 1) j) * UΦ r j else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2]
        rw [hSub, Finset.sum_pair (by decide : ((0, 0) : Bus3) ≠ (0, 1))]
        simp
      rw [hOuter, hDiag (0, 0), hDiag (0, 1)]
      linear_combination (UΦ r (0, 0) * UΦ r (0, 1)) * hAnti
    · push_neg at hr
      by_cases hAll0 : ∀ i, UΦ r i = 0
      · simp [Matrix.mul_apply, hAll0]
      · push_neg at hAll0
        obtain ⟨i₀, hi₀⟩ := hAll0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single i₀]
          · simp [hDiag i₀]
          · intro i _ hii; rw [(hRow r hr.1 hr.2 i i₀ hii).resolve_right hi₀, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ i₀)).elim
        · intro j _ hji; rw [(hRow r hr.1 hr.2 j i₀ hji).resolve_right hi₀, star_zero, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ i₀)).elim
  refine ⟨hPT, fun r => ?_⟩
  rw [compressedEffect_trace_eq_diag_sum, hConj]
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, hDiagΦ r, hDiagΨ r, mul_zero, add_zero,
    Finset.sum_const_zero]

/-- Exact characterization of the Strict-B2 rank-7 native kernel of `c1T` on `c1OmegaMat`! -/
private lemma c1T_kernel_iff (X : BusMat3) :
    InQuantumShadowKernel c1OmegaMat c1T X ↔ (∀ i : Bus3, X i i = 0) ∧ (c1H * X).trace = 0 := by
  constructor
  · intro ⟨hPop, hOrd⟩
    -- Compute the 6 population traces `(compressedEffect c1OmegaMat c1T r * X).trace = 0` directly via `bellGroup_conj_omega`!
    have hPopEq (r : Bus3) :
        (1 / 5 : ℂ) * (c1V0 * X * c1V0ᴴ) r r + (4 / 5 : ℂ) * (c1V2 * X * c1V2ᴴ) r r = 0 := by
      have h0 := hPop r
      rw [compressedEffect_trace_eq_diag_sum] at h0
      have hT_eq : c1T = ((1 : ℂ) • bellP 0 + (1 : ℂ) • bellP 1) ⊗ₖ c1V0 +
          ((1 : ℂ) • bellP 2 + Complex.I • bellP 3) ⊗ₖ c1V2 := by simp [c1T]
      rw [hT_eq] at h0
      have hC := bellGroup_conj_omega ![1, 1, 1, Complex.I] c1V0 c1V2 X
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hC
      rw [hC] at h0
      have hTrΦ : (((1 : ℂ) • bellP 0 + (1 : ℂ) • bellP 1) * c1OmegaPhi *
          (star (1 : ℂ) • bellP 0 + star (1 : ℂ) • bellP 1)).trace = 1 / 5 := by
        simp [bellP, c1OmegaPhi, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two]
        norm_num
      have hTrΨ : (((1 : ℂ) • bellP 2 + Complex.I • bellP 3) * c1OmegaPsi *
          (star (1 : ℂ) • bellP 2 + star Complex.I • bellP 3)).trace = 4 / 5 := by
        simp [bellP, c1OmegaPsi, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Fin.sum_univ_two]
        ring_nf; simp [Complex.I_sq]; norm_num
      have hSum : (∑ q : Path,
          ((((1 : ℂ) • bellP 0 + (1 : ℂ) • bellP 1) * c1OmegaPhi *
              (star (1 : ℂ) • bellP 0 + star (1 : ℂ) • bellP 1)) ⊗ₖ (c1V0 * X * c1V0ᴴ) +
           (((1 : ℂ) • bellP 2 + Complex.I • bellP 3) * c1OmegaPsi *
              (star (1 : ℂ) • bellP 2 + star Complex.I • bellP 3)) ⊗ₖ (c1V2 * X * c1V2ᴴ)) (q, r) (q, r)) =
          (1 / 5 : ℂ) * (c1V0 * X * c1V0ᴴ) r r + (4 / 5 : ℂ) * (c1V2 * X * c1V2ᴴ) r r := by
        simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [show (∑ q : Path, (((1 : ℂ) • bellP 0 + (1 : ℂ) • bellP 1) * c1OmegaPhi *
              (star (1 : ℂ) • bellP 0 + star (1 : ℂ) • bellP 1)) q q) =
            (((1 : ℂ) • bellP 0 + (1 : ℂ) • bellP 1) * c1OmegaPhi *
              (star (1 : ℂ) • bellP 0 + star (1 : ℂ) • bellP 1)).trace from rfl,
          show (∑ q : Path, (((1 : ℂ) • bellP 2 + Complex.I • bellP 3) * c1OmegaPsi *
              (star (1 : ℂ) • bellP 2 + star Complex.I • bellP 3)) q q) =
            (((1 : ℂ) • bellP 2 + Complex.I • bellP 3) * c1OmegaPsi *
              (star (1 : ℂ) • bellP 2 + star Complex.I • bellP 3)).trace from rfl,
          hTrΦ, hTrΨ]
      rwa [hSum] at h0
    have hV2Diag (r : Bus3) : (c1V2 * X * c1V2ᴴ) r r = X (c1PermV2.symm r) (c1PermV2.symm r) := by
      simp only [c1V2, Matrix.mul_apply, Matrix.conjTranspose_apply, monomialBus, Matrix.of_apply]
      rw [Finset.sum_eq_single (c1PermV2.symm r)]
      · rw [Finset.sum_eq_single (c1PermV2.symm r)]
        · simp
        · intro k _ hk; have hne : r ≠ c1PermV2 k := fun h => hk (by rw [h, c1PermV2.symm_apply_apply]); simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro k _ hk; have hne : r ≠ c1PermV2 k := fun h => hk (by rw [h, c1PermV2.symm_apply_apply]); simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h10 := hPopEq (1, 0)
    have h11 := hPopEq (1, 1)
    have h12 := hPopEq (1, 2)
    have h02 := hPopEq (0, 2)
    have h00 := hPopEq (0, 0)
    rw [hV2Diag] at h10 h11 h12 h02 h00
    have hV0_10 : (c1V0 * X * c1V0ᴴ) (1, 0) (1, 0) = X (1, 0) (1, 0) := by
      simp [c1V0, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hV0_11 : (c1V0 * X * c1V0ᴴ) (1, 1) (1, 1) = X (1, 1) (1, 1) := by
      simp [c1V0, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hV0_12 : (c1V0 * X * c1V0ᴴ) (1, 2) (1, 2) = X (0, 2) (0, 2) := by
      simp [c1V0, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hV0_02 : (c1V0 * X * c1V0ᴴ) (0, 2) (0, 2) = X (1, 2) (1, 2) := by
      simp [c1V0, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hV0_00 : (c1V0 * X * c1V0ᴴ) (0, 0) (0, 0) =
        (9 / 25 : ℂ) * X (0, 0) (0, 0) + (16 / 25 : ℂ) * X (0, 1) (0, 1) +
        (12 / 25 : ℂ) * (X (0, 0) (0, 1) + X (0, 1) (0, 0)) := by
      simp [c1V0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_three, map_ofNat]; ring
    rw [hV0_10] at h10; rw [hV0_11] at h11; rw [hV0_12] at h12
    rw [hV0_02] at h02; rw [hV0_00] at h00
    dsimp only [c1PermV2, Equiv.coe_fn_symm_mk] at h10 h11 h12 h02 h00
    have hOrd0 : X (0, 0) (0, 0) + X (0, 1) (0, 1) + X (0, 2) (0, 2) = 0 := by
      have h := hOrd 0
      simpa [orderProj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, add_assoc] using h
    have hOrd1 : X (1, 0) (1, 0) + X (1, 1) (1, 1) + X (1, 2) (1, 2) = 0 := by
      have h := hOrd 1
      simpa [orderProj, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, add_assoc] using h
    have hX02 : X (0, 2) (0, 2) = 0 := by linear_combination (1 / 13 : ℂ) * h12 - (4 / 13 : ℂ) * h11 + (16 / 13 : ℂ) * h10
    have hX10 : X (1, 0) (1, 0) = 0 := by linear_combination 5 * h10 - 4 * hX02
    have hX11 : X (1, 1) (1, 1) = 0 := by linear_combination 5 * h11 - 4 * hX10
    have hX12 : X (1, 2) (1, 2) = 0 := by linear_combination hOrd1 - hX10 - hX11
    have hX01 : X (0, 1) (0, 1) = 0 := by linear_combination (5 / 4 : ℂ) * h02 - (1 / 4 : ℂ) * hX12
    have hX00 : X (0, 0) (0, 0) = 0 := by linear_combination hOrd0 - hX01 - hX02
    have hXAnti : X (0, 0) (0, 1) + X (0, 1) (0, 0) = 0 := by
      linear_combination (125 / 12 : ℂ) * h00 - (109 / 12 : ℂ) * hX00 - (4 / 3 : ℂ) * hX01
    refine ⟨fun ⟨q, b⟩ => by fin_cases q <;> fin_cases b <;> assumption, ?_⟩
    have hEq : (c1H * X).trace = X (0, 0) (0, 1) + X (0, 1) (0, 0) := by
      simp [c1H, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]; ring
    rw [hEq, hXAnti]
  · rintro ⟨hDiag, hHTr⟩
    refine ⟨(bellGroup_ann_of_H c1T c1T_mem_group X hDiag hHTr).2, fun c => ?_⟩
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, orderProj, Matrix.diagonal_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [hDiag i]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hm; exact (hm (Finset.mem_univ i)).elim

/-- Concrete `QuantumContext (Fin 3)` realizing `M_BELL_NPT_NOCROSS_C1_Q` with full closed subgroup
`NoCrossC1BellGroup ⊇ ⟨T, Tᴴ, D⟩`. -/
def nocrossC1CounterContext : QuantumContext (Fin 3) where
  ω := c1Omega
  hSep := c1OmegaMat_separable
  LA := c1LA
  LB := c1LA
  hLA_unit := fun c => by
    fin_cases c <;>
    · constructor <;>
      · ext a b; fin_cases a <;> fin_cases b <;>
          simp [c1LA, pauliX, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  hLB_unit := fun c => by
    fin_cases c <;>
    · constructor <;>
      · ext a b; fin_cases a <;> fin_cases b <;>
          simp [c1LA, pauliX, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  hLA_sim := ⟨phaseS,
    by ext a b; fin_cases a <;> fin_cases b <;>
        simp [phaseS, Matrix.mul_apply, Matrix.conjTranspose_apply],
    by ext a b; fin_cases a <;> fin_cases b <;>
        simp [phaseS, Matrix.mul_apply, Matrix.conjTranspose_apply],
    by ext a b; fin_cases a <;> fin_cases b <;>
        simp [c1LA, pauliX, pauliY, phaseS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]⟩
  hLB_sim := ⟨phaseS,
    by ext a b; fin_cases a <;> fin_cases b <;>
        simp [phaseS, Matrix.mul_apply, Matrix.conjTranspose_apply],
    by ext a b; fin_cases a <;> fin_cases b <;>
        simp [phaseS, Matrix.mul_apply, Matrix.conjTranspose_apply],
    by ext a b; fin_cases a <;> fin_cases b <;>
        simp [c1LA, pauliX, pauliY, phaseS, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]⟩
  hTO_not_prop := by
    have hNP : ∀ μ : ℂ, c1LA 0 ≠ μ • c1LA 1 := by
      intro μ hEq
      have h01 := congrFun (congrFun hEq 0) 1
      have h10 := congrFun (congrFun hEq 1) 0
      simp [c1LA, pauliX, pauliY] at h01 h10
      have h0 : (2 : ℂ) = 0 := by linear_combination h01 + h10
      norm_num at h0
    exact ⟨hNP, hNP⟩
  hTO_not_same_ray_A := by
    intro u τ _ hω hSame
    have hOffZero (i : Qubit) : u i 0 * star (u i 1) = 0 := by
      obtain ⟨μ, hμ⟩ := hSame i
      have h0 := congrFun hμ 0
      have h1 := congrFun hμ 1
      simp [c1LA, pauliX, pauliY, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      -- `h0 : u i 1 = -(μ * I * u i 1)` and `h1 : u i 0 = μ * I * u i 0`!
      have hFac : (2 : ℂ) * (u i 0 * u i 1) = 0 := by
        have ha : (1 - μ * Complex.I) * u i 0 = 0 := by linear_combination h1
        have hb : (1 + μ * Complex.I) * u i 1 = 0 := by linear_combination h0
        linear_combination u i 1 * ha + u i 0 * hb
      have hProd0 : u i 0 * u i 1 = 0 := (mul_eq_zero.mp hFac).resolve_left (by norm_num)
      rcases mul_eq_zero.mp hProd0 with h0' | h1'
      · simp [h0']
      · simp [h1']
    have hE := congrFun (congrFun hω (0, 1)) (1, 0)
    simp only [c1Omega, c1OmegaMat, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two] at hE
    have hR0 : u 0 0 * star (u 0 1) * τ 0 1 0 + u 1 0 * star (u 1 1) * τ 1 1 0 = 0 := by
      rw [hOffZero 0, hOffZero 1]; simp
    rw [hR0] at hE
    norm_num at hE
  hTO_not_same_ray_B := by
    intro σ v _ hω hSame
    have hOffZero (i : Qubit) : v i 1 * star (v i 0) = 0 := by
      obtain ⟨μ, hμ⟩ := hSame i
      have h0 := congrFun hμ 0
      have h1 := congrFun hμ 1
      simp [c1LA, pauliX, pauliY, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      have hFac : (2 : ℂ) * (v i 0 * v i 1) = 0 := by
        have ha : (1 - μ * Complex.I) * v i 0 = 0 := by linear_combination h1
        have hb : (1 + μ * Complex.I) * v i 1 = 0 := by linear_combination h0
        linear_combination v i 1 * ha + v i 0 * hb
      have hProd0 : v i 0 * v i 1 = 0 := (mul_eq_zero.mp hFac).resolve_left (by norm_num)
      rcases mul_eq_zero.mp hProd0 with h0' | h1'
      · simp [h0']
      · simp [h1']
    have hE := congrFun (congrFun hω (0, 1)) (1, 0)
    simp only [c1Omega, c1OmegaMat, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two] at hE
    have hR0 : σ 0 0 1 * (v 0 1 * star (v 0 0)) + σ 1 0 1 * (v 1 1 * star (v 1 0)) = 0 := by
      rw [hOffZero 0, hOffZero 1]; simp
    rw [hR0] at hE
    norm_num at hE
  G := NoCrossC1BellGroup
  hG_unit := fun _ hW => c1Group_unit hW
  hG_one := c1Group_one
  hG_mul := fun _ h₁ _ h₂ => c1Group_mul h₁ h₂
  hG_adj := fun _ hW => c1Group_adj hW
  hD_mem := c1D_mem_group
  T := c1T
  hT_mem := c1T_mem_group
  hAnn := fun W hW X hX => by
    have ⟨hDiag, hHTr⟩ := (c1T_kernel_iff X).mp hX
    exact bellGroup_ann_of_H W hW X hDiag hHTr

/-- Pure bus preparation `ρ₀ = |0,0⟩⟨0,0|` on `Fin 3`. -/
private def c1Rho0 : Density Bus3 where
  matrix := Matrix.single (0, 0) (0, 0) (1 : ℂ)
  positive := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian]; ext a b; by_cases h : a = (0, 0) ∧ b = (0, 0) <;>
        simp [Matrix.conjTranspose_apply, Matrix.single_apply, h, and_comm], fun v => ?_⟩
    have hEq : star v ⬝ᵥ (Matrix.single ((0, 0) : Bus3) (0, 0) (1 : ℂ)) *ᵥ v =
        (Complex.normSq (v (0, 0)) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.single_apply, Pi.star_apply]
      rw [Finset.sum_eq_single ((0, 0) : Bus3)]
      · rw [Finset.sum_eq_single ((0, 0) : Bus3)]
        · simp [mul_comm, Complex.mul_conj]
        · intro j _ hj; simp [Ne.symm hj]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro i _ hi
        rw [Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi], mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hEq]; exact Complex.le_def.mpr ⟨Complex.normSq_nonneg _, rfl⟩
  trace_one := by
    rw [show (Matrix.single ((0, 0) : Bus3) (0, 0) (1 : ℂ)).trace =
        ((1 : BusMat3) * Matrix.single ((0, 0) : Bus3) (0, 0) (1 : ℂ)).trace by simp,
      Matrix.trace_mul_single]
    simp

/-- Explicit `4×4` partial-transposed terminal matter matrix of `M_BELL_NPT_NOCROSS_C1_Q` on `ρ₀`. -/
private def c1PTMat : Matter := Matrix.of fun p q : Path =>
  if p = (0, 0) ∧ q = (0, 0) then (1 / 10 : ℂ)
  else if p = (1, 1) ∧ q = (1, 1) then (1 / 10 : ℂ)
  else if p = (0, 1) ∧ q = (0, 1) then (2 / 5 : ℂ)
  else if p = (1, 0) ∧ q = (1, 0) then (2 / 5 : ℂ)
  else if p = (0, 0) ∧ q = (1, 1) then ((7 : ℂ) + 24 * Complex.I) / 80
  else if p = (1, 1) ∧ q = (0, 0) then ((7 : ℂ) - 24 * Complex.I) / 80
  else 0

private lemma c1Counter_terminalPT_eq :
    Classification.partialTranspose (terminalMatter nocrossC1CounterContext c1Rho0.matrix) = c1PTMat := by
  have hT_eq : c1T = ((1 : ℂ) • bellP 0 + (1 : ℂ) • bellP 1) ⊗ₖ c1V0 +
      ((1 : ℂ) • bellP 2 + Complex.I • bellP 3) ⊗ₖ c1V2 := by simp [c1T]
  have hC := bellGroup_conj_omega ![1, 1, 1, Complex.I] c1V0 c1V2 c1Rho0.matrix
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hC
  have hTr1 : (c1V0 * c1Rho0.matrix * c1V0ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, c1V0_isPhiBusUnit.1, Matrix.one_mul, c1Rho0.trace_one]
  have hTr2 : (c1V2 * c1Rho0.matrix * c1V2ᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle]
    change ((monomialBus c1PermV2 fun _ => 1)ᴴ * monomialBus c1PermV2 (fun _ => 1) * c1Rho0.matrix).trace = 1
    rw [(monomialBus_unit c1PermV2 (fun _ => 1) (fun _ => by simp)).1, Matrix.one_mul, c1Rho0.trace_one]
  have hTM : terminalMatter nocrossC1CounterContext c1Rho0.matrix =
      ((1 : ℂ) • bellP 0 + (1 : ℂ) • bellP 1) * c1OmegaPhi *
          (star (1 : ℂ) • bellP 0 + star (1 : ℂ) • bellP 1) +
      ((1 : ℂ) • bellP 2 + Complex.I • bellP 3) * c1OmegaPsi *
          (star (1 : ℂ) • bellP 2 + star Complex.I • bellP 3) := by
    change partialTraceRight (c1T * (c1OmegaMat ⊗ₖ c1Rho0.matrix) * c1Tᴴ) = _
    rw [hT_eq, hC]
    ext p q
    simp only [partialTraceRight, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ * (c1V0 * c1Rho0.matrix * c1V0ᴴ).trace + _ * (c1V2 * c1Rho0.matrix * c1V2ᴴ).trace = _
    rw [hTr1, hTr2, mul_one, mul_one]
  rw [hTM]
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
    simp [Classification.partialTranspose, c1PTMat, bellP, c1OmegaPhi, c1OmegaPsi,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    (ring_nf; try simp [Complex.I_sq]; try ring)

/-- Pure `ℚ(i)` similarity diagonalizing `c1PTMat` with exact rational eigenvalues
`{-17/80, 2/5, 2/5, 33/80}`, giving `negativity c1PTMat = 17/80 > 11/1000` with zero square roots! -/
private def c1PTEigs : Path → ℝ
  | (0, 0) => -17 / 80
  | (0, 1) => 2 / 5
  | (1, 0) => 2 / 5
  | (1, 1) => 33 / 80

private def c1DiagS : Matter := Matrix.of fun p q : Path =>
  if p = (0, 1) ∧ q = (0, 1) then 1
  else if p = (1, 0) ∧ q = (1, 0) then 1
  else if p = (0, 0) ∧ q = (0, 0) then 1
  else if p = (0, 0) ∧ q = (1, 1) then 1
  else if p = (1, 1) ∧ q = (0, 0) then ((-7 : ℂ) + 24 * Complex.I) / 25
  else if p = (1, 1) ∧ q = (1, 1) then ((7 : ℂ) - 24 * Complex.I) / 25
  else 0

private def c1DiagSInv : Matter := Matrix.of fun p q : Path =>
  if p = (0, 1) ∧ q = (0, 1) then 1
  else if p = (1, 0) ∧ q = (1, 0) then 1
  else if p = (0, 0) ∧ q = (0, 0) then (1 / 2 : ℂ)
  else if p = (1, 1) ∧ q = (0, 0) then (1 / 2 : ℂ)
  else if p = (0, 0) ∧ q = (1, 1) then ((-7 : ℂ) - 24 * Complex.I) / 50
  else if p = (1, 1) ∧ q = (1, 1) then ((7 : ℂ) + 24 * Complex.I) / 50
  else 0

private lemma c1PTMat_negativity : SixBirdsQGGR.negativity c1PTMat = 17 / 80 := by
  have hHerm : c1PTMat.IsHermitian := by
    rw [Matrix.IsHermitian]; ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      (simp [c1PTMat, Matrix.conjTranspose_apply]; try ring)
  have hTr1 : c1PTMat.trace = 1 := by
    simp [c1PTMat, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hMulInv : c1DiagSInv * c1DiagS = 1 := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c1DiagS, c1DiagSInv, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      (ring_nf; try simp [Complex.I_sq]; try norm_num)
  have hConj : c1PTMat = c1DiagS * Matrix.diagonal (fun p => (c1PTEigs p : ℂ)) * c1DiagSInv := by
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    fin_cases a1 <;> fin_cases b1 <;> fin_cases a2 <;> fin_cases b2 <;>
      simp [c1PTMat, c1DiagS, c1DiagSInv, c1PTEigs, Matrix.mul_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two] <;>
      (ring_nf; try simp [Complex.I_sq]; try norm_num)
  have hChar : c1PTMat.charpoly = ∏ i : Path, (Polynomial.X - Polynomial.C (c1PTEigs i : ℂ)) := by
    rw [hConj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hMulInv, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  rw [SixBirdsQGGR.negativity_of_charpoly c1PTMat hHerm hTr1 c1PTEigs hChar]
  simp [c1PTEigs, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

private lemma c1PTMat_not_shifted_psd :
    ¬ (c1PTMat + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)).PosSemidef := by
  intro hPos
  let v : Path → ℂ := fun p => if p = (0, 0) then 25 else if p = (1, 1) then -7 + 24 * Complex.I else 0
  have hGe := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hPos).2 v)).1
  have hVal : star v ⬝ᵥ ((c1PTMat + ((11 / 1000 : ℝ) : ℂ) • (1 : Matter)) *ᵥ v) =
      ((-2015 / 8 : ℝ) : ℂ) := by
    simp [c1PTMat, v, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]
    ring_nf; simp [Complex.I_sq]; norm_num
  rw [hVal, Complex.ofReal_re, Complex.zero_re] at hGe
  norm_num at hGe

end AbstractTDCountermodel

/-! ## Section 4: Exact Degree-3 Local-Clock Kill (`DA`, `DB`) on `M_BELL_NPT_NOCROSS_C1_Q` -/

section Degree3LocalClockKill

open private matterBlock matterBlock_mul from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeComponents

def c1DA : Gate (Fin 3) :=
  (pauliX ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 0 +
  (pauliY ⊗ₖ (1 : QMat)) ⊗ₖ orderProj (B := Fin 3) 1

def c1DB : Gate (Fin 3) :=
  ((1 : QMat) ⊗ₖ pauliX) ⊗ₖ orderProj (B := Fin 3) 0 +
  ((1 : QMat) ⊗ₖ pauliY) ⊗ₖ orderProj (B := Fin 3) 1

private lemma matterBlock_c1T (r i : Bus3) :
    matterBlock c1T r i = c1V0 r i • (bellP 0 + bellP 1) + c1V2 r i • (bellP 2 + Complex.I • bellP 3) := by
  ext p q
  simp [matterBlock, c1T, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  ring

private lemma matterBlock_c1DA (r i : Bus3) :
    matterBlock c1DA r i = if r = i then (c1LA r.1 ⊗ₖ (1 : QMat)) else 0 := by
  ext p q
  simp only [matterBlock, c1DA, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
  by_cases hri : r = i
  · subst hri; rcases r with ⟨rq, rb⟩; fin_cases rq <;> simp [c1LA]
  · simp [hri]

private lemma matterBlock_c1DB (r i : Bus3) :
    matterBlock c1DB r i = if r = i then ((1 : QMat) ⊗ₖ c1LA r.1) else 0 := by
  ext p q
  simp only [matterBlock, c1DB, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, orderProj, Matrix.diagonal_apply]
  by_cases hri : r = i
  · subst hri; rcases r with ⟨rq, rb⟩; fin_cases rq <;> simp [c1LA]
  · simp [hri]

private lemma compressedEffect_eq_trace_matterBlock {B : Type} [Fintype B] [DecidableEq B]
    (ω : Matter) (W : Gate B) (r a b : Label B) :
    compressedEffect ω W r a b = (matterBlock W r b * ω * (matterBlock W r a)ᴴ).trace := by
  have h1 : (compressedEffect ω W r * Matrix.single b a (1 : ℂ)).trace = compressedEffect ω W r a b := by
    rw [Matrix.trace_mul_single]; simp
  rw [← h1, compressedEffect_trace_eq_diag_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.single_apply, matterBlock, Matrix.submatrix_apply,
    Fintype.sum_prod_type (α₁ := Path)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single a]
  · simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun p₁ _ => by simp only [and_self, ↓reduceIte, mul_one]
    · intro i _ hib; refine Finset.sum_eq_zero fun p₁ _ => by simp [Ne.symm hib]
    · intro hm; exact (hm (Finset.mem_univ b)).elim
  · intro j _ hja
    refine Finset.sum_eq_zero fun p₂ _ => ?_
    have hZ : (∑ x : Path, ∑ i : Label B,
        W (q, r) (x, i) * (ω x p₂ * (if b = i ∧ a = j then (1 : ℂ) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun i _ => by simp [Ne.symm hja]
    rw [hZ, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ a)).elim

private lemma c1_deg3_compressed_val (M_clk : Matter) (D_loc : Gate3)
    (hClk : ∀ r i : Bus3, matterBlock D_loc r i = if r = i then (if r.1 = 0 then M_clk else 0) +
        (if r.1 = 1 then matterBlock D_loc r r else 0) else 0)
    (hRow0 : M_clk = (pauliX ⊗ₖ (1 : QMat)) ∨ M_clk = ((1 : QMat) ⊗ₖ pauliX)) :
    compressedEffect c1OmegaMat (c1T * D_loc * c1T) (0, 0) (0, 0) (1, 2) = 48 / 125 := by
  have hBlock (col : Bus3) :
      matterBlock (c1T * D_loc * c1T) (0, 0) col =
        matterBlock c1T (0, 0) (0, 0) * M_clk * matterBlock c1T (0, 0) col +
        matterBlock c1T (0, 0) (0, 1) * M_clk * matterBlock c1T (0, 1) col := by
    rw [Matrix.mul_assoc, matterBlock_mul]
    have hTerm (k : Bus3) :
        matterBlock c1T (0, 0) k * matterBlock (D_loc * c1T) k col =
        if k = (0, 0) ∨ k = (0, 1) then
          matterBlock c1T (0, 0) k * M_clk * matterBlock c1T k col
        else 0 := by
      by_cases hk : k = (0, 0) ∨ k = (0, 1)
      · simp only [hk, ↓reduceIte]
        rw [matterBlock_mul, Finset.sum_eq_single k]
        · rw [hClk k k, if_pos rfl]
          rcases hk with rfl | rfl <;> simp [Matrix.mul_assoc]
        · intro l _ hlk; rw [hClk k l, if_neg (Ne.symm hlk), Matrix.zero_mul]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      · simp only [hk, ↓reduceIte]
        have hZero : matterBlock c1T (0, 0) k = 0 := by
          rw [matterBlock_c1T]
          rcases k with ⟨kq, kb⟩
          fin_cases kq <;> fin_cases kb <;>
            simp [c1V0, c1V2, monomialBus, c1PermV2] at hk ⊢
        rw [hZero, Matrix.zero_mul]
    simp_rw [hTerm]
    have hSub :
        (∑ k : Bus3, if k = (0, 0) ∨ k = (0, 1) then
          matterBlock c1T (0, 0) k * M_clk * matterBlock c1T k col else 0) =
        ∑ k ∈ ({(0, 0), (0, 1)} : Finset Bus3),
          if k = (0, 0) ∨ k = (0, 1) then
            matterBlock c1T (0, 0) k * M_clk * matterBlock c1T k col else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2]
    rw [hSub, Finset.sum_pair (by decide : ((0, 0) : Bus3) ≠ (0, 1))]
    simp
  rw [compressedEffect_eq_trace_matterBlock, hBlock (1, 2), hBlock (0, 0)]
  have hT00 : matterBlock c1T (0, 0) (0, 0) =
      (3 / 5 : ℂ) • (bellP 0 + bellP 1) + (bellP 2 + Complex.I • bellP 3) := by
    rw [matterBlock_c1T]; simp [c1V0, c1V2, monomialBus, c1PermV2]
  have hT01 : matterBlock c1T (0, 0) (0, 1) = (4 / 5 : ℂ) • (bellP 0 + bellP 1) := by
    rw [matterBlock_c1T]; simp [c1V0, c1V2, monomialBus, c1PermV2]
  have hT10 : matterBlock c1T (0, 1) (0, 0) = (4 / 5 : ℂ) • (bellP 0 + bellP 1) := by
    rw [matterBlock_c1T]; simp [c1V0, c1V2, monomialBus, c1PermV2]
  have hT05 : matterBlock c1T (0, 0) (1, 2) = 0 := by
    rw [matterBlock_c1T]; simp [c1V0, c1V2, monomialBus, c1PermV2]
  have hT15 : matterBlock c1T (0, 1) (1, 2) = bellP 2 + Complex.I • bellP 3 := by
    rw [matterBlock_c1T]; simp [c1V0, c1V2, monomialBus, c1PermV2]
  rw [hT00, hT01, hT10, hT05, hT15, Matrix.mul_zero, zero_add]
  rcases hRow0 with rfl | rfl <;>
  · simp [bellP, pauliX, c1OmegaMat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, map_ofNat]
    ring_nf; simp [Complex.I_sq]; norm_num

private lemma c1_deg3_DA_val :
    compressedEffect c1OmegaMat (c1T * c1DA * c1T) (0, 0) (0, 0) (1, 2) = 48 / 125 :=
  c1_deg3_compressed_val (pauliX ⊗ₖ (1 : QMat)) c1DA (fun r i => by
    rw [matterBlock_c1DA]
    by_cases hri : r = i
    · subst hri; rcases r with ⟨rq, rb⟩; fin_cases rq <;> simp [c1LA, matterBlock_c1DA]
    · simp [hri]) (Or.inl rfl)

private lemma c1_deg3_DB_val :
    compressedEffect c1OmegaMat (c1T * c1DB * c1T) (0, 0) (0, 0) (1, 2) = 48 / 125 :=
  c1_deg3_compressed_val ((1 : QMat) ⊗ₖ pauliX) c1DB (fun r i => by
    rw [matterBlock_c1DB]
    by_cases hri : r = i
    · subst hri; rcases r with ⟨rq, rb⟩; fin_cases rq <;> simp [c1LA, matterBlock_c1DB]
    · simp [hri]) (Or.inr rfl)

/-- **Universal Degree-3 Sitewise-Clock Obstruction on `M_BELL_NPT_NOCROSS_C1_Q`:**
NO multiplicative group `G_ext` containing `c1T` and annihilating `c1T`'s native shadow kernel
(in particular `nocrossC1CounterContext.G`) can contain either sitewise clock `c1DA` or `c1DB`! -/
private theorem c1_no_kernel_annihilating_group_contains_DA_or_DB (G_ext : Set Gate3)
    (hMul : ∀ W₁ ∈ G_ext, ∀ W₂ ∈ G_ext, W₁ * W₂ ∈ G_ext)
    (hT : c1T ∈ G_ext)
    (hAnnPop : ∀ W ∈ G_ext, ∀ X : BusMat3, InQuantumShadowKernel c1OmegaMat c1T X →
      ∀ r : Bus3, (compressedEffect c1OmegaMat W r * X).trace = 0) :
    c1DA ∉ G_ext ∧ c1DB ∉ G_ext := by
  have hInK : InQuantumShadowKernel c1OmegaMat c1T (Matrix.single ((1, 2) : Bus3) (0, 0) (1 : ℂ)) := by
    rw [c1T_kernel_iff]
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Matrix.single_apply]
      have hne : ¬ (((1, 2) : Bus3) = i ∧ ((0, 0) : Bus3) = i) := fun ⟨h1, h2⟩ => by
        have h : ((1, 2) : Bus3) = (0, 0) := h1.trans h2.symm
        exact absurd h (by decide)
      simp [hne]
    · rw [Matrix.trace_mul_single]; simp [c1H]
  constructor
  · intro hDA
    have hMem : c1T * c1DA * c1T ∈ G_ext := hMul _ (hMul _ hT _ hDA) _ hT
    have hZero := hAnnPop _ hMem _ hInK (0, 0)
    rw [Matrix.trace_mul_single, c1_deg3_DA_val] at hZero
    simp at hZero
  · intro hDB
    have hMem : c1T * c1DB * c1T ∈ G_ext := hMul _ (hMul _ hT _ hDB) _ hT
    have hZero := hAnnPop _ hMem _ hInK (0, 0)
    rw [Matrix.trace_mul_single, c1_deg3_DB_val] at hZero
    simp at hZero

end Degree3LocalClockKill

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close

/-! ## Section 5: Short-Name Top-Level Exports (`SixBirdsQGGR.Verdict.*`) -/

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open HeadlineShadowGQuantumB2NativeR2NoCrossVanishingContrastClose
open HeadlineShadowGQuantumB2NativeR2NoCrossTwoSignClose
open HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4
open HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close

/-- **Short-Name Top-Level Export 1 (`nocross_twoRound_realH_not_gie`):**
Model-level `11/1000` return for EVERY strict-B2 model whose word factors into two site-grouped
rounds (`A`-then-`B` or `B`-then-`A`) with gauge-real `H` (including every single-edge, symmetric,
or tree/forest `H`), unconditional across ALL ranks `1..4` and ALL bus sizes `rest`! -/
theorem nocross_twoRound_realH_not_gie
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hStrictExtracted : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest))),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        ¬ IsDiagonalB1 ctx)
    (hTwoRoundGaugeReal : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters : List (LocalLetter (Fin rest)))
        (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        ctx.ω = m.point.matter →
        wordLetters = m.core.word.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        IsGaugeReal H ∧
        ∃ l₁ l₂ : List (LocalLetter (Fin rest)), wordLetters = l₁ ++ l₂ ∧
          (((∀ l ∈ l₁, ∃ U, l = .siteA U) ∧ (∀ l ∈ l₂, ∃ V, l = .siteB V)) ∨
           ((∀ l ∈ l₁, ∃ V, l = .siteB V) ∧ (∀ l ∈ l₂, ∃ U, l = .siteA U)))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  obtain ⟨rest, hrest, e, hOrder, ctx, primitiveLetters, wordLetters, temporalLetters,
    hω, _hSing, hPrim, hWmap, hTmap, hWMem, _hTMem, hCirc, hTempCirc, hT, hOut⟩ :=
    quantum_model_to_context_full_alphabet_with_order kappa m hB hG hBg
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  have hNotB1 := hStrictExtracted rest hrest e hOrder ctx primitiveLetters wordLetters temporalLetters
    hω hPrim hWmap hTmap hCirc hTempCirc hT
  obtain ⟨H, hH, hd, hne, _, hKern, _⟩ := (quantum_shadow_dichotomy ctx).resolve_left hNotB1
  obtain ⟨hReal, l₁, l₂, hSplit, hSites⟩ :=
    hTwoRoundGaugeReal rest hrest e hOrder ctx primitiveLetters wordLetters H
      hω hWmap hCirc hH hd hne hKern
  have hw₁ : ∀ l ∈ l₁, l.toMatrix ∈ ctx.G := fun l hl =>
    hWMem l (hSplit.symm ▸ List.mem_append_left l₂ hl)
  have hw₂ : ∀ l ∈ l₂, l.toMatrix ∈ ctx.G := fun l hl =>
    hWMem l (hSplit.symm ▸ List.mem_append_right l₁ hl)
  have hPPT := ctx_twoRound_word_gaugeReal_ppt ctx H hKern hReal l₁ l₂ hw₁ hw₂
    (hSplit ▸ hCirc) hSites (m.point.mediator.reindex e)
  have hShift : (Classification.partialTranspose (terminalMatter ctx (m.point.mediator.reindex e).matrix) +
      (11 / 1000 : ℝ) • (1 : CMatrix Path Path)).PosSemidef :=
    hPPT.add (Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 11 / 1000))
  exact ctx_not_gie_of_direct_rho_ppt_shift m ctx (m.point.mediator.reindex e) hOut.symm hShift

/-- **Short-Name Top-Level Export 2 (`nocross_fullSlice_inact_clique`):**
Universal `r_op = 4` inactive-label product-unitary & `H`-clique rigidity theorem for both
`.siteA` (`HasFullAliceSliceSpan`) and `.siteB` (`HasFullBobSliceSpan`). -/
theorem nocross_fullSlice_inact_clique {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    (HasFullAliceSliceSpan ctx.ω.matrix →
      ∀ (U : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftA U ∈ ctx.G → (localLiftA U)ᴴ ∈ ctx.G →
      ∀ (a : Qubit × B), (∀ b, H a b = 0) →
      ∃ (v : Qubit × B → ℂ) (W : CMatrix Qubit Qubit),
        (star v ⬝ᵥ v = 1) ∧ Wᴴ * W = 1 ∧
        (∀ p q : Qubit, ∀ r : Qubit × B, U (p, r) (q, a) = v r * W p q) ∧
        (∀ r s : Qubit × B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0)) ∧
    (HasFullBobSliceSpan ctx.ω.matrix →
      ∀ (V : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localLiftB V ∈ ctx.G → (localLiftB V)ᴴ ∈ ctx.G →
      ∀ (a : Qubit × B), (∀ b, H a b = 0) →
      ∃ (v : Qubit × B → ℂ) (W : CMatrix Qubit Qubit),
        (star v ⬝ᵥ v = 1) ∧ Wᴴ * W = 1 ∧
        (∀ p q : Qubit, ∀ r : Qubit × B, V (p, r) (q, a) = v r * W p q) ∧
        (∀ r s : Qubit × B, r ≠ s → H r s = 0 → v r = 0 ∨ v s = 0)) :=
  ⟨fun hFull U hU hUadj a ha => ctx_fullSliceA_inactive_product_and_clique ctx hFull H hH hKern U hU hUadj a ha,
   fun hFull V hV hVadj a ha => ctx_fullSliceB_inactive_product_and_clique ctx hFull H hH hKern V hV hVadj a ha⟩

/-- **Short-Name Top-Level Export 3 (`nocross_c1_TD_fs13_obstruct`):**
Complete machine-checked `FS13` obstruction proving that NO abstract `⟨T, Tᴴ, D⟩`-only argument
(dropping literal local-letter generator membership / sitewise clocks) can close
`NOCROSS_C1_SCALAR_K_ONE_SIGN_H`: constructs `M_BELL_NPT_NOCROSS_C1_Q` on `Fin 3` satisfying EVERY
abstract `hC1` hypothesis in frozen V4 while attaining exact rational negativity `17/80 > 11/1000`! -/
theorem nocross_c1_TD_fs13_obstruct :
    ∃ (ctx : QuantumContext (Fin 3)) (K : CMatrix Path Path)
      (f : Qubit × Fin 3 → ℂ) (H : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))
      (ρ : Density (Qubit × Fin 3)),
      (∀ i, f i = 1 ∨ f i = -1) ∧
      (∀ b, f (0, b) = -f (1, b)) ∧
      K.IsHermitian ∧ Commute K ctx.ω.matrix ∧ K * K * ctx.ω.matrix = ctx.ω.matrix ∧
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f ∧
      H.IsHermitian ∧ (∀ i, H i i = 0) ∧ H ≠ 0 ∧
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) ∧
      (∀ i j, i.1 ≠ j.1 → H i j = 0) ∧
      (3 ≤ (3 : ℕ) ∧ (∃ b₀ : Fin 3, f (0, b₀) = 1) ∧ (∃ b₁ : Fin 3, f (0, b₁) = -1)) ∧
      NoCrossCellV4_C1_SCALAR_K_ONE_SIGN_H ctx K f H ∧
      SixBirdsQGGR.negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)) = 17 / 80 ∧
      thresholdCompatible .pos
        (SixBirdsQGGR.negativity (Classification.partialTranspose (terminalMatter ctx ρ.matrix)))
        (1 / 100) (1 / 1000) ∧
      ¬ (Classification.partialTranspose (terminalMatter ctx ρ.matrix) +
          ((11 / 1000 : ℝ) : ℂ) • (1 : CMatrix Path Path)).PosSemidef := by
  refine ⟨nocrossC1CounterContext, 1, c1f, c1H, c1Rho0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [c1f]
  · intro b; fin_cases b <;> simp [c1f]
  · exact Matrix.isHermitian_one
  · exact Commute.one_left _
  · simp
  · have hOrdSign : outputOrderSign (Prod.fst : Qubit × Fin 3 → Qubit) =
        (1 : CMatrix Path Path) ⊗ₖ c1ZOrd := by
      ext ⟨p, r⟩ ⟨q, i⟩
      by_cases hpq : p = q <;> by_cases hri : r = i <;>
        simp [outputOrderSign, c1ZOrd, Matrix.kroneckerMap_apply, hpq, hri]
    change c1Tᴴ * outputOrderSign Prod.fst * c1T *
        (c1OmegaMat ⊗ₖ (1 : CMatrix (Qubit × Fin 3) (Qubit × Fin 3))) =
      ((1 : CMatrix Path Path) * c1OmegaMat) ⊗ₖ Matrix.diagonal c1f
    rw [hOrdSign, c1T_reached_comparison, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · rw [Matrix.IsHermitian]; ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [c1H, Matrix.conjTranspose_apply]
  · rintro ⟨q, b⟩; fin_cases q <;> fin_cases b <;> simp [c1H]
  · intro h0
    have h01 := congrFun (congrFun h0 (0, 0)) (0, 1)
    simp [c1H] at h01
  · exact c1T_kernel_iff
  · rintro ⟨q1, b1⟩ ⟨q2, b2⟩ hne
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;> simp [c1H] at hne ⊢
  · exact ⟨le_rfl, ⟨0, rfl⟩, ⟨2, rfl⟩⟩
  · refine ⟨Or.inl (Matrix.one_mul _), fun ⟨_, hNeg⟩ => hNeg ?_⟩
    ext ⟨q1, b1⟩ ⟨q2, b2⟩
    fin_cases q1 <;> fin_cases b1 <;> fin_cases q2 <;> fin_cases b2 <;>
      simp [HNeg, c1H, c1f] <;> norm_num
  · rw [c1Counter_terminalPT_eq]; exact c1PTMat_negativity
  · rw [c1Counter_terminalPT_eq, c1PTMat_negativity]
    change (1 / 100 : ℝ) + 1 / 1000 < 17 / 80
    norm_num
  · rw [c1Counter_terminalPT_eq]; exact c1PTMat_not_shifted_psd

/-- **Short-Name Top-Level Export 4 (`nocross_c1_killed_DA_DB_deg3`):**
Exact `48/125` degree-3 `T * DA * T` and `T * DB * T` kernel violations on `M_BELL_NPT_NOCROSS_C1_Q`,
proving that NO multiplicative kernel-annihilating group containing `T` can contain either sitewise
clock `DA` or `DB`! -/
theorem nocross_c1_killed_DA_DB_deg3 :
    compressedEffect nocrossC1CounterContext.ω.matrix
      (nocrossC1CounterContext.T * c1DA * nocrossC1CounterContext.T) (0, 0) (0, 0) (1, 2) = 48 / 125 ∧
    compressedEffect nocrossC1CounterContext.ω.matrix
      (nocrossC1CounterContext.T * c1DB * nocrossC1CounterContext.T) (0, 0) (0, 0) (1, 2) = 48 / 125 ∧
    (∀ G_ext : Set (Gate (Fin 3)),
      (∀ W₁ ∈ G_ext, ∀ W₂ ∈ G_ext, W₁ * W₂ ∈ G_ext) →
      nocrossC1CounterContext.T ∈ G_ext →
      (∀ W ∈ G_ext, ∀ X : CMatrix (Qubit × Fin 3) (Qubit × Fin 3),
        InQuantumShadowKernel nocrossC1CounterContext.ω.matrix nocrossC1CounterContext.T X →
        ∀ r : Qubit × Fin 3,
          (compressedEffect nocrossC1CounterContext.ω.matrix W r * X).trace = 0) →
      c1DA ∉ G_ext ∧ c1DB ∉ G_ext) :=
  ⟨c1_deg3_DA_val, c1_deg3_DB_val, c1_no_kernel_annihilating_group_contains_DA_or_DB⟩

end SixBirdsQGGR.Verdict
